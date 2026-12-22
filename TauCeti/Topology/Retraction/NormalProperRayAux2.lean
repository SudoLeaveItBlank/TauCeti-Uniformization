/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.NormalProperRayAux

/-!
# Auxiliary topology for normal proper rays

Closed embeddings into Hausdorff spaces are proper in the `coclosedCompact` sense, and
concatenating injective paths whose ranges meet only at the junction stays injective.
-/

public section

open Set Topology Filter Metric
open scoped unitInterval OnePoint Manifold ContDiff

set_option linter.longDeclaration.maxLines 400

namespace TauCeti

noncomputable section

/-! ## One-point compactification and path concatenation helpers -/

section GenericHelpers

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed embedding into a Hausdorff space is proper in the `coclosedCompact` sense. -/
lemma tendsto_subtypeVal_coclosedCompact [T2Space Y] {C : Set Y} (hC : IsClosed C) :
    Tendsto (Subtype.val : C → Y) (Filter.coclosedCompact C) (Filter.coclosedCompact Y) := by
  rw [Filter.hasBasis_coclosedCompact.tendsto_right_iff]
  intro K hK
  have hpre : IsCompact ((Subtype.val : C → Y) ⁻¹' K) :=
    hC.isClosedEmbedding_subtypeVal.isCompact_preimage hK.2
  have hmem : (Subtype.val : C → Y) ⁻¹' Kᶜ ∈ Filter.coclosedCompact C := by
    rw [Filter.mem_coclosedCompact_iff]
    have heq : ((Subtype.val : C → Y) ⁻¹' Kᶜ)ᶜ = (Subtype.val : C → Y) ⁻¹' K := by
      ext x
      simp
    rw [heq, hpre.isClosed.closure_eq]
    exact hpre
  exact hmem

/-- The one-point compactification of the inclusion of a closed subset. -/
lemma continuous_onePointMap_subtypeVal [T2Space Y] {C : Set Y} (hC : IsClosed C) :
    Continuous (OnePoint.map (Subtype.val : C → Y)) :=
  OnePoint.continuous_map continuous_subtypeVal (tendsto_subtypeVal_coclosedCompact hC)

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma injective_onePointMap {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (OnePoint.map f) := by
  intro a b hab
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe y => simp at hab
  | coe x =>
    induction b using OnePoint.rec with
    | infty => simp at hab
    | coe y =>
      have hxy : f x = f y := OnePoint.coe_eq_coe.mp (by simpa using hab)
      exact congrArg (fun z : X => (z : OnePoint X)) (hf hxy)

/-- Concatenation of two injective paths whose ranges meet only at the junction is injective. -/
lemma Path.trans_injective_of_inter_eq {a b c : X} {γ₁ : Path a b} {γ₂ : Path b c}
    (h₁ : Function.Injective γ₁) (h₂ : Function.Injective γ₂)
    (hinter : ∀ x, x ∈ range γ₁ → x ∈ range γ₂ → x = b) :
    Function.Injective (γ₁.trans γ₂) := by
  intro s t hst
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · simp only [Path.trans_apply, dite_eq_left hs, dite_eq_left ht] at hst
    have hval := congrArg (fun u : I => (u : ℝ)) (h₁ hst)
    norm_num at hval
    exact Subtype.ext (by linarith)
  · simp only [Path.trans_apply, dite_eq_left hs, dite_eq_right ht] at hst
    let s' : I := ⟨2 * s,
      (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1, hs⟩⟩
    let t' : I := ⟨2 * t - 1,
      unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.property.2⟩⟩
    have hst' : γ₁ s' = γ₂ t' := hst
    have hγ1b : γ₁ s' = b := hinter _ (mem_range_self s') ⟨t', hst'.symm⟩
    have hγ2b : γ₂ t' = b := hinter _ ⟨s', hst'⟩ (mem_range_self t')
    have hs1 : s' = 1 := h₁ (hγ1b.trans (Path.target γ₁).symm)
    have ht0 : t' = 0 := h₂ (hγ2b.trans (Path.source γ₂).symm)
    have hsval : (s : ℝ) = 1 / 2 := by
      have := congrArg (fun u : I => (u : ℝ)) hs1
      dsimp [s'] at this
      norm_num at this ⊢
      linarith
    have htval : (t : ℝ) = 1 / 2 := by
      have := congrArg (fun u : I => (u : ℝ)) ht0
      dsimp [t'] at this
      norm_num at this ⊢
      linarith
    exact Subtype.ext (hsval.trans htval.symm)
  · simp only [Path.trans_apply, dite_eq_right hs, dite_eq_left ht] at hst
    let s' : I := ⟨2 * s - 1,
      unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.property.2⟩⟩
    let t' : I := ⟨2 * t,
      (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
    have hst' : γ₂ s' = γ₁ t' := hst
    have hγ2b : γ₂ s' = b := hinter _ ⟨t', hst'.symm⟩ (mem_range_self s')
    have hγ1b : γ₁ t' = b := hinter _ (mem_range_self t') ⟨s', hst'⟩
    have hs0 : s' = 0 := h₂ (hγ2b.trans (Path.source γ₂).symm)
    have ht1 : t' = 1 := h₁ (hγ1b.trans (Path.target γ₁).symm)
    have hsval : (s : ℝ) = 1 / 2 := by
      have := congrArg (fun u : I => (u : ℝ)) hs0
      dsimp [s'] at this
      norm_num at this ⊢
      linarith
    have htval : (t : ℝ) = 1 / 2 := by
      have := congrArg (fun u : I => (u : ℝ)) ht1
      dsimp [t'] at this
      norm_num at this ⊢
      linarith
    exact Subtype.ext (hsval.trans htval.symm)
  · simp only [Path.trans_apply, dite_eq_right hs, dite_eq_right ht] at hst
    have hval := congrArg (fun u : I => (u : ℝ)) (h₂ hst)
    norm_num at hval
    exact Subtype.ext (by linarith)

end GenericHelpers

private lemma exists_Icc_subset_of_isOpen {U : Set ↥(Ico (0 : ℝ) 1)} (hU : IsOpen U)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) 1)
    (hUt0 : (⟨t0, ⟨ht0.1.le, ht0.2⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈ U) :
    ∃ a b : ℝ, 0 < a ∧ a < t0 ∧ t0 < b ∧ b < 1 ∧
      ∀ t : ℝ, t ∈ Icc a b → ∀ ht : t ∈ Ico (0 : ℝ) 1, (⟨t, ht⟩ : ↥(Ico (0 : ℝ) 1)) ∈ U := by
  obtain ⟨V, hVopen, hUV⟩ :=
    isOpen_induced_iff (f := (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ)).mp hU
  have ht0V : t0 ∈ V := by
    have : (⟨t0, ⟨ht0.1.le, ht0.2⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈
        (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) ⁻¹' V := by
      rw [hUV]
      exact hUt0
    simpa using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen t0 ht0V
  let δ : ℝ := min ε (min (t0 / 2) ((1 - t0) / 2))
  have hδ : 0 < δ := by
    have h1 : 0 < t0 / 2 := by linarith [ht0.1]
    have h2 : 0 < (1 - t0) / 2 := by linarith [ht0.2]
    exact lt_min hε (lt_min h1 h2)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ t0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (1 - t0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t0 - δ / 2, t0 + δ / 2, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · intro t ht htIco
    have htV : t ∈ V := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : t0 - δ / 2 ≤ t := ht.1
      have h2 : t ≤ t0 + δ / 2 := ht.2
      have : |t - t0| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hmem : (⟨t, htIco⟩ : ↥(Ico (0 : ℝ) 1)) ∈
        (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) ⁻¹' V := by
      exact htV
    rw [hUV] at hmem
    exact hmem

private lemma exists_chart_at_interior {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Z : Set X} {z0 : X} (hz0 : z0 ∈ interior Z) :
    ∃ cZ : OpenPartialHomeomorph ↥Z ℂ,
      (⟨z0, interior_subset hz0⟩ : ↥Z) ∈ cZ.source ∧
      (∀ z : ↥Z, z ∈ cZ.source → cZ z = chartAt ℂ z0 (z : X)) ∧
      (∀ z : ↥Z, z ∈ cZ.source → (z : X) ∈ interior Z) := by
  classical
  let cX : OpenPartialHomeomorph X ℂ := chartAt ℂ z0
  have hcxsrc : z0 ∈ cX.source := mem_chart_source ℂ z0
  let W : Set X := interior Z ∩ cX.source
  have hWopen : IsOpen W := isOpen_interior.inter cX.open_source
  have hz0W : z0 ∈ W := ⟨hz0, hcxsrc⟩
  have hWZ : W ⊆ Z := fun x hx => interior_subset hx.1
  let cX' : OpenPartialHomeomorph X ℂ := cX.restrOpen W hWopen
  have hsrc'_eq : cX'.source = cX.source ∩ W := OpenPartialHomeomorph.restrOpen_source cX W hWopen
  have hsrc'_sub_W : cX'.source ⊆ W := by
    rw [hsrc'_eq]
    exact inter_subset_right
  let cZ : OpenPartialHomeomorph ↥Z ℂ :=
    { toFun := fun z => cX' (z : X)
      invFun := fun y =>
        if hy : y ∈ cX'.target then
          ⟨cX'.symm y, by
            have hmem : cX'.symm y ∈ cX'.source := cX'.map_target hy
            exact hWZ (hsrc'_sub_W hmem)⟩
        else ⟨z0, interior_subset hz0⟩
      source := {z : ↥Z | (z : X) ∈ cX'.source}
      target := cX'.target
      map_source' := by
        intro z hz
        exact cX'.map_source hz
      map_target' := by
        intro y hy
        change (if h : y ∈ cX'.target then
          (⟨cX'.symm y, by
            have hmem : cX'.symm y ∈ cX'.source := cX'.map_target h
            exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)
          else (⟨z0, interior_subset hz0⟩ : ↥Z)) ∈ {z : ↥Z | (z : X) ∈ cX'.source}
        rw [dite_eq_left hy]
        exact cX'.map_target hy
      left_inv' := by
        intro z hz
        change (if h : cX' (z : X) ∈ cX'.target then
          (⟨cX'.symm (cX' (z : X)), by
            have hmem : cX'.symm (cX' (z : X)) ∈ cX'.source := cX'.map_target h
            exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)
          else (⟨z0, interior_subset hz0⟩ : ↥Z)) = z
        rw [dite_eq_left (cX'.map_source hz)]
        apply Subtype.ext
        exact cX'.left_inv hz
      right_inv' := by
        intro y hy
        rw [dite_eq_left hy]
        exact cX'.right_inv hy
      open_source := by
        have hset : {z : ↥Z | (z : X) ∈ cX'.source} =
            (Subtype.val : ↥Z → X) ⁻¹' cX'.source := rfl
        rw [hset]
        exact cX'.open_source.preimage continuous_subtypeVal
      open_target := cX'.open_target
      continuousOn_toFun := by
        exact cX'.continuousOn.comp continuous_subtypeVal.continuousOn (fun z hz => hz)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hsymm : Continuous (fun y : ↥cX'.target => cX'.symm (y : ℂ)) :=
          cX'.continuousOn_symm.comp_continuous continuous_subtypeVal (fun y => y.property)
        have hsub : Continuous (fun y : ↥cX'.target =>
            (⟨cX'.symm (y : ℂ), by
              have hmem : cX'.symm (y : ℂ) ∈ cX'.source := cX'.map_target y.property
              exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)) :=
          Continuous.subtype_mk hsymm (fun y => by
            have hmem : cX'.symm (y : ℂ) ∈ cX'.source := cX'.map_target y.property
            exact hWZ (hsrc'_sub_W hmem))
        convert hsub using 1
        funext y
        change (if h : (y : ℂ) ∈ cX'.target then
          (⟨cX'.symm (y : ℂ), by
            have hmem : cX'.symm (y : ℂ) ∈ cX'.source := cX'.map_target h
            exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)
          else (⟨z0, interior_subset hz0⟩ : ↥Z)) =
          (⟨cX'.symm (y : ℂ), by
            have hmem : cX'.symm (y : ℂ) ∈ cX'.source := cX'.map_target y.property
            exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)
        rw [dite_eq_left y.property] }
  refine ⟨cZ, ?_, ?_, ?_⟩
  · change z0 ∈ cX'.source
    rw [hsrc'_eq]
    exact ⟨hcxsrc, hz0W⟩
  · intro z _hz
    change cX' (z : X) = cX (z : X)
    exact congrFun (OpenPartialHomeomorph.coe_restrOpen cX hWopen) (z : X)
  · intro z hz
    exact (hsrc'_sub_W hz).1

/-- **Local slice charts for an explicit simple proper ray in a subset.** If `ρ` is a continuous
injective proper ray in a branch `↥Z` and `ρ t₀` is an ambient interior point of `Z`, then near
`ρ t₀` the whole ray is a flat arc: there is an ambient chart on `↥Z` for which the ray is the
zero slice. -/
theorem exists_sliceChart_of_injective_rho {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Z : Set X} [T2Space ↥Z] [WeaklyLocallyCompactSpace ↥Z]
    {ρ : ↥(Ico (0 : ℝ) 1) → ↥Z} (hcont : Continuous ρ)
    (hinj : Function.Injective ρ)
    (hesc : ∀ K : Set ↥Z, IsCompact K → ∃ R : ℝ, R < 1 ∧
      ∀ t : ↥(Ico (0 : ℝ) 1), R < (t : ℝ) → ρ t ∉ K)
    (t0 : ↥(Ioo (0 : ℝ) 1))
    (hint : ((ρ ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩ : ↥Z) : X) ∈ interior Z) :
    ∃ φ : OpenPartialHomeomorph ↥Z (ℝ × ℝ),
      ρ ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩ ∈ φ.source ∧
        IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (range ρ) := by
  let t0' : ↥(Ico (0 : ℝ) 1) := ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩
  let z0 : ↥Z := ρ t0'
  obtain ⟨c, hz0src, -, -⟩ := exists_chart_at_interior (Z := Z) (z0 := (z0 : X)) hint
  let U : Set ↥(Ico (0 : ℝ) 1) := {t | ρ t ∈ c.source}
  have hUopen : IsOpen U := c.open_source.preimage hcont
  have hUt0 : t0' ∈ U := hz0src
  obtain ⟨a, b, ha0, hat0, ht0b, hb1, hIccU⟩ :=
    exists_Icc_subset_of_isOpen hUopen t0.property hUt0
  have hab : a < b := lt_trans hat0 ht0b
  have hIccIoo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
  let ρbar : ℝ → ↥Z := fun s =>
    if hs : s ∈ Ioo (0 : ℝ) 1 then ρ ⟨s, ⟨hs.1.le, hs.2⟩⟩ else z0
  have hρbar_eq : ∀ s : ℝ, ∀ hs : s ∈ Ioo (0 : ℝ) 1,
      ρbar s = ρ ⟨s, ⟨hs.1.le, hs.2⟩⟩ := by
    intro s hs
    change (if h : s ∈ Ioo (0 : ℝ) 1 then ρ ⟨s, ⟨h.1.le, h.2⟩⟩ else z0) =
      ρ ⟨s, ⟨hs.1.le, hs.2⟩⟩
    rw [dite_eq_left hs]
  have hρbar_cont : ContinuousOn ρbar (Ioo (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous
        (fun s : ↥(Ioo (0 : ℝ) 1) => (⟨(s : ℝ), ⟨s.property.1.le, s.property.2⟩⟩ :
          ↥(Ico (0 : ℝ) 1))) :=
      Continuous.subtype_mk continuous_subtypeVal
        (fun s => ⟨s.property.1.le, s.property.2⟩)
    have hcomp := hcont.comp hmap
    convert hcomp using 1
    funext s
    exact hρbar_eq (s : ℝ) s.property
  let α : ℝ → ℂ := fun s => c (ρbar s)
  have hmaps : MapsTo ρbar (Icc a b) c.source := by
    intro s hs
    have hsIoo := hIccIoo hs
    have hsIco : s ∈ Ico (0 : ℝ) 1 := ⟨hsIoo.1.le, hsIoo.2⟩
    rw [hρbar_eq s hsIoo]
    exact hIccU s hs hsIco
  have hα_cont : ContinuousOn α (Icc a b) :=
    c.continuousOn.comp (hρbar_cont.mono hIccIoo) hmaps
  have hα_inj : Set.InjOn α (Icc a b) := by
    intro s hs t ht hst
    have hsIoo := hIccIoo hs
    have htIoo := hIccIoo ht
    have hρbar_eq' : ρbar s = ρbar t := c.injOn (hmaps hs) (hmaps ht) hst
    rw [hρbar_eq s hsIoo, hρbar_eq t htIoo] at hρbar_eq'
    exact congrArg Subtype.val (hinj hρbar_eq')
  obtain ⟨φ0, ρ0, hρ0pos, hφ0_source, hφ0_slice⟩ :=
    exists_sliceChart_of_injective_arc hab hat0 ht0b hα_cont hα_inj
  have hαt0 : α t0 = c z0 := by
    have ht0Ioo : (t0 : ℝ) ∈ Ioo (0 : ℝ) 1 := t0.property
    have h1 : ρbar (t0 : ℝ) = z0 := by
      rw [hρbar_eq (t0 : ℝ) ht0Ioo]
    simp [α, h1]
  have hφ0_source' : φ0.source = ball (c z0) ρ0 := by
    rw [hφ0_source, hαt0]
  -- The part of the ray outside the local parameter interval.
  let bad : Set ↥Z :=
    ρ '' {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ a} ∪
      ρ '' {t : ↥(Ico (0 : ℝ) 1) | b ≤ (t : ℝ)}
  have hpref_compact : IsCompact {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ a} := by
    have hset : {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ a} =
        {t : ↥(Ico (0 : ℝ) 1) | (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ a} := by
      ext t
      constructor
      · intro h
        exact ⟨t.property.1, h⟩
      · intro h
        exact h.2
    rw [hset]
    exact isCompact_param_Icc le_rfl (lt_trans hat0 (lt_trans ht0b hb1))
  have hpref_closed : IsClosed (ρ '' {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ a}) :=
    (hpref_compact.image hcont).isClosed
  have hb0 : 0 < b := lt_trans ha0 (lt_trans hat0 ht0b)
  have htail_closed : IsClosed (ρ '' {t : ↥(Ico (0 : ℝ) 1) | b ≤ (t : ℝ)}) :=
    isClosed_range_tail_of_escapes hcont hesc hb0
  have hbad_closed : IsClosed bad := hpref_closed.union htail_closed
  have hz0_not_bad : z0 ∉ bad := by
    intro h
    rcases h with hpref | htail
    · obtain ⟨t, ht, hEq⟩ := hpref
      have hEq' : ρ t = ρ t0' := by simpa [z0] using hEq
      have hval : (t : ℝ) = t0.val := by
        have := congrArg Subtype.val (hinj hEq')
        simpa using this
      change (t : ℝ) ≤ a at ht
      linarith [ht, hval, hat0]
    · obtain ⟨t, ht, hEq⟩ := htail
      have hEq' : ρ t = ρ t0' := by simpa [z0] using hEq
      have hval : (t : ℝ) = t0.val := by
        have := congrArg Subtype.val (hinj hEq')
        simpa using this
      change b ≤ (t : ℝ) at ht
      linarith [ht, hval, ht0b]
  -- A small ball in the chart around `c z0` avoiding the rest of the ray.
  have hopen_src : IsOpen (c.source \ bad) := c.open_source.sdiff hbad_closed
  have hopen_img : IsOpen (c '' (c.source \ bad)) :=
    c.isOpen_image_of_subset_source hopen_src Set.sdiff_subset
  have hcz0_mem : c z0 ∈ c '' (c.source \ bad) :=
    ⟨z0, ⟨hz0src, hz0_not_bad⟩, rfl⟩
  obtain ⟨ε, hεpos, hballε⟩ := Metric.isOpen_iff.mp hopen_img (c z0) hcz0_mem
  let ρ1 : ℝ := min ρ0 ε / 2
  have hρ1pos : 0 < ρ1 := by
    have := lt_min hρ0pos hεpos
    dsimp [ρ1]
    linarith
  have hρ1ρ0 : ρ1 < ρ0 := by
    have hmin : min ρ0 ε ≤ ρ0 := min_le_left _ _
    have _hpos : 0 < min ρ0 ε := lt_min hρ0pos hεpos
    dsimp [ρ1]
    linarith
  have hρ1ε : ρ1 < ε := by
    have hmin : min ρ0 ε ≤ ε := min_le_right _ _
    have _hpos : 0 < min ρ0 ε := lt_min hρ0pos hεpos
    dsimp [ρ1]
    linarith
  let V : Set ℂ := ball (c z0) ρ1
  have hV_sub_source : V ⊆ c '' (c.source \ bad) := by
    intro z hz
    apply hballε
    have hzlt : dist z (c z0) < ρ1 := by simpa [V, mem_ball, dist_comm] using hz
    rw [Metric.mem_ball]
    exact lt_trans hzlt hρ1ε
  have hV_sub_φ0 : V ⊆ φ0.source := by
    intro z hz
    rw [hφ0_source']
    have hzlt : dist z (c z0) < ρ1 := by simpa [V, mem_ball, dist_comm] using hz
    rw [Metric.mem_ball]
    exact lt_trans hzlt hρ1ρ0
  let φℂ : OpenPartialHomeomorph ℂ (ℝ × ℝ) := φ0.restrOpen V Metric.isOpen_ball
  have hφℂ_source : φℂ.source = V := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_right.mpr hV_sub_φ0
  let φZ : OpenPartialHomeomorph ↥Z (ℝ × ℝ) := c.trans φℂ
  have hφZ_source : φZ.source = {z : ↥Z | z ∈ c.source ∧ c z ∈ V} := by
    ext z
    change z ∈ (c.trans φℂ).source ↔ z ∈ c.source ∧ c z ∈ V
    rw [OpenPartialHomeomorph.trans_source, hφℂ_source]
    simp [Set.mem_preimage]
  have hz0V : c z0 ∈ V := by
    rw [mem_ball]
    simpa [dist_comm] using hρ1pos
  refine ⟨φZ, ?_, ?_⟩
  · rw [hφZ_source]
    exact ⟨hz0src, hz0V⟩
  · rw [isSliceChart_iff]
    intro z hz
    rw [hφZ_source] at hz
    obtain ⟨hzc, hzV⟩ := hz
    have hφZ_apply : φZ z = φ0 (c z) := by
      simp [φZ, φℂ, OpenPartialHomeomorph.restrOpen]
    have hczφ0 : c z ∈ φ0.source := hV_sub_φ0 hzV
    have hslice_iff : φZ z ∈ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ↔
        c z ∈ α '' Icc a b := by
      rw [hφZ_apply]
      exact (hφ0_slice.mem_iff hczφ0).symm
    have hz_not_bad : z ∉ bad := by
      have hmem := hV_sub_source hzV
      obtain ⟨y, ⟨hyc, hybad⟩, hEq⟩ := hmem
      have hyz : y = z := c.injOn hyc hzc hEq
      rwa [hyz] at hybad
    have hrange_iff : z ∈ range ρ ↔ c z ∈ α '' Icc a b := by
      constructor
      · rintro ⟨t, rfl⟩
        have htIcc : (t : ℝ) ∈ Icc a b := by
          by_contra hnot
          have hnot' : (t : ℝ) < a ∨ b < (t : ℝ) := by
            simp only [mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with h | h
            · exact Or.inl h
            · exact Or.inr h
          rcases hnot' with hlt | hgt
          · apply hz_not_bad
            exact Or.inl ⟨t, hlt.le, rfl⟩
          · apply hz_not_bad
            exact Or.inr ⟨t, hgt.le, rfl⟩
        have htIoo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := hIccIoo htIcc
        refine ⟨(t : ℝ), htIcc, ?_⟩
        have hαρ : α (t : ℝ) = c (ρ t) := by
          change c (ρbar (t : ℝ)) = c (ρ t)
          rw [hρbar_eq (t : ℝ) htIoo]
        exact hαρ
      · rintro ⟨s, hs, hEq⟩
        have hsIoo := hIccIoo hs
        have hsIco : s ∈ Ico (0 : ℝ) 1 := ⟨hsIoo.1.le, hsIoo.2⟩
        have hρbar : ρbar s = ρ ⟨s, hsIco⟩ := hρbar_eq s hsIoo
        have hcs : c (ρ ⟨s, hsIco⟩) = c z := by
          rw [← hρbar]
          exact hEq
        have hρsrc : ρ ⟨s, hsIco⟩ ∈ c.source := hIccU s hs hsIco
        have hEq2 : ρ ⟨s, hsIco⟩ = z := c.injOn hρsrc hzc hcs
        exact ⟨⟨s, hsIco⟩, hEq2⟩
    rw [hslice_iff, hrange_iff]

end

end TauCeti

end
