/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.NormalProperRayAux2

/-!
# Simple proper rays with a prescribed collar-normal initial segment

This file constructs, on a branch `Z` of a filled hull at a boundary component `c`, a simple
proper ray starting at `p = c.f y0` whose initial segment is the collar-normal ray
`t ↦ c.b (y0, -t)` and which avoids the frontier of `Z` away from its basepoint.  The
construction removes a collar band around the whole frontier, on whose complement a retraction
of the branch onto its core provides preconnectedness and local path-connectedness; a simple
proper ray in the core is then prepended with the normal segment.  Local slice charts at interior
parameters are supplied by `exists_sliceChart_of_injective_rho`, and the base half-strip chart by
`exists_baseHalfStrip_of_branch`.

The resulting ray is packaged directly as a `TameBoundaryRay`.
-/

public section

open Set Topology Filter Metric
open scoped unitInterval OnePoint Manifold ContDiff

set_option linter.longDeclaration.maxLines 500

namespace TauCeti

noncomputable section

section BranchNormalRay

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  {D : Set X} (c : BoundaryComponentData X N D) {Z : Set X}

/-- **A tame proper ray on a branch with a prescribed collar-normal germ.** On a branch `Z` with
boundary component `c` and a point `p` over `c.f y0`, there is a tame proper ray based at `p`
which starts along `t ↦ c.b (y0, -t)`, meets the frontier of `Z` only at `p`, and enters the core
after parameter `1/2`. -/
theorem exists_tameProperRay_of_branch_normal [ChartedSpace ℂ X]
    [Nonempty N] [CompactSpace N] [T2Space ↥Z] [WeaklyLocallyCompactSpace ↥Z]
    [SigmaCompactSpace ↥Z] [PreconnectedSpace ↥Z] [NoncompactSpace ↥Z]
    [LocallyPathConnectedSpace N] [LocallyPathConnectedSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (y0 : N) (p : ↥Z) (hpX : (p : X) = c.f y0) :
    ∃ (R : TameProperRay ↥Z p) (γ : Path (p : OnePoint ↥Z) ∞),
      Function.Injective γ ∧ γ 1 = (∞ : OnePoint ↥Z) ∧
      (∀ t : ↥(Ico (0 : ℝ) 1), ((R.rho t : ↥Z) : OnePoint ↥Z) =
        γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩) ∧
      (∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≤ 1 / 2 →
        (R.rho t : X) = c.b (y0, -(t : ℝ))) ∧
      (∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 →
        R.rho t ∉ {z : ↥Z | (z : X) ∈ range c.f}) ∧
      (∀ t : ↥(Ico (0 : ℝ) 1), (1 / 2 : ℝ) < (t : ℝ) →
        (R.rho t : X) ∉ collarBand c) := by
  classical
  have : Nonempty (N × ℝ) := ⟨(Classical.arbitrary N, 0)⟩
  -- The endpoint of the normal segment and its lift to the core.
  let qZ : ↥Z := ⟨c.b (y0, -(1 / 2 : ℝ)),
    hneg ⟨(y0, -(1 / 2 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩⟩
  have hqcore : qZ ∈ collarCore c Z := by
    rw [mem_collarCore_iff]
    intro hb
    rw [mem_collarBand_iff] at hb
    have hβ : collarInv c (c.b (y0, -(1 / 2 : ℝ))) = (y0, -(1 / 2 : ℝ)) :=
      collarInv_apply c y0 _
    rw [hβ] at hb
    linarith [hb.2.1]
  let qV : ↥(collarCore c Z) := ⟨qZ, hqcore⟩
  have : WeaklyLocallyCompactSpace ↥(collarCore c Z) :=
    (isClosed_collarCore c hZclosed hfront hZD hneg).weaklyLocallyCompactSpace
  have : LocallyPathConnectedSpace ↥(collarCore c Z) :=
    locallyPathConnectedSpace_collarCore c hZclosed hfront hZD hneg
  have : SigmaCompactSpace ↥(collarCore c Z) :=
    sigmaCompactSpace_collarCore c hZclosed hfront hZD hneg
  have : PreconnectedSpace ↥(collarCore c Z) :=
    preconnectedSpace_collarCore (Z := Z) c hZclosed hfront hZD hneg
  have : NoncompactSpace ↥(collarCore c Z) :=
    noncompactSpace_collarCore (Z := Z) c hZclosed hfront hZD hneg
  -- A simple proper ray in the core, pushed to the branch.
  obtain ⟨β, hβ⟩ :=
    exists_simpleProperRay_of_noncompact_preconnected (Z := ↥(collarCore c Z)) qV
  let coreRho : ↥(Ico (0 : ℝ) 1) → ↥(collarCore c Z) := rhoOfInjectivePath β hβ
  have hcoreRho_zero : coreRho ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ = qV :=
    rhoOfInjectivePath_zero β hβ
  have hcoreRho_cont : Continuous coreRho := continuous_rhoOfInjectivePath β hβ
  have hcoreRho_inj : Function.Injective coreRho := injective_rhoOfInjectivePath β hβ
  have hcoreRho_esc := escapes_rhoOfInjectivePath β hβ
  -- The core ray, pushed to the branch as a path to infinity.
  let βZfun : I → OnePoint ↥Z := fun t =>
    if ht : (t : ℝ) < 1 then
      (((coreRho ⟨(t : ℝ), ⟨t.property.1, ht⟩⟩).val : ↥Z) : OnePoint ↥Z)
    else ∞
  have hβZ_cont : Continuous βZfun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · let U : Set I := {u : I | (u : ℝ) < 1}
      have hUopen : IsOpen U := isOpen_Iio.preimage continuous_subtypeVal
      have hUmem : U ∈ 𝓝 t := hUopen.mem_nhds ht
      have hmapU : Continuous fun u : ↥U =>
          (⟨(u : I).val, ⟨(u : I).property.1, u.property⟩⟩ : ↥(Ico (0 : ℝ) 1)) :=
        Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal)
          (fun u => ⟨(u : I).property.1, u.property⟩)
      have hcontU : Continuous fun u : ↥U =>
          (((coreRho ⟨(u : I).val, ⟨(u : I).property.1, u.property⟩⟩).val : ↥Z) :
            OnePoint ↥Z) :=
        OnePoint.isOpenEmbedding_coe.continuous.comp
          ((continuous_subtypeVal (p := fun z : ↥Z => z ∈ collarCore c Z)).comp
            (hcoreRho_cont.comp hmapU))
      have hcontOn : ContinuousOn βZfun U := by
        rw [continuousOn_iff_continuous_domRestrict]
        convert hcontU using 1
        funext u
        have hu : (u : ℝ) < 1 := u.property
        simp only [Set.domRestrict]
        change (if h : ((u : I) : ℝ) < 1 then _ else (∞ : OnePoint ↥Z)) = _
        simp [hu]
      exact hcontOn.continuousAt hUmem
    · have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt ht)
      have hval : βZfun t = (∞ : OnePoint ↥Z) := by
        change (if h : (t : ℝ) < 1 then _ else (∞ : OnePoint ↥Z)) = _
        rw [dite_eq_right ht]
      rw [ContinuousAt, hval]
      change Filter.map βZfun (𝓝 t) ≤ 𝓝 (∞ : OnePoint ↥Z)
      rw [OnePoint.le_nhds_infty]
      intro s _hsclosed hscompact
      have hpre : IsCompact ((Subtype.val : ↥(collarCore c Z) → ↥Z) ⁻¹' s) :=
        (isClosed_collarCore c hZclosed hfront hZD hneg).isClosedEmbedding_subtypeVal.isCompact_preimage
          hscompact
      obtain ⟨R0, hR0, hR0'⟩ := hcoreRho_esc _ hpre
      have hmem : {u : I | R0 < (u : ℝ)} ∈ 𝓝 t := by
        have h1 : (t : ℝ) ∈ Ioi R0 := by simpa [ht1] using hR0
        exact (isOpen_Ioi.preimage continuous_subtypeVal).mem_nhds h1
      change βZfun ⁻¹' ((↑) '' sᶜ ∪ {(∞ : OnePoint ↥Z)}) ∈ 𝓝 t
      apply Filter.mem_of_superset hmem
      intro u hu
      by_cases hu1 : (u : ℝ) < 1
      · left
        have hnot : coreRho ⟨(u : ℝ), ⟨u.property.1, hu1⟩⟩ ∉
            ((Subtype.val : ↥(collarCore c Z) → ↥Z) ⁻¹' s) := hR0' _ hu
        refine ⟨((coreRho ⟨(u : ℝ), ⟨u.property.1, hu1⟩⟩).val : ↥Z), ?_, ?_⟩
        · intro hmem
          exact hnot (by simpa using hmem)
        · symm
          dsimp [βZfun]
          rw [dite_eq_left hu1]
      · right
        change βZfun u = (∞ : OnePoint ↥Z)
        dsimp [βZfun]
        rw [dite_eq_right hu1]
  let βZ : Path (qZ : OnePoint ↥Z) ∞ :=
    { toFun := βZfun
      continuous_toFun := hβZ_cont
      source' := by
        have hzero : ((0 : I) : ℝ) < 1 := by norm_num
        have hfun : βZfun 0 = (((coreRho ⟨(0 : ℝ), ⟨le_rfl, hzero⟩⟩).val : ↥Z) :
            OnePoint ↥Z) := by
          change (if h : (0 : ℝ) < 1 then _ else (∞ : OnePoint ↥Z)) = _
          rw [dite_eq_left (by norm_num : (0 : ℝ) < 1)]
          rfl
        rw [hfun]
        have h := congrArg (fun v : ↥(collarCore c Z) => (v.val : ↥Z)) hcoreRho_zero
        exact congrArg (fun z : ↥Z => (z : OnePoint ↥Z)) h
      target' := by
        simp [βZfun] }
  have hβZ_at : ∀ (t : I) (ht : (t : ℝ) < 1), βZ t =
      ((coreRho ⟨(t : ℝ), ⟨t.property.1, ht⟩⟩).val : OnePoint ↥Z) := by
    intro t ht
    dsimp [βZ, βZfun]
    rw [dite_eq_left ht]
  have hβZ_val : ∀ t : ↥(Ico (0 : ℝ) 1),
      βZ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ =
        ((coreRho t).val : OnePoint ↥Z) := by
    intro t
    exact hβZ_at ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ t.property.2
  have hβZ_inj : Function.Injective βZ := by
    intro s t hst
    by_cases hs : (s : ℝ) < 1
    · by_cases ht : (t : ℝ) < 1
      · rw [hβZ_at s hs, hβZ_at t ht] at hst
        have hval : (coreRho ⟨(s : ℝ), ⟨s.property.1, hs⟩⟩).val =
            (coreRho ⟨(t : ℝ), ⟨t.property.1, ht⟩⟩).val := OnePoint.coe_eq_coe.mp hst
        have hin := hcoreRho_inj (Subtype.ext hval)
        exact Subtype.ext (by simpa using congrArg Subtype.val hin)
      · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
        have hfin : βZ s ≠ (∞ : OnePoint ↥Z) := by
          rw [hβZ_at s hs]
          exact OnePoint.coe_ne_infty _
        exact absurd (hst.trans (by rw [ht1]; exact Path.target βZ)) hfin
    · have hs1 : s = 1 := Subtype.ext (le_antisymm s.property.2 (le_of_not_gt hs))
      by_cases ht : (t : ℝ) < 1
      · have hfin : βZ t ≠ (∞ : OnePoint ↥Z) := by
          rw [hβZ_at t ht]
          exact OnePoint.coe_ne_infty _
        have hinf : βZ s = (∞ : OnePoint ↥Z) := by
          rw [hs1]
          exact Path.target βZ
        exfalso
        exact hfin (hst ▸ hinf)
      · have hsval : (s : ℝ) = 1 := le_antisymm s.property.2 (le_of_not_gt hs)
        have htval : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt ht)
        exact Subtype.ext (by linarith)
  -- The initial normal segment from `p` to `qZ`.
  let segFun : I → ↥Z := fun u =>
    ⟨c.b (y0, -(1 / 2 : ℝ) * (u : ℝ)), by
      rcases eq_or_lt_of_le u.property.1 with h0 | hpos
      · have hu : (u : ℝ) = 0 := by linarith [h0]
        have hmem0 : c.b (y0, -(1 / 2 : ℝ) * (u : ℝ)) = (p : X) := by
          rw [hu, mul_zero, c.isBicollar.apply_zero, ← hpX]
        rw [hmem0]
        exact p.property
      · refine hneg ⟨(y0, -(1 / 2 : ℝ) * (u : ℝ)), ⟨mem_univ _, ?_⟩, rfl⟩
        change -(1 / 2 : ℝ) * (u : ℝ) < 0
        nlinarith [hpos]⟩
  have hseg_cont : Continuous segFun := by
    have harg : Continuous fun u : I => (-(1 / 2 : ℝ)) * (u : ℝ) := by fun_prop
    have hpair : Continuous fun u : I => (y0, (-(1 / 2 : ℝ)) * (u : ℝ)) :=
      continuous_const.prodMk harg
    have hcb : Continuous fun u : I => c.b (y0, (-(1 / 2 : ℝ)) * (u : ℝ)) :=
      c.isBicollar.isOpenEmbedding.continuous.comp hpair
    exact hcb.subtype_mk (fun u => (segFun u).property)
  let seg : Path p qZ :=
    { toFun := segFun
      continuous_toFun := hseg_cont
      source' := by
        apply Subtype.ext
        change c.b (y0, -(1 / 2 : ℝ) * (0 : ℝ)) = (p : X)
        rw [mul_zero, c.isBicollar.apply_zero, ← hpX]
      target' := by
        apply Subtype.ext
        change c.b (y0, -(1 / 2 : ℝ) * (1 : ℝ)) = c.b (y0, -(1 / 2 : ℝ))
        congr 1
        norm_num }
  have hseg_inj : Function.Injective seg := by
    intro u v huv
    have hval : c.b (y0, -(1 / 2 : ℝ) * (u : ℝ)) =
        c.b (y0, -(1 / 2 : ℝ) * (v : ℝ)) := by
      have := congrArg (fun z : ↥Z => (z : X)) huv
      simpa [seg, segFun] using this
    have hpair := c.isBicollar.isOpenEmbedding.injective hval
    have harg : -(1 / 2 : ℝ) * (u : ℝ) = -(1 / 2 : ℝ) * (v : ℝ) := congrArg Prod.snd hpair
    exact Subtype.ext (by linarith)
  let α : Path (p : OnePoint ↥Z) (qZ : OnePoint ↥Z) := seg.map OnePoint.continuous_coe
  have hα_inj : Function.Injective α := by
    intro s t hst
    have hcoe : ((seg s : ↥Z) : OnePoint ↥Z) = ((seg t : ↥Z) : OnePoint ↥Z) := by
      simpa [α, Path.map_coe] using hst
    exact hseg_inj (OnePoint.coe_eq_coe.mp hcoe)
  have hinter : ∀ x : OnePoint ↥Z, x ∈ range α → x ∈ range βZ → x = (qZ : OnePoint ↥Z) := by
    rintro x ⟨s, rfl⟩ ⟨t, ht⟩
    by_cases ht1 : (t : ℝ) = 1
    · exfalso
      have hβinf : βZ t = (∞ : OnePoint ↥Z) := by
        have h1 : t = 1 := Subtype.ext ht1
        rw [h1]
        exact Path.target βZ
      have hαfin : α s ≠ (∞ : OnePoint ↥Z) := by
        have hcoe : α s = ((seg s : ↥Z) : OnePoint ↥Z) := by simp [α, Path.map_coe]
        rw [hcoe]
        exact OnePoint.coe_ne_infty _
      exact hαfin (ht ▸ hβinf)
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
      let u : ↥(Ico (0 : ℝ) 1) := ⟨(t : ℝ), ⟨t.property.1, htlt⟩⟩
      have hβZt : βZ t = ((coreRho u).val : OnePoint ↥Z) := by
        have htI : t = (⟨(u : ℝ), ⟨u.property.1, le_of_lt u.property.2⟩⟩ : I) :=
          Subtype.ext rfl
        rw [htI]
        exact hβZ_val u
      have hαs : α s = ((seg s : ↥Z) : OnePoint ↥Z) := by simp [α, Path.map_coe]
      have hEqZ : seg s = (coreRho u).val := by
        have hcoe : ((seg s : ↥Z) : OnePoint ↥Z) = ((coreRho u).val : OnePoint ↥Z) := by
          rw [← hαs, ← hβZt]
          exact ht.symm
        exact OnePoint.coe_eq_coe.mp hcoe
      have hseg_core : (seg s : X) ∉ collarBand c := by
        rw [hEqZ]
        exact mem_collarCore_iff.mp (coreRho u).property
      have hs_eq : (s : ℝ) = 1 := by
        by_contra hne
        have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 hne
        apply hseg_core
        rw [mem_collarBand_iff]
        refine ⟨⟨(y0, -(1 / 2 : ℝ) * (s : ℝ)), rfl⟩, ?_⟩
        change (collarInv c (c.b (y0, -(1 / 2 : ℝ) * (s : ℝ)))).2 ∈ Ioc (-(1 / 2 : ℝ)) 0
        rw [collarInv_apply]
        constructor
        · nlinarith [s.property.1, hslt]
        · nlinarith [s.property.1]
      have hseq : seg s = qZ := by
        have hs1 : s = 1 := Subtype.ext hs_eq
        rw [hs1]
        exact Path.target seg
      rw [hαs, hseq]
  let γ : Path (p : OnePoint ↥Z) ∞ := α.trans βZ
  have hγ : Function.Injective γ := Path.trans_injective_of_inter_eq hα_inj hβZ_inj hinter
  -- The explicit finite part of `γ`, matching the construction.
  let rho : ↥(Ico (0 : ℝ) 1) → ↥Z := fun t =>
    if ht : (t : ℝ) ≤ 1 / 2 then
      segFun ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨t.property.1, ht⟩⟩
    else
      (coreRho ⟨2 * (t : ℝ) - 1, ⟨by linarith [t.property.1, not_le.mp ht],
        by linarith [t.property.2]⟩⟩).val
  have hrho_eq_path : ∀ t : ↥(Ico (0 : ℝ) 1),
      ((rho t : ↥Z) : OnePoint ↥Z) =
        γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ := by
    intro t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have hrho : rho t = segFun ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
          ⟨t.property.1, ht⟩⟩ := by
        dsimp [rho]
        rw [dite_eq_left ht]
      rw [hrho]
      have hγt : γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ =
          ((seg ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
            ⟨t.property.1, ht⟩⟩ : ↥Z) : OnePoint ↥Z) := by
        change (α.trans βZ) ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ = _
        rw [Path.trans_apply, dite_eq_left ht]
        simp [α, Path.map_coe]
      rw [hγt]
      rfl
    · have htgt : (1 / 2 : ℝ) < (t : ℝ) := lt_of_not_ge ht
      let u : ↥(Ico (0 : ℝ) 1) :=
        ⟨2 * (t : ℝ) - 1, ⟨by linarith [t.property.1, htgt], by linarith [t.property.2]⟩⟩
      have hrho : rho t = (coreRho u).val := by
        dsimp [rho]
        rw [dite_eq_right ht]
      rw [hrho]
      have hγt : γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ =
          βZ ⟨2 * (t : ℝ) - 1, ⟨by linarith [t.property.1, htgt], by linarith [t.property.2]⟩⟩ := by
        change (α.trans βZ) ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ = _
        rw [Path.trans_apply, dite_eq_right (not_le.mpr htgt)]
      rw [hγt]
      have hβZt : βZ ⟨2 * (t : ℝ) - 1,
          ⟨by linarith [t.property.1, htgt], by linarith [t.property.2]⟩⟩ =
          ((coreRho u).val : OnePoint ↥Z) := by
        have hu : (⟨2 * (t : ℝ) - 1,
            ⟨by linarith [t.property.1, htgt], by linarith [t.property.2]⟩⟩ : I) =
            (⟨(u : ℝ), ⟨u.property.1, le_of_lt u.property.2⟩⟩ : I) := Subtype.ext rfl
        rw [hu]
        exact hβZ_val u
      rw [hβZt]
  have hρ_cont : Continuous rho := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    have hcoe : ((↑) : ↥Z → OnePoint ↥Z) ∘ rho =
        fun t : ↥(Ico (0 : ℝ) 1) =>
          γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ := by
      funext t
      exact hrho_eq_path t
    rw [hcoe]
    exact γ.continuous.comp (Continuous.subtype_mk continuous_subtypeVal
      (fun t => ⟨t.property.1, le_of_lt t.property.2⟩))
  have hρ_inj : Function.Injective rho := by
    intro s t hst
    have h1 : ((rho s : ↥Z) : OnePoint ↥Z) = ((rho t : ↥Z) : OnePoint ↥Z) :=
      congrArg (fun z : ↥Z => (z : OnePoint ↥Z)) hst
    rw [hrho_eq_path s, hrho_eq_path t] at h1
    have hv := congrArg (fun u : I => (u : ℝ)) (hγ h1)
    exact Subtype.ext (by simpa using hv)
  have hρ_zero : rho ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ = p := by
    apply OnePoint.coe_eq_coe.mp
    rw [hrho_eq_path ⟨0, ⟨le_rfl, zero_lt_one⟩⟩]
    exact Path.source γ
  have hρ_esc : ∀ K : Set ↥Z, IsCompact K → ∃ R : ℝ, R < 1 ∧
      ∀ t : ↥(Ico (0 : ℝ) 1), R < (t : ℝ) → rho t ∉ K := by
    intro K hK
    have hKclosed : IsClosed K := hK.isClosed
    have hγtend : Tendsto γ (𝓝 (1 : I)) (𝓝 (∞ : OnePoint ↥Z)) := by
      have h := (γ.continuous.continuousAt (x := (1 : I))).tendsto
      rwa [Path.target γ] at h
    have hneigh : ((↑) '' Kᶜ ∪ {(∞ : OnePoint ↥Z)} : Set (OnePoint ↥Z)) ∈
        𝓝 (∞ : OnePoint ↥Z) :=
      (OnePoint.hasBasis_nhds_infty.mem_iff).2 ⟨K, ⟨hKclosed, hK⟩, subset_rfl⟩
    have hpre : γ ⁻¹' ((↑) '' Kᶜ ∪ {(∞ : OnePoint ↥Z)} : Set (OnePoint ↥Z)) ∈ 𝓝 (1 : I) :=
      hγtend hneigh
    rw [_root_.mem_nhds_iff] at hpre
    obtain ⟨U, hUsub, hUopenI, h1U⟩ := hpre
    obtain ⟨V, hVopen, hUV⟩ := isOpen_induced_iff.mp hUopenI
    have h1V : (1 : ℝ) ∈ V := by
      have : (1 : I) ∈ Subtype.val ⁻¹' V := by
        rw [hUV]
        exact h1U
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds h1V)
    refine ⟨1 - ε / 2, by linarith, fun t ht => ?_⟩
    have hdist : dist (t : ℝ) 1 < ε := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [t.property.2])]
      linarith
    have htV : (t : ℝ) ∈ V := by
      have := hball (by simpa [Metric.mem_ball] using hdist)
      simpa using this
    let tI : I := ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩
    have htU : tI ∈ U := by
      have : tI ∈ Subtype.val ⁻¹' V := htV
      rwa [hUV] at this
    have hγt : γ tI ∈ ((↑) '' Kᶜ ∪ {(∞ : OnePoint ↥Z)} : Set (OnePoint ↥Z)) := hUsub htU
    intro hmemK
    rcases hγt with hmem | hinf
    · obtain ⟨z, hzKc, hz⟩ := hmem
      have hzρ : z = rho t := by
        apply OnePoint.coe_eq_coe.mp
        rw [hz]
        exact (hrho_eq_path t).symm
      exact hzKc (hzρ ▸ hmemK)
    · have hinf' : γ tI = (∞ : OnePoint ↥Z) := by simpa using hinf
      exact path_ne_infty_of_lt γ hγ t hinf'
  have hf_sub_band : range c.f ⊆ collarBand c := by
    rintro x ⟨y, rfl⟩
    rw [← c.isBicollar.apply_zero y, mem_collarBand_iff]
    refine ⟨⟨(y, 0), rfl⟩, ?_⟩
    rw [collarInv_apply]
    constructor <;> norm_num
  have hnorm_le : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≤ 1 / 2 →
      (rho t : X) = c.b (y0, -(t : ℝ)) := by
    intro t ht
    have hrho : rho t = segFun ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨t.property.1, ht⟩⟩ := by
      dsimp [rho]
      rw [dite_eq_left ht]
    rw [hrho]
    change c.b (y0, -(1 / 2 : ℝ) * (2 * (t : ℝ))) = c.b (y0, -(t : ℝ))
    congr 1
    ring_nf
  have hρ_boundary : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 →
      rho t ∉ {z : ↥Z | (z : X) ∈ range c.f} := by
    intro t htne hmem
    have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm htne)
    by_cases htle : (t : ℝ) ≤ 1 / 2
    · have hval := hnorm_le t htle
      change (rho t : X) ∈ range c.f at hmem
      rw [hval] at hmem
      have h2 := c.isBicollar.apply_mem_range_iff.mp hmem
      have : -(t : ℝ) = 0 := h2
      linarith
    · have htgt : (1 / 2 : ℝ) < (t : ℝ) := lt_of_not_ge htle
      let u : ↥(Ico (0 : ℝ) 1) :=
        ⟨2 * (t : ℝ) - 1, ⟨by linarith [t.property.1, htgt], by linarith [t.property.2]⟩⟩
      have hrho : rho t = (coreRho u).val := by
        dsimp [rho]
        rw [dite_eq_right htle]
      have hcore : (rho t : X) ∉ collarBand c := by
        rw [hrho]
        exact mem_collarCore_iff.mp (coreRho u).property
      exact hcore (hf_sub_band hmem)
  have hint_rho : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 →
      ((rho t : ↥Z) : X) ∈ interior Z := by
    intro t htne
    have hnot : (rho t : X) ∉ frontier Z := by
      rw [hfront]
      exact hρ_boundary t htne
    have hzZ : (rho t : X) ∈ Z := (rho t).property
    rwa [mem_interior_iff_notMem_frontier hzZ]
  -- Package the ray as a `TameProperRay` and its explicit path.
  let R : TameProperRay ↥Z p :=
    { rho := rho
      rho_zero := hρ_zero
      continuous_rho := hρ_cont
      injective_rho := hρ_inj
      interior_flat := fun t0 => by
        obtain ⟨φ, hmem, hslice⟩ :=
          exists_sliceChart_of_injective_rho hρ_cont hρ_inj hρ_esc t0
            (hint_rho ⟨t0.val, ⟨t0.property.1.le, t0.property.2⟩⟩ (ne_of_gt t0.property.1))
        exact ⟨φ, hmem, hslice⟩
      escapes := hρ_esc }
  refine ⟨R, γ, hγ, Path.target γ, ?_, ?_, ?_, ?_⟩
  · intro t
    exact hrho_eq_path t
  · intro t ht
    exact hnorm_le t ht
  · intro t htne
    exact hρ_boundary t htne
  · intro t ht
    let u : ↥(Ico (0 : ℝ) 1) :=
      ⟨2 * (t : ℝ) - 1, ⟨by linarith [t.property.1, ht], by linarith [t.property.2]⟩⟩
    have hrho : rho t = (coreRho u).val := by
      dsimp [rho]
      rw [dite_eq_right (not_le.mpr ht)]
    change (rho t : X) ∉ collarBand c
    rw [hrho]
    exact mem_collarCore_iff.mp (coreRho u).property

/-- **A simple proper ray on a branch with a prescribed collar-normal germ.** The path from
`TauCeti.exists_tameProperRay_of_branch_normal` is injective, sends `1` to `∞`, starts along the
collar-normal ray `t ↦ c.b (y0, -t)`, and misses the frontier of `Z` away from its basepoint. -/
theorem exists_simpleProperRay_of_branch_normal [ChartedSpace ℂ X]
    [Nonempty N] [CompactSpace N] [T2Space ↥Z] [WeaklyLocallyCompactSpace ↥Z]
    [SigmaCompactSpace ↥Z] [PreconnectedSpace ↥Z] [NoncompactSpace ↥Z]
    [LocallyPathConnectedSpace N] [LocallyPathConnectedSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (y0 : N) (p : ↥Z) (hpX : (p : X) = c.f y0) :
    ∃ (γ : Path (p : OnePoint ↥Z) ∞),
      Function.Injective γ ∧ γ 1 = (∞ : OnePoint ↥Z) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) < a →
        ∃ hz : c.b (y0, -(t : ℝ)) ∈ Z,
          γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ =
            ((⟨c.b (y0, -(t : ℝ)), hz⟩ : ↥Z) : OnePoint ↥Z)) ∧
      (∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 →
        γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ ∉
          ((↑) '' {z : ↥Z | (z : X) ∈ range c.f})) := by
  obtain ⟨R, γ, hγ, -, hrel, hnorm, hbdry, -⟩ :=
    exists_tameProperRay_of_branch_normal c hZclosed hfront hZD hneg y0 p hpX
  refine ⟨γ, hγ, ?_, ?_, ?_⟩
  · -- `1` is mapped to infinity
    exact Path.target γ
  · refine ⟨1 / 2, by norm_num, fun t ht => ?_⟩
    have hle : (t : ℝ) ≤ 1 / 2 := le_of_lt ht
    have hz : c.b (y0, -(t : ℝ)) ∈ Z := by
      rw [← hnorm t hle]
      exact (R.rho t).property
    refine ⟨hz, ?_⟩
    rw [← hrel t]
    exact congrArg (fun z : ↥Z => (z : OnePoint ↥Z)) (Subtype.ext (hnorm t hle))
  · intro t htne hmem
    have hmem' : ((R.rho t : ↥Z) : OnePoint ↥Z) ∈
        ((↑) '' {z : ↥Z | (z : X) ∈ range c.f}) := by
      rw [hrel t]
      exact hmem
    rcases hmem' with ⟨z, hzbd, hzEq⟩
    have hzEq' : z = R.rho t := OnePoint.coe_eq_coe.mp hzEq
    exact hbdry t htne (hzEq' ▸ hzbd)

/-- **The boundary tame ray on a branch, with no ray hypothesis.** Builds a `TameBoundaryRay` on
`↥Z` at `p` directly from the tame proper ray of `TauCeti.exists_tameProperRay_of_branch_normal`,
using the half-strip chart `TauCeti.exists_baseHalfStrip_of_branch` in a shallow collar. No
arc-tameness, normal-germ, boundary-avoidance, or ray hypothesis is required. -/
theorem nonempty_tameBoundaryRay_of_branch [ChartedSpace ℂ X]
    [Nonempty N] [CompactSpace N] [T2Space ↥Z] [WeaklyLocallyCompactSpace ↥Z]
    [SigmaCompactSpace ↥Z] [PreconnectedSpace ↥Z] [NoncompactSpace ↥Z]
    [LocallyPathConnectedSpace N] [LocallyPathConnectedSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (e : OpenPartialHomeomorph N ℝ) (y0 : N) (hy0 : y0 ∈ e.source)
    (p : ↥Z) (hpX : (p : X) = c.f y0) :
    Nonempty (TameBoundaryRay ↥Z {z : ↥Z | (z : X) ∈ range c.f} p) := by
  obtain ⟨R, -, -, -, -, hnorm, hbdry, hcore⟩ :=
    exists_tameProperRay_of_branch_normal c hZclosed hfront hZD hneg y0 p hpX
  -- The half-strip chart, chosen in a shallow collar so that it only meets the ray on the normal
  -- segment.
  let W : Set X := c.b '' (univ ×ˢ Ioo (-(1 / 2 : ℝ)) 1)
  have hWopen : IsOpen W :=
    c.isBicollar.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hWmem : ∀ s ∈ Icc (-(1 / 4 : ℝ)) 0, c.b (y0, s) ∈ W := by
    intro s hs
    exact ⟨(y0, s), ⟨mem_univ _, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩, rfl⟩
  obtain ⟨φ, p0, hp0X, hp0mem, hbd, hWsrc, hray⟩ :=
    exists_baseHalfStrip_of_branch (W := W) c hZclosed hfront hZD hneg e y0 hy0
      hWopen (L := 1 / 4) (by norm_num) hWmem
  have hp0p : p0 = p := Subtype.ext (hp0X.trans hpX.symm)
  have hopen_W_band : ∀ z : ↥Z, (z : X) ∈ W → (z : X) ∈ collarBand c := by
    rintro z ⟨⟨y, s⟩, ⟨-, hs⟩, hEq⟩
    have hsZ : c.b (y, s) ∈ Z := by rw [hEq]; exact z.property
    have hsle : s ≤ 0 := by
      have h := collarInv_snd_nonpos (Z := Z) hZclosed hfront hZD hneg hsZ ⟨(y, s), rfl⟩
      rwa [collarInv_apply] at h
    rw [mem_collarBand_iff]
    refine ⟨⟨(y, s), hEq⟩, ?_⟩
    rw [← hEq, collarInv_apply]
    exact ⟨hs.1, hsle⟩
  have hbase_ray : ∀ t : ↥(Ico (0 : ℝ) 1), R.rho t ∈ φ.source →
      (φ (R.rho t)).val = ((t : ℝ), 0) := by
    intro t hsrc
    have hWt : (R.rho t : X) ∈ W := hWsrc (R.rho t) hsrc
    have hnorm' : (R.rho t : X) = c.b (y0, -(t : ℝ)) := by
      by_cases htle : (t : ℝ) ≤ 1 / 2
      · exact hnorm t htle
      · exfalso
        exact hcore t (lt_of_not_ge htle) (hopen_W_band (R.rho t) hWt)
    have hz : c.b (y0, -(t : ℝ)) ∈ Z := by
      rw [← hnorm']
      exact (R.rho t).property
    have heq : (⟨c.b (y0, -(t : ℝ)), hz⟩ : ↥Z) = R.rho t := Subtype.ext hnorm'.symm
    have hsrc' : (⟨c.b (y0, -(t : ℝ)), hz⟩ : ↥Z) ∈ φ.source := by
      rw [heq]
      exact hsrc
    have h := hray (t : ℝ) hz hsrc'
    rw [← heq]
    exact h
  have hp_mem : p ∈ φ.source := by
    rw [← hp0p]
    exact hp0mem
  have hp_bd : p ∈ {z : ↥Z | (z : X) ∈ range c.f} := by
    change (p : X) ∈ range c.f
    rw [hpX]
    exact ⟨y0, rfl⟩
  refine ⟨{ ray := R
            hp := hp_bd
            boundary := hbdry
            base_halfstrip := ⟨φ, hp_mem, ?_, ?_⟩ }⟩
  · intro z hz
    exact hbd z hz
  · intro t ht
    have h := hbase_ray t ht
    exact ⟨by rw [h], by rw [h]⟩

end BranchNormalRay

end

end TauCeti

end
