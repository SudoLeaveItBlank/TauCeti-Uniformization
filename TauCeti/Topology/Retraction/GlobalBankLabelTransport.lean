module

public import TauCeti.Topology.Retraction.GlobalBankLabelAux

/-!
# Global bank label: transport of a correction family

This file proves uniqueness of a correction family, local invertibility and closedness of the
ray, and extends/limits correction families along the ray.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.show false
set_option linter.style.haveILetI false

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z]
  {bd : Set Z} {p : Z}

lemma solvable_mono (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r r' : ℝ}
    (h : Solvable R hbd r) (hr : r' ≤ r) : Solvable R hbd r' := by
  rcases h with ⟨f, h1, h2, h3, h4⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i t y hy ht
    rcases h1 i t y hy (lt_of_lt_of_le ht hr) with ⟨U, hU, hf⟩
    exact ⟨U, hU, fun y' hy' t' hq' ht' => hf y' hy' t' hq' (lt_of_lt_of_le ht' hr)⟩
  · intro t y hy ht
    exact h2 t y hy (lt_of_lt_of_le ht hr)
  · intro i j t hi hj y hy ht
    exact h3 i j t hi hj y hy (lt_of_lt_of_le ht hr)
  · intro i t hi ht
    exact h4 i t hi (lt_of_lt_of_le ht hr)

/-- Converting a correction family for all ray parameters into a global bank label. -/
theorem exists_global_bank_label_of_solvable (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (h : Solvable R hbd 1) :
    ∃ sig : (i : CutIndex) → cutY R hbd i → Bool,
      (∀ i y, ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
      ∧ (∀ y : cutY R hbd (some none),
          ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
          |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
            sig (some none) y = tameSide R hbd (some none) y)
      ∧ (∀ i j y,
          ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
            sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val) := by
  rcases h with ⟨f, h1, h2, h3, h4⟩
  refine ⟨fun i y => tameSide R hbd i y ^^ f i y, ?_, ?_, ?_⟩
  · intro i y hq
    let t : ↥(Ico (0 : ℝ) 1) := rayParam R hq
    have ht : (t : ℝ) < 1 := t.property.2
    have hqeq : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t :=
      (rayParam_rho R hq).symm
    rcases h1 i t y hqeq ht with ⟨U, hU, hfU⟩
    have hsideOpen : IsOpen {y' : cutY R hbd i |
        tameSide R hbd i y' = tameSide R hbd i y} :=
      (isOpen_discrete {tameSide R hbd i y}).preimage (continuous_tameSide_cutY R hbd i)
    have hsideMem : y ∈ {y' : cutY R hbd i |
        tameSide R hbd i y' = tameSide R hbd i y} := rfl
    refine ⟨U ∩ _, Filter.inter_mem hU (hsideOpen.mem_nhds hsideMem), ?_⟩
    intro y' hy' hq'
    obtain ⟨hyU, hyS⟩ := hy'
    let t' : ↥(Ico (0 : ℝ) 1) := rayParam R hq'
    have ht' : (t' : ℝ) < 1 := t'.property.2
    have hqeq' : ((tameLocalCutGluing R hbd i).q y' : Z) = R.ray.rho t' :=
      (rayParam_rho R hq').symm
    have hf := hfU y' hyU t' hqeq' ht'
    have hs : tameSide R hbd i y' = tameSide R hbd i y := hyS
    dsimp only
    rw [hf, hs]
  · intro y hq _
    let t : ↥(Ico (0 : ℝ) 1) := rayParam R hq
    have hqeq : ((tameLocalCutGluing R hbd (some none)).q y : Z) = R.ray.rho t :=
      (rayParam_rho R hq).symm
    have hf : f (some none) y = false := h2 t y hqeq t.property.2
    dsimp only
    simp [hf]
  · intro i j y hq
    let t : ↥(Ico (0 : ℝ) 1) := rayParam R hq
    have ht : (t : ℝ) < 1 := t.property.2
    have hqeq : ((tameLocalCutGluing R hbd i).q y.val : Z) = R.ray.rho t :=
      (rayParam_rho R hq).symm
    have hi : R.ray.rho t ∈ cutCover R hbd i := by
      rw [← hqeq]; exact q_mem_cutCover R hbd i y.val
    have hqj : ((tameLocalCutGluing R hbd j).q
        (tameOverlapHomeo R hbd i j y).val : Z) = R.ray.rho t := by
      rw [tameOverlapHomeo_q_comm R hbd i j y]; exact hqeq
    have hj : R.ray.rho t ∈ cutCover R hbd j := by
      rw [← hqj]; exact q_mem_cutCover R hbd j (tameOverlapHomeo R hbd i j y).val
    have hfj := h3 i j t hi hj y hqeq ht
    have hflip := bankFlip_eq_overlap R hbd i j t hi hj y hqeq
    dsimp only
    change (tameSide R hbd j (tameOverlapHomeo R hbd i j y).val ^^
        f j (tameOverlapHomeo R hbd i j y).val) =
      (tameSide R hbd i y.val ^^ f i y.val)
    rw [hfj, ← hflip]
    simp [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

/-! ### Continuity of the bank points in the ray parameter -/

lemma continuous_bankUpper_base (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (fun t : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd (some none)} =>
      bankUpper R hbd (some none) t.val t.property) := by
  let D := {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd (some none)}
  let q : D → HalfPlaneModel := fun t => (goodBaseChart R) (R.ray.rho t.val)
  have hq : Continuous q := by
    have hrho : Continuous (fun t : D => R.ray.rho t.val) :=
      R.ray.continuous_rho.comp continuous_subtypeVal
    exact (goodBaseChart R).continuousOn_toFun.comp_continuous hrho (fun t => t.property)
  have hq2 : ∀ t : D, (q t).val.2 = 0 :=
    fun t => (goodBaseChart_mem_ray_iff R t.property).mp ⟨t.val, rfl⟩
  have h0 : ∀ t : D, 0 ≤ (q t).val.2 := fun t => by rw [hq2 t]
  have hfun : (fun t : D => bankUpper R hbd (some none) t.val t.property) =
      (fun t : D => (⟨Sum.inl (⟨q t, h0 t⟩ : ↥Qup), by
        change baseLocalCutGluing.q (Sum.inl (⟨q t, h0 t⟩ : ↥Qup)) ∈
          (goodBaseChart R).target
        simpa [baseLocalCutGluing] using (goodBaseChart R).map_source t.property⟩ :
          cutY R hbd (some none))) := by
    funext t
    apply Subtype.ext
    rfl
  rw [hfun]
  have hQ : Continuous (fun t : D => (⟨q t, h0 t⟩ : ↥Qup)) :=
    Continuous.subtype_mk hq h0
  have hsum : Continuous (fun t : D =>
      (Sum.inl (⟨q t, h0 t⟩ : ↥Qup) : ↥Qup ⊕ ↥Qdown)) :=
    continuous_inl.comp hQ
  exact Continuous.subtype_mk hsum (fun t => by
    change baseLocalCutGluing.q (Sum.inl (⟨q t, h0 t⟩ : ↥Qup)) ∈
      (goodBaseChart R).target
    simpa [baseLocalCutGluing] using (goodBaseChart R).map_source t.property)

lemma continuous_bankUpper_interior (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (s : ↥(Ioo (0 : ℝ) 1)) :
    Continuous (fun t : {t : ↥(Ico (0 : ℝ) 1) //
        R.ray.rho t ∈ cutCover R hbd (some (some s))} =>
      bankUpper R hbd (some (some s)) t.val t.property) := by
  let q : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd (some (some s))} →
      ℝ × ℝ := fun t => (interiorChart R hbd s) (R.ray.rho t.val)
  have hq : Continuous q := by
    have hrho : Continuous (fun t : {t : ↥(Ico (0 : ℝ) 1) //
        R.ray.rho t ∈ cutCover R hbd (some (some s))} => R.ray.rho t.val) :=
      R.ray.continuous_rho.comp continuous_subtypeVal
    exact (interiorChart R hbd s).continuousOn_toFun.comp_continuous hrho (fun t => t.property)
  let D := {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd (some (some s))}
  have hq2 : ∀ t : D, (q t).2 = 0 :=
    fun t => (interiorChart_mem_ray_iff R hbd s t.property).mp ⟨t.val, rfl⟩
  have h0 : ∀ t : D, 0 ≤ (q t).2 := fun t => by rw [hq2 t]
  have hfun : (fun t : D => bankUpper R hbd (some (some s)) t.val t.property) =
      (fun t : D => (⟨Sum.inl (⟨q t, h0 t⟩ : ↥SlitUpperHalfPlane), by
        change planeSlitGluing.q (Sum.inl (⟨q t, h0 t⟩ : ↥SlitUpperHalfPlane)) ∈
          (interiorChart R hbd s).target
        simpa [planeSlitGluing_q_inl] using
          (interiorChart R hbd s).map_source t.property⟩ :
          cutY R hbd (some (some s)))) := by
    funext t
    apply Subtype.ext
    rfl
  rw [hfun]
  have hQ : Continuous (fun t : D => (⟨q t, h0 t⟩ : ↥SlitUpperHalfPlane)) :=
    Continuous.subtype_mk hq h0
  have hsum : Continuous (fun t : D =>
      (Sum.inl (⟨q t, h0 t⟩ : ↥SlitUpperHalfPlane) :
        ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) :=
    continuous_inl.comp hQ
  exact Continuous.subtype_mk hsum (fun t => by
    change planeSlitGluing.q (Sum.inl (⟨q t, h0 t⟩ : ↥SlitUpperHalfPlane)) ∈
      (interiorChart R hbd s).target
    simpa [planeSlitGluing_q_inl] using (interiorChart R hbd s).map_source t.property)

lemma continuous_bankUpper_ray (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (hne : i ≠ none) :
    Continuous (fun t : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd i} =>
      bankUpper R hbd i t.val t.property) := by
  cases i with
  | none => exact absurd rfl hne
  | some j =>
      cases j with
      | none => exact continuous_bankUpper_base R hbd
      | some s => exact continuous_bankUpper_interior R hbd s

/-! ### Uniqueness of a correction family -/

lemma xor_cancel_right (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  calc ((a ^^ c) ^^ (b ^^ c)) = (a ^^ (c ^^ (b ^^ c))) := by rw [Bool.xor_assoc]
    _ = (a ^^ (b ^^ (c ^^ c))) := by rw [Bool.xor_left_comm c b c]
    _ = (a ^^ (b ^^ false)) := by rw [Bool.xor_self]
    _ = (a ^^ b) := by rw [Bool.xor_false]

lemma eq_xor_of_eq_xor (a b c : Bool) (h : c = (a ^^ b)) : a = (c ^^ b) := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma dval_chart_indep (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    {f g : (i : CutIndex) → cutY R hbd i → Bool}
    (hf : IsSol R hbd r f) (hg : IsSol R hbd r g)
    {t : ↥(Ico (0 : ℝ) 1)} (ht : (t : ℝ) < r)
    {i j : CutIndex} (hi : R.ray.rho t ∈ cutCover R hbd i)
    (hj : R.ray.rho t ∈ cutCover R hbd j) :
    (f i (bankUpper R hbd i t hi) ^^ g i (bankUpper R hbd i t hi)) =
      (f j (bankUpper R hbd j t hj) ^^ g j (bankUpper R hbd j t hj)) := by
  rcases hf with ⟨hf1, hf2, hf3, hf4⟩
  rcases hg with ⟨hg1, hg2, hg3, hg4⟩
  let yU : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j :=
    ⟨bankUpper R hbd i t hi, by rw [bankUpper_q R hbd i t hi]; exact hj⟩
  have hqU : ((tameLocalCutGluing R hbd i).q yU.val : Z) = R.ray.rho t :=
    bankUpper_q R hbd i t hi
  have hqj : ((tameLocalCutGluing R hbd j).q
      (tameOverlapHomeo R hbd i j yU).val : Z) = R.ray.rho t := by
    rw [tameOverlapHomeo_q_comm R hbd i j yU]; exact hqU
  have hfi := hf3 i j t hi hj yU hqU ht
  have hgi := hg3 i j t hi hj yU hqU ht
  have hdj : (f j (tameOverlapHomeo R hbd i j yU).val ^^
        g j (tameOverlapHomeo R hbd i j yU).val) =
      (f i (bankUpper R hbd i t hi) ^^ g i (bankUpper R hbd i t hi)) := by
    rw [hfi, hgi]
    exact xor_cancel_right _ _ _
  rcases bank_eq_upper_or_lower R hbd j t hj (tameOverlapHomeo R hbd i j yU).val hqj
      with ⟨hup, _⟩ | ⟨hlo, _⟩
  · rw [hup] at hdj
    exact hdj.symm
  · have hfj := hf4 j t hj ht
    have hgj := hg4 j t hj ht
    rw [hlo] at hdj
    have hupper : (f j (bankUpper R hbd j t hj) ^^ g j (bankUpper R hbd j t hj)) =
        (f j (bankLower R hbd j t hj) ^^ g j (bankLower R hbd j t hj)) := by
      rw [hfj, hgj]
    rw [hupper]
    exact hdj.symm

lemma dval_local_const (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    {f g : (i : CutIndex) → cutY R hbd i → Bool}
    (hf : IsSol R hbd r f) (hg : IsSol R hbd r g)
    {i : CutIndex} {t0 : ↥(Ico (0 : ℝ) 1)} (h0 : R.ray.rho t0 ∈ cutCover R hbd i)
    (ht0 : (t0 : ℝ) < r) :
    ∃ U ∈ 𝓝 t0, ∀ (t : ↥(Ico (0 : ℝ) 1)) (ht : R.ray.rho t ∈ cutCover R hbd i),
      t ∈ U → (t : ℝ) < r →
        (f i (bankUpper R hbd i t ht) ^^ g i (bankUpper R hbd i t ht)) =
          (f i (bankUpper R hbd i t0 h0) ^^ g i (bankUpper R hbd i t0 h0)) := by
  rcases hf with ⟨hf1, hf2, hf3, hf4⟩
  rcases hg with ⟨hg1, hg2, hg3, hg4⟩
  have hq0 : ((tameLocalCutGluing R hbd i).q (bankUpper R hbd i t0 h0) : Z) =
      R.ray.rho t0 := bankUpper_q R hbd i t0 h0
  rcases hf1 i t0 (bankUpper R hbd i t0 h0) hq0 ht0 with ⟨Uf, hUf, hfU⟩
  rcases hg1 i t0 (bankUpper R hbd i t0 h0) hq0 ht0 with ⟨Ug, hUg, hgU⟩
  have hne : i ≠ none := ne_none_of_q_eq_rho R hbd hq0
  have hcont : ContinuousAt (fun t : {t : ↥(Ico (0 : ℝ) 1) //
      R.ray.rho t ∈ cutCover R hbd i} => bankUpper R hbd i t.val t.property)
      (⟨t0, h0⟩ : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd i}) :=
    (continuous_bankUpper_ray R hbd i hne).continuousAt
  have hN : (fun t : {t : ↥(Ico (0 : ℝ) 1) //
      R.ray.rho t ∈ cutCover R hbd i} => bankUpper R hbd i t.val t.property) ⁻¹'
        (Uf ∩ Ug) ∈ 𝓝 (⟨t0, h0⟩ :
          {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd i}) :=
    hcont.preimage_mem_nhds (Filter.inter_mem hUf hUg)
  obtain ⟨U, hU, hUsub⟩ := (mem_nhds_subtype (R.ray.rho ⁻¹' cutCover R hbd i)
    (⟨t0, h0⟩ : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd i})
    ((fun t : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd i} =>
      bankUpper R hbd i t.val t.property) ⁻¹' (Uf ∩ Ug))).mp hN
  refine ⟨U, hU, ?_⟩
  intro t ht htU htlt
  have hmemN : bankUpper R hbd i t ht ∈ Uf ∩ Ug :=
    hUsub (by simpa using htU : (⟨t, ht⟩ : {t : ↥(Ico (0 : ℝ) 1) //
      R.ray.rho t ∈ cutCover R hbd i}) ∈ Subtype.val ⁻¹' U)
  have hf' := hfU (bankUpper R hbd i t ht) hmemN.1 t
    (bankUpper_q R hbd i t ht) htlt
  have hg' := hgU (bankUpper R hbd i t ht) hmemN.2 t
    (bankUpper_q R hbd i t ht) htlt
  rw [hf', hg']

/-- The chart-independent value of the side difference of two correction families. -/
@[expose] noncomputable def dVal (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (f g : (i : CutIndex) → cutY R hbd i → Bool) (t : ↥(Ico (0 : ℝ) 1)) : Bool :=
  by
    classical
    exact if h : ∃ i, R.ray.rho t ∈ cutCover R hbd i then
      let i := Classical.choose h
      f i (bankUpper R hbd i t (Classical.choose_spec h)) ^^
        g i (bankUpper R hbd i t (Classical.choose_spec h))
    else false

lemma dVal_eq_of_mem (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    {f g : (i : CutIndex) → cutY R hbd i → Bool}
    (hf : IsSol R hbd r f) (hg : IsSol R hbd r g)
    {t : ↥(Ico (0 : ℝ) 1)} (ht : (t : ℝ) < r)
    {i : CutIndex} (hi : R.ray.rho t ∈ cutCover R hbd i) :
    dVal R hbd f g t = (f i (bankUpper R hbd i t hi) ^^ g i (bankUpper R hbd i t hi)) := by
  classical
  have hex : ∃ i, R.ray.rho t ∈ cutCover R hbd i := ⟨i, hi⟩
  have hd : dVal R hbd f g t =
      (f (Classical.choose hex) (bankUpper R hbd (Classical.choose hex) t
          (Classical.choose_spec hex)) ^^
        g (Classical.choose hex) (bankUpper R hbd (Classical.choose hex) t
          (Classical.choose_spec hex))) := by
    unfold dVal
    rw [dif_pos hex]
  rw [hd]
  exact dval_chart_indep R hbd hf hg ht (Classical.choose_spec hex) hi

lemma dVal_local (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    {f g : (i : CutIndex) → cutY R hbd i → Bool}
    (hf : IsSol R hbd r f) (hg : IsSol R hbd r g)
    {t0 : ↥(Ico (0 : ℝ) 1)} (ht0 : (t0 : ℝ) < r) :
    ∃ U ∈ 𝓝 t0, ∀ t ∈ U, (t : ℝ) < r → dVal R hbd f g t = dVal R hbd f g t0 := by
  obtain ⟨i, hi0⟩ := cutCover_covers R hbd (R.ray.rho t0)
  rcases dval_local_const R hbd hf hg hi0 ht0 with ⟨U, hU, hloc⟩
  have hpre : R.ray.rho ⁻¹' cutCover R hbd i ∈ 𝓝 t0 :=
    ((isOpen_cutCover R hbd i).preimage R.ray.continuous_rho).mem_nhds hi0
  refine ⟨U ∩ _, Filter.inter_mem hU hpre, ?_⟩
  intro t ht htlt
  obtain ⟨htU, hti⟩ := ht
  rw [dVal_eq_of_mem R hbd hf hg htlt hti,
      dVal_eq_of_mem R hbd hf hg ht0 hi0]
  exact hloc t hti htU htlt

lemma isPreconnected_ray_prefix (r : ℝ) :
    IsPreconnected {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) < r} := by
  by_cases hr : r ≤ 0
  · have hempty : {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) < r} = ∅ := by
      ext t
      simp only [mem_setOf_eq, mem_empty_iff_false]
      constructor
      · intro h; linarith [t.property.1, hr]
      · intro h; exact h.elim
    rw [hempty]
    exact isPreconnected_empty
  · have hrpos : 0 < r := lt_of_not_ge hr
    let a : ℝ := min r 1
    have ha0 : 0 < a := lt_min hrpos zero_lt_one
    let g : ↥(Set.Ico (0 : ℝ) a) → ↥(Ico (0 : ℝ) 1) := fun x =>
      (⟨x.val, ⟨x.property.1, lt_of_lt_of_le x.property.2 (min_le_right r 1)⟩⟩ :
        ↥(Ico (0 : ℝ) 1))
    have hgcont : Continuous g :=
      by
        change Continuous (fun x : ↥(Set.Ico (0 : ℝ) a) =>
          (⟨x.val, ⟨x.property.1, lt_of_lt_of_le x.property.2 (min_le_right r 1)⟩⟩ :
            ↥(Ico (0 : ℝ) 1)))
        exact Continuous.subtype_mk (continuous_subtypeVal :
            Continuous (fun x : ↥(Set.Ico (0 : ℝ) a) => (x.val : ℝ)))
          (fun x : ↥(Set.Ico (0 : ℝ) a) => ⟨x.property.1,
            lt_of_lt_of_le x.property.2 (min_le_right r 1)⟩)
    have himg : g '' Set.univ = {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) < r} := by
      ext t
      constructor
      · rintro ⟨x, _, rfl⟩
        change (x.val : ℝ) < r
        exact lt_of_lt_of_le x.property.2 (min_le_left r 1)
      · intro ht
        refine ⟨⟨(t : ℝ), ⟨t.property.1, lt_min ht t.property.2⟩⟩,
          trivial, ?_⟩
        rfl
    rw [← himg]
    have : PreconnectedSpace ↥(Set.Ico (0 : ℝ) a) :=
      isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ico (a := (0 : ℝ)) (b := a))
    exact (PreconnectedSpace.isPreconnected_univ (α := ↥(Set.Ico (0 : ℝ) a))).image g
      hgcont.continuousOn

lemma dVal_eq_false_of_lt (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    (hr : 0 < r) {f g : (i : CutIndex) → cutY R hbd i → Bool}
    (hf : IsSol R hbd r f) (hg : IsSol R hbd r g)
    {t : ↥(Ico (0 : ℝ) 1)} (ht : (t : ℝ) < r) : dVal R hbd f g t = false := by
  let S : Set ↥(Ico (0 : ℝ) 1) := {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) < r}
  let A : Set ↥(Ico (0 : ℝ) 1) :=
    {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) < r ∧ dVal R hbd f g t = false}
  let B : Set ↥(Ico (0 : ℝ) 1) :=
    {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) < r ∧ dVal R hbd f g t = true}
  have hIpre : IsPreconnected S := isPreconnected_ray_prefix r
  have hIopen : IsOpen S := isOpen_Iio.preimage continuous_subtypeVal
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t0 ht0
    rcases dVal_local R hbd hf hg ht0.1 with ⟨U, hU, hloc⟩
    have hU' : U ∩ S ∈ 𝓝 t0 := Filter.inter_mem hU (hIopen.mem_nhds ht0.1)
    refine Filter.mem_of_superset hU' ?_
    intro t htm
    obtain ⟨htU, htI⟩ := htm
    exact ⟨htI, by rw [hloc t htU htI, ht0.2]⟩
  have hBopen : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro t0 ht0
    rcases dVal_local R hbd hf hg ht0.1 with ⟨U, hU, hloc⟩
    have hU' : U ∩ S ∈ 𝓝 t0 := Filter.inter_mem hU (hIopen.mem_nhds ht0.1)
    refine Filter.mem_of_superset hU' ?_
    intro t htm
    obtain ⟨htU, htI⟩ := htm
    exact ⟨htI, by rw [hloc t htU htI, ht0.2]⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro t htA htB
    have h1 : dVal R hbd f g t = false := htA.2
    have h2 : dVal R hbd f g t = true := htB.2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hcover : S ⊆ A ∪ B := by
    intro t htI
    cases h : dVal R hbd f g t
    · exact Or.inl ⟨htI, h⟩
    · exact Or.inr ⟨htI, h⟩
  have hAne : (S ∩ A).Nonempty := by
    let t0 : ↥(Ico (0 : ℝ) 1) := ⟨0, ⟨le_rfl, zero_lt_one⟩⟩
    have ht0I : t0 ∈ S := by simpa [S, t0] using hr
    have hbase0 : R.ray.rho t0 ∈ cutCover R hbd (some none) := by
      change R.ray.rho t0 ∈ (goodBaseChart R).source
      rw [show R.ray.rho t0 = p from R.ray.rho_zero]
      exact goodBaseChart_p_mem R
    have hd0 : dVal R hbd f g t0 = false := by
      rw [dVal_eq_of_mem R hbd hf hg ht0I hbase0]
      have hq0 : ((tameLocalCutGluing R hbd (some none)).q
          (bankUpper R hbd (some none) t0 hbase0) : Z) = R.ray.rho t0 :=
        bankUpper_q R hbd (some none) t0 hbase0
      rw [hf.2.1 t0 (bankUpper R hbd (some none) t0 hbase0) hq0 ht0I,
          hg.2.1 t0 (bankUpper R hbd (some none) t0 hbase0) hq0 ht0I]
      rfl
    exact ⟨t0, ht0I, ⟨ht0I, hd0⟩⟩
  have hsub : S ⊆ A := hIpre.subset_left_of_subset_union hAopen hBopen hdisj hcover hAne
  exact (hsub ht).2

lemma eq_of_isSol (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    (hr : 0 < r) {f g : (i : CutIndex) → cutY R hbd i → Bool}
    (hf : IsSol R hbd r f) (hg : IsSol R hbd r g)
    {i : CutIndex} {t : ↥(Ico (0 : ℝ) 1)} {y : cutY R hbd i}
    (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t) (ht : (t : ℝ) < r) :
    f i y = g i y := by
  have hi : R.ray.rho t ∈ cutCover R hbd i := by
    rw [← hy]; exact q_mem_cutCover R hbd i y
  have hd : dVal R hbd f g t = false := dVal_eq_false_of_lt R hbd hr hf hg ht
  have hd' := dVal_eq_of_mem R hbd hf hg ht hi
  have hup : (f i (bankUpper R hbd i t hi) ^^ g i (bankUpper R hbd i t hi)) = false := by
    rw [← hd']; exact hd
  have hfg_up : f i (bankUpper R hbd i t hi) = g i (bankUpper R hbd i t hi) := by
    cases hfa : f i (bankUpper R hbd i t hi) <;>
      cases hga : g i (bankUpper R hbd i t hi) <;> simp_all
  rcases bank_eq_upper_or_lower R hbd i t hi y hy with ⟨hyeq, _⟩ | ⟨hyeq, _⟩
  · rw [hyeq]; exact hfg_up
  · have hf4 := hf.2.2.2 i t hi ht
    have hg4 := hg.2.2.2 i t hi ht
    rw [hyeq, ← hf4, ← hg4]
    exact hfg_up

/-! ### Local invertibility of the ray parameter -/

lemma isCompact_ray_le {R0 : ℝ} (hR0 : R0 < 1) :
    IsCompact {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ R0} := by
  let g : ↥(Set.Icc (0 : ℝ) R0) → ↥(Ico (0 : ℝ) 1) := fun x =>
    (⟨x.val, ⟨x.property.1, lt_of_le_of_lt x.property.2 hR0⟩⟩ : ↥(Ico (0 : ℝ) 1))
  have hgcont : Continuous g := by
    change Continuous (fun x : ↥(Set.Icc (0 : ℝ) R0) =>
      (⟨x.val, ⟨x.property.1, lt_of_le_of_lt x.property.2 hR0⟩⟩ : ↥(Ico (0 : ℝ) 1)))
    exact Continuous.subtype_mk (continuous_subtypeVal :
        Continuous (fun x : ↥(Set.Icc (0 : ℝ) R0) => (x.val : ℝ)))
      (fun x : ↥(Set.Icc (0 : ℝ) R0) => ⟨x.property.1,
        lt_of_le_of_lt x.property.2 hR0⟩)
  have hIcc : IsCompact (Set.Icc (0 : ℝ) R0) := isCompact_Icc
  have : CompactSpace ↥(Set.Icc (0 : ℝ) R0) := isCompact_iff_compactSpace.mp hIcc
  have himg : g '' Set.univ = {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ R0} := by
    ext t
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.property.2
    · intro ht
      refine ⟨⟨t.val, ⟨t.property.1, ht⟩⟩, trivial, ?_⟩
      rfl
  rw [← himg]
  exact isCompact_univ.image hgcont

lemma isClosedMap_rho (R : TameBoundaryRay Z bd p) :
    IsClosedMap R.ray.rho := by
  intro C hC
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨K, hKcompact, hKnhds⟩ := exists_compact_mem_nhds z
  obtain ⟨R0, hR0, hesc⟩ := R.ray.escapes K hKcompact
  let Cb : Set ↥(Ico (0 : ℝ) 1) := C ∩ {t | (t : ℝ) ≤ R0}
  have hCbclosed : IsClosed Cb :=
    hC.inter (isClosed_le continuous_subtypeVal continuous_const)
  have hCbcomp : IsCompact Cb :=
    (isCompact_ray_le hR0).of_isClosed_subset hCbclosed (fun t ht => ht.2)
  have himgclosed : IsClosed (R.ray.rho '' Cb) :=
    (hCbcomp.image R.ray.continuous_rho).isClosed
  have hKsub : R.ray.rho '' C ∩ K ⊆ R.ray.rho '' Cb := by
    rintro x ⟨⟨t, htC, rfl⟩, htK⟩
    have htle : (t : ℝ) ≤ R0 := by
      by_contra hgt
      exact hesc t (lt_of_not_ge hgt) htK
    exact ⟨t, ⟨htC, htle⟩, rfl⟩
  have hzcl : z ∈ closure (R.ray.rho '' Cb) := by
    rw [mem_closure_iff]
    intro o ho hzo
    obtain ⟨V, hVK, hVopen, hzV⟩ := mem_nhds_iff.mp hKnhds
    obtain ⟨x, ⟨hxo, hxV⟩, hxC⟩ :=
      mem_closure_iff.mp hz (o ∩ V) (ho.inter hVopen) ⟨hzo, hzV⟩
    have hxK : x ∈ K := hVK hxV
    have hxCb : x ∈ R.ray.rho '' Cb := hKsub ⟨hxC, hxK⟩
    rcases hxCb with ⟨t, htCb, rfl⟩
    exact ⟨R.ray.rho t, hxo, ⟨t, htCb, rfl⟩⟩
  have hzCb : z ∈ R.ray.rho '' Cb := himgclosed.closure_subset hzcl
  rcases hzCb with ⟨t, ht, rfl⟩
  exact ⟨t, ht.1, rfl⟩

lemma ray_local_inverse (R : TameBoundaryRay Z bd p) (t0 : ↥(Ico (0 : ℝ) 1)) :
    ∀ V ∈ 𝓝 t0, ∃ U ∈ 𝓝 (R.ray.rho t0), ∀ t : ↥(Ico (0 : ℝ) 1),
      R.ray.rho t ∈ U → t ∈ V := by
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let C : Set ↥(Ico (0 : ℝ) 1) := {t | ε ≤ dist t t0}
  have hCclosed : IsClosed C :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hclosed : IsClosed (R.ray.rho '' C) := isClosedMap_rho R C hCclosed
  let U : Set Z := (R.ray.rho '' C)ᶜ
  have ht0U : R.ray.rho t0 ∈ U := by
    intro hmem
    rcases hmem with ⟨t, htC, hρt⟩
    have hdist : ε ≤ dist t t0 := htC
    have hst : t = t0 := R.ray.injective hρt
    rw [hst] at hdist
    simp [dist_self] at hdist
    linarith
  refine ⟨U, hclosed.isOpen_compl.mem_nhds ht0U, ?_⟩
  intro t htU
  by_contra htV
  have hdist : ε ≤ dist t t0 := by
    by_contra hlt
    exact htV (hball (by rw [Metric.mem_ball]; exact lt_of_not_ge hlt))
  exact htU ⟨t, hdist, rfl⟩

lemma isPreconnected_ray_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsPreconnected {t : ↥(Ico (0 : ℝ) 1) | a < (t : ℝ) ∧ (t : ℝ) < b} := by
  let g : ↥(Set.Ioo a b) → ↥(Ico (0 : ℝ) 1) := fun x =>
    (⟨x.val, ⟨le_of_lt (lt_of_le_of_lt ha x.property.1), lt_of_lt_of_le x.property.2 hb⟩⟩ :
      ↥(Ico (0 : ℝ) 1))
  have hgcont : Continuous g := by
    change Continuous (fun x : ↥(Set.Ioo a b) =>
      (⟨x.val, ⟨le_of_lt (lt_of_le_of_lt ha x.property.1), lt_of_lt_of_le x.property.2 hb⟩⟩ :
        ↥(Ico (0 : ℝ) 1)))
    exact Continuous.subtype_mk (continuous_subtypeVal :
        Continuous (fun x : ↥(Set.Ioo a b) => (x.val : ℝ)))
      (fun x : ↥(Set.Ioo a b) => ⟨le_of_lt (lt_of_le_of_lt ha x.property.1),
        lt_of_lt_of_le x.property.2 hb⟩)
  have himg : g '' Set.univ = {t : ↥(Ico (0 : ℝ) 1) | a < (t : ℝ) ∧ (t : ℝ) < b} := by
    ext t
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.property
    · intro ht
      refine ⟨⟨t.val, ht⟩, trivial, ?_⟩
      rfl
  rw [← himg]
  have : PreconnectedSpace ↥(Set.Ioo a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact (PreconnectedSpace.isPreconnected_univ (α := ↥(Set.Ioo a b))).image g hgcont.continuousOn

lemma preconnected_eq_of_locally_const {α : Type*} [TopologicalSpace α]
    {s : Set α} (hsopen : IsOpen s) (hsp : IsPreconnected s) {g : α → Bool}
    (hloc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ s → g y = g x)
    {x0 x : α} (hx0 : x0 ∈ s) (hx : x ∈ s) : g x = g x0 := by
  classical
  let A : Set α := {z | z ∈ s ∧ g z = g x0}
  let B : Set α := {z | z ∈ s ∧ g z ≠ g x0}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hloc z hz.1 with ⟨U, hU, hg⟩
    refine Filter.mem_of_superset (Filter.inter_mem hU (hsopen.mem_nhds hz.1)) ?_
    intro y hy
    exact ⟨hy.2, by rw [hg y hy.1 hy.2, hz.2]⟩
  have hBopen : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hloc z hz.1 with ⟨U, hU, hg⟩
    refine Filter.mem_of_superset (Filter.inter_mem hU (hsopen.mem_nhds hz.1)) ?_
    intro y hy
    exact ⟨hy.2, by rw [hg y hy.1 hy.2]; exact hz.2⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    exact hzB.2 hzA.2
  have hcover : s ⊆ A ∪ B := by
    intro z hz
    by_cases h : g z = g x0
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hAne : (s ∩ A).Nonempty := ⟨x0, hx0, ⟨hx0, rfl⟩⟩
  have hsub : s ⊆ A := hsp.subset_left_of_subset_union hAopen hBopen hdisj hcover hAne
  exact (hsub hx).2

lemma bankFlip_self (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hcoc : BankFlipCocycle R hbd) (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1))
    (hi : R.ray.rho t ∈ cutCover R hbd i) :
    bankFlip R hbd i i t hi hi = false :=
  hcoc.1 i t hi

lemma bankFlip_symm (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hcoc : BankFlipCocycle R hbd) (i j : CutIndex) (t : ↥(Ico (0 : ℝ) 1))
    (hi : R.ray.rho t ∈ cutCover R hbd i) (hj : R.ray.rho t ∈ cutCover R hbd j) :
    bankFlip R hbd i j t hi hj = bankFlip R hbd j i t hj hi := by
  have h := hcoc.2 i j i t hi hj hi
  rw [hcoc.1 i t hi] at h
  cases h1 : bankFlip R hbd i j t hi hj <;>
    cases h2 : bankFlip R hbd j i t hj hi <;> simp_all

lemma bankFlip_local_y (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hloc : BankFlipLocal R hbd) {i j : CutIndex} {t : ↥(Ico (0 : ℝ) 1)}
    (hi : R.ray.rho t ∈ cutCover R hbd i) (hj : R.ray.rho t ∈ cutCover R hbd j)
    {y : cutY R hbd i} (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t) :
    ∃ U ∈ 𝓝 y, ∀ y' ∈ U, ∀ (t' : ↥(Ico (0 : ℝ) 1))
      (hi' : R.ray.rho t' ∈ cutCover R hbd i) (hj' : R.ray.rho t' ∈ cutCover R hbd j),
      ((tameLocalCutGluing R hbd i).q y' : Z) = R.ray.rho t' →
      bankFlip R hbd i j t' hi' hj' = bankFlip R hbd i j t hi hj := by
  rcases hloc i j t hi hj with ⟨V, hV, hflip⟩
  obtain ⟨W, hWV, hWopen, hρW⟩ := mem_nhds_iff.mp hV
  have hcont : ContinuousAt ((tameLocalCutGluing R hbd i).q) y :=
    (tameLocalCutGluing R hbd i).q.continuous.continuousAt
  have hU : ((tameLocalCutGluing R hbd i).q) ⁻¹'
      ((Subtype.val : cutCover R hbd i → Z) ⁻¹' W) ∈ 𝓝 y :=
    hcont.preimage_mem_nhds (by
      have hmem : (((tameLocalCutGluing R hbd i).q y : Z) ∈ W) := by rw [hy]; exact hρW
      exact (hWopen.preimage continuous_subtypeVal).mem_nhds hmem)
  refine ⟨_, hU, ?_⟩
  intro y' hy' t' hi' hj' hy'' 
  have hmem' : R.ray.rho t' ∈ W := by rw [← hy'']; exact hy'
  exact hflip t' hi' hj' (hWV hmem')

lemma bankFlip_local (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    BankFlipLocal R hbd := by
  classical
  intro i j t hi hj
  let S : Set ↥(Ico (0 : ℝ) 1) :=
    {t : ↥(Ico (0 : ℝ) 1) | R.ray.rho t ∈ cutCover R hbd i ∧
      R.ray.rho t ∈ cutCover R hbd j}
  have hSopen : IsOpen S :=
    ((isOpen_cutCover R hbd i).preimage R.ray.continuous_rho).inter
      ((isOpen_cutCover R hbd j).preimage R.ray.continuous_rho)
  have hne : i ≠ none := by
    intro h
    subst h
    exact hi ⟨t, rfl⟩
  let up : ↥S → cutY R hbd i := fun s => bankUpper R hbd i s.val s.property.1
  have hup : Continuous up := by
    have hπ : Continuous (fun s : ↥S =>
        (⟨s.val, s.property.1⟩ : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd i})) :=
      Continuous.subtype_mk continuous_subtypeVal (fun s => s.property.1)
    exact (continuous_bankUpper_ray R hbd i hne).comp hπ
  let ov : ↥S → Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j :=
    fun s => ⟨up s, by rw [bankUpper_q R hbd i s.val s.property.1]; exact s.property.2⟩
  have hov : Continuous ov :=
    Continuous.subtype_mk hup (fun s => by
      rw [bankUpper_q R hbd i s.val s.property.1]; exact s.property.2)
  have hmap : Continuous (fun s : ↥S => (tameOverlapHomeo R hbd i j (ov s)).val) :=
    continuous_subtypeVal.comp ((tameOverlapHomeo R hbd i j).continuous.comp hov)
  have hside : Continuous (fun s : ↥S =>
      tameSide R hbd j (tameOverlapHomeo R hbd i j (ov s)).val) :=
    (continuous_tameSide_cutY R hbd j).comp hmap
  have hflip : Continuous (fun s : ↥S =>
      bankFlip R hbd i j s.val s.property.1 s.property.2) := by
    have hcompose : Continuous (fun s : ↥S =>
        !(tameSide R hbd j (tameOverlapHomeo R hbd i j (ov s)).val)) :=
      (continuous_of_discreteTopology :
        Continuous (fun b : Bool => !b)).comp hside
    exact hcompose
  let t0 : ↥S := ⟨t, hi, hj⟩
  have hpre : (fun s : ↥S => bankFlip R hbd i j s.val s.property.1 s.property.2) ⁻¹'
      {bankFlip R hbd i j t hi hj} ∈ 𝓝 t0 :=
    (isOpen_discrete {bankFlip R hbd i j t hi hj}).preimage hflip |>.mem_nhds rfl
  obtain ⟨V, hV, hVsub⟩ :=
    (mem_nhds_subtype S t0
      ((fun s : ↥S => bankFlip R hbd i j s.val s.property.1 s.property.2) ⁻¹'
        {bankFlip R hbd i j t hi hj})).mp hpre
  rcases ray_local_inverse R t V hV with ⟨VZ, hVZ, hinv⟩
  refine ⟨VZ, hVZ, ?_⟩
  intro t' hi' hj' ht'Z
  have ht'V : t' ∈ V := hinv t' ht'Z
  have hmem : (⟨t', hi', hj'⟩ : ↥S) ∈ Subtype.val ⁻¹' V := by simpa using ht'V
  have hval := hVsub hmem
  simpa [Set.mem_singleton_iff] using hval

lemma upper_mem_closure_offCut_base (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {t : ↥(Ico (0 : ℝ) 1)} (hi : R.ray.rho t ∈ cutCover R hbd (some none))
    (htpos : 0 < (t : ℝ)) :
    bankUpper R hbd (some none) t hi ∈
      closure {y : cutY R hbd (some none) |
        ((tameLocalCutGluing R hbd (some none)).q y : Z) ∉ tameCutS R} := by
  classical
  let z := R.ray.rho t
  let q0 : HalfPlaneModel := (goodBaseChart R) z
  have hq0tgt : q0 ∈ (goodBaseChart R).target := (goodBaseChart R).map_source hi
  have hq0coord := goodBaseChart_ray_coord R t hi
  have hq0x : q0.val.1 = (t : ℝ) := hq0coord.1
  have hq0y : q0.val.2 = 0 := hq0coord.2
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (goodBaseChart R).open_target q0 hq0tgt
  let zeroK : ↥(Ico (0 : ℝ) δ) := ⟨0, ⟨le_rfl, hδ⟩⟩
  let p : ℝ → HalfPlaneModel := fun x => ⟨(q0.val.1, x), q0.property⟩
  have hp0 : p 0 = q0 := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · simp [p, hq0y]
  have hpcont : Continuous p :=
    Continuous.subtype_mk
      (Continuous.prodMk continuous_const continuous_id) (fun _ => q0.property)
  have hptgt : ∀ x : ↥(Ico (0 : ℝ) δ), p x.val ∈ (goodBaseChart R).target := by
    intro x
    apply hball
    rw [Metric.mem_ball]
    have hdist : dist (p x.val) q0 = x.val := by
      rw [Subtype.dist_eq, Prod.dist_eq]
      have h1 : dist (p x.val).val.1 q0.val.1 = 0 := by simp [p]
      have h2 : dist (p x.val).val.2 q0.val.2 = x.val := by
        change dist (x.val : ℝ) (q0.val.2) = x.val
        rw [hq0y, Real.dist_eq, sub_zero, abs_of_nonneg x.property.1]
      rw [h1, h2, max_eq_right x.property.1]
    rw [hdist]
    exact x.property.2
  let Y : ↥(Ico (0 : ℝ) δ) → cutY R hbd (some none) := fun x =>
    ⟨Sum.inl ⟨p x.val, by
        change 0 ≤ (p x.val).val.2
        exact x.property.1⟩, by
      change baseLocalCutGluing.q (Sum.inl ⟨p x.val, _⟩) ∈ (goodBaseChart R).target
      simpa [baseLocalCutGluing] using hptgt x⟩
  have hYcont : Continuous Y := by
    have hp : Continuous (fun x : ↥(Ico (0 : ℝ) δ) => p x.val) :=
      hpcont.comp continuous_subtypeVal
    have hQ : Continuous (fun x : ↥(Ico (0 : ℝ) δ) =>
        (⟨p x.val, by change 0 ≤ (p x.val).val.2; exact x.property.1⟩ : ↥Qup)) :=
      Continuous.subtype_mk hp (fun x => by change 0 ≤ (p x.val).val.2; exact x.property.1)
    have hsum : Continuous (fun x : ↥(Ico (0 : ℝ) δ) =>
        (Sum.inl (⟨p x.val, by change 0 ≤ (p x.val).val.2; exact x.property.1⟩ : ↥Qup) :
          ↥Qup ⊕ ↥Qdown)) :=
      continuous_inl.comp hQ
    exact Continuous.subtype_mk hsum (fun x => by
      change baseLocalCutGluing.q (Sum.inl ⟨p x.val, _⟩) ∈ (goodBaseChart R).target
      simpa [baseLocalCutGluing] using hptgt x)
  have hY0 : Y zeroK = bankUpper R hbd (some none) t hi := by
    apply Subtype.ext
    apply congrArg Sum.inl
    apply Subtype.ext
    exact hp0
  have hoff : ∀ x : ↥(Ico (0 : ℝ) δ), 0 < x.val →
      ((tameLocalCutGluing R hbd (some none)).q (Y x) : Z) ∉ tameCutS R := by
    intro x hx
    have hsrc : (goodBaseChart R).symm (p x.val) ∈ (goodBaseChart R).source :=
      (goodBaseChart R).map_target (hptgt x)
    have hqeq : ((tameLocalCutGluing R hbd (some none)).q (Y x) : Z) =
        (goodBaseChart R).symm (p x.val) := by
      rw [tameLocalCutGluing_q_eq R hbd (some none), cutGluing_base_q_apply R hbd]
      rfl
    have hnotray : (goodBaseChart R).symm (p x.val) ∉ range R.ray.rho := by
      intro hmem
      have hchart := (goodBaseChart_mem_ray_iff R hsrc).mp hmem
      rw [(goodBaseChart R).right_inv (hptgt x)] at hchart
      have : x.val = 0 := hchart
      linarith
    have hnotbd : (goodBaseChart R).symm (p x.val) ∉ bd := by
      intro hbdmem
      have hchart := (goodBaseChart_mem_bd_iff R hsrc).mp hbdmem
      rw [(goodBaseChart R).right_inv (hptgt x)] at hchart
      have hx0 : (t : ℝ) = 0 := by
        have : q0.val.1 = 0 := hchart
        rw [hq0x] at this
        exact this
      linarith
    intro hmem
    rw [hqeq] at hmem
    rcases hmem with hray | hbdmem
    · exact hnotray hray
    · exact hnotbd hbdmem
  rw [mem_closure_iff]
  intro O hO hOupper
  have hOupperY : Y zeroK ∈ O := by rwa [hY0]
  have hpre : Y ⁻¹' O ∈ 𝓝 zeroK :=
    hYcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hOupperY)
  obtain ⟨U, hU, hUsub⟩ :=
    (mem_nhds_subtype (Set.Ico (0 : ℝ) δ) zeroK
      (Y ⁻¹' O)).mp hpre
  obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
  let x : ℝ := min (ε / 2) (δ / 2)
  have hxpos : 0 < x := lt_min (by linarith) (by linarith)
  have hxlt : x < δ := by
    have := min_le_right (ε / 2) (δ / 2)
    linarith
  have hxU : x ∈ U := by
    apply hballU
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxpos]
    have := min_le_left (ε / 2) (δ / 2)
    linarith
  have hxK : x ∈ Set.Ico (0 : ℝ) δ := ⟨le_of_lt hxpos, hxlt⟩
  refine ⟨Y ⟨x, hxK⟩, ?_, ?_⟩
  · exact hUsub (by simpa using hxU : (⟨x, hxK⟩ : ↥(Ico (0 : ℝ) δ)) ∈
      Subtype.val ⁻¹' U)
  · exact hoff ⟨x, hxK⟩ hxpos

lemma upper_mem_closure_offCut_int (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (s : ↥(Ioo (0 : ℝ) 1)) {t : ↥(Ico (0 : ℝ) 1)}
    (hi : R.ray.rho t ∈ cutCover R hbd (some (some s)))
    (htpos : 0 < (t : ℝ)) :
    bankUpper R hbd (some (some s)) t hi ∈
      closure {y : cutY R hbd (some (some s)) |
        ((tameLocalCutGluing R hbd (some (some s))).q y : Z) ∉ tameCutS R} := by
  classical
  let z := R.ray.rho t
  let q0 : ℝ × ℝ := (interiorChart R hbd s) z
  have hq0tgt : q0 ∈ (interiorChart R hbd s).target := (interiorChart R hbd s).map_source hi
  have hq0y : q0.2 = 0 := (interiorChart_mem_ray_iff R hbd s hi).mp ⟨t, rfl⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (interiorChart R hbd s).open_target q0 hq0tgt
  let zeroK : ↥(Ico (0 : ℝ) δ) := ⟨0, ⟨le_rfl, hδ⟩⟩
  let p : ℝ → ℝ × ℝ := fun x => (q0.1, x)
  have hp0 : p 0 = q0 := by
    apply Prod.ext
    · rfl
    · simp [p, hq0y]
  have hpcont : Continuous p := continuous_const.prodMk continuous_id
  have hptgt : ∀ x : ↥(Ico (0 : ℝ) δ), p x.val ∈ (interiorChart R hbd s).target := by
    intro x
    apply hball
    rw [Metric.mem_ball]
    have hdist : dist (p x.val) q0 = x.val := by
      rw [Prod.dist_eq]
      have h1 : dist (p x.val).1 q0.1 = 0 := by simp [p]
      have h2 : dist (p x.val).2 q0.2 = x.val := by
        change dist (x.val : ℝ) q0.2 = x.val
        rw [hq0y, Real.dist_eq, sub_zero, abs_of_nonneg x.property.1]
      rw [h1, h2, max_eq_right x.property.1]
    rw [hdist]
    exact x.property.2
  let Y : ↥(Ico (0 : ℝ) δ) → cutY R hbd (some (some s)) := fun x =>
    mkUpperSlit (p x.val) (hptgt x) (by
      change 0 ≤ x.val
      exact x.property.1)
  have hYcont : Continuous Y := by
    have hp : Continuous (fun x : ↥(Ico (0 : ℝ) δ) => p x.val) :=
      hpcont.comp continuous_subtypeVal
    exact continuous_mkUpperSlit hp (fun x => hptgt x) (fun x => by
      change 0 ≤ x.val
      exact x.property.1)
  have hY0 : Y zeroK = bankUpper R hbd (some (some s)) t hi := by
    apply Subtype.ext
    apply congrArg Sum.inl
    apply Subtype.ext
    exact hp0
  have hoff : ∀ x : ↥(Ico (0 : ℝ) δ), 0 < x.val →
      ((tameLocalCutGluing R hbd (some (some s))).q (Y x) : Z) ∉ tameCutS R := by
    intro x hx
    have hsrc : (interiorChart R hbd s).symm (p x.val) ∈ (interiorChart R hbd s).source :=
      (interiorChart R hbd s).map_target (hptgt x)
    have hqeq : ((tameLocalCutGluing R hbd (some (some s))).q (Y x) : Z) =
        (interiorChart R hbd s).symm (p x.val) := by
      rw [tameLocalCutGluing_q_eq R hbd (some (some s)), cutGluing_int_q_apply R hbd s]
      rfl
    have hnotray : (interiorChart R hbd s).symm (p x.val) ∉ range R.ray.rho := by
      intro hmem
      have hchart := (interiorChart_mem_ray_iff R hbd s hsrc).mp hmem
      rw [(interiorChart R hbd s).right_inv (hptgt x)] at hchart
      have : x.val = 0 := hchart
      linarith
    have hnotbd : (interiorChart R hbd s).symm (p x.val) ∉ bd :=
      interiorChart_avoid_bd R hbd s hsrc
    intro hmem
    rw [hqeq] at hmem
    rcases hmem with hray | hbdmem
    · exact hnotray hray
    · exact hnotbd hbdmem
  rw [mem_closure_iff]
  intro O hO hOupper
  have hOupperY : Y zeroK ∈ O := by rwa [hY0]
  have hpre : Y ⁻¹' O ∈ 𝓝 zeroK :=
    hYcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hOupperY)
  obtain ⟨U, hU, hUsub⟩ :=
    (mem_nhds_subtype (Set.Ico (0 : ℝ) δ) zeroK (Y ⁻¹' O)).mp hpre
  obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
  let x : ℝ := min (ε / 2) (δ / 2)
  have hxpos : 0 < x := lt_min (by linarith) (by linarith)
  have hxlt : x < δ := by
    have := min_le_right (ε / 2) (δ / 2)
    linarith
  have hxU : x ∈ U := by
    apply hballU
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxpos]
    have := min_le_left (ε / 2) (δ / 2)
    linarith
  have hxK : x ∈ Set.Ico (0 : ℝ) δ := ⟨le_of_lt hxpos, hxlt⟩
  refine ⟨Y ⟨x, hxK⟩, ?_, ?_⟩
  · exact hUsub (by simpa using hxU : (⟨x, hxK⟩ : ↥(Ico (0 : ℝ) δ)) ∈
      Subtype.val ⁻¹' U)
  · exact hoff ⟨x, hxK⟩ hxpos

lemma upper_mem_closure_offCut (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) {t : ↥(Ico (0 : ℝ) 1)}
    (hi : R.ray.rho t ∈ cutCover R hbd i) (htpos : 0 < (t : ℝ)) :
    bankUpper R hbd i t hi ∈
      closure {y : cutY R hbd i |
        ((tameLocalCutGluing R hbd i).q y : Z) ∉ tameCutS R} := by
  cases i with
  | none => exact absurd ⟨t, rfl⟩ hi
  | some j =>
      cases j with
      | none => exact upper_mem_closure_offCut_base R hbd hi htpos
      | some s => exact upper_mem_closure_offCut_int R hbd s hi htpos




lemma bool_cocycle'' (a b : Bool) : ((!b) = ((!a) ^^ (a ^^ b))) := by
  cases a <;> cases b <;> rfl

lemma eq_base_of_mem_zero (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {i : CutIndex}
    (hi : R.ray.rho (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈
      cutCover R hbd i) : i = some none := by
  cases i with
  | none => exact absurd ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, rfl⟩ hi
  | some j =>
      cases j with
      | none => rfl
      | some s =>
          exfalso
          have hnot := interiorChart_avoid_bd R hbd s hi
          have hp : R.ray.rho (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) = p :=
            R.ray.rho_zero
          have hpb : R.ray.rho (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈ bd := by
            rw [R.ray.rho_zero]
            exact R.hp
          exact hnot hpb

end
end TauCeti
