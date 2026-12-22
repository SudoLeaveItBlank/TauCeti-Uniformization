/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.PlaneSlitSide

/-!
# Plane slit banks and the lifted map

Side-sign infrastructure for the plane slit lift: the two closed banks of the plane slit model,
the upper and lower bank lifts, their continuity and their evaluation lemmas.
-/

public section

open Set Topology Filter

namespace TauCeti
noncomputable section

variable {U V : Set (ℝ × ℝ)}

/-! ### Banks of the plane slit model -/

/-- The upper closed bank of the plane slit source over `U`. -/
abbrev UpperBank (U : Set (ℝ × ℝ)) : Type := ↥(SlitUpperHalfPlane ∩ U)

/-- The lower closed bank of the plane slit source over `U`. -/
abbrev LowerBank (U : Set (ℝ × ℝ)) : Type := ↥(SlitLowerHalfPlane ∩ U)

/-- The plane slit source over `U`. -/
abbrev PlaneSlit (U : Set (ℝ × ℝ)) : Type := ↥(planeSlitMap ⁻¹' U)

@[expose] def upperBankToU (p : UpperBank U) : ↥U := ⟨p.val, p.property.2⟩

@[expose] def lowerBankToU (p : LowerBank U) : ↥U := ⟨p.val, p.property.2⟩

lemma continuous_upperBankToU : Continuous (upperBankToU : UpperBank U → ↥U) :=
  Continuous.subtype_mk continuous_subtypeVal (fun p => p.property.2)

lemma continuous_lowerBankToU : Continuous (lowerBankToU : LowerBank U → ↥U) :=
  Continuous.subtype_mk continuous_subtypeVal (fun p => p.property.2)

lemma continuous_upperBank_snd (e : ↥U ≃ₜ ↥V) :
    Continuous (fun p : UpperBank U => (e (upperBankToU p)).val.2) :=
  continuous_snd.comp (continuous_subtypeVal.comp
    (e.continuous.comp continuous_upperBankToU))

lemma continuous_lowerBank_snd (e : ↥U ≃ₜ ↥V) :
    Continuous (fun p : LowerBank U => (e (lowerBankToU p)).val.2) :=
  continuous_snd.comp (continuous_subtypeVal.comp
    (e.continuous.comp continuous_lowerBankToU))

lemma continuous_planeSlitMap :
    Continuous (planeSlitMap : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) :=
  continuous_sumElim.mpr ⟨continuous_subtypeVal, continuous_subtypeVal⟩

/-- Constructor for the upper bank of a plane slit space. -/
@[expose] def mkUpperSlit {V : Set (ℝ × ℝ)} (z : ℝ × ℝ) (hz : z ∈ V) (h : 0 ≤ z.2) :
    PlaneSlit V :=
  ⟨Sum.inl ⟨z, h⟩, by simpa [planeSlitMap] using hz⟩

/-- Constructor for the lower bank of a plane slit space. -/
@[expose] def mkLowerSlit {V : Set (ℝ × ℝ)} (z : ℝ × ℝ) (hz : z ∈ V) (h : z.2 ≤ 0) :
    PlaneSlit V :=
  ⟨Sum.inr ⟨z, h⟩, by simpa [planeSlitMap] using hz⟩

@[simp] lemma planeSlitMap_mkUpperSlit {V : Set (ℝ × ℝ)} (z : ℝ × ℝ) (hz : z ∈ V)
    (h : 0 ≤ z.2) : planeSlitMap (mkUpperSlit z hz h).val = z := by
  simp [mkUpperSlit, planeSlitMap]

@[simp] lemma planeSlitMap_mkLowerSlit {V : Set (ℝ × ℝ)} (z : ℝ × ℝ) (hz : z ∈ V)
    (h : z.2 ≤ 0) : planeSlitMap (mkLowerSlit z hz h).val = z := by
  simp [mkLowerSlit, planeSlitMap]

lemma continuous_mkUpperSlit {X : Type*} [TopologicalSpace X] {V : Set (ℝ × ℝ)}
    {z : X → ℝ × ℝ} (hz : Continuous z) (hV : ∀ x, z x ∈ V) (hup : ∀ x, 0 ≤ (z x).2) :
    Continuous (fun x => mkUpperSlit (z x) (hV x) (hup x)) := by
  have h1 : Continuous
      (fun x => (Sum.inl ⟨z x, hup x⟩ : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) :=
    continuous_inl.comp (hz.subtype_mk hup)
  exact h1.subtype_mk (fun x => by simpa [planeSlitMap] using hV x)

lemma continuous_mkLowerSlit {X : Type*} [TopologicalSpace X] {V : Set (ℝ × ℝ)}
    {z : X → ℝ × ℝ} (hz : Continuous z) (hV : ∀ x, z x ∈ V) (hlo : ∀ x, (z x).2 ≤ 0) :
    Continuous (fun x => mkLowerSlit (z x) (hV x) (hlo x)) := by
  have h1 : Continuous
      (fun x => (Sum.inr ⟨z x, hlo x⟩ : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) :=
    continuous_inr.comp (hz.subtype_mk hlo)
  exact h1.subtype_mk (fun x => by simpa [planeSlitMap] using hV x)

/-! ### The lifted map on the two banks -/

/-- On the upper bank: `e` maps a ray point `p` to the upper bank iff `UpperToUpper e p`. -/
@[expose] def UpperBankSideUp (e : ↥U ≃ₜ ↥V) (p : UpperBank U) : Prop :=
  (p.val.2 = 0 ∧ UpperToUpper e p.val) ∨
    (p.val.2 ≠ 0 ∧ 0 < (e (upperBankToU p)).val.2)

/-- On the lower bank: `e` maps a ray point `p` to the lower bank iff `UpperToUpper e p`. -/
@[expose] def LowerBankSideDown (e : ↥U ≃ₜ ↥V) (p : LowerBank U) : Prop :=
  (p.val.2 = 0 ∧ UpperToUpper e p.val) ∨
    (p.val.2 ≠ 0 ∧ (e (lowerBankToU p)).val.2 < 0)

lemma upperBankSideUp_snd_nonneg (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : UpperBank U)
    (hp : UpperBankSideUp e p) : 0 ≤ (e (upperBankToU p)).val.2 := by
  rcases hp with ⟨hp0, _hUU⟩ | ⟨_hp0, hpos⟩
  · exact le_of_eq ((hray (upperBankToU p)).mp hp0).symm
  · exact le_of_lt hpos

lemma upperBankNotSideUp_snd_nonpos (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : UpperBank U)
    (hp : ¬ UpperBankSideUp e p) : (e (upperBankToU p)).val.2 ≤ 0 := by
  by_cases hp0 : p.val.2 = 0
  · exact le_of_eq ((hray (upperBankToU p)).mp hp0)
  · have hnot : ¬ 0 < (e (upperBankToU p)).val.2 := by
      intro hpos; exact hp (Or.inr ⟨hp0, hpos⟩)
    have hne : (e (upperBankToU p)).val.2 ≠ 0 := by
      intro hzero; exact hp0 ((hray (upperBankToU p)).mpr hzero)
    exact le_of_lt (lt_of_le_of_ne (le_of_not_gt hnot) hne)

lemma lowerBankSideDown_nonpos (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : LowerBank U)
    (hp : LowerBankSideDown e p) : (e (lowerBankToU p)).val.2 ≤ 0 := by
  rcases hp with ⟨hp0, _hUU⟩ | ⟨_hp0, hneg⟩
  · exact le_of_eq ((hray (lowerBankToU p)).mp hp0)
  · exact le_of_lt hneg

lemma lowerBankNotSideDown_snd_nonneg (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : LowerBank U)
    (hp : ¬ LowerBankSideDown e p) : 0 ≤ (e (lowerBankToU p)).val.2 := by
  by_cases hp0 : p.val.2 = 0
  · exact le_of_eq ((hray (lowerBankToU p)).mp hp0).symm
  · have hnot : ¬ (e (lowerBankToU p)).val.2 < 0 := by
      intro hneg; exact hp (Or.inr ⟨hp0, hneg⟩)
    have hne : (e (lowerBankToU p)).val.2 ≠ 0 := by
      intro hzero; exact hp0 ((hray (lowerBankToU p)).mpr hzero)
    exact le_of_lt (lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne))

@[expose] def upperLiftFun (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : UpperBank U) : PlaneSlit V := by
  classical
  exact if hp0 : p.val.2 = 0 then
    if UpperToUpper e p.val then
      mkUpperSlit (e (upperBankToU p)).val (e (upperBankToU p)).property
        (le_of_eq ((hray (upperBankToU p)).mp hp0).symm)
    else
      mkLowerSlit (e (upperBankToU p)).val (e (upperBankToU p)).property
        (le_of_eq ((hray (upperBankToU p)).mp hp0))
  else
    if hpos : 0 < (e (upperBankToU p)).val.2 then
      mkUpperSlit (e (upperBankToU p)).val (e (upperBankToU p)).property (le_of_lt hpos)
    else
      mkLowerSlit (e (upperBankToU p)).val (e (upperBankToU p)).property
        (le_of_lt (lt_of_le_of_ne (le_of_not_gt hpos)
          (fun hzero => hp0 ((hray (upperBankToU p)).mpr hzero))))

@[expose] def lowerLiftFun (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : LowerBank U) : PlaneSlit V := by
  classical
  exact if hp0 : p.val.2 = 0 then
    if UpperToUpper e p.val then
      mkLowerSlit (e (lowerBankToU p)).val (e (lowerBankToU p)).property
        (le_of_eq ((hray (lowerBankToU p)).mp hp0))
    else
      mkUpperSlit (e (lowerBankToU p)).val (e (lowerBankToU p)).property
        (le_of_eq ((hray (lowerBankToU p)).mp hp0).symm)
  else
    if hpos : 0 < (e (lowerBankToU p)).val.2 then
      mkUpperSlit (e (lowerBankToU p)).val (e (lowerBankToU p)).property (le_of_lt hpos)
    else
      mkLowerSlit (e (lowerBankToU p)).val (e (lowerBankToU p)).property
        (le_of_lt (lt_of_le_of_ne (le_of_not_gt hpos)
          (fun hzero => hp0 ((hray (lowerBankToU p)).mpr hzero))))

/-- The lifted map on plane slit sources. -/
@[expose] def planeSlitLiftFun (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) : PlaneSlit U → PlaneSlit V
  | ⟨Sum.inl q, hy⟩ =>
      upperLiftFun e hray
        ⟨q.val, q.property, by simpa [planeSlitMap] using hy⟩
  | ⟨Sum.inr q, hy⟩ =>
      lowerLiftFun e hray
        ⟨q.val, q.property, by simpa [planeSlitMap] using hy⟩

/-- The base point in `U` of a point of the plane slit source. -/
@[expose] def planeSlitBase (y : PlaneSlit U) : ↥U := ⟨planeSlitMap y.val, y.property⟩

@[simp] lemma upperLiftFun_ray_up (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : UpperBank U)
    (hp0 : p.val.2 = 0) (hUU : UpperToUpper e p.val) :
    upperLiftFun e hray p =
      mkUpperSlit (e (upperBankToU p)).val (e (upperBankToU p)).property
        (le_of_eq ((hray (upperBankToU p)).mp hp0).symm) := by
  unfold upperLiftFun
  rw [dite_eq_left hp0, ite_eq_left hUU]

@[simp] lemma upperLiftFun_ray_down (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : UpperBank U)
    (hp0 : p.val.2 = 0) (hUU : ¬ UpperToUpper e p.val) :
    upperLiftFun e hray p =
      mkLowerSlit (e (upperBankToU p)).val (e (upperBankToU p)).property
        (le_of_eq ((hray (upperBankToU p)).mp hp0)) := by
  unfold upperLiftFun
  rw [dite_eq_left hp0, ite_eq_right hUU]

@[simp] lemma upperLiftFun_off_up (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : UpperBank U)
    (hp0 : p.val.2 ≠ 0) (hpos : 0 < (e (upperBankToU p)).val.2) :
    upperLiftFun e hray p =
      mkUpperSlit (e (upperBankToU p)).val (e (upperBankToU p)).property (le_of_lt hpos) := by
  unfold upperLiftFun
  rw [dite_eq_right hp0, dite_eq_left hpos]

@[simp] lemma upperLiftFun_off_down (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : UpperBank U)
    (hp0 : p.val.2 ≠ 0) (hneg : (e (upperBankToU p)).val.2 < 0) :
    upperLiftFun e hray p =
      mkLowerSlit (e (upperBankToU p)).val (e (upperBankToU p)).property
        (le_of_lt (lt_of_le_of_ne (le_of_not_gt (not_lt.mpr (le_of_lt hneg)))
          (fun hzero => hp0 ((hray (upperBankToU p)).mpr hzero)))) := by
  have hpos : ¬ 0 < (e (upperBankToU p)).val.2 := not_lt.mpr (le_of_lt hneg)
  unfold upperLiftFun
  rw [dite_eq_right hp0, dite_eq_right hpos]

@[simp] lemma lowerLiftFun_ray_down (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : LowerBank U)
    (hp0 : p.val.2 = 0) (hUU : UpperToUpper e p.val) :
    lowerLiftFun e hray p =
      mkLowerSlit (e (lowerBankToU p)).val (e (lowerBankToU p)).property
        (le_of_eq ((hray (lowerBankToU p)).mp hp0)) := by
  unfold lowerLiftFun
  rw [dite_eq_left hp0, ite_eq_left hUU]

@[simp] lemma lowerLiftFun_ray_up (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : LowerBank U)
    (hp0 : p.val.2 = 0) (hUU : ¬ UpperToUpper e p.val) :
    lowerLiftFun e hray p =
      mkUpperSlit (e (lowerBankToU p)).val (e (lowerBankToU p)).property
        (le_of_eq ((hray (lowerBankToU p)).mp hp0).symm) := by
  unfold lowerLiftFun
  rw [dite_eq_left hp0, ite_eq_right hUU]

@[simp] lemma lowerLiftFun_off_up (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : LowerBank U)
    (hp0 : p.val.2 ≠ 0) (hpos : 0 < (e (lowerBankToU p)).val.2) :
    lowerLiftFun e hray p =
      mkUpperSlit (e (lowerBankToU p)).val (e (lowerBankToU p)).property (le_of_lt hpos) := by
  unfold lowerLiftFun
  rw [dite_eq_right hp0, dite_eq_left hpos]

@[simp] lemma lowerLiftFun_off_down (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : LowerBank U)
    (hp0 : p.val.2 ≠ 0) (hneg : (e (lowerBankToU p)).val.2 < 0) :
    lowerLiftFun e hray p =
      mkLowerSlit (e (lowerBankToU p)).val (e (lowerBankToU p)).property
        (le_of_lt (lt_of_le_of_ne (le_of_not_gt (not_lt.mpr (le_of_lt hneg)))
          (fun hzero => hp0 ((hray (lowerBankToU p)).mpr hzero)))) := by
  have hpos : ¬ 0 < (e (lowerBankToU p)).val.2 := not_lt.mpr (le_of_lt hneg)
  unfold lowerLiftFun
  rw [dite_eq_right hp0, dite_eq_right hpos]

lemma planeSlitLiftFun_project (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (y : PlaneSlit U) :
    planeSlitMap (planeSlitLiftFun e hray y).val = (e (planeSlitBase y)).val := by
  rcases y with ⟨y, hy⟩
  cases y with
  | inl q =>
      simp only [planeSlitLiftFun, planeSlitBase]
      by_cases h0 : q.val.2 = 0
      · unfold upperLiftFun
        rw [dite_eq_left h0]
        split_ifs
        · rw [planeSlitMap_mkUpperSlit]; rfl
        · rw [planeSlitMap_mkLowerSlit]; rfl
      · unfold upperLiftFun
        rw [dite_eq_right h0]
        split_ifs
        · rw [planeSlitMap_mkUpperSlit]; rfl
        · rw [planeSlitMap_mkLowerSlit]; rfl
  | inr q =>
      simp only [planeSlitLiftFun, planeSlitBase]
      by_cases h0 : q.val.2 = 0
      · unfold lowerLiftFun
        rw [dite_eq_left h0]
        split_ifs
        · rw [planeSlitMap_mkLowerSlit]; rfl
        · rw [planeSlitMap_mkUpperSlit]; rfl
      · unfold lowerLiftFun
        rw [dite_eq_right h0]
        split_ifs
        · rw [planeSlitMap_mkUpperSlit]; rfl
        · rw [planeSlitMap_mkLowerSlit]; rfl

/-! ### Openness of the side regions -/

lemma continuous_of_open_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hcover : ∀ x, x ∈ A ∨ x ∈ B)
    {f : X → Y} (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : Continuous f := by
  rw [continuous_def]
  intro W hW
  have hpre : f ⁻¹' W = (A ∩ f ⁻¹' W) ∪ (B ∩ f ⁻¹' W) := by
    ext x
    constructor
    · intro hx
      rcases hcover x with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  rw [hpre]
  exact (hfA.isOpen_inter_preimage hA hW).union (hfB.isOpen_inter_preimage hB hW)

lemma isOpen_upperBankSideUp (e : ↥U ≃ₜ ↥V) :
    IsOpen {p : UpperBank U | UpperBankSideUp e p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rw [Metric.mem_nhds_iff]
  rcases hp with ⟨_hp0, hUU⟩ | ⟨hp0, hpos⟩
  · obtain ⟨ε, hε, hUU'⟩ := hUU
    refine ⟨ε / 2, by linarith, fun q hq => ?_⟩
    have hdist : dist q.val p.val < ε / 2 := by simpa [Subtype.dist_eq] using hq
    by_cases hq0 : q.val.2 = 0
    · left
      exact ⟨hq0, upperToUpper_of_close_ray (e := e) (p := p.val) (p' := q.val) hε hUU' hdist⟩
    · right
      have hqpos : 0 < q.val.2 := lt_of_le_of_ne q.property.1 (Ne.symm hq0)
      refine ⟨hq0, hUU' (upperBankToU q) ?_ hqpos⟩
      have h2 : dist q.val p.val < ε := by linarith
      simpa [upperBankToU] using h2
  · have hppos : 0 < p.val.2 := lt_of_le_of_ne p.property.1 (Ne.symm hp0)
    have hmem : {q : UpperBank U | 0 < (e (upperBankToU q)).val.2} ∈ 𝓝 p :=
      (isOpen_Ioi.preimage (continuous_upperBank_snd e)).mem_nhds (by simpa [upperBankToU] using hpos)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := hmem
    refine ⟨min δ p.val.2, lt_min hδ hppos, fun q hq => ?_⟩
    have hqdist : dist q.val p.val < min δ p.val.2 := by simpa [Subtype.dist_eq] using hq
    have hqpos : 0 < q.val.2 := by
      have h2 : dist q.val.2 p.val.2 ≤ dist q.val p.val := dist_snd_le_dist_prod _ _
      have h3 : dist q.val p.val < p.val.2 := lt_of_lt_of_le hqdist (min_le_right _ _)
      rw [Real.dist_eq] at h2
      have : |q.val.2 - p.val.2| < p.val.2 := lt_of_le_of_lt h2 h3
      rw [abs_lt] at this
      linarith
    have hqδ : dist q.val p.val < δ := lt_of_lt_of_le hqdist (min_le_left _ _)
    have hqside : 0 < (e (upperBankToU q)).val.2 :=
      hball (by rw [Metric.mem_ball, Subtype.dist_eq]; exact hqδ)
    right
    exact ⟨ne_of_gt hqpos, by simpa [upperBankToU] using hqside⟩

lemma isOpen_upperBankNotSideUp (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (hU : IsOpen U) :
    IsOpen {p : UpperBank U | ¬ UpperBankSideUp e p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rw [Metric.mem_nhds_iff]
  by_cases hp0 : p.val.2 = 0
  · have hUL : UpperToLower e p.val := by
      rcases upperSide_dichotomy e hray hU p.property.2 hp0 with ⟨hUU, _⟩ | ⟨hUL, _⟩
      · exact absurd hUU (fun h => hp (Or.inl ⟨hp0, h⟩))
      · exact hUL
    obtain ⟨ε, hε, hUL'⟩ := hUL
    refine ⟨ε / 2, by linarith, fun q hq => ?_⟩
    have hdist : dist q.val p.val < ε / 2 := by simpa [Subtype.dist_eq] using hq
    rintro (⟨hq0, hUUq⟩ | ⟨hq0, hposq⟩)
    · have hULq : UpperToLower e q.val :=
        upperToLower_of_close_ray (e := e) (p := p.val) (p' := q.val) hε hUL' hdist
      exact disjoint_upperToUpper_upperToLower e hray hU q.property.2 hq0 ⟨hUUq, hULq⟩
    · have hqpos : 0 < q.val.2 := lt_of_le_of_ne q.property.1 (Ne.symm hq0)
      have hqdist2 : dist (upperBankToU q).val p.val < ε := by
        have h2 : dist q.val p.val < ε := by linarith
        simpa [upperBankToU] using h2
      have hneg : (e (upperBankToU q)).val.2 < 0 := hUL' (upperBankToU q) hqdist2 hqpos
      linarith
  · have hnot : ¬ 0 < (e (upperBankToU p)).val.2 := by
      intro hpos; exact hp (Or.inr ⟨hp0, hpos⟩)
    have hne : (e (upperBankToU p)).val.2 ≠ 0 := by
      intro hzero; exact hp0 ((hray (upperBankToU p)).mpr hzero)
    have hneg : (e (upperBankToU p)).val.2 < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hne
    have hmem : {q : UpperBank U | (e (upperBankToU q)).val.2 < 0} ∈ 𝓝 p :=
      (isOpen_Iio.preimage (continuous_upperBank_snd e)).mem_nhds (by simpa [upperBankToU] using hneg)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := hmem
    have hppos : 0 < p.val.2 := lt_of_le_of_ne p.property.1 (Ne.symm hp0)
    refine ⟨min δ p.val.2, lt_min hδ hppos, fun q hq => ?_⟩
    have hqdist : dist q.val p.val < min δ p.val.2 := by simpa [Subtype.dist_eq] using hq
    have hqpos : 0 < q.val.2 := by
      have h2 : dist q.val.2 p.val.2 ≤ dist q.val p.val := dist_snd_le_dist_prod _ _
      have h3 : dist q.val p.val < p.val.2 := lt_of_lt_of_le hqdist (min_le_right _ _)
      rw [Real.dist_eq] at h2
      have : |q.val.2 - p.val.2| < p.val.2 := lt_of_le_of_lt h2 h3
      rw [abs_lt] at this
      linarith
    have hqδ : dist q.val p.val < δ := lt_of_lt_of_le hqdist (min_le_left _ _)
    have hqneg : (e (upperBankToU q)).val.2 < 0 :=
      hball (by rw [Metric.mem_ball, Subtype.dist_eq]; exact hqδ)
    rintro (⟨hq0, _⟩ | ⟨_, hposq⟩)
    · exact (ne_of_gt hqpos) hq0
    · linarith

lemma isOpen_lowerBankSideDown (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen {p : LowerBank U | LowerBankSideDown e p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rw [Metric.mem_nhds_iff]
  rcases hp with ⟨hp0, hUU⟩ | ⟨hp0, hneg⟩
  · obtain ⟨ε2, hε2, hLL⟩ := lowerToLower_of_upperToUpper e hray hU hV p.property.2 hp0 hUU
    obtain ⟨ε1, hε1, hUU'⟩ := hUU
    refine ⟨min (ε1 / 2) ε2, lt_min (by linarith) hε2, fun q hq => ?_⟩
    have hqdist : dist q.val p.val < min (ε1 / 2) ε2 := by simpa [Subtype.dist_eq] using hq
    by_cases hq0 : q.val.2 = 0
    · left
      have hclose : dist q.val p.val < ε1 / 2 := lt_of_lt_of_le hqdist (min_le_left _ _)
      exact ⟨hq0, upperToUpper_of_close_ray (e := e) (p := p.val) (p' := q.val) hε1 hUU' hclose⟩
    · right
      have hqneg2 : q.val.2 < 0 := lt_of_le_of_ne q.property.1 hq0
      have hdist2 : dist q.val p.val < ε2 := lt_of_lt_of_le hqdist (min_le_right _ _)
      have hLLq : (e (lowerBankToU q)).val.2 < 0 :=
        hLL (lowerBankToU q) (by simpa [lowerBankToU] using hdist2) hqneg2
      exact ⟨hq0, by simpa [lowerBankToU] using hLLq⟩
  · have hppos : p.val.2 < 0 := lt_of_le_of_ne p.property.1 hp0
    have hmem : {q : LowerBank U | (e (lowerBankToU q)).val.2 < 0} ∈ 𝓝 p :=
      (isOpen_Iio.preimage (continuous_lowerBank_snd e)).mem_nhds (by simpa [lowerBankToU] using hneg)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := hmem
    refine ⟨min δ (-p.val.2), lt_min hδ (by linarith), fun q hq => ?_⟩
    have hqdist : dist q.val p.val < min δ (-p.val.2) := by simpa [Subtype.dist_eq] using hq
    have hqneg : q.val.2 < 0 := by
      have h2 : dist q.val.2 p.val.2 ≤ dist q.val p.val := dist_snd_le_dist_prod _ _
      have h3 : dist q.val p.val < -p.val.2 := lt_of_lt_of_le hqdist (min_le_right _ _)
      rw [Real.dist_eq] at h2
      have : |q.val.2 - p.val.2| < -p.val.2 := lt_of_le_of_lt h2 h3
      rw [abs_lt] at this
      linarith
    have hqδ : dist q.val p.val < δ := lt_of_lt_of_le hqdist (min_le_left _ _)
    have hnegq : (e (lowerBankToU q)).val.2 < 0 :=
      hball (by rw [Metric.mem_ball, Subtype.dist_eq]; exact hqδ)
    right
    exact ⟨ne_of_lt hqneg, by simpa [lowerBankToU] using hnegq⟩

lemma isOpen_lowerBankNotSideDown (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen {p : LowerBank U | ¬ LowerBankSideDown e p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rw [Metric.mem_nhds_iff]
  by_cases hp0 : p.val.2 = 0
  · have hUL : UpperToLower e p.val := by
      rcases upperSide_dichotomy e hray hU p.property.2 hp0 with ⟨hUU, _⟩ | ⟨hUL, _⟩
      · exact absurd hUU (fun h => hp (Or.inl ⟨hp0, h⟩))
      · exact hUL
    obtain ⟨ε2, hε2, hLU⟩ := lowerToUpper_of_upperToLower e hray hU hV p.property.2 hp0 hUL
    obtain ⟨ε1, hε1, hUL'⟩ := hUL
    refine ⟨min (ε1 / 2) ε2, lt_min (by linarith) hε2, fun q hq => ?_⟩
    have hqdist : dist q.val p.val < min (ε1 / 2) ε2 := by simpa [Subtype.dist_eq] using hq
    rintro (⟨hq0, hUUq⟩ | ⟨hq0, hnegq⟩)
    · have hULq : UpperToLower e q.val :=
        upperToLower_of_close_ray (e := e) (p := p.val) (p' := q.val) hε1 hUL'
          (lt_of_lt_of_le hqdist (min_le_left _ _))
      exact disjoint_upperToUpper_upperToLower e hray hU q.property.2 hq0 ⟨hUUq, hULq⟩
    · have hqneg2 : q.val.2 < 0 := lt_of_le_of_ne q.property.1 hq0
      have hdist2 : dist q.val p.val < ε2 := lt_of_lt_of_le hqdist (min_le_right _ _)
      have hLUq : 0 < (e (lowerBankToU q)).val.2 :=
        hLU (lowerBankToU q) (by simpa [lowerBankToU] using hdist2) hqneg2
      linarith
  · have hppos : p.val.2 < 0 := lt_of_le_of_ne p.property.1 hp0
    have hnot : ¬ (e (lowerBankToU p)).val.2 < 0 := by
      intro hneg; exact hp (Or.inr ⟨hp0, hneg⟩)
    have hne : (e (lowerBankToU p)).val.2 ≠ 0 := by
      intro hzero; exact hp0 ((hray (lowerBankToU p)).mpr hzero)
    have hpos : 0 < (e (lowerBankToU p)).val.2 := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
    have hmem : {q : LowerBank U | 0 < (e (lowerBankToU q)).val.2} ∈ 𝓝 p :=
      (isOpen_Ioi.preimage (continuous_lowerBank_snd e)).mem_nhds (by simpa [lowerBankToU] using hpos)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ, hδ, hball⟩ := hmem
    refine ⟨min δ (-p.val.2), lt_min hδ (by linarith), fun q hq => ?_⟩
    have hqdist : dist q.val p.val < min δ (-p.val.2) := by simpa [Subtype.dist_eq] using hq
    have hqneg : q.val.2 < 0 := by
      have h2 : dist q.val.2 p.val.2 ≤ dist q.val p.val := dist_snd_le_dist_prod _ _
      have h3 : dist q.val p.val < -p.val.2 := lt_of_lt_of_le hqdist (min_le_right _ _)
      rw [Real.dist_eq] at h2
      have : |q.val.2 - p.val.2| < -p.val.2 := lt_of_le_of_lt h2 h3
      rw [abs_lt] at this
      linarith
    have hqδ : dist q.val p.val < δ := lt_of_lt_of_le hqdist (min_le_left _ _)
    have hposq : 0 < (e (lowerBankToU q)).val.2 :=
      hball (by rw [Metric.mem_ball, Subtype.dist_eq]; exact hqδ)
    rintro (⟨hq0, _⟩ | ⟨_, hnegq⟩)
    · exact (ne_of_lt hqneg) hq0
    · linarith

/-! ### Continuity of the lifted maps -/

lemma continuous_upperLiftFun (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (hU : IsOpen U) :
    Continuous (upperLiftFun e hray) := by
  let A : Set (UpperBank U) := {p | UpperBankSideUp e p}
  let B : Set (UpperBank U) := {p | ¬ UpperBankSideUp e p}
  have hA : IsOpen A := isOpen_upperBankSideUp e
  have hB : IsOpen B := isOpen_upperBankNotSideUp e hray hU
  have hcover : ∀ p : UpperBank U, p ∈ A ∨ p ∈ B := by
    intro p; by_cases h : UpperBankSideUp e p <;> simp [A, B, h]
  refine continuous_of_open_cover hA hB hcover ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    let g : A → PlaneSlit V := fun p =>
      mkUpperSlit (e (upperBankToU p.val)).val (e (upperBankToU p.val)).property
        (upperBankSideUp_snd_nonneg e hray p.val p.property)
    have hg : Continuous g := by
      have hz : Continuous (fun p : A => (e (upperBankToU p.val)).val) :=
        continuous_subtypeVal.comp (e.continuous.comp
          (continuous_upperBankToU.comp continuous_subtypeVal))
      exact continuous_mkUpperSlit hz (fun p => (e (upperBankToU p.val)).property)
        (fun p => upperBankSideUp_snd_nonneg e hray p.val p.property)
    have hEq : A.domRestrict (upperLiftFun e hray) = g := by
      funext p
      change upperLiftFun e hray p.val = g p
      rcases p.property with ⟨hp0, hUU⟩ | ⟨hp0, hpos⟩
      · rw [upperLiftFun_ray_up e hray p.val hp0 hUU]
      · rw [upperLiftFun_off_up e hray p.val hp0 hpos]
    rw [hEq]; exact hg
  · rw [continuousOn_iff_continuous_domRestrict]
    let g : B → PlaneSlit V := fun p =>
      mkLowerSlit (e (upperBankToU p.val)).val (e (upperBankToU p.val)).property
        (upperBankNotSideUp_snd_nonpos e hray p.val p.property)
    have hg : Continuous g := by
      have hz : Continuous (fun p : B => (e (upperBankToU p.val)).val) :=
        continuous_subtypeVal.comp (e.continuous.comp
          (continuous_upperBankToU.comp continuous_subtypeVal))
      exact continuous_mkLowerSlit hz (fun p => (e (upperBankToU p.val)).property)
        (fun p => upperBankNotSideUp_snd_nonpos e hray p.val p.property)
    have hEq : B.domRestrict (upperLiftFun e hray) = g := by
      funext p
      change upperLiftFun e hray p.val = g p
      by_cases hp0 : p.val.val.2 = 0
      · have hnotUU : ¬ UpperToUpper e p.val.val := by
          intro h; exact p.property (Or.inl ⟨hp0, h⟩)
        rw [upperLiftFun_ray_down e hray p.val hp0 hnotUU]
      · have hnot : ¬ 0 < (e (upperBankToU p.val)).val.2 := by
          intro h; exact p.property (Or.inr ⟨hp0, h⟩)
        have hne : (e (upperBankToU p.val)).val.2 ≠ 0 := by
          intro hzero; exact hp0 ((hray (upperBankToU p.val)).mpr hzero)
        have hneg : (e (upperBankToU p.val)).val.2 < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hne
        rw [upperLiftFun_off_down e hray p.val hp0 hneg]
    rw [hEq]; exact hg

lemma continuous_lowerLiftFun (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (hU : IsOpen U) (hV : IsOpen V) :
    Continuous (lowerLiftFun e hray) := by
  let A : Set (LowerBank U) := {p | LowerBankSideDown e p}
  let B : Set (LowerBank U) := {p | ¬ LowerBankSideDown e p}
  have hA : IsOpen A := isOpen_lowerBankSideDown e hray hU hV
  have hB : IsOpen B := isOpen_lowerBankNotSideDown e hray hU hV
  have hcover : ∀ p : LowerBank U, p ∈ A ∨ p ∈ B := by
    intro p; by_cases h : LowerBankSideDown e p <;> simp [A, B, h]
  refine continuous_of_open_cover hA hB hcover ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    let g : A → PlaneSlit V := fun p =>
      mkLowerSlit (e (lowerBankToU p.val)).val (e (lowerBankToU p.val)).property
        (lowerBankSideDown_nonpos e hray p.val p.property)
    have hg : Continuous g := by
      have hz : Continuous (fun p : A => (e (lowerBankToU p.val)).val) :=
        continuous_subtypeVal.comp (e.continuous.comp
          (continuous_lowerBankToU.comp continuous_subtypeVal))
      exact continuous_mkLowerSlit hz (fun p => (e (lowerBankToU p.val)).property)
        (fun p => lowerBankSideDown_nonpos e hray p.val p.property)
    have hEq : A.domRestrict (lowerLiftFun e hray) = g := by
      funext p
      change lowerLiftFun e hray p.val = g p
      rcases p.property with ⟨hp0, hUU⟩ | ⟨hp0, hneg⟩
      · rw [lowerLiftFun_ray_down e hray p.val hp0 hUU]
      · rw [lowerLiftFun_off_down e hray p.val hp0 hneg]
    rw [hEq]; exact hg
  · rw [continuousOn_iff_continuous_domRestrict]
    let g : B → PlaneSlit V := fun p =>
      mkUpperSlit (e (lowerBankToU p.val)).val (e (lowerBankToU p.val)).property
        (lowerBankNotSideDown_snd_nonneg e hray p.val p.property)
    have hg : Continuous g := by
      have hz : Continuous (fun p : B => (e (lowerBankToU p.val)).val) :=
        continuous_subtypeVal.comp (e.continuous.comp
          (continuous_lowerBankToU.comp continuous_subtypeVal))
      exact continuous_mkUpperSlit hz (fun p => (e (lowerBankToU p.val)).property)
        (fun p => lowerBankNotSideDown_snd_nonneg e hray p.val p.property)
    have hEq : B.domRestrict (lowerLiftFun e hray) = g := by
      funext p
      change lowerLiftFun e hray p.val = g p
      by_cases hp0 : p.val.val.2 = 0
      · have hnotUU : ¬ UpperToUpper e p.val.val := by
          intro h; exact p.property (Or.inl ⟨hp0, h⟩)
        rw [lowerLiftFun_ray_up e hray p.val hp0 hnotUU]
      · have hnot : ¬ (e (lowerBankToU p.val)).val.2 < 0 := by
          intro h; exact p.property (Or.inr ⟨hp0, h⟩)
        have hne : (e (lowerBankToU p.val)).val.2 ≠ 0 := by
          intro hzero; exact hp0 ((hray (lowerBankToU p.val)).mpr hzero)
        have hpos : 0 < (e (lowerBankToU p.val)).val.2 :=
          lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
        rw [lowerLiftFun_off_up e hray p.val hp0 hpos]
    rw [hEq]; exact hg

/-! ### The pieces of the plane slit source -/

@[expose] def PlaneSlitUpperPiece (U : Set (ℝ × ℝ)) : Set (PlaneSlit U) :=
  {y | ∃ q : ↥SlitUpperHalfPlane, y.val = Sum.inl q}

@[expose] def PlaneSlitLowerPiece (U : Set (ℝ × ℝ)) : Set (PlaneSlit U) :=
  {y | ∃ q : ↥SlitLowerHalfPlane, y.val = Sum.inr q}

lemma isOpen_planeSlitUpperPiece (U : Set (ℝ × ℝ)) : IsOpen (PlaneSlitUpperPiece U) := by
  have hpre : PlaneSlitUpperPiece U =
      (fun y : PlaneSlit U => y.val) ⁻¹'
        (Set.range (Sum.inl : ↥SlitUpperHalfPlane → ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) := by
    ext y; constructor
    · rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩
    · rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩
  rw [hpre]
  exact isOpen_range_inl.preimage continuous_subtypeVal

lemma isOpen_planeSlitLowerPiece (U : Set (ℝ × ℝ)) : IsOpen (PlaneSlitLowerPiece U) := by
  have hpre : PlaneSlitLowerPiece U =
      (fun y : PlaneSlit U => y.val) ⁻¹'
        (Set.range (Sum.inr : ↥SlitLowerHalfPlane → ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) := by
    ext y; constructor
    · rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩
    · rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩
  rw [hpre]
  exact isOpen_range_inr.preimage continuous_subtypeVal

lemma planeSlit_piece_cover (U : Set (ℝ × ℝ)) (y : PlaneSlit U) :
    y ∈ PlaneSlitUpperPiece U ∨ y ∈ PlaneSlitLowerPiece U := by
  rcases y with ⟨s, hy⟩
  cases s with
  | inl q => exact Or.inl ⟨q, rfl⟩
  | inr q => exact Or.inr ⟨q, rfl⟩

@[expose] def upperPieceToBank (U : Set (ℝ × ℝ))
    (y : {y : PlaneSlit U // y ∈ PlaneSlitUpperPiece U}) : UpperBank U :=
  ⟨planeSlitMap y.val.val, by
    rcases y.property with ⟨q, hq⟩
    have hqU : q.val ∈ U := by
      have h := y.val.property
      rw [hq] at h
      simpa [planeSlitMap] using h
    rw [hq]
    exact ⟨q.property, hqU⟩⟩

@[expose] def lowerPieceToBank (U : Set (ℝ × ℝ))
    (y : {y : PlaneSlit U // y ∈ PlaneSlitLowerPiece U}) : LowerBank U :=
  ⟨planeSlitMap y.val.val, by
    rcases y.property with ⟨q, hq⟩
    have hqU : q.val ∈ U := by
      have h := y.val.property
      rw [hq] at h
      simpa [planeSlitMap] using h
    rw [hq]
    exact ⟨q.property, hqU⟩⟩

lemma continuous_upperPieceToBank (U : Set (ℝ × ℝ)) :
    Continuous (upperPieceToBank U) := by
  have hz : Continuous
      (fun y : {y : PlaneSlit U // y ∈ PlaneSlitUpperPiece U} => planeSlitMap y.val.val) :=
    continuous_planeSlitMap.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have h := hz.subtype_mk (p := fun x : ℝ × ℝ => x ∈ SlitUpperHalfPlane ∩ U) (fun y => by
    rcases y.property with ⟨q, hq⟩
    have hqU : q.val ∈ U := by
      have h' := y.val.property
      rw [hq] at h'
      simpa [planeSlitMap] using h'
    rw [hq]
    exact ⟨q.property, hqU⟩)
  exact h.congr (fun y => Subtype.ext rfl)

lemma continuous_lowerPieceToBank (U : Set (ℝ × ℝ)) :
    Continuous (lowerPieceToBank U) := by
  have hz : Continuous
      (fun y : {y : PlaneSlit U // y ∈ PlaneSlitLowerPiece U} => planeSlitMap y.val.val) :=
    continuous_planeSlitMap.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have h := hz.subtype_mk (p := fun x : ℝ × ℝ => x ∈ SlitLowerHalfPlane ∩ U) (fun y => by
    rcases y.property with ⟨q, hq⟩
    have hqU : q.val ∈ U := by
      have h' := y.val.property
      rw [hq] at h'
      simpa [planeSlitMap] using h'
    rw [hq]
    exact ⟨q.property, hqU⟩)
  exact h.congr (fun y => Subtype.ext rfl)

lemma continuous_planeSlitLiftFun (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (hU : IsOpen U) (hV : IsOpen V) :
    Continuous (planeSlitLiftFun e hray) := by
  have hA : IsOpen (PlaneSlitUpperPiece U) := isOpen_planeSlitUpperPiece U
  have hB : IsOpen (PlaneSlitLowerPiece U) := isOpen_planeSlitLowerPiece U
  have hcover : ∀ y : PlaneSlit U, y ∈ PlaneSlitUpperPiece U ∨ y ∈ PlaneSlitLowerPiece U :=
    planeSlit_piece_cover U
  refine continuous_of_open_cover hA hB hcover ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (PlaneSlitUpperPiece U).domRestrict (planeSlitLiftFun e hray) =
        upperLiftFun e hray ∘ upperPieceToBank U := by
      funext y
      rcases y with ⟨⟨s, hy⟩, hpiece⟩
      cases s with
      | inl q =>
          change upperLiftFun e hray ⟨q.val, q.property, by simpa [planeSlitMap] using hy⟩ =
            upperLiftFun e hray (upperPieceToBank U ⟨⟨Sum.inl q, hy⟩, hpiece⟩)
          congr 1
      | inr q =>
          exfalso
          rcases hpiece with ⟨q', hq'⟩
          exact Sum.inl_ne_inr hq'.symm
    rw [hEq]
    exact (continuous_upperLiftFun e hray hU).comp (continuous_upperPieceToBank U)
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (PlaneSlitLowerPiece U).domRestrict (planeSlitLiftFun e hray) =
        lowerLiftFun e hray ∘ lowerPieceToBank U := by
      funext y
      rcases y with ⟨⟨s, hy⟩, hpiece⟩
      cases s with
      | inl q =>
          exfalso
          rcases hpiece with ⟨q', hq'⟩
          exact Sum.inr_ne_inl hq'.symm
      | inr q =>
          change lowerLiftFun e hray ⟨q.val, q.property, by simpa [planeSlitMap] using hy⟩ =
            lowerLiftFun e hray (lowerPieceToBank U ⟨⟨Sum.inr q, hy⟩, hpiece⟩)
          congr 1
    rw [hEq]
    exact (continuous_lowerLiftFun e hray hU hV).comp (continuous_lowerPieceToBank U)

/-! ### Evaluation of the lifted map on the two banks -/

@[simp] lemma planeSlitLiftFun_mkUpper_ray_up (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : ↥U)
    (hp0 : p.val.2 = 0) (hUU : UpperToUpper e p.val) :
    planeSlitLiftFun e hray (mkUpperSlit p.val p.property (le_of_eq hp0.symm)) =
      mkUpperSlit (e p).val (e p).property (le_of_eq ((hray p).mp hp0).symm) := by
  have h := upperLiftFun_ray_up e hray
    (⟨p.val, ⟨le_of_eq hp0.symm, p.property⟩⟩ : UpperBank U) hp0 hUU
  simpa [planeSlitLiftFun, mkUpperSlit, upperBankToU] using h

@[simp] lemma planeSlitLiftFun_mkUpper_ray_down (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : ↥U)
    (hp0 : p.val.2 = 0) (hUU : ¬ UpperToUpper e p.val) :
    planeSlitLiftFun e hray (mkUpperSlit p.val p.property (le_of_eq hp0.symm)) =
      mkLowerSlit (e p).val (e p).property (le_of_eq ((hray p).mp hp0)) := by
  have h := upperLiftFun_ray_down e hray
    (⟨p.val, ⟨le_of_eq hp0.symm, p.property⟩⟩ : UpperBank U) hp0 hUU
  simpa [planeSlitLiftFun, mkUpperSlit, upperBankToU] using h

@[simp] lemma planeSlitLiftFun_mkUpper_off_up (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : ↥U)
    (hp : 0 < p.val.2) (hpos : 0 < (e p).val.2) :
    planeSlitLiftFun e hray (mkUpperSlit p.val p.property (le_of_lt hp)) =
      mkUpperSlit (e p).val (e p).property (le_of_lt hpos) := by
  have h := upperLiftFun_off_up e hray
    (⟨p.val, ⟨le_of_lt hp, p.property⟩⟩ : UpperBank U) (ne_of_gt hp) hpos
  simpa [planeSlitLiftFun, mkUpperSlit, upperBankToU] using h

@[simp] lemma planeSlitLiftFun_mkUpper_off_down (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : ↥U)
    (hp : 0 < p.val.2) (hneg : (e p).val.2 < 0) :
    planeSlitLiftFun e hray (mkUpperSlit p.val p.property (le_of_lt hp)) =
      mkLowerSlit (e p).val (e p).property (le_of_lt hneg) := by
  have h := upperLiftFun_off_down e hray
    (⟨p.val, ⟨le_of_lt hp, p.property⟩⟩ : UpperBank U) (ne_of_gt hp) hneg
  simpa [planeSlitLiftFun, mkUpperSlit, upperBankToU] using h

@[simp] lemma planeSlitLiftFun_mkLower_ray_down (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : ↥U)
    (hp0 : p.val.2 = 0) (hUU : UpperToUpper e p.val) :
    planeSlitLiftFun e hray (mkLowerSlit p.val p.property (le_of_eq hp0)) =
      mkLowerSlit (e p).val (e p).property (le_of_eq ((hray p).mp hp0)) := by
  have h := lowerLiftFun_ray_down e hray
    (⟨p.val, ⟨le_of_eq hp0, p.property⟩⟩ : LowerBank U) hp0 hUU
  simpa [planeSlitLiftFun, mkLowerSlit, lowerBankToU] using h

@[simp] lemma planeSlitLiftFun_mkLower_ray_up (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : ↥U)
    (hp0 : p.val.2 = 0) (hUU : ¬ UpperToUpper e p.val) :
    planeSlitLiftFun e hray (mkLowerSlit p.val p.property (le_of_eq hp0)) =
      mkUpperSlit (e p).val (e p).property (le_of_eq ((hray p).mp hp0).symm) := by
  have h := lowerLiftFun_ray_up e hray
    (⟨p.val, ⟨le_of_eq hp0, p.property⟩⟩ : LowerBank U) hp0 hUU
  simpa [planeSlitLiftFun, mkLowerSlit, lowerBankToU] using h

@[simp] lemma planeSlitLiftFun_mkLower_off_up (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : ↥U)
    (hp : p.val.2 < 0) (hpos : 0 < (e p).val.2) :
    planeSlitLiftFun e hray (mkLowerSlit p.val p.property (le_of_lt hp)) =
      mkUpperSlit (e p).val (e p).property (le_of_lt hpos) := by
  have h := lowerLiftFun_off_up e hray
    (⟨p.val, ⟨le_of_lt hp, p.property⟩⟩ : LowerBank U) (ne_of_lt hp) hpos
  simpa [planeSlitLiftFun, mkLowerSlit, lowerBankToU] using h

@[simp] lemma planeSlitLiftFun_mkLower_off_down (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (p : ↥U)
    (hp : p.val.2 < 0) (hneg : (e p).val.2 < 0) :
    planeSlitLiftFun e hray (mkLowerSlit p.val p.property (le_of_lt hp)) =
      mkLowerSlit (e p).val (e p).property (le_of_lt hneg) := by
  have h := lowerLiftFun_off_down e hray
    (⟨p.val, ⟨le_of_lt hp, p.property⟩⟩ : LowerBank U) (ne_of_lt hp) hneg
  simpa [planeSlitLiftFun, mkLowerSlit, lowerBankToU] using h


end
end TauCeti
