/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.PlaneSlitModel

/-!
# The inverse of the plane slit lift and the lifted homeomorphism
-/

public section

open Set Topology Filter

namespace TauCeti
noncomputable section

variable {U V : Set (ℝ × ℝ)}


variable {U V : Set (ℝ × ℝ)}

/-! ### Symmetry of the side sign and the inverse of the lifted map -/

lemma hray_symm (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) :
    ∀ v : ↥V, v.val.2 = 0 ↔ (e.symm v).val.2 = 0 := by
  intro v
  constructor
  · intro hv
    refine (hray (e.symm v)).mpr ?_
    have h' : (e (e.symm v)).val.2 = v.val.2 :=
      congrArg (fun z : ↥V => z.val.2) (e.apply_symm_apply v)
    rw [h', hv]
  · intro hv
    have h := (hray (e.symm v)).mp hv
    have h' : (e (e.symm v)).val.2 = v.val.2 :=
      congrArg (fun z : ↥V => z.val.2) (e.apply_symm_apply v)
    rw [h'] at h
    exact h

lemma upperToUpper_symm (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    (hU : IsOpen U) (hV : IsOpen V) {p : ℝ × ℝ} (hpU : p ∈ U) (hp0 : p.2 = 0)
    (hUU : UpperToUpper e p) : UpperToUpper e.symm (e ⟨p, hpU⟩).val := by
  obtain ⟨ε, hε, hLL⟩ := lowerToLower_of_upperToUpper e hray hU hV hpU hp0 hUU
  let pU : ↥U := ⟨p, hpU⟩
  let v : ↥V := e pU
  let O : Set ↥V := e '' {q : ↥U | dist q.val p < ε}
  have hO : IsOpen O := by
    refine e.isOpenMap {q : ↥U | dist q.val p < ε} ?_
    have hset : {q : ↥U | dist q.val p < ε} = Metric.ball pU ε := by
      ext q; simp [Metric.mem_ball, Subtype.dist_eq, pU]
    rw [hset]; exact Metric.isOpen_ball
  have hvO : v ∈ O := ⟨pU, by
    change dist p p < ε
    simpa using hε, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO v hvO
  refine ⟨δ, hδ, fun q hq hqy => ?_⟩
  have hqO : q ∈ O := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact hq
  obtain ⟨s, hsB, hse⟩ := hqO
  have hsq : e.symm q = s := by
    rw [← hse, e.symm_apply_apply]
  have hsne : s.val.2 ≠ 0 := by
    intro hzero
    have hq2 : q.val.2 = 0 := by
      rw [← hse]
      exact (hray s).mp hzero
    linarith
  have hspos : 0 < s.val.2 := by
    rcases lt_or_gt_of_ne hsne with h | h
    · exfalso
      have hneg : (e s).val.2 < 0 := hLL s hsB h
      have hpos : 0 < (e s).val.2 := by rw [hse]; exact hqy
      linarith
    · exact h
  rw [hsq]
  exact hspos

lemma not_upperToUpper_symm (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    (hU : IsOpen U) (hV : IsOpen V) {p : ℝ × ℝ} (hpU : p ∈ U) (hp0 : p.2 = 0)
    (hnot : ¬ UpperToUpper e p) :
    ¬ UpperToUpper e.symm (e ⟨p, hpU⟩).val := by
  intro hsym
  have hv2 : (e ⟨p, hpU⟩).val.2 = 0 := (hray ⟨p, hpU⟩).mp hp0
  have h := upperToUpper_symm (e := e.symm) (hray := hray_symm e hray) (hU := hV) (hV := hU)
    (p := (e ⟨p, hpU⟩).val) (hpU := (e ⟨p, hpU⟩).property) (hp0 := hv2) hsym
  have hval : (e.symm (⟨(e ⟨p, hpU⟩).val, (e ⟨p, hpU⟩).property⟩ : ↥V)).val = p := by
    have h' := e.symm_apply_apply ⟨p, hpU⟩
    exact congrArg (fun z : ↥U => z.val) h'
  rw [hval] at h
  exact hnot (by simpa using h)

lemma mkUpperSlit_eq_self {U : Set (ℝ × ℝ)} (q : ↥SlitUpperHalfPlane) (hy : q.val ∈ U) :
    mkUpperSlit q.val hy q.property =
      (⟨Sum.inl q, by simpa [planeSlitMap] using hy⟩ : PlaneSlit U) := by
  apply Subtype.ext
  simp [mkUpperSlit]

lemma mkLowerSlit_eq_self {U : Set (ℝ × ℝ)} (q : ↥SlitLowerHalfPlane) (hy : q.val ∈ U) :
    mkLowerSlit q.val hy q.property =
      (⟨Sum.inr q, by simpa [planeSlitMap] using hy⟩ : PlaneSlit U) := by
  apply Subtype.ext
  simp [mkLowerSlit]

lemma planeSlitLiftFun_symm_apply (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    (hU : IsOpen U) (hV : IsOpen V) (y : PlaneSlit U) :
    planeSlitLiftFun e.symm (hray_symm e hray) (planeSlitLiftFun e hray y) = y := by
  rcases y with ⟨y, hy⟩
  cases y with
  | inl q =>
      let p : ↥U := ⟨q.val, by simpa [planeSlitMap] using hy⟩
      by_cases hq0 : q.val.2 = 0
      · by_cases hUU : UpperToUpper e p.val
        · have hfy : planeSlitLiftFun e hray ⟨Sum.inl q, hy⟩ =
              mkUpperSlit (e p).val (e p).property (le_of_eq ((hray p).mp hq0).symm) := by
            simpa [planeSlitLiftFun, mkUpperSlit] using
              planeSlitLiftFun_mkUpper_ray_up e hray p hq0 hUU
          rw [hfy]
          have hv0 : (e p).val.2 = 0 := (hray p).mp hq0
          have hsym : UpperToUpper e.symm (e p).val :=
            upperToUpper_symm e hray hU hV p.property hq0 hUU
          rw [planeSlitLiftFun_mkUpper_ray_up (e := e.symm) (hray := hray_symm e hray)
            (p := e p) (hp0 := hv0) (hUU := hsym)]
          apply Subtype.ext
          apply congrArg Sum.inl
          apply Subtype.ext
          change (e.symm (e p)).val = q.val
          rw [e.symm_apply_apply p]
        · have hfy : planeSlitLiftFun e hray ⟨Sum.inl q, hy⟩ =
              mkLowerSlit (e p).val (e p).property (le_of_eq ((hray p).mp hq0)) := by
            simpa [planeSlitLiftFun, mkUpperSlit] using
              planeSlitLiftFun_mkUpper_ray_down e hray p hq0 hUU
          rw [hfy]
          have hv0 : (e p).val.2 = 0 := (hray p).mp hq0
          have hsym : ¬ UpperToUpper e.symm (e p).val :=
            not_upperToUpper_symm e hray hU hV p.property hq0 hUU
          rw [planeSlitLiftFun_mkLower_ray_up (e := e.symm) (hray := hray_symm e hray)
            (p := e p) (hp0 := hv0) (hUU := hsym)]
          apply Subtype.ext
          apply congrArg Sum.inl
          apply Subtype.ext
          change (e.symm (e p)).val = q.val
          rw [e.symm_apply_apply p]
      · have hqpos : 0 < q.val.2 := lt_of_le_of_ne q.property (Ne.symm hq0)
        by_cases hpos : 0 < (e p).val.2
        · have hfy : planeSlitLiftFun e hray ⟨Sum.inl q, hy⟩ =
              mkUpperSlit (e p).val (e p).property (le_of_lt hpos) := by
            simpa [planeSlitLiftFun, mkUpperSlit] using
              planeSlitLiftFun_mkUpper_off_up e hray p hqpos hpos
          rw [hfy]
          have hpos' : 0 < (e.symm (e p)).val.2 := by
            rw [e.symm_apply_apply p]; exact hqpos
          rw [planeSlitLiftFun_mkUpper_off_up (e := e.symm) (hray := hray_symm e hray)
            (p := e p) (hp := hpos) (hpos := hpos')]
          apply Subtype.ext
          apply congrArg Sum.inl
          apply Subtype.ext
          change (e.symm (e p)).val = q.val
          rw [e.symm_apply_apply p]
        · have hne : (e p).val.2 ≠ 0 := fun hzero => hq0 ((hray p).mpr hzero)
          have hneg : (e p).val.2 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
          have hfy : planeSlitLiftFun e hray ⟨Sum.inl q, hy⟩ =
              mkLowerSlit (e p).val (e p).property (le_of_lt hneg) := by
            simpa [planeSlitLiftFun, mkUpperSlit] using
              planeSlitLiftFun_mkUpper_off_down e hray p hqpos hneg
          rw [hfy]
          have hpos' : 0 < (e.symm (e p)).val.2 := by
            rw [e.symm_apply_apply p]; exact hqpos
          rw [planeSlitLiftFun_mkLower_off_up (e := e.symm) (hray := hray_symm e hray)
            (p := e p) (hp := hneg) (hpos := hpos')]
          apply Subtype.ext
          apply congrArg Sum.inl
          apply Subtype.ext
          change (e.symm (e p)).val = q.val
          rw [e.symm_apply_apply p]
  | inr q =>
      let p : ↥U := ⟨q.val, by simpa [planeSlitMap] using hy⟩
      by_cases hq0 : q.val.2 = 0
      · by_cases hUU : UpperToUpper e p.val
        · have hfy : planeSlitLiftFun e hray ⟨Sum.inr q, hy⟩ =
              mkLowerSlit (e p).val (e p).property (le_of_eq ((hray p).mp hq0)) := by
            simpa [planeSlitLiftFun, mkLowerSlit] using
              planeSlitLiftFun_mkLower_ray_down e hray p hq0 hUU
          rw [hfy]
          have hv0 : (e p).val.2 = 0 := (hray p).mp hq0
          have hsym : UpperToUpper e.symm (e p).val :=
            upperToUpper_symm e hray hU hV p.property hq0 hUU
          rw [planeSlitLiftFun_mkLower_ray_down (e := e.symm) (hray := hray_symm e hray)
            (p := e p) (hp0 := hv0) (hUU := hsym)]
          apply Subtype.ext
          apply congrArg Sum.inr
          apply Subtype.ext
          change (e.symm (e p)).val = q.val
          rw [e.symm_apply_apply p]
        · have hfy : planeSlitLiftFun e hray ⟨Sum.inr q, hy⟩ =
              mkUpperSlit (e p).val (e p).property (le_of_eq ((hray p).mp hq0).symm) := by
            simpa [planeSlitLiftFun, mkLowerSlit] using
              planeSlitLiftFun_mkLower_ray_up e hray p hq0 hUU
          rw [hfy]
          have hv0 : (e p).val.2 = 0 := (hray p).mp hq0
          have hsym : ¬ UpperToUpper e.symm (e p).val :=
            not_upperToUpper_symm e hray hU hV p.property hq0 hUU
          rw [planeSlitLiftFun_mkUpper_ray_down (e := e.symm) (hray := hray_symm e hray)
            (p := e p) (hp0 := hv0) (hUU := hsym)]
          apply Subtype.ext
          apply congrArg Sum.inr
          apply Subtype.ext
          change (e.symm (e p)).val = q.val
          rw [e.symm_apply_apply p]
      · have hqneg : q.val.2 < 0 := lt_of_le_of_ne q.property hq0
        by_cases hpos : 0 < (e p).val.2
        · have hfy : planeSlitLiftFun e hray ⟨Sum.inr q, hy⟩ =
              mkUpperSlit (e p).val (e p).property (le_of_lt hpos) := by
            simpa [planeSlitLiftFun, mkLowerSlit] using
              planeSlitLiftFun_mkLower_off_up e hray p hqneg hpos
          rw [hfy]
          have hneg' : (e.symm (e p)).val.2 < 0 := by
            rw [e.symm_apply_apply p]; exact hqneg
          rw [planeSlitLiftFun_mkUpper_off_down (e := e.symm) (hray := hray_symm e hray)
            (p := e p) (hp := hpos) (hneg := hneg')]
          apply Subtype.ext
          apply congrArg Sum.inr
          apply Subtype.ext
          change (e.symm (e p)).val = q.val
          rw [e.symm_apply_apply p]
        · have hne : (e p).val.2 ≠ 0 := fun hzero => hq0 ((hray p).mpr hzero)
          have hneg : (e p).val.2 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
          have hfy : planeSlitLiftFun e hray ⟨Sum.inr q, hy⟩ =
              mkLowerSlit (e p).val (e p).property (le_of_lt hneg) := by
            simpa [planeSlitLiftFun, mkLowerSlit] using
              planeSlitLiftFun_mkLower_off_down e hray p hqneg hneg
          rw [hfy]
          have hneg' : (e.symm (e p)).val.2 < 0 := by
            rw [e.symm_apply_apply p]; exact hqneg
          rw [planeSlitLiftFun_mkLower_off_down (e := e.symm) (hray := hray_symm e hray)
            (p := e p) (hp := hneg) (hneg := hneg')]
          apply Subtype.ext
          apply congrArg Sum.inr
          apply Subtype.ext
          change (e.symm (e p)).val = q.val
          rw [e.symm_apply_apply p]

/-! ### The lifted homeomorphism -/

/-- **Lift of a ray-preserving homeomorphism between open subsets of the plane to the plane slit
models.**  The two banks over a ray point are matched according to the locally constant side on
which `e` maps a small upper half-neighbourhood. -/
@[expose] noncomputable def planeSlitLift (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (hU : IsOpen U) (hV : IsOpen V) :
    PlaneSlit U ≃ₜ PlaneSlit V where
  toFun := planeSlitLiftFun e hray
  invFun := planeSlitLiftFun e.symm (hray_symm e hray)
  left_inv := planeSlitLiftFun_symm_apply e hray hU hV
  right_inv := by
    intro y
    simpa using planeSlitLiftFun_symm_apply (e := e.symm) (hray := hray_symm e hray) hV hU y
  continuous_toFun := continuous_planeSlitLiftFun e hray hU hV
  continuous_invFun := continuous_planeSlitLiftFun e.symm (hray_symm e hray) hV hU

lemma planeSlitMap_planeSlitLift (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) (hU : IsOpen U) (hV : IsOpen V)
    (y : PlaneSlit U) :
    planeSlitMap (planeSlitLift e hray hU hV y).val = (e (planeSlitBase y)).val :=
  planeSlitLiftFun_project e hray y

/-- **Existence form of the plane slit lift.** -/
theorem exists_planeSlitLift (hU : IsOpen U) (hV : IsOpen V)
    (e : ↥U ≃ₜ ↥V) (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0) :
    ∃ e' : ↥(planeSlitMap ⁻¹' U) ≃ₜ ↥(planeSlitMap ⁻¹' V),
      ∀ y : ↥(planeSlitMap ⁻¹' U),
        planeSlitMap (e' y).val = (e ⟨planeSlitMap y.val, y.property⟩).val :=
  ⟨planeSlitLift e hray hU hV, fun y => planeSlitMap_planeSlitLift e hray hU hV y⟩
end
end TauCeti
