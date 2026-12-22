/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.Topology.Retraction.CutFinalize

/-!
# A global bank label for the tame-ray cut boundary

The chosen slice charts `interiorSliceChart R t` of a `TameBoundaryRay` are arbitrary witnesses
of `TameRay.interior_flat`; reflecting a chart preserves the slice property.  Hence the local
side functions `tameSide` need not be coherent across overlaps.  This file constructs a global
bank label `σ` on the local bank points over the ray, which is locally constant on each chart
piece, agrees with `tameSide` on the base chart, and is invariant under the overlap
homeomorphisms `tameOverlapHomeo`.  The construction transports the base-chart side along the
ray parameter interval.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z]
  {bd : Set Z} {p : Z}

/-! ### The two local bank points over a ray point -/

/-- The local `true` bank point of a ray chart over `R.ray.rho t`. -/
@[expose] noncomputable def bankUpper (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i) :
    cutY R hbd i :=
  match i, h with
  | none, h => absurd ⟨t, rfl⟩ h
  | some none, h =>
      let q : HalfPlaneModel := (goodBaseChart R) (R.ray.rho t)
      have hq_target : q ∈ (goodBaseChart R).target := (goodBaseChart R).map_source h
      have hq2 : q.val.2 = 0 := (goodBaseChart_mem_ray_iff R h).mp ⟨t, rfl⟩
      have hq0 : 0 ≤ q.val.2 := by rw [hq2]
      ⟨Sum.inl ⟨q, hq0⟩, by
        change baseLocalCutGluing.q (Sum.inl ⟨q, hq0⟩) ∈ (goodBaseChart R).target
        simpa [baseLocalCutGluing] using hq_target⟩
  | some (some s), h =>
      let q : ℝ × ℝ := (interiorChart R hbd s) (R.ray.rho t)
      have hq_target : q ∈ (interiorChart R hbd s).target :=
        (interiorChart R hbd s).map_source h
      have hq2 : q.2 = 0 := (interiorChart_mem_ray_iff R hbd s h).mp ⟨t, rfl⟩
      mkUpperSlit q hq_target (by rw [hq2])

/-- The local `false` bank point of a ray chart over `R.ray.rho t`. -/
@[expose] noncomputable def bankLower (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i) :
    cutY R hbd i :=
  match i, h with
  | none, h => absurd ⟨t, rfl⟩ h
  | some none, h =>
      let q : HalfPlaneModel := (goodBaseChart R) (R.ray.rho t)
      have hq_target : q ∈ (goodBaseChart R).target := (goodBaseChart R).map_source h
      have hq2 : q.val.2 = 0 := (goodBaseChart_mem_ray_iff R h).mp ⟨t, rfl⟩
      have hq0 : q.val.2 ≤ 0 := by rw [hq2]
      ⟨Sum.inr ⟨q, hq0⟩, by
        change baseLocalCutGluing.q (Sum.inr ⟨q, hq0⟩) ∈ (goodBaseChart R).target
        simpa [baseLocalCutGluing] using hq_target⟩
  | some (some s), h =>
      let q : ℝ × ℝ := (interiorChart R hbd s) (R.ray.rho t)
      have hq_target : q ∈ (interiorChart R hbd s).target :=
        (interiorChart R hbd s).map_source h
      have hq2 : q.2 = 0 := (interiorChart_mem_ray_iff R hbd s h).mp ⟨t, rfl⟩
      mkLowerSlit q hq_target (by rw [hq2])

lemma bankUpper_side (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i) :
    tameSide R hbd i (bankUpper R hbd i t h) = true := by
  cases i with
  | none => exact absurd h (by simp [cutCover])
  | some j =>
      cases j with
      | none => rfl
      | some s => rfl

lemma bankLower_side (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i) :
    tameSide R hbd i (bankLower R hbd i t h) = false := by
  cases i with
  | none => exact absurd h (by simp [cutCover])
  | some j =>
      cases j with
      | none => rfl
      | some s => rfl

lemma bankUpper_ne_bankLower (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i) :
    bankUpper R hbd i t h ≠ bankLower R hbd i t h := by
  intro heq
  have h1 := bankUpper_side R hbd i t h
  have h2 := bankLower_side R hbd i t h
  rw [heq] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

lemma bankUpper_q (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i) :
    ((tameLocalCutGluing R hbd i).q (bankUpper R hbd i t h) : Z) = R.ray.rho t := by
  cases i with
  | none => exact absurd h (by simp [cutCover])
  | some j =>
      cases j with
      | none =>
          rw [tameLocalCutGluing_q_eq R hbd (some none)]
          change (((cutGluing R hbd (some none)).q (bankUpper R hbd (some none) t h) : Z)) = _
          rw [cutGluing_base_q_apply R hbd]
          change (goodBaseChart R).symm
            (baseLocalCutGluing.q (bankUpper R hbd (some none) t h).val) = _
          have hleft : (goodBaseChart R) (R.ray.rho t) ∈ (goodBaseChart R).target :=
            (goodBaseChart R).map_source h
          have hval : baseLocalCutGluing.q (bankUpper R hbd (some none) t h).val =
              (goodBaseChart R) (R.ray.rho t) := rfl
          rw [hval, (goodBaseChart R).left_inv h]
      | some s =>
          rw [tameLocalCutGluing_q_eq R hbd (some (some s))]
          change (((cutGluing R hbd (some (some s))).q
            (bankUpper R hbd (some (some s)) t h) : Z)) = _
          rw [cutGluing_int_q_apply R hbd s]
          change (interiorChart R hbd s).symm
            (planeSlitMap (bankUpper R hbd (some (some s)) t h).val) = _
          have hval : planeSlitMap (bankUpper R hbd (some (some s)) t h).val =
              (interiorChart R hbd s) (R.ray.rho t) := rfl
          rw [hval, (interiorChart R hbd s).left_inv h]

lemma bankLower_q (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i) :
    ((tameLocalCutGluing R hbd i).q (bankLower R hbd i t h) : Z) = R.ray.rho t := by
  cases i with
  | none => exact absurd h (by simp [cutCover])
  | some j =>
      cases j with
      | none =>
          rw [tameLocalCutGluing_q_eq R hbd (some none)]
          change (((cutGluing R hbd (some none)).q (bankLower R hbd (some none) t h) : Z)) = _
          rw [cutGluing_base_q_apply R hbd]
          change (goodBaseChart R).symm
            (baseLocalCutGluing.q (bankLower R hbd (some none) t h).val) = _
          have hval : baseLocalCutGluing.q (bankLower R hbd (some none) t h).val =
              (goodBaseChart R) (R.ray.rho t) := rfl
          rw [hval, (goodBaseChart R).left_inv h]
      | some s =>
          rw [tameLocalCutGluing_q_eq R hbd (some (some s))]
          change (((cutGluing R hbd (some (some s))).q
            (bankLower R hbd (some (some s)) t h) : Z)) = _
          rw [cutGluing_int_q_apply R hbd s]
          change (interiorChart R hbd s).symm
            (planeSlitMap (bankLower R hbd (some (some s)) t h).val) = _
          have hval : planeSlitMap (bankLower R hbd (some (some s)) t h).val =
              (interiorChart R hbd s) (R.ray.rho t) := rfl
          rw [hval, (interiorChart R hbd s).left_inv h]


lemma bankUpper_q' (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i) :
    ((tameLocalCutGluing R hbd i).q (bankUpper R hbd i t h) : Z) = R.ray.rho t :=
  bankUpper_q R hbd i t h

/-- Every point of a ray chart over `R.ray.rho t` is one of the two bank points; the bank is
detected by `tameSide`. -/
lemma bank_eq_upper_or_lower (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (h : R.ray.rho t ∈ cutCover R hbd i)
    (y : cutY R hbd i)
    (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t) :
    (y = bankUpper R hbd i t h ∧ tameSide R hbd i y = true) ∨
      (y = bankLower R hbd i t h ∧ tameSide R hbd i y = false) := by
  cases i with
  | none => exact absurd h (by simp [cutCover])
  | some j =>
      cases j with
      | none =>
          rw [tameLocalCutGluing_q_eq R hbd (some none)] at hy
          rw [cutGluing_base_q_apply R hbd] at hy
          have hq : baseLocalCutGluing.q y.val = (goodBaseChart R) (R.ray.rho t) := by
            have h1 := congrArg (goodBaseChart R) hy
            simpa [(goodBaseChart R).right_inv y.property] using h1
          have hq2 : ((goodBaseChart R) (R.ray.rho t)).val.2 = 0 :=
            (goodBaseChart_mem_ray_iff R h).mp ⟨t, rfl⟩
          rcases y with ⟨s, hs⟩
          cases s with
          | inl a =>
              left
              have ha : (a : HalfPlaneModel) = (goodBaseChart R) (R.ray.rho t) := by
                simpa [baseLocalCutGluing] using hq
              have hyeq : (⟨Sum.inl a, hs⟩ : cutY R hbd (some none)) =
                  bankUpper R hbd (some none) t h := by
                apply Subtype.ext
                exact congrArg Sum.inl (Subtype.ext ha)
              exact ⟨hyeq, by rw [hyeq]; exact bankUpper_side R hbd _ t h⟩
          | inr b =>
              right
              have hb : (b : HalfPlaneModel) = (goodBaseChart R) (R.ray.rho t) := by
                simpa [baseLocalCutGluing] using hq
              have hyeq : (⟨Sum.inr b, hs⟩ : cutY R hbd (some none)) =
                  bankLower R hbd (some none) t h := by
                apply Subtype.ext
                exact congrArg Sum.inr (Subtype.ext hb)
              exact ⟨hyeq, by rw [hyeq]; exact bankLower_side R hbd _ t h⟩
      | some s =>
          rw [tameLocalCutGluing_q_eq R hbd (some (some s))] at hy
          rw [cutGluing_int_q_apply R hbd s] at hy
          have hq : planeSlitMap y.val = (interiorChart R hbd s) (R.ray.rho t) := by
            have hmem : planeSlitMap y.val ∈ (interiorChart R hbd s).target := y.property
            have h1 := congrArg (interiorChart R hbd s) hy
            simpa [(interiorChart R hbd s).right_inv hmem] using h1
          have hq2 : ((interiorChart R hbd s) (R.ray.rho t)).2 = 0 :=
            (interiorChart_mem_ray_iff R hbd s h).mp ⟨t, rfl⟩
          rcases y with ⟨s', hs'⟩
          cases s' with
          | inl a =>
              left
              have ha : (a : ℝ × ℝ) = (interiorChart R hbd s) (R.ray.rho t) := by
                simpa [planeSlitMap] using hq
              have hyeq : (⟨Sum.inl a, hs'⟩ : cutY R hbd (some (some s))) =
                  bankUpper R hbd (some (some s)) t h := by
                apply Subtype.ext
                exact congrArg Sum.inl (Subtype.ext ha)
              exact ⟨hyeq, by rw [hyeq]; exact bankUpper_side R hbd _ t h⟩
          | inr b =>
              right
              have hb : (b : ℝ × ℝ) = (interiorChart R hbd s) (R.ray.rho t) := by
                simpa [planeSlitMap] using hq
              have hyeq : (⟨Sum.inr b, hs'⟩ : cutY R hbd (some (some s))) =
                  bankLower R hbd (some (some s)) t h := by
                apply Subtype.ext
                exact congrArg Sum.inr (Subtype.ext hb)
              exact ⟨hyeq, by rw [hyeq]; exact bankLower_side R hbd _ t h⟩

/-- The side flip of the overlap homeomorphism `tameOverlapHomeo i j` at the ray point
`R.ray.rho t`: `true` when it exchanges the two banks. -/
@[expose] noncomputable def bankFlip (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i j : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (hi : R.ray.rho t ∈ cutCover R hbd i)
    (hj : R.ray.rho t ∈ cutCover R hbd j) : Bool :=
  !(tameSide R hbd j ((tameOverlapHomeo R hbd i j
    ⟨bankUpper R hbd i t hi, by rw [bankUpper_q R hbd i t hi]; exact hj⟩).val))

/-- At any overlap point over `R.ray.rho t`, the difference of the two local side labels is
`bankFlip`. -/
lemma bankFlip_eq_overlap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i j : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (hi : R.ray.rho t ∈ cutCover R hbd i)
    (hj : R.ray.rho t ∈ cutCover R hbd j)
    (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j)
    (hy : ((tameLocalCutGluing R hbd i).q y.val : Z) = R.ray.rho t) :
    (tameSide R hbd i y.val ^^
      tameSide R hbd j (tameOverlapHomeo R hbd i j y).val) =
        bankFlip R hbd i j t hi hj := by
  let yU : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j :=
    ⟨bankUpper R hbd i t hi, by rw [bankUpper_q R hbd i t hi]; exact hj⟩
  let yL : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j :=
    ⟨bankLower R hbd i t hi, by rw [bankLower_q R hbd i t hi]; exact hj⟩
  have hyune : yU ≠ yL := by
    intro h
    exact bankUpper_ne_bankLower R hbd i t hi
      (congrArg (fun z : Overlap (cutCover R hbd) (cutY R hbd)
        (tameLocalCutGluing R hbd) i j => z.val) h)
  have hqU : ((tameLocalCutGluing R hbd i).q yU.val : Z) = R.ray.rho t :=
    bankUpper_q R hbd i t hi
  have hqL : ((tameLocalCutGluing R hbd i).q yL.val : Z) = R.ray.rho t :=
    bankLower_q R hbd i t hi
  rcases bank_eq_upper_or_lower R hbd i t hi y.val hy with ⟨hyU, _⟩ | ⟨hyL, _⟩
  · have hyeq : y = yU := Subtype.ext hyU
    rw [hyeq]
    simp [bankFlip, yU, bankUpper_side R hbd i t hi]
  · have hyeq : y = yL := Subtype.ext hyL
    have hll : tameSide R hbd i yL.val = false := bankLower_side R hbd i t hi
    rw [hyeq, hll]
    -- compare the image of `yL` with the image of `yU`
    let a : cutY R hbd j := (tameOverlapHomeo R hbd i j yU).val
    let b : cutY R hbd j := (tameOverlapHomeo R hbd i j yL).val
    have haq : ((tameLocalCutGluing R hbd j).q a : Z) = R.ray.rho t := by
      dsimp [a]
      rw [tameOverlapHomeo_q_comm R hbd i j yU]
      exact hqU
    have hbq : ((tameLocalCutGluing R hbd j).q b : Z) = R.ray.rho t := by
      dsimp [b]
      rw [tameOverlapHomeo_q_comm R hbd i j yL]
      exact hqL
    have hab : a ≠ b := by
      intro h
      have h' : (tameOverlapHomeo R hbd i j yU) = (tameOverlapHomeo R hbd i j yL) :=
        Subtype.ext h
      exact hyune ((tameOverlapHomeo R hbd i j).injective h')
    rcases bank_eq_upper_or_lower R hbd j t hj a haq with ⟨haU, hsa⟩ | ⟨haL, hsa⟩ <;>
      rcases bank_eq_upper_or_lower R hbd j t hj b hbq with ⟨hbU, hsb⟩ | ⟨hbL, hsb⟩
    · exact absurd (haU.trans hbU.symm) hab
    · have hflip : bankFlip R hbd i j t hi hj = false := by
        simp [bankFlip, yU, a, hsa]
      rw [hflip]
      simp [b, hsb]
    · have hflip : bankFlip R hbd i j t hi hj = true := by
        simp [bankFlip, yU, a, hsa]
      rw [hflip]
      simp [b, hsb]
    · exact absurd (haL.trans hbL.symm) hab

/-! ### The ray parameter and the base-chart interval -/

/-- The ray parameter of a point on the ray (chosen from the range membership). -/
@[expose] noncomputable def rayParam (R : TameBoundaryRay Z bd p) {z : Z}
    (h : z ∈ range R.ray.rho) : ↥(Ico (0 : ℝ) 1) :=
  Classical.choose h

lemma rayParam_rho (R : TameBoundaryRay Z bd p) {z : Z}
    (h : z ∈ range R.ray.rho) : R.ray.rho (rayParam R h) = z :=
  Classical.choose_spec h

lemma rayParam_eq_of_rho_eq (R : TameBoundaryRay Z bd p) {z : Z}
    (h : z ∈ range R.ray.rho) {t : ↥(Ico (0 : ℝ) 1)} (ht : R.ray.rho t = z) :
    rayParam R h = t := by
  apply R.ray.injective
  rw [rayParam_rho R h, ht]

lemma ne_none_of_q_eq_rho (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {i : CutIndex} {y : cutY R hbd i} {t : ↥(Ico (0 : ℝ) 1)}
    (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t) : i ≠ none := by
  intro hi
  subst hi
  have hy' : (y.val : Z) = R.ray.rho t := hy
  exact y.property ⟨t, hy'.symm⟩

lemma exists_baseNbd (R : TameBoundaryRay Z bd p) :
    ∃ δ > 0, ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) < δ →
      R.ray.rho t ∈ (goodBaseChart R).source := by
  have hmem : R.ray.rho (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈
      (goodBaseChart R).source := by
    rw [R.ray.rho_zero]
    exact goodBaseChart_p_mem R
  have hcont : ContinuousAt R.ray.rho (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) :=
    R.ray.continuous_rho.continuousAt
  have hpre : R.ray.rho ⁻¹' (goodBaseChart R).source ∈
      𝓝 (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) :=
    hcont.preimage_mem_nhds ((goodBaseChart R).open_source.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨ε, hε, fun t ht => ?_⟩
  apply hball
  rw [Metric.mem_ball]
  have hdist : dist t (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) = (t : ℝ) := by
    rw [Subtype.dist_eq]
    simp [Real.dist_eq, abs_of_nonneg t.property.1]
  rw [hdist]
  exact ht

noncomputable def baseNbd (R : TameBoundaryRay Z bd p) : ℝ :=
  Classical.choose (exists_baseNbd R)

lemma baseNbd_pos (R : TameBoundaryRay Z bd p) : 0 < baseNbd R :=
  (Classical.choose_spec (exists_baseNbd R)).1

lemma rho_mem_base_of_lt_baseNbd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {t : ↥(Ico (0 : ℝ) 1)} (ht : (t : ℝ) < baseNbd R) :
    R.ray.rho t ∈ cutCover R hbd (some none) :=
  (Classical.choose_spec (exists_baseNbd R)).2 t ht

lemma rho_mem_base_of_lt_baseDelta (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {t : ↥(Ico (0 : ℝ) 1)} (ht : (t : ℝ) < baseDelta R) :
    R.ray.rho t ∈ cutCover R hbd (some none) := by
  classical
  change R.ray.rho t ∈ (goodBaseChart R).source
  rw [goodBaseChart_source, baseTargetCut.eq_1]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) < 1 := t.property.2
  have hsrc : R.ray.rho t ∈ (baseHalfStripChart R).source :=
    baseDelta_mem_source R ht0 ht1 ht
  refine ⟨hsrc, ?_⟩
  have hspec := (Classical.choose_spec R.base_halfstrip).2.2 t
    (by rwa [baseHalfStripChart.eq_1] at hsrc)
  rw [baseHalfStripChart.eq_1]
  change ((Classical.choose R.base_halfstrip) (R.ray.rho t)).val.1 < baseDelta R
  rw [hspec.1]
  exact ht

lemma lt_baseDelta_of_mem_base (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {t : ↥(Ico (0 : ℝ) 1)} (ht : R.ray.rho t ∈ cutCover R hbd (some none)) :
    (t : ℝ) < baseDelta R := by
  classical
  change R.ray.rho t ∈ (goodBaseChart R).source at ht
  have hspec := (goodBaseChart_ray_coord R t ht).1
  have h2 : ((goodBaseChart R) (R.ray.rho t)).val.1 < baseDelta R := by
    have h := ht
    rw [goodBaseChart_source, baseTargetCut.eq_1] at h
    have h' : ((baseHalfStripChart R) (R.ray.rho t)).val.1 < baseDelta R := h.2
    rwa [← goodBaseChart_coe] at h'
  rw [hspec] at h2
  exact h2

/-! ### The overlap flip properties needed for the global transport -/

/-- Local constancy of the overlap flip in the ray point. -/
@[expose] def BankFlipLocal (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : Prop :=
  ∀ (i j : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (hi : R.ray.rho t ∈ cutCover R hbd i)
    (hj : R.ray.rho t ∈ cutCover R hbd j),
    ∃ V ∈ 𝓝 (R.ray.rho t), ∀ (t' : ↥(Ico (0 : ℝ) 1))
      (hi' : R.ray.rho t' ∈ cutCover R hbd i) (hj' : R.ray.rho t' ∈ cutCover R hbd j),
      R.ray.rho t' ∈ V → bankFlip R hbd i j t' hi' hj' = bankFlip R hbd i j t hi hj

/-- The cocycle identity for the overlap flip. -/
@[expose] def BankFlipCocycle (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : Prop :=
  (∀ (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (hi : R.ray.rho t ∈ cutCover R hbd i),
      bankFlip R hbd i i t hi hi = false) ∧
    (∀ (i j k : CutIndex) (t : ↥(Ico (0 : ℝ) 1))
      (hi : R.ray.rho t ∈ cutCover R hbd i) (hj : R.ray.rho t ∈ cutCover R hbd j)
      (hk : R.ray.rho t ∈ cutCover R hbd k),
      bankFlip R hbd i k t hi hk =
        (bankFlip R hbd i j t hi hj ^^ bankFlip R hbd j k t hj hk))

/-- The ray part of the base chart source is an initial interval of the ray. -/
@[expose] def BaseChartInitial (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : Prop :=
  ∀ t : ↥(Ico (0 : ℝ) 1), R.ray.rho t ∈ cutCover R hbd (some none) →
    (t : ℝ) < baseDelta R

lemma baseChartInitial (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    BaseChartInitial R hbd :=
  fun t ht => lt_baseDelta_of_mem_base R hbd ht

/-- A correction family on a parameter prefix: `f i y` decides whether the local side of the
chart `i` at `z = q_i y` is flipped relative to the base chart. -/
@[expose] def IsSol (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (r : ℝ)
    (f : (i : CutIndex) → cutY R hbd i → Bool) : Prop :=
    (∀ (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (y : cutY R hbd i),
        ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t → (t : ℝ) < r →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U, ∀ (t' : ↥(Ico (0 : ℝ) 1)),
          ((tameLocalCutGluing R hbd i).q y' : Z) = R.ray.rho t' → (t' : ℝ) < r →
          f i y' = f i y) ∧
      (∀ (t : ↥(Ico (0 : ℝ) 1)) (y : cutY R hbd (some none)),
        ((tameLocalCutGluing R hbd (some none)).q y : Z) = R.ray.rho t → (t : ℝ) < r →
        f (some none) y = false) ∧
      (∀ (i j : CutIndex) (t : ↥(Ico (0 : ℝ) 1))
        (hi : R.ray.rho t ∈ cutCover R hbd i) (hj : R.ray.rho t ∈ cutCover R hbd j)
        (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) = R.ray.rho t → (t : ℝ) < r →
        f j (tameOverlapHomeo R hbd i j y).val =
          (f i y.val ^^ bankFlip R hbd i j t hi hj)) ∧
      (∀ (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (hi : R.ray.rho t ∈ cutCover R hbd i),
        (t : ℝ) < r →
        f i (bankUpper R hbd i t hi) = f i (bankLower R hbd i t hi))

/-- Existence of a correction family on a parameter prefix. -/
@[expose] def Solvable (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (r : ℝ) : Prop :=
  ∃ f, IsSol R hbd r f

/-! ### The solution on an initial interval around the basepoint -/

lemma q_mem_cutCover (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ (i : CutIndex) (y : cutY R hbd i),
      ((tameLocalCutGluing R hbd i).q y : Z) ∈ cutCover R hbd i
  | none, y => by
      change (y.val : Z) ∈ (range R.ray.rho)ᶜ
      exact y.property
  | some none, y => by
      rw [tameLocalCutGluing_q_eq R hbd (some none), cutGluing_base_q_apply R hbd]
      change (goodBaseChart R).symm (baseLocalCutGluing.q y.val) ∈ (goodBaseChart R).source
      exact (goodBaseChart R).map_target y.property
  | some (some s), y => by
      rw [tameLocalCutGluing_q_eq R hbd (some (some s)), cutGluing_int_q_apply R hbd s]
      change (interiorChart R hbd s).symm (planeSlitMap y.val) ∈
        (interiorChart R hbd s).source
      exact (interiorChart R hbd s).map_target y.property

/-- The correction bit determined by the base chart at a ray point covered by the base chart. -/
@[expose] noncomputable def baseCorrection (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ico (0 : ℝ) 1)) (hb : R.ray.rho t ∈ cutCover R hbd (some none))
    (i : CutIndex) (hi : R.ray.rho t ∈ cutCover R hbd i) : Bool :=
  match i with
  | none => false
  | some none => false
  | some (some s) => bankFlip R hbd (some none) (some (some s)) t hb hi

lemma baseCorrection_none (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ico (0 : ℝ) 1)) (hb : R.ray.rho t ∈ cutCover R hbd (some none))
    (hi : R.ray.rho t ∈ cutCover R hbd none) :
    baseCorrection R hbd t hb none hi = false := rfl

lemma baseCorrection_base (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ico (0 : ℝ) 1)) (hb : R.ray.rho t ∈ cutCover R hbd (some none))
    (hi : R.ray.rho t ∈ cutCover R hbd (some none)) :
    baseCorrection R hbd t hb (some none) hi = false := rfl

lemma baseCorrection_interior (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ico (0 : ℝ) 1)) (hb : R.ray.rho t ∈ cutCover R hbd (some none))
    (s : ↥(Ioo (0 : ℝ) 1))
    (hi : R.ray.rho t ∈ cutCover R hbd (some (some s))) :
    baseCorrection R hbd t hb (some (some s)) hi =
      bankFlip R hbd (some none) (some (some s)) t hb hi := rfl

/-- The correction family on the initial interval: compare every chart with the base chart. -/
@[expose] noncomputable def baseSolF (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    (i : CutIndex) → cutY R hbd i → Bool :=
  by
    classical
    exact fun i y =>
      if h : ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho then
        if hb : R.ray.rho (rayParam R h) ∈ cutCover R hbd (some none) then
          baseCorrection R hbd (rayParam R h) hb i
            (by rw [rayParam_rho R h]; exact q_mem_cutCover R hbd i y)
        else false
      else false

lemma baseSolF_eq_of_q_eq (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {i : CutIndex} {y : cutY R hbd i} {t : ↥(Ico (0 : ℝ) 1)}
    (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t)
    (hb : R.ray.rho t ∈ cutCover R hbd (some none))
    (hi : R.ray.rho t ∈ cutCover R hbd i) :
    baseSolF R hbd i y =
      baseCorrection R hbd t hb i hi := by
  have hray : ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho :=
    ⟨t, hy.symm⟩
  have hparam : rayParam R hray = t := by
    apply rayParam_eq_of_rho_eq
    exact hy.symm
  unfold baseSolF
  rw [dif_pos hray]
  have hb' : R.ray.rho (rayParam R hray) ∈ cutCover R hbd (some none) := by
    rw [hparam]; exact hb
  rw [dif_pos hb']
  subst hparam
  cases i with
  | none => rfl
  | some j =>
      cases j with
      | none => rfl
      | some s => rfl

lemma solvable_of_base_covers (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    (hbase : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) < r →
      R.ray.rho t ∈ cutCover R hbd (some none))
    (hloc : BankFlipLocal R hbd) (hcoc : BankFlipCocycle R hbd) :
    Solvable R hbd r := by
  refine ⟨baseSolF R hbd, ?_, ?_, ?_, ?_⟩
  · intro i t y hy ht
    cases i with
    | none =>
        exact absurd rfl (ne_none_of_q_eq_rho R hbd hy)
    | some j =>
        cases j with
        | none =>
            refine ⟨univ, Filter.univ_mem, ?_⟩
            intro y' _ t' hy' ht'
            rw [baseSolF_eq_of_q_eq R hbd hy' (hbase t' ht')
                  (by rw [← hy']; exact q_mem_cutCover R hbd (some none) y'),
                baseSolF_eq_of_q_eq R hbd hy (hbase t ht)
                  (by rw [← hy]; exact q_mem_cutCover R hbd (some none) y)]
            rw [baseCorrection_base, baseCorrection_base]
        | some s =>
            have hi : R.ray.rho t ∈ cutCover R hbd (some (some s)) := by
              rw [← hy]; exact q_mem_cutCover R hbd (some (some s)) y
            have hb := hbase t ht
            rcases hloc (some none) (some (some s)) t hb hi with ⟨V, hV, hflip⟩
            obtain ⟨W, hWV, hWopen, hρW⟩ := mem_nhds_iff.mp hV
            have hopen : IsOpen (W ∩ (goodBaseChart R).source) :=
              hWopen.inter (goodBaseChart R).open_source
            have hmem : R.ray.rho t ∈ W ∩ (goodBaseChart R).source := ⟨hρW, hb⟩
            have hcont : ContinuousAt ((tameLocalCutGluing R hbd (some (some s))).q) y :=
              (tameLocalCutGluing R hbd (some (some s))).q.continuous.continuousAt
            have hU : ((tameLocalCutGluing R hbd (some (some s))).q) ⁻¹'
                ((Subtype.val : cutCover R hbd (some (some s)) → Z) ⁻¹'
                  (W ∩ (goodBaseChart R).source)) ∈ 𝓝 y :=
              hcont.preimage_mem_nhds (by
                have hmemq : (((tameLocalCutGluing R hbd (some (some s))).q y : Z) ∈
                    W ∩ (goodBaseChart R).source) := by
                  rw [hy]; exact hmem
                exact (hopen.preimage continuous_subtypeVal).mem_nhds hmemq)
            refine ⟨_, hU, ?_⟩
            intro y' hyU t' hy't' ht'
            have hmem' : R.ray.rho t' ∈ W ∩ (goodBaseChart R).source := by
              rw [← hy't']; exact hyU
            have hb' : R.ray.rho t' ∈ cutCover R hbd (some none) := hmem'.2
            have hi' : R.ray.rho t' ∈ cutCover R hbd (some (some s)) := by
              rw [← hy't']; exact q_mem_cutCover R hbd (some (some s)) y'
            rw [baseSolF_eq_of_q_eq R hbd hy't' hb' hi',
                baseSolF_eq_of_q_eq R hbd hy hb hi]
            rw [baseCorrection_interior, baseCorrection_interior]
            exact hflip t' hb' hi' (hWV hmem'.1)
  · intro t y hy ht
    have hb := hbase t ht
    rw [baseSolF_eq_of_q_eq R hbd hy hb
          (by rw [← hy]; exact q_mem_cutCover R hbd (some none) y)]
    rw [baseCorrection_base]
  · intro i j t hi hj y hy ht
    have hi_ne : i ≠ none := ne_none_of_q_eq_rho R hbd hy
    have hqj : ((tameLocalCutGluing R hbd j).q
        (tameOverlapHomeo R hbd i j y).val : Z) = R.ray.rho t := by
      rw [tameOverlapHomeo_q_comm R hbd i j y]; exact hy
    have hj_ne : j ≠ none := ne_none_of_q_eq_rho R hbd hqj
    have hb := hbase t ht
    rw [baseSolF_eq_of_q_eq R hbd hqj hb hj,
        baseSolF_eq_of_q_eq R hbd hy hb hi]
    cases i with
    | none => exact absurd rfl hi_ne
    | some i' =>
        cases i' with
        | none =>
            cases j with
            | none => exact absurd rfl hj_ne
            | some j' =>
                cases j' with
                | none =>
                    rw [baseCorrection_base]
                    have hbb : bankFlip R hbd (some none) (some none) t hi hj = false :=
                      hcoc.1 (some none) t hb
                    rw [hbb]
                    rfl
                | some s =>
                    rw [baseCorrection_base, baseCorrection_interior]
                    have hx : bankFlip R hbd (some none) (some (some s)) t hb hj =
                        bankFlip R hbd (some none) (some (some s)) t hi hj := rfl
                    rw [← hx]
                    cases bankFlip R hbd (some none) (some (some s)) t hb hj <;> rfl
        | some s =>
            cases j with
            | none => exact absurd rfl hj_ne
            | some j' =>
                cases j' with
                | none =>
                    rw [baseCorrection_base, baseCorrection_interior]
                    have hc := hcoc.2 (some none) (some (some s)) (some none) t hb hi hb
                    rw [hcoc.1 (some none) t hb] at hc
                    exact hc
                | some r =>
                    rw [baseCorrection_interior, baseCorrection_interior]
                    exact hcoc.2 (some none) (some (some s)) (some (some r)) t hb hi hj
  · intro i t hi ht
    have hb := hbase t ht
    rw [baseSolF_eq_of_q_eq R hbd (bankUpper_q R hbd i t hi) hb hi,
        baseSolF_eq_of_q_eq R hbd (bankLower_q R hbd i t hi) hb hi]

lemma solvable_base (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hloc : BankFlipLocal R hbd) (hcoc : BankFlipCocycle R hbd) :
    Solvable R hbd (baseNbd R) :=
  solvable_of_base_covers R hbd (fun t ht => rho_mem_base_of_lt_baseNbd R hbd ht) hloc hcoc

lemma solvable_baseDelta (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hloc : BankFlipLocal R hbd) (hcoc : BankFlipCocycle R hbd) :
    Solvable R hbd (baseDelta R) :=
  solvable_of_base_covers R hbd (fun t ht => rho_mem_base_of_lt_baseDelta R hbd ht) hloc hcoc

lemma isSol_mono (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r r' : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} (hf : IsSol R hbd r f) (hr : r' ≤ r) :
    IsSol R hbd r' f := by
  rcases hf with ⟨h1, h2, h3, h4⟩
  exact ⟨fun i t y hy ht => by
      rcases h1 i t y hy (lt_of_lt_of_le ht hr) with ⟨U, hU, hf⟩
      exact ⟨U, hU, fun y' hy' t' hq' ht' => hf y' hy' t' hq' (lt_of_lt_of_le ht' hr)⟩,
    fun t y hy ht => h2 t y hy (lt_of_lt_of_le ht hr),
    fun i j t hi hj y hy ht => h3 i j t hi hj y hy (lt_of_lt_of_le ht hr),
    fun i t hi ht => h4 i t hi (lt_of_lt_of_le ht hr)⟩


end
end TauCeti
