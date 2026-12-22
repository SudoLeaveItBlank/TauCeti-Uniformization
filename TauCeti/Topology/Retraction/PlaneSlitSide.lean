/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.GlobalCut

/-!
# Lifting plane slit models along ray-preserving homeomorphisms

Let `U V ⊆ ℝ × ℝ` be open and let `e : U ≃ₜ V` be a homeomorphism preserving the ray
`{y = 0}` (`p.2 = 0 ↔ (e p).2 = 0`).  Along the ray, `e` maps a small upper half-neighbourhood
of a ray point into one of the two open half-planes `{y > 0}` and `{y < 0}`; this side is locally
constant and the lower half-neighbourhood is mapped to the opposite side.  This produces a lift
`planeSlitLift e : (planeSlitMap ⁻¹' U) ≃ₜ (planeSlitMap ⁻¹' V)` over `e`, matching the two banks
of the cut along the ray.

The second part identifies the base slit model over the region `{x > 0}` with the plane slit
model and lifts the chart transition `interiorChart t ∘ (goodBaseChart)⁻¹`.  Together these
give the overlap homeomorphisms `hq` (and their compatibility `hq_comm` with the folding maps)
required by `TauCeti.exists_cutGluing_of_tameBoundaryRay`, hence a global `CutGluing` from a
`TameBoundaryRay`.
-/

public section

open Set Topology Filter

namespace TauCeti
noncomputable section

variable {U V : Set (ℝ × ℝ)}

/-! ### Side signs at ray points -/

/-- `e` maps a small upper half-neighbourhood of `p` into the upper open half-plane. -/
@[expose] def UpperToUpper (e : ↥U ≃ₜ ↥V) (p : ℝ × ℝ) : Prop :=
  ∃ ε > 0, ∀ q : ↥U, dist q.val p < ε → 0 < q.val.2 → 0 < (e q).val.2

/-- `e` maps a small upper half-neighbourhood of `p` into the lower open half-plane. -/
@[expose] def UpperToLower (e : ↥U ≃ₜ ↥V) (p : ℝ × ℝ) : Prop :=
  ∃ ε > 0, ∀ q : ↥U, dist q.val p < ε → 0 < q.val.2 → (e q).val.2 < 0

/-- `e` maps a small lower half-neighbourhood of `p` into the upper open half-plane. -/
@[expose] def LowerToUpper (e : ↥U ≃ₜ ↥V) (p : ℝ × ℝ) : Prop :=
  ∃ ε > 0, ∀ q : ↥U, dist q.val p < ε → q.val.2 < 0 → 0 < (e q).val.2

/-- `e` maps a small lower half-neighbourhood of `p` into the lower open half-plane. -/
@[expose] def LowerToLower (e : ↥U ≃ₜ ↥V) (p : ℝ × ℝ) : Prop :=
  ∃ ε > 0, ∀ q : ↥U, dist q.val p < ε → q.val.2 < 0 → (e q).val.2 < 0

lemma dist_snd_le_dist_prod (x y : ℝ × ℝ) : dist x.2 y.2 ≤ dist x y := by
  rw [Prod.dist_eq]; exact le_max_right _ _

lemma dist_fst_le_dist_prod (x y : ℝ × ℝ) : dist x.1 y.1 ≤ dist x y := by
  rw [Prod.dist_eq]; exact le_max_left _ _

lemma dist_ray_upper (p : ℝ × ℝ) (hp0 : p.2 = 0) {a : ℝ} (ha : 0 < a) :
    dist ((p.1, a) : ℝ × ℝ) p = a := by
  rw [Prod.dist_eq, hp0]
  change max (dist (p.1 : ℝ) p.1) (dist a (0 : ℝ)) = a
  rw [dist_self, Real.dist_eq, sub_zero, abs_of_pos ha]
  exact max_eq_right (le_of_lt ha)

lemma dist_ray_lower (p : ℝ × ℝ) (hp0 : p.2 = 0) {a : ℝ} (ha : 0 < a) :
    dist ((p.1, -a) : ℝ × ℝ) p = a := by
  rw [Prod.dist_eq, hp0]
  change max (dist (p.1 : ℝ) p.1) (dist (-a) (0 : ℝ)) = a
  rw [dist_self, Real.dist_eq]
  have h : -a - 0 = -a := by ring
  rw [h, abs_neg, abs_of_pos ha]
  exact max_eq_right (le_of_lt ha)

/-- The upper half-ball `{x | dist x p < ε ∧ 0 < x.2}` is preconnected. -/
lemma isPreconnected_upperBall (p : ℝ × ℝ) (ε : ℝ) :
    IsPreconnected {x : ℝ × ℝ | dist x p < ε ∧ 0 < x.2} := by
  have hconv : Convex ℝ {x : ℝ × ℝ | dist x p < ε ∧ 0 < x.2} := by
    intro x hx y hy a b ha hb hab
    constructor
    · exact (convex_ball p ε) hx.1 hy.1 ha hb hab
    · have hx2 : 0 < x.2 := hx.2
      have hy2 : 0 < y.2 := hy.2
      have hpos : 0 < a * x.2 + b * y.2 := by
        rcases eq_or_lt_of_le ha with h | h
        · have hb1 : b = 1 := by linarith
          rw [← h, zero_mul, zero_add, hb1, one_mul]; exact hy2
        · exact add_pos_of_pos_of_nonneg (mul_pos h hx2) (mul_nonneg hb (le_of_lt hy2))
      simpa using hpos
  exact hconv.isPreconnected

/-- The lower half-ball `{x | dist x p < ε ∧ x.2 < 0}` is preconnected. -/
lemma isPreconnected_lowerBall (p : ℝ × ℝ) (ε : ℝ) :
    IsPreconnected {x : ℝ × ℝ | dist x p < ε ∧ x.2 < 0} := by
  have hconv : Convex ℝ {x : ℝ × ℝ | dist x p < ε ∧ x.2 < 0} := by
    intro x hx y hy a b ha hb hab
    constructor
    · exact (convex_ball p ε) hx.1 hy.1 ha hb hab
    · have hx2 : x.2 < 0 := hx.2
      have hy2 : y.2 < 0 := hy.2
      have hneg : a * x.2 + b * y.2 < 0 := by
        rcases eq_or_lt_of_le ha with h | h
        · have hb1 : b = 1 := by linarith
          rw [← h, zero_mul, zero_add, hb1, one_mul]; exact hy2
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx2)
            (mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy2))
      simpa using hneg
  exact hconv.isPreconnected

lemma isPreconnected_upperBall_subtype {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} {ε : ℝ}
    (hball : Metric.ball p ε ⊆ U) :
    IsPreconnected {q : ↥U | dist q.val p < ε ∧ 0 < q.val.2} := by
  let S : Set (ℝ × ℝ) := {x | dist x p < ε ∧ 0 < x.2}
  have hSpre : IsPreconnected S := isPreconnected_upperBall p ε
  have hSU : S ⊆ U := fun x hx => hball hx.1
  have himg : (Subtype.val : ↥U → ℝ × ℝ) '' {q : ↥U | dist q.val p < ε ∧ 0 < q.val.2} = S := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hx
      exact ⟨⟨x, hSU hx⟩, hx, rfl⟩
  have hind : IsInducing (Subtype.val : ↥U → ℝ × ℝ) := IsInducing.subtypeVal
  have hiff := hind.isPreconnected_image
    (f := (Subtype.val : ↥U → ℝ × ℝ)) (s := {q : ↥U | dist q.val p < ε ∧ 0 < q.val.2})
  rw [himg] at hiff
  exact hiff.mp hSpre

lemma isPreconnected_lowerBall_subtype {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} {ε : ℝ}
    (hball : Metric.ball p ε ⊆ U) :
    IsPreconnected {q : ↥U | dist q.val p < ε ∧ q.val.2 < 0} := by
  let S : Set (ℝ × ℝ) := {x | dist x p < ε ∧ x.2 < 0}
  have hSpre : IsPreconnected S := isPreconnected_lowerBall p ε
  have hSU : S ⊆ U := fun x hx => hball hx.1
  have himg : (Subtype.val : ↥U → ℝ × ℝ) '' {q : ↥U | dist q.val p < ε ∧ q.val.2 < 0} = S := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hx
      exact ⟨⟨x, hSU hx⟩, hx, rfl⟩
  have hind : IsInducing (Subtype.val : ↥U → ℝ × ℝ) := IsInducing.subtypeVal
  have hiff := hind.isPreconnected_image
    (f := (Subtype.val : ↥U → ℝ × ℝ)) (s := {q : ↥U | dist q.val p < ε ∧ q.val.2 < 0})
  rw [himg] at hiff
  exact hiff.mp hSpre

/-- Near a ray point, the sign of the second coordinate of the image is constant on each
half-ball. -/
lemma sign_eq_on_upperBall (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    {p : ℝ × ℝ} {ε : ℝ} (hball : Metric.ball p ε ⊆ U)
    (q0 q : ↥U) (hq0 : dist q0.val p < ε) (hq0y : 0 < q0.val.2)
    (hq : dist q.val p < ε) (hqy : 0 < q.val.2) :
    0 < (e q).val.2 ↔ 0 < (e q0).val.2 := by
  let T : Set ↥U := {r : ↥U | dist r.val p < ε ∧ 0 < r.val.2}
  have hT : IsPreconnected T := isPreconnected_upperBall_subtype hball
  have hcont : Continuous (fun r : ↥U => (e r).val.2) :=
    continuous_snd.comp (continuous_subtypeVal.comp e.continuous)
  have hne : ∀ r : ↥U, dist r.val p < ε → 0 < r.val.2 → (e r).val.2 ≠ 0 := by
    intro r _hr hry hzero
    have : r.val.2 = 0 := (hray r).mpr hzero
    linarith
  have hq0mem : q0 ∈ T := ⟨hq0, hq0y⟩
  have hqmem : q ∈ T := ⟨hq, hqy⟩
  have key : ∀ a b : ↥U, a ∈ T → b ∈ T →
      0 < (e a).val.2 → 0 < (e b).val.2 := by
    intro a b ha hb hapos
    by_contra hbnot
    have hbneg : (e b).val.2 < 0 :=
      lt_of_le_of_ne (le_of_not_gt hbnot) (hne b hb.1 hb.2)
    have hiv := hT.intermediate_value hb ha (hcont.continuousOn.mono (subset_univ T))
    have h0 : (0 : ℝ) ∈ Icc ((e b).val.2) ((e a).val.2) :=
      ⟨le_of_lt hbneg, le_of_lt hapos⟩
    obtain ⟨r, hr, hr0⟩ := hiv h0
    exact hne r hr.1 hr.2 hr0
  exact ⟨fun h => key q q0 hqmem hq0mem h, fun h => key q0 q hq0mem hqmem h⟩

/-- The analogous sign-constancy on a lower half-ball. -/
lemma sign_eq_on_lowerBall (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    {p : ℝ × ℝ} {ε : ℝ} (hball : Metric.ball p ε ⊆ U)
    (q0 q : ↥U) (hq0 : dist q0.val p < ε) (hq0y : q0.val.2 < 0)
    (hq : dist q.val p < ε) (hqy : q.val.2 < 0) :
    0 < (e q).val.2 ↔ 0 < (e q0).val.2 := by
  let T : Set ↥U := {r : ↥U | dist r.val p < ε ∧ r.val.2 < 0}
  have hT : IsPreconnected T := isPreconnected_lowerBall_subtype hball
  have hcont : Continuous (fun r : ↥U => (e r).val.2) :=
    continuous_snd.comp (continuous_subtypeVal.comp e.continuous)
  have hne : ∀ r : ↥U, dist r.val p < ε → r.val.2 < 0 → (e r).val.2 ≠ 0 := by
    intro r _hr hry hzero
    have : r.val.2 = 0 := (hray r).mpr hzero
    linarith
  have hq0mem : q0 ∈ T := ⟨hq0, hq0y⟩
  have hqmem : q ∈ T := ⟨hq, hqy⟩
  have key : ∀ a b : ↥U, a ∈ T → b ∈ T →
      0 < (e a).val.2 → 0 < (e b).val.2 := by
    intro a b ha hb hapos
    by_contra hbnot
    have hbneg : (e b).val.2 < 0 :=
      lt_of_le_of_ne (le_of_not_gt hbnot) (hne b hb.1 hb.2)
    have hiv := hT.intermediate_value hb ha (hcont.continuousOn.mono (subset_univ T))
    have h0 : (0 : ℝ) ∈ Icc ((e b).val.2) ((e a).val.2) :=
      ⟨le_of_lt hbneg, le_of_lt hapos⟩
    obtain ⟨r, hr, hr0⟩ := hiv h0
    exact hne r hr.1 hr.2 hr0
  exact ⟨fun h => key q q0 hqmem hq0mem h, fun h => key q0 q hq0mem hqmem h⟩

/-- At a ray point, `e` maps a small upper half-ball into exactly one open half-plane. -/
lemma upperSide_dichotomy (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    (hU : IsOpen U) {p : ℝ × ℝ} (hpU : p ∈ U) (hp0 : p.2 = 0) :
    (UpperToUpper e p ∧ ¬ UpperToLower e p) ∨ (UpperToLower e p ∧ ¬ UpperToUpper e p) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hpU
  have hq0dist : dist (((p.1, ε / 2) : ℝ × ℝ)) p < ε := by
    rw [dist_ray_upper p hp0 (by linarith)]
    linarith
  let q0 : ↥U := ⟨(p.1, ε / 2), hball (Metric.mem_ball.mpr hq0dist)⟩
  have hq0mem : dist q0.val p < ε := hq0dist
  have hq0y : 0 < q0.val.2 := by change 0 < ε / 2; linarith
  have hq0ne : (e q0).val.2 ≠ 0 := by
    intro hzero
    have : q0.val.2 = 0 := (hray q0).mpr hzero
    linarith
  have key := fun q (hq : dist q.val p < ε) (hqy : 0 < q.val.2) =>
    sign_eq_on_upperBall e hray hball q0 q hq0mem hq0y hq hqy
  rcases lt_or_gt_of_ne hq0ne with hneg | hpos
  · right
    have hUL : UpperToLower e p := by
      refine ⟨ε, hε, fun q hq hqy => ?_⟩
      have hiff := key q hq hqy
      have hnot : ¬ 0 < (e q).val.2 := by
        rw [hiff]; exact not_lt.mpr (le_of_lt hneg)
      have hqne : (e q).val.2 ≠ 0 := by
        intro hzero
        have : q.val.2 = 0 := (hray q).mpr hzero
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hnot) hqne
    refine ⟨hUL, ?_⟩
    rintro ⟨ε', hε', hUU'⟩
    have hrdist1 : dist (((p.1, min ε ε' / 2) : ℝ × ℝ)) p < ε := by
      rw [dist_ray_upper p hp0 (by have : 0 < min ε ε' := lt_min hε hε'; linarith)]
      have hle : min ε ε' ≤ ε := min_le_left _ _
      linarith
    have hrdist2 : dist (((p.1, min ε ε' / 2) : ℝ × ℝ)) p < ε' := by
      rw [dist_ray_upper p hp0 (by have : 0 < min ε ε' := lt_min hε hε'; linarith)]
      have hle : min ε ε' ≤ ε' := min_le_right _ _
      linarith
    let r : ↥U := ⟨(p.1, min ε ε' / 2), hball (Metric.mem_ball.mpr hrdist1)⟩
    have hrε : dist r.val p < ε := hrdist1
    have hrε' : dist r.val p < ε' := hrdist2
    have hry : 0 < r.val.2 := by
      change 0 < min ε ε' / 2
      have : 0 < min ε ε' := lt_min hε hε'
      linarith
    have hposr : 0 < (e r).val.2 := hUU' r hrε' hry
    have hnegq0 : 0 < (e q0).val.2 := (key r hrε hry).mp hposr
    linarith
  · left
    have hUU : UpperToUpper e p :=
      ⟨ε, hε, fun q hq hqy => (key q hq hqy).mpr hpos⟩
    refine ⟨hUU, ?_⟩
    rintro ⟨ε', hε', hUL'⟩
    have hrdist1 : dist (((p.1, min ε ε' / 2) : ℝ × ℝ)) p < ε := by
      rw [dist_ray_upper p hp0 (by have : 0 < min ε ε' := lt_min hε hε'; linarith)]
      have hle : min ε ε' ≤ ε := min_le_left _ _
      linarith
    have hrdist2 : dist (((p.1, min ε ε' / 2) : ℝ × ℝ)) p < ε' := by
      rw [dist_ray_upper p hp0 (by have : 0 < min ε ε' := lt_min hε hε'; linarith)]
      have hle : min ε ε' ≤ ε' := min_le_right _ _
      linarith
    let r : ↥U := ⟨(p.1, min ε ε' / 2), hball (Metric.mem_ball.mpr hrdist1)⟩
    have hrε : dist r.val p < ε := hrdist1
    have hrε' : dist r.val p < ε' := hrdist2
    have hry : 0 < r.val.2 := by
      change 0 < min ε ε' / 2
      have : 0 < min ε ε' := lt_min hε hε'
      linarith
    have hrpos : 0 < (e r).val.2 := (key r hrε hry).mpr hpos
    have hrneg : (e r).val.2 < 0 := hUL' r hrε' hry
    linarith

lemma upperToUpper_or_upperToLower (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    (hU : IsOpen U) {p : ℝ × ℝ} (hpU : p ∈ U) (hp0 : p.2 = 0) :
    UpperToUpper e p ∨ UpperToLower e p := by
  rcases upperSide_dichotomy e hray hU hpU hp0 with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

lemma disjoint_upperToUpper_upperToLower (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    (hU : IsOpen U) {p : ℝ × ℝ} (hpU : p ∈ U) (hp0 : p.2 = 0) :
    ¬ (UpperToUpper e p ∧ UpperToLower e p) := by
  rcases upperSide_dichotomy e hray hU hpU hp0 with h | h
  · exact fun hh => h.2 hh.2
  · exact fun hh => h.2 hh.1

lemma upperToUpper_of_close_ray (e : ↥U ≃ₜ ↥V) {p p' : ℝ × ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hUU : ∀ q : ↥U, dist q.val p < ε → 0 < q.val.2 → 0 < (e q).val.2)
    (hclose : dist p' p < ε / 2) : UpperToUpper e p' := by
  refine ⟨ε / 2, by linarith, fun q hq hqy => ?_⟩
  apply hUU q _ hqy
  calc dist q.val p ≤ dist q.val p' + dist p' p := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hq hclose
    _ = ε := by ring

lemma upperToLower_of_close_ray (e : ↥U ≃ₜ ↥V) {p p' : ℝ × ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hUL : ∀ q : ↥U, dist q.val p < ε → 0 < q.val.2 → (e q).val.2 < 0)
    (hclose : dist p' p < ε / 2) : UpperToLower e p' := by
  refine ⟨ε / 2, by linarith, fun q hq hqy => ?_⟩
  apply hUL q _ hqy
  calc dist q.val p ≤ dist q.val p' + dist p' p := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hq hclose
    _ = ε := by ring

lemma lowerToLower_of_upperToUpper (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    (hU : IsOpen U) (hV : IsOpen V) {p : ℝ × ℝ} (hpU : p ∈ U) (hp0 : p.2 = 0)
    (hUU : UpperToUpper e p) : LowerToLower e p := by
  obtain ⟨ε0, hε0, hUU'⟩ := hUU
  obtain ⟨ε1, hε1, hball⟩ := Metric.isOpen_iff.mp hU p hpU
  let ε := min ε0 ε1
  have hεpos : 0 < ε := lt_min hε0 hε1
  have hεle0 : ε ≤ ε0 := min_le_left _ _
  have hεle1 : ε ≤ ε1 := min_le_right _ _
  have hUUε : ∀ q : ↥U, dist q.val p < ε → 0 < q.val.2 → 0 < (e q).val.2 :=
    fun q hq hqy => hUU' q (lt_of_lt_of_le hq hεle0) hqy
  have hballε : Metric.ball p ε ⊆ U := fun x hx => hball (by
    rw [Metric.mem_ball] at hx ⊢
    exact lt_of_lt_of_le hx hεle1)
  let O : Set ↥V := e '' {q : ↥U | dist q.val p < ε}
  have hO : IsOpen O := by
    refine e.isOpenMap {q : ↥U | dist q.val p < ε} ?_
    have hset : {q : ↥U | dist q.val p < ε} = Metric.ball (⟨p, hpU⟩ : ↥U) ε := by
      ext q; simp [Metric.mem_ball, Subtype.dist_eq]
    rw [hset]; exact Metric.isOpen_ball
  let v : ↥V := e ⟨p, hpU⟩
  have hv2 : v.val.2 = 0 := (hray ⟨p, hpU⟩).mp hp0
  have hvO : v ∈ O := ⟨⟨p, hpU⟩, by simp [hεpos], rfl⟩
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.isOpen_iff.mp hO v hvO
  obtain ⟨ρ, hρ, hballV⟩ := Metric.isOpen_iff.mp hV v.val v.property
  set η := min δ1 ρ / 2 with hηdef
  have hηpos : 0 < η := by
    have hm : 0 < min δ1 ρ := lt_min hδ1 hρ
    rw [hηdef]; linarith
  have hηltρ : η < ρ := by
    rw [hηdef]
    have hm : min δ1 ρ ≤ ρ := min_le_right _ _
    have hmpos : 0 < min δ1 ρ := lt_min hδ1 hρ
    linarith [hm, hmpos]
  have hηltδ1 : η < δ1 := by
    rw [hηdef]
    have hm : min δ1 ρ ≤ δ1 := min_le_left _ _
    have hmpos : 0 < min δ1 ρ := lt_min hδ1 hρ
    linarith [hm, hmpos]
  have hw0V : ((v.val.1, -η) : ℝ × ℝ) ∈ V := by
    apply hballV
    rw [Metric.mem_ball, dist_ray_lower v.val hv2 hηpos]
    exact hηltρ
  let w : ↥V := ⟨((v.val.1, -η) : ℝ × ℝ), hw0V⟩
  have hwO : w ∈ O := by
    apply hball1
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist ((v.val.1, -η) : ℝ × ℝ) v.val < δ1
    rw [dist_ray_lower v.val hv2 hηpos]
    exact hηltδ1
  obtain ⟨r, hrB, hre⟩ := hwO
  have hr2 : (e r).val.2 = -η := by
    have hval := congrArg (fun z : ↥V => z.val) hre
    change (e r).val = ((v.val.1, -η) : ℝ × ℝ) at hval
    rw [hval]
  have hre2 : (e r).val.2 < 0 := by rw [hr2]; linarith
  have hrne : r.val.2 ≠ 0 := by
    intro hzero
    have : (e r).val.2 = 0 := (hray r).mp hzero
    linarith
  have hrneg : r.val.2 < 0 := by
    rcases lt_or_gt_of_ne hrne with h | h
    · exact h
    · exfalso; exact absurd (hUUε r hrB h) (not_lt.mpr (le_of_lt hre2))
  refine ⟨ε, hεpos, fun q hq hqy => ?_⟩
  have hiff := sign_eq_on_lowerBall e hray hballε r q hrB hrneg hq hqy
  have hnot : ¬ 0 < (e q).val.2 := by
    rw [hiff]; exact not_lt.mpr (le_of_lt hre2)
  have hqne : (e q).val.2 ≠ 0 := by
    intro hzero
    have : q.val.2 = 0 := (hray q).mpr hzero
    linarith
  exact lt_of_le_of_ne (le_of_not_gt hnot) hqne

lemma lowerToUpper_of_upperToLower (e : ↥U ≃ₜ ↥V)
    (hray : ∀ p : ↥U, p.val.2 = 0 ↔ (e p).val.2 = 0)
    (hU : IsOpen U) (hV : IsOpen V) {p : ℝ × ℝ} (hpU : p ∈ U) (hp0 : p.2 = 0)
    (hUL : UpperToLower e p) : LowerToUpper e p := by
  obtain ⟨ε0, hε0, hUL'⟩ := hUL
  obtain ⟨ε1, hε1, hball⟩ := Metric.isOpen_iff.mp hU p hpU
  let ε := min ε0 ε1
  have hεpos : 0 < ε := lt_min hε0 hε1
  have hεle0 : ε ≤ ε0 := min_le_left _ _
  have hεle1 : ε ≤ ε1 := min_le_right _ _
  have hULε : ∀ q : ↥U, dist q.val p < ε → 0 < q.val.2 → (e q).val.2 < 0 :=
    fun q hq hqy => hUL' q (lt_of_lt_of_le hq hεle0) hqy
  let O : Set ↥V := e '' {q : ↥U | dist q.val p < ε}
  have hO : IsOpen O := by
    refine e.isOpenMap {q : ↥U | dist q.val p < ε} ?_
    have hset : {q : ↥U | dist q.val p < ε} = Metric.ball (⟨p, hpU⟩ : ↥U) ε := by
      ext q; simp [Metric.mem_ball, Subtype.dist_eq]
    rw [hset]; exact Metric.isOpen_ball
  let v : ↥V := e ⟨p, hpU⟩
  have hv2 : v.val.2 = 0 := (hray ⟨p, hpU⟩).mp hp0
  have hvO : v ∈ O := ⟨⟨p, hpU⟩, by simp [hεpos], rfl⟩
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.isOpen_iff.mp hO v hvO
  obtain ⟨ρ, hρ, hballV⟩ := Metric.isOpen_iff.mp hV v.val v.property
  set η := min δ1 ρ / 2 with hηdef
  have hηpos : 0 < η := by
    have hm : 0 < min δ1 ρ := lt_min hδ1 hρ
    rw [hηdef]; linarith
  have hηltρ : η < ρ := by
    rw [hηdef]
    have hm : min δ1 ρ ≤ ρ := min_le_right _ _
    have hmpos : 0 < min δ1 ρ := lt_min hδ1 hρ
    linarith [hm, hmpos]
  have hηltδ1 : η < δ1 := by
    rw [hηdef]
    have hm : min δ1 ρ ≤ δ1 := min_le_left _ _
    have hmpos : 0 < min δ1 ρ := lt_min hδ1 hρ
    linarith [hm, hmpos]
  have hw0V : ((v.val.1, η) : ℝ × ℝ) ∈ V := by
    apply hballV
    rw [Metric.mem_ball, dist_ray_upper v.val hv2 hηpos]
    exact hηltρ
  let w : ↥V := ⟨((v.val.1, η) : ℝ × ℝ), hw0V⟩
  have hwO : w ∈ O := by
    apply hball1
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist ((v.val.1, η) : ℝ × ℝ) v.val < δ1
    rw [dist_ray_upper v.val hv2 hηpos]
    exact hηltδ1
  obtain ⟨r, hrB, hre⟩ := hwO
  have hr2 : (e r).val.2 = η := by
    have hval := congrArg (fun z : ↥V => z.val) hre
    change (e r).val = ((v.val.1, η) : ℝ × ℝ) at hval
    rw [hval]
  have hre2 : 0 < (e r).val.2 := by rw [hr2]; exact hηpos
  have hrne : r.val.2 ≠ 0 := by
    intro hzero
    have : (e r).val.2 = 0 := (hray r).mp hzero
    linarith
  have hrneg : r.val.2 < 0 := by
    rcases lt_or_gt_of_ne hrne with h | h
    · exact h
    · exfalso; exact absurd (hULε r hrB h) (not_lt.mpr (le_of_lt hre2))
  refine ⟨ε, hεpos, fun q hq hqy => ?_⟩
  have hiff := sign_eq_on_lowerBall e hray (fun x hx => hball (by
    rw [Metric.mem_ball] at hx ⊢
    exact lt_of_lt_of_le hx hεle1)) r q hrB hrneg hq hqy
  exact hiff.mpr hre2


end
end TauCeti
