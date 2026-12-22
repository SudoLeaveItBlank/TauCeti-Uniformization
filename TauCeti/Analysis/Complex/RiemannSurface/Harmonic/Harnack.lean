/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
import TauCeti.Analysis.PDE.Harnack.Planar
import TauCeti.Topology.Compactness.LocalComparison

/-!
# Harnack's inequality for harmonic functions on Riemann surfaces

A nonnegative harmonic function on a Riemann surface satisfies the planar Harnack inequality in
every holomorphic chart. On a coordinate disc `ball z R` contained in the chart target and in the
harmonicity domain, the values at the centre and at any interior point `w` are compared by the
standard factors `(R - ‖w - z‖) / (R + ‖w - z‖)` and `(R + ‖w - z‖) / (R - ‖w - z‖)`; on a smaller
closed disc `closedBall z r` with `r < R`, any two values differ by at most
`((R + r) / (R - r)) ^ 2`.

The planar inputs are `InnerProductSpace.HarmonicOnNhd.harnack_inequality_center` and
`InnerProductSpace.HarmonicOnNhd.harnack_inequality` from `TauCeti.Analysis.PDE.Harnack.Planar`,
transported to surfaces by `TauCeti.RiemannSurface.harmonicOnNhd_iff_of_mem_maximalAtlas`.

## Main declarations

* `TauCeti.RiemannSurface.HarmonicOnNhd.harnack_inequality_center`: the centered two-sided Harnack
  comparison in a chart.
* `TauCeti.RiemannSurface.HarmonicOnNhd.harnack_inequality`: the pairwise Harnack inequality on a
  smaller closed coordinate disc.
* `..._of_mem_maximalAtlas`: the corresponding chart-source forms, for a function harmonic on the
  whole source of a chart of the holomorphic maximal atlas.
* `TauCeti.RiemannSurface.IsCompact.harnack_inequality`: the global Harnack inequality on a
  compact subset of a preconnected open set of a Riemann surface.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 2, Section 2.2, Theorem 11.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 2.5.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → ℝ} {U : Set X}

/-- The representative `f ∘ e.symm` of a function harmonic on `U` is planar harmonic on a coordinate
disc `ball z R` contained in `e.target` and mapped by `e.symm` into `U`. -/
private theorem harmonicOnNhd_comp_symm_of_ball [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hf : HarmonicOnNhd f U) {z : ℂ} {R : ℝ} (hball : Metric.ball z R ⊆ e.target)
    (hmap : MapsTo e.symm (Metric.ball z R) U) :
    InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (Metric.ball z R) := by
  have hf' : ∀ y ∈ U, HarmonicAt f y := (harmonicOnNhd_def f U).1 hf
  have hV : HarmonicOnNhd f (U ∩ e.source) :=
    (harmonicOnNhd_def f (U ∩ e.source)).2 fun y hy => hf' y hy.1
  -- The chart representative is planar harmonic on the image of `U ∩ e.source`.
  have hchart : InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (e '' (U ∩ e.source)) :=
    (harmonicOnNhd_iff_of_mem_maximalAtlas (f := f) he inter_subset_right).1 hV
  -- The coordinate disc is contained in that image.
  have hdisc : Metric.ball z R ⊆ e '' (U ∩ e.source) := by
    intro v hv
    have hv_target : v ∈ e.target := hball hv
    exact ⟨e.symm v, ⟨hmap hv, e.map_target hv_target⟩, e.right_inv hv_target⟩
  exact hchart.mono hdisc

/-- **Centered Harnack inequality in a holomorphic chart.** Let `f` be harmonic and nonnegative on
a set `U` of a Riemann surface, let `e` be a chart of the holomorphic maximal atlas, and let
`ball z R` be a coordinate disc contained in the chart target whose inverse image under `e` lies
in `U`. Then for every `w ∈ ball z R`,
`(R - ‖w - z‖) / (R + ‖w - z‖) * f (e.symm z) ≤ f (e.symm w)`, and the reverse comparison holds
with the reciprocal factor. -/
theorem HarmonicOnNhd.harnack_inequality_center [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hf : HarmonicOnNhd f U) {z : ℂ} {R : ℝ} (hball : Metric.ball z R ⊆ e.target)
    (hmap : MapsTo e.symm (Metric.ball z R) U)
    (hnonneg : ∀ w ∈ Metric.ball z R, 0 ≤ f (e.symm w)) {w : ℂ} (hw : w ∈ Metric.ball z R) :
    (R - ‖w - z‖) / (R + ‖w - z‖) * f (e.symm z) ≤ f (e.symm w) ∧
      f (e.symm w) ≤ (R + ‖w - z‖) / (R - ‖w - z‖) * f (e.symm z) :=
  (harmonicOnNhd_comp_symm_of_ball (f := f) (U := U) he hf hball hmap).harnack_inequality_center
    hnonneg hw

/-- **Pairwise Harnack inequality in a holomorphic chart.** Let `f` be harmonic and nonnegative on
a set `U` of a Riemann surface, let `ball z R` be a coordinate disc inside the chart target and in
the harmonicity domain, and let `r < R`. Then any two values of `f` at points of `closedBall z r`
are within the factor `((R + r) / (R - r)) ^ 2` of each other. -/
theorem HarmonicOnNhd.harnack_inequality [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hf : HarmonicOnNhd f U) {z : ℂ} {R r : ℝ} (hrR : r < R)
    (hball : Metric.ball z R ⊆ e.target) (hmap : MapsTo e.symm (Metric.ball z R) U)
    (hnonneg : ∀ w ∈ Metric.ball z R, 0 ≤ f (e.symm w)) {x y : ℂ}
    (hx : x ∈ Metric.closedBall z r) (hy : y ∈ Metric.closedBall z r) :
    f (e.symm x) ≤ ((R + r) / (R - r)) ^ 2 * f (e.symm y) :=
  (harmonicOnNhd_comp_symm_of_ball (f := f) (U := U) he hf hball hmap).harnack_inequality
    hnonneg hrR hx hy

/-- **Centered Harnack inequality on a chart domain.** If `f` is harmonic on the source of a
chart `e` of the holomorphic maximal atlas, then its representative satisfies the centered planar
Harnack inequality on every coordinate disc inside the chart target. -/
theorem HarmonicOnNhd.harnack_inequality_center_of_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hf : HarmonicOnNhd f e.source) {z : ℂ} {R : ℝ} (hball : Metric.ball z R ⊆ e.target)
    (hnonneg : ∀ w ∈ Metric.ball z R, 0 ≤ f (e.symm w)) {w : ℂ} (hw : w ∈ Metric.ball z R) :
    (R - ‖w - z‖) / (R + ‖w - z‖) * f (e.symm z) ≤ f (e.symm w) ∧
      f (e.symm w) ≤ (R + ‖w - z‖) / (R - ‖w - z‖) * f (e.symm z) :=
  HarmonicOnNhd.harnack_inequality_center (f := f) (U := e.source) he hf hball
    (fun _ hw => e.map_target (hball hw)) hnonneg hw

/-- **Pairwise Harnack inequality on a chart domain.** If `f` is harmonic on the source of a chart
`e` of the holomorphic maximal atlas, then any two values of `f` on a closed coordinate disc
`closedBall z r` inside the chart target (with `r < R` and `ball z R` in the target) are within the
factor `((R + r) / (R - r)) ^ 2` of each other. -/
theorem HarmonicOnNhd.harnack_inequality_of_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hf : HarmonicOnNhd f e.source) {z : ℂ} {R r : ℝ} (hrR : r < R)
    (hball : Metric.ball z R ⊆ e.target)
    (hnonneg : ∀ w ∈ Metric.ball z R, 0 ≤ f (e.symm w)) {x y : ℂ}
    (hx : x ∈ Metric.closedBall z r) (hy : y ∈ Metric.closedBall z r) :
    f (e.symm x) ≤ ((R + r) / (R - r)) ^ 2 * f (e.symm y) :=
  HarmonicOnNhd.harnack_inequality (f := f) (U := e.source) he hf hrR hball
    (fun _ hw => e.map_target (hball hw)) hnonneg hx hy

/-! ### The global Harnack inequality -/

/-- Local Harnack estimate: at every point `a` of an open set `U`, a coordinate ball around `a`
gives a common constant comparing all nonnegative harmonic functions on `U` at `a` and at points
of a smaller coordinate ball. -/
private theorem exists_local_harnack [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} (hU : IsOpen U) {a : X} (ha : a ∈ U) :
    ∃ V ∈ 𝓝[U] a, ∃ C : ℝ, 0 < C ∧
      ∀ f : X → ℝ, HarmonicOnNhd f U → (∀ z ∈ U, 0 ≤ f z) →
        ∀ z ∈ V, f z ≤ C * f a ∧ f a ≤ C * f z := by
  set e := chartAt ℂ a
  have hae : a ∈ e.source := mem_chart_source ℂ a
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas a
  -- A radius `R > 0` such that the coordinate ball of radius `R` about `e a` lies in the chart
  -- target and is mapped back into `U`.
  have htarget : ∀ᶠ z in 𝓝 (e a), z ∈ e.target := e.open_target.mem_nhds (e.map_source hae)
  have hpre : ∀ᶠ z in 𝓝 (e a), e.symm z ∈ U :=
    (e.tendsto_symm hae).eventually (hU.mem_nhds ha)
  obtain ⟨R, hR, hballR⟩ := Metric.eventually_nhds_iff.mp (htarget.and hpre)
  -- Use the canonical ball of radius `R / 3`, on which the planar Harnack factor is `4`.
  set r : ℝ := R / 3 with hr_def
  have hr : 0 < r := by rw [hr_def]; exact div_pos hR (by norm_num)
  have h3r : 3 * r = R := by rw [hr_def]; ring
  let V : Set X := e.source ∩ e ⁻¹' Metric.ball (e a) r
  have hV_nhds : V ∈ 𝓝 a := by
    have hsrc : e.source ∈ 𝓝 a := e.open_source.mem_nhds hae
    have hpre_ball : e ⁻¹' Metric.ball (e a) r ∈ 𝓝 a :=
      (e.continuousAt hae).preimage_mem_nhds (Metric.ball_mem_nhds (e a) hr)
    exact Filter.inter_mem hsrc hpre_ball
  refine ⟨V, nhdsWithin_le_nhds hV_nhds, 4, by norm_num, ?_⟩
  intro f hf hnonneg z hz
  have hw_closed : e z ∈ Metric.closedBall (e a) r := Metric.ball_subset_closedBall hz.2
  have ha_closed : e a ∈ Metric.closedBall (e a) r := Metric.mem_closedBall_self hr.le
  have hball3 : Metric.ball (e a) (3 * r) ⊆ e.target := by
    intro w hw
    rw [h3r] at hw
    have hb : w ∈ e.target ∧ e.symm w ∈ U := hballR (Metric.mem_ball.mp hw)
    exact hb.1
  have hmap3 : MapsTo e.symm (Metric.ball (e a) (3 * r)) U := by
    intro w hw
    rw [h3r] at hw
    have hb : w ∈ e.target ∧ e.symm w ∈ U := hballR (Metric.mem_ball.mp hw)
    exact hb.2
  have hnonneg' : ∀ w ∈ Metric.ball (e a) (3 * r), 0 ≤ f (e.symm w) :=
    fun w hw => hnonneg _ (hmap3 hw)
  have hfac : ((3 * r + r) / (3 * r - r)) ^ 2 = (4 : ℝ) := by
    have hne : 3 * r - r ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hz_eq : e.symm (e z) = z := e.left_inv hz.1
  have ha_eq : e.symm (e a) = a := e.left_inv hae
  have h₁ := HarmonicOnNhd.harnack_inequality (f := f) (U := U) he hf (z := e a)
    (R := 3 * r) (r := r) (by linarith) hball3 hmap3 hnonneg' hw_closed ha_closed
  have h₂ := HarmonicOnNhd.harnack_inequality (f := f) (U := U) he hf (z := e a)
    (R := 3 * r) (r := r) (by linarith) hball3 hmap3 hnonneg' ha_closed hw_closed
  rw [hfac, hz_eq, ha_eq] at h₁ h₂
  exact ⟨h₁, h₂⟩

namespace IsCompact

/-- **Global Harnack inequality on a Riemann surface.** Let `K` be a compact subset of a
preconnected open set `U` of a Riemann surface. There is a constant `C`, depending only on `K`
and `U`, such that every function `f : X → ℝ` harmonic and nonnegative on `U` satisfies
`f x ≤ C * f y` for all `x, y ∈ K`; that is, `sup_K f ≤ C * inf_K f`. -/
theorem harnack_inequality [IsManifold 𝓘(ℂ) 1 X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hUc : IsPreconnected U) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ f : X → ℝ, HarmonicOnNhd f U → (∀ z ∈ U, 0 ≤ f z) →
      ∀ x ∈ K, ∀ y ∈ K, f x ≤ C * f y := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, by simp⟩
  let F := {f : X → ℝ // HarmonicOnNhd f U ∧ ∀ z ∈ U, 0 ≤ f z}
  have hloc : ∀ a ∈ U, ∃ V ∈ 𝓝[U] a, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ f : F in ⊤, ∀ z ∈ V, f.val z ≤ C * f.val a ∧ f.val a ≤ C * f.val z := by
    intro a ha
    obtain ⟨V, hV, C, hC, h⟩ := exists_local_harnack hU ha
    exact ⟨V, hV, C, hC,
      eventually_top.2 fun f z hz => h f.val f.property.1 f.property.2 z hz⟩
  obtain ⟨C, hC, h⟩ := hUc.exists_eventually_forall_le_mul_of_locally
    (u := fun f : F => f.val) (l := ⊤) hK hKU (hKU hx₀)
    (eventually_top.2 fun f => f.property.2 x₀ (hKU hx₀)) hloc
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C * C, mul_nonneg hC₀ hC₀, ?_⟩
  intro f hf hnonneg x hx y hy
  have h' := eventually_top.1 h (⟨f, hf, hnonneg⟩ : F)
  rw [mul_assoc]
  exact (h' x hx).1.trans (mul_le_mul_of_nonneg_left (h' y hy).2 hC₀)

end IsCompact

end TauCeti.RiemannSurface
