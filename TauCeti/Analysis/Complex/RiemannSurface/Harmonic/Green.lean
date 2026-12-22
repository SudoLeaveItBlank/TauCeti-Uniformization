/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Perron
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.LogPole
public import TauCeti.Analysis.PDE.GreenFunction.Disk
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.ExceptionalPoint

/-!
# The Green kernel on a coordinate disc of a Riemann surface

The Dirichlet Green kernel of a planar disc (`TauCeti.planarGreenKernelDisk`) is pulled back to a
coordinate disc `e.symm '' ball c R` of a Riemann surface through a chart `e`. The resulting
surface Green kernel is harmonic away from its pole, positive inside the disc, vanishes on the
disc's frontier, and its logarithmically corrected version extends harmonically across the pole.

## Main declarations

* `TauCeti.RiemannSurface.greenKernelCoord`: the surface Green kernel on `coordBall e c R` with
  pole at `e.symm a`, where `a ∈ ball c R`.
* `TauCeti.RiemannSurface.greenKernelCoord_harmonicOnNhd`: harmonic away from the pole.
* `TauCeti.RiemannSurface.greenKernelCoord_pos`: strictly positive away from the pole.
* `TauCeti.RiemannSurface.greenKernelCoord_eq_zero_of_mem_frontier`: zero on the frontier of the
  coordinate disc.
* `TauCeti.RiemannSurface.greenKernelCoord_continuousOn_closure`: continuity up to the closure
  away from the pole.
* `TauCeti.RiemannSurface.greenKernelCoord_exists_harmonicOnNhd_add_log`: the correction
  `x ↦ G x + (2π)⁻¹ log ‖e x - a‖` extends harmonically across the pole.
* `TauCeti.RiemannSurface.tendsto_greenKernelCoord_atTop`: the coordinate Green kernel tends to
  `+∞` at its pole.
* `TauCeti.RiemannSurface.eqOn_of_harmonicOnNhd_of_isBoundedUnder_sub`: uniqueness of a
  harmonic function with prescribed frontier values and bounded difference near an exceptional
  point; and `TauCeti.RiemannSurface.eqOn_greenKernelCoord_of_isBoundedUnder_sub` for the
  coordinate Green kernel.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The surface Green kernel on the coordinate disc `coordBall e c R` with pole `e.symm a`,
obtained by pulling back the planar disc Green kernel through the chart `e`. -/
@[expose] def greenKernelCoord (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (R : ℝ) (a : ℂ) : X → ℝ :=
  fun x => planarGreenKernelDisk c R a (e x)

omit [ChartedSpace ℂ X] in
/-- The defining formula for the coordinate Green kernel. -/
@[simp] theorem greenKernelCoord_def (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (R : ℝ) (a : ℂ)
    (x : X) : greenKernelCoord e c R a x = planarGreenKernelDisk c R a (e x) := rfl

/-- The coordinate Green kernel is harmonic on the coordinate disc away from its pole. -/
theorem greenKernelCoord_harmonicOnNhd [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target)
    {a : ℂ} (ha : ‖a - c‖ < R) :
    HarmonicOnNhd (greenKernelCoord e c R a) (coordBall e c R \ {e.symm a}) := by
  rw [harmonicOnNhd_def]
  intro x hx
  rcases hx with ⟨⟨z, hz, rfl⟩, hxne⟩
  have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
  have hzdist : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hza : z ≠ a := by
    intro h
    exact hxne (by simp [h])
  have hfun : (greenKernelCoord e c R a ∘ e.symm) =ᶠ[𝓝 z] planarGreenKernelDisk c R a := by
    filter_upwards [e.open_target.mem_nhds hzT] with w hw
    simp only [Function.comp_apply, greenKernelCoord, e.right_inv hw]
  exact (harmonicAt_symm_iff_of_mem_maximalAtlas he hzT).2
    ((InnerProductSpace.harmonicAt_congr_nhds hfun).2
      (harmonicAt_planarGreenKernelDisk hR ha hzdist hza))

omit [ChartedSpace ℂ X] in
/-- The coordinate Green kernel is strictly positive on the coordinate disc away from its pole. -/
theorem greenKernelCoord_pos {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {R : ℝ} {a : ℂ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) (ha : ‖a - c‖ < R) {x : X}
    (hx : x ∈ coordBall e c R) (hxne : x ≠ e.symm a) :
    0 < greenKernelCoord e c R a x := by
  rcases hx with ⟨z, hz, rfl⟩
  have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
  have hzdist : ‖z - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hza : z ≠ a := by
    intro h
    exact hxne (by simp [h])
  simpa only [greenKernelCoord, e.right_inv hzT] using
    planarGreenKernelDisk_pos (c := c) (R := R) (a := a) (z := z) hR ha hzdist hza

omit [ChartedSpace ℂ X] in
/-- The coordinate Green kernel vanishes on the frontier of the coordinate disc. -/
theorem greenKernelCoord_eq_zero_of_mem_frontier [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {a : ℂ} {x : X}
    (hx : x ∈ frontier (coordBall e c R)) :
    greenKernelCoord e c R a x = 0 := by
  rw [frontier_coordBall hR hball] at hx
  rcases hx with ⟨z, hz, rfl⟩
  have hzT : z ∈ e.target := hball (Metric.sphere_subset_closedBall hz)
  have hzdist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  simp only [greenKernelCoord, e.right_inv hzT]
  exact planarGreenKernelDisk_eq_zero_of_norm_sub_eq hR hzdist

/-- Continuity of the planar disc Green kernel at every point of the closed disc except its
pole. -/
private theorem continuousAt_planarGreenKernelDisk {c a z : ℂ} {R : ℝ} (_hR : 0 < R)
    (ha : ‖a - c‖ < R) (hz : ‖z - c‖ ≤ R) (hza : z ≠ a) :
    ContinuousAt (planarGreenKernelDisk c R a) z :=
  (differentiableAt_planarGreenKernelDisk ha.le hz hza).continuousAt

omit [ChartedSpace ℂ X] in
/-- The coordinate Green kernel is continuous on the closure of the coordinate disc away from
its pole. -/
private theorem continuousAt_greenKernelCoord [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {a : ℂ}
    (ha : ‖a - c‖ < R) {x : X} (hx : x ∈ closure (coordBall e c R)) (hxne : x ≠ e.symm a) :
    ContinuousAt (greenKernelCoord e c R a) x := by
  rw [closure_coordBall hR hball] at hx
  rcases hx with ⟨z, hzcl, rfl⟩
  have hzT : z ∈ e.target := hball hzcl
  have hzdist : ‖z - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzcl
  have hza : z ≠ a := by
    intro h
    exact hxne (by simp [h])
  have hplanar : ContinuousAt (planarGreenKernelDisk c R a) z :=
    continuousAt_planarGreenKernelDisk hR ha hzdist hza
  have hfun : (greenKernelCoord e c R a ∘ e.symm) =ᶠ[𝓝 z] planarGreenKernelDisk c R a := by
    filter_upwards [e.open_target.mem_nhds hzT] with w hw
    simp only [Function.comp_apply, greenKernelCoord, e.right_inv hw]
  have hcomp : ContinuousAt (greenKernelCoord e c R a ∘ e.symm) z := hplanar.congr hfun.symm
  have hcomp' : ContinuousAt (greenKernelCoord e c R a ∘ e.symm) (e (e.symm z)) := by
    simpa only [e.right_inv hzT] using hcomp
  have hcomp2 : ContinuousAt ((greenKernelCoord e c R a ∘ e.symm) ∘ e) (e.symm z) :=
    hcomp'.comp (e.continuousAt (e.map_target hzT))
  have hEq : ((greenKernelCoord e c R a ∘ e.symm) ∘ e) =ᶠ[𝓝 (e.symm z)]
      greenKernelCoord e c R a := by
    filter_upwards [e.open_source.mem_nhds (e.map_target hzT)] with w hw
    simp only [Function.comp_apply, e.left_inv hw]
  exact hcomp2.congr hEq

omit [ChartedSpace ℂ X] in
/-- The coordinate Green kernel is continuous on the closure of the coordinate disc away from
its pole. -/
theorem greenKernelCoord_continuousOn_closure [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {a : ℂ}
    (ha : ‖a - c‖ < R) :
    ContinuousOn (greenKernelCoord e c R a) (closure (coordBall e c R) \ {e.symm a}) := by
  intro x hx
  exact (continuousAt_greenKernelCoord hR hball ha hx.1 hx.2).continuousWithinAt

/-- The logarithmic correction of the planar disc Green kernel differs from its harmonic
Newtonian-subtracted part by a constant. -/
private theorem planarGreenKernelDisk_add_log_eq_sub {c a w : ℂ} {R : ℝ} (hR : 0 < R)
    (hwa : w ≠ a) :
    planarGreenKernelDisk c R a w + (2 * Real.pi)⁻¹ * Real.log ‖w - a‖ =
      (planarGreenKernelDisk c R a w - planarNewtonianKernel (R⁻¹ • (w - a))) +
        (2 * Real.pi)⁻¹ * Real.log R := by
  have hnorm : ‖R⁻¹ • (w - a)‖ = R⁻¹ * ‖w - a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hwpos : w - a ≠ 0 := sub_ne_zero.mpr hwa
  have hlog : Real.log ‖R⁻¹ • (w - a)‖ = -Real.log R + Real.log ‖w - a‖ := by
    rw [hnorm, Real.log_mul (inv_ne_zero hR.ne') (norm_ne_zero_iff.mpr hwpos), Real.log_inv]
  rw [planarNewtonianKernel_def, hlog]
  ring

omit [ChartedSpace ℂ X] in
/-- Near the pole, the logarithmically corrected coordinate Green kernel is bounded. -/
private theorem greenKernelCoord_add_log_isBoundedUnder
    {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {a : ℂ} (ha : ‖a - c‖ < R) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm a))
      (fun x => |greenKernelCoord e c R a x + (2 * Real.pi)⁻¹ * Real.log ‖e x - a‖|) := by
  let Hw : ℂ → ℝ := fun z =>
    planarGreenKernelDisk c R a z - planarNewtonianKernel (R⁻¹ • (z - a))
  have ha_ball : a ∈ Metric.ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using ha
  have haT : a ∈ e.target := hball (Metric.ball_subset_closedBall ha_ball)
  have hHw : InnerProductSpace.HarmonicAt Hw a :=
    harmonicAt_planarGreenKernelDisk_sub_newtonianKernel (c := c) (R := R) (a := a) hR ha ha
  let C : ℝ := |Hw a| + 1
  have hHbd : ∀ᶠ z in 𝓝 a, |Hw z| ≤ C := by
    have hcont : ContinuousAt (fun z => |Hw z|) a := hHw.1.continuousAt.abs
    have hmem : Set.Iio C ∈ 𝓝 (|Hw a|) := Iio_mem_nhds (by dsimp only [C]; linarith)
    filter_upwards [hcont.tendsto.eventually hmem] with z hz
    exact le_of_lt hz
  have hp_src : e.symm a ∈ e.source := e.map_target haT
  have hchart : Tendsto e (𝓝[≠] (e.symm a)) (𝓝[≠] a) := by
    simpa only [e.right_inv haT] using tendsto_chart_nhdsNE hp_src
  have hHnear : ∀ᶠ x in 𝓝[≠] (e.symm a), |Hw (e x)| ≤ C :=
    hchart.eventually (nhdsWithin_le_nhds hHbd)
  have hDmem : ∀ᶠ x in 𝓝[≠] (e.symm a), x ∈ coordBall e c R :=
    nhdsWithin_le_nhds ((isOpen_coordBall hball).mem_nhds ⟨a, ha_ball, rfl⟩)
  have hxne : ∀ᶠ x in 𝓝[≠] (e.symm a), x ≠ e.symm a := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hx
  have hFeq : ∀ x ∈ coordBall e c R \ {e.symm a},
      greenKernelCoord e c R a x + (2 * Real.pi)⁻¹ * Real.log ‖e x - a‖ =
        Hw (e x) + (2 * Real.pi)⁻¹ * Real.log R := by
    intro x hx
    rcases hx with ⟨⟨z, hz, rfl⟩, hxne⟩
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
    have hza : z ≠ a := by
      intro h
      exact hxne (by simp [h])
    have hmain := planarGreenKernelDisk_add_log_eq_sub (c := c) (a := a) (w := z) hR hza
    simpa only [greenKernelCoord, Hw, e.right_inv hzT] using hmain
  refine isBoundedUnder_of_eventually_le (a := C + |(2 * Real.pi)⁻¹ * Real.log R|) ?_
  filter_upwards [hHnear, hDmem, hxne] with x hHx hxD hxne
  rw [hFeq x ⟨hxD, hxne⟩]
  calc |Hw (e x) + (2 * Real.pi)⁻¹ * Real.log R|
      ≤ |Hw (e x)| + |(2 * Real.pi)⁻¹ * Real.log R| := abs_add_le _ _
    _ ≤ C + |(2 * Real.pi)⁻¹ * Real.log R| := by gcongr

/-- Congruence of harmonicity on an open set. -/
private theorem harmonicOnNhd_congr {f g : X → ℝ} {U : Set X} (hU : IsOpen U) (hfg : EqOn f g U)
    (hf : HarmonicOnNhd f U) : HarmonicOnNhd g U := by
  rw [harmonicOnNhd_def] at hf ⊢
  intro x hx
  refine (hf x hx).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (hfg hy).symm

/-- **Logarithmic regularity of the coordinate Green kernel.** The corrected kernel
`x ↦ G x + (2π)⁻¹ log ‖e x - a‖` extends harmonically across the pole `e.symm a` on the coordinate
disc. -/
theorem greenKernelCoord_exists_harmonicOnNhd_add_log [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {a : ℂ} (ha : ‖a - c‖ < R) :
    ∃ h : X → ℝ, HarmonicOnNhd h (coordBall e c R) ∧
      EqOn h (fun x => greenKernelCoord e c R a x + (2 * Real.pi)⁻¹ * Real.log ‖e x - a‖)
        (coordBall e c R \ {e.symm a}) := by
  classical
  let F : X → ℝ := fun x =>
    greenKernelCoord e c R a x + (2 * Real.pi)⁻¹ * Real.log ‖e x - a‖
  have ha_ball : a ∈ Metric.ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using ha
  have haT : a ∈ e.target := hball (Metric.ball_subset_closedBall ha_ball)
  have hp_src : e.symm a ∈ e.source := e.map_target haT
  have hDopen : IsOpen (coordBall e c R) := isOpen_coordBall hball
  have hpD : e.symm a ∈ coordBall e c R := ⟨a, ha_ball, rfl⟩
  have hDsrc : coordBall e c R ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hball (Metric.ball_subset_closedBall hz))
  have hG := greenKernelCoord_harmonicOnNhd he hR hball ha
  have hUopen : IsOpen (coordBall e c R \ {e.symm a}) := hDopen.sdiff isClosed_singleton
  have hlog : HarmonicOnNhd (fun x => (2 * Real.pi)⁻¹ * Real.log ‖e x - a‖)
      (coordBall e c R \ {e.symm a}) := by
    have h := harmonicOnNhd_log_norm_sub he hp_src hDsrc
    have h' : HarmonicOnNhd (fun x => Real.log ‖e x - a‖)
        (coordBall e c R \ {e.symm a}) := by
      simpa only [e.right_inv haT] using h
    refine harmonicOnNhd_congr hUopen (f := (2 * Real.pi)⁻¹ • fun x => Real.log ‖e x - a‖)
      ?_ (h'.const_smul (c := (2 * Real.pi)⁻¹))
    intro x _
    simp only [Pi.smul_apply, smul_eq_mul]
  have hF : HarmonicOnNhd F (coordBall e c R \ {e.symm a}) := by
    refine harmonicOnNhd_congr hUopen (f := greenKernelCoord e c R a +
      fun x => (2 * Real.pi)⁻¹ * Real.log ‖e x - a‖) ?_ (hG.add hlog)
    intro x _
    simp only [F, Pi.add_apply]
  have hb := greenKernelCoord_add_log_isBoundedUnder hR hball ha
  refine ⟨Function.update F (e.symm a) (limUnder (𝓝[≠] (e.symm a)) F),
    harmonicOnNhd_update_limUnder_of_isBoundedUnder hDopen hpD hF hb, ?_⟩
  intro x hx
  exact Function.update_of_ne (by simpa using hx.2) (limUnder (𝓝[≠] (e.symm a)) F) F

/-- The coordinate Green kernel tends to `+∞` at its pole. -/
theorem tendsto_greenKernelCoord_atTop [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {a : ℂ} (ha : ‖a - c‖ < R) :
    Tendsto (greenKernelCoord e c R a) (𝓝[≠] (e.symm a)) atTop := by
  have ha_ball : a ∈ Metric.ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using ha
  have haT : a ∈ e.target := hball (Metric.ball_subset_closedBall ha_ball)
  have hp_src : e.symm a ∈ e.source := e.map_target haT
  have hDopen : IsOpen (coordBall e c R) := isOpen_coordBall hball
  have hpD : e.symm a ∈ coordBall e c R := ⟨a, ha_ball, rfl⟩
  obtain ⟨h, hh, heq⟩ := greenKernelCoord_exists_harmonicOnNhd_add_log he hR hball ha
  have hcont : ContinuousAt h (e.symm a) :=
    (hh.subharmonicOn.continuousOn).continuousAt (hDopen.mem_nhds hpD)
  have hhtend : Tendsto h (𝓝[≠] (e.symm a)) (𝓝 (h (e.symm a))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun x => Real.log ‖e x - a‖) (𝓝[≠] (e.symm a)) atBot := by
    simpa only [e.right_inv haT] using tendsto_log_norm_sub_atBot (e := e) (p := e.symm a) hp_src
  have hc : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hclog : Tendsto (fun x => (2 * Real.pi)⁻¹ * Real.log ‖e x - a‖)
      (𝓝[≠] (e.symm a)) atBot := Filter.Tendsto.const_mul_atBot hc hlog
  have hneg : Tendsto (fun x => -((2 * Real.pi)⁻¹ * Real.log ‖e x - a‖))
      (𝓝[≠] (e.symm a)) atTop := tendsto_neg_atTop_iff.mpr hclog
  have hsum := Filter.Tendsto.atTop_add hneg hhtend
  have hDmem : ∀ᶠ x in 𝓝[≠] (e.symm a), x ∈ coordBall e c R \ {e.symm a} :=
    Filter.inter_mem (nhdsWithin_le_nhds (hDopen.mem_nhds hpD)) self_mem_nhdsWithin
  have hev : ∀ᶠ x in 𝓝[≠] (e.symm a),
      -((2 * Real.pi)⁻¹ * Real.log ‖e x - a‖) + h x = greenKernelCoord e c R a x := by
    filter_upwards [hDmem] with x hx
    have hxeq := heq hx
    linarith
  exact hsum.congr' hev

/-- **Uniqueness of a harmonic function with an exceptional point and prescribed frontier
values.** On a chart-contained domain `U`, two functions harmonic on `U \ {p}`, continuous on
`closure U \ {p}`, with bounded difference near `p` and equal values on `frontier U`, agree on
`closure U \ {p}`. -/
theorem eqOn_of_harmonicOnNhd_of_isBoundedUnder_sub [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {U : Set X}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hDsrc : closure U ⊆ e.source) {p : X}
    (hp : p ∈ U) {G₁ G₂ : X → ℝ} (hG₁ : HarmonicOnNhd G₁ (U \ {p}))
    (hG₁c : ContinuousOn G₁ (closure U \ {p})) (hG₂ : HarmonicOnNhd G₂ (U \ {p}))
    (hG₂c : ContinuousOn G₂ (closure U \ {p}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[closure U \ {p}] p) fun x => |G₁ x - G₂ x|)
    (hfr : EqOn G₁ G₂ (frontier U)) :
    EqOn G₁ G₂ (closure U \ {p}) := by
  obtain ⟨C, hC⟩ := hb
  have hC' : ∀ᶠ x in 𝓝[closure U \ {p}] p, |G₁ x - G₂ x| ≤ C :=
    Filter.eventually_map.1 hC
  have hb₁ : IsBoundedUnder (· ≤ ·) (𝓝[closure U \ {p}] p) (fun x => G₁ x - G₂ x) := by
    refine isBoundedUnder_of_eventually_le (a := C) ?_
    filter_upwards [hC'] with x hx
    exact (le_abs_self _).trans hx
  have hb₂ : IsBoundedUnder (· ≤ ·) (𝓝[closure U \ {p}] p) (fun x => G₂ x - G₁ x) := by
    refine isBoundedUnder_of_eventually_le (a := C) ?_
    filter_upwards [hC'] with x hx
    have := neg_le_abs (G₁ x - G₂ x)
    simpa only [neg_sub] using this.trans hx
  have hle : ∀ x ∈ frontier U, x ≠ p → G₁ x ≤ G₂ x := fun x hx _ => (hfr hx).le
  have h12 : ∀ x ∈ closure U \ {p}, G₁ x ≤ G₂ x :=
    SubharmonicOn.le_of_le_frontier_of_isBoundedUnder he hU hK hDsrc hp hG₁.subharmonicOn hG₁c
      hG₂.neg.subharmonicOn hG₂c hb₁ hle
  have h21 : ∀ x ∈ closure U \ {p}, G₂ x ≤ G₁ x :=
    SubharmonicOn.le_of_le_frontier_of_isBoundedUnder he hU hK hDsrc hp hG₂.subharmonicOn hG₂c
      hG₁.neg.subharmonicOn hG₁c hb₂ (fun x hx _ => (hfr hx).ge)
  intro x hx
  exact le_antisymm (h12 x hx) (h21 x hx)

/-- **Uniqueness of the coordinate Green kernel.** A function harmonic on the punctured
coordinate disc, continuous on its closure away from the pole, with bounded difference from
`greenKernelCoord e c R a` near the pole and vanishing on the frontier, agrees with
`greenKernelCoord e c R a` on the closed punctured disc. -/
theorem eqOn_greenKernelCoord_of_isBoundedUnder_sub [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {a : ℂ} (ha : ‖a - c‖ < R)
    {G : X → ℝ} (hG : HarmonicOnNhd G (coordBall e c R \ {e.symm a}))
    (hGc : ContinuousOn G (closure (coordBall e c R) \ {e.symm a}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[closure (coordBall e c R) \ {e.symm a}] (e.symm a))
      fun x => |G x - greenKernelCoord e c R a x|)
    (hzero : ∀ x ∈ frontier (coordBall e c R), G x = 0) :
    EqOn G (greenKernelCoord e c R a) (closure (coordBall e c R) \ {e.symm a}) := by
  have ha_ball : a ∈ Metric.ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using ha
  have hDsrc : closure (coordBall e c R) ⊆ e.source := by
    rw [closure_coordBall hR hball]
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  have hK : IsCompact (closure (coordBall e c R)) := by
    rw [closure_coordBall hR hball]
    exact (isCompact_closedBall c R).image_of_continuousOn (e.symm.continuousOn.mono hball)
  have hfr : EqOn G (greenKernelCoord e c R a) (frontier (coordBall e c R)) := by
    intro x hx
    rw [hzero x hx, greenKernelCoord_eq_zero_of_mem_frontier hR hball hx]
  exact eqOn_of_harmonicOnNhd_of_isBoundedUnder_sub he (isOpen_coordBall hball) hK hDsrc
    ⟨a, ha_ball, rfl⟩ hG hGc (greenKernelCoord_harmonicOnNhd he hR hball ha)
    (greenKernelCoord_continuousOn_closure hR hball ha) hb hfr

end TauCeti.RiemannSurface
