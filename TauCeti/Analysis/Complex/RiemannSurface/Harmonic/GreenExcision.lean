/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Perron
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Barrier
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Dirichlet
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.MaximumPrinciple
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.LogPole
import TauCeti.Analysis.Complex.Annulus.Basic

/-!
# Barriers for excising a coordinate ball around a pole

This file constructs the planar logarithmic barrier for the exterior of a circle at a boundary
point, and transports it to a surface annulus. It is the boundary-regularity ingredient for the
excision construction of the Green function on a general relatively compact domain: the inner
sphere of `U \ closedBall(p, r)` is a regular boundary component.

## Main declarations

* `TauCeti.exteriorCircleBarrier`: on the exterior of the circle `‖z - c‖ = r` at the boundary
  point `q`, the function `z ↦ 1 - Re((q - c) / (z - c))` is harmonic and positive on the exterior.
* `TauCeti.isPlaneBarrier_exteriorCircle`: it is a planar barrier on the annulus
  `ball c R \ closedBall c r` at `q`.
* `TauCeti.RiemannSurface.isBarrierAt_annulus_inner`: the corresponding surface barrier on the
  coordinate annulus `coordBall e c R \ e.symm '' closedBall c r` at a point of the inner sphere.
-/

public section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti

/-- The planar logarithmic barrier for the exterior of the circle through `q` with centre `c`:
it vanishes at `q` and is positive on the exterior of the circle. -/
noncomputable def exteriorCircleBarrier (c q : ℂ) : ℂ → ℝ :=
  fun z => Complex.re (1 - (q - c) / (z - c))

/-- Points of the closure of an annulus have distance at least the inner radius from the centre. -/
private theorem norm_ge_of_mem_closure_annulus {c : ℂ} {r R : ℝ} {z : ℂ}
    (hz : z ∈ closure (Metric.ball c R \ Metric.closedBall c r)) : r ≤ ‖z - c‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hzball : z ∈ Metric.ball c r := Metric.mem_ball.mpr (by rwa [dist_eq_norm])
  have hDsub : Metric.ball c r ⊆ (Metric.ball c R \ Metric.closedBall c r)ᶜ := by
    intro w hw hwD
    have h1 := Metric.mem_ball.mp hw
    have h2 : r < dist w c := by
      rw [dist_comm]
      exact not_le.mp (by simpa only [Metric.mem_closedBall, dist_comm] using hwD.2)
    linarith
  obtain ⟨w, hwmem, hwD⟩ :=
    mem_closure_iff_nhds.mp hz _ (Metric.isOpen_ball.mem_nhds hzball)
  exact hDsub hwmem hwD

/-- The exterior-circle barrier is harmonic off the centre. -/
private theorem harmonicAt_exteriorCircleBarrier {c q z : ℂ} (hzc : z ≠ c) :
    InnerProductSpace.HarmonicAt (exteriorCircleBarrier c q) z := by
  have hanalytic : AnalyticAt ℂ (fun w : ℂ => 1 - (q - c) / (w - c)) z := by
    have h1 : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z := analyticAt_const
    have hnum : AnalyticAt ℂ (fun _ : ℂ => (q - c : ℂ)) z := analyticAt_const
    have hden : AnalyticAt ℂ (fun w : ℂ => w - c) z := analyticAt_id.sub analyticAt_const
    exact h1.sub (hnum.div hden (sub_ne_zero.mpr hzc))
  exact AnalyticAt.harmonicAt_re hanalytic

/-- The exterior-circle barrier is positive in the exterior of its circle away from the
distinguished boundary point. -/
private theorem exteriorCircleBarrier_pos {c q z : ℂ} {r : ℝ} (hr : 0 < r) (hq : ‖q - c‖ = r)
    (hzr : r ≤ ‖z - c‖) (hzq : z ≠ q) : 0 < exteriorCircleBarrier c q z := by
  have hq_ne : q - c ≠ 0 := by
    intro h
    have : ‖q - c‖ = 0 := by rw [h, norm_zero]
    linarith
  let w : ℂ := (z - c) / (q - c)
  have hw_norm : ‖w‖ = ‖z - c‖ / r := by
    dsimp only [w]
    rw [norm_div, hq]
  have hw_ge : 1 ≤ ‖w‖ := by
    rw [hw_norm, le_div_iff₀ hr]
    simpa only [one_mul] using hzr
  have hw_ne : w ≠ 1 := by
    intro h
    apply hzq
    have hzq' : z - c = q - c := by
      have h' := congrArg (fun u : ℂ => u * (q - c)) h
      dsimp only [w] at h'
      rw [div_mul_cancel₀ _ hq_ne] at h'
      simpa using h'
    exact sub_left_inj.mp hzq'
  have hwinv : (q - c) / (z - c) = w⁻¹ := by
    rw [show w = (z - c) / (q - c) from rfl, inv_div]
  have hre_lt : Complex.re w⁻¹ < 1 := by
    have hnsq : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have hle_sq : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hlt : w.re < ‖w‖ ^ 2 := by
      refine lt_of_le_of_ne (hre.trans hle_sq) ?_
      intro heq
      have h1 : w.re = ‖w‖ := le_antisymm hre (by nlinarith [heq, hle_sq, hw_ge])
      have h2 : ‖w‖ = 1 := by nlinarith [heq, h1, hw_ge]
      apply hw_ne
      have him : w.im = 0 := by
        have hsq : Complex.normSq w = 1 := by rw [hnsq, h2]; norm_num
        have hsq' : w.re * w.re + w.im * w.im = 1 := by
          rwa [Complex.normSq_apply] at hsq
        nlinarith [sq_nonneg w.im, h1, h2]
      exact Complex.ext (by rw [h1, h2]; norm_num) (by simpa using him)
    rw [Complex.inv_re, hnsq, div_lt_iff₀ (by positivity : (0 : ℝ) < ‖w‖ ^ 2)]
    nlinarith
  simp only [exteriorCircleBarrier, Complex.sub_re, Complex.one_re, hwinv]
  linarith

/-- The exterior-circle barrier is a barrier on the annulus `ball c R \ closedBall c r` at any
point `q` of the inner circle. -/
theorem isPlaneBarrier_exteriorCircle {c q : ℂ} {r R : ℝ} (hr : 0 < r) (hq : ‖q - c‖ = r) :
    IsPlaneBarrier (Metric.ball c R \ Metric.closedBall c r) q (exteriorCircleBarrier c q) := by
  have hq_ne : q - c ≠ 0 := by
    intro h
    have : ‖q - c‖ = 0 := by rw [h, norm_zero]
    linarith
  have hcont : ContinuousOn (exteriorCircleBarrier c q)
      (closure (Metric.ball c R \ Metric.closedBall c r)) := by
    intro z hz
    have hzr : r ≤ ‖z - c‖ := norm_ge_of_mem_closure_annulus hz
    have hzc : z ≠ c := by
      intro h
      rw [h, sub_self, norm_zero] at hzr
      linarith
    exact (harmonicAt_exteriorCircleBarrier hzc).1.continuousAt.continuousWithinAt
  refine ⟨?_, hcont, ?_, ?_⟩
  · intro z hz
    have hzc : z ≠ c := by
      intro h
      have : z ∈ Metric.closedBall c r := by rw [h]; exact Metric.mem_closedBall_self hr.le
      exact hz.2 this
    exact harmonicAt_exteriorCircleBarrier hzc
  · simp only [exteriorCircleBarrier, div_self hq_ne, sub_self, Complex.zero_re]
  · intro z hz hzq
    have hzr : r ≤ ‖z - c‖ := norm_ge_of_mem_closure_annulus hz
    exact exteriorCircleBarrier_pos hr hq hzr hzq

/-- A linear cutoff on the planar annulus: it is `1` on `closedBall c r` and `0` outside
`ball c R`. -/
noncomputable def greenCutoff (c : ℂ) (r R : ℝ) (z : ℂ) : ℝ :=
  min 1 (max 0 ((R - ‖z - c‖) / (R - r)))

/-- The planar annulus cutoff is continuous. -/
theorem continuous_greenCutoff (c : ℂ) (r R : ℝ) :
    Continuous (greenCutoff c r R) := by
  unfold greenCutoff
  fun_prop

/-- The cutoff equals `1` on the inner closed disc. -/
theorem greenCutoff_eq_one {c : ℂ} {r R : ℝ} (hR : r < R) {z : ℂ} (hz : ‖z - c‖ ≤ r) :
    greenCutoff c r R z = 1 := by
  have hden : 0 < R - r := sub_pos.mpr hR
  have hge : 1 ≤ (R - ‖z - c‖) / (R - r) := by
    rw [le_div_iff₀ hden]
    linarith
  have hmax : max 0 ((R - ‖z - c‖) / (R - r)) = (R - ‖z - c‖) / (R - r) :=
    le_antisymm (max_le (le_trans zero_le_one hge) (le_refl _)) (le_max_right _ _)
  have hmin : min 1 ((R - ‖z - c‖) / (R - r)) = 1 :=
    le_antisymm (min_le_left _ _) (le_min (le_refl _) hge)
  unfold greenCutoff
  rw [hmax, hmin]

/-- The cutoff vanishes on and outside the outer circle. -/
theorem greenCutoff_eq_zero {c : ℂ} {r R : ℝ} (hR : r < R) {z : ℂ} (hz : R ≤ ‖z - c‖) :
    greenCutoff c r R z = 0 := by
  have hden : 0 ≤ R - r := le_of_lt (sub_pos.mpr hR)
  have hle : (R - ‖z - c‖) / (R - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden
  have hmax : max 0 ((R - ‖z - c‖) / (R - r)) = 0 :=
    le_antisymm (max_le (le_refl _) hle) (le_max_left _ _)
  unfold greenCutoff
  rw [hmax]
  norm_num

end TauCeti

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

omit [ChartedSpace ℂ X] in
/-- The chart image of a coordinate annulus is the planar annulus. -/
private theorem image_coordAnnulus_eq {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r R : ℝ}
    (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target) :
    e '' (coordBall e c R \ e.symm '' Metric.closedBall c r) =
      Metric.ball c R \ Metric.closedBall c r := by
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  ext z
  constructor
  · rintro ⟨x, ⟨⟨w, hw, rfl⟩, hxnot⟩, rfl⟩
    have hwT : w ∈ e.target := hball (Metric.ball_subset_closedBall hw)
    rw [e.right_inv hwT]
    refine ⟨hw, ?_⟩
    intro hwcl
    exact hxnot ⟨w, hwcl, rfl⟩
  · rintro ⟨hzR, hzr⟩
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hzR)
    refine ⟨e.symm z, ⟨⟨z, hzR, rfl⟩, ?_⟩, e.right_inv hzT⟩
    rintro ⟨w, hwcl, hwe⟩
    have hwT : w ∈ e.target := hrc hwcl
    have hzw : z = w := by
      have := congrArg e hwe
      simpa only [e.right_inv hzT, e.right_inv hwT] using this.symm
    exact hzr (hzw ▸ hwcl)

/-- For a point of a circle of radius `r` around `c`, there are arbitrarily close points on the
same ray with radius strictly between `r` and `R`. -/
private theorem exists_annulus_point_near {c z : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hzdist : ‖z - c‖ = r) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℂ, ‖w - c‖ < R ∧ r < ‖w - c‖ ∧ dist w z < ε := by
  let t : ℝ := min (ε / (2 * (r + 1))) ((R - r) / (2 * r))
  have htpos : 0 < t := lt_min (div_pos hε (by positivity)) (div_pos (by linarith) (by positivity))
  let w : ℂ := c + (1 + t) • (z - c)
  have hw_norm : ‖w - c‖ = (1 + t) * r := by
    have hw : w - c = (1 + t) • (z - c) := by
      dsimp only [w]
      rw [add_sub_cancel_left]
    rw [hw, norm_smul, hzdist, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + t)]
  have hw_ltR : ‖w - c‖ < R := by
    rw [hw_norm]
    have htR : t ≤ (R - r) / (2 * r) := min_le_right _ _
    have htr : t * r ≤ (R - r) / 2 := by
      have hle : t * (2 * r) ≤ R - r := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp htR
      linarith
    nlinarith
  have hw_gtr : r < ‖w - c‖ := by
    rw [hw_norm]
    nlinarith [htpos, hr]
  have hw_dist : dist w z < ε := by
    have hwz : w - z = t • (z - c) := by
      simp only [w]
      module
    rw [dist_eq_norm, hwz, norm_smul, hzdist, Real.norm_eq_abs, abs_of_pos htpos]
    have htε : t ≤ ε / (2 * (r + 1)) := min_le_left _ _
    have hle : t * (2 * (r + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r + 1))).mp htε
    nlinarith [hle, hr, htpos]
  exact ⟨w, hw_ltR, hw_gtr, hw_dist⟩

omit [ChartedSpace ℂ X] in
/-- The inner sphere of a coordinate annulus is contained in its closure. -/
private theorem mem_closure_coordAnnulus_sphere {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    {z : ℂ} (hz : z ∈ Metric.sphere c r) :
    e.symm z ∈ closure (coordBall e c R \ e.symm '' Metric.closedBall c r) := by
  have hzT : z ∈ e.target :=
    hball ((Metric.closedBall_subset_closedBall hR.le) (Metric.sphere_subset_closedBall hz))
  have hzdist : ‖z - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  rw [mem_closure_iff_nhds]
  intro W hW
  have hpre : e.symm ⁻¹' W ∈ 𝓝 z := (e.symm.continuousAt hzT).preimage_mem_nhds hW
  obtain ⟨ε, hε, hballW⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨w, hw_ltR, hw_gtr, hw_dist⟩ := exists_annulus_point_near hr hR hzdist hε
  have hw_mem : w ∈ Metric.ball c R := Metric.mem_ball.mpr (by rwa [dist_eq_norm])
  have hw_notcl : w ∉ Metric.closedBall c r := by
    intro h
    have hle : ‖w - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
    linarith
  have hmemW : e.symm w ∈ W := by
    have hwball : w ∈ Metric.ball z ε := Metric.mem_ball.mpr hw_dist
    exact hballW hwball
  refine ⟨e.symm w, hmemW, ?_⟩
  have hwT : w ∈ e.target := hball (Metric.ball_subset_closedBall hw_mem)
  refine ⟨⟨w, hw_mem, rfl⟩, ?_⟩
  rintro ⟨v, hvcl, hve⟩
  have hvT : v ∈ e.target := hball ((Metric.closedBall_subset_closedBall hR.le) hvcl)
  have hwv : w = v := by
    have := congrArg e hve
    simpa only [e.right_inv hwT, e.right_inv hvT] using this.symm
  exact hw_notcl (hwv ▸ hvcl)

/-- **Inner-sphere barrier for a coordinate annulus.** On the coordinate annulus
`coordBall e c R \ e.symm '' closedBall c r`, the exterior-circle barrier composed with the chart
is a barrier at every point of the inner sphere. -/
theorem isBarrierAt_annulus_inner [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    {q : X} (hq : q ∈ e.symm '' Metric.sphere c r) :
    IsBarrierAt (coordBall e c R \ e.symm '' Metric.closedBall c r) q
      (fun x => exteriorCircleBarrier c (e q) (e x)) := by
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  rcases hq with ⟨z, hz, rfl⟩
  have hzT : z ∈ e.target :=
    hball ((Metric.closedBall_subset_closedBall hR.le) (Metric.sphere_subset_closedBall hz))
  have hqnorm : ‖e (e.symm z) - c‖ = r := by
    rw [e.right_inv hzT]
    simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hDopen : IsOpen (coordBall e c R \ e.symm '' Metric.closedBall c r) := by
    refine (isOpen_coordBall hball).sdiff ?_
    exact ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hK : IsCompact (closure (coordBall e c R \ e.symm '' Metric.closedBall c r)) := by
    have hKbig : IsCompact (closure (coordBall e c R)) := by
      rw [closure_coordBall (hr.trans hR) hball]
      exact (isCompact_closedBall c R).image_of_continuousOn (e.symm.continuousOn.mono hball)
    exact hKbig.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have hDsrc : closure (coordBall e c R \ e.symm '' Metric.closedBall c r) ⊆ e.source := by
    refine (closure_mono sdiff_subset).trans ?_
    rw [closure_coordBall (hr.trans hR) hball]
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hball hw)
  have hqcl := mem_closure_coordAnnulus_sphere hr hR hball hz
  have hqnot : e.symm z ∉ coordBall e c R \ e.symm '' Metric.closedBall c r :=
    fun h => h.2 ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
  have hqfront : e.symm z ∈ frontier (coordBall e c R \ e.symm '' Metric.closedBall c r) := by
    rw [hDopen.frontier_eq]
    exact ⟨hqcl, hqnot⟩
  have hb0 : IsPlaneBarrier
      (e '' (coordBall e c R \ e.symm '' Metric.closedBall c r)) (e (e.symm z))
      (exteriorCircleBarrier c (e (e.symm z))) := by
    rw [image_coordAnnulus_eq hR hball]
    exact isPlaneBarrier_exteriorCircle hr hqnorm
  have h := isBarrierAt_chart_of_planar_barrier_of_closure_subset he hK hDsrc hqfront hb0
  simpa only using h

/-- The inner sphere of the excised domain `U \ e.symm '' closedBall c r` is a local barrier
locus, assuming the larger coordinate ball is contained in `U`. -/
theorem isLocalBarrierAt_excised_inner [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ}
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) {q : X} (hq : q ∈ e.symm '' Metric.sphere c r) :
    IsLocalBarrierAt (U \ e.symm '' Metric.closedBall c r) q
      (fun x => exteriorCircleBarrier c (e q) (e x)) := by
  have hqball : q ∈ coordBall e c R := by
    rcases hq with ⟨z, hz, rfl⟩
    have hzdist : ‖z - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    refine ⟨z, Metric.mem_ball.mpr ?_, rfl⟩
    rw [dist_eq_norm]
    linarith
  refine ⟨coordBall e c R, (isOpen_coordBall hball).mem_nhds hqball, ?_⟩
  have hset : (U \ e.symm '' Metric.closedBall c r) ∩ coordBall e c R =
      coordBall e c R \ e.symm '' Metric.closedBall c r := by
    ext x
    constructor
    · rintro ⟨hxU, hxC⟩
      exact ⟨hxC, hxU.2⟩
    · rintro ⟨hxC, hxK⟩
      exact ⟨⟨hcoord hxC, hxK⟩, hxC⟩
  rw [hset]
  exact isBarrierAt_annulus_inner he hr hR hball hq

omit [ChartedSpace ℂ X] in
/-- The inner sphere of an excised coordinate annulus lies in the frontier of the excised
domain inside `U`. -/
theorem inner_sphere_mem_frontier_excised [T2Space X] {U : Set X}
    (hU : IsOpen U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U) {z : ℂ}
    (hz : z ∈ Metric.sphere c r) :
    e.symm z ∈ frontier (U \ e.symm '' Metric.closedBall c r) := by
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed (e.symm '' Metric.closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hAopen : IsOpen (U \ e.symm '' Metric.closedBall c r) := hU.sdiff hKclosed
  rw [hAopen.frontier_eq]
  refine ⟨?_, ?_⟩
  · refine (closure_mono ?_) (mem_closure_coordAnnulus_sphere hr hR hball hz)
    intro x hx
    exact ⟨hcoord hx.1, hx.2⟩
  · exact fun h => h.2 ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩

omit [ChartedSpace ℂ X] in
/-- A point of the inner closed ball which lies in the frontier of the excised domain is on the
inner sphere. -/
private theorem mem_inner_sphere_of_mem_frontier_excised [T2Space X] {U : Set X} (hU : IsOpen U)
    {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r R : ℝ} (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) {q : X}
    (hq : q ∈ frontier (U \ e.symm '' Metric.closedBall c r))
    (hqK : q ∈ e.symm '' Metric.closedBall c r) :
    q ∈ e.symm '' Metric.sphere c r := by
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed (e.symm '' Metric.closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hAopen : IsOpen (U \ e.symm '' Metric.closedBall c r) := hU.sdiff hKclosed
  rw [hAopen.frontier_eq] at hq
  rcases hqK with ⟨z, hzcl, rfl⟩
  have hznotball : z ∉ Metric.ball c r := by
    intro hzb
    have hWopen : IsOpen (e.symm '' Metric.ball c r) :=
      e.isOpen_image_symm_of_subset_target isOpen_ball
        (Metric.ball_subset_closedBall.trans hrc)
    have hqW : e.symm z ∈ e.symm '' Metric.ball c r := ⟨z, hzb, rfl⟩
    obtain ⟨w, hwW, hwD⟩ :=
      mem_closure_iff_nhds.mp hq.1 _ (hWopen.mem_nhds hqW)
    rcases hwW with ⟨v, hvball, rfl⟩
    exact hwD.2 ⟨v, Metric.ball_subset_closedBall hvball, rfl⟩
  have hdistle : dist z c ≤ r := Metric.mem_closedBall.mp hzcl
  have hdistge : r ≤ dist z c := le_of_not_gt fun hlt => hznotball (Metric.mem_ball.mpr hlt)
  exact ⟨z, Metric.mem_sphere.mpr (le_antisymm hdistle hdistge), rfl⟩

/-- **Local barriers on an excised domain.** If `U` has local barriers at every frontier point
and contains a coordinate ball `coordBall e c R` around the pole, then `U \ closedBall_r` has
local barriers at every frontier point: at the inner sphere from `isBarrierAt_annulus_inner`, and
at the outer frontier by restriction of the barriers of `U`. -/
theorem exists_localBarrierAt_excised [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ}
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U)
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) {q : X}
    (hq : q ∈ frontier (U \ e.symm '' Metric.closedBall c r)) :
    ∃ b : X → ℝ, IsLocalBarrierAt (U \ e.symm '' Metric.closedBall c r) q b := by
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed (e.symm '' Metric.closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  by_cases hqK : q ∈ e.symm '' Metric.closedBall c r
  · have hqsphere : q ∈ e.symm '' Metric.sphere c r :=
      mem_inner_sphere_of_mem_frontier_excised hU hR hball hq hqK
    exact ⟨_, isLocalBarrierAt_excised_inner he hr hR hball hcoord hqsphere⟩
  · have hqU : q ∈ frontier U :=
      frontier_sdiff_of_mem_compl hU hKclosed hq hqK
    obtain ⟨b, hb⟩ := hfront q hqU
    exact ⟨b, isLocalBarrierAt_sdiff hKclosed hqK hb⟩

omit [ChartedSpace ℂ X] in
/-- The frontier of an excised domain `U \ closedBall_r` is contained in the inner sphere
together with the frontier of `U`. -/
theorem frontier_excised_subset [T2Space X] {U : Set X} (hU : IsOpen U)
    {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r R : ℝ} (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) :
    frontier (U \ e.symm '' Metric.closedBall c r) ⊆
      e.symm '' Metric.sphere c r ∪ frontier U := by
  intro q hq
  by_cases hqK : q ∈ e.symm '' Metric.closedBall c r
  · exact Or.inl (mem_inner_sphere_of_mem_frontier_excised hU hR hball hq hqK)
  · have hrc : Metric.closedBall c r ⊆ e.target :=
      (Metric.closedBall_subset_closedBall hR.le).trans hball
    have hKclosed : IsClosed (e.symm '' Metric.closedBall c r) :=
      ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
    exact Or.inr (frontier_sdiff_of_mem_compl hU hKclosed hq hqK)

omit [ChartedSpace ℂ X] in
/-- A coordinate annulus is the chart preimage of the planar annulus. -/
private theorem coordAnnulus_eq_image {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r R : ℝ}
    (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target) :
    coordBall e c R \ e.symm '' Metric.closedBall c r =
      e.symm '' (Metric.ball c R \ Metric.closedBall c r) := by
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  ext x
  constructor
  · rintro ⟨⟨z, hzR, rfl⟩, hxnot⟩
    refine ⟨z, ⟨hzR, ?_⟩, rfl⟩
    intro hzcl
    exact hxnot ⟨z, hzcl, rfl⟩
  · rintro ⟨z, ⟨hzR, hznot⟩, rfl⟩
    refine ⟨⟨z, hzR, rfl⟩, ?_⟩
    rintro ⟨w, hwcl, hwe⟩
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hzR)
    have hwT : w ∈ e.target := hrc hwcl
    have hzw : z = w := by
      have := congrArg e hwe
      simpa only [e.right_inv hzT, e.right_inv hwT] using this.symm
    exact hznot (hzw ▸ hwcl)

/-- The planar annulus around any centre is preconnected. -/
private theorem isPreconnected_ball_translate {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (Metric.ball c R \ Metric.closedBall c r) := by
  have h := (TauCeti.Complex.isPreconnected_ball_diff_closedBall hr R).image
    (fun z : ℂ => c + z) (continuous_const.add continuous_id).continuousOn
  have himg : (fun z : ℂ => c + z) '' (Metric.ball (0 : ℂ) R \ Metric.closedBall 0 r) =
      Metric.ball c R \ Metric.closedBall c r := by
    ext z
    constructor
    · rintro ⟨w, ⟨hwR, hwr⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball, dist_eq_norm] using hwR
      · intro hcl
        apply hwr
        simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.mem_closedBall.mp hcl
    · rintro ⟨hzR, hzr⟩
      refine ⟨z - c, ⟨?_, ?_⟩, by ring⟩
      · simpa [Metric.mem_ball, dist_eq_norm] using hzR
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hzr
  simpa only [himg] using h

omit [ChartedSpace ℂ X] in
/-- A coordinate annulus is preconnected. -/
theorem isPreconnected_coordAnnulus {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target) :
    IsPreconnected (coordBall e c R \ e.symm '' Metric.closedBall c r) := by
  rw [coordAnnulus_eq_image hR hball]
  refine (isPreconnected_ball_translate hr).image e.symm ?_
  refine e.symm.continuousOn.mono ?_
  intro z hz
  exact hball (Metric.ball_subset_closedBall hz.1)

omit [ChartedSpace ℂ X] in
/-- **Excising a closed coordinate ball preserves preconnectedness.** If a preconnected open set
`U` contains a coordinate ball `coordBall e c R` and `0 < r < R`, then the excised set
`U \ e.symm '' closedBall c r` is preconnected. The proof separates a hypothetical open partition
of the excised set along the preconnected annulus `coordBall e c r' \ closedBall c r` with
`r < r' < R`, and uses that the removed closed ball lies in that coordinate ball. -/
theorem isPreconnected_sdiff_coordBall_closedBall [T2Space X] {U : Set X}
    (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r)
    (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) :
    IsPreconnected (U \ e.symm '' Metric.closedBall c r) := by
  let K : Set X := e.symm '' Metric.closedBall c r
  let r' : ℝ := (r + R) / 2
  have hr' : r < r' := by dsimp only [r']; linarith
  have hr'R : r' < R := by dsimp only [r']; linarith
  have hball' : Metric.closedBall c r' ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr'R.le).trans hball
  let W : Set X := coordBall e c r'
  have hWopen : IsOpen W := isOpen_coordBall hball'
  have hWU : W ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have hzR : z ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      linarith
    exact hcoord ⟨z, hzR, rfl⟩
  have hKW : K ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, Metric.mem_ball.mpr ?_, rfl⟩
    have hle : dist z c ≤ r := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hle ⊢
    linarith
  have hKcompact : IsCompact K := by
    have hrc : Metric.closedBall c r ⊆ e.target :=
      (Metric.closedBall_subset_closedBall hR.le).trans hball
    exact (isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hWdiff_pre : IsPreconnected (W \ K) :=
    isPreconnected_coordAnnulus hr.le hr' hball'
  have hWdiff_ne : (W \ K).Nonempty := by
    let ρ : ℝ := (r + r') / 2
    have hρpos : 0 < ρ := by dsimp only [ρ]; linarith
    have hρr' : ρ < r' := by dsimp only [ρ]; linarith
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := c) (r := ρ)).mpr hρpos.le
    have hzT : z ∈ e.target :=
      hball' (Metric.closedBall_subset_closedBall hρr'.le (Metric.sphere_subset_closedBall hz))
    have hzdist : ‖z - c‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    refine ⟨e.symm z, ⟨⟨z, ?_, rfl⟩, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, hzdist]
      exact hρr'
    · rintro ⟨w, hw, hwe⟩
      have hwT : w ∈ e.target :=
        hball' (Metric.closedBall_subset_closedBall hr'.le hw)
      have hzw : z = w := by
        have := congrArg e hwe
        simpa only [e.right_inv hzT, e.right_inv hwT] using this.symm
      have hle : dist z c ≤ r := by
        rw [hzw]
        exact Metric.mem_closedBall.mp hw
      rw [dist_eq_norm, hzdist] at hle
      dsimp only [ρ] at hle
      linarith
  intro u v hu hv huv hsu hsv
  by_contra hnone
  have hWKU : W \ K ⊆ U \ K := fun x hx => ⟨hWU hx.1, hx.2⟩
  have hWsub : W \ K ⊆ u ∪ v := hWKU.trans huv
  have hWu_or_hWv : W \ K ⊆ u ∨ W \ K ⊆ v := by
    by_contra h
    push Not at h
    obtain ⟨x, hxWK, hxu⟩ := Set.not_subset.mp h.1
    obtain ⟨y, hyWK, hyv⟩ := Set.not_subset.mp h.2
    have hxv : x ∈ v := (hWsub hxWK).resolve_left hxu
    have hyu : y ∈ u := (hWsub hyWK).resolve_right hyv
    obtain ⟨z, hzWK, hzu, hzv⟩ :=
      hWdiff_pre u v hu hv hWsub ⟨y, hyWK, hyu⟩ ⟨x, hxWK, hxv⟩
    exact hnone ⟨z, hWKU hzWK, hzu, hzv⟩
  have partition : ∀ {u' v' : Set X}, IsOpen u' → IsOpen v' → U \ K ⊆ u' ∪ v' →
      (U \ K ∩ v').Nonempty →
      ¬ ((U \ K) ∩ (u' ∩ v')).Nonempty → W \ K ⊆ u' → False := by
    intro u' v' hu' hv' huv' hsv' hnone' hWu'
    let A : Set X := u' ∪ W
    let B : Set X := v' \ K
    have hAopen : IsOpen A := hu'.union hWopen
    have hBopen : IsOpen B := hv'.sdiff hKclosed
    have hcover : U ⊆ A ∪ B := by
      intro x hxU
      by_cases hxK : x ∈ K
      · exact Or.inl (Or.inr (hKW hxK))
      · have hxS : x ∈ U \ K := ⟨hxU, hxK⟩
        rcases huv' hxS with hxu' | hxv'
        · exact Or.inl (Or.inl hxu')
        · exact Or.inr ⟨hxv', hxK⟩
    have hAne : (U ∩ A).Nonempty := by
      obtain ⟨x, hxWK⟩ := hWdiff_ne
      exact ⟨x, hWU hxWK.1, Or.inr hxWK.1⟩
    have hBne : (U ∩ B).Nonempty := by
      obtain ⟨y, hyS, hyv⟩ := hsv'
      exact ⟨y, hyS.1, hyv, hyS.2⟩
    obtain ⟨z, hzU, hzA, hzB⟩ := hUpre A B hAopen hBopen hcover hAne hBne
    rcases hzA with hzu | hzW
    · exact hnone' ⟨z, ⟨hzU, hzB.2⟩, hzu, hzB.1⟩
    · have hzWK : z ∈ W \ K := ⟨hzW, hzB.2⟩
      exact hnone' ⟨z, ⟨hzU, hzB.2⟩, hWu' hzWK, hzB.1⟩
  rcases hWu_or_hWv with hWu | hWv
  · exact partition hu hv huv hsv hnone hWu
  · refine partition (u' := v) (v' := u) hv hu ?_ hsu ?_ hWv
    · rwa [Set.union_comm]
    · simpa only [Set.inter_comm u v] using hnone

/-- Boundary datum for an excised coordinate annulus: equal to `-log r + log R` near the inner
sphere and zero outside a coordinate ball around the pole. The shift `log R` makes the radial
model agree with the planar Green kernel of the coordinate ball of radius `R`. -/
noncomputable def greenAnnulusBoundaryData (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (r R : ℝ) :
    X → ℝ := by
  classical
  exact fun x => if x ∈ e.source then (-Real.log r + Real.log R) * greenCutoff c r R (e x) else 0

omit [ChartedSpace ℂ X] in
/-- The annulus boundary datum is continuous on the surface. -/
theorem continuous_greenAnnulusBoundaryData [T2Space X] {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r R : ℝ} (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target) :
    Continuous (greenAnnulusBoundaryData e c r R) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ e.source
  · have hco : ContinuousAt (fun y => (-Real.log r + Real.log R) *
        greenCutoff c r R (e y)) x :=
      continuousAt_const.mul
        ((continuous_greenCutoff c r R).continuousAt.comp (e.continuousAt hx))
    refine hco.congr ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp [greenAnnulusBoundaryData, hy]
  · have hKclosed : IsClosed (e.symm '' Metric.closedBall c R) :=
      ((isCompact_closedBall c R).image_of_continuousOn (e.symm.continuousOn.mono hball)).isClosed
    have hxK : x ∉ e.symm '' Metric.closedBall c R := by
      rintro ⟨z, hz, rfl⟩
      exact hx (e.map_target (hball hz))
    have hev : ∀ᶠ y in 𝓝 x, greenAnnulusBoundaryData e c r R y = 0 := by
      filter_upwards [hKclosed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hyS : y ∈ e.source
      · have hy_notcl : e y ∉ Metric.closedBall c R := by
          intro hcl
          exact hy ⟨e y, hcl, e.left_inv hyS⟩
        have hge : R ≤ ‖e y - c‖ := by
          have hgt : R < dist (e y) c := by
            by_contra hle
            rw [not_lt] at hle
            exact hy_notcl (Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hle))
          exact le_of_lt (by rwa [dist_eq_norm] at hgt)
        simp [greenAnnulusBoundaryData, hyS, greenCutoff_eq_zero hR hge]
      · simp [greenAnnulusBoundaryData, hyS]
    have hcont0 : ContinuousAt (fun _ : X => (0 : ℝ)) x := continuousAt_const
    refine hcont0.congr ?_
    filter_upwards [hev] with y hy
    exact hy.symm

/-- **Dirichlet problem on an excised domain.** If `U` is an open preconnected set with compact
closure, local barriers on its frontier, and contains a coordinate ball `coordBall e c R`, then
for `0 < r < R` and any continuous boundary datum `g` on the closure of `U \ closedBall_r`, there
is a continuous function on the closure, harmonic on the excised domain, agreeing with `g` on the
frontier. The excised domain is preconnected by `isPreconnected_sdiff_coordBall_closedBall`. -/
theorem exists_dirichletPerron_excised [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) {g : X → ℝ}
    (hg : ContinuousOn g (closure (U \ e.symm '' Metric.closedBall c r))) :
    ∃ u : X → ℝ, ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r)) ∧
      HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r) ∧
      EqOn u g (frontier (U \ e.symm '' Metric.closedBall c r)) := by
  let K : Set X := e.symm '' Metric.closedBall c r
  have hpre : IsPreconnected (U \ K) :=
    isPreconnected_sdiff_coordBall_closedBall hUpre hr hR hball hcoord
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed K :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hAopen : IsOpen (U \ K) := hU.sdiff hKclosed
  have hKclosure : IsCompact (closure (U \ K)) :=
    hKcomp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  obtain ⟨z0, hz0⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r)).mpr hr.le
  have hne : (frontier (U \ K)).Nonempty :=
    ⟨e.symm z0, inner_sphere_mem_frontier_excised hU hr hR hball hcoord hz0⟩
  have hfrK : IsCompact (frontier (U \ K)) :=
    hKclosure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrcont : ContinuousOn g (frontier (U \ K)) := hg.mono frontier_subset_closure
  have hfrimg : IsCompact (g '' frontier (U \ K)) := hfrK.image_of_continuousOn hfrcont
  have hbelow : BddBelow (g '' frontier (U \ K)) := hfrimg.bddBelow
  have habove : BddAbove (g '' frontier (U \ K)) := hfrimg.bddAbove
  have hbar : ∀ q ∈ frontier (U \ K), ∃ b : X → ℝ, IsLocalBarrierAt (U \ K) q b :=
    fun q hq => exists_localBarrierAt_excised hU he hr hR hball hcoord hfront hq
  refine ⟨dirichletPerronExtension (U \ K) g, ?_, ?_, ?_⟩
  · exact continuousOn_dirichletPerronExtension hAopen hpre hKclosure hne hbelow habove hbar hg
  · exact harmonicOnNhd_dirichletPerronExtension hAopen hpre hKclosure hne hbelow habove
  · intro x hx
    rw [dirichletPerronExtension_of_notMem]
    rw [hAopen.frontier_eq] at hx
    exact hx.2

/-- **Approximate Green function on an excised domain.** There is a continuous function on the
closure of `U \ closedBall_r`, harmonic on the punctured domain, equal to `-log r + log R` on the
inner sphere and to `0` on the outer frontier of `U`. -/
theorem exists_greenAnnulus_solution [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) :
    ∃ u : X → ℝ, ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r)) ∧
      HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r) ∧
      EqOn u (fun _ => -Real.log r + Real.log R) (e.symm '' Metric.sphere c r) ∧
      EqOn u 0 (frontier U) := by
  have hgcont : Continuous (greenAnnulusBoundaryData e c r R) :=
    continuous_greenAnnulusBoundaryData hR hball
  obtain ⟨u, hucont, hharm, hug⟩ := exists_dirichletPerron_excised hU hUpre he hr hR hball hcoord
    hKcomp hfront hgcont.continuousOn
  refine ⟨u, hucont, hharm, ?_, ?_⟩
  · intro q hq
    rcases hq with ⟨z, hz, rfl⟩
    have hzT : z ∈ e.target :=
      hball ((Metric.closedBall_subset_closedBall hR.le) (Metric.sphere_subset_closedBall hz))
    have hzdist : ‖z - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hqsrc : e.symm z ∈ e.source := e.map_target hzT
    have hqfront := inner_sphere_mem_frontier_excised hU hr hR hball hcoord hz
    rw [hug hqfront]
    have hzle : ‖z - c‖ ≤ r := le_of_eq hzdist
    simp [greenAnnulusBoundaryData, hqsrc, e.right_inv hzT, greenCutoff_eq_one hR hzle]
  · intro q hq
    have hrc : Metric.closedBall c r ⊆ e.target :=
      (Metric.closedBall_subset_closedBall hR.le).trans hball
    have hKclosed : IsClosed (e.symm '' Metric.closedBall c r) :=
      ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
    have hKU : e.symm '' Metric.closedBall c r ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      have hzR : z ∈ Metric.ball c R := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hle : dist z c ≤ r := Metric.mem_closedBall.mp hz
        rw [dist_eq_norm] at hle
        linarith
      exact hcoord ⟨z, hzR, rfl⟩
    have hqfrontA : q ∈ frontier (U \ e.symm '' Metric.closedBall c r) :=
      frontier_subset_frontier_sdiff hU hKclosed hKU hq
    rw [hug hqfrontA]
    have hqnotU : q ∉ U := by
      rw [hU.frontier_eq] at hq
      exact hq.2
    have hqnotcoord : q ∉ coordBall e c R := fun h => hqnotU (hcoord h)
    by_cases hqsrc : q ∈ e.source
    · have hge : R ≤ ‖e q - c‖ := by
        by_contra hlt
        rw [not_le] at hlt
        have hqball : e q ∈ Metric.ball c R := Metric.mem_ball.mpr (by rwa [dist_eq_norm])
        exact hqnotcoord ⟨e q, hqball, e.left_inv hqsrc⟩
      simp [greenAnnulusBoundaryData, hqsrc, greenCutoff_eq_zero hR hge]
    · simp [greenAnnulusBoundaryData, hqsrc]

/-- **Nonnegativity of the approximate Green function.** If `U` is preconnected and the outer
boundary datum vanishes, then the Dirichlet solution is nonnegative on the closed excised
domain. -/
theorem greenAnnulus_solution_nonneg [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) (hKcomp : IsCompact (closure U))
    {u : X → ℝ}
    (hucont : ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r)))
    (hharm : HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r))
    (hinner : EqOn u (fun _ => -Real.log r + Real.log R) (e.symm '' Metric.sphere c r))
    (houter : EqOn u 0 (frontier U)) :
    ∀ x ∈ closure (U \ e.symm '' Metric.closedBall c r), 0 ≤ u x := by
  let K : Set X := e.symm '' Metric.closedBall c r
  have hpre : IsPreconnected (U \ K) :=
    isPreconnected_sdiff_coordBall_closedBall hUpre hr hR hball hcoord
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed K :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hAopen : IsOpen (U \ K) := hU.sdiff hKclosed
  have hKclosure : IsCompact (closure (U \ K)) :=
    hKcomp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  obtain ⟨z0, hz0⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r)).mpr hr.le
  have hne : (frontier (U \ K)).Nonempty :=
    ⟨e.symm z0, inner_sphere_mem_frontier_excised hU hr hR hball hcoord hz0⟩
  have hle : ∀ x ∈ frontier (U \ K), 0 ≤ u x := by
    intro x hx
    rcases frontier_excised_subset hU hR hball hx with hxinner | hxouter
    · rw [hinner hxinner]
      have hlog : 0 ≤ -Real.log r + Real.log R := by
        have := Real.log_le_log hr hR.le
        linarith
      linarith
    · exact (houter hxouter).ge
  exact SubharmonicOn.le_of_le_frontier hAopen hpre hKclosure hne
    (harmonicOnNhd_const 0).subharmonicOn continuousOn_const hharm hucont hle

/-- **Positivity of the approximate Green function.** The Dirichlet solution with inner datum
`-log r + log R` and outer datum `0` is strictly positive on the punctured domain. -/
theorem greenAnnulus_solution_pos [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) (hKcomp : IsCompact (closure U))
    {u : X → ℝ}
    (hucont : ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r)))
    (hharm : HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r))
    (hinner : EqOn u (fun _ => -Real.log r + Real.log R) (e.symm '' Metric.sphere c r))
    (houter : EqOn u 0 (frontier U)) :
    ∀ x ∈ U \ e.symm '' Metric.closedBall c r, 0 < u x := by
  let K : Set X := e.symm '' Metric.closedBall c r
  have hpre : IsPreconnected (U \ K) :=
    isPreconnected_sdiff_coordBall_closedBall hUpre hr hR hball hcoord
  have hnonneg := greenAnnulus_solution_nonneg hU hUpre hr hR hball hcoord hKcomp
    hucont hharm hinner houter
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed K :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hAopen : IsOpen (U \ K) := hU.sdiff hKclosed
  intro x hx
  by_contra hnot
  have hx0 : u x = 0 := le_antisymm (le_of_not_gt hnot) (hnonneg x (subset_closure hx))
  have hmin : IsMinOn u (U \ K) x := fun y hy => by
    rw [hx0]
    exact hnonneg y (subset_closure hy)
  have hconst : EqOn u (Function.const X (u x)) (U \ K) :=
    hharm.eqOn_const_of_isMinOn_of_isOpen hAopen hx hpre hmin
  obtain ⟨z0, hz0⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r)).mpr hr.le
  have hq0front := inner_sphere_mem_frontier_excised hU hr hR hball hcoord hz0
  have hq0cl : e.symm z0 ∈ closure (U \ K) := frontier_subset_closure hq0front
  have hnebot : (𝓝[U \ K] (e.symm z0)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hq0cl
  have htend_u : Tendsto u (𝓝[U \ K] (e.symm z0)) (𝓝 (u (e.symm z0))) :=
    (hucont (e.symm z0) hq0cl).mono subset_closure
  have htend_0 : Tendsto u (𝓝[U \ K] (e.symm z0)) (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((hconst hy).trans hx0).symm
  have hu0 : u (e.symm z0) = 0 := tendsto_nhds_unique' hnebot htend_u htend_0
  have hpos : 0 < -Real.log r + Real.log R := by
    have := Real.log_lt_log hr hR
    linarith
  linarith [hinner ⟨z0, hz0, rfl⟩, hu0, hpos]

omit [ChartedSpace ℂ X] in
/-- The frontier of a coordinate annulus is contained in its two boundary spheres. -/
theorem frontier_coordAnnulus_subset [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target) :
    frontier (coordBall e c R \ e.symm '' Metric.closedBall c r) ⊆
      e.symm '' Metric.sphere c R ∪ e.symm '' Metric.sphere c r := by
  intro q hq
  have hBopen : IsOpen (coordBall e c R) := isOpen_coordBall hball
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed (e.symm '' Metric.closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  by_cases hqK : q ∈ e.symm '' Metric.closedBall c r
  · exact Or.inr (mem_inner_sphere_of_mem_frontier_excised hBopen hR hball hq hqK)
  · have hqB : q ∈ frontier (coordBall e c R) :=
      frontier_sdiff_of_mem_compl hBopen hKclosed hq hqK
    rw [frontier_coordBall (hr.trans hR) hball] at hqB
    exact Or.inl hqB

omit [ChartedSpace ℂ X] in
/-- The logarithmic radial model on a coordinate annulus is continuous up to its closure. -/
theorem continuousOn_coord_radial [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target) :
    ContinuousOn (fun x => -Real.log ‖e x - e (e.symm c)‖ + Real.log R)
      (closure (coordBall e c R \ e.symm '' Metric.closedBall c r)) := by
  have hRpos : 0 < R := hr.trans hR
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hEcl : closure (coordBall e c R \ e.symm '' Metric.closedBall c r) ⊆
      e.symm '' Metric.closedBall c R := by
    refine (closure_mono sdiff_subset).trans ?_
    rw [closure_coordBall hRpos hball]
  intro x hx
  obtain ⟨z, hzcl, rfl⟩ := hEcl hx
  have hzT : z ∈ e.target := hball hzcl
  have hcT : c ∈ e.target := hball (Metric.mem_closedBall_self hRpos.le)
  have hnorm_ge : r ≤ ‖z - c‖ := by
    by_contra hlt
    rw [not_le] at hlt
    have hzball : z ∈ Metric.ball c r := Metric.mem_ball.mpr (by rwa [dist_eq_norm])
    have hWopen : IsOpen (e.symm '' Metric.ball c r) :=
      e.isOpen_image_symm_of_subset_target isOpen_ball
        (Metric.ball_subset_closedBall.trans hrc)
    have hqW : e.symm z ∈ e.symm '' Metric.ball c r := ⟨z, hzball, rfl⟩
    obtain ⟨w, hwW, hwD⟩ :=
      mem_closure_iff_nhds.mp hx _ (hWopen.mem_nhds hqW)
    rcases hwW with ⟨v, hvball, rfl⟩
    exact hwD.2 ⟨v, Metric.ball_subset_closedBall hvball, rfl⟩
  have hne : e (e.symm z) - e (e.symm c) ≠ 0 := by
    rw [e.right_inv hzT, e.right_inv hcT]
    refine sub_ne_zero.mpr ?_
    intro h
    rw [h, sub_self, norm_zero] at hnorm_ge
    linarith
  have hxsrc : e.symm z ∈ e.source := e.map_target hzT
  have htend_diff : Tendsto (fun y => e y - e (e.symm c)) (𝓝 (e.symm z))
      (𝓝 (e (e.symm z) - e (e.symm c))) :=
    ((e.continuousAt hxsrc).sub continuousAt_const).tendsto
  have htend_norm : Tendsto (fun y => ‖e y - e (e.symm c)‖) (𝓝 (e.symm z))
      (𝓝 ‖e (e.symm z) - e (e.symm c)‖) :=
    (continuous_norm.tendsto _).comp htend_diff
  have hne' : ‖e (e.symm z) - e (e.symm c)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have htend_log := (Real.continuousAt_log hne').tendsto.comp htend_norm
  have hca : ContinuousAt (fun y => -Real.log ‖e y - e (e.symm c)‖ + Real.log R)
      (e.symm z) := htend_log.neg.add tendsto_const_nhds
  exact hca.continuousWithinAt

/-- The logarithmic radial model is harmonic on a coordinate annulus around the pole. -/
theorem harmonicOnNhd_coord_radial [IsManifold 𝓘(ℂ) 1 X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) :
    HarmonicOnNhd ((fun x => -Real.log ‖e x - e (e.symm c)‖) + fun _ => Real.log R)
      (coordBall e c R \ e.symm '' Metric.closedBall c r) := by
  have hRpos : 0 < R := hr.trans hR
  have hBsrc : coordBall e c R ⊆ e.source := by
    rintro _ ⟨z, hzR, rfl⟩
    exact e.map_target (hball (Metric.ball_subset_closedBall hzR))
  have hp_src : e.symm c ∈ e.source := e.map_target (hball (Metric.mem_closedBall_self hRpos.le))
  have hneg := harmonicOnNhd_neg_log_norm_sub (e := e) (U := coordBall e c R) (p := e.symm c)
    he hp_src hBsrc
  have hEsub : coordBall e c R \ e.symm '' Metric.closedBall c r ⊆
      coordBall e c R \ {e.symm c} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxmem
    have hxp : x = e.symm c := by simpa using hxmem
    exact hx.2 ⟨c, Metric.mem_closedBall_self hr.le, hxp.symm⟩
  exact (hneg.mono hEsub).add (harmonicOnNhd_const (Real.log R))

/-- Congruence of harmonicity on an open set. -/
private theorem harmonicOnNhd_congr_apply {f g : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hfg : EqOn f g U) (hf : HarmonicOnNhd f U) : HarmonicOnNhd g U := by
  rw [harmonicOnNhd_def] at hf ⊢
  intro x hx
  refine (hf x hx).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (hfg hy).symm

omit [ChartedSpace ℂ X] in
/-- Comparing the radial model with a Dirichlet solution on the frontier of a coordinate
annulus. -/
private theorem radial_le_on_frontier_coordAnnulus [T2Space X] {U : Set X}
    {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) {u : X → ℝ}
    (hinner : EqOn u (fun _ => -Real.log r + Real.log R) (e.symm '' Metric.sphere c r))
    (hnonneg : ∀ x ∈ closure (U \ e.symm '' Metric.closedBall c r), 0 ≤ u x) :
    ∀ x ∈ frontier (coordBall e c R \ e.symm '' Metric.closedBall c r),
      -Real.log ‖e x - e (e.symm c)‖ + Real.log R ≤ u x := by
  intro x hx
  have hRpos : 0 < R := hr.trans hR
  have hcT : c ∈ e.target := hball (Metric.mem_closedBall_self hRpos.le)
  rcases frontier_coordAnnulus_subset hr hR hball hx with hxout | hxinner
  · rcases hxout with ⟨z, hz, rfl⟩
    have hzT : z ∈ e.target := hball (Metric.sphere_subset_closedBall hz)
    have hzdist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hrad0 : -Real.log ‖e (e.symm z) - e (e.symm c)‖ + Real.log R = 0 := by
      simp only [e.right_inv hzT, e.right_inv hcT, hzdist]
      ring
    rw [hrad0]
    refine hnonneg (e.symm z) ((closure_mono ?_) (frontier_subset_closure hx))
    intro y hy
    exact ⟨hcoord hy.1, hy.2⟩
  · rcases hxinner with ⟨z, hz, rfl⟩
    have hzT : z ∈ e.target :=
      hball ((Metric.closedBall_subset_closedBall hR.le) (Metric.sphere_subset_closedBall hz))
    have hzdist : ‖z - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hradval : -Real.log ‖e (e.symm z) - e (e.symm c)‖ + Real.log R =
        -Real.log r + Real.log R := by
      simp only [e.right_inv hzT, e.right_inv hcT, hzdist]
    rw [hradval, hinner ⟨z, hz, rfl⟩]

/-- **Radial lower bound.** On a coordinate annulus, the approximate Green function dominates the
logarithmic radial model of the coordinate ball. -/
theorem radial_le_of_greenAnnulus_solution [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U)) {u : X → ℝ}
    (hucont : ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r)))
    (hharm : HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r))
    (hinner : EqOn u (fun _ => -Real.log r + Real.log R) (e.symm '' Metric.sphere c r))
    (houter : EqOn u 0 (frontier U)) :
    ∀ x ∈ coordBall e c R \ e.symm '' Metric.closedBall c r,
      -Real.log ‖e x - e (e.symm c)‖ + Real.log R ≤ u x := by
  let E : Set X := coordBall e c R \ e.symm '' Metric.closedBall c r
  let rad : X → ℝ := fun x => -Real.log ‖e x - e (e.symm c)‖ + Real.log R
  have hRpos : 0 < R := hr.trans hR
  have hrc : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed (e.symm '' Metric.closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hrc)).isClosed
  have hEsubA : E ⊆ U \ e.symm '' Metric.closedBall c r := fun x hx => ⟨hcoord hx.1, hx.2⟩
  have hnonneg := greenAnnulus_solution_nonneg hU hUpre hr hR hball hcoord hKcomp
    hucont hharm hinner houter
  have hEopen : IsOpen E := (isOpen_coordBall hball).sdiff hKclosed
  have hEpre : IsPreconnected E := isPreconnected_coordAnnulus hr.le hR hball
  have hEK : IsCompact (closure E) := by
    have hbig : IsCompact (closure (coordBall e c R)) := by
      rw [closure_coordBall hRpos hball]
      exact (isCompact_closedBall c R).image_of_continuousOn (e.symm.continuousOn.mono hball)
    exact hbig.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  obtain ⟨z0, hz0⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r)).mpr hr.le
  have hEne : (frontier E).Nonempty :=
    ⟨e.symm z0, inner_sphere_mem_frontier_excised (isOpen_coordBall hball) hr hR hball
      (subset_rfl : coordBall e c R ⊆ coordBall e c R) hz0⟩
  have hradharm : HarmonicOnNhd rad E := by
    have hsum := harmonicOnNhd_coord_radial he hr hR hball
    refine harmonicOnNhd_congr_apply hEopen ?_ hsum
    intro x _
    simp only [rad, Pi.add_apply]
  have hradcont : ContinuousOn rad (closure E) := by
    simpa only [E, rad] using continuousOn_coord_radial hr hR hball
  have hucontE : ContinuousOn u (closure E) := hucont.mono (closure_mono hEsubA)
  have hharmE : HarmonicOnNhd u E := hharm.mono hEsubA
  have hle := radial_le_on_frontier_coordAnnulus hr hR hball hcoord hinner hnonneg
  have h := SubharmonicOn.le_of_le_frontier hEopen hEpre hEK hEne hradharm.subharmonicOn
    hradcont hharmE hucontE hle
  intro x hx
  exact h x (subset_closure hx)

/-- The radial lower bound on the sphere of an intermediate radius. -/
private theorem radial_le_on_inner_sphere [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r₁ r₂ R : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁)
    (hR : r₁ < R) (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U)) {u : X → ℝ}
    (hucont : ContinuousOn u (closure (U \ e.symm '' Metric.closedBall c r₂)))
    (hharm : HarmonicOnNhd u (U \ e.symm '' Metric.closedBall c r₂))
    (hinner : EqOn u (fun _ => -Real.log r₂ + Real.log R) (e.symm '' Metric.sphere c r₂))
    (houter : EqOn u 0 (frontier U)) :
    ∀ x ∈ e.symm '' Metric.sphere c r₁, -Real.log r₁ + Real.log R ≤ u x := by
  have hr₂R : r₂ < R := hr₂₁.trans hR
  have hRpos : 0 < R := hr₂.trans hr₂R
  have hrc₂ : Metric.closedBall c r₂ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hr₂R.le).trans hball
  have hrad := radial_le_of_greenAnnulus_solution hU hUpre he hr₂ hr₂R hball hcoord hKcomp
    hucont hharm hinner houter
  have hcT : c ∈ e.target := hball (Metric.mem_closedBall_self hRpos.le)
  intro x hx
  rcases hx with ⟨z, hz, rfl⟩
  have hzT : z ∈ e.target :=
    hball ((Metric.closedBall_subset_closedBall hR.le) (Metric.sphere_subset_closedBall hz))
  have hzdist : ‖z - c‖ = r₁ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hzmem : z ∈ Metric.ball c R := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hxE : e.symm z ∈ coordBall e c R \ e.symm '' Metric.closedBall c r₂ := by
    refine ⟨⟨z, hzmem, rfl⟩, ?_⟩
    rintro ⟨w, hwcl, hwe⟩
    have hwT : w ∈ e.target := hrc₂ hwcl
    have hzw : z = w := by
      have := congrArg e hwe
      simpa only [e.right_inv hzT, e.right_inv hwT] using this.symm
    have hle : dist z c ≤ r₂ := by
      have := Metric.mem_closedBall.mp hwcl
      simpa only [hzw] using this
    have : r₁ ≤ r₂ := by
      rw [← hzdist]
      simpa only [dist_eq_norm] using hle
    linarith
  have h := hrad (e.symm z) hxE
  simpa only [e.right_inv hzT, e.right_inv hcT, hzdist] using h

/-- **Monotonicity of the approximate Green functions.** Shrinking the excised inner ball
increases the shifted Dirichlet solution on the common domain. -/
theorem greenAnnulus_solution_monotone [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r₁ r₂ R : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁)
    (hR : r₁ < R) (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U)) {u₁ u₂ : X → ℝ}
    (hu₁cont : ContinuousOn u₁ (closure (U \ e.symm '' Metric.closedBall c r₁)))
    (hu₁harm : HarmonicOnNhd u₁ (U \ e.symm '' Metric.closedBall c r₁))
    (hu₁inner : EqOn u₁ (fun _ => -Real.log r₁ + Real.log R) (e.symm '' Metric.sphere c r₁))
    (hu₁outer : EqOn u₁ 0 (frontier U))
    (hu₂cont : ContinuousOn u₂ (closure (U \ e.symm '' Metric.closedBall c r₂)))
    (hu₂harm : HarmonicOnNhd u₂ (U \ e.symm '' Metric.closedBall c r₂))
    (hu₂inner : EqOn u₂ (fun _ => -Real.log r₂ + Real.log R) (e.symm '' Metric.sphere c r₂))
    (hu₂outer : EqOn u₂ 0 (frontier U)) :
    ∀ x ∈ U \ e.symm '' Metric.closedBall c r₁, u₁ x ≤ u₂ x := by
  let A : Set X := U \ e.symm '' Metric.closedBall c r₁
  have hr₁ : 0 < r₁ := hr₂.trans hr₂₁
  have hpre₁ : IsPreconnected A :=
    isPreconnected_sdiff_coordBall_closedBall hUpre hr₁ hR hball hcoord
  have hrc₁ : Metric.closedBall c r₁ ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hKclosed : IsClosed (e.symm '' Metric.closedBall c r₁) :=
    ((isCompact_closedBall c r₁).image_of_continuousOn (e.symm.continuousOn.mono hrc₁)).isClosed
  have hAopen : IsOpen A := hU.sdiff hKclosed
  have hKclosure : IsCompact (closure A) :=
    hKcomp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  obtain ⟨z0, hz0⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r₁)).mpr hr₁.le
  have hne : (frontier A).Nonempty :=
    ⟨e.symm z0, inner_sphere_mem_frontier_excised hU hr₁ hR hball hcoord hz0⟩
  have hA₁A₂ : A ⊆ U \ e.symm '' Metric.closedBall c r₂ := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rintro ⟨w, hwcl, hwe⟩
    exact hx.2 ⟨w, Metric.mem_closedBall.mpr
      ((Metric.mem_closedBall.mp hwcl).trans hr₂₁.le), hwe⟩
  have hge := radial_le_on_inner_sphere hU hUpre he hr₂ hr₂₁ hR hball hcoord hKcomp
    hu₂cont hu₂harm hu₂inner hu₂outer
  have hfr : ∀ x ∈ frontier A, u₁ x ≤ u₂ x := by
    intro x hx
    rcases frontier_excised_subset hU hR hball hx with hxinner | hxouter
    · rw [hu₁inner hxinner]
      exact hge x hxinner
    · rw [hu₁outer hxouter, hu₂outer hxouter]
  have h := SubharmonicOn.le_of_le_frontier hAopen hpre₁ hKclosure hne hu₁harm.subharmonicOn
    hu₁cont (hu₂harm.mono hA₁A₂) (hu₂cont.mono (closure_mono hA₁A₂)) hfr
  intro x hx
  exact h x (subset_closure hx)

end TauCeti.RiemannSurface
