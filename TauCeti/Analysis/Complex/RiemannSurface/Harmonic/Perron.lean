/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Subharmonic
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Convergence
import TauCeti.Analysis.Complex.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.PDE.Harnack.Convergence
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Harmonic lifting in coordinate balls and Perron's theorem on Riemann surfaces

This file develops harmonic replacement (lifting) in coordinate balls of a Riemann surface and
uses it, together with the Harnack convergence theorem on surfaces, to prove the abstract Perron
supremum theorem: the supremum of a locally bounded-above family of continuous subharmonic
functions that is closed under pointwise maxima and harmonic replacement in coordinate balls is
harmonic.

## Main declarations

* `TauCeti.RiemannSurface.ballLift`: harmonic lifting of a function in the coordinate ball of a
  chart (the Dirichlet solution with the function's boundary values inside the ball, the function
  itself outside).
* `TauCeti.RiemannSurface.ballLift_harmonicOn`: the lifting is harmonic on the coordinate ball.
* `TauCeti.RiemannSurface.ballLift_continuousOn`: it is continuous on the ambient open set.
* `TauCeti.RiemannSurface.le_ballLift`: it dominates a subharmonic function in the ball.
* `TauCeti.RiemannSurface.ballLift_mono`: it is monotone.
* `TauCeti.RiemannSurface.IsPerronFamily`: a locally bounded-above family of continuous
  subharmonic functions closed under pointwise maxima and coordinate-ball harmonic replacement.
* `TauCeti.RiemannSurface.harmonicOnNhd_sSup_of_isPerronFamily`: the pointwise supremum of a
  Perron family is harmonic (Perron's theorem on Riemann surfaces).

## References

* O. Perron, *Eine neue Behandlung der ersten Randwertaufgabe für Δu = 0*, Math. Z. 18 (1923).
* L. C. Evans, *Partial Differential Equations*, Section 2.2.3.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-! ### Harmonic lifting in coordinate balls -/

/-- The image of the open coordinate ball `ball c r` under `e.symm`. -/
@[expose] def coordBall (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (r : ℝ) : Set X :=
  e.symm '' Metric.ball c r

/-- The image of the coordinate sphere `sphere c r` under `e.symm`. -/
def coordSphere (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (r : ℝ) : Set X :=
  e.symm '' Metric.sphere c r

open Classical in
/-- The harmonic lifting of a function `f` in a coordinate ball: inside the coordinate ball it is
the Dirichlet solution for the boundary values of `f` on the coordinate sphere; outside the ball
it is `f` itself. -/
def ballLift (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (r : ℝ) (f : X → ℝ) : X → ℝ :=
  if hf : ContinuousOn (f ∘ e.symm) (Metric.sphere c r) then
    (coordBall e c r).piecewise
      ((exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hf).choose ∘ e) f
  else f

omit [ChartedSpace ℂ X] in
open Classical in
/-- Specification of the harmonic lifting when the boundary data are continuous on the coordinate
sphere. -/
private theorem ballLift_spec {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ} {f : X → ℝ}
    (hf : ContinuousOn (f ∘ e.symm) (Metric.sphere c r)) :
    ∃ H : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd H (Metric.ball c r) ∧
      ContinuousOn H (Metric.closedBall c r) ∧
      EqOn H (f ∘ e.symm) (Metric.sphere c r) ∧
      ballLift e c r f = (coordBall e c r).piecewise (H ∘ e) f := by
  obtain ⟨hH, hHc, hHv⟩ :=
    (exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere hf).choose_spec
  refine ⟨_, hH, hHc, hHv, ?_⟩
  rw [ballLift, dite_eq_left hf]

omit [ChartedSpace ℂ X] in
open Classical in
/-- Outside the coordinate ball, the harmonic lifting agrees with the original function. -/
theorem ballLift_eq_of_notMem {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ} {f : X → ℝ}
    {y : X} (hy : y ∉ coordBall e c r) : ballLift e c r f y = f y := by
  by_cases hf : ContinuousOn (f ∘ e.symm) (Metric.sphere c r)
  · obtain ⟨H, -, -, -, hlift⟩ := ballLift_spec hf
    rw [hlift]
    exact piecewise_eqOn_compl (coordBall e c r) (H ∘ e) f hy
  · rw [ballLift, dite_eq_right hf]

omit [ChartedSpace ℂ X] in
/-- The coordinate ball is open when its closed ball lies in the chart target. -/
theorem isOpen_coordBall {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (hball : Metric.closedBall c r ⊆ e.target) : IsOpen (coordBall e c r) :=
  e.isOpen_image_symm_of_subset_target isOpen_ball (Metric.ball_subset_closedBall.trans hball)

omit [ChartedSpace ℂ X] in
/-- The closure of a coordinate ball whose closed ball lies in the chart target. -/
theorem closure_coordBall [T2Space X] {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall c r ⊆ e.target) :
    closure (coordBall e c r) = e.symm '' Metric.closedBall c r := by
  have hcompact : IsCompact (e.symm '' Metric.closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hball)
  refine Set.Subset.antisymm (closure_minimal ?_ hcompact.isClosed) ?_
  · exact image_mono Metric.ball_subset_closedBall
  · have hcont : ContinuousOn e.symm (closure (Metric.ball c r)) := by
      rw [closure_ball c hr.ne']
      exact e.symm.continuousOn.mono hball
    have h := hcont.image_closure (s := Metric.ball c r)
    rwa [closure_ball c hr.ne'] at h

omit [ChartedSpace ℂ X] in
/-- The frontier of a coordinate ball whose closed ball lies in the chart target. -/
theorem frontier_coordBall [T2Space X] {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ e.target) :
    frontier (coordBall e c r) = e.symm '' Metric.sphere c r := by
  have hB_open := isOpen_coordBall hball
  have hcl := closure_coordBall hr hball
  have hdisj : Disjoint (coordBall e c r) (e.symm '' Metric.sphere c r) := by
    rw [Set.disjoint_left]
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, hwe⟩
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
    have hwT : w ∈ e.target := hball (Metric.sphere_subset_closedBall hw)
    have hEq : z = w := e.symm.injOn hzT hwT hwe.symm
    rw [hEq] at hz
    exact (ne_of_lt (Metric.mem_ball.mp hz)) (Metric.mem_sphere.mp hw)
  have hdiff : (e.symm '' Metric.ball c r ∪ e.symm '' Metric.sphere c r) \
      (e.symm '' Metric.ball c r) = e.symm '' Metric.sphere c r := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxB⟩
      · exact absurd hx hxB
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, fun hxB => Set.disjoint_left.mp hdisj hxB hx⟩
  rw [hB_open.frontier_eq, hcl, ← ball_union_sphere, image_union]
  exact hdiff

open Classical in
/-- A harmonic lifting is harmonic on the coordinate ball. -/
theorem ballLift_harmonicOn [IsManifold 𝓘(ℂ) 1 X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r : ℝ} {f : X → ℝ}
    (hf : ContinuousOn (f ∘ e.symm) (Metric.sphere c r))
    (hball : Metric.closedBall c r ⊆ e.target) :
    HarmonicOnNhd (ballLift e c r f) (coordBall e c r) := by
  rw [harmonicOnNhd_def]
  intro y hy
  obtain ⟨z, hz_ball, rfl⟩ := hy
  have hz_target : z ∈ e.target := hball (Metric.ball_subset_closedBall hz_ball)
  obtain ⟨H, hH, -, -, hlift⟩ := ballLift_spec hf
  have hHy : HarmonicAt (fun x => H (e x)) (e.symm z) := by
    rw [harmonicAt_symm_iff_of_mem_maximalAtlas he hz_target]
    have hEq : ((fun x => H (e x)) ∘ e.symm) =ᶠ[𝓝 z] H := by
      filter_upwards [e.open_target.mem_nhds hz_target] with w hw
      simp only [Function.comp_apply]
      rw [e.right_inv hw]
    exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (hH z hz_ball)
  have hB_open : IsOpen (coordBall e c r) := isOpen_coordBall hball
  have hEq_lift : ballLift e c r f =ᶠ[𝓝 (e.symm z)] fun x => H (e x) := by
    filter_upwards [hB_open.mem_nhds ⟨z, hz_ball, rfl⟩] with w hw
    rw [hlift]
    exact piecewise_eq_of_mem _ _ _ hw
  exact (harmonicAt_congr_nhds hEq_lift).2 hHy

omit [ChartedSpace ℂ X] in
open Classical in
/-- The coordinate-ball harmonic lifting is continuous on any open set containing the closed
coordinate ball. -/
theorem ballLift_continuousOn [T2Space X] {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    {f : X → ℝ} {U : Set X} (hf : ContinuousOn f U)
    (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) (hr : 0 < r) :
    ContinuousOn (ballLift e c r f) U := by
  have hsphere_cont : ContinuousOn (f ∘ e.symm) (Metric.sphere c r) := by
    refine hf.comp (e.symm.continuousOn.mono ?_) ?_
    · exact (Metric.sphere_subset_closedBall).trans hball
    · intro z hz
      exact hUball ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
  obtain ⟨H, -, hHc, hHv, hlift⟩ := ballLift_spec hsphere_cont
  let B : Set X := coordBall e c r
  have hB_open : IsOpen B := isOpen_coordBall hball
  have hfront : frontier B = e.symm '' Metric.sphere c r := frontier_coordBall hr hball
  have hcl : closure B = e.symm '' Metric.closedBall c r := closure_coordBall hr hball
  have hf_piece : ContinuousOn (H ∘ e) (U ∩ closure B) := by
    rw [hcl, Set.inter_eq_right.mpr (fun x hx => hUball hx)]
    refine hHc.comp (e.continuousOn.mono ?_) ?_
    · rintro x ⟨z, hz, rfl⟩
      exact e.map_target (hball hz)
    · rintro x ⟨z, hz, rfl⟩
      simpa only [e.right_inv (hball hz)] using hz
  have hg_piece : ContinuousOn f (U ∩ closure Bᶜ) := by
    rw [hB_open.isClosed_compl.closure_eq]
    exact hf.mono inter_subset_left
  have hboundary : ∀ x ∈ U ∩ frontier B, (H ∘ e) x = f x := by
    rintro x ⟨-, hx⟩
    rw [hfront] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hzT : z ∈ e.target := hball (Metric.sphere_subset_closedBall hz)
    simp only [Function.comp_apply]
    rw [e.right_inv hzT]
    exact hHv hz
  have hpiece : ContinuousOn (B.piecewise (H ∘ e) f) U :=
    ContinuousOn.piecewise hboundary hf_piece hg_piece
  rw [hlift]
  exact hpiece

omit [ChartedSpace ℂ X] in
open Classical in
/-- The coordinate-ball harmonic lifting of a function continuous on `closure U` is continuous
on `closure U`, when the closed coordinate ball lies in `U`. -/
theorem ballLift_continuousOn_closure [T2Space X] {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    {v : X → ℝ} {U : Set X} (hU : IsOpen U) (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U)
    (hv : ContinuousOn v (closure U)) :
    ContinuousOn (ballLift e c r v) (closure U) := by
  have hcontU : ContinuousOn (ballLift e c r v) U :=
    ballLift_continuousOn (hv.mono subset_closure) hball hUball hr
  let K : Set X := e.symm '' Metric.closedBall c r
  have hK_compact : IsCompact K :=
    (isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hball)
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_sub : K ⊆ U := hUball
  intro y hycl
  by_cases hyU : y ∈ U
  · exact (hcontU.continuousAt (hU.mem_nhds hyU)).continuousWithinAt
  · have hyK : y ∉ K := fun h => hyU (hK_sub h)
    have hEv : ballLift e c r v =ᶠ[𝓝[closure U] y] v := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hK_closed.isOpen_compl.mem_nhds hyK)] with z _ hzK
      refine ballLift_eq_of_notMem fun hzB => hzK ?_
      obtain ⟨w, hw, hwe⟩ := hzB
      exact ⟨w, Metric.ball_subset_closedBall hw, hwe⟩
    exact (hv y hycl).congr_of_eventuallyEq_of_mem hEv hycl

open Classical in
/-- A subharmonic function on `U` is below its harmonic lifting in the coordinate ball. -/
theorem le_ballLift [IsManifold 𝓘(ℂ) 1 X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r : ℝ} {f : X → ℝ} {U : Set X}
    (hU : IsOpen U) (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) (hf : SubharmonicOn f U) :
    ∀ y ∈ coordBall e c r, f y ≤ ballLift e c r f y := by
  have hsphere_cont : ContinuousOn (f ∘ e.symm) (Metric.sphere c r) := by
    refine hf.continuousOn.comp (e.symm.continuousOn.mono ?_) ?_
    · exact (Metric.sphere_subset_closedBall).trans hball
    · intro z hz
      exact hUball ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
  obtain ⟨H, hH, hHc, hHv, hlift⟩ := ballLift_spec hsphere_cont
  have hclosed_cont : ContinuousOn (f ∘ e.symm) (Metric.closedBall c r) :=
    hf.continuousOn.comp (e.symm.continuousOn.mono hball)
      (fun z hz => hUball ⟨z, hz, rfl⟩)
  have hU' : IsOpen (U ∩ e.source) := hU.inter e.open_source
  have hf' : SubharmonicOn f (U ∩ e.source) := hf.mono inter_subset_left
  have hchart : TauCeti.SubharmonicOn (f ∘ e.symm) (e '' (U ∩ e.source)) :=
    (subharmonicOn_iff_of_mem_maximalAtlas (u := f) he hU' inter_subset_right).1 hf'
  have hball_sub : Metric.ball c r ⊆ e '' (U ∩ e.source) := by
    intro z hz
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
    refine ⟨e.symm z, ⟨hUball ⟨z, Metric.ball_subset_closedBall hz, rfl⟩,
      e.map_target hzT⟩, ?_⟩
    exact e.right_inv hzT
  have hplanar : ∀ z ∈ Metric.closedBall c r, (f ∘ e.symm) z ≤ H z :=
    (hchart.mono hball_sub).le_of_le_sphere hclosed_cont hH hHc fun z hz => (hHv hz).ge
  rintro y ⟨z, hz_ball, rfl⟩
  have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz_ball)
  have hB_mem : e.symm z ∈ coordBall e c r := ⟨z, hz_ball, rfl⟩
  rw [hlift, piecewise_eq_of_mem _ _ _ hB_mem]
  simpa only [Function.comp_apply, e.right_inv hzT] using
    hplanar z (Metric.ball_subset_closedBall hz_ball)

omit [ChartedSpace ℂ X] in
open Classical in
/-- The harmonic lifting is monotone in the function. -/
theorem ballLift_mono {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ} {f g : X → ℝ}
    {U : Set X} (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (hfg : ∀ y ∈ U, f y ≤ g y) :
    ∀ y ∈ U, ballLift e c r f y ≤ ballLift e c r g y := by
  have hf_sph : ContinuousOn (f ∘ e.symm) (Metric.sphere c r) := by
    refine hf.comp (e.symm.continuousOn.mono ?_) ?_
    · exact (Metric.sphere_subset_closedBall).trans hball
    · intro z hz; exact hUball ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
  have hg_sph : ContinuousOn (g ∘ e.symm) (Metric.sphere c r) := by
    refine hg.comp (e.symm.continuousOn.mono ?_) ?_
    · exact (Metric.sphere_subset_closedBall).trans hball
    · intro z hz; exact hUball ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
  obtain ⟨Hf, hHf, hHfc, hHfv, hlf⟩ := ballLift_spec hf_sph
  obtain ⟨Hg, hHg, hHgc, hHgv, hlg⟩ := ballLift_spec hg_sph
  have hH_le : ∀ z ∈ Metric.closedBall c r, Hf z ≤ Hg z := by
    refine hHf.subharmonicOn.le_of_le_sphere hHfc hHg hHgc fun z hz => ?_
    rw [hHfv hz, hHgv hz]
    exact hfg _ (hUball ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩)
  intro y hy
  by_cases hyB : y ∈ coordBall e c r
  · obtain ⟨z, hz_ball, rfl⟩ := hyB
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz_ball)
    rw [hlf, hlg,
      piecewise_eq_of_mem (s := coordBall e c r) (f := Hf ∘ e) (g := f)
        (i := e.symm z) ⟨z, hz_ball, rfl⟩,
      piecewise_eq_of_mem (s := coordBall e c r) (f := Hg ∘ e) (g := g)
        (i := e.symm z) ⟨z, hz_ball, rfl⟩]
    simpa only [Function.comp_apply, e.right_inv hzT] using
      hH_le z (Metric.ball_subset_closedBall hz_ball)
  · rw [ballLift_eq_of_notMem hyB, ballLift_eq_of_notMem hyB]
    exact hfg y hy

omit [ChartedSpace ℂ X] in
open Classical in
/-- The chart representative of a coordinate-ball harmonic lifting is the planar piecewise
function (Dirichlet solution inside the ball, the original function outside). -/
private theorem ballLift_comp_eqOn {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    {v : X → ℝ} {U : Set X} {H : ℂ → ℝ} (hball : Metric.closedBall c r ⊆ e.target)
    (hlift : ballLift e c r v = (coordBall e c r).piecewise (H ∘ e) v) :
    EqOn ((ballLift e c r v) ∘ e.symm)
      (fun z => if z ∈ Metric.ball c r then H z else v (e.symm z)) (e '' (U ∩ e.source)) := by
  rintro z ⟨y, ⟨_, hyS⟩, rfl⟩
  by_cases hyB : e y ∈ Metric.ball c r
  · have hyB' : y ∈ coordBall e c r := ⟨e y, hyB, e.left_inv hyS⟩
    have hval : ballLift e c r v y = H (e y) := by
      rw [hlift, piecewise_eq_of_mem _ _ _ hyB']
      rfl
    have hsymm : e.symm (e y) = y := e.left_inv hyS
    rw [Function.comp_apply, hsymm, hval]
    simp only [ite_eq_left hyB]
  · have hnotcoord : y ∉ coordBall e c r := by
      rintro ⟨w, hw, hwe⟩
      have hwT : w ∈ e.target := hball (Metric.ball_subset_closedBall hw)
      have hw_eq : w = e y :=
        e.symm.injOn hwT (e.map_source hyS) (by rw [hwe, e.left_inv hyS])
      rw [hw_eq] at hw
      exact hyB hw
    have hval : ballLift e c r v y = v y := ballLift_eq_of_notMem hnotcoord
    have hsymm : e.symm (e y) = y := e.left_inv hyS
    simp only [Function.comp_apply, hsymm, hval, ite_eq_right hyB]

open Classical in
/-- The chart representative of the harmonic lifting of a subharmonic function is subharmonic. -/
private theorem ballLift_chart_subharmonic [IsManifold 𝓘(ℂ) 1 X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {c : ℂ} {r : ℝ} (hr : 0 < r) {v : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) (hv : SubharmonicOn v U) :
    SubharmonicOn (ballLift e c r v) (U ∩ e.source) := by
  have hboundary : ContinuousOn (v ∘ e.symm) (Metric.sphere c r) := by
    refine hv.continuousOn.comp (e.symm.continuousOn.mono ?_) ?_
    · exact (Metric.sphere_subset_closedBall).trans hball
    · intro z hz
      exact hUball ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
  obtain ⟨H, hH, hHc, hHv, hlift⟩ := ballLift_spec hboundary
  let Ω : Set ℂ := e '' (U ∩ e.source)
  have hU' : IsOpen (U ∩ e.source) := hU.inter e.open_source
  have hΩ : IsOpen Ω := e.isOpen_image_of_subset_source hU' inter_subset_right
  have hvel : EqOn ((ballLift e c r v) ∘ e.symm)
      (fun z => if z ∈ Metric.ball c r then H z else v (e.symm z)) Ω := by
    exact ballLift_comp_eqOn hball hlift
  have hchart_sub : TauCeti.SubharmonicOn (v ∘ e.symm) Ω :=
    (subharmonicOn_iff_of_mem_maximalAtlas (u := v) he hU' inter_subset_right).1
      (hv.mono inter_subset_left)
  have hball_sub : Metric.closedBall c r ⊆ Ω := by
    intro z hz
    have hzT : z ∈ e.target := hball hz
    refine ⟨e.symm z, ⟨hUball ⟨z, hz, rfl⟩, e.map_target hzT⟩, ?_⟩
    exact e.right_inv hzT
  have hrep : TauCeti.SubharmonicOn
      (fun z => if z ∈ Metric.ball c r then H z else v (e.symm z)) Ω :=
    hchart_sub.harmonic_replacement hΩ hr hball_sub hH hHc hHv
  have hcoord : TauCeti.SubharmonicOn ((ballLift e c r v) ∘ e.symm) Ω :=
    hrep.congr hΩ fun z hz => hvel hz
  have hL_inter : SubharmonicOn (ballLift e c r v) (U ∩ e.source) :=
    (subharmonicOn_iff_of_mem_maximalAtlas (u := ballLift e c r v) he hU' inter_subset_right).2
      hcoord
  exact hL_inter

open Classical in
/-- **Harmonic lifting preserves subharmonicity.** The harmonic replacement of a subharmonic
function in a coordinate ball is subharmonic on the whole domain. -/
theorem ballLift_subharmonicOn [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {c : ℂ} {r : ℝ} (hr : 0 < r) {v : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) (hv : SubharmonicOn v U) :
    SubharmonicOn (ballLift e c r v) U := by
  have hL_inter : SubharmonicOn (ballLift e c r v) (U ∩ e.source) :=
    ballLift_chart_subharmonic he hr hU hball hUball hv
  have hU' : IsOpen (U ∩ e.source) := hU.inter e.open_source
  refine SubharmonicOn.of_locally fun x hx => ?_
  by_cases hxS : x ∈ e.source
  · refine ⟨U ∩ e.source, hU', ⟨hx, hxS⟩, ?_⟩
    have hEq : U ∩ (U ∩ e.source) = U ∩ e.source := by
      rw [← Set.inter_assoc, Set.inter_self]
    rw [hEq]
    exact hL_inter
  · have hnotcol : x ∉ e.symm '' Metric.closedBall c r := by
      rintro ⟨w, hw, hwe⟩
      have hwS : e.symm w ∈ e.source := e.map_target (hball hw)
      rw [hwe] at hwS
      exact hxS hwS
    have hclosed : IsClosed (e.symm '' Metric.closedBall c r) := by
      have hcomp : IsCompact (e.symm '' Metric.closedBall c r) :=
        (isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hball)
      exact hcomp.isClosed
    refine ⟨(e.symm '' Metric.closedBall c r)ᶜ, hclosed.isOpen_compl, hnotcol, ?_⟩
    refine (hv.mono inter_subset_left).congr (hU.inter hclosed.isOpen_compl) fun y hy => ?_
    have hnot : y ∉ coordBall e c r := by
      rintro ⟨z, hz, rfl⟩
      exact hy.2 ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
    exact ballLift_eq_of_notMem hnot

/-! ### Perron families -/

/-- The pointwise supremum of a family of real functions on `X`. -/
@[expose] noncomputable def familySup (F : Set (X → ℝ)) (x : X) : ℝ :=
  sSup ((fun f : X → ℝ => f x) '' F)

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
theorem familySup_def (F : Set (X → ℝ)) (x : X) :
    familySup F x = sSup ((fun f : X → ℝ => f x) '' F) :=
  rfl

variable [IsManifold 𝓘(ℂ) 1 X]

/-- A **Perron family** on an open set `U` of a Riemann surface: a nonempty family of continuous
subharmonic functions on `U`, locally bounded above on `U`, closed under pointwise maxima and
closed under harmonic replacement in coordinate balls. -/
structure IsPerronFamily (F : Set (X → ℝ)) (U : Set X) : Prop where
  /-- Every member is continuous on `U`. -/
  continuous : ∀ f ∈ F, ContinuousOn f U
  /-- Every member is subharmonic on `U`. -/
  subharmonic : ∀ f ∈ F, SubharmonicOn f U
  /-- The family is nonempty. -/
  nonempty : F.Nonempty
  /-- The family is locally bounded above on `U`. -/
  locallyBoundedAbove : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ M : ℝ, ∀ f ∈ F, ∀ y ∈ V, f y ≤ M
  /-- The family is closed under pointwise maxima. -/
  sup_mem : ∀ f ∈ F, ∀ g ∈ F, f ⊔ g ∈ F
  /-- The family is closed under harmonic replacement in coordinate balls. -/
  lift_mem : ∀ f ∈ F, ∀ (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (r : ℝ),
    e ∈ maximalAtlas 𝓘(ℂ) 1 X → 0 < r → Metric.closedBall c r ⊆ e.target →
      e.symm '' Metric.closedBall c r ⊆ U → ballLift e c r f ∈ F

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A function in a Perron family is bounded at each point of `U` by the family supremum. -/
private theorem le_familySup {F : Set (X → ℝ)} {U : Set X} (hF : IsPerronFamily F U)
    {f : X → ℝ} (hf : f ∈ F) {y : X} (hy : y ∈ U) : f y ≤ familySup F y := by
  rw [familySup_def]
  obtain ⟨V, hV, M, hM⟩ := hF.locallyBoundedAbove y hy
  exact le_csSup ⟨M, by rintro _ ⟨h, hh, rfl⟩; exact hM h hh _ (mem_of_mem_nhds hV)⟩
    (mem_image_of_mem (fun h : X → ℝ => h y) hf)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The family supremum is the least upper bound of the family at each point of `U`. -/
private theorem familySup_le {F : Set (X → ℝ)} {U : Set X} (hF : IsPerronFamily F U)
    {y : X} (_hy : y ∈ U) {a : ℝ} (h : ∀ f ∈ F, f y ≤ a) : familySup F y ≤ a := by
  rw [familySup_def]
  exact csSup_le (hF.nonempty.image _) (by rintro _ ⟨f, hf, rfl⟩; exact h f hf)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A finite family of members of a Perron family has its pointwise supremum in the family. -/
private theorem finset_sup'_mem {F : Set (X → ℝ)} {U : Set X} (hF : IsPerronFamily F U)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, f i ∈ F) :
    s.sup' hs f ∈ F :=
  Finset.sup'_induction hs f (p := fun g => g ∈ F) (fun a ha b hb => hF.sup_mem a ha b hb) hf

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- An approximating family: for each `n`, a member of the Perron family close to the family
supremum at the first `n + 1` points of a sequence. -/
private theorem exists_approx_family {F : Set (X → ℝ)} {U : Set X}
    (hF : IsPerronFamily F U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (D : ℕ → Metric.ball c r) :
    ∃ w : ℕ → X → ℝ, (∀ n, w n ∈ F) ∧
      (∀ n, ∀ y ∈ U, w n y ≤ familySup F y) ∧
      ∀ n k, k ≤ n → familySup F (e.symm (D k)) - 1 / (n + 1) < w n (e.symm (D k)) := by
  classical
  have hex : ∀ n k : ℕ, ∃ f : X → ℝ, f ∈ F ∧
      familySup F (e.symm (D k)) - 1 / (n + 1) < f (e.symm (D k)) := by
    intro n k
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hlt : familySup F (e.symm (D k)) - 1 / (n + 1) <
        sSup ((fun f : X → ℝ => f (e.symm (D k))) '' F) := by
      rw [← familySup_def]; linarith
    obtain ⟨a, ha, hlt'⟩ := exists_lt_of_lt_csSup (hF.nonempty.image _) hlt
    obtain ⟨f, hf, rfl⟩ := ha
    exact ⟨f, hf, hlt'⟩
  choose v hv_mem hv_gt using hex
  let w : ℕ → X → ℝ := fun n =>
    (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
      (fun k => v n k)
  have hw_mem : ∀ n, w n ∈ F := fun n =>
    finset_sup'_mem hF _ (fun k _ => hv_mem n k)
  have hw_le_u : ∀ n, ∀ y ∈ U, w n y ≤ familySup F y :=
    fun n y hy => le_familySup hF (hw_mem n) hy
  have hw_approx : ∀ n k, k ≤ n →
      familySup F (e.symm (D k)) - 1 / (n + 1) < w n (e.symm (D k)) := by
    intro n k hk
    have hle : v n k ≤ w n :=
      Finset.le_sup' (fun k => v n k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact lt_of_lt_of_le (hv_gt n k) (hle (e.symm (D k)))
  exact ⟨w, hw_mem, hw_le_u, hw_approx⟩

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A monotone sequence of members of a Perron family that approaches its supremum at all points
of a dense sequence in a coordinate ball. -/
private theorem exists_monotone_seq_approx {F : Set (X → ℝ)} {U : Set X}
    (hF : IsPerronFamily F U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (D : ℕ → Metric.ball c r) :
    ∃ g : ℕ → X → ℝ, (∀ n, g n ∈ F) ∧ Monotone g ∧
      (∀ n, ∀ y ∈ U, g n y ≤ familySup F y) ∧
      ∀ n k, k ≤ n → familySup F (e.symm (D k)) - 1 / (n + 1) < g n (e.symm (D k)) := by
  obtain ⟨w, hw_mem, _, hw_approx⟩ := exists_approx_family hF D
  let g : ℕ → X → ℝ := fun n => Nat.rec (w 0) (fun m g_m => g_m ⊔ w (m + 1)) n
  have hg_succ : ∀ n, g (n + 1) = g n ⊔ w (n + 1) := fun _ => rfl
  have hg_mem : ∀ n, g n ∈ F := by
    intro n
    induction n with
    | zero => exact hw_mem 0
    | succ n ih =>
      rw [hg_succ]
      exact hF.sup_mem _ ih _ (hw_mem (n + 1))
  have hg_mono : Monotone g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hg_succ]
    exact le_sup_left
  have hg_le_u : ∀ n, ∀ y ∈ U, g n y ≤ familySup F y :=
    fun n y hy => le_familySup hF (hg_mem n) hy
  have hw_le_g : ∀ n, w n ≤ g n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n _ =>
      rw [hg_succ]
      exact le_sup_right
  have hg_approx : ∀ n k, k ≤ n →
      familySup F (e.symm (D k)) - 1 / (n + 1) < g n (e.symm (D k)) := by
    intro n k hk
    have h1 := hw_approx n k hk
    have h2 : w n (e.symm (D k)) ≤ g n (e.symm (D k)) := hw_le_g n (e.symm (D k))
    linarith
  exact ⟨g, hg_mem, hg_mono, hg_le_u, hg_approx⟩

open Classical in
/-- A coordinate ball around a point of `U`, with the coordinate of the point in the chart
target and the closed coordinate ball mapped into `U`. -/
private theorem exists_coordBall_data {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (r : ℝ), e ∈ maximalAtlas 𝓘(ℂ) 1 X ∧ x ∈ e.source ∧
      0 < r ∧ Metric.closedBall (e x) r ⊆ e.target ∧
      e.symm '' Metric.closedBall (e x) r ⊆ U ∧ e.symm (e x) = x := by
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  have htarget : ∀ᶠ z in 𝓝 (e x), z ∈ e.target := e.open_target.mem_nhds (e.map_source hxe)
  have hpre : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ U :=
    (e.tendsto_symm hxe).eventually (hU.mem_nhds hx)
  obtain ⟨R, hR, hprop⟩ := Metric.eventually_nhds_iff.mp (htarget.and hpre)
  refine ⟨e, R / 2, he, hxe, div_pos hR (by norm_num), ?_, ?_, e.left_inv hxe⟩
  · intro z hz
    have hz' := Metric.mem_closedBall.mp hz
    exact (hprop (by linarith)).1
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := Metric.mem_closedBall.mp hz
    exact (hprop (by linarith)).2

open Classical in
/-- The supremum of the harmonic liftings of a monotone sequence in a Perron family is harmonic on
the coordinate ball and dominates the Perron supremum. -/
private theorem exists_harmonicOnNhd_ballLift_iSup {F : Set (X → ℝ)} {U : Set X}
    (hF : IsPerronFamily F U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) {g : ℕ → X → ℝ}
    (hg_mem : ∀ n, g n ∈ F) (hg_mono : Monotone g) :
    ∃ H : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd H (Metric.ball c r) ∧
      (∀ z ∈ Metric.ball c r, H z ≤ familySup F (e.symm z)) ∧
      (∀ z ∈ Metric.ball c r, H z = ⨆ n, ballLift e c r (g n) (e.symm z)) := by
  have hbound : ∀ f ∈ F, ContinuousOn (f ∘ e.symm) (Metric.sphere c r) := by
    intro f hf
    refine (hF.continuous f hf).comp (e.symm.continuousOn.mono ?_) ?_
    · exact (Metric.sphere_subset_closedBall).trans hball
    · intro z hz
      exact hUball ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
  let Hfun : ℕ → ℂ → ℝ := fun n z => ballLift e c r (g n) (e.symm z)
  have hHfun_harm : ∀ n, InnerProductSpace.HarmonicOnNhd (Hfun n) (Metric.ball c r) := by
    intro n z hz
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
    have hsurf : HarmonicAt (ballLift e c r (g n)) (e.symm z) :=
      (harmonicOnNhd_def _ _).1 (ballLift_harmonicOn he (hbound (g n) (hg_mem n)) hball)
        (e.symm z) ⟨z, hz, rfl⟩
    exact (harmonicAt_symm_iff_of_mem_maximalAtlas he hzT).1 hsurf
  have hHfun_mono : ∀ z ∈ Metric.ball c r, Monotone fun n => Hfun n z := by
    intro z hz
    have hzU : e.symm z ∈ U := hUball ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
    refine monotone_nat_of_le_succ fun n => ?_
    exact ballLift_mono hball hUball (hF.continuous (g n) (hg_mem n))
      (hF.continuous (g (n + 1)) (hg_mem (n + 1))) (fun y _ => hg_mono (Nat.le_succ n) y)
      (e.symm z) hzU
  let y0 : X := e.symm c
  have hy0U : y0 ∈ U := hUball ⟨c, mem_closedBall_self hr.le, rfl⟩
  obtain ⟨V, hV, M, hM⟩ := hF.locallyBoundedAbove y0 hy0U
  have hbdd_range : BddAbove (range fun n => Hfun n c) := by
    refine ⟨M, forall_mem_range.mpr fun n => ?_⟩
    have hmemF : ballLift e c r (g n) ∈ F :=
      hF.lift_mem (g n) (hg_mem n) e c r he hr hball hUball
    simpa only [Hfun] using hM _ hmemF y0 (mem_of_mem_nhds hV)
  let H : ℂ → ℝ := fun z => ⨆ n, Hfun n z
  have hH : InnerProductSpace.HarmonicOnNhd H (Metric.ball c r) :=
    TauCeti.harmonicOnNhd_iSup_of_monotone isOpen_ball (convex_ball c r).isPreconnected
      hHfun_harm hHfun_mono (mem_ball_self hr) hbdd_range
  have hH_le_u : ∀ z ∈ Metric.ball c r, H z ≤ familySup F (e.symm z) := by
    intro z hz
    have hzU : e.symm z ∈ U := hUball ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
    refine ciSup_le fun n => ?_
    rw [familySup_def]
    obtain ⟨V', hV', M', hM'⟩ := hF.locallyBoundedAbove (e.symm z) hzU
    refine le_csSup ⟨M', by rintro _ ⟨f, hf, rfl⟩; exact hM' f hf _ (mem_of_mem_nhds hV')⟩
      (mem_image_of_mem (fun f : X → ℝ => f (e.symm z))
        (hF.lift_mem (g n) (hg_mem n) e c r he hr hball hUball))
  exact ⟨H, hH, hH_le_u, fun _ _ => rfl⟩

open Classical in
/-- On a dense sequence in a coordinate ball, the Perron supremum is below the supremum of the
harmonic liftings of a monotone approximating sequence. -/
private theorem familySup_le_iSup_ballLift_dense {F : Set (X → ℝ)} {U : Set X}
    (hU : IsOpen U) (hF : IsPerronFamily F U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) {g : ℕ → X → ℝ}
    (hg_mem : ∀ n, g n ∈ F) (D : ℕ → Metric.ball c r)
    (hg_approx : ∀ n k, k ≤ n → familySup F (e.symm (D k)) - 1 / (n + 1) < g n (e.symm (D k))) :
    ∀ k, familySup F (e.symm (D k)) ≤ ⨆ n, ballLift e c r (g n) (e.symm (D k)) := by
  intro k
  have hz : (D k : ℂ) ∈ Metric.ball c r := (D k).property
  have hzU : e.symm (D k) ∈ U := hUball ⟨D k, Metric.ball_subset_closedBall hz, rfl⟩
  have hfun_le : ∀ n, ballLift e c r (g n) (e.symm (D k)) ≤ familySup F (e.symm (D k)) :=
    fun n => le_familySup hF (hF.lift_mem (g n) (hg_mem n) e c r he hr hball hUball) hzU
  have hbdd : BddAbove (range fun n => ballLift e c r (g n) (e.symm (D k))) :=
    ⟨familySup F (e.symm (D k)), forall_mem_range.mpr hfun_le⟩
  by_contra hnot
  push Not at hnot
  have hε : 0 < (familySup F (e.symm (D k)) - ⨆ n, ballLift e c r (g n) (e.symm (D k))) / 2 :=
    half_pos (sub_pos.mpr hnot)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let n := max k N
  have hkn : k ≤ n := le_max_left _ _
  have hNn : N ≤ n := le_max_right _ _
  have hdiv : 1 / (n + 1 : ℝ) <
      (familySup F (e.symm (D k)) - ⨆ n, ballLift e c r (g n) (e.symm (D k))) / 2 := by
    refine lt_of_le_of_lt ?_ hN
    have hle : ((N : ℝ) + 1) ≤ ((n : ℝ) + 1) := by exact_mod_cast Nat.succ_le_succ hNn
    exact one_div_le_one_div_of_le (by positivity) hle
  have hgn := hg_approx n k hkn
  have hlift := le_ballLift he hU hball hUball (hF.subharmonic (g n) (hg_mem n))
    (e.symm (D k)) ⟨D k, hz, rfl⟩
  have hleH : ballLift e c r (g n) (e.symm (D k)) ≤
      ⨆ n, ballLift e c r (g n) (e.symm (D k)) := le_ciSup hbdd n
  nlinarith

open Classical in
/-- A harmonic function on the coordinate ball obtained as the supremum of the lifted monotone
approximating sequence; it dominates the Perron supremum and agrees with it on a dense sequence. -/
private theorem exists_harmonicOnNhd_ballLift {F : Set (X → ℝ)} {U : Set X}
    (hU : IsOpen U) (hF : IsPerronFamily F U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) {g : ℕ → X → ℝ}
    (hg_mem : ∀ n, g n ∈ F) (hg_mono : Monotone g)
    (D : ℕ → Metric.ball c r)
    (hg_approx : ∀ n k, k ≤ n → familySup F (e.symm (D k)) - 1 / (n + 1) < g n (e.symm (D k))) :
    ∃ H : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd H (Metric.ball c r) ∧
      (∀ z ∈ Metric.ball c r, H z ≤ familySup F (e.symm z)) ∧
      ∀ k, familySup F (e.symm (D k)) = H (D k) := by
  obtain ⟨H, hH, hH_le_u, hH_eq⟩ :=
    exists_harmonicOnNhd_ballLift_iSup hF he hr hball hUball hg_mem hg_mono
  refine ⟨H, hH, hH_le_u, fun k => le_antisymm ?_ (hH_le_u _ (D k).property)⟩
  rw [hH_eq (D k) (D k).property]
  exact familySup_le_iSup_ballLift_dense hU hF he hr hball hUball hg_mem D hg_approx k

omit [IsManifold 𝓘(ℂ) 1 X] in
open Classical in
/-- A harmonic function on a coordinate ball that dominates the Perron supremum and agrees with it
on a dense sequence dominates it everywhere in the ball. -/
private theorem familySup_le_of_harmonicOnNhd {F : Set (X → ℝ)} {U : Set X}
    (hF : IsPerronFamily F U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (hball : Metric.closedBall c r ⊆ e.target)
    (hUball : e.symm '' Metric.closedBall c r ⊆ U) {H : ℂ → ℝ}
    (hH : InnerProductSpace.HarmonicOnNhd H (Metric.ball c r))
    (D : ℕ → Metric.ball c r) (hD : DenseRange D)
    (heq : ∀ k, familySup F (e.symm (D k)) = H (D k)) :
    ∀ z ∈ Metric.ball c r, familySup F (e.symm z) ≤ H z := by
  intro z hz
  have hHcont : Continuous (fun w : Metric.ball c r => H (w : ℂ)) := hH.continuousOn.domRestrict
  have hcont : ∀ f ∈ F, Continuous (fun w : Metric.ball c r => f (e.symm (w : ℂ))) := by
    intro f hf
    have hcont_ball : ContinuousOn (fun w : ℂ => f (e.symm w)) (Metric.ball c r) := by
      refine (hF.continuous f hf).comp (e.symm.continuousOn.mono ?_) ?_
      · exact (Metric.ball_subset_closedBall).trans hball
      · intro w hw
        exact hUball ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
    exact hcont_ball.domRestrict
  have hpoint : ∀ f ∈ F, f (e.symm z) ≤ H z := by
    intro f hf
    let A : Set (Metric.ball c r) := {w | f (e.symm (w : ℂ)) ≤ H (w : ℂ)}
    have hA_closed : IsClosed A := isClosed_le (hcont f hf) hHcont
    have hA_dense : range D ⊆ A := by
      rintro _ ⟨k, rfl⟩
      have hkU : e.symm (D k) ∈ U :=
        hUball ⟨D k, Metric.ball_subset_closedBall (D k).property, rfl⟩
      obtain ⟨V', hV', M', hM'⟩ := hF.locallyBoundedAbove (e.symm (D k)) hkU
      have hle_u : f (e.symm (D k)) ≤ familySup F (e.symm (D k)) := by
        rw [familySup_def]
        exact le_csSup ⟨M', by rintro _ ⟨h, hh, rfl⟩; exact hM' h hh _ (mem_of_mem_nhds hV')⟩
          (mem_image_of_mem (fun h : X → ℝ => h (e.symm (D k))) hf)
      exact hle_u.trans (le_of_eq (heq k))
    have hA_univ : (Set.univ : Set (Metric.ball c r)) ⊆ A := by
      rw [← hD.closure_range]
      exact closure_minimal hA_dense hA_closed
    exact hA_univ (mem_univ ⟨z, hz⟩)
  rw [familySup_def]
  refine csSup_le (hF.nonempty.image _) ?_
  rintro a ⟨f, hf, rfl⟩
  exact hpoint f hf

/-- **Perron's theorem on a Riemann surface.** The pointwise supremum of a Perron family (a
nonempty locally bounded-above family of continuous subharmonic functions, closed under pointwise
maxima and harmonic replacement in coordinate balls) is harmonic. -/
theorem harmonicOnNhd_familySup_of_isPerronFamily {F : Set (X → ℝ)} {U : Set X}
    (hU : IsOpen U) (hF : IsPerronFamily F U) : HarmonicOnNhd (familySup F) U := by
  rw [harmonicOnNhd_def]
  intro x hx
  obtain ⟨e, r, he, _, hr, hball, hUball, hxe_symm⟩ := exists_coordBall_data hU hx
  have hne_ball : Nonempty (Metric.ball (e x) r) := ⟨⟨e x, mem_ball_self hr⟩⟩
  let D : ℕ → Metric.ball (e x) r := TopologicalSpace.denseSeq (Metric.ball (e x) r)
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq (Metric.ball (e x) r)
  obtain ⟨g, hg_mem, hg_mono, _, hg_approx⟩ :=
    exists_monotone_seq_approx hF D
  have hc_target : e x ∈ e.target := hball (mem_closedBall_self hr.le)
  obtain ⟨H, hH, hH_le_u, hH_eq_dense⟩ :=
    exists_harmonicOnNhd_ballLift hU hF he hr hball hUball hg_mem hg_mono D
      hg_approx
  have hH_eq : ∀ z ∈ Metric.ball (e x) r, familySup F (e.symm z) = H z := by
    intro z hz
    refine le_antisymm ?_ (hH_le_u z hz)
    exact familySup_le_of_harmonicOnNhd hF hball hUball hH D hD hH_eq_dense z hz
  -- `familySup F` agrees with the harmonic function `H ∘ e` on the open coordinate ball.
  let h : X → ℝ := H ∘ e
  have hB_open : IsOpen (coordBall e (e x) r) := isOpen_coordBall hball
  have hx_ball : x ∈ coordBall e (e x) r := ⟨e x, mem_ball_self hr, hxe_symm⟩
  have hh_harm : HarmonicAt h x := by
    rw [← hxe_symm, harmonicAt_symm_iff_of_mem_maximalAtlas he hc_target]
    have hEq : (H ∘ e) ∘ e.symm =ᶠ[𝓝 (e x)] H := by
      filter_upwards [e.open_target.mem_nhds hc_target] with w hw
      simp only [Function.comp_apply]
      rw [e.right_inv hw]
    exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (hH (e x) (mem_ball_self hr))
  have hEq_u : familySup F =ᶠ[𝓝 x] h := by
    filter_upwards [hB_open.mem_nhds hx_ball] with y hy
    obtain ⟨z, hz_ball, rfl⟩ := hy
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz_ball)
    change familySup F (e.symm z) = H (e (e.symm z))
    rw [e.right_inv hzT]
    exact hH_eq z hz_ball
  exact hh_harm.congr_of_eventuallyEq hEq_u

end TauCeti.RiemannSurface
