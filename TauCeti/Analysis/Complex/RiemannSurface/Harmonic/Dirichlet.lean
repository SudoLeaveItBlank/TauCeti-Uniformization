/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Perron
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Barrier

/-!
# The Dirichlet problem on relatively compact domains of a Riemann surface

This file instantiates the abstract Perron theorem of
`TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Perron` for the classical Dirichlet Perron
family on a relatively compact preconnected open subset `U` of a Riemann surface, and proves
boundary regularity of the Perron solution at barrier points. Barriers may be global on `U` or
only local on `U ∩ V` for a coordinate ball `V` around the boundary point.

## Main declarations

* `TauCeti.RiemannSurface.dirichletPerronFamily U g`: the family of functions continuous on
  `closure U`, subharmonic on `U`, and bounded above by the boundary data `g` on `frontier U`.
* `TauCeti.RiemannSurface.isPerronFamily_dirichletPerronFamily`: this family is a Perron family
  (`IsPerronFamily`) when `U` is open, preconnected, has compact closure and nonempty frontier,
  and `g` is bounded above and below on the frontier.
* `TauCeti.RiemannSurface.harmonicOnNhd_dirichletPerronSolution` and
  `TauCeti.RiemannSurface.dirichletPerronSolution_le`: the Perron solution is harmonic on `U` and
  bounded above on `closure U` by any upper bound of the boundary data.
* `TauCeti.RiemannSurface.le_dirichletPerronSolution`,
  `TauCeti.RiemannSurface.dirichletPerronSolution_le_of_harmonicOnNhd` and
  `TauCeti.RiemannSurface.dirichletPerronSolution_ge`: comparison principles for the Perron
  solution against subharmonic subsolutions, harmonic majorants and constant lower bounds.
* `TauCeti.RiemannSurface.dirichletPerronExtension`: the extension of the Perron solution by the
  boundary data `g` outside `U`; `harmonicOnNhd_dirichletPerronExtension` and
  `continuousOn_dirichletPerronExtension` show it is harmonic on `U` and continuous on
  `closure U` from local barriers.
* `TauCeti.RiemannSurface.dirichletPerronSolution_eq_of_harmonicOnNhd` and
  `TauCeti.RiemannSurface.dirichletPerronExtension_eq_of_harmonicOnNhd`: uniqueness of the
  harmonic solution on `U` and of the continuous extension on `closure U`.
* `TauCeti.RiemannSurface.dirichletPerronSolution_eventually_le_of_barrier`,
  `TauCeti.RiemannSurface.dirichletPerronSolution_eventually_ge_of_barrier` and
  `TauCeti.RiemannSurface.dirichletPerronSolution_tendsto_of_barrier`: boundary estimates and
  boundary regularity at a barrier point when `closure U` lies in a chart.
* `TauCeti.RiemannSurface.dirichletPerronSolution_eventually_le_of_chart_local_barrier`,
  `TauCeti.RiemannSurface.dirichletPerronSolution_eventually_ge_of_chart_local_barrier` and
  `TauCeti.RiemannSurface.dirichletPerronSolution_tendsto_of_chart_local_barrier`: the barrier is
  only assumed on `U ∩ e.symm '' ball (e p) r`, a coordinate-ball neighborhood of `p`.
* `TauCeti.RiemannSurface.dirichletPerronSolution_tendsto_of_local_barrier`: boundary regularity
  at a point with a local barrier (`IsLocalBarrierAt`).
* `TauCeti.RiemannSurface.dirichletPerronSolution_exists_continuousOn_closure_of_barriers` and
  `TauCeti.RiemannSurface.dirichletPerronSolution_exists_continuousOn_closure_of_local_barriers`:
  existence of a continuous extension to `closure U` attaining the boundary data when every
  frontier point admits a (global or local) barrier.
* `TauCeti.RiemannSurface.dirichletPerronSolution_coordBall_eventually_le` and
  `TauCeti.RiemannSurface.dirichletPerronSolution_coordBall_tendsto`: the coordinate-disc case.
-/

public section

open Filter IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The Perron family for boundary data `g` on a domain `U`: functions continuous on
`closure U`, subharmonic on `U`, and bounded above by `g` on `frontier U`. -/
def dirichletPerronFamily (U : Set X) (g : X → ℝ) : Set (X → ℝ) :=
  {v | ContinuousOn v (closure U) ∧ SubharmonicOn v U ∧ ∀ x ∈ frontier U, v x ≤ g x}

/-- On a relatively compact preconnected open set with nonempty frontier and bounded boundary
data, the Dirichlet Perron family is a Perron family. -/
theorem isPerronFamily_dirichletPerronFamily [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) :
    IsPerronFamily (dirichletPerronFamily U g) U := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact hv.1.mono subset_closure
  · intro v hv
    exact hv.2.1
  · obtain ⟨m, hm⟩ := hbelow
    exact ⟨Function.const X m, continuousOn_const, (harmonicOnNhd_const m).subharmonicOn,
      fun x hx => hm (mem_image_of_mem g hx)⟩
  · intro x hx
    obtain ⟨M, hM⟩ := habove
    refine ⟨U, hU.mem_nhds hx, M, fun v hv y hy => ?_⟩
    have hbound := hv.2.1.le_of_le_frontier hU hUc hK hne hv.1 (harmonicOnNhd_const M)
      continuousOn_const (fun z hz => (hv.2.2 z hz).trans (hM (mem_image_of_mem g hz)))
    exact hbound y (subset_closure hy)
  · intro f hf g hg
    exact ⟨hf.1.sup hg.1, SubharmonicOn.sup hf.2.1 hg.2.1,
      fun x hx => max_le (hf.2.2 x hx) (hg.2.2 x hx)⟩
  · intro v hv e c r he hr hball hUball
    refine ⟨ballLift_continuousOn_closure hU hr hball hUball hv.1,
      ballLift_subharmonicOn he hr hU hball hUball hv.2.1, ?_⟩
    intro x hx
    have hxK : x ∉ e.symm '' Metric.closedBall c r := fun h =>
      (hU.frontier_eq ▸ hx).2 (hUball h)
    have hxnot : x ∉ coordBall e c r := by
      intro hxmem
      simp only [coordBall, Set.mem_image] at hxmem
      obtain ⟨z, hz, rfl⟩ := hxmem
      exact hxK ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
    rw [ballLift_eq_of_notMem hxnot]
    exact hv.2.2 x hx

/-- The Perron solution for boundary data `g` on `U`. -/
noncomputable def dirichletPerronSolution (U : Set X) (g : X → ℝ) : X → ℝ :=
  familySup (dirichletPerronFamily U g)

open Classical in
/-- The candidate continuous extension of the Perron solution to `closure U`: it equals the Perron
solution on `U` and the boundary data `g` outside `U`. -/
noncomputable def dirichletPerronExtension (U : Set X) (g : X → ℝ) : X → ℝ :=
  fun x => if x ∈ U then dirichletPerronSolution U g x else g x

@[simp] theorem dirichletPerronExtension_of_mem {U : Set X} {g : X → ℝ} {x : X} (hx : x ∈ U) :
    dirichletPerronExtension U g x = dirichletPerronSolution U g x := by
  simp only [dirichletPerronExtension, ite_eq_left hx]

@[simp] theorem dirichletPerronExtension_of_notMem {U : Set X} {g : X → ℝ} {x : X}
    (hx : x ∉ U) :
    dirichletPerronExtension U g x = g x := by
  simp only [dirichletPerronExtension, ite_eq_right hx]

/-- The Perron solution is harmonic on `U`. -/
theorem harmonicOnNhd_dirichletPerronSolution [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) :
    HarmonicOnNhd (dirichletPerronSolution U g) U :=
  harmonicOnNhd_familySup_of_isPerronFamily hU
    (isPerronFamily_dirichletPerronFamily hU hUc hK hne hbelow habove)

/-- The Perron extension is harmonic on `U`. -/
theorem harmonicOnNhd_dirichletPerronExtension [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) :
    HarmonicOnNhd (dirichletPerronExtension U g) U := by
  rw [harmonicOnNhd_def]
  intro x hx
  have hsol : HarmonicAt (dirichletPerronSolution U g) x :=
    (harmonicOnNhd_def (dirichletPerronSolution U g) U).1
      (harmonicOnNhd_dirichletPerronSolution hU hUc hK hne hbelow habove) x hx
  refine hsol.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  exact dirichletPerronExtension_of_mem hy

private theorem dirichletPerronFamily_upper_bound {U : Set X} {g : X → ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) (habove : BddAbove (g '' frontier U)) :
    ∃ M, ∀ f ∈ dirichletPerronFamily U g, ∀ x ∈ closure U, f x ≤ M := by
  obtain ⟨M, hM_g⟩ := habove
  refine ⟨M, fun f hf x hx => ?_⟩
  have hbound := hf.2.1.le_of_le_frontier hU hUc hK hne hf.1
    (harmonicOnNhd_const M) continuousOn_const
    (fun z hz => (hf.2.2 z hz).trans (hM_g (mem_image_of_mem g hz)))
  exact hbound x hx

/-- **Subsolution comparison principle for the Perron solution.** Any subharmonic function
continuous on `closure U` and bounded by `g` on `frontier U` is bounded by the Perron solution on
`closure U`. -/
theorem le_dirichletPerronSolution {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g f : X → ℝ} (habove : BddAbove (g '' frontier U))
    (hf_cont : ContinuousOn f (closure U)) (hf_sub : SubharmonicOn f U)
    (hf_le : ∀ x ∈ frontier U, f x ≤ g x) :
    ∀ x ∈ closure U, f x ≤ dirichletPerronSolution U g x := by
  intro x hx
  have hmem : f ∈ dirichletPerronFamily U g := ⟨hf_cont, hf_sub, hf_le⟩
  obtain ⟨M, hM⟩ := dirichletPerronFamily_upper_bound hU hUc hK hne habove
  rw [dirichletPerronSolution, familySup_def]
  exact le_csSup ⟨M, by rintro _ ⟨v, hv, rfl⟩; exact hM v hv x hx⟩
    (mem_image_of_mem (fun v : X → ℝ => v x) hmem)

/-- **Harmonic majorant comparison principle for the Perron solution.** A harmonic function on
`U`, continuous on `closure U`, that dominates `g` on `frontier U` dominates the Perron solution
on `closure U`. -/
theorem dirichletPerronSolution_le_of_harmonicOnNhd {U : Set X} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g h : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (hh : HarmonicOnNhd h U) (hhc : ContinuousOn h (closure U))
    (hle : ∀ x ∈ frontier U, g x ≤ h x) :
    ∀ x ∈ closure U, dirichletPerronSolution U g x ≤ h x := by
  intro x hx
  rw [dirichletPerronSolution, familySup_def]
  refine csSup_le ?_ ?_
  · obtain ⟨m, hm⟩ := hbelow
    exact ⟨m, mem_image_of_mem (fun v : X → ℝ => v x)
      (show Function.const X m ∈ dirichletPerronFamily U g from
        ⟨continuousOn_const, (harmonicOnNhd_const m).subharmonicOn,
          fun z hz => hm (mem_image_of_mem g hz)⟩)⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hv.2.1.le_of_le_frontier hU hUc hK hne hv.1 hh hhc
      (fun z hz => (hv.2.2 z hz).trans (hle z hz)) x hx

/-- The Perron solution is bounded above on `closure U` by any upper bound of the boundary data
on the frontier. -/
theorem dirichletPerronSolution_le {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    {M : ℝ} (hM : ∀ x ∈ frontier U, g x ≤ M) :
    ∀ x ∈ closure U, dirichletPerronSolution U g x ≤ M := by
  exact dirichletPerronSolution_le_of_harmonicOnNhd hU hUc hK hne hbelow
    (harmonicOnNhd_const M) continuousOn_const hM

/-- **Lower bound for the Perron solution.** If `m ≤ g` on `frontier U`, then `m` bounds the
Perron solution from below on `closure U`. -/
theorem dirichletPerronSolution_ge {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ}
    (habove : BddAbove (g '' frontier U)) {m : ℝ} (hm : ∀ x ∈ frontier U, m ≤ g x) :
    ∀ x ∈ closure U, m ≤ dirichletPerronSolution U g x :=
  le_dirichletPerronSolution hU hUc hK hne habove continuousOn_const
    (harmonicOnNhd_const m).subharmonicOn hm

/-- **Uniqueness of the harmonic solution.** A function harmonic on `U`, continuous on `closure U`,
and equal to `g` on `frontier U` agrees with the Perron solution on `U`. -/
theorem dirichletPerronSolution_eq_of_harmonicOnNhd {U : Set X} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g u : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) (hu : HarmonicOnNhd u U)
    (huc : ContinuousOn u (closure U)) (hug : EqOn u g (frontier U)) :
    EqOn u (dirichletPerronSolution U g) U := by
  intro x hx
  refine le_antisymm (le_dirichletPerronSolution hU hUc hK hne habove huc hu.subharmonicOn
    (fun z hz => (hug hz).le) x (subset_closure hx)) ?_
  rw [dirichletPerronSolution, familySup_def]
  refine csSup_le ?_ ?_
  · obtain ⟨m, hm⟩ := hbelow
    exact ⟨m, mem_image_of_mem (fun v : X → ℝ => v x)
      (show Function.const X m ∈ dirichletPerronFamily U g from
        ⟨continuousOn_const, (harmonicOnNhd_const m).subharmonicOn,
          fun z hz => hm (mem_image_of_mem g hz)⟩)⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hv.2.1.le_of_le_frontier hU hUc hK hne hv.1 hu huc
      (fun z hz => by rw [hug hz]; exact hv.2.2 z hz) x (subset_closure hx)

/-- **Upper boundary estimate for the Perron solution from a barrier.** If `b` is a barrier at
`p ∈ frontier U`, `closure U` lies in the source of a chart `e`, and the boundary data `g` is
continuous at `p`, then the Perron solution approaches at most `g p` at `p` from inside `U`. -/
theorem dirichletPerronSolution_eventually_le_of_barrier [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hDsrc : closure U ⊆ e.source) {p : X}
    (hp : p ∈ frontier U) {b : X → ℝ} (hb : IsBarrierAt U p b)
    (hg : ContinuousWithinAt g (closure U) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[U] p, dirichletPerronSolution U g x ≤ g p + ε := by
  obtain ⟨M, hM_g⟩ := habove
  have hsub : ∀ v ∈ dirichletPerronFamily U g, SubharmonicOn v U := fun v hv => hv.2.1
  have hcont : ∀ v ∈ dirichletPerronFamily U g, ContinuousOn v (closure U) := fun v hv => hv.1
  have hM : ∀ v ∈ dirichletPerronFamily U g, ∀ x ∈ closure U, v x ≤ M := by
    intro v hv x hx
    have hbound := hv.2.1.le_of_le_frontier hU hUc hK hne hv.1
      (harmonicOnNhd_const M) continuousOn_const
      (fun z hz => (hv.2.2 z hz).trans (hM_g (mem_image_of_mem g hz)))
    exact hbound x hx
  have hle : ∀ v ∈ dirichletPerronFamily U g, ∀ x ∈ frontier U, v x ≤ g x :=
    fun v hv x hx => hv.2.2 x hx
  have hEv := hb.eventually_le_of_chart_forall he hU hDsrc hK hp hsub hcont hM hle
    (hg.mono frontier_subset_closure)
  obtain ⟨v0, hv0⟩ := hbelow
  have hFne : (dirichletPerronFamily U g).Nonempty := by
    refine ⟨Function.const X v0, ?_⟩
    exact ⟨continuousOn_const, (harmonicOnNhd_const v0).subharmonicOn,
      fun x hx => hv0 (mem_image_of_mem g hx)⟩
  intro ε hε
  filter_upwards [hEv ε hε] with x hx
  rw [dirichletPerronSolution, familySup_def]
  refine csSup_le (hFne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hx v hv


omit [ChartedSpace ℂ X] in
/-- Basic topological properties of the coordinate disc `e.symm '' ball 0 1` when
`closedBall 0 1 ⊆ e.target`. -/
private theorem coordBall_properties [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    (hball : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {q : ℂ} (hq : ‖q‖ = 1) :
    IsOpen (e.symm '' Metric.ball (0 : ℂ) 1) ∧
      IsPreconnected (e.symm '' Metric.ball (0 : ℂ) 1) ∧
      IsCompact (closure (e.symm '' Metric.ball (0 : ℂ) 1)) ∧
      closure (e.symm '' Metric.ball (0 : ℂ) 1) ⊆ e.source ∧
      e.symm q ∈ frontier (e.symm '' Metric.ball (0 : ℂ) 1) := by
  let U : Set X := e.symm '' Metric.ball (0 : ℂ) 1
  have hUopen : IsOpen U :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (Metric.ball_subset_closedBall.trans hball)
  have hclsub : closure U ⊆ e.symm '' Metric.closedBall (0 : ℂ) 1 := by
    have hKimg : IsCompact (e.symm '' Metric.closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (e.symm.continuousOn.mono hball)
    exact closure_minimal (image_mono Metric.ball_subset_closedBall) hKimg.isClosed
  have hclge : e.symm '' Metric.closedBall (0 : ℂ) 1 ⊆ closure U := by
    have hcont : ContinuousOn e.symm (closure (Metric.ball (0 : ℂ) 1)) := by
      rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
      exact e.symm.continuousOn.mono hball
    have h := hcont.image_closure (s := Metric.ball (0 : ℂ) 1)
    simpa only [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using h
  have hcl : closure U = e.symm '' Metric.closedBall (0 : ℂ) 1 :=
    Subset.antisymm hclsub hclge
  have hK : IsCompact (closure U) := by
    rw [hcl]
    exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (e.symm.continuousOn.mono hball)
  have hUc : IsPreconnected U :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image e.symm
      (e.symm.continuousOn.mono (Metric.ball_subset_closedBall.trans hball))
  have hqcl : q ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hq.le)
  have hpcl : e.symm q ∈ closure U := by
    rw [hcl]
    exact ⟨q, hqcl, rfl⟩
  have hpnotU : e.symm q ∉ U := by
    rintro ⟨w, hw, hwe⟩
    have hwT : w ∈ e.target := hball (Metric.ball_subset_closedBall hw)
    have hwq : w = q := by
      have : e (e.symm q) = q := e.right_inv (hball hqcl)
      rw [← hwe] at this
      rwa [e.right_inv hwT] at this
    have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [hwq, hq] at hw_norm
    norm_num at hw_norm
  have hpfront : e.symm q ∈ frontier U := by
    rw [hUopen.frontier_eq]
    exact ⟨hpcl, hpnotU⟩
  have hDsrc : closure U ⊆ e.source := by
    rw [hcl]
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hball hw)
  exact ⟨hUopen, hUc, hK, hDsrc, hpfront⟩

/-- **Coordinate-disc Dirichlet upper boundary estimate.** On the coordinate disc
`e.symm '' ball 0 1` (with `closedBall 0 1 ⊆ e.target`), the Perron solution at any boundary
point `e.symm q` with `‖q‖ = 1` is bounded above by `g (e.symm q) + ε` eventually. -/
theorem dirichletPerronSolution_coordBall_eventually_le [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hball : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {q : ℂ} (hq : ‖q‖ = 1) {g : X → ℝ}
    (hbelow : BddBelow (g '' frontier (e.symm '' Metric.ball (0 : ℂ) 1)))
    (habove : BddAbove (g '' frontier (e.symm '' Metric.ball (0 : ℂ) 1)))
    (hg : ContinuousAt g (e.symm q)) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[e.symm '' Metric.ball (0 : ℂ) 1] (e.symm q),
      dirichletPerronSolution (e.symm '' Metric.ball (0 : ℂ) 1) g x ≤ g (e.symm q) + ε := by
  obtain ⟨hUopen, hUc, hK, hDsrc, hpfront⟩ := coordBall_properties hball hq
  have hb := isBarrierAt_chart_ball_zero_one he hball hq
  exact dirichletPerronSolution_eventually_le_of_barrier hUopen hUc hK ⟨e.symm q, hpfront⟩
    hbelow habove he hDsrc hpfront hb hg.continuousWithinAt

private theorem mul_lt_half_of_lt {C b ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hb : b < ε / (2 * (C + 1))) : C * b < ε / 2 := by
  have h1 : C * b ≤ C * (ε / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hb.le hC
  have h2 : C * (ε / (2 * (C + 1))) < ε / 2 := by
    have hCpos : 0 < C + 1 := by linarith
    have hratio : C / (C + 1) < 1 := by
      rw [div_lt_one hCpos]
      linarith
    have heq : C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) := by
      field_simp [hCpos.ne']
    rw [heq]
    calc (C / (C + 1)) * (ε / 2) < 1 * (ε / 2) :=
          mul_lt_mul_of_pos_right hratio (half_pos hε)
      _ = ε / 2 := one_mul _
  linarith

private theorem IsBarrierAt.eventually_lt {U : Set X} {p : X} {b : X → ℝ}
    (hb : IsBarrierAt U p b) (hp : p ∈ frontier U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝[U] p, b x < η := by
  have hpcl : p ∈ closure U := frontier_subset_closure hp
  have hmem : Iio η ∈ 𝓝 (b p) := by
    rw [hb.eq_zero]
    exact Iio_mem_nhds hη
  have hcl : ∀ᶠ x in 𝓝[closure U] p, b x < η :=
    (hb.continuousOn p hpcl).tendsto.eventually hmem
  rw [eventually_nhdsWithin_iff] at hcl ⊢
  filter_upwards [hcl] with x hx hxU
  exact hx (subset_closure hxU)

omit [ChartedSpace ℂ X] in
private theorem exists_chart_radius_of_continuousAt {U : Set X} {g : X → ℝ}
    {e : OpenPartialHomeomorph X ℂ} {p : X} {ε : ℝ}
    (hDsrc : closure U ⊆ e.source) (hp : p ∈ frontier U)
    (hgap : ∀ᶠ x in 𝓝[closure U] p, g p - ε / 2 < g x) :
    ∃ r > 0, ∀ x ∈ closure U, dist (e x) (e p) < r → g p - ε / 2 < g x := by
  let Wg : Set X := {x | x ∈ closure U → g p - ε / 2 < g x}
  have hWg : Wg ∈ 𝓝 p := eventually_nhdsWithin_iff.mp hgap
  have hpcl : p ∈ closure U := frontier_subset_closure hp
  have hp_src : p ∈ e.source := hDsrc hpcl
  have hsymm_cont : ContinuousAt e.symm (e p) := e.symm.continuousAt (e.map_source hp_src)
  have hWg' : Wg ∈ 𝓝 (e.symm (e p)) := by rwa [e.left_inv hp_src]
  have hWpre : e.symm ⁻¹' Wg ∈ 𝓝 (e p) := hsymm_cont.preimage_mem_nhds hWg'
  obtain ⟨r, hr, hballW⟩ := Metric.mem_nhds_iff.mp hWpre
  refine ⟨r / 2, half_pos hr, fun x hxcl hxdist => ?_⟩
  have hxball : e x ∈ Metric.ball (e p) r :=
    Metric.ball_subset_ball (half_lt_self hr).le hxdist
  have hxW : e.symm (e x) ∈ Wg := hballW hxball
  have hxW' : x ∈ Wg := by simpa only [e.left_inv (hDsrc hxcl)] using hxW
  exact hxW' hxcl

private theorem barrier_subsolution_le_frontier {U : Set X} {g b : X → ℝ}
    {e : OpenPartialHomeomorph X ℂ} {p : X} {ε r δ C m : ℝ}
    (hb : IsBarrierAt U p b)
    (hδ : ∀ x ∈ closure U, r ≤ dist (e x) (e p) → δ ≤ b x)
    (hm : ∀ x ∈ frontier U, m ≤ g x) (hC_nonneg : 0 ≤ C)
    (hCδ : g p - ε / 2 - m ≤ C * δ)
    (hgap : ∀ x ∈ frontier U, dist (e x) (e p) < r → g p - ε / 2 < g x) :
    ∀ x ∈ frontier U, g p - ε / 2 - C * b x ≤ g x := by
  intro x hx
  have hxcl : x ∈ closure U := frontier_subset_closure hx
  by_cases hxlt : dist (e x) (e p) < r
  · have hgx := hgap x hx hxlt
    have hb0 : 0 ≤ b x := by
      by_cases hxp : x = p
      · rw [hxp, hb.eq_zero]
      · exact le_of_lt (hb.pos x hxcl hxp)
    have hCb0 : 0 ≤ C * b x := mul_nonneg hC_nonneg hb0
    linarith
  · have hxge : r ≤ dist (e x) (e p) := le_of_not_gt hxlt
    have hbδ := hδ x hxcl hxge
    have hgx := hm x hx
    have hCb := mul_le_mul_of_nonneg_left hbδ hC_nonneg
    linarith

private theorem exists_barrier_subsolution {U : Set X} {g b : X → ℝ}
    (hK : IsCompact (closure U)) (hbelow : BddBelow (g '' frontier U))
    {e : OpenPartialHomeomorph X ℂ} (hDsrc : closure U ⊆ e.source) {p : X}
    (hp : p ∈ frontier U) (hb : IsBarrierAt U p b) (hg : ContinuousWithinAt g (closure U) p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (v : X → ℝ), 0 ≤ C ∧ v ∈ dirichletPerronFamily U g ∧
      ∀ x ∈ U, b x < ε / (2 * (C + 1)) → g p - ε ≤ v x := by
  have hgap_ev : ∀ᶠ x in 𝓝[closure U] p, g p - ε / 2 < g x :=
    hg.tendsto.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨r, hr_pos, hr_gap⟩ := exists_chart_radius_of_continuousAt hDsrc hp hgap_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := hb.exists_pos_le_of_chart_dist_ge hK hDsrc hr_pos
  obtain ⟨m, hm⟩ := hbelow
  let C : ℝ := max 0 ((g p - ε / 2 - m) / δ)
  have hC_nonneg : 0 ≤ C := le_max_left _ _
  have hCδ : g p - ε / 2 - m ≤ C * δ := by
    rcases le_total (g p - ε / 2 - m) 0 with hMle | _
    · nlinarith [hC_nonneg, hδ_pos]
    · have hdiv : (g p - ε / 2 - m) / δ ≤ C := le_max_right _ _
      have h := mul_le_mul_of_nonneg_right hdiv hδ_pos.le
      rwa [div_mul_cancel₀ _ hδ_pos.ne'] at h
  let v : X → ℝ := fun x => g p - ε / 2 - C * b x
  have hgap : ∀ x ∈ frontier U, dist (e x) (e p) < r → g p - ε / 2 < g x :=
    fun x hx hd => hr_gap x (frontier_subset_closure hx) hd
  have hv_le_g : ∀ x ∈ frontier U, v x ≤ g x :=
    barrier_subsolution_le_frontier hb hδ (fun x hx => hm (mem_image_of_mem g hx))
      hC_nonneg hCδ hgap
  have hv_harm : HarmonicOnNhd v U := by
    have h : (fun _ : X => g p - ε / 2) + (-C) • b = v := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
      ring
    rw [← h]
    exact (harmonicOnNhd_const (g p - ε / 2)).add (hb.harmonic.const_smul (c := -C))
  have hv_cont : ContinuousOn v (closure U) :=
    continuousOn_const.sub (continuousOn_const.mul hb.continuousOn)
  refine ⟨C, v, hC_nonneg, ⟨hv_cont, hv_harm.subharmonicOn, hv_le_g⟩, fun x _ hb_lt => ?_⟩
  have hCb_lt : C * b x < ε / 2 := mul_lt_half_of_lt hC_nonneg hε hb_lt
  simp only [v]
  linarith

private theorem tendsto_dirichletPerronSolution_of_eventually_bounds {U : Set X} {p : X}
    {g : X → ℝ}
    (hle : ∀ ε > 0, ∀ᶠ x in 𝓝[U] p, dirichletPerronSolution U g x ≤ g p + ε / 2)
    (hge : ∀ ε > 0, ∀ᶠ x in 𝓝[U] p, g p - ε / 2 ≤ dirichletPerronSolution U g x) :
    Tendsto (dirichletPerronSolution U g) (𝓝[U] p) (𝓝 (g p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hle ε hε, hge ε hε] with x hx1 hx2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lower boundary estimate for the Perron solution from a barrier.** At a barrier point
`p ∈ frontier U` where `g` is continuous, the Perron solution eventually satisfies
`g p - ε ≤ dirichletPerronSolution U g`. -/
theorem dirichletPerronSolution_eventually_ge_of_barrier
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) {e : OpenPartialHomeomorph X ℂ}
    (hDsrc : closure U ⊆ e.source) {p : X}
    (hp : p ∈ frontier U) {b : X → ℝ} (hb : IsBarrierAt U p b)
    (hg : ContinuousWithinAt g (closure U) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[U] p, g p - ε ≤ dirichletPerronSolution U g x := by
  intro ε hε
  obtain ⟨C, v, hC_nonneg, hv_mem, hv_bound⟩ :=
    exists_barrier_subsolution hK hbelow hDsrc hp hb hg hε
  obtain ⟨M, hM⟩ := dirichletPerronFamily_upper_bound hU hUc hK hne habove
  have hb_small : ∀ᶠ x in 𝓝[U] p, b x < ε / (2 * (C + 1)) :=
    hb.eventually_lt hp (by positivity)
  filter_upwards [self_mem_nhdsWithin, hb_small] with x hxU hb_lt
  have hv_ge : g p - ε ≤ v x := hv_bound x hxU hb_lt
  have hv_le_u : v x ≤ dirichletPerronSolution U g x := by
    rw [dirichletPerronSolution, familySup_def]
    refine le_csSup ⟨M, by
      rintro _ ⟨f, hf, rfl⟩
      exact hM f hf x (subset_closure hxU)⟩
      (mem_image_of_mem (fun f : X → ℝ => f x) hv_mem)
  linarith

/-- **Boundary regularity of the Perron solution on a coordinate disc.** If `g` is continuous at
`e.symm q` (`‖q‖ = 1`) and bounded on the frontier, then the Perron solution on
`e.symm '' ball 0 1` tends to `g (e.symm q)` at `e.symm q` from inside the coordinate disc. -/
theorem dirichletPerronSolution_coordBall_tendsto [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hball : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {q : ℂ} (hq : ‖q‖ = 1) {g : X → ℝ}
    (hbelow : BddBelow (g '' frontier (e.symm '' Metric.ball (0 : ℂ) 1)))
    (habove : BddAbove (g '' frontier (e.symm '' Metric.ball (0 : ℂ) 1)))
    (hg : ContinuousAt g (e.symm q)) :
    Tendsto (dirichletPerronSolution (e.symm '' Metric.ball (0 : ℂ) 1) g)
      (𝓝[e.symm '' Metric.ball (0 : ℂ) 1] (e.symm q)) (𝓝 (g (e.symm q))) := by
  obtain ⟨hUopen, hUc, hK, hDsrc, hpfront⟩ := coordBall_properties hball hq
  have hbar := isBarrierAt_chart_ball_zero_one he hball hq
  exact tendsto_dirichletPerronSolution_of_eventually_bounds
    (fun ε hε => dirichletPerronSolution_coordBall_eventually_le he hball hq hbelow habove hg
      (ε / 2) (half_pos hε))
    (fun ε hε => dirichletPerronSolution_eventually_ge_of_barrier hUopen hUc hK
      ⟨e.symm q, hpfront⟩ hbelow habove hDsrc hpfront hbar hg.continuousWithinAt (ε / 2)
      (half_pos hε))

/-- **Boundary regularity at a barrier point on a general domain.** If `U` has compact closure
contained in a chart, `p ∈ frontier U` is a barrier point, and `g` is continuous at `p`, then
the Perron solution `dirichletPerronSolution U g` tends to `g p` at `p` from inside `U`. -/
theorem dirichletPerronSolution_tendsto_of_barrier [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hDsrc : closure U ⊆ e.source) {p : X}
    (hp : p ∈ frontier U) {b : X → ℝ} (hb : IsBarrierAt U p b)
    (hg : ContinuousWithinAt g (closure U) p) :
    Tendsto (dirichletPerronSolution U g) (𝓝[U] p) (𝓝 (g p)) := by
  exact tendsto_dirichletPerronSolution_of_eventually_bounds
    (fun ε hε => dirichletPerronSolution_eventually_le_of_barrier hU hUc hK hne hbelow habove
      he hDsrc hp hb hg (ε / 2) (half_pos hε))
    (fun ε hε => dirichletPerronSolution_eventually_ge_of_barrier hU hUc hK hne hbelow habove
      hDsrc hp hb hg (ε / 2) (half_pos hε))

private theorem continuousOn_dirichletPerronExtension_of_tendsto [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U))
    (htend : ∀ p ∈ frontier U, Tendsto (dirichletPerronSolution U g) (𝓝[U] p) (𝓝 (g p)))
    (hg : ContinuousOn g (closure U)) :
    ContinuousOn (dirichletPerronExtension U g) (closure U) := by
  have hharm : HarmonicOnNhd (dirichletPerronSolution U g) U :=
    harmonicOnNhd_dirichletPerronSolution hU hUc hK hne hbelow habove
  have hu_cont : ContinuousOn (dirichletPerronSolution U g) U :=
    hharm.subharmonicOn.continuousOn
  intro p hpcl
  by_cases hpU : p ∈ U
  · have hu_at : ContinuousAt (dirichletPerronSolution U g) p :=
      hu_cont.continuousAt (hU.mem_nhds hpU)
    have heq : dirichletPerronExtension U g =ᶠ[𝓝[closure U] p]
        dirichletPerronSolution U g := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hpU)] with x hx
      simp only [dirichletPerronExtension, ite_eq_left hx]
    exact (hu_at.continuousWithinAt).congr_of_eventuallyEq_of_mem heq hpcl
  · have hpfront : p ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hpcl, hpU⟩
    have hg_at : ContinuousWithinAt g (closure U) p := hg p hpcl
    have htend' : Tendsto (dirichletPerronExtension U g) (𝓝[closure U] p) (𝓝 (g p)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hUev : ∀ᶠ x in 𝓝 p, x ∈ U →
          dist (dirichletPerronSolution U g x) (g p) < ε :=
        eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (htend p hpfront) ε hε)
      have hg_ev : ∀ᶠ x in 𝓝 p, x ∈ closure U → dist (g x) (g p) < ε :=
        eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hg_at.tendsto ε hε)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hUev, hg_ev] with x hUx hgx hxcl
      by_cases hxU : x ∈ U
      · simp only [dirichletPerronExtension, ite_eq_left hxU]
        exact hUx hxU
      · simp only [dirichletPerronExtension, ite_eq_right hxU]
        exact hgx hxcl
    have hgp : dirichletPerronExtension U g p = g p := by
      simp only [dirichletPerronExtension, ite_eq_right hpU]
    simpa only [ContinuousWithinAt, hgp] using htend'

/-- **Dirichlet existence on a relatively compact domain with barriers.** Let `U` be open,
preconnected, with compact closure in a chart and nonempty frontier. If every frontier point has
a barrier on `U` and `g` is continuous at every frontier point, then there is a continuous
extension `uext` to `closure U` that equals `g` on `frontier U`, equals the Perron solution on
`U`, and the Perron solution is harmonic on `U`. -/
theorem dirichletPerronSolution_exists_continuousOn_closure_of_barriers [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hK : IsCompact (closure U)) (hne : (frontier U).Nonempty) {g : X → ℝ}
    (hbelow : BddBelow (g '' frontier U)) (habove : BddAbove (g '' frontier U))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hDsrc : closure U ⊆ e.source)
    (hbar : ∀ p ∈ frontier U, ∃ b : X → ℝ, IsBarrierAt U p b)
    (hg : ContinuousOn g (closure U)) :
    ∃ uext : X → ℝ, ContinuousOn uext (closure U) ∧
      EqOn uext (dirichletPerronSolution U g) U ∧ EqOn uext g (frontier U) ∧
      HarmonicOnNhd (dirichletPerronSolution U g) U := by
  have htend : ∀ p ∈ frontier U, Tendsto (dirichletPerronSolution U g) (𝓝[U] p) (𝓝 (g p)) := by
    intro p hp
    obtain ⟨b, hb⟩ := hbar p hp
    exact dirichletPerronSolution_tendsto_of_barrier hU hUc hK hne hbelow habove he hDsrc hp hb
      (hg p (frontier_subset_closure hp))
  refine ⟨dirichletPerronExtension U g,
    continuousOn_dirichletPerronExtension_of_tendsto hU hUc hK hne hbelow habove htend hg,
    ?_, ?_, harmonicOnNhd_dirichletPerronSolution hU hUc hK hne hbelow habove⟩
  · intro x hxU
    simp only [dirichletPerronExtension, ite_eq_left hxU]
  · intro x hx
    have hxU : x ∉ U := (hU.frontier_eq ▸ hx).2
    simp only [dirichletPerronExtension, ite_eq_right hxU]

/-- **Local upper barrier criterion for the Perron solution.** If `p ∈ frontier U` has a local
barrier on a subdomain `D ⊆ U` that is a neighborhood of `p` relative to `U` (with `D` open,
compact closure in a chart), and `gD` is continuous at `p` from `frontier D` and bounds every
Perron-family member on `frontier D`, with `gD p = g p`, then the Perron solution is bounded
above by `g p + ε` near `p` in `U`. -/
theorem dirichletPerronSolution_eventually_le_of_local_barrier [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) {D : Set X} (hDsub : D ⊆ U) (hDopen : IsOpen D)
    (hKloc : IsCompact (closure D)) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hDsrc : closure D ⊆ e.source) {p : X}
    (hpD : p ∈ frontier D) {b : X → ℝ} (hbar : IsBarrierAt D p b)
    (hDnh : ∀ᶠ x in 𝓝[U] p, x ∈ D) {gD : X → ℝ}
    (hgD : ContinuousWithinAt gD (frontier D) p) (hgDp : gD p = g p)
    (hleD : ∀ v ∈ dirichletPerronFamily U g, ∀ x ∈ frontier D, v x ≤ gD x) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[U] p, dirichletPerronSolution U g x ≤ g p + ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := dirichletPerronFamily_upper_bound hU hUc hK hne habove
  have hDclsub : closure D ⊆ closure U := closure_mono hDsub
  have hsub : ∀ v ∈ dirichletPerronFamily U g, SubharmonicOn v D :=
    fun v hv => (hv.2.1).mono hDsub
  have hcont : ∀ v ∈ dirichletPerronFamily U g, ContinuousOn v (closure D) :=
    fun v hv => hv.1.mono hDclsub
  have hMD : ∀ v ∈ dirichletPerronFamily U g, ∀ x ∈ closure D, v x ≤ M :=
    fun v hv x hx => hM v hv x (hDclsub hx)
  have hEv := hbar.eventually_le_of_chart_forall he hDopen hDsrc hKloc hpD hsub hcont hMD hleD hgD
  obtain ⟨v0, hv0⟩ := hbelow
  have hFne : (dirichletPerronFamily U g).Nonempty := by
    refine ⟨Function.const X v0, ?_⟩
    exact ⟨continuousOn_const, (harmonicOnNhd_const v0).subharmonicOn,
      fun x hx => hv0 (mem_image_of_mem g hx)⟩
  have hDnh' : ∀ᶠ x in 𝓝 p, x ∈ U → x ∈ D := eventually_nhdsWithin_iff.mp hDnh
  have hEv' : ∀ᶠ x in 𝓝 p, x ∈ D → ∀ v ∈ dirichletPerronFamily U g, v x ≤ g p + ε := by
    filter_upwards [eventually_nhdsWithin_iff.mp (hEv ε hε)] with x hx hxD
    intro v hv
    have h := hx hxD v hv
    rwa [hgDp] at h
  have hEvU : ∀ᶠ x in 𝓝[U] p, ∀ v ∈ dirichletPerronFamily U g, v x ≤ g p + ε := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hEv', hDnh'] with x hx hxD hxU
    exact hx (hxD hxU)
  filter_upwards [hEvU] with x hx
  rw [dirichletPerronSolution, familySup_def]
  refine csSup_le (hFne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hx v hv
/-- **Chart-local barrier criterion for the Perron solution.** The barrier is only assumed on
the intersection `D = U ∩ V` of `U` with a coordinate ball `V` around `p` (inside a chart `e`),
rather than on all of `U`. -/
theorem dirichletPerronSolution_eventually_le_of_chart_local_barrier [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {p : X} (hp_src : p ∈ e.source)
    (hp : p ∈ frontier U) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hbar : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hg : ContinuousWithinAt g (closure U) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[U] p, dirichletPerronSolution U g x ≤ g p + ε := by
  classical
  let V : Set X := e.symm '' Metric.ball (e p) r
  let D : Set X := U ∩ V
  have hVopen : IsOpen V :=
    e.isOpen_image_symm_of_subset_target isOpen_ball (Metric.ball_subset_closedBall.trans hball)
  have hpV : p ∈ V := ⟨e p, Metric.mem_ball_self hr, e.left_inv hp_src⟩
  have hV : V ∈ 𝓝 p := hVopen.mem_nhds hpV
  have hDopen : IsOpen D := hU.inter hVopen
  have hDsub : D ⊆ U := inter_subset_left
  have hKloc : IsCompact (closure D) :=
    hK.of_isClosed_subset isClosed_closure (closure_mono hDsub)
  have hKimg : IsCompact (e.symm '' Metric.closedBall (e p) r) :=
    (isCompact_closedBall (e p) r).image_of_continuousOn (e.symm.continuousOn.mono hball)
  have hclV : closure V ⊆ e.symm '' Metric.closedBall (e p) r :=
    closure_minimal (image_mono Metric.ball_subset_closedBall) hKimg.isClosed
  have hDsrc : closure D ⊆ e.source := by
    refine (closure_mono inter_subset_right).trans (hclV.trans ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (hball hw)
  have hpD : p ∈ frontier D := by
    have hpclU : p ∈ closure U := frontier_subset_closure hp
    have hpU : p ∉ U := (hU.frontier_eq ▸ hp).2
    refine ⟨?_, fun hpi => hpU (interior_subset hpi).1⟩
    refine mem_closure_iff_nhds.mpr fun W hW => ?_
    have hWV : W ∩ V ∈ 𝓝 p := Filter.inter_mem hW hV
    obtain ⟨x, hxWV, hxU⟩ := mem_closure_iff_nhds.mp hpclU _ hWV
    exact ⟨x, hxWV.1, hxU, hxWV.2⟩
  have hDnh : ∀ᶠ x in 𝓝[U] p, x ∈ D := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hV] with x hxV hxU
    exact ⟨hxU, hxV⟩
  obtain ⟨M, hM⟩ := dirichletPerronFamily_upper_bound hU hUc hK hne habove
  let gD : X → ℝ := fun x => if x ∈ V then g x else M
  have hgDp : gD p = g p := by
    simp only [gD, ite_eq_left hpV]
  have hgCWA : ContinuousWithinAt g (frontier D) p :=
    hg.mono fun x hx => (closure_mono hDsub) (frontier_subset_closure hx)
  have hVev : ∀ᶠ x in 𝓝[frontier D] p, x ∈ V := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hV] with x hx _
    exact hx
  have heqgD : gD =ᶠ[𝓝[frontier D] p] g := by
    filter_upwards [hVev] with x hxV
    simp only [gD, ite_eq_left hxV]
  have hgD : ContinuousWithinAt gD (frontier D) p :=
    hgCWA.congr_of_eventuallyEq_of_mem heqgD hpD
  have hleD : ∀ v ∈ dirichletPerronFamily U g, ∀ x ∈ frontier D, v x ≤ gD x := by
    intro v hv x hx
    have hxcl : x ∈ closure U :=
      (closure_mono hDsub) (frontier_subset_closure hx)
    by_cases hxV : x ∈ V
    · have hxnotU : x ∉ U := by
        intro hxU
        have hxint : x ∈ interior D :=
          mem_interior_iff_mem_nhds.mpr (hDopen.mem_nhds ⟨hxU, hxV⟩)
        exact (Set.disjoint_left.mp disjoint_interior_frontier hxint) hx
      have hxfrontU : x ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hxcl, hxnotU⟩
      have hvle : v x ≤ g x := hv.2.2 x hxfrontU
      simpa only [gD, ite_eq_left hxV] using hvle
    · have hMx : v x ≤ M := hM v hv x hxcl
      simpa only [gD, ite_eq_right hxV] using hMx
  exact dirichletPerronSolution_eventually_le_of_local_barrier hU hUc hK hne hbelow habove
    hDsub hDopen hKloc he hDsrc hpD hbar hDnh hgD hgDp hleD

/-! ### Chart-local lower boundary estimate -/

open Classical in
/-- The patched local subsolution used for the chart-local lower boundary estimate: it equals
`max (c - C * b) m` on the coordinate ball `V` and the constant `m` outside. -/
private noncomputable def chartPatch (V : Set X) (c m C : ℝ) (b : X → ℝ) : X → ℝ :=
  fun x => if x ∈ V then max (c - C * b x) m else m

omit [ChartedSpace ℂ X] in
private theorem isOpen_chartBall {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (hball : Metric.closedBall c r ⊆ e.target) :
    IsOpen (e.symm '' Metric.ball c r) :=
  e.isOpen_image_symm_of_subset_target isOpen_ball (Metric.ball_subset_closedBall.trans hball)

omit [ChartedSpace ℂ X] in
private theorem closure_chartBall_subset [T2Space X] {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r : ℝ} (hball : Metric.closedBall c r ⊆ e.target) :
    closure (e.symm '' Metric.ball c r) ⊆ e.symm '' Metric.closedBall c r := by
  have hKimg : IsCompact (e.symm '' Metric.closedBall c r) :=
    (isCompact_closedBall c r).image_of_continuousOn (e.symm.continuousOn.mono hball)
  exact closure_minimal (image_mono Metric.ball_subset_closedBall) hKimg.isClosed

omit [ChartedSpace ℂ X] in
private theorem closure_inter_chartBall_subset_closure {U : Set X}
    {e : OpenPartialHomeomorph X ℂ} {p : X} {r : ℝ}
    (hVopen : IsOpen (e.symm '' Metric.ball (e p) r)) :
    closure U ∩ e.symm '' Metric.ball (e p) r ⊆
      closure (U ∩ e.symm '' Metric.ball (e p) r) := by
  rintro x ⟨hxcl, hxV⟩
  refine mem_closure_iff_nhds.mpr fun W hW => ?_
  have hWV : W ∩ e.symm '' Metric.ball (e p) r ∈ 𝓝 x :=
    Filter.inter_mem hW (hVopen.mem_nhds hxV)
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff_nhds.mp hxcl _ hWV
  exact ⟨y, hyW.1, hyU, hyW.2⟩

omit [ChartedSpace ℂ X] in
private theorem closure_inter_chartBall_subset_source [T2Space X] {U : Set X}
    {e : OpenPartialHomeomorph X ℂ} {p : X} {r : ℝ}
    (hball : Metric.closedBall (e p) r ⊆ e.target) :
    closure (U ∩ e.symm '' Metric.ball (e p) r) ⊆ e.source := by
  refine (closure_mono inter_subset_right).trans ((closure_chartBall_subset hball).trans ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact e.map_target (hball hw)

omit [ChartedSpace ℂ X] in
private theorem frontier_inter_chartBall {U : Set X} {e : OpenPartialHomeomorph X ℂ} {p : X}
    {r : ℝ} (hU : IsOpen U) (hVopen : IsOpen (e.symm '' Metric.ball (e p) r))
    (hp : p ∈ frontier U) (hpV : p ∈ e.symm '' Metric.ball (e p) r) :
    p ∈ frontier (U ∩ e.symm '' Metric.ball (e p) r) := by
  have hpclU : p ∈ closure U := frontier_subset_closure hp
  have hpU : p ∉ U := (hU.frontier_eq ▸ hp).2
  refine ⟨?_, fun hpi => hpU (interior_subset hpi).1⟩
  refine mem_closure_iff_nhds.mpr fun W hW => ?_
  have hWV : W ∩ e.symm '' Metric.ball (e p) r ∈ 𝓝 p :=
    Filter.inter_mem hW (hVopen.mem_nhds hpV)
  obtain ⟨x, hxWV, hxU⟩ := mem_closure_iff_nhds.mp hpclU _ hWV
  exact ⟨x, hxWV.1, hxU, hxWV.2⟩

omit [ChartedSpace ℂ X] in
private theorem eventually_mem_inter_chartBall {U : Set X} {e : OpenPartialHomeomorph X ℂ}
    {p : X} {r : ℝ} (hVopen : IsOpen (e.symm '' Metric.ball (e p) r))
    (hpV : p ∈ e.symm '' Metric.ball (e p) r) :
    ∀ᶠ x in 𝓝[U] p, x ∈ U ∩ e.symm '' Metric.ball (e p) r := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hVopen.mem_nhds hpV] with x hxV hxU
  exact ⟨hxU, hxV⟩

private theorem IsBarrierAt.continuousWithinAt_of_mem_chartBall {U : Set X}
    {e : OpenPartialHomeomorph X ℂ} {p : X} {r : ℝ}
    (hVopen : IsOpen (e.symm '' Metric.ball (e p) r)) {b : X → ℝ}
    (hb : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b) {x : X}
    (hxU : x ∈ closure U) (hxV : x ∈ e.symm '' Metric.ball (e p) r) :
    ContinuousWithinAt b (closure U) x := by
  have hclsub : closure U ∩ e.symm '' Metric.ball (e p) r ⊆
      closure (U ∩ e.symm '' Metric.ball (e p) r) :=
    closure_inter_chartBall_subset_closure hVopen
  have hxclD : x ∈ closure (U ∩ e.symm '' Metric.ball (e p) r) := hclsub ⟨hxU, hxV⟩
  have hDmem : closure (U ∩ e.symm '' Metric.ball (e p) r) ∈ 𝓝[closure U] x := by
    have hmem : e.symm '' Metric.ball (e p) r ∈ 𝓝[closure U] x :=
      nhdsWithin_le_nhds (hVopen.mem_nhds hxV)
    refine Filter.mem_of_superset (Filter.inter_mem hmem self_mem_nhdsWithin) ?_
    rintro y ⟨hyV, hyU⟩
    exact hclsub ⟨hyU, hyV⟩
  exact (hb.continuousOn x hxclD).mono_of_mem_nhdsWithin hDmem

private theorem IsBarrierAt.eventually_half_le {D : Set X} {p : X} {b : X → ℝ}
    (hb : IsBarrierAt D p b) {x : X} (hx : x ∈ closure D) {δ : ℝ} (hδ : 0 < δ)
    (hbx : δ ≤ b x) :
    ∀ᶠ y in 𝓝 x, y ∈ closure D → δ / 2 ≤ b y := by
  have hcont : ContinuousWithinAt b (closure D) x := hb.continuousOn x hx
  have hmem : Set.Ici (δ / 2) ∈ 𝓝 (b x) := Ici_mem_nhds (by linarith)
  exact eventually_nhdsWithin_iff.mp (hcont.tendsto.eventually hmem)

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
private theorem exists_nonneg_mul_ge {L δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ L ≤ C * δ := by
  rcases lt_or_ge L 0 with hL | hL
  · exact ⟨0, le_rfl, by nlinarith⟩
  · refine ⟨L / δ, div_nonneg hL hδ.le, ?_⟩
    rw [div_mul_cancel₀ _ hδ.ne']

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
private theorem exists_nonneg_mul_ge_pair {L δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ L ≤ C * δ₁ ∧ L ≤ C * δ₂ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_nonneg_mul_ge (L := L) hδ₁
  obtain ⟨C₂, hC₂, h₂⟩ := exists_nonneg_mul_ge (L := L) hδ₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_, ?_⟩
  · exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hδ₁.le)
  · exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hδ₂.le)

omit [ChartedSpace ℂ X] in
private theorem exists_chart_ball_of_continuousWithinAt {U : Set X} {g : X → ℝ}
    {e : OpenPartialHomeomorph X ℂ} {p : X} {ε R : ℝ} (hp_src : p ∈ e.source) (hR : 0 < R)
    (hgap : ∀ᶠ x in 𝓝[closure U] p, g p - ε / 2 < g x) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ R ∧
      ∀ x ∈ closure U, x ∈ e.symm '' Metric.ball (e p) ρ → g p - ε / 2 < g x := by
  let Wg : Set X := {x | x ∈ closure U → g p - ε / 2 < g x}
  have hWg : Wg ∈ 𝓝 p := eventually_nhdsWithin_iff.mp hgap
  have hWg' : Wg ∈ 𝓝 (e.symm (e p)) := by rwa [e.left_inv hp_src]
  have hpre : e.symm ⁻¹' Wg ∈ 𝓝 (e p) :=
    (e.symm.continuousAt (e.map_source hp_src)).preimage_mem_nhds hWg'
  have htar : e.target ∈ 𝓝 (e p) := e.open_target.mem_nhds (e.map_source hp_src)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre htar)
  let ρ : ℝ := min (R / 2) (r / 2)
  have hρpos : 0 < ρ := lt_min (half_pos hR) (half_pos hr)
  have hρR : ρ ≤ R := (min_le_left _ _).trans (by linarith)
  have hρr : ρ < r := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ρ, hρpos, hρR, fun x hxcl hx => ?_⟩
  rcases hx with ⟨z, hz, rfl⟩
  have hzW : z ∈ e.symm ⁻¹' Wg := (hball (Metric.ball_subset_ball hρr.le hz)).1
  exact hzW hxcl

private theorem chartPatch_eventually_eq_const_of_mem_closure_diff [T2Space X]
    {U : Set X} {e : OpenPartialHomeomorph X ℂ} {p : X} {r c m C δ : ℝ}
    (hr : 0 < r)
    (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hb : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hδpos : 0 < δ)
    (hδ : ∀ x ∈ closure (U ∩ e.symm '' Metric.ball (e p) r), r / 2 ≤ dist (e x) (e p) →
      δ ≤ b x)
    (hC : 0 ≤ C) (hcut : c - C * (δ / 2) ≤ m)
    {x : X} (hxU : x ∈ closure U)
    (hxclV' : x ∈ closure (e.symm '' Metric.ball (e p) (r / 2)))
    (hxnotV' : x ∉ e.symm '' Metric.ball (e p) (r / 2)) :
    ∀ᶠ y in 𝓝[closure U] x,
      chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b y = m := by
  have hball' : Metric.closedBall (e p) (r / 2) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans hball
  have hVopen : IsOpen (e.symm '' Metric.ball (e p) r) := isOpen_chartBall hball
  rcases closure_chartBall_subset hball' hxclV' with ⟨z, hz, rfl⟩
  have hzT : z ∈ e.target := hball' hz
  have hnotz : z ∉ Metric.ball (e p) (r / 2) := fun hzball => hxnotV' ⟨z, hzball, rfl⟩
  have hdist : r / 2 ≤ dist (e (e.symm z)) (e p) := by
    rw [e.right_inv hzT]
    exact le_of_not_gt (by simpa only [Metric.mem_ball] using hnotz)
  have hxV : e.symm z ∈ e.symm '' Metric.ball (e p) r :=
    ⟨z, Metric.closedBall_subset_ball (by linarith : r / 2 < r) hz, rfl⟩
  have hxD : e.symm z ∈ closure (U ∩ e.symm '' Metric.ball (e p) r) :=
    closure_inter_chartBall_subset_closure hVopen ⟨hxU, hxV⟩
  have hbx : δ ≤ b (e.symm z) := hδ _ hxD hdist
  have hev := hb.eventually_half_le hxD hδpos hbx
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev] with y hy hyU
  by_cases hyV' : y ∈ e.symm '' Metric.ball (e p) (r / 2)
  · have hyV : y ∈ e.symm '' Metric.ball (e p) r :=
      image_mono (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)) hyV'
    have hyD : y ∈ closure (U ∩ e.symm '' Metric.ball (e p) r) :=
      closure_inter_chartBall_subset_closure hVopen ⟨hyU, hyV⟩
    have hby : δ / 2 ≤ b y := hy hyD
    have hCb : C * (δ / 2) ≤ C * b y := mul_le_mul_of_nonneg_left hby hC
    have hle : c - C * b y ≤ m := by linarith
    simp only [chartPatch, ite_eq_left hyV', max_eq_right hle]
  · simp only [chartPatch, ite_eq_right hyV']

private theorem chartPatch_continuousOn [T2Space X]
    {U : Set X} {e : OpenPartialHomeomorph X ℂ} {p : X} {r c m C δ : ℝ}
    (hr : 0 < r)
    (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hb : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hδpos : 0 < δ)
    (hδ : ∀ x ∈ closure (U ∩ e.symm '' Metric.ball (e p) r), r / 2 ≤ dist (e x) (e p) →
      δ ≤ b x)
    (hC : 0 ≤ C) (hcut : c - C * (δ / 2) ≤ m) :
    ContinuousOn (chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b) (closure U) := by
  have hball' : Metric.closedBall (e p) (r / 2) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans hball
  have hVopen : IsOpen (e.symm '' Metric.ball (e p) r) := isOpen_chartBall hball
  have hV'open : IsOpen (e.symm '' Metric.ball (e p) (r / 2)) := isOpen_chartBall hball'
  intro x hxU
  by_cases hxV' : x ∈ e.symm '' Metric.ball (e p) (r / 2)
  · have hxV : x ∈ e.symm '' Metric.ball (e p) r :=
      image_mono (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)) hxV'
    have hbcont : ContinuousWithinAt b (closure U) x :=
      hb.continuousWithinAt_of_mem_chartBall hVopen hxU hxV
    have hf : ContinuousWithinAt (fun y => max (c - C * b y) m) (closure U) x :=
      (continuousWithinAt_const.sub (continuousWithinAt_const.mul hbcont)).sup
        continuousWithinAt_const
    have hev : chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b
        =ᶠ[𝓝[closure U] x] (fun y => max (c - C * b y) m) := by
      filter_upwards [nhdsWithin_le_nhds (hV'open.mem_nhds hxV')] with y hy
      simp only [chartPatch, ite_eq_left hy]
    exact hf.congr_of_eventuallyEq_of_mem hev hxU
  · by_cases hxclV' : x ∈ closure (e.symm '' Metric.ball (e p) (r / 2))
    · have hev := chartPatch_eventually_eq_const_of_mem_closure_diff hr hball hb hδpos hδ
        hC hcut hxU hxclV' hxV'
      exact (continuousWithinAt_const (b := m)).congr_of_eventuallyEq_of_mem hev hxU
    · have hev : chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b
          =ᶠ[𝓝[closure U] x] (fun _ => m) := by
        filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hxclV')]
          with y hy
        have hyV' : y ∉ e.symm '' Metric.ball (e p) (r / 2) := fun h => hy (subset_closure h)
        simp only [chartPatch, ite_eq_right hyV']
      exact (continuousWithinAt_const (b := m)).congr_of_eventuallyEq_of_mem hev hxU

private theorem chartPatch_subharmonicAt_of_mem
    {U : Set X} {e : OpenPartialHomeomorph X ℂ} {p : X} {r c m C : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hb : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    {x : X} (hxU : x ∈ U) (hxV' : x ∈ e.symm '' Metric.ball (e p) (r / 2)) :
    SubharmonicAt (chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b) x := by
  have hball' : Metric.closedBall (e p) (r / 2) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans hball
  have hV'open : IsOpen (e.symm '' Metric.ball (e p) (r / 2)) := isOpen_chartBall hball'
  have hV'subV : e.symm '' Metric.ball (e p) (r / 2) ⊆ e.symm '' Metric.ball (e p) r :=
    image_mono (Metric.ball_subset_ball (by linarith : r / 2 ≤ r))
  have hsub : U ∩ e.symm '' Metric.ball (e p) (r / 2) ⊆
      U ∩ e.symm '' Metric.ball (e p) r := inter_subset_inter_right U hV'subV
  have hharm : HarmonicOnNhd (fun y => c - C * b y) (U ∩ e.symm '' Metric.ball (e p) r) := by
    have h : (fun _ : X => c) - C • b = fun y => c - C * b y := by
      funext y
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h]
    exact (harmonicOnNhd_const c).sub (hb.harmonic.const_smul (c := C))
  have hsup : SubharmonicOn (fun y => max (c - C * b y) m)
      (U ∩ e.symm '' Metric.ball (e p) (r / 2)) :=
    ((hharm.mono hsub).subharmonicOn).sup (harmonicOnNhd_const m).subharmonicOn
  have hEq : chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b
      =ᶠ[𝓝 x] (fun y => max (c - C * b y) m) := by
    filter_upwards [hV'open.mem_nhds hxV'] with y hy
    simp only [chartPatch, ite_eq_left hy]
  exact ((subharmonicOn_def _ _).1 hsup x ⟨hxU, hxV'⟩).congr_of_eventuallyEq hEq

private theorem chartPatch_subharmonicAt_of_notMem [T2Space X]
    {U : Set X} {e : OpenPartialHomeomorph X ℂ} {p : X} {r c m C δ : ℝ}
    (hU : IsOpen U) (hr : 0 < r)
    (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hb : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hδpos : 0 < δ)
    (hδ : ∀ x ∈ closure (U ∩ e.symm '' Metric.ball (e p) r), r / 2 ≤ dist (e x) (e p) →
      δ ≤ b x)
    (hC : 0 ≤ C) (hcut : c - C * (δ / 2) ≤ m)
    {x : X} (hxU : x ∈ U) (hxV' : x ∉ e.symm '' Metric.ball (e p) (r / 2)) :
    SubharmonicAt (chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b) x := by
  by_cases hxclV' : x ∈ closure (e.symm '' Metric.ball (e p) (r / 2))
  · have hev := chartPatch_eventually_eq_const_of_mem_closure_diff hr hball hb hδpos hδ
      hC hcut (subset_closure hxU) hxclV' hxV'
    have hWmem : {y : X | y ∈ closure U →
        chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b y = m} ∈ 𝓝 x :=
      eventually_nhdsWithin_iff.mp hev
    obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp hWmem
    have hsup : SubharmonicOn (fun _ : X => m) (U ∩ W) :=
      (harmonicOnNhd_const (U := U ∩ W) m).subharmonicOn
    have hEq : chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b
        =ᶠ[𝓝 x] (fun _ => m) := by
      filter_upwards [hU.mem_nhds hxU, hWopen.mem_nhds hxW] with y hyU hyW
      exact hWsub hyW (subset_closure hyU)
    exact ((subharmonicOn_def _ _).1 hsup x ⟨hxU, hxW⟩).congr_of_eventuallyEq hEq
  · have hsup : SubharmonicOn (fun _ : X => m)
        (U ∩ (closure (e.symm '' Metric.ball (e p) (r / 2)))ᶜ) :=
      (harmonicOnNhd_const (U := _) m).subharmonicOn
    have hWopen : IsOpen (closure (e.symm '' Metric.ball (e p) (r / 2)))ᶜ :=
      isClosed_closure.isOpen_compl
    have hEq : chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b
        =ᶠ[𝓝 x] (fun _ => m) := by
      filter_upwards [hWopen.mem_nhds hxclV'] with y hyW
      have hyV' : y ∉ e.symm '' Metric.ball (e p) (r / 2) := fun h => hyW (subset_closure h)
      simp only [chartPatch, ite_eq_right hyV']
    exact ((subharmonicOn_def _ _).1 hsup x ⟨hxU, hxclV'⟩).congr_of_eventuallyEq hEq

private theorem chartPatch_subharmonicOn [T2Space X]
    {U : Set X} {e : OpenPartialHomeomorph X ℂ} {p : X} {r c m C δ : ℝ}
    (hU : IsOpen U) (hr : 0 < r)
    (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hb : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hδpos : 0 < δ)
    (hδ : ∀ x ∈ closure (U ∩ e.symm '' Metric.ball (e p) r), r / 2 ≤ dist (e x) (e p) →
      δ ≤ b x)
    (hC : 0 ≤ C) (hcut : c - C * (δ / 2) ≤ m) :
    SubharmonicOn (chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b) U := by
  rw [subharmonicOn_def]
  intro x hxU
  by_cases hxV' : x ∈ e.symm '' Metric.ball (e p) (r / 2)
  · exact chartPatch_subharmonicAt_of_mem hr hball hb hxU hxV'
  · exact chartPatch_subharmonicAt_of_notMem hU hr hball hb hδpos hδ hC hcut hxU hxV'

private theorem chartPatch_le_frontier
    {U : Set X} {e : OpenPartialHomeomorph X ℂ} {p : X} {r ρ c m C δ₂ : ℝ}
    {g b : X → ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e p) r ⊆ e.target)
    (hb : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hm : ∀ x ∈ frontier U, m ≤ g x)
    (hρg : ∀ x ∈ closure U, x ∈ e.symm '' Metric.ball (e p) ρ → c < g x)
    (hδ₂ : ∀ x ∈ closure (U ∩ e.symm '' Metric.ball (e p) r), ρ ≤ dist (e x) (e p) →
      δ₂ ≤ b x)
    (hC : 0 ≤ C) (hcut₂ : c - C * δ₂ ≤ m) :
    ∀ x ∈ frontier U,
      chartPatch (e.symm '' Metric.ball (e p) (r / 2)) c m C b x ≤ g x := by
  have hball' : Metric.closedBall (e p) (r / 2) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans hball
  have hVopen : IsOpen (e.symm '' Metric.ball (e p) r) := isOpen_chartBall hball
  have hV'subV : e.symm '' Metric.ball (e p) (r / 2) ⊆ e.symm '' Metric.ball (e p) r :=
    image_mono (Metric.ball_subset_ball (by linarith : r / 2 ≤ r))
  intro x hx
  have hxcl : x ∈ closure U := frontier_subset_closure hx
  have hmx : m ≤ g x := hm x hx
  by_cases hxV' : x ∈ e.symm '' Metric.ball (e p) (r / 2)
  · have hxV := hV'subV hxV'
    have hxD : x ∈ closure (U ∩ e.symm '' Metric.ball (e p) r) :=
      closure_inter_chartBall_subset_closure hVopen ⟨hxcl, hxV⟩
    simp only [chartPatch, ite_eq_left hxV']
    by_cases hxlt : dist (e x) (e p) < ρ
    · have hxρ : x ∈ e.symm '' Metric.ball (e p) ρ := by
        rcases hxV' with ⟨z, hz, rfl⟩
        have hzT : z ∈ e.target := hball' (Metric.ball_subset_closedBall hz)
        refine ⟨z, Metric.mem_ball.mpr ?_, rfl⟩
        simpa only [e.right_inv hzT] using hxlt
      have hgx : c < g x := hρg x hxcl hxρ
      have hb0 : 0 ≤ b x := hb.nonneg hxD
      have hCb0 : 0 ≤ C * b x := mul_nonneg hC hb0
      exact max_le (by linarith) hmx
    · have hxge : ρ ≤ dist (e x) (e p) := le_of_not_gt hxlt
      have hbδ : δ₂ ≤ b x := hδ₂ x hxD hxge
      have hCb : C * δ₂ ≤ C * b x := mul_le_mul_of_nonneg_left hbδ hC
      exact max_le (by linarith) hmx
  · simp only [chartPatch, ite_eq_right hxV']
    exact hmx

private theorem exists_chart_local_barrier_subsolution [T2Space X]
    {U : Set X} {e : OpenPartialHomeomorph X ℂ} {p : X} {r : ℝ} {g : X → ℝ}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hbelow : BddBelow (g '' frontier U))
    (hp_src : p ∈ e.source) (hr : 0 < r)
    (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hbar : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hg : ContinuousWithinAt g (closure U) p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (w : X → ℝ), 0 ≤ C ∧ w ∈ dirichletPerronFamily U g ∧
      ∀ x ∈ e.symm '' Metric.ball (e p) (r / 2), b x < ε / (2 * (C + 1)) →
        g p - ε ≤ w x := by
  let V : Set X := e.symm '' Metric.ball (e p) r
  have hKloc : IsCompact (closure (U ∩ V)) :=
    hK.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hDsrc : closure (U ∩ V) ⊆ e.source := closure_inter_chartBall_subset_source hball
  have hgap_ev : ∀ᶠ x in 𝓝[closure U] p, g p - ε / 2 < g x :=
    hg.tendsto.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨ρ, hρpos, _, hρg⟩ :=
    exists_chart_ball_of_continuousWithinAt hp_src (half_pos hr) hgap_ev
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := hbar.exists_pos_le_of_chart_dist_ge hKloc hDsrc (half_pos hr)
  obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := hbar.exists_pos_le_of_chart_dist_ge hKloc hDsrc hρpos
  obtain ⟨m, hm⟩ := hbelow
  obtain ⟨C, hC, hCδ₁, hCδ₂⟩ :=
    exists_nonneg_mul_ge_pair (L := g p - ε / 2 - m) (half_pos hδ₁pos) hδ₂pos
  have hcut₁ : g p - ε / 2 - C * (δ₁ / 2) ≤ m := by linarith
  have hcut₂ : g p - ε / 2 - C * δ₂ ≤ m := by linarith
  refine ⟨C, chartPatch (e.symm '' Metric.ball (e p) (r / 2)) (g p - ε / 2) m C b, hC, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact chartPatch_continuousOn hr hball hbar hδ₁pos hδ₁ hC hcut₁
    · exact chartPatch_subharmonicOn hU hr hball hbar hδ₁pos hδ₁ hC hcut₁
    · exact chartPatch_le_frontier hr hball hbar
        (fun x hx => hm (mem_image_of_mem g hx)) hρg hδ₂ hC hcut₂
  · intro x hxV' hb_lt
    have hCb_lt : C * b x < ε / 2 := mul_lt_half_of_lt hC hε hb_lt
    have hle : g p - ε / 2 - C * b x ≤
        chartPatch (e.symm '' Metric.ball (e p) (r / 2)) (g p - ε / 2) m C b x := by
      simp only [chartPatch]
      rw [ite_eq_left hxV']
      exact le_max_left _ _
    linarith

/-- **Chart-local lower boundary estimate for the Perron solution.** The barrier is only assumed
on the intersection `D = U ∩ V` of `U` with a coordinate ball `V` around `p` (inside a chart `e`),
rather than on all of `U`. At such a boundary point `p ∈ frontier U` where `g` is continuous, the
Perron solution eventually satisfies `g p - ε ≤ dirichletPerronSolution U g`. -/
theorem dirichletPerronSolution_eventually_ge_of_chart_local_barrier [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) {e : OpenPartialHomeomorph X ℂ}
    {p : X} (hp_src : p ∈ e.source) (hp : p ∈ frontier U) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hbar : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hg : ContinuousWithinAt g (closure U) p) :
    ∀ ε > 0, ∀ᶠ x in 𝓝[U] p, g p - ε ≤ dirichletPerronSolution U g x := by
  intro ε hε
  obtain ⟨C, w, hC, hw_mem, hw_bound⟩ :=
    exists_chart_local_barrier_subsolution hU hK hbelow hp_src hr hball hbar hg hε
  obtain ⟨M, hM⟩ := dirichletPerronFamily_upper_bound hU hUc hK hne habove
  let V' : Set X := e.symm '' Metric.ball (e p) (r / 2)
  have hV'open : IsOpen V' :=
    isOpen_chartBall ((Metric.closedBall_subset_closedBall (by linarith : r / 2 ≤ r)).trans hball)
  have hpV' : p ∈ V' := ⟨e p, Metric.mem_ball_self (half_pos hr), e.left_inv hp_src⟩
  have hVopen : IsOpen (e.symm '' Metric.ball (e p) r) := isOpen_chartBall hball
  have hpV : p ∈ e.symm '' Metric.ball (e p) r := ⟨e p, Metric.mem_ball_self hr, e.left_inv hp_src⟩
  have hb_small : ∀ᶠ x in 𝓝[U] p, b x < ε / (2 * (C + 1)) := by
    have hpD := frontier_inter_chartBall hU hVopen hp hpV
    have hbD : ∀ᶠ x in 𝓝[U ∩ e.symm '' Metric.ball (e p) r] p, b x < ε / (2 * (C + 1)) :=
      hbar.eventually_lt hpD (by positivity)
    rw [eventually_nhdsWithin_iff] at hbD
    have hbD' : ∀ᶠ x in 𝓝[U] p, x ∈ U ∩ e.symm '' Metric.ball (e p) r →
        b x < ε / (2 * (C + 1)) := hbD.filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_mem_inter_chartBall hVopen hpV, hbD'] with x hxD hx
    exact hx hxD
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hV'open.mem_nhds hpV'), hb_small]
    with x hxU hxV' hb_lt
  have hw_ge : g p - ε ≤ w x := hw_bound x hxV' hb_lt
  have hw_le_u : w x ≤ dirichletPerronSolution U g x := by
    rw [dirichletPerronSolution, familySup_def]
    refine le_csSup ⟨M, ?_⟩ (mem_image_of_mem (fun f : X → ℝ => f x) hw_mem)
    rintro _ ⟨f, hf, rfl⟩
    exact hM f hf x (subset_closure hxU)
  linarith

/-- **Chart-local boundary regularity of the Perron solution.** If `p ∈ frontier U` has a barrier
on `U ∩ e.symm '' ball (e p) r` for a chart ball around `p` and `g` is continuous at `p` relative
to `closure U`, then the Perron solution tends to `g p` at `p` from inside `U`. -/
theorem dirichletPerronSolution_tendsto_of_chart_local_barrier [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {p : X} (hp_src : p ∈ e.source) (hp : p ∈ frontier U)
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall (e p) r ⊆ e.target)
    {b : X → ℝ} (hbar : IsBarrierAt (U ∩ e.symm '' Metric.ball (e p) r) p b)
    (hg : ContinuousWithinAt g (closure U) p) :
    Tendsto (dirichletPerronSolution U g) (𝓝[U] p) (𝓝 (g p)) := by
  exact tendsto_dirichletPerronSolution_of_eventually_bounds
    (fun ε hε => dirichletPerronSolution_eventually_le_of_chart_local_barrier hU hUc hK hne
      hbelow habove he hp_src hp hr hball hbar hg (ε / 2) (half_pos hε))
    (fun ε hε => dirichletPerronSolution_eventually_ge_of_chart_local_barrier hU hUc hK hne
      hbelow habove hp_src hp hr hball hbar hg (ε / 2) (half_pos hε))

/-- **Boundary regularity of the Perron solution at a local barrier point.** If `p ∈ frontier U`
carries a local barrier (`IsLocalBarrierAt`) and `g` is continuous at `p` relative to `closure U`,
then the Perron solution tends to `g p` at `p` from inside `U`. -/
theorem dirichletPerronSolution_tendsto_of_local_barrier [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) {p : X} (hp : p ∈ frontier U) {b : X → ℝ}
    (hb : IsLocalBarrierAt U p b) (hg : ContinuousWithinAt g (closure U) p) :
    Tendsto (dirichletPerronSolution U g) (𝓝[U] p) (𝓝 (g p)) := by
  obtain ⟨e, r, he, hp_src, hr, hball, hbar⟩ := hb.exists_chart_ball
  exact dirichletPerronSolution_tendsto_of_chart_local_barrier hU hUc hK hne hbelow habove he
    hp_src hp hr hball hbar hg

/-- **Continuity of the Perron extension.** If every frontier point admits a local barrier and
`g` is continuous on `closure U`, then `dirichletPerronExtension U g` is continuous on
`closure U`. -/
theorem continuousOn_dirichletPerronExtension [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U))
    (hbar : ∀ p ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U p b)
    (hg : ContinuousOn g (closure U)) :
    ContinuousOn (dirichletPerronExtension U g) (closure U) := by
  have htend : ∀ p ∈ frontier U, Tendsto (dirichletPerronSolution U g) (𝓝[U] p) (𝓝 (g p)) := by
    intro p hp
    obtain ⟨b, hb⟩ := hbar p hp
    exact dirichletPerronSolution_tendsto_of_local_barrier hU hUc hK hne hbelow habove hp hb
      (hg p (frontier_subset_closure hp))
  exact continuousOn_dirichletPerronExtension_of_tendsto hU hUc hK hne hbelow habove htend hg

/-- **Uniqueness of the continuous Dirichlet extension.** A function harmonic on `U`, continuous
on `closure U`, and equal to `g` on `frontier U` agrees with `dirichletPerronExtension U g` on
`closure U` and with the Perron solution on `U`. -/
theorem dirichletPerronExtension_eq_of_harmonicOnNhd {U : Set X} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hK : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {g u : X → ℝ} (hbelow : BddBelow (g '' frontier U))
    (habove : BddAbove (g '' frontier U)) (hu : HarmonicOnNhd u U)
    (huc : ContinuousOn u (closure U)) (hug : EqOn u g (frontier U)) :
    EqOn u (dirichletPerronExtension U g) (closure U) := by
  intro x hxcl
  by_cases hxU : x ∈ U
  · rw [dirichletPerronExtension_of_mem hxU]
    exact (dirichletPerronSolution_eq_of_harmonicOnNhd hU hUc hK hne hbelow habove hu huc hug) hxU
  · have hxfront : x ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hxcl, hxU⟩
    rw [dirichletPerronExtension_of_notMem hxU]
    exact hug hxfront

/-- **Dirichlet existence on a relatively compact domain with local barriers.** Let `U` be open,
preconnected, with compact closure and nonempty frontier. If every frontier point admits a local
barrier and `g` is continuous on `closure U`, then there is a continuous extension `uext` to
`closure U` that equals `g` on `frontier U`, equals the Perron solution on `U`, and the Perron
solution is harmonic on `U`. No single chart is required to contain `closure U`. -/
theorem dirichletPerronSolution_exists_continuousOn_closure_of_local_barriers
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hK : IsCompact (closure U)) (hne : (frontier U).Nonempty) {g : X → ℝ}
    (hbelow : BddBelow (g '' frontier U)) (habove : BddAbove (g '' frontier U))
    (hbar : ∀ p ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U p b)
    (hg : ContinuousOn g (closure U)) :
    ∃ uext : X → ℝ, ContinuousOn uext (closure U) ∧
      EqOn uext (dirichletPerronSolution U g) U ∧ EqOn uext g (frontier U) ∧
      HarmonicOnNhd (dirichletPerronSolution U g) U := by
  refine ⟨dirichletPerronExtension U g,
    continuousOn_dirichletPerronExtension hU hUc hK hne hbelow habove hbar hg,
    ?_, ?_, harmonicOnNhd_dirichletPerronSolution hU hUc hK hne hbelow habove⟩
  · intro x hx
    exact dirichletPerronExtension_of_mem hx
  · intro x hx
    have hxU : x ∉ U := (hU.frontier_eq ▸ hx).2
    exact dirichletPerronExtension_of_notMem hxU
end TauCeti.RiemannSurface
