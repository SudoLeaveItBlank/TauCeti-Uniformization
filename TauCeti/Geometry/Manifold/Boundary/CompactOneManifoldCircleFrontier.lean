/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleBoundary
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Instances.HalfLine

/-!
# Frontier charted-space adaptation: real-line charts to half-space charts

This file converts a `ChartedSpace (Fin 1 → ℝ) M` on a boundaryless 1-manifold into a
`ChartedSpace (EuclideanHalfSpace 1) M` by composing every chart with the open embedding
`t ↦ normalRay (Real.exp (t 0)) : (Fin 1 → ℝ) → (0, ∞) ⊂ EuclideanHalfSpace 1`, and proves
that the resulting half-space boundary is empty.  It then derives
`nonempty_boundaryLoopSection_of_frontier` from the circle classification.
-/

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

public section

open Set Topology Filter
open scoped Manifold unitInterval OnePoint
open TauCeti.EuclideanHalfSpace

namespace TauCeti

noncomputable section

/-- The open embedding `Fin 1 → ℝ → EuclideanHalfSpace 1`,
`t ↦ normalRay (exp (t 0))`, with target the open positive half-line. -/
noncomputable def realLineToHalfSpace :
    OpenPartialHomeomorph (Fin 1 → ℝ) (EuclideanHalfSpace 1) where
  toFun := fun t => normalRay (Real.exp (t 0))
  invFun := fun w => fun _ => Real.log (w.val 0)
  source := univ
  target := {w : EuclideanHalfSpace 1 | 0 < w.val 0}
  map_source' := by
    intro t _
    change 0 < (normalRay (Real.exp (t 0))).val 0
    rw [normalRay_coe_apply, max_eq_left (Real.exp_pos _).le]
    exact Real.exp_pos _
  map_target' := by
    intro w _
    exact mem_univ _
  left_inv' := by
    intro t _
    ext i
    fin_cases i
    simp only [normalRay_coe_apply, max_eq_left (Real.exp_pos _).le, Real.log_exp]
    congr 1
  right_inv' := by
    intro w hw
    change normalRay (Real.exp (Real.log (w.val 0))) = w
    rw [Real.exp_log (by exact hw)]
    exact normalRay_normalCoord w
  open_source := isOpen_univ
  open_target := by
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    have hset : (fun w : EuclideanHalfSpace 1 => w.val 0) ⁻¹' Ioi (0 : ℝ) =
        {w : EuclideanHalfSpace 1 | 0 < w.val 0} := rfl
    rw [← hset]
    exact (isOpen_Ioi (a := (0 : ℝ))).preimage hc
  continuousOn_toFun := by
    have hc : Continuous fun t : Fin 1 → ℝ => t 0 := continuous_apply 0
    exact (continuous_normalRay.comp (Real.continuous_exp.comp hc)).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_pi]
    intro _
    have hc : Continuous fun w : EuclideanHalfSpace 1 => w.val 0 := by fun_prop
    exact (Real.continuousOn_log.comp hc.continuousOn (fun w hw => ne_of_gt hw))

/-- Push a `ChartedSpace (Fin 1 → ℝ)` structure to a `ChartedSpace (EuclideanHalfSpace 1)`
structure by post-composing every chart with `realLineToHalfSpace`. -/
@[irreducible, instance]
noncomputable def chartedSpaceHalfSpaceOfRealLine (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin 1 → ℝ) M] : ChartedSpace (EuclideanHalfSpace 1) M where
  atlas := {e' | ∃ e ∈ atlas (Fin 1 → ℝ) M, e' = e.trans realLineToHalfSpace}
  chartAt := fun x => (chartAt (Fin 1 → ℝ) x).trans realLineToHalfSpace
  mem_chart_source := by
    intro x
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source (Fin 1 → ℝ) x, mem_univ _⟩
  chart_mem_atlas := by
    intro x
    exact ⟨chartAt (Fin 1 → ℝ) x, chart_mem_atlas (Fin 1 → ℝ) x, rfl⟩

/-- Characteristic equation for the preferred chart of the transferred half-space structure. -/
lemma chartAt_halfSpace_eq (M : Type*) [TopologicalSpace M] [ChartedSpace (Fin 1 → ℝ) M]
    (x : M) :
    @chartAt (EuclideanHalfSpace 1) _ M _ (chartedSpaceHalfSpaceOfRealLine M) x =
      (chartAt (Fin 1 → ℝ) x).trans realLineToHalfSpace := by
  unfold chartedSpaceHalfSpaceOfRealLine
  rfl

/-- All charts in `chartedSpaceHalfSpaceOfRealLine` have strictly positive coordinate. -/
lemma chartAt_halfSpace_coord_pos (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin 1 → ℝ) M] (x : M) :
    0 < (@chartAt (EuclideanHalfSpace 1) _ M _
      (chartedSpaceHalfSpaceOfRealLine M) x x).val 0 := by
  rw [chartAt_halfSpace_eq]
  rw [OpenPartialHomeomorph.trans_apply]
  have hsrc : x ∈ (chartAt (Fin 1 → ℝ) x).source := mem_chart_source (Fin 1 → ℝ) x
  have hcoord : (realLineToHalfSpace (chartAt (Fin 1 → ℝ) x x)).val 0 =
      Real.exp ((chartAt (Fin 1 → ℝ) x x) 0) := by
    change (normalRay (Real.exp ((chartAt (Fin 1 → ℝ) x x) 0))).val 0 = _
    rw [normalRay_coe_apply, max_eq_left (Real.exp_pos _).le]
  rw [hcoord]
  exact Real.exp_pos _

lemma boundary_eq_empty_of_chartedSpaceHalfSpaceOfRealLine (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin 1 → ℝ) M] :
    letI := chartedSpaceHalfSpaceOfRealLine M
    (𝓡∂ 1).boundary M = ∅ := by
  letI := chartedSpaceHalfSpaceOfRealLine M
  ext x
  constructor
  · intro hx
    have hmem := ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
      (e := chartAt (EuclideanHalfSpace 1) x) (mem_chart_source (EuclideanHalfSpace 1) x)
    have h0 : (chartAt (EuclideanHalfSpace 1) x x).val 0 = 0 := hmem.mp hx
    have hpos := chartAt_halfSpace_coord_pos M x
    exact (hpos.ne' h0).elim
  · intro hx
    simp at hx

/-- A compact connected boundary of a branch (a subset of a T2 space), with a real-line
charted-space structure, yields a `BoundaryLoopSection` based at any boundary point. -/
theorem nonempty_boundaryLoopSection_of_frontier
    {X : Type*} [TopologicalSpace X] [T2Space X] {L : Set X}
    [ChartedSpace (Fin 1 → ℝ) ↥(frontier L)]
    (hcompact : IsCompact (frontier L)) (hconn : IsConnected (frontier L))
    {p : X} (hp : p ∈ frontier L) :
    Nonempty (BoundaryLoopSection X (frontier L) p) := by
  letI : ChartedSpace (EuclideanHalfSpace 1) ↥(frontier L) :=
    chartedSpaceHalfSpaceOfRealLine ↥(frontier L)
  have hbd : (𝓡∂ 1).boundary ↥(frontier L) = ∅ :=
    boundary_eq_empty_of_chartedSpaceHalfSpaceOfRealLine ↥(frontier L)
  haveI : CompactSpace ↥(frontier L) := isCompact_iff_compactSpace.mp hcompact
  haveI : ConnectedSpace ↥(frontier L) := isConnected_iff_connectedSpace.mp hconn
  exact nonempty_boundaryLoopSection_of_circle hp hbd

end

end TauCeti

end
