/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleHomeomorph
public import TauCeti.Topology.Retraction.BoundarySection

/-!
# From the circle classification to `BoundaryLoopSection`

This adapter takes a compact connected boundaryless 1-manifold boundary `bd` (charted on
`EuclideanHalfSpace 1`), applies the circle classification, translates the resulting
homeomorphism so that a chosen base point `p` goes to `0`, and feeds it to
`boundaryLoopSectionOfAddCircleHomeomorph`.
-/

public section

open Set Topology Filter
open scoped Manifold unitInterval OnePoint

namespace TauCeti

noncomputable section

/-- A compact connected boundaryless 1-manifold boundary has a `BoundaryLoopSection` based at
any point.  The charted-space hypothesis is currently the half-space model required by the
circle classification; see `CircleBoundaryAdapter.lean`/md for the model-conversion gap from
`ChartedSpace (Fin 1 → ℝ)`/`ChartedSpace (EuclideanSpace ℝ (Fin 1))`. -/
theorem nonempty_boundaryLoopSection_of_circle
    {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X} {p : X} (hp : p ∈ bd)
    [CompactSpace ↥bd] [ConnectedSpace ↥bd]
    [ChartedSpace (EuclideanHalfSpace 1) ↥bd]
    (hbd : (𝓡∂ 1).boundary ↥bd = ∅) :
    Nonempty (BoundaryLoopSection X bd p) := by
  classical
  obtain ⟨e⟩ := exists_homeomorph_addCircle_of_compactConnected_oneManifold (M := ↥bd) hbd
  let t : AddCircle (2 * Real.pi) := e ⟨p, hp⟩
  let e0 : ↥bd ≃ₜ AddCircle (2 * Real.pi) :=
    { toFun := fun b => e b - t
      invFun := fun z => e.symm (z + t)
      left_inv := by
        intro b
        simp
      right_inv := by
        intro z
        simp
      continuous_toFun := e.continuous.sub continuous_const
      continuous_invFun :=
        e.symm.continuous.comp (continuous_id.add continuous_const) }
  have he0 : e0 ⟨p, hp⟩ = 0 := by
    simp [e0, t]
  exact boundaryLoopSectionOfAddCircleHomeomorph hp e0 he0

end

end TauCeti

end

