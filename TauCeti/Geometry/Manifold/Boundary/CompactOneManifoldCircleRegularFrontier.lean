/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleFrontier
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullOneSided
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic

/-!
# Charted-space structure on the frontier of a regular filled hull

Given a `C¹` function `g : M → ℝ` with `0` a regular value on a boundaryless manifold and
`L = relCompactFilledHull M {g ≤ 0}`, the frontier `frontier L` is open in the regular level
`{g = 0}`.  Transporting the regular-level `ChartedSpace (Fin 1 → ℝ)` to this open subset and
then along the identity homeomorphism `{z : {g = 0} // z ∈ frontier L} ≃ₜ ↥(frontier L)` gives
`ChartedSpace (Fin 1 → ℝ) ↥(frontier L)`.  The half-space adapter then yields a
`BoundaryLoopSection`.
-/

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

public section

open Set Topology Filter
open Module
open scoped Manifold unitInterval OnePoint

namespace TauCeti

noncomputable section

/-- A `ChartedSpace H M` restricts to any nonempty open subset `U` (using
`OpenPartialHomeomorph.subtypeRestr`). -/
@[reducible]
noncomputable def chartedSpaceOfOpenSubset (H M : Type*) [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (U : Set M) (hU : IsOpen U) (hne : U.Nonempty) : ChartedSpace H U := by
  classical
  let s : TopologicalSpace.Opens M := ⟨U, hU⟩
  have hs : Nonempty s := by
    rcases hne with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
  exact
    { atlas := {e' | ∃ e ∈ atlas H M, e' = e.subtypeRestr hs}
      chartAt := fun x => (chartAt H (x : M)).subtypeRestr hs
      mem_chart_source := by
        intro x
        change x ∈ ((chartAt H (x : M)).subtypeRestr hs).source
        rw [OpenPartialHomeomorph.subtypeRestr_source]
        exact mem_chart_source H (x : M)
      chart_mem_atlas := by
        intro x
        exact ⟨chartAt H (x : M), chart_mem_atlas H (x : M), rfl⟩ }

/-- The identity homeomorphism `{z : {g = 0} // z ∈ frontier L} ≃ₜ ↥(frontier L)`. -/
noncomputable def regularFrontierHomeomorph {M : Type*} [TopologicalSpace M] {g : M → ℝ}
    {L : Set M} (hfront_level : frontier L ⊆ {x | g x = 0}) :
    {z : {x : M // g x = 0} // (z : M) ∈ frontier L} ≃ₜ ↥(frontier L) where
  toFun := fun z => ⟨(z : M), z.property⟩
  invFun := fun x => ⟨⟨x.val, hfront_level x.property⟩, x.property⟩
  left_inv := by intro z; apply Subtype.ext; rfl
  right_inv := by intro x; apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtypeVal

/-- **Charted-space structure on the frontier of a regular filled hull.** -/
theorem nonempty_chartedSpace_realLine_of_regularFrontier
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M] [T2Space M]
    [LocallyConnectedSpace M]
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue IM 𝓘(ℝ) g 0) (hE : finrank ℝ E = 2)
    {L : Set M} (hL : L = relCompactFilledHull M {x | g x ≤ 0})
    (hne : (frontier L).Nonempty) :
    Nonempty (ChartedSpace (Fin 1 → ℝ) ↥(frontier L)) := by
  classical
  have hfront_level : frontier L ⊆ {x | g x = 0} := by
    rw [hL]
    exact frontier_relCompactFilledHull_subset_level (X := M) hg hreg
  have hn : finrank ℝ E - finrank ℝ ℝ = 1 := by
    simp [hE]
  letI : ChartedSpace (Fin 1 → ℝ) {x : M // g x = 0} :=
    regularLevelChartedSpace (f := g) (c := 0) (𝕜 := ℝ) (n := 1)
      (hf := fun x _ => hg x) hreg hn
  let U : Set {x : M // g x = 0} := {z | (z : M) ∈ frontier L}
  have hUopen : IsOpen U := by
    have h := isOpen_frontier_relCompactFilledHull (M := M) (IM := IM) (g := g) hg hreg
    simpa [U, hL] using h
  have hUne : U.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨⟨x, hfront_level hx⟩, hx⟩
  letI : ChartedSpace (Fin 1 → ℝ) U :=
    chartedSpaceOfOpenSubset (Fin 1 → ℝ) {x : M // g x = 0} U hUopen hUne
  let e : U ≃ₜ ↥(frontier L) := regularFrontierHomeomorph hfront_level
  exact ⟨e.chartedSpace⟩

/-- The threshold set of a regular scalar function. -/
abbrev regularSublevel {M : Type*} (g : M → ℝ) : Set M := {x | g x ≤ 0}

/-- The closure of the complementary component of `L = relCompactFilledHull {g ≤ 0}` through
`z₀`. -/
noncomputable def branchComponent {M : Type*} [TopologicalSpace M] [T2Space M]
    (g : M → ℝ) (z₀ : M) : Set M :=
  closure (connectedComponentIn (relCompactFilledHull M (regularSublevel g))ᶜ z₀)

/-- The frontier of a complementary component of a regular filled hull has a real-line
charted-space structure. -/
theorem nonempty_chartedSpace_realLine_of_componentFrontier
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M] [T2Space M]
    [LocallyConnectedSpace M]
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue IM 𝓘(ℝ) g 0) (hE : finrank ℝ E = 2) (z₀ : M)
    (hne : (frontier (branchComponent (M := M) g z₀)).Nonempty) :
    Nonempty (ChartedSpace (Fin 1 → ℝ) ↥(frontier (branchComponent (M := M) g z₀))) := by
  classical
  let Z : Set M := branchComponent (M := M) g z₀
  have hfront_level : frontier Z ⊆ {x | g x = 0} :=
    by
      simpa [Z, branchComponent] using
        frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
          (M := M) hg.continuous hreg z₀
  have hn : finrank ℝ E - finrank ℝ ℝ = 1 := by simp [hE]
  letI : ChartedSpace (Fin 1 → ℝ) {x : M // g x = 0} :=
    regularLevelChartedSpace (f := g) (c := 0) (𝕜 := ℝ) (n := 1)
      (hf := fun x _ => hg x) hreg hn
  let U : Set {x : M // g x = 0} := {z | (z : M) ∈ frontier Z}
  have hUopen : IsOpen U := by
    have h := isOpen_frontier_closure_connectedComponentIn_compl_relCompactFilledHull
      (M := M) (IM := IM) (g := g) hg hreg z₀
    simpa [U, Z, branchComponent] using h
  have hUne : U.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨⟨x, hfront_level hx⟩, hx⟩
  letI : ChartedSpace (Fin 1 → ℝ) U :=
    chartedSpaceOfOpenSubset (Fin 1 → ℝ) {x : M // g x = 0} U hUopen hUne
  let e : U ≃ₜ ↥(frontier Z) := regularFrontierHomeomorph hfront_level
  exact ⟨e.chartedSpace⟩

/-- The preimage boundary in a closed branch `Z` is homeomorphic to `frontier Z`. -/
noncomputable def frontierPreimageHomeomorph {X : Type*} [TopologicalSpace X] {Z : Set X}
    (hZclosed : IsClosed Z) :
    ↥((Subtype.val : ↥Z → X) ⁻¹' frontier Z) ≃ₜ ↥(frontier Z) where
  toFun := fun b => ⟨(b : X), b.property⟩
  invFun := fun f =>
    ⟨⟨f.val, by
      have h := frontier_subset_closure (s := Z) f.property
      rwa [hZclosed.closure_eq] at h⟩, f.property⟩
  left_inv := by intro b; apply Subtype.ext; rfl
  right_inv := by intro f; apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtypeVal

/-- **Branch frontier version**: for a complementary component `Z` of a regular filled hull,
a compact connected frontier and a point `p` on it give a `BoundaryLoopSection` on the branch
`↥Z` with boundary `Subtype.val ⁻¹' frontier Z`. -/
theorem nonempty_boundaryLoopSection_of_branchFrontier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) 1 X]
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) g 0) (hE : finrank ℝ ℂ = 2) (z₀ : X)
    (hcompact : IsCompact (frontier (branchComponent g z₀)))
    (hconn : IsConnected (frontier (branchComponent g z₀)))
    {p : X} (hp : p ∈ frontier (branchComponent g z₀)) :
    let Z : Set X := branchComponent g z₀
    Nonempty (BoundaryLoopSection ↥Z ((Subtype.val : ↥Z → X) ⁻¹' frontier Z)
      ⟨p, by
        have hZclosed : IsClosed Z := isClosed_closure
        have h := frontier_subset_closure (s := Z) hp
        rwa [hZclosed.closure_eq] at h⟩) := by
  classical
  let Z : Set X := branchComponent g z₀
  have hZclosed : IsClosed Z := isClosed_closure
  have hpZ : p ∈ Z := by
    have h := frontier_subset_closure (s := Z) hp
    rwa [hZclosed.closure_eq] at h
  let pZ : ↥Z := ⟨p, hpZ⟩
  haveI : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (H := ℂ) (M := X)
  obtain ⟨instFront⟩ := nonempty_chartedSpace_realLine_of_componentFrontier
    (IM := 𝓘(ℝ, ℂ)) hg hreg hE z₀ ⟨p, hp⟩
  let e : ↥((Subtype.val : ↥Z → X) ⁻¹' frontier Z) ≃ₜ ↥(frontier Z) :=
    frontierPreimageHomeomorph hZclosed
  letI : ChartedSpace (Fin 1 → ℝ) ↥(frontier Z) := instFront
  letI : ChartedSpace (Fin 1 → ℝ) ↥((Subtype.val : ↥Z → X) ⁻¹' frontier Z) :=
    e.symm.chartedSpace
  letI : ChartedSpace (EuclideanHalfSpace 1) ↥((Subtype.val : ↥Z → X) ⁻¹' frontier Z) :=
    chartedSpaceHalfSpaceOfRealLine _
  have hbd_empty : (𝓡∂ 1).boundary ↥((Subtype.val : ↥Z → X) ⁻¹' frontier Z) = ∅ :=
    boundary_eq_empty_of_chartedSpaceHalfSpaceOfRealLine _
  haveI : CompactSpace ↥(frontier Z) := isCompact_iff_compactSpace.mp hcompact
  haveI : ConnectedSpace ↥(frontier Z) := isConnected_iff_connectedSpace.mp hconn
  haveI : CompactSpace ↥((Subtype.val : ↥Z → X) ⁻¹' frontier Z) := e.symm.compactSpace
  haveI : ConnectedSpace ↥((Subtype.val : ↥Z → X) ⁻¹' frontier Z) :=
    e.symm.connectedSpace_iff.mp inferInstance
  have hpZbd : pZ ∈ (Subtype.val : ↥Z → X) ⁻¹' frontier Z := hp
  exact nonempty_boundaryLoopSection_of_circle (X := ↥Z)
    (bd := (Subtype.val : ↥Z → X) ⁻¹' frontier Z) (p := pZ) hpZbd hbd_empty

/-- From a regular frontier, its compactness/connectedness and a boundary point, obtain a
`BoundaryLoopSection` (via the half-space charted-space adapter and the circle classification). -/
theorem nonempty_boundaryLoopSection_of_regularFrontier
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) 1 X]
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) g 0) (hE : finrank ℝ ℂ = 2)
    {L : Set X} (hL : L = relCompactFilledHull X {x | g x ≤ 0})
    (hcompact : IsCompact (frontier L)) (hconn : IsConnected (frontier L))
    {p : X} (hp : p ∈ frontier L) :
    Nonempty (BoundaryLoopSection X (frontier L) p) := by
  classical
  haveI : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (H := ℂ) (M := X)
  have hne : (frontier L).Nonempty := ⟨p, hp⟩
  obtain ⟨inst⟩ := nonempty_chartedSpace_realLine_of_regularFrontier
    (IM := 𝓘(ℝ, ℂ)) hg hreg hE hL hne
  letI : ChartedSpace (Fin 1 → ℝ) ↥(frontier L) := inst
  exact nonempty_boundaryLoopSection_of_frontier (L := L) hcompact hconn hp

end

end TauCeti

end
