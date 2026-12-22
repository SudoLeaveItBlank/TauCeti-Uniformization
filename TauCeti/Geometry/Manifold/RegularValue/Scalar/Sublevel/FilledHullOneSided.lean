/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import TauCeti.Topology.FilledHullGlue
public import TauCeti.Topology.FilledHullInterior

/-!
# One-sidedness of regular filled hulls

This file collects the general-model one-sidedness lemmas for regular filled hulls, used both for
local barriers and for the inward-flow/collar construction.

## Main results

* `TauCeti.frontier_interior_relCompactFilledHull`: equality of the frontiers of `L` and
  `interior L` for a regular filled hull.
* `TauCeti.frontier_relCompactFilledHull_subset_level`: the frontier lies in `{g = 0}`.
* `TauCeti.exists_open_interior_relCompactFilledHull_subset`: at a boundary point of `interior L`,
  `interior L` agrees locally with `K`.
* `TauCeti.exists_open_interior_relCompactFilledHull_subset_neg`: for a regular value `g`, the
  neighbourhood is contained in `{g < 0}`.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- **The frontier of the open stage equals the frontier of the closed filled hull.** -/
theorem frontier_interior_relCompactFilledHull {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X] {K : Set X} (hK : FilledHullRegularity K) :
    frontier (interior (relCompactFilledHull X K)) = frontier (relCompactFilledHull X K) := by
  set L := relCompactFilledHull X K
  have hKclosed : IsClosed K := by
    rw [← hK.closure_interior_eq]
    exact isClosed_closure
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  rw [isOpen_interior.frontier_eq, closure_interior_relCompactFilledHull hK,
    hLclosed.frontier_eq]

/-- The frontier of a regular filled hull lies in the regular level `{g = 0}`. -/
theorem frontier_relCompactFilledHull_subset_level
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM 1 X] [T2Space X]
    [LocallyConnectedSpace X] {g : X → ℝ}
    (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0) :
    frontier (relCompactFilledHull X {x | g x ≤ 0}) ⊆ {x | g x = 0} := by
  intro x hx
  rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component (g := g) hg hreg] at hx
  obtain ⟨z, _hz, hxz⟩ := mem_iUnion₂.mp hx
  exact frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
    hg.continuous hreg z hxz

/-- **Local one-sidedness of `interior (relCompactFilledHull X K)` at its frontier.** -/
theorem exists_open_interior_relCompactFilledHull_subset {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyConnectedSpace X] {K : Set X} (hK : FilledHullRegularity K) {q : X}
    (hq : q ∈ frontier (interior (relCompactFilledHull X K))) :
    ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
      interior (relCompactFilledHull X K) ∩ O ⊆ K := by
  set L : Set X := relCompactFilledHull X K
  set U : Set X := interior L
  have hKclosed : IsClosed K := by
    rw [← hK.closure_interior_eq]
    exact isClosed_closure
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  have hqU : q ∉ U := by
    have h := hq.2
    simpa [U, interior_interior] using h
  have hqL : q ∈ frontier L := by
    have h := frontier_interior_relCompactFilledHull hK
    rwa [show U = interior L from rfl, h] at hq
  have hqK : q ∈ K := frontier_relCompactFilledHull_subset hKclosed hqL
  have hqfrontK : q ∈ frontier K := by
    rw [hKclosed.frontier_eq]
    refine ⟨hqK, ?_⟩
    intro hqintK
    exact hqU (interior_mono (subset_relCompactFilledHull K) hqintK)
  obtain ⟨O, hOopen, hqO, hOpre⟩ := hK.local_halfspace q hqfrontK
  refine ⟨O, hOopen, hqO, ?_⟩
  intro x hx
  rcases hx with ⟨hxU, hxO⟩
  by_contra hxK
  have hxKc : x ∈ Kᶜ := hxK
  set C : Set X := connectedComponentIn Kᶜ x
  have hxL : x ∈ L := interior_subset hxU
  have hcomp : IsCompact (closure C) := mem_relCompactFilledHull_iff.mp hxL
  have hCsubL : C ⊆ L := by
    intro y hy
    rw [mem_relCompactFilledHull_iff]
    have hyeq : connectedComponentIn Kᶜ y = C := (connectedComponentIn_eq hy).symm
    rw [hyeq]
    exact hcomp
  have hOsubC : O ∩ Kᶜ ⊆ C := by
    have hxmem : x ∈ O ∩ Kᶜ := ⟨hxO, hxKc⟩
    exact hOpre.subset_connectedComponentIn hxmem inter_subset_right
  have hOsubL : O ⊆ L := by
    intro y hyO
    by_cases hyK : y ∈ K
    · exact subset_relCompactFilledHull K hyK
    · exact hCsubL (hOsubC ⟨hyO, hyK⟩)
  exact hqU ((interior_maximal hOsubL hOopen) hqO)

/-- For a regular value `g`, the one-sided neighbourhood of
`interior (relCompactFilledHull X {g ≤ 0})` lies in `{g < 0}`. -/
theorem exists_open_interior_relCompactFilledHull_subset_neg
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [T2Space X]
    [LocallyConnectedSpace X] {g : X → ℝ}
    (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hK : FilledHullRegularity {x | g x ≤ 0}) {q : X}
    (hq : q ∈ frontier (interior (relCompactFilledHull X {x | g x ≤ 0}))) :
    ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
      interior (relCompactFilledHull X {x | g x ≤ 0}) ∩ O ⊆ {x | g x < 0} := by
  obtain ⟨O, hOopen, hqO, hOsub⟩ :=
    exists_open_interior_relCompactFilledHull_subset (K := {x | g x ≤ 0}) hK hq
  refine ⟨O, hOopen, hqO, ?_⟩
  intro x hx
  have hxintK : x ∈ interior {x | g x ≤ 0} :=
    (interior_maximal hOsub (isOpen_interior.inter hOopen)) hx
  have hxlt : x ∈ {x | g x < 0} := by
    rw [← hreg.interior_setOfPred_le hg.continuous]
    exact hxintK
  exact hxlt

end TauCeti

end

end
