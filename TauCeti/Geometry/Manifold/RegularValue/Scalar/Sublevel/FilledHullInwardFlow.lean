/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Bicollar
public import TauCeti.Geometry.Manifold.Boundary.Collar.InwardFlow
public import TauCeti.Topology.Retraction.InwardFlow
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullCollar
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullOneSided

/-!
# Inward flow data on regular filled-hull stages

For a compact exhaustion `K` of a boundaryless manifold and smooth defining functions `g n` with
`K n = {g n ≤ 0}` and regular value `0`, the open filled-hull stages `L n = relCompactFilledHull X
(K n)` admit `InwardFlowData` whenever `interior (L n)` is one-sided near its frontier. The proof
combines the global collar of the frontier with the collar-to-inward-flow construction.
-/
public section

noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- One-sidedness of `interior (relCompactFilledHull X {g ≤ 0})` at its frontier, derived from
regularity of `g` and connectedness/nonempty interior of the sublevel. -/
theorem oneSided_of_isRegularValue
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM ∞ X] [T2Space X]
    [LocallyConnectedSpace X] {g : X → ℝ}
    (hg : ContMDiff IM 𝓘(ℝ) ∞ g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hKpre : IsPreconnected {x | g x ≤ 0}) (hKne : (interior {x | g x ≤ 0}).Nonempty) :
    ∀ q ∈ frontier (relCompactFilledHull X {x | g x ≤ 0}),
      ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull X {x | g x ≤ 0}) ∩ O ⊆ {x | g x < 0} := by
  intro q hq
  have hFr : FilledHullRegularity {x | g x ≤ 0} :=
    filledHullRegularity_of_isRegularValue hg hreg hKpre hKne
  have hq' : q ∈ frontier (interior (relCompactFilledHull X {x | g x ≤ 0})) := by
    rwa [frontier_interior_relCompactFilledHull hFr]
  exact exists_open_interior_relCompactFilledHull_subset_neg (hg.of_le (by simp)) hreg hFr hq'

/-! ## 1. A single regular filled-hull stage -/

/-- **B1 for one stage.** Given a compact exhaustion `K`, `L` with `L n = relCompactFilledHull X
(K n)`, a `C^∞` family `g` with `K n = {g n ≤ 0}`, `0` regular, and one-sidedness of
`interior (relCompactFilledHull X (K n))` near its frontier, every stage `L n` carries
`InwardFlowData (L n)`.

Proof: `K n` is compact, so `{g n = 0} ⊆ K n` is compact;
`isCollared_frontierToL_relCompactFilledHull` gives a collar of
`frontier (L n)` inside `L n`; `inwardFlowDataOfCollar` converts it to `InwardFlowData (L n)`. -/
noncomputable def inwardFlowDataOfRegularFilledHullStage
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (K L : CompactExhaustion X) (g : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (hKset : ∀ n, K n = {x | g n x ≤ 0})
    (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0)
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hOneSide : ∀ n, ∀ q ∈ frontier (relCompactFilledHull X (K n)),
      ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull X (K n)) ∩ O ⊆ {x | g n x < 0})
    (n : ℕ) :
    InwardFlowData (L n) := by
  classical
  haveI : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  haveI : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace H X
  have hLclosed0 : IsClosed (relCompactFilledHull X {x | g n x ≤ 0}) :=
    isClosed_relCompactFilledHull (isClosed_le (g n).contMDiff.continuous continuous_const)
  have hLcompact0 : IsCompact (relCompactFilledHull X {x | g n x ≤ 0}) := by
    have hL_eq : relCompactFilledHull X {x | g n x ≤ 0} = L n := by
      rw [hL n, ← hKset n]
    rw [hL_eq]
    exact L.isCompact n
  have hlevel : IsCompact {x : X | g n x = 0} := by
    refine (K.isCompact n).of_isClosed_subset
      (isClosed_eq (g n).contMDiff.continuous continuous_const) ?_
    intro x hx
    rw [hKset n]
    exact le_of_eq hx
  have hOneSide' : ∀ q ∈ frontier (relCompactFilledHull X {x | g n x ≤ 0}),
      ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull X {x | g n x ≤ 0}) ∩ O ⊆ {x | g n x < 0} := by
    intro q hq
    have hqK : q ∈ frontier (relCompactFilledHull X (K n)) := by
      simpa [hKset n] using hq
    have h := hOneSide n q hqK
    simpa [hKset n] using h
  have hcol0 : IsCollared (frontierToL' hLclosed0) :=
    isCollared_frontierToL_relCompactFilledHull
      (IM := I) (M := X) (g := ⇑(g n))
      ((g n).contMDiff.of_le (by simp)) (hreg n) hlevel hOneSide'
  -- Identify `frontierToL'` (local copy) with `frontierToL` (from `Collar/InwardFlow.lean`).
  have hfun : frontierToL hLclosed0 = frontierToL' hLclosed0 := by
    funext x
    apply Subtype.ext
    rfl
  have hcol : IsCollared (frontierToL hLclosed0) := by
    rw [hfun]
    exact hcol0
  have hIF0 : InwardFlowData (relCompactFilledHull X {x | g n x ≤ 0}) :=
    inwardFlowDataOfCollar hLcompact0 hLclosed0 hcol
  -- Rewrite the stage identification.
  have hEq : L n = relCompactFilledHull X {x | g n x ≤ 0} := by
    rw [hL n, hKset n]
  rwa [hEq]

/-- Existence form of `inwardFlowDataOfRegularFilledHullStage`, kept under the historical name
`inwardFlowData_of_regularFilledHull_stage`. -/
theorem inwardFlowData_of_regularFilledHull_stage
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (K L : CompactExhaustion X) (g : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (hKset : ∀ n, K n = {x | g n x ≤ 0})
    (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0)
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hOneSide : ∀ n, ∀ q ∈ frontier (relCompactFilledHull X (K n)),
      ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull X (K n)) ∩ O ⊆ {x | g n x < 0})
    (n : ℕ) :
    Nonempty (InwardFlowData (L n)) :=
  ⟨inwardFlowDataOfRegularFilledHullStage K L g hKset hreg hL hOneSide n⟩
/-! ## 2. The open exhaustion with `InwardFlowData` -/

/-- **L5 B1 instantiation for the A4 regular filled-hull exhaustion.** Assuming the one-sidedness
interface `hOneSide` (to be discharged by the public version of
`exists_open_interior_relCompactFilledHull_subset_neg` from `LocalBarrierAssembly.lean`), the
open filled-hull exhaustion of `exists_filledHull_open_exhaustion` has `InwardFlowData` on every
stage, with all its original fields retained. -/
theorem exists_filledHull_open_exhaustion_with_inwardFlow
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [SigmaCompactSpace X] [PreconnectedSpace X] [NoncompactSpace X]
    (p : X)
    (hOneSide : ∀ (K' : CompactExhaustion X) (g' : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      (∀ n, K' n = {x | g' n x ≤ 0}) →
      (∀ n, IsRegularValue I 𝓘(ℝ) (g' n) 0) →
      ∀ n, ∀ q ∈ frontier (relCompactFilledHull X (K' n)),
        ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
          interior (relCompactFilledHull X (K' n)) ∩ O ⊆ {x | g' n x < 0}) :
    ∃ (K L : CompactExhaustion X) (g : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      (∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = relCompactFilledHull X (K n)) ∧
      (∀ n, IsPreconnected (interior (L n))) ∧
      (∀ n, IsConnected (L n) ∧ p ∈ interior (L n) ∧ frontier (L n) ⊆ K n) ∧
      (∀ n, ∀ x, x ∉ L n → ¬IsCompact (closure (connectedComponentIn (L n)ᶜ x))) ∧
      (∀ n, Nonempty (InwardFlowData (L n))) := by
  classical
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace H X
  obtain ⟨K, L, g, hK, hL, hLpre, hLcomp, hLnoncomp⟩ :=
    exists_filledHull_open_exhaustion (I := I) (M := X) p
  refine ⟨K, L, g, hK, hL, hLpre, hLcomp, hLnoncomp, ?_⟩
  intro n
  exact ⟨inwardFlowDataOfRegularFilledHullStage K L g
    (fun n => (hK n).2.1) (fun n => (hK n).1) hL
    (fun n q hq => hOneSide K g (fun n => (hK n).2.1) (fun n => (hK n).1) n q hq) n⟩

/-! ## 3. Discharging `hOneSide` once the helper is public -/

/-- **Conditional discharge of `hOneSide`.** If v10 exposes a public lemma of the shape
`oneSided : ∀ (g : X → ℝ), ContMDiff I 𝓘(ℝ) 1 g → IsRegularValue I 𝓘(ℝ) g 0 →
  FilledHullRegularity {g ≤ 0} → ∀ q ∈ frontier (relCompactFilledHull X {g ≤ 0}), ...`,
then `hOneSide` for any regular exhaustion is immediate (the A4 exhaustion gives
`FilledHullRegularity {g n ≤ 0}` via `filledHullRegularity_of_isRegularValue`). We record the
exact shape needed. -/
theorem hOneSide_of_public_oneSided
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (K' : CompactExhaustion X) (g' : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (hKset : ∀ n, K' n = {x | g' n x ≤ 0})
    (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) (g' n) 0)
    (hKpre : ∀ n, IsPreconnected {x : X | g' n x ≤ 0})
    (hKne : ∀ n, (interior {x : X | g' n x ≤ 0}).Nonempty)
    (hpub : ∀ (g : X → ℝ), ContMDiff I 𝓘(ℝ) 1 g → IsRegularValue I 𝓘(ℝ) g 0 →
      FilledHullRegularity {x : X | g x ≤ 0} →
      ∀ q ∈ frontier (relCompactFilledHull X {x | g x ≤ 0}), ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull X {x | g x ≤ 0}) ∩ O ⊆ {x | g x < 0})
    (n : ℕ) (q : X) (hq : q ∈ frontier (relCompactFilledHull X (K' n))) :
    ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
      interior (relCompactFilledHull X (K' n)) ∩ O ⊆ {x | g' n x < 0} := by
  have hg1 : ContMDiff I 𝓘(ℝ) 1 (g' n) := (g' n).contMDiff.of_le (by simp)
  have hFr : FilledHullRegularity {x : X | g' n x ≤ 0} :=
    filledHullRegularity_of_isRegularValue (g := ⇑(g' n)) (g' n).contMDiff (hreg n)
      (hKpre n) (hKne n)
  have h := hpub (g' n) hg1 (hreg n) hFr q (by simpa [hKset n] using hq)
  simpa [hKset n] using h

/-! ## 4. Unconditional A4 exhaustion with inward flow -/

/-- **Unconditional A4 exhaustion with `InwardFlowData`.** For a noncompact, preconnected,
finite-dimensional Hausdorff sigma-compact smooth manifold without boundary, the open filled-hull
exhaustion has `InwardFlowData` on every stage, with all exhaustion fields retained. The
one-sidedness hypothesis is discharged from `FilledHullOneSided` via
`filledHullRegularity_of_isRegularValue`, using the connectedness of the exhaustion stages. -/
theorem exists_filledHull_open_exhaustion_with_inwardFlow_of_regularValue
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [SigmaCompactSpace X] [PreconnectedSpace X] [NoncompactSpace X]
    (p : X) :
    ∃ (K L : CompactExhaustion X) (g : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      (∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = relCompactFilledHull X (K n)) ∧
      (∀ n, IsPreconnected (interior (L n))) ∧
      (∀ n, IsConnected (L n) ∧ p ∈ interior (L n) ∧ frontier (L n) ⊆ K n) ∧
      (∀ n, ∀ x, x ∉ L n → ¬IsCompact (closure (connectedComponentIn (L n)ᶜ x))) ∧
      (∀ n, Nonempty (InwardFlowData (L n))) := by
  classical
  have : LocallyPathConnectedSpace X := I.locallyPathConnectedSpace_of_chartedSpace X
  obtain ⟨K, L, g, hK, hL, hLpre, hLcomp, hLnoncomp⟩ :=
    exists_filledHull_open_exhaustion (I := I) (M := X) p
  have hOneSideAll : ∀ n, ∀ q ∈ frontier (relCompactFilledHull X (K n)),
      ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull X (K n)) ∩ O ⊆ {x | g n x < 0} := by
    intro n q hq
    have hKpre : IsPreconnected {x | g n x ≤ 0} := by
      rw [← (hK n).2.1]
      exact (hK n).2.2.2.1.isPreconnected
    have hKne : (interior {x | g n x ≤ 0}).Nonempty := by
      rw [← (hK n).2.1]
      exact ⟨p, (hK n).2.2.1⟩
    have hq' : q ∈ frontier (relCompactFilledHull X {x | g n x ≤ 0}) := by
      simpa [(hK n).2.1] using hq
    have h := oneSided_of_isRegularValue (IM := I) (g := g n) (g n).contMDiff
      (hK n).1 hKpre hKne q hq'
    simpa [(hK n).2.1] using h
  refine ⟨K, L, g, hK, hL, hLpre, hLcomp, hLnoncomp, ?_⟩
  intro n
  exact ⟨inwardFlowDataOfRegularFilledHullStage K L g
    (fun n => (hK n).2.1) (fun n => (hK n).1) hL hOneSideAll n⟩

end TauCeti

end

end
