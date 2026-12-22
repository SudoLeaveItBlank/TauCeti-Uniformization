/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.L5Assembly
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInwardFlow

/-!
# L5 assembly from a regular filled-hull exhaustion

This file connects the unconditional inward-flow construction on regular filled-hull stages with
the finite-closed-cover A3 assembly. The per-branch retractions are kept as an explicit hypothesis
`hRetract`; the inward-flow bridge is discharged from the regularity and connectedness of the
regular exhaustion.

## Main results

* `TauCeti.nonempty_a3Exhaustion_of_regularFilledHull_with_retractions`: a regular filled-hull
  exhaustion with an explicit finite closed cover by sets `Z n i` and per-branch retractions onto
  the filled hull produces an `A3Exhaustion`.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- **L5 assembly from a regular filled-hull exhaustion with explicit per-branch retractions.**
Given a regular exhaustion `K` with defining smooth functions `g`, its filled-hull stages
`relCompactFilledHull X (K n)` admit inward-flow data (discharged here from
`filledHullRegularity_of_isRegularValue` and the one-sidedness helper). If finitely many closed
sets `Z n i` cover the space together with the filled hull, meet pairwise inside the filled hull,
and each `Z n i` retracts onto the filled hull fixing the intersection, then `X` admits an
`A3Exhaustion`. -/
theorem nonempty_a3Exhaustion_of_regularFilledHull_with_retractions
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [NoncompactSpace X]
    [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hRetract : ∀ n i, ∃ r : C(Z n i, relCompactFilledHull X (K n)),
      ∀ x : Z n i, (x : X) ∈ relCompactFilledHull X (K n) → (r x : X) = x) :
    Nonempty (A3Exhaustion X) := by
  classical
  have : LocallyPathConnectedSpace X := I.locallyPathConnectedSpace_of_chartedSpace X
  choose r hr using hRetract
  have hKpre : ∀ n, IsPreconnected (K n) := fun n => (hK n).2.2.2.1.isPreconnected
  have hKne : ∀ n, (K n).Nonempty := fun n => ⟨p, interior_subset (hK n).2.2.1⟩
  have hp : ∀ n, p ∈ interior (K n) := fun n => (hK n).2.2.1
  have hOneSideAll : ∀ n, ∀ q ∈ frontier (relCompactFilledHull X (K n)),
      ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull X (K n)) ∩ O ⊆ {x | g n x < 0} := by
    intro n q hq
    have hKpre' : IsPreconnected {x | g n x ≤ 0} := by
      rw [← (hK n).2.1]
      exact (hK n).2.2.2.1.isPreconnected
    have hKne' : (interior {x | g n x ≤ 0}).Nonempty := by
      rw [← (hK n).2.1]
      exact ⟨p, (hK n).2.2.1⟩
    have hq' : q ∈ frontier (relCompactFilledHull X {x | g n x ≤ 0}) := by
      simpa [(hK n).2.1] using hq
    have h := oneSided_of_isRegularValue (IM := I) (g := g n) (g n).contMDiff
      (hK n).1 hKpre' hKne' q hq'
    simpa [(hK n).2.1] using h
  have hInward : ∀ n, InwardFlowData (relCompactFilledHull X (K n)) := by
    intro n
    have hIn := inwardFlowDataOfRegularFilledHullStage K L g
      (fun n => (hK n).2.1) (fun n => (hK n).1) hL hOneSideAll n
    simpa [hL n] using hIn
  exact nonempty_a3Exhaustion_of_finite_closed_covers_with_inwardFlow
    K hKpre hKne p hp Z hZclosed hcover hinter r hr hLpre hInward

/-- **L5 assembly from per-branch `CutOpenData`.** Each closed branch `Z n i` is presented as an
image of its subtype via `Subtype.val`, equipped with a `CutOpenData` whose boundary is the
frontier of that image; the branch retractions supplied by `CutOpenData.exists_retraction` are
then fed into the regular filled-hull assembly. The cut constructions are explicit hypotheses, so
the remaining geometric content (producing the `CutOpenData` on each branch) is isolated. -/
theorem nonempty_a3Exhaustion_of_regularFilledHull_with_cutOpenData
    {E H : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM ∞ X]
    [T2Space X] [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [NoncompactSpace X]
    [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮IM, X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue IM 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    {Y : ℕ → ι → Type} [∀ n i, TopologicalSpace (Y n i)] [∀ n i, NormalSpace (Y n i)]
    (P : ∀ n i, CutOpenData ↥(Z n i) (Y n i) unitInterval)
    (hPboundary : ∀ n i, (P n i).boundary =
      (Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X))) :
    Nonempty (A3Exhaustion X) := by
  have hRetract : ∀ n i, ∃ r : C(Z n i, relCompactFilledHull X (K n)),
      ∀ x : Z n i, (x : X) ∈ relCompactFilledHull X (K n) → (r x : X) = x := by
    intro n i
    exact @retraction_to_L_of_cutOpenData X ↥(Z n i) (Y n i)
      inferInstance inferInstance inferInstance (relCompactFilledHull X (K n))
      (Subtype.val : ↥(Z n i) → X) IsEmbedding.subtypeVal
      (hfront_sub_L n i) (hZL_sub_front n i) (P n i) (hPboundary n i)
      inferInstance
  exact nonempty_a3Exhaustion_of_regularFilledHull_with_retractions
    p K L g hK hL hLpre Z hZclosed hcover hinter hRetract

end TauCeti

end

end
