/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Topology.Retraction.FilledHullExhaustion
public import TauCeti.Topology.Retraction.InwardFlow
public import TauCeti.Topology.Retraction.CutOpen
public import TauCeti.Topology.Retraction.AngleSlit
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import Mathlib.Analysis.Complex.Tietze

/-!
# L5 assembly: finite closed covers, per-branch retractions and inward flow

This file packages the L5 assembly in two layers:

* `nonempty_a3Exhaustion_of_finite_closed_covers_with_inwardFlow` builds an `A3Exhaustion` from a
  finite closed cover by sets `Z n i` with piece retractions `r n i : C(Z n i, L n)` fixing `L n`,
  while `InwardFlowData (L n)` supplies the interior simple-connectivity bridge independently.
* `retraction_to_L_of_cutOpenData` and `retraction_to_L_of_angleSlitData` derive such per-branch
  retractions from a cut-open presentation or angle-slit datum on each component.

The geometric construction of the cut/slit presentations themselves is still open; the explicit
retraction hypothesis isolates it from the rest of the assembly.
-/
public section

noncomputable section

open Set Topology
open scoped unitInterval

namespace TauCeti

/-! ## 1. Minimal L5 assembly: explicit per-branch retractions + independent inward flow -/

/-- **L5 assembly with explicit `hRetract`.** The finite closed cover `Z n i` and piece
retractions `r n i : C(Z n i, L n)` fixing `L n` are the minimal geometric input. The bridge
`IsSimplyConnected (L n) → IsSimplyConnected (interior (L n))` is supplied independently by
`InwardFlowData (L n)`, not by the retractions. -/
theorem nonempty_a3Exhaustion_of_finite_closed_covers_with_inwardFlow
    [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    [WeaklyLocallyCompactSpace X]
    [NoncompactSpace X] [SimplyConnectedSpace X]
    (K : CompactExhaustion X) (hKpre : ∀ n, IsPreconnected (K n))
    (hKne : ∀ n, (K n).Nonempty) (p : X) (hp : ∀ n, p ∈ interior (K n))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (r : ∀ n i, C(Z n i, relCompactFilledHull X (K n)))
    (hr : ∀ n i (x : Z n i), (x : X) ∈ relCompactFilledHull X (K n) →
      (r n i x : X) = x)
    (hIntPreconnected : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    (hInward : ∀ n, InwardFlowData (relCompactFilledHull X (K n))) :
    Nonempty (A3Exhaustion X) :=
  nonempty_a3Exhaustion_of_finite_closed_covers K hKpre hKne p hp Z hZclosed hcover hinter r hr
    hIntPreconnected (fun n hSC => (hInward n).isSimplyConnected_interior hSC)

/-- The `A3RetractionExhaustion` version of the same assembly. -/
theorem exists_a3RetractionExhaustion_of_finite_closed_covers_with_inwardFlow
    [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    [WeaklyLocallyCompactSpace X]
    [NoncompactSpace X]
    (K : CompactExhaustion X) (hKpre : ∀ n, IsPreconnected (K n))
    (hKne : ∀ n, (K n).Nonempty) (p : X) (hp : ∀ n, p ∈ interior (K n))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (r : ∀ n i, C(Z n i, relCompactFilledHull X (K n)))
    (hr : ∀ n i (x : Z n i), (x : X) ∈ relCompactFilledHull X (K n) →
      (r n i x : X) = x) :
    ∃ E : A3RetractionExhaustion X, ∀ n, E.stage n = relCompactFilledHull X (K n) :=
  exists_a3RetractionExhaustion_of_finite_closed_covers K hKpre hKne p hp Z hZclosed hcover
    hinter r hr

/-! ## 2. From a cut-open presentation / angle-slit datum to a per-branch retraction -/

/-- **A cut-open presentation on `Z` retracts `Z` onto `frontier Z`, hence onto `L` fixing
`L ∩ Z`.** If `P : CutOpenData Z Y I` has boundary `frontier Z` (and `frontier Z ⊆ L`,
`L ∩ Z ⊆ frontier Z`), then `CutOpenData.exists_retraction` gives `r₀ : C(Z, frontier Z)` fixing
`frontier Z`; composing with the inclusion `frontier Z → L` gives the per-branch retraction
required by L5. -/
theorem retraction_to_L_of_cutOpenData {X Z Y : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace Y] {L : Set X} {ι : Z → X}
    (hι : IsEmbedding ι) (hfront_sub_L : frontier (range ι) ⊆ L)
    (hZL_sub_front : L ∩ range ι ⊆ frontier (range ι))
    (P : CutOpenData Z Y I) (hPboundary : P.boundary = ι ⁻¹' frontier (range ι))
    [NormalSpace Y] :
    ∃ r : C(Z, L), ∀ x : Z, ι x ∈ L → (r x : X) = ι x := by
  have : TietzeExtension I := unitInterval.instTietzeExtension
  obtain ⟨r₀, hr₀⟩ := P.exists_retraction
  let incl : C(frontier (range ι), L) :=
    ⟨fun y => ⟨y.val, hfront_sub_L y.property⟩,
      continuous_subtypeVal.subtype_mk fun y => hfront_sub_L y.property⟩
  -- Map `P.boundary` to `frontier (range ι)` using `ι` and `hPboundary`.
  let e : C(P.boundary, frontier (range ι)) :=
    ⟨fun y => ⟨ι y.val, by
        simpa [hPboundary] using y.property⟩, by
      apply Continuous.subtype_mk
      exact hι.continuous.comp continuous_subtypeVal⟩
  let r : C(Z, L) := incl.comp (e.comp r₀)
  refine ⟨r, fun x hxL => ?_⟩
  have hxrange : ι x ∈ range ι := mem_range_self x
  have hxfront : ι x ∈ frontier (range ι) := hZL_sub_front ⟨hxL, hxrange⟩
  have hxP : x ∈ P.boundary := by
    rw [hPboundary]
    exact hxfront
  have hfix : r₀ x = ⟨x, hxP⟩ := hr₀ ⟨x, hxP⟩
  change (e (r₀ x) : X) = ι x
  rw [hfix]
  rfl

/-- **An `AngleSlitData` on `Z` with boundary `frontier Z` gives a per-branch retraction `Z → L`.**
`AngleSlitData.exists_retraction` (assuming `NormalSpace (AngleCut Z D.angle)`, or
`NormalSpace (Z × I)`) gives `Z → frontier Z`; compose with `frontier Z → L`. -/
theorem retraction_to_L_of_angleSlitData {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {L : Set X} {ι : Z → X}
    (hι : IsEmbedding ι) (hfront_sub_L : frontier (range ι) ⊆ L)
    (hZL_sub_front : L ∩ range ι ⊆ frontier (range ι))
    (D : AngleSlitData Z) (hDb : D.boundary = ι ⁻¹' frontier (range ι))
    [NormalSpace (AngleCut Z D.angle)] :
    ∃ r : C(Z, L), ∀ x : Z, ι x ∈ L → (r x : X) = ι x := by
  obtain ⟨r₀, hr₀⟩ := D.exists_retraction
  let incl : C(frontier (range ι), L) :=
    ⟨fun y => ⟨y.val, hfront_sub_L y.property⟩,
      continuous_subtypeVal.subtype_mk fun y => hfront_sub_L y.property⟩
  let e : C(D.boundary, frontier (range ι)) :=
    ⟨fun y => ⟨ι y.val, by
        simpa [hDb] using y.property⟩, by
      apply Continuous.subtype_mk
      exact hι.continuous.comp continuous_subtypeVal⟩
  refine ⟨incl.comp (e.comp r₀), fun x hxL => ?_⟩
  have hxrange : ι x ∈ range ι := mem_range_self x
  have hxfront : ι x ∈ frontier (range ι) := hZL_sub_front ⟨hxL, hxrange⟩
  have hxP : x ∈ D.boundary := by
    rw [hDb]
    exact hxfront
  have hfix : r₀ x = ⟨x, hxP⟩ := hr₀ ⟨x, hxP⟩
  change (e (r₀ x) : X) = ι x
  rw [hfix]
  rfl

end TauCeti

end

end
