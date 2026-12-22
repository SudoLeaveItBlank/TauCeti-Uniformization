/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledHullExhaustion
public import TauCeti.Topology.Retraction.Exhaustion

/-!
# From a filled-hull retraction exhaustion to the topological A3 exhaustion

The Anghel–Stan construction produces compact filled hulls `L n` and retractions of the ambient
space onto `L n`. This file assembles that data into a closed-stage `A3RetractionExhaustion` and
then applies `A3RetractionExhaustion.toA3Exhaustion` to obtain the open-stage topological
`A3Exhaustion` with stages `interior (L n)`.

Exactly two hypotheses about the interiors of the filled hulls are not supplied by the topological
hole-filling step and are kept explicit:

* `hIntPreconnected : ∀ n, IsPreconnected (interior (L n))` — part of the regular-domain
  structure of filled hulls;
* `hIntSimplyConnected : ∀ n, IsSimplyConnected (L n) → IsSimplyConnected (interior (L n))` — the
  bridge from simple connectivity of the compact filled hulls (obtained from the retractions) to
  their open interiors.

All other fields of `A3Exhaustion` — openness, compactness of closures, nonemptiness of frontiers,
strict nestedness, coverage and the base point — are derived.

## Main results

* `TauCeti.exists_a3RetractionExhaustion_of_filledHull`: the closed-stage
  `A3RetractionExhaustion` of the filled hulls, from retractions onto the filled hulls fixing them,
  with the stage identification `E.stage n = relCompactFilledHull X (K n)` exposed.
* `TauCeti.nonempty_a3Exhaustion_of_filledHull`: from a compact exhaustion `K` with preconnected
  nonempty stages, a base point in every stage interior, retractions onto the filled hulls
  `relCompactFilledHull X (K n)` fixing them, and the two interior bridge hypotheses, one obtains
  an `A3Exhaustion` of `X`.
* `TauCeti.exists_a3RetractionExhaustion_of_finite_closed_covers`: the L5 assembly, where each
  stage retraction onto a filled hull is assembled from finitely many closed pieces covering the
  stage and meeting pairwise inside it, via
  `exists_retraction_of_finite_closed_components_of_inter_eq`.
* `TauCeti.nonempty_a3Exhaustion_of_finite_closed_covers`: the combined L5-to-A3 assembly from
  finite closed covers, with the two interior bridge hypotheses explicit.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- **Filled-hull closed retraction exhaustion.** Let `X` be a noncompact, preconnected, locally
connected, weakly locally compact Hausdorff space, `K` a compact exhaustion with preconnected
nonempty stages, `p` a point in the interior of every stage, and `r n` a continuous retraction of
`X` onto the filled hull `relCompactFilledHull X (K n)` fixing it pointwise. Then the filled hulls
`relCompactFilledHull X (K n)`, together with the retractions `r n`, form an
`A3RetractionExhaustion X` with base point `p`. -/
theorem exists_a3RetractionExhaustion_of_filledHull [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    (K : CompactExhaustion X)
    (hKpre : ∀ n, IsPreconnected (K n)) (hKne : ∀ n, (K n).Nonempty) (p : X)
    (hp : ∀ n, p ∈ interior (K n))
    (r : ∀ n, C(X, relCompactFilledHull X (K n)))
    (hr : ∀ n (x : relCompactFilledHull X (K n)), r n x = x) :
    ∃ E : A3RetractionExhaustion X, ∀ n, E.stage n = relCompactFilledHull X (K n) := by
  have hfill := filledHull_exhaustion_of_compactExhaustion K hKpre hKne p hp
  have hcover : ∀ x : X, ∃ n, x ∈ relCompactFilledHull X (K n) := by
    intro x
    obtain ⟨m, hm⟩ := K.exists_mem x
    exact ⟨m, subset_relCompactFilledHull (K m) hm⟩
  refine ⟨
    { stage := fun n => relCompactFilledHull X (K n)
      isClosed := fun n => (hfill n).1.isClosed
      isCompact := fun n => (hfill n).1
      isPreconnected := fun n => (hfill n).2.1.isPreconnected
      nested := fun n => (hfill n).2.2.2.1
      covering := hcover
      retract := r
      retract_apply := hr
      basepoint := p
      basepoint_mem := (hfill 0).2.2.1 }, fun _ => rfl⟩

/-- **Filled-hull retraction exhaustion to `A3Exhaustion`.** Let `X` be a simply connected
noncompact, preconnected, locally connected, weakly locally compact Hausdorff space, `K` a compact
exhaustion with preconnected nonempty stages, `p` a point in the interior of every stage, and
`r n` a continuous retraction of `X` onto the filled hull `relCompactFilledHull X (K n)` fixing it
pointwise. If the interiors of the filled hulls are preconnected and simple connectivity of each
filled hull passes to its interior, then `X` admits an `A3Exhaustion` with stages
`interior (relCompactFilledHull X (K n))` and base point `p`. -/
theorem nonempty_a3Exhaustion_of_filledHull [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    [SimplyConnectedSpace X] (K : CompactExhaustion X)
    (hKpre : ∀ n, IsPreconnected (K n)) (hKne : ∀ n, (K n).Nonempty) (p : X)
    (hp : ∀ n, p ∈ interior (K n))
    (r : ∀ n, C(X, relCompactFilledHull X (K n)))
    (hr : ∀ n (x : relCompactFilledHull X (K n)), r n x = x)
    (hIntPreconnected : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (relCompactFilledHull X (K n)) →
      IsSimplyConnected (interior (relCompactFilledHull X (K n)))) :
    Nonempty (A3Exhaustion X) := by
  obtain ⟨E, hE⟩ := exists_a3RetractionExhaustion_of_filledHull K hKpre hKne p hp r hr
  refine A3RetractionExhaustion.nonempty_a3Exhaustion E ?_ ?_
  · intro n
    rw [hE n]
    exact hIntPreconnected n
  · intro n hSC
    rw [hE n] at hSC ⊢
    exact hIntSimplyConnected n hSC

/-- **L5 assembly of the filled-hull retraction exhaustion from finite closed covers.** Let `Z n i`
be finitely many closed sets which, together with the filled hull
`relCompactFilledHull X (K n)`, cover `X`, meet pairwise inside the filled hull, and each retract
onto the filled hull fixing it pointwise. Then the filled hulls carry an
`A3RetractionExhaustion X`, with the stage identification exposed. -/
theorem exists_a3RetractionExhaustion_of_finite_closed_covers [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    (K : CompactExhaustion X) (hKpre : ∀ n, IsPreconnected (K n))
    (hKne : ∀ n, (K n).Nonempty) (p : X) (hp : ∀ n, p ∈ interior (K n))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (r : ∀ n i, C(Z n i, relCompactFilledHull X (K n)))
    (hr : ∀ n i (x : Z n i), (x : X) ∈ relCompactFilledHull X (K n) →
      (r n i x : X) = x) :
    ∃ E : A3RetractionExhaustion X, ∀ n, E.stage n = relCompactFilledHull X (K n) := by
  have hfill := filledHull_exhaustion_of_compactExhaustion K hKpre hKne p hp
  have hρ : ∀ n, ∃ ρ : C(X, relCompactFilledHull X (K n)),
      ∀ x : relCompactFilledHull X (K n), ρ x = x := fun n =>
    exists_retraction_of_finite_closed_components_of_inter_eq
      (hfill n).1.isClosed (Z n) (hZclosed n) (hcover n) (hinter n) (r n) (hr n)
  choose ρ hρfix using hρ
  exact exists_a3RetractionExhaustion_of_filledHull K hKpre hKne p hp ρ hρfix

/-- **Combined L5-to-A3 assembly.** In a simply connected noncompact, preconnected, locally
connected, weakly locally compact Hausdorff space, a compact exhaustion `K` with preconnected
nonempty stages and base point `p` in every stage interior, together with finite closed covers
`Z n i` of the stages and retractions of each piece onto the corresponding filled hull fixing it,
and the two explicit interior bridge hypotheses, produces an `A3Exhaustion` of `X`. -/
theorem nonempty_a3Exhaustion_of_finite_closed_covers [T2Space X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]
    [SimplyConnectedSpace X] (K : CompactExhaustion X)
    (hKpre : ∀ n, IsPreconnected (K n)) (hKne : ∀ n, (K n).Nonempty) (p : X)
    (hp : ∀ n, p ∈ interior (K n)) {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (r : ∀ n i, C(Z n i, relCompactFilledHull X (K n)))
    (hr : ∀ n i (x : Z n i), (x : X) ∈ relCompactFilledHull X (K n) →
      (r n i x : X) = x)
    (hIntPreconnected : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (relCompactFilledHull X (K n)) →
      IsSimplyConnected (interior (relCompactFilledHull X (K n)))) :
    Nonempty (A3Exhaustion X) := by
  obtain ⟨E, hE⟩ :=
    exists_a3RetractionExhaustion_of_finite_closed_covers K hKpre hKne p hp Z hZclosed hcover
      hinter r hr
  refine A3RetractionExhaustion.nonempty_a3Exhaustion E ?_ ?_
  · intro n
    rw [hE n]
    exact hIntPreconnected n
  · intro n hSC
    rw [hE n] at hSC ⊢
    exact hIntSimplyConnected n hSC

end TauCeti
