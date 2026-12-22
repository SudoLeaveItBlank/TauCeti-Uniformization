/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import TauCeti.Topology.FilledHullGlue

/-!
# Regular filled-hull exhaustions and the singleton closed cover

This file packages the regular exhaustion available in
`TauCeti.exists_filledHull_open_exhaustion` together with a compatible finite closed cover, so
that the regular-exhaustion and cover inputs of the conditional uniformization theorem reduce to
a single geometric assumption on the complement branches.

## Main definitions and results

* `TauCeti.singletonCover`: the singleton closed cover `Z n () = (interior (L n))ᶜ` of the
  complement of the open filled-hull stages.
* `TauCeti.frontier_compl_interior_eq_frontier` and
  `TauCeti.inter_compl_interior_eq_frontier`: for a closed regular-closed set `L`
  (`closure (interior L) = L`), the frontier of `(interior L)ᶜ` is `frontier L`, and
  `L ∩ (interior L)ᶜ = frontier L`.
* `TauCeti.exists_regularFilledHullExhaustion_with_singletonCover`: a regular filled-hull
  exhaustion `K`, `L`, `g` (with all regularity, connectedness, filled-hull, preconnectedness and
  frontier data) together with the five compatibility conditions for `singletonCover L`.

The proof combines `TauCeti.exists_filledHull_open_exhaustion`,
`TauCeti.filledHullRegularity_of_isRegularValue` and
`TauCeti.closure_interior_relCompactFilledHull`.
-/

public section

noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-- The singleton closed cover `Z n () = (interior (L n))ᶜ` of the complement of the open
filled-hull stages of a compact exhaustion `L`. -/
@[expose]
def singletonCover {X : Type*} [TopologicalSpace X] (L : CompactExhaustion X) :
    ℕ → Unit → Set X :=
  fun n _ => (interior (L n))ᶜ

/-- The frontier of `Z = (interior L)ᶜ` agrees with the frontier of `L` when `L` is closed and
regular closed (`closure (interior L) = L`). -/
theorem frontier_compl_interior_eq_frontier {X : Type*} [TopologicalSpace X] {L : Set X}
    (hLclosed : IsClosed L) (hreg : closure (interior L) = L) :
    frontier ((interior L)ᶜ) = frontier L := by
  have h1 : frontier (interior L) = L \ interior L := by
    rw [← closure_sdiff_interior (interior L), hreg, interior_interior]
  have h2 : frontier L = L \ interior L := by
    rw [← closure_sdiff_interior L, hLclosed.closure_eq]
  rw [frontier_compl, h1, h2]

/-- For a closed set `L`, `L ∩ (interior L)ᶜ = frontier L`. -/
theorem inter_compl_interior_eq_frontier {X : Type*} [TopologicalSpace X] {L : Set X}
    (hLclosed : IsClosed L) :
    L ∩ (interior L)ᶜ = frontier L := by
  have h2 : frontier L = L \ interior L := by
    rw [← closure_sdiff_interior L, hLclosed.closure_eq]
  rw [h2, Set.sdiff_eq]

section GeneralManifold

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [SigmaCompactSpace X] [PreconnectedSpace X] [NoncompactSpace X]

omit [SigmaCompactSpace X] [PreconnectedSpace X] [NoncompactSpace X] in
/-- **Compatibility of the singleton closed cover.** For a regular sublevel exhaustion `K` with
`K n = {g n ≤ 0}` (0 regular, `p` in the interior of every stage, stages connected) and
`L n = relCompactFilledHull X (K n)`, the singleton cover `singletonCover L` satisfies all five
compatibility conditions of the conditional final chain. -/
theorem singletonCover_compat (p : X) {K L : CompactExhaustion X}
    (g : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n)) :
    (∀ n i, IsClosed (singletonCover L n i)) ∧
    (∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ singletonCover L n i) ∧
    (∀ n i j, i ≠ j → singletonCover L n i ∩ singletonCover L n j ⊆
      relCompactFilledHull X (K n)) ∧
    (∀ n i, frontier (range (Subtype.val : ↥(singletonCover L n i) → X)) ⊆
      relCompactFilledHull X (K n)) ∧
    (∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(singletonCover L n i) → X) ⊆
      frontier (range (Subtype.val : ↥(singletonCover L n i) → X))) := by
  classical
  have : LocallyConnectedSpace X := by
    have : LocallyPathConnectedSpace X := I.locallyPathConnectedSpace_of_chartedSpace X
    infer_instance
  have hKclosed : ∀ n, IsClosed (K n) := fun n => by
    rw [(hK n).2.1]
    exact isClosed_le (g n).contMDiff.continuous continuous_const
  have hfrontK : ∀ n, frontier (L n) ⊆ K n := fun n => by
    rw [hL n]
    exact frontier_relCompactFilledHull_subset (hKclosed n)
  have hLclosed : ∀ n, IsClosed (L n) := fun n => (L.isCompact n).isClosed
  have hreg : ∀ n, closure (interior (L n)) = L n := by
    intro n
    have hKset : K n = {x : X | g n x ≤ 0} := (hK n).2.1
    have hKpre : IsPreconnected {x : X | g n x ≤ 0} := by
      rw [← hKset]
      exact (hK n).2.2.2.1.isPreconnected
    have hKne : (interior {x : X | g n x ≤ 0}).Nonempty := by
      rw [← hKset]
      exact ⟨p, (hK n).2.2.1⟩
    have hFr : FilledHullRegularity (X := X) {x : X | g n x ≤ 0} :=
      filledHullRegularity_of_isRegularValue (g n).contMDiff (hK n).1 hKpre hKne
    rw [hL n, hKset]
    exact closure_interior_relCompactFilledHull hFr
  have hfront_eq : ∀ n, frontier ((interior (L n))ᶜ) = frontier (L n) := fun n =>
    frontier_compl_interior_eq_frontier (hLclosed n) (hreg n)
  have hinter_eq : ∀ n, L n ∩ (interior (L n))ᶜ = frontier (L n) := fun n =>
    inter_compl_interior_eq_frontier (hLclosed n)
  have hZclosed : ∀ n i, IsClosed (singletonCover L n i) :=
    fun n _ => isOpen_interior.isClosed_compl
  have hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨
      ∃ i, x ∈ singletonCover L n i := by
    intro n x
    by_cases hx : x ∈ L n
    · exact Or.inl (by rw [← hL n]; exact hx)
    · refine Or.inr ⟨(), ?_⟩
      change x ∈ (interior (L n))ᶜ
      intro hxint
      exact hx (interior_subset hxint)
  have hinter : ∀ n i j, i ≠ j → singletonCover L n i ∩ singletonCover L n j ⊆
      relCompactFilledHull X (K n) := by
    intro n i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(singletonCover L n i) → X)) ⊆
      relCompactFilledHull X (K n) := by
    intro n i
    change frontier (range (Subtype.val : ↥((interior (L n))ᶜ) → X)) ⊆
      relCompactFilledHull X (K n)
    rw [Subtype.range_coe, hfront_eq n]
    exact (hfrontK n).trans (subset_relCompactFilledHull (K n))
  have hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(singletonCover L n i) → X) ⊆
      frontier (range (Subtype.val : ↥(singletonCover L n i) → X)) := by
    intro n i
    change relCompactFilledHull X (K n) ∩
        range (Subtype.val : ↥((interior (L n))ᶜ) → X) ⊆
      frontier (range (Subtype.val : ↥((interior (L n))ᶜ) → X))
    rw [Subtype.range_coe, hfront_eq n, ← hL n, ← hinter_eq n]
  exact ⟨hZclosed, hcover, hinter, hfront_sub_L, hZL_sub_front⟩

/-- **Regular filled-hull exhaustion plus the singleton closed cover.**
All regular-exhaustion and cover fields of the conditional uniformization theorem are produced
here, with `Z = singletonCover L`. The extra tuple `(∀ n, IsConnected (L n) ∧ p ∈ interior (L n)
∧ frontier (L n) ⊆ K n)` records the filled-hull geometry of the stages. -/
theorem exists_regularFilledHullExhaustion_with_singletonCover (p : X) :
    ∃ (K L : CompactExhaustion X) (g : ℕ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      (∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = relCompactFilledHull X (K n)) ∧
      (∀ n, IsPreconnected (interior (L n))) ∧
      (∀ n, IsConnected (L n) ∧ p ∈ interior (L n) ∧ frontier (L n) ⊆ K n) ∧
      (∀ n i, IsClosed (singletonCover L n i)) ∧
      (∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ singletonCover L n i) ∧
      (∀ n i j, i ≠ j → singletonCover L n i ∩ singletonCover L n j ⊆
        relCompactFilledHull X (K n)) ∧
      (∀ n i, frontier (range (Subtype.val : ↥(singletonCover L n i) → X)) ⊆
        relCompactFilledHull X (K n)) ∧
      (∀ n i, relCompactFilledHull X (K n) ∩
        range (Subtype.val : ↥(singletonCover L n i) → X) ⊆
        frontier (range (Subtype.val : ↥(singletonCover L n i) → X))) := by
  classical
  obtain ⟨K, L, g, hK, hL, hLpre, hLconn, -⟩ :=
    exists_filledHull_open_exhaustion (I := I) (M := X) p
  exact ⟨K, L, g, hK, hL, hLpre, hLconn, singletonCover_compat p g hK hL⟩

end GeneralManifold

end TauCeti

end

end
