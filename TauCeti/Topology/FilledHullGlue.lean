/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.BoundaryLoop
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Topology.ConnectedComponents
public import TauCeti.Topology.FilledHullExhaustion
public import TauCeti.Topology.FilledHullInterior

/-!
# Glue lemmas for filled-hull decompositions

Small topological glue lemmas used to assemble the L2 boundary decomposition and the L5 finite
closed-cover argument:

* `TauCeti.finite_connectedComponents_clopen_subset`: a clopen subset of a space with finitely many
  connected components has finitely many connected components.
* `TauCeti.closure_connectedComponentIn_inter_subset`: closures of distinct complementary components
  meet only in the omitted set, with the `relCompactFilledHull` specialization.
* `TauCeti.closure_interior_relCompactFilledHull`: the filled hull of a `FilledHullRegularity` set
  is the closure of its interior.
* `TauCeti.closure_connectedComponentIn_inter_relCompactFilledHull_eq_frontier`: the closure of a
  complementary component meets the filled hull exactly in its frontier.
* `TauCeti.finite_connectedComponents_compl_relCompactFilledHull`: finitely many complementary
  components of a compact filled hull.

## Main results

* `TauCeti.finite_connectedComponents_clopen_subset`
* `TauCeti.closure_connectedComponentIn_inter_subset`
* `TauCeti.closure_connectedComponentIn_inter_subset_relCompactFilledHull`
* `TauCeti.closure_interior_relCompactFilledHull`
* `TauCeti.closure_connectedComponentIn_inter_relCompactFilledHull_eq_frontier`
* `TauCeti.finite_connectedComponents_compl_relCompactFilledHull`
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

/-! ## 1. Finite connected components of a clopen subset -/

/-- **Finite connected components of a clopen subset.** If `S` is clopen in a space with finitely
many connected components, then `S` has finitely many connected components. The clopen hypothesis
makes the components of `S` components of the ambient space, so the inclusion `S → Y` induces an
injection on connected components. -/
theorem finite_connectedComponents_clopen_subset {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsClopen S) (hfin : Finite (ConnectedComponents Y)) :
    Finite (ConnectedComponents S) := by
  have : Finite (ConnectedComponents Y) := hfin
  -- Inclusion `S → Y` induces a map on connected components.
  let φ : ConnectedComponents S → ConnectedComponents Y :=
    (continuous_subtypeVal : Continuous (Subtype.val : S → Y)).connectedComponentsMap
  have hφ_inj : Function.Injective φ := by
    intro c d hcd
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    have hφx : φ (ConnectedComponents.mk x) = (x.val : ConnectedComponents Y) :=
      Continuous.connectedComponentsMap_mk continuous_subtypeVal x
    have hφy : φ (ConnectedComponents.mk y) = (y.val : ConnectedComponents Y) :=
      Continuous.connectedComponentsMap_mk continuous_subtypeVal y
    have hxy : (x.val : ConnectedComponents Y) = (y.val : ConnectedComponents Y) := by
      rw [← hφx, ← hφy]
      exact hcd
    rw [ConnectedComponents.coe_eq_coe'] at hxy
    -- Components of a clopen subset are ambient components:
    -- `connectedComponentIn S y.val = connectedComponent y.val`.
    have hy : connectedComponent y.val = connectedComponentIn S y.val :=
      (hS.connectedComponentIn_eq y.property).symm
    have hmem : x.val ∈ connectedComponentIn S y.val := by
      rw [← hy]
      exact hxy
    exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hmem
  exact Finite.of_injective φ hφ_inj

/-! ## 2. Closures of distinct complementary components -/

section ComplementComponents

variable {X : Type*} [TopologicalSpace X]

/-- **Closures of distinct complementary components meet only in the filled set.** This is a
purely topological fact: for any `L`, if `x` and `y` lie in distinct components of `Lᶜ`, then a
point in the intersection of their closures must lie in `L`. Indeed, if it were in `Lᶜ`, the
relative closure identity `closure (connectedComponentIn Lᶜ x) ∩ Lᶜ = connectedComponentIn Lᶜ x`
would put it in both components, forcing them to be equal. -/
theorem closure_connectedComponentIn_inter_subset {L : Set X} {x y : X}
    (hxy : connectedComponentIn Lᶜ x ≠ connectedComponentIn Lᶜ y) :
    closure (connectedComponentIn Lᶜ x) ∩ closure (connectedComponentIn Lᶜ y) ⊆ L := by
  intro w hw
  by_contra hwL
  have hwLc : w ∈ Lᶜ := hwL
  have hwU : w ∈ connectedComponentIn Lᶜ x := by
    rw [← Set.closure_connectedComponentIn_inter_self (s := Lᶜ) (x := x)]
    exact ⟨hw.1, hwLc⟩
  have hwV : w ∈ connectedComponentIn Lᶜ y := by
    rw [← Set.closure_connectedComponentIn_inter_self (s := Lᶜ) (x := y)]
    exact ⟨hw.2, hwLc⟩
  have hU : connectedComponentIn Lᶜ x = connectedComponentIn Lᶜ w :=
    connectedComponentIn_eq hwU
  have hV : connectedComponentIn Lᶜ y = connectedComponentIn Lᶜ w :=
    connectedComponentIn_eq hwV
  exact hxy (hU.trans hV.symm)

/-- The specialization to `L = relCompactFilledHull X K`: closures of distinct components of the
complement of a filled hull meet only in the filled hull. -/
theorem closure_connectedComponentIn_inter_subset_relCompactFilledHull [T2Space X]
    (K : Set X) {x y : X}
    (hxy : connectedComponentIn (relCompactFilledHull X K)ᶜ x ≠
      connectedComponentIn (relCompactFilledHull X K)ᶜ y) :
    closure (connectedComponentIn (relCompactFilledHull X K)ᶜ x) ∩
      closure (connectedComponentIn (relCompactFilledHull X K)ᶜ y) ⊆
      relCompactFilledHull X K :=
  closure_connectedComponentIn_inter_subset (L := relCompactFilledHull X K) hxy

end ComplementComponents

/-! ## 3. Boundary identification for filled hulls -/

section FrontierIdentification

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]
  [PreconnectedSpace X]

omit [PreconnectedSpace X] in
/-- **The filled hull of a `FilledHullRegularity` set is the closure of its interior.** -/
theorem closure_interior_relCompactFilledHull {K : Set X} (hK : FilledHullRegularity K) :
    closure (interior (relCompactFilledHull X K)) = relCompactFilledHull X K := by
  set L := relCompactFilledHull X K
  have hKclosed : IsClosed K := by
    rw [← hK.closure_interior_eq]
    exact isClosed_closure
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  refine Subset.antisymm (closure_minimal interior_subset hLclosed) ?_
  intro x hx
  by_cases hxK : x ∈ K
  · have hsub : interior K ⊆ interior L := interior_mono (subset_relCompactFilledHull K)
    have hxcl : x ∈ closure (interior K) := by
      rwa [hK.closure_interior_eq]
    exact closure_mono hsub hxcl
  · have hxKc : x ∈ Kᶜ := hxK
    have hcomp : IsCompact (closure (connectedComponentIn Kᶜ x)) :=
      mem_relCompactFilledHull_iff.mp hx
    let U := connectedComponentIn Kᶜ x
    have hUopen : IsOpen U := hKclosed.isOpen_compl.connectedComponentIn
    have hUsubL : U ⊆ L := by
      intro z hz
      rw [mem_relCompactFilledHull_iff]
      have hzeq : connectedComponentIn Kᶜ z = U := by
        simpa [U] using (connectedComponentIn_eq hz).symm
      rw [hzeq]
      exact hcomp
    have hUsubInt : U ⊆ interior L := interior_maximal hUsubL hUopen
    exact subset_closure (hUsubInt (mem_connectedComponentIn hxKc))

omit [PreconnectedSpace X] in
/-- **Closure of a complementary component meets the filled hull exactly in its frontier.** For
`L = relCompactFilledHull X K` with `FilledHullRegularity K` and `U = connectedComponentIn Lᶜ z`,
one has `closure U ∩ L = frontier (closure U)`.

Ingredients: `frontier (closure U) ⊆ L` (existing
`frontier_closure_connectedComponentIn_compl_subset`); the reverse inclusion uses
`closure (interior L) = L` (previous lemma) and `interior L ∩ closure U = ∅`. -/
theorem closure_connectedComponentIn_inter_relCompactFilledHull_eq_frontier
    {K : Set X} (hK : FilledHullRegularity K) (z : X) :
    closure (connectedComponentIn (relCompactFilledHull X K)ᶜ z) ∩
        relCompactFilledHull X K =
      frontier (closure (connectedComponentIn (relCompactFilledHull X K)ᶜ z)) := by
  set L := relCompactFilledHull X K
  set U := connectedComponentIn Lᶜ z
  set Z := closure U
  have hKclosed : IsClosed K := by
    rw [← hK.closure_interior_eq]
    exact isClosed_closure
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  have hUsubLc : U ⊆ Lᶜ := connectedComponentIn_subset Lᶜ z
  have hLreg : closure (interior L) = L := closure_interior_relCompactFilledHull hK
  have hfront_sub_L : frontier Z ⊆ L :=
    frontier_closure_connectedComponentIn_compl_subset hLclosed z
  -- `interior L` is disjoint from `Z = closure U`, since `U ⊆ Lᶜ` and `interior L` is open.
  have hdisj : interior L ∩ Z = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨u, hu⟩ := mem_closure_iff.mp hw.2 (interior L) isOpen_interior hw.1
    exact hUsubLc hu.2 (interior_subset hu.1)
  -- Every point of `Z ∩ L` lies in `frontier Z`: if it were interior to `Z`, then `interior Z`
  -- would meet `interior L = L` (in the closure sense), contradicting `hdisj`.
  have hZL_sub_front : Z ∩ L ⊆ frontier Z := by
    intro w hw
    have hwZ : w ∈ Z := hw.1
    have hwnotint : w ∉ interior Z := by
      intro hwint
      -- `w ∈ L = closure (interior L)` and `interior Z` is an open neighbourhood of `w`.
      have hwcl : w ∈ closure (interior L) := by rw [hLreg]; exact hw.2
      obtain ⟨u, hu⟩ :=
        mem_closure_iff.mp hwcl (interior Z) isOpen_interior hwint
      have huZ : u ∈ Z := interior_subset hu.1
      have huL : u ∈ interior L := hu.2
      have : u ∈ interior L ∩ Z := ⟨huL, huZ⟩
      rw [hdisj] at this
      exact this
    have hZclosed : IsClosed Z := isClosed_closure
    rw [hZclosed.frontier_eq]
    exact ⟨hwZ, hwnotint⟩
  have hfront_sub_ZL : frontier Z ⊆ Z ∩ L :=
    fun w hw => ⟨by simpa [Z, closure_closure] using frontier_subset_closure (s := Z) hw,
      hfront_sub_L hw⟩
  have hZL : Z ∩ L = frontier Z := Subset.antisymm hZL_sub_front hfront_sub_ZL
  simpa [Z, U, L] using hZL

end FrontierIdentification

/-! ## 4. Finitely many complementary components of a compact filled hull -/

section FiniteComplement

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]
  [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] [NoncompactSpace X]

/-- **Finitely many complementary components of a compact filled hull.** This route uses only the
general topology of compact neighbourhoods and never needs L2 or a finite boundary decomposition:
every complementary component of a filled hull has noncompact closure, hence meets the frontier of
a compact neighbourhood `M` of `L`; only finitely many components meet `frontier M`
(`exists_finset_connectedComponentIn_compl_eq`). -/
theorem finite_connectedComponents_compl_relCompactFilledHull
    {K : Set X} (hKclosed : IsClosed K) (hKcompact : IsCompact K) (hKne : K.Nonempty) :
    Finite (ConnectedComponents ↥((relCompactFilledHull X K)ᶜ)) := by
  set L := relCompactFilledHull X K
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  have hX : ∀ x : X, ¬ IsCompact (connectedComponent x) := by
    intro x hx
    rw [PreconnectedSpace.connectedComponent_eq_univ x] at hx
    exact (noncompact_univ X) hx
  have hLcompact : IsCompact L := isCompact_relCompactFilledHull hX hKcompact
  have hLne : L.Nonempty := hKne.mono (subset_relCompactFilledHull K)
  -- A compact neighbourhood of `L`.
  obtain ⟨M, hMcompact, hLM⟩ := exists_compact_superset (K := L) hLcompact
  -- Finitely many components of `Lᶜ` meet `frontier M`.
  obtain ⟨F, hF⟩ := exists_finset_connectedComponentIn_compl_eq hLclosed hMcompact hLM
  classical
  -- Every component of `Lᶜ` is represented by a point of the finite set `F`.
  have hrep : ∀ C : ConnectedComponents ↥(Lᶜ),
      ∃ (z : X) (hz : z ∈ Lᶜ), z ∈ F ∧
        ((⟨z, hz⟩ : ↥(Lᶜ)) : ConnectedComponents ↥(Lᶜ)) = C := by
    intro C
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    have hxnot : x.val ∉ L := x.property
    have hnoncomp : ¬ IsCompact (closure (connectedComponentIn Lᶜ x.val)) := by
      simpa [L] using
        (not_isCompact_closure_connectedComponentIn_compl_relCompactFilledHull (K := K) hxnot)
    obtain ⟨y, hyU, hyfr⟩ :=
      connectedComponentIn_compl_inter_frontier_nonempty hLclosed hMcompact hLM hLne hnoncomp
    have hyLc : y ∈ Lᶜ := connectedComponentIn_subset Lᶜ x.val hyU
    obtain ⟨z, hzF, hzcomp⟩ := hF y ⟨y, mem_connectedComponentIn hyLc, hyfr⟩
    have hzLc : z ∈ Lᶜ := by
      by_contra hz
      have hzempty : connectedComponentIn Lᶜ z = ∅ := connectedComponentIn_eq_empty hz
      have hyz : y ∈ connectedComponentIn Lᶜ z := by
        rw [hzcomp]
        exact mem_connectedComponentIn hyLc
      rw [hzempty] at hyz
      exact absurd hyz (by simp)
    refine ⟨z, hzLc, hzF, ?_⟩
    -- `z` and `x` lie in the same component of `Lᶜ`.
    have hzUx : z ∈ connectedComponentIn Lᶜ x.val := by
      have hUxUy : connectedComponentIn Lᶜ x.val = connectedComponentIn Lᶜ y :=
        connectedComponentIn_eq hyU
      rw [hUxUy, ← hzcomp]
      exact mem_connectedComponentIn hzLc
    exact (ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn
      (F := Lᶜ) (x := (⟨z, hzLc⟩ : ↥(Lᶜ))) (y := x)).mpr hzUx
  choose f hfLc hfF hfC using hrep
  let φ : ConnectedComponents ↥(Lᶜ) → (F : Set X) := fun C => ⟨f C, hfF C⟩
  have hφinj : Function.Injective φ := by
    intro C D hCD
    have hf : f C = f D := congrArg Subtype.val hCD
    calc
      C = ((⟨f C, hfLc C⟩ : ↥(Lᶜ)) : ConnectedComponents ↥(Lᶜ)) := (hfC C).symm
      _ = ((⟨f D, hfLc D⟩ : ↥(Lᶜ)) : ConnectedComponents ↥(Lᶜ)) := by
        exact congrArg (fun x : ↥(Lᶜ) => (x : ConnectedComponents ↥(Lᶜ))) (Subtype.ext hf)
      _ = D := hfC D
  have : Finite (F : Set X) := F.finite_toSet.to_subtype
  exact Finite.of_injective φ hφinj

end FiniteComplement

end TauCeti

end

end
