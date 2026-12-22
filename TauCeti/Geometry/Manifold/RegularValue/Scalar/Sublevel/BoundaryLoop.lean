/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Topology.Path.SurjectiveLoop
public import TauCeti.Topology.Retraction.RaySlit
public import TauCeti.Topology.FilledHullExhaustion

/-!
# Boundary loop parametrization from a one-dimensional regular level (L3)

The ray-slit interface `TauCeti.IntervalRaySlitModel` asks for a boundary loop
`TauCeti.BoundaryParametrization`: a continuous surjection `γ : C(I, C)` whose endpoints agree.
This file produces such a loop for a compact connected subset `C` of a regular level `{f = a}` of
a smooth function on a boundaryless two-dimensional manifold, open in the level.

The proof uses `TauCeti.locallyPathCovered_of_isOpen`: in the atlas
`TauCeti.regularLevelChartedSpace`, modelled on `Fin 1 → ℝ`, a small coordinate interval around a
point of `C` maps to a path in `C`. Compactness of `C` produces a finite path cover, and
`TauCeti.exists_surjective_loop_of_compact_connected` merges it into a surjective loop.

For the L3 application, `C` is the frontier of a complementary component of a filled hull
`L n = relCompactFilledHull M {g n ≤ 0}`. The L2 result
(`TauCeti.isConnected_frontier_compl_component_of_regular_sublevel`) supplies connectedness of the
frontier, and `frontier (L n) ⊆ {g n = 0}` follows from `frontier (L n) ⊆ K n` and
`interior (L n) ⊇ interior (K n)`; the remaining geometric input is that this frontier is open in
the level `{g n = 0}`, which is part of the regular-domain boundary decomposition of L4.

## Main results

* `TauCeti.nonempty_boundaryParametrization_of_regularLevel_open_subset`: a compact connected
  open subset of a one-dimensional regular level is parametrized by a loop.
-/

public section

open Module Set Topology
open scoped ContDiff Manifold unitInterval

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **Boundary loop parametrization from a regular level (L3).** Let `f : M → ℝ` be `C¹` on a
boundaryless manifold modelled on a two-dimensional space, let `a` be a regular value of `f`, and
let `C ⊆ {f = a}` be compact, connected and open in the level `{f = a}`. Then `C` is the image of
a continuous loop `I → C` with equal endpoints. -/
theorem nonempty_boundaryParametrization_of_regularLevel_open_subset {f : M → ℝ} {a : ℝ}
    (hf : ContMDiff IM 𝓘(ℝ) 1 f) (hreg : IsRegularValue IM 𝓘(ℝ) f a)
    (hE : finrank ℝ E = 2) (C : Set M) (hCsub : C ⊆ {x | f x = a})
    (hCop : IsOpen {z : {x : M // f x = a} | (z : M) ∈ C})
    (hCcomp : IsCompact C) (hCconn : IsConnected C) :
    Nonempty (BoundaryParametrization M C) := by
  let L := {x : M // f x = a}
  let C' : Set L := {z : L | (z : M) ∈ C}
  let : ChartedSpace (Fin 1 → ℝ) L :=
    regularLevelChartedSpace (fun x _ => hf.contMDiffAt) hreg (by rw [finrank_self, hE])
  -- The identity of points identifies `C'` with `C`.
  let e : C' ≃ₜ C :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun x => ⟨⟨x.val, hCsub x.property⟩, x.property⟩
      left_inv := fun z => by apply Subtype.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl
      continuous_toFun := by
        have h1 : Continuous fun z : C' => (z.val : L) := continuous_subtypeVal
        have h2 : Continuous fun z : L => (z.val : M) := continuous_subtypeVal
        exact (h2.comp h1).subtype_mk fun z => z.property
      continuous_invFun := by
        have hM : Continuous fun x : C => (x.val : M) := continuous_subtypeVal
        have hL : Continuous fun x : C => (⟨x.val, hCsub x.property⟩ : L) :=
          hM.subtype_mk fun x => hCsub x.property
        exact hL.subtype_mk fun x => x.property }
  have : CompactSpace C := isCompact_iff_compactSpace.mp hCcomp
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp hCconn
  have : CompactSpace C' := e.symm.compactSpace
  have : ConnectedSpace C' := e.symm.connectedSpace_iff.mp ‹ConnectedSpace C›
  have hCop' : IsOpen C' := hCop
  have hlpc : LocallyPathCovered C' := locallyPathCovered_of_isOpen hCop'
  obtain ⟨γ, hγsurj, hγloop⟩ :=
    exists_surjective_loop_of_compact_connected (X := C') hlpc
  let γC : C(I, C) :=
    { toFun := fun t => e (γ t)
      continuous_toFun := e.continuous.comp γ.continuous }
  refine ⟨⟨γC, ?_, ?_⟩⟩
  · change (e (γ 0) : M) = (e (γ 1) : M)
    exact congrArg Subtype.val (congrArg e hγloop)
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨t, rfl⟩ := hγsurj z
    exact ⟨t, rfl⟩

section FilledHull

variable [LocallyConnectedSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Frontier of a complementary component of a closed set.** If `L` is closed in a locally
connected space and `U` is the component of `Lᶜ` through `z₀`, then the frontier of `closure U`
is contained in `L`. -/
theorem frontier_closure_connectedComponentIn_compl_subset {L : Set M} (hL : IsClosed L)
    (z₀ : M) : frontier (closure (connectedComponentIn Lᶜ z₀)) ⊆ L := by
  intro x hx
  let U := connectedComponentIn Lᶜ z₀
  let Z := closure U
  change x ∈ frontier Z at hx
  rw [frontier, closure_closure] at hx
  obtain ⟨hxZ, hxnotint⟩ := hx
  have hUopen : IsOpen U := hL.isOpen_compl.connectedComponentIn
  have hUsubint : U ⊆ interior Z := interior_maximal subset_closure hUopen
  have hxnotU : x ∉ U := fun h => hxnotint (hUsubint h)
  by_contra hxL
  have hxLc : x ∈ Lᶜ := hxL
  let W := connectedComponentIn Lᶜ x
  have hWopen : IsOpen W := hL.isOpen_compl.connectedComponentIn
  have hxW : x ∈ W := mem_connectedComponentIn hxLc
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp hxZ W hWopen hxW
  have hUW : U = W := by
    have h1 : U = connectedComponentIn Lᶜ y := connectedComponentIn_eq (x := z₀) (y := y) hyU
    have h2 : W = connectedComponentIn Lᶜ y := connectedComponentIn_eq (x := x) (y := y) hyW
    exact h1.trans h2.symm
  exact hxnotU (by rw [hUW]; exact hxW)

omit [FiniteDimensional ℝ E] in
/-- **The frontier of a complementary component of a regular filled hull lies in the regular
level.** For a continuous function `g` with regular value `0`, the frontier of the closure of any
component of the complement of `L = relCompactFilledHull M {g ≤ 0}` is contained in `{g = 0}`. -/
theorem frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset {g : M → ℝ}
    (hg : Continuous g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0) (z₀ : M) :
    frontier (closure (connectedComponentIn (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀)) ⊆
      {x | g x = 0} := by
  let K := {x | g x ≤ 0}
  let L := relCompactFilledHull M K
  have hKclosed : IsClosed K := isClosed_le hg continuous_const
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  have hKsubL : K ⊆ L := subset_relCompactFilledHull K
  intro x hx
  have hxL : x ∈ L := frontier_closure_connectedComponentIn_compl_subset hLclosed z₀ hx
  have hxnotintL : x ∉ interior L := by
    have hxUcl : x ∈ closure (connectedComponentIn Lᶜ z₀) := by
      have h := frontier_subset_closure (s := closure (connectedComponentIn Lᶜ z₀)) hx
      simpa using h
    have hxclLc : x ∈ closure Lᶜ :=
      closure_mono (connectedComponentIn_subset Lᶜ z₀) hxUcl
    intro hxint
    obtain ⟨y, hyint, hyLc⟩ := mem_closure_iff.mp hxclLc (interior L) isOpen_interior hxint
    exact hyLc (interior_subset hyint)
  have hxfrL : x ∈ frontier L := by
    rw [hLclosed.frontier_eq]
    exact ⟨hxL, hxnotintL⟩
  have hxK : x ∈ K := frontier_relCompactFilledHull_subset hKclosed hxfrL
  have hle : g x ≤ 0 := hxK
  have hnotlt : ¬ g x < 0 := by
    intro hlt
    have hxintK : x ∈ interior K := by
      rw [hreg.interior_setOfPred_le hg]
      exact hlt
    exact hxnotintL (interior_mono hKsubL hxintK)
  exact le_antisymm hle (not_lt.mp hnotlt)

/-- **L3 boundary loop for a filled-hull complementary component.** Let `g` be `C¹` on a
two-dimensional boundaryless manifold, `0` a regular value of `g`, `L = relCompactFilledHull M
{g ≤ 0}` compact, and let `Z` be the closure of the component of `Lᶜ` through `z₀`. If
`frontier Z` is connected and open in the regular level `{g = 0}`, then `frontier Z` admits a
boundary loop parametrization. Connectedness of `frontier Z` is the L2 conclusion; openness in the
level is the remaining regular-domain input. -/
theorem nonempty_boundaryParametrization_of_relCompactFilledHull_component {g : M → ℝ}
    (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hE : finrank ℝ E = 2) (z₀ : M)
    (hLcompact : IsCompact (relCompactFilledHull M {x | g x ≤ 0}))
    (hconn : IsConnected (frontier (closure (connectedComponentIn
      (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀))))
    (hopen : IsOpen {z : {x : M // g x = 0} | (z : M) ∈
      frontier (closure (connectedComponentIn (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀))}) :
    Nonempty (BoundaryParametrization M
      (frontier (closure (connectedComponentIn
        (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀)))) := by
  let K := {x | g x ≤ 0}
  let L := relCompactFilledHull M K
  let U := connectedComponentIn Lᶜ z₀
  let Z := closure U
  have hLclosed : IsClosed L :=
    isClosed_relCompactFilledHull (isClosed_le hg.continuous continuous_const)
  have hZsubsetL : frontier Z ⊆ L :=
    frontier_closure_connectedComponentIn_compl_subset hLclosed z₀
  have hCsub : frontier Z ⊆ {x | g x = 0} :=
    frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset hg.continuous hreg z₀
  have hCcomp : IsCompact (frontier Z) :=
    hLcompact.of_isClosed_subset isClosed_frontier hZsubsetL
  exact nonempty_boundaryParametrization_of_regularLevel_open_subset hg hreg hE (frontier Z)
    hCsub hopen hCcomp hconn

end FilledHull

end TauCeti
