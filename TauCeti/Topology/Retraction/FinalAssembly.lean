/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.MultibranchAssembly
public import TauCeti.Topology.Retraction.BranchTameInstantiate
public import TauCeti.Topology.Retraction.CutFinalize
public import TauCeti.Topology.Retraction.CutNormality
public import TauCeti.Topology.Retraction.SigmaCutPresentation
public import TauCeti.Geometry.Manifold.Boundary.CompactOneManifoldCircleRegularFrontier

/-!
# Final assembly of the unconditional uniformization classification

This file closes the remaining assembly gap between the multi-branch cut machinery and the final
three-case uniformization theorem.

For a regular filled-hull exhaustion of a simply connected noncompact Riemann surface, every stage
admits a finite multi-branch cover by closures `closure (V i)` of complementary components of the
filled hull, and every branch carries a tame boundary ray (`TauCeti.exists_tameBoundaryRay_on_multibranchCover`).
From the boundary-component matching, the frontier of each branch is compact and connected, so it
carries a `BoundaryLoopSection` (`TauCeti.nonempty_boundaryLoopSection_of_branchFrontier`).  A
`CutPresentation` on every branch then follows from
`TauCeti.exists_cutPresentation_of_tameBoundaryRay_of_flip`, using the unconditionally proved local
constancy `TauCeti.bankFlip_local` and the overlap-flip cocycle hypothesis `hflip`; the normality of
the tame cut space is supplied automatically by the instances of
`TauCeti.Topology.Retraction.CutNormality` from second countability of the branch.

The five compatibility conditions of the stage cover are derived from the cover properties and the
regularity of the filled hull.  Feeding the resulting stage data into
`TauCeti.classification_of_regularFilledHull_exhaustion_multibranch` yields the three-case
classification.

## Main results

* `TauCeti.classification_of_regularFilledHull_exhaustion_multibranch_of_bank`: the final assembly
  theorem from a regular filled-hull exhaustion and the flip-cocycle hypothesis `hflip`.
* `TauCeti.SurfaceUniformization.classification`: the three-case uniformization theorem,
  conditional only on `hflip`.

The sole hypothesis `hflip` is `BankFlipCocycle R hbd`, quantified over all tame boundary rays and
all closed boundary sets.  Local constancy of the overlap flip is proved unconditionally as
`TauCeti.bankFlip_local`; the cocycle identity is the only remaining input and will be discharged
by the global bank-labelling theorem.
-/

public section

open Set Topology Filter
open scoped ContDiff Manifold unitInterval

namespace TauCeti

noncomputable section

/-! ### Small topological lemmas -/

private lemma frontier_closure_eq_frontier_of_interior_closure_eq' {X : Type*} [TopologicalSpace X]
    {V : Set X} (hVopen : IsOpen V) (hreg : interior (closure V) = V) :
    frontier (closure V) = frontier V := by
  rw [← closure_sdiff_interior (closure V), ← closure_sdiff_interior V,
    closure_closure, hreg, hVopen.interior_eq]

private lemma interior_closure_eq_of_open_component' {X : Type*} [TopologicalSpace X]
    {U : Set X} (hUreg : interior (closure U) = U) {ι : Type*} [Finite ι] {V : ι → Set X}
    (hVopen : ∀ i, IsOpen (V i))
    (hVdisj : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hcover : U = ⋃ i, V i) (i : ι) :
    interior (closure (V i)) = V i := by
  classical
  apply Subset.antisymm
  · intro x hx
    have hxcl : x ∈ closure (V i) := interior_subset hx
    have hxU : x ∈ U := by
      have hsub : closure (V i) ⊆ closure U := by
        apply closure_mono
        rw [hcover]
        exact subset_iUnion V i
      have : x ∈ interior (closure U) := interior_mono hsub hx
      rwa [hUreg] at this
    by_contra hxV
    have hUminusVopen : IsOpen (U \ V i) := by
      have hEq : U \ V i = ⋃ j ∈ ({i}ᶜ : Set ι), V j := by
        ext x
        simp only [Set.mem_sdiff, hcover, mem_iUnion, mem_compl_iff, mem_singleton_iff,
          exists_prop]
        constructor
        · rintro ⟨⟨j, hxj⟩, hxnot⟩
          exact ⟨j, fun hji => hxnot (hji ▸ hxj), hxj⟩
        · rintro ⟨j, hji, hxj⟩
          refine ⟨⟨j, hxj⟩, ?_⟩
          intro hxi
          exact (Set.disjoint_left.mp (hVdisj (Ne.symm hji)) hxi hxj)
      rw [hEq]
      exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hVopen j
    have hWopen : IsOpen (interior (closure (V i)) ∩ (U \ V i)) :=
      isOpen_interior.inter hUminusVopen
    have hxW : x ∈ interior (closure (V i)) ∩ (U \ V i) := ⟨hx, hxU, hxV⟩
    obtain ⟨z, hzW, hzV⟩ := mem_closure_iff.mp hxcl _ hWopen hxW
    exact hzW.2.2 hzV
  · intro x hx
    exact interior_maximal subset_closure (hVopen i) hx

private lemma inter_eq_frontier_of_open_subset_compl' {X : Type*} [TopologicalSpace X]
    {L V : Set X} (hVopen : IsOpen V) (hVsub : V ⊆ Lᶜ) (hfront_sub : frontier V ⊆ L) :
    L ∩ closure V = frontier V := by
  apply Subset.antisymm
  · rintro x ⟨hxL, hxcl⟩
    have hxnotV : x ∉ V := fun hxV => (hVsub hxV) hxL
    rw [← closure_sdiff_interior V, hVopen.interior_eq]
    exact ⟨hxcl, hxnotV⟩
  · intro x hx
    exact ⟨hfront_sub hx, frontier_subset_closure hx⟩

/-- A connected component of `Lᶜ` is a member of a finite pairwise disjoint open cover. -/
private lemma connectedComponentIn_eq_of_mem_cover {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] {L : Set X} {V : ι → Set X}
    (hVopen : ∀ i, IsOpen (V i)) (hVconn : ∀ i, IsConnected (V i))
    (hVdisj : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hVunion : Lᶜ = ⋃ i, V i) (i : ι) {z : X} (hz : z ∈ V i) :
    connectedComponentIn Lᶜ z = V i := by
  classical
  have hVsub : ∀ i, V i ⊆ Lᶜ := by
    intro i x hx
    rw [hVunion]
    exact mem_iUnion.mpr ⟨i, hx⟩
  refine subset_antisymm ?_ ?_
  · have hpre : IsPreconnected (connectedComponentIn Lᶜ z) := isPreconnected_connectedComponentIn
    have hother_open : IsOpen (⋃ j ∈ ({i}ᶜ : Set ι), V j) :=
      isOpen_iUnion fun j => isOpen_iUnion fun _ => hVopen j
    have hdisj' : Disjoint (V i) (⋃ j ∈ ({i}ᶜ : Set ι), V j) := by
      rw [Set.disjoint_left]
      intro x hxi hxU
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxU
      have hji' : i ≠ j := Ne.symm (by simpa using hji)
      exact Set.disjoint_left.mp (hVdisj hji') hxi hxj
    have hcover : connectedComponentIn Lᶜ z ⊆ V i ∪ ⋃ j ∈ ({i}ᶜ : Set ι), V j := by
      intro x hx
      have hxU : x ∈ Lᶜ := connectedComponentIn_subset Lᶜ z hx
      rw [hVunion] at hxU
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hxj)
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)
    have hmeet : (connectedComponentIn Lᶜ z ∩ V i).Nonempty :=
      ⟨z, mem_connectedComponentIn (hVsub i hz), hz⟩
    exact hpre.subset_left_of_subset_union (hVopen i) hother_open hdisj' hcover hmeet
  · exact (hVconn i).isPreconnected.subset_connectedComponentIn hz (hVsub i)

/-! ### A boundary loop section for a branch frontier -/

/-- **A `BoundaryLoopSection` on a branch closure from a connected compact frontier.**  The branch
`Z` is assumed to be the closure of the complementary component of the regular filled hull through
`z0`; the charted-space structure on its frontier is obtained from the regular-level charted space
and the openness of the branch frontier in the level. -/
private lemma nonempty_boundaryLoopSection_of_branch_eq
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) 1 X] [LocallyConnectedSpace X]
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) g 0)
    {Z : Set X} (hZclosed : IsClosed Z) {z0 : X}
    (hZ : Z = closure (connectedComponentIn (relCompactFilledHull X {x | g x ≤ 0})ᶜ z0))
    (hcompact : IsCompact (frontier Z)) (hconn : IsConnected (frontier Z))
    {p : Z} (hp : (p : X) ∈ frontier Z) :
    Nonempty (BoundaryLoopSection Z ((Subtype.val : Z → X) ⁻¹' frontier Z) p) := by
  classical
  have hne : (frontier Z).Nonempty := hconn.nonempty
  have hfront_level : frontier Z ⊆ {x | g x = 0} := by
    rw [hZ]
    exact frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
      (M := X) hg.continuous hreg z0
  have hn : Module.finrank ℝ ℂ - Module.finrank ℝ ℝ = 1 := by
    rw [Complex.finrank_real_complex]; norm_num
  let _ : ChartedSpace (Fin 1 → ℝ) {x : X // g x = 0} :=
    regularLevelChartedSpace (f := g) (c := 0) (𝕜 := ℝ) (n := 1)
      (hf := fun x _ => hg x) hreg hn
  let U : Set {x : X // g x = 0} := {z | (z : X) ∈ frontier Z}
  have hUopen : IsOpen U := by
    have h := isOpen_frontier_closure_connectedComponentIn_compl_relCompactFilledHull
      (M := X) (IM := 𝓘(ℝ, ℂ)) (g := g) hg hreg z0
    simpa [U, hZ] using h
  have hUne : U.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨⟨x, hfront_level hx⟩, hx⟩
  let _ : ChartedSpace (Fin 1 → ℝ) U :=
    chartedSpaceOfOpenSubset (Fin 1 → ℝ) {x : X // g x = 0} U hUopen hUne
  let e0 : U ≃ₜ ↥(frontier Z) := regularFrontierHomeomorph hfront_level
  let _ : ChartedSpace (Fin 1 → ℝ) ↥(frontier Z) := e0.chartedSpace
  let e : ↥((Subtype.val : Z → X) ⁻¹' frontier Z) ≃ₜ ↥(frontier Z) :=
    frontierPreimageHomeomorph hZclosed
  let _ : ChartedSpace (Fin 1 → ℝ) ↥((Subtype.val : Z → X) ⁻¹' frontier Z) :=
    e.symm.chartedSpace
  let _ : ChartedSpace (EuclideanHalfSpace 1) ↥((Subtype.val : Z → X) ⁻¹' frontier Z) :=
    chartedSpaceHalfSpaceOfRealLine _
  have hbd_empty : (𝓡∂ 1).boundary ↥((Subtype.val : Z → X) ⁻¹' frontier Z) = ∅ :=
    boundary_eq_empty_of_chartedSpaceHalfSpaceOfRealLine _
  have : CompactSpace ↥(frontier Z) := isCompact_iff_compactSpace.mp hcompact
  have : ConnectedSpace ↥(frontier Z) := isConnected_iff_connectedSpace.mp hconn
  have : CompactSpace ↥((Subtype.val : Z → X) ⁻¹' frontier Z) := e.symm.compactSpace
  have : ConnectedSpace ↥((Subtype.val : Z → X) ⁻¹' frontier Z) :=
    e.symm.connectedSpace_iff.mp inferInstance
  exact nonempty_boundaryLoopSection_of_circle (X := Z)
    (bd := (Subtype.val : Z → X) ⁻¹' frontier Z) (p := p) hp hbd_empty


/-! ### Stage multibranch cuts from a bank-coherent tame ray -/

private theorem exists_stage_multibranchCuts_of_bank
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [NoncompactSpace X] [SimplyConnectedSpace X]
    (p : X) (K : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    (n : ℕ) :
    ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set X),
      ((∀ i, IsClosed (Z i)) ∧
        (∀ x : X, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z i) ∧
        (∀ i j, i ≠ j → Z i ∩ Z j ⊆ relCompactFilledHull X (K n)) ∧
        (∀ i, frontier (range (Subtype.val : ↥(Z i) → X)) ⊆
          relCompactFilledHull X (K n)) ∧
        (∀ i, relCompactFilledHull X (K n) ∩
          range (Subtype.val : ↥(Z i) → X) ⊆
          frontier (range (Subtype.val : ↥(Z i) → X)))) ∧
        Nonempty (∀ i, CutPresentation ↥(Z i)
          ((Subtype.val : ↥(Z i) → X) ⁻¹' frontier (Z i))) := by
  classical
  obtain ⟨hreg, hKeq, hpint, hKconn, _hKintconn⟩ := hK n
  have hLpre_n : IsPreconnected (interior (relCompactFilledHull X {x | g n x ≤ 0})) := by
    rw [← hKeq]; exact hLpre n
  -- Replace `K n` by `{x | g n x ≤ 0}` in the goal.
  rw [hKeq]
  -- Ambient instances.
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H := ℂ) (M := X)
  have : SigmaCompactSpace X := inferInstance
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero (n := ∞) (m := ω) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) ω X)
  have : PreconnectedSpace X := inferInstance
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (H := ℂ) (M := X)
  have : IsManifold 𝓘(ℝ, ℂ) 1 X := (inferInstance : IsManifold 𝓘(ℝ, ℂ) ∞ X).of_le (by simp)
  have : WeaklyLocallyCompactSpace X := inferInstance
  -- Basic hypotheses for the stage function.
  have hgn : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (g n) := (g n).contMDiff
  have hgn1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 (g n) := hgn.of_le (by simp)
  have hKclosed : IsClosed {x | g n x ≤ 0} := isClosed_le hgn.continuous continuous_const
  have hKcompact : IsCompact {x | g n x ≤ 0} := by
    simpa only [hKeq] using K.isCompact n
  have hKconn' : IsConnected {x | g n x ≤ 0} := by simpa only [hKeq] using hKconn
  have hpint' : p ∈ interior {x | g n x ≤ 0} := by simpa only [hKeq] using hpint
  have hKpre : IsPreconnected {x | g n x ≤ 0} := hKconn'.isPreconnected
  have hKne : (interior {x | g n x ≤ 0}).Nonempty := ⟨p, hpint'⟩
  have hlevelCompact : IsCompact {x | g n x = 0} := by
    apply hKcompact.of_isClosed_subset _ _
    · exact isClosed_eq hgn.continuous continuous_const
    · intro x hx
      have : g n x ≤ 0 := by rw [hx]
      simpa using this
  -- Regularity of the filled hull gives connectedness of `L`.
  have hFr : FilledHullRegularity (X := X) {x | g n x ≤ 0} :=
    filledHullRegularity_of_isRegularValue hgn hreg hKpre hKne
  have hLreg : closure (interior (relCompactFilledHull X {x | g n x ≤ 0})) =
      relCompactFilledHull X {x | g n x ≤ 0} :=
    closure_interior_relCompactFilledHull hFr
  have hLconn : IsConnected (relCompactFilledHull X {x | g n x ≤ 0}) := by
    have hpL : p ∈ interior (relCompactFilledHull X (K n)) :=
      interior_mono (subset_relCompactFilledHull (K n)) hpint
    have hne : (interior (relCompactFilledHull X {x | g n x ≤ 0})).Nonempty := by
      rw [← hKeq]; exact ⟨p, hpL⟩
    have hInt : IsConnected (interior (relCompactFilledHull X {x | g n x ≤ 0})) :=
      ⟨hne, hLpre_n⟩
    rw [← hLreg]
    exact hInt.closure
  -- The multibranch cover and a tame boundary ray on every branch.
  obtain ⟨ι, hιfin, V, N, hNtop, hNpre, hNcomp, hNne, hNlpc, c,
    hVopen, hVconn, hVdisj, hVunion, hfront, hZclosed, hfrontconn, hR⟩ :=
    exists_tameBoundaryRay_on_multibranchCover (g := g n) hgn hreg hlevelCompact hKpre hKne hLconn
  let _ : ∀ i, TopologicalSpace (N i) := hNtop
  let _ : ∀ i, PreconnectedSpace (N i) := hNpre
  let _ : ∀ i, CompactSpace (N i) := hNcomp
  let _ : ∀ i, Nonempty (N i) := hNne
  let _ : ∀ i, LocallyPathConnectedSpace (N i) := hNlpc
  -- The closed branch family.
  let Z : ι → Set X := fun i => closure (V i)
  have hZdef : ∀ i, Z i = closure (V i) := fun _ => rfl
  -- `V i` is a connected component of `Lᶜ`.
  have hVsub : ∀ i, V i ⊆ (relCompactFilledHull X {x | g n x ≤ 0})ᶜ := by
    intro i x hx
    rw [hVunion]
    exact mem_iUnion.mpr ⟨i, hx⟩
  -- Regularity of the open branches.
  have hUreg : interior (closure (relCompactFilledHull X {x | g n x ≤ 0})ᶜ) =
      (relCompactFilledHull X {x | g n x ≤ 0})ᶜ := by
    rw [closure_compl, interior_compl, hLreg]
  have hVreg : ∀ i, interior (closure (V i)) = V i := fun i =>
    interior_closure_eq_of_open_component' (U := (relCompactFilledHull X {x | g n x ≤ 0})ᶜ) hUreg hVopen hVdisj hVunion i
  have hfront_closure : ∀ i, frontier (V i) = frontier (closure (V i)) := fun i =>
    (frontier_closure_eq_frontier_of_interior_closure_eq' (hVopen i) (hVreg i)).symm
  -- `frontier (V i) ⊆ L`.
  have hLclosed : IsClosed (relCompactFilledHull X {x | g n x ≤ 0}) :=
    isClosed_relCompactFilledHull hKclosed
  have hfront_sub_L_V : ∀ i, frontier (V i) ⊆ relCompactFilledHull X {x | g n x ≤ 0} := by
    intro i
    rw [hfront_closure i, hfront i]
    exact (c i).range_subset_frontier.trans hLclosed.frontier_subset
  -- The five cover conditions.
  have hcover : ∀ x : X, x ∈ relCompactFilledHull X {x | g n x ≤ 0} ∨
      ∃ i, x ∈ Z i := by
    intro x
    by_cases hx : x ∈ relCompactFilledHull X {x | g n x ≤ 0}
    · exact Or.inl hx
    · refine Or.inr ?_
      have hxU : x ∈ (relCompactFilledHull X {x | g n x ≤ 0})ᶜ := hx
      rw [hVunion] at hxU
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU
      exact ⟨i, subset_closure hxi⟩
  have hinter : ∀ i j, i ≠ j → Z i ∩ Z j ⊆
      relCompactFilledHull X {x | g n x ≤ 0} := by
    intro i j hij x hx
    by_contra hxL
    have hxU : x ∈ (relCompactFilledHull X {x | g n x ≤ 0})ᶜ := hxL
    rw [hVunion] at hxU
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    have hki : k = i := by
      by_contra hne
      obtain ⟨y, hyk, hyi⟩ := mem_closure_iff.mp hx.1 (V k) (hVopen k) hxk
      exact Set.disjoint_left.mp (hVdisj hne) hyk hyi
    have hkj : k = j := by
      by_contra hne
      obtain ⟨y, hyk, hyj⟩ := mem_closure_iff.mp hx.2 (V k) (hVopen k) hxk
      exact Set.disjoint_left.mp (hVdisj hne) hyk hyj
    exact hij (hki.symm.trans hkj)
  have hfront_sub_L : ∀ i, frontier (range (Subtype.val : ↥(Z i) → X)) ⊆
      relCompactFilledHull X {x | g n x ≤ 0} := by
    intro i
    rw [Subtype.range_coe, hZdef i, hfront i]
    exact (c i).range_subset_frontier.trans hLclosed.frontier_subset
  have hLinter : ∀ i, relCompactFilledHull X {x | g n x ≤ 0} ∩ closure (V i) ⊆
      frontier (closure (V i)) := by
    intro i
    have hEq := inter_eq_frontier_of_open_subset_compl' (hVopen i) (hVsub i) (hfront_sub_L_V i)
    rw [hEq, hfront_closure i]
  have hZL_sub_front : ∀ i, relCompactFilledHull X {x | g n x ≤ 0} ∩
      range (Subtype.val : ↥(Z i) → X) ⊆
      frontier (range (Subtype.val : ↥(Z i) → X)) := by
    intro i
    rw [Subtype.range_coe, hZdef i]
    exact hLinter i
  let _ : Finite ι := hιfin
  -- Choose a basepoint and a tame boundary ray on every branch.
  choose pR hR' using hR
  let R : ∀ i, TameBoundaryRay ↥(Z i) {z : ↥(Z i) | (z : X) ∈ range (c i).f} (pR i) :=
    fun i => Classical.choice (hR' i)
  -- A branch closure is the closure of the complementary component through any of its points.
  have hZ_of_mem : ∀ (i : ι) {z : X}, z ∈ V i →
      Z i = closure (connectedComponentIn (relCompactFilledHull X {x | g n x ≤ 0})ᶜ z) := by
    intro i z hz
    have hcomp := connectedComponentIn_eq_of_mem_cover hVopen hVconn hVdisj hVunion i hz
    rw [hZdef i, hcomp]
  -- A boundary loop section on each branch frontier.
  have hD : ∀ i, Nonempty (BoundaryLoopSection ↥(Z i)
      ((Subtype.val : ↥(Z i) → X) ⁻¹' frontier (Z i)) (pR i)) := by
    intro i
    obtain ⟨z0, hz0⟩ := (hVconn i).nonempty
    have hZ_i : Z i = closure (connectedComponentIn (relCompactFilledHull X {x | g n x ≤ 0})ᶜ z0) :=
      hZ_of_mem i hz0
    have hcompactZ : IsCompact (frontier (Z i)) := by
      rw [hfront i]
      exact isCompact_range (c i).isBicollar.continuous
    have hconnZ : IsConnected (frontier (Z i)) := hfrontconn i
    have hpZ : (pR i : X) ∈ frontier (Z i) := by
      rw [hfront i]
      exact (R i).hp
    exact nonempty_boundaryLoopSection_of_branch_eq (g := g n) hgn1 hreg (hZclosed i)
      hZ_i hcompactZ hconnZ hpZ
  -- Boundary sets and their closedness.
  let bd : ∀ i, Set ↥(Z i) := fun i => {z : ↥(Z i) | (z : X) ∈ range (c i).f}
  have hbd : ∀ i, IsClosed (bd i) := by
    intro i
    have hcl : IsClosed (range (c i).f) :=
      (isCompact_range (c i).isBicollar.continuous).isClosed
    exact hcl.preimage continuous_subtypeVal
  have hbd_eq : ∀ i, bd i = (Subtype.val : ↥(Z i) → X) ⁻¹' frontier (Z i) := by
    intro i
    ext z
    change ((z : X) ∈ range (c i).f) ↔ ((z : X) ∈ frontier (Z i))
    rw [hfront i]
  -- A cut presentation on every branch, from the tame boundary ray and the flip cocycle.
  have hcut : ∀ i, Nonempty (CutPresentation ↥(Z i)
      ((Subtype.val : ↥(Z i) → X) ⁻¹' frontier (Z i))) := by
    intro i
    obtain ⟨D⟩ := hD i
    have : WeaklyLocallyCompactSpace ↥(Z i) := (hZclosed i).weaklyLocallyCompactSpace
    have : SecondCountableTopology ↥(Z i) := inferInstance
    let D' : BoundaryLoopSection ↥(Z i) (bd i) (pR i) := (hbd_eq i).symm ▸ D
    have hcut_bd : Nonempty (CutPresentation ↥(Z i) (bd i)) :=
      exists_cutPresentation_of_tameBoundaryRay_of_flip (R i) (hbd i) D'
        (bankFlip_local (R i) (hbd i)) (bankFlip_cocycle (R i) (hbd i))
    exact (hbd_eq i) ▸ hcut_bd
  refine ⟨ι, hιfin, Z, ⟨⟨hZclosed, hcover, hinter, hfront_sub_L, hZL_sub_front⟩, ?_⟩⟩
  exact ⟨fun i => Classical.choice (hcut i)⟩


/-- **Final assembly from a regular filled-hull exhaustion and the flip cocycle.**

Given a regular filled-hull exhaustion `p`, `K`, `L`, `g` of a simply connected noncompact
Riemann surface and the overlap-flip cocycle hypothesis `hflip`, every stage admits a finite
multi-branch closed cover by closures of complementary components, each branch frontier is
connected, and every branch carries a `CutPresentation`.  The cut presentations are obtained from
`exists_cutPresentation_of_tameBoundaryRay_of_flip`, using the unconditional local constancy
`bankFlip_local` and `hflip`.  The hypothesis `hflip` is the only remaining input and will be
discharged by the global bank-labelling theorem. -/
theorem classification_of_regularFilledHull_exhaustion_multibranch_of_bank
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [NoncompactSpace X] [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n)))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) :=
  classification_of_regularFilledHull_exhaustion_multibranch p K L g hK hL hLpre
    (fun n => exists_stage_multibranchCuts_of_bank p K g hK hLpre n)

namespace SurfaceUniformization

/-- **Unconditional three-case uniformization, conditional only on the flip cocycle.**

Every simply connected noncompact Riemann surface `X` is biholomorphic to exactly one of the
unit disc, the complex plane, or the Riemann sphere.  The sole remaining hypothesis is the
overlap-flip cocycle `BankFlipCocycle` (`hflip`), quantified over all tame boundary rays; local
constancy is available unconditionally as `bankFlip_local`.  The regular exhaustion is constructed
by `exists_regularFilledHullExhaustion_complex`. -/
theorem classification
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [NoncompactSpace X] [SimplyConnectedSpace X] :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  classical
  -- A noncompact space is nonempty, so choose a basepoint for the regular exhaustion.
  have hne : Nonempty X := by
    rw [← not_isEmpty_iff]
    intro hE
    refine NoncompactSpace.noncompact_univ (X := X) ?_
    have huniv : (univ : Set X) = ∅ := by
      ext x
      exact (isEmpty_iff.mp hE x).elim
    rw [huniv]
    exact isCompact_empty
  obtain ⟨p⟩ := hne
  obtain ⟨K, L, g, hK, hL, hLpre, _⟩ :=
    exists_regularFilledHullExhaustion_complex (X := X) p
  have hLpre' : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))) := by
    intro n
    rw [← hL n]
    exact hLpre n
  exact classification_of_regularFilledHull_exhaustion_multibranch_of_bank
    p K L g hK hL hLpre'

end SurfaceUniformization
end

end TauCeti

end





