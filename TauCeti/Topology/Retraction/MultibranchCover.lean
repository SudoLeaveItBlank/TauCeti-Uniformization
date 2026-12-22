/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FilledHullBoundaryComponents
public import TauCeti.Topology.FilledHullGlue
public import TauCeti.Geometry.Manifold.LocallyFlat.RootedSeparation

/-!
# Multi-branch cover by complementary components of a regular filled hull

For a simply connected noncompact manifold `X` and a regular sublevel `K = {g ≤ 0}` with
`L = relCompactFilledHull X K` connected, the complement `Lᶜ` is a finite disjoint union of open
connected components `V i` whose frontiers are the boundary components of `L` and are connected.
Setting `Z i = closure (V i)` yields the five compatibility conditions of the finite closed cover
used by the A3/L5 assembly: closedness, covering, pairwise intersection inside `L`, frontier inside
`L`, and `L ∩ Z i` inside the frontier.  The per-branch `CutPresentation` still has to be supplied;
this file only constructs the cover and its connected frontiers from
`boundaryComponentsData_relCompactFilledHull_nonempty`, `RootedSeparation` and
`isConnected_frontier_compl_component_relCompactFilledHull`.

The auxiliary `RootedSeparation` statement is stated for a *dependent* family of boundary-component
domains `N : ι → Type`, matching `BoundaryComponentsData`; it is a private helper, not a new public
interface.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

noncomputable section

universe u

/-! ## Dependent-domain variant of `RootedSeparation` -/

private theorem exists_mem_positiveComponent_of_bicollared_frontier_dep
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
    [∀ i, PreconnectedSpace (N i)] [∀ i, Nonempty (N i)]
    {A : Set X} (hA : A.Nonempty) (f : ∀ i, N i → X) (b : ∀ i, N i × ℝ → X)
    (a : ∀ i, N i) (hb : ∀ i, IsBicollar (f i) (b i))
    (hfront : frontier A = ⋃ i, range (f i))
    (hr : ∀ i, range (f i) ⊆ A) (hneg : ∀ i, b i '' (univ ×ˢ Iio 0) ⊆ A)
    (hpos : ∀ i, b i '' (univ ×ˢ Ioi 0) ⊆
      connectedComponentIn (range (f i))ᶜ (b i (a i, 1))) {x : X} (hx : x ∈ Aᶜ) :
    ∃ i, x ∈ connectedComponentIn (range (f i))ᶜ (b i (a i, 1)) := by
  obtain ⟨y, hy⟩ := nonempty_frontier_connectedComponentIn_compl hA hx
  have hyA := frontier_connectedComponentIn_compl_subset_frontier x hy
  rw [hfront] at hyA
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hyA
  obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.mp (frontier_subset_closure hy) (range (b i))
    (hb i).isOpenEmbedding.isOpen_range ((hb i).range_subset_range hyi)
  have hzA := connectedComponentIn_subset Aᶜ x hzC
  have hzside : z ∈ b i '' (univ ×ˢ Ioi 0) ∪ b i '' (univ ×ˢ Iio 0) := by
    rw [← (hb i).range_diff_range_eq_union]
    exact ⟨hzU, fun hzS ↦ hzA (hr i hzS)⟩
  have hzV := hpos i (hzside.resolve_right (fun hn ↦ hzA (hneg i hn)))
  have hxC : x ∈ connectedComponentIn Aᶜ z :=
    connectedComponentIn_eq hzC ▸ mem_connectedComponentIn hx
  have hxV := connectedComponentIn_mono z (compl_subset_compl.mpr (hr i)) hxC
  exact ⟨i, (connectedComponentIn_eq hzV).symm ▸ hxV⟩

private theorem exists_connectedComponentIn_compl_family_of_bicollared_frontier_dep
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
    [∀ i, PreconnectedSpace (N i)] [∀ i, Nonempty (N i)]
    {A : Set X} (hA : IsClosed A) (hconn : IsConnected A)
    (f : ∀ i, N i → X) (b : ∀ i, N i × ℝ → X)
    (hb : ∀ i, IsBicollar (f i) (b i))
    (hsep : ∀ i, ¬ IsPreconnected (range (f i))ᶜ)
    (hfront : frontier A = ⋃ i, range (f i))
    (hd : Pairwise (fun i j ↦ Disjoint (range (f i)) (range (f j))))
    (hneg : ∀ i, b i '' (univ ×ˢ Iio 0) ⊆ A)
    (hpos : ∀ i, Disjoint (b i '' (univ ×ˢ Ioi 0)) A) :
    ∃ V : ι → Set X,
      (∀ i, IsOpen (V i) ∧ IsConnected (V i) ∧ Disjoint (V i) A ∧
        frontier (V i) = range (f i) ∧ b i '' (univ ×ˢ Ioi 0) ⊆ V i) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (⋃ i, V i) = Aᶜ ∧
      ∀ x ∈ Aᶜ, ∃! i, connectedComponentIn Aᶜ x = V i := by
  classical
  let a : ∀ i, N i := fun i => Classical.choice inferInstance
  let V (i : ι) := connectedComponentIn (range (f i))ᶜ (b i (a i, 1))
  have hr (i : ι) : range (f i) ⊆ A := by
    rw [← hA.closure_eq]
    exact (subset_iUnion (fun j ↦ range (f j)) i).trans
      (hfront.symm ▸ frontier_subset_closure)
  have hV (i : ι) : IsOpen (V i) ∧ IsConnected (V i) ∧ Disjoint (V i) A ∧
      frontier (V i) = range (f i) ∧ b i '' (univ ×ˢ Ioi 0) ⊆ V i := by
    obtain ⟨ho, hoB, hc, _, hdSides, hu, hs, hnegSide, _, _⟩ :=
      (hb i).components_of_not_isPreconnected_compl (a i) (hsep i)
    have hfrontV := (hb i).frontier_eq_range ho hoB hdSides hu.symm (s := Ioi 0)
      (by simp) (fun p hp ↦ hs (mem_image_of_mem _ hp))
    exact ⟨ho, hc,
      (hb i).disjoint_connectedComponentIn_compl_range_of_root
        hconn.isPreconnected (hr i) (hpos i) (a i) ho (hdSides.mono_right hnegSide) hfrontV.le,
      hfrontV, hs⟩
  have hsub (i : ι) : V i ⊆ Aᶜ := by
    obtain ⟨_, _, hVdisj, _, _⟩ := hV i
    exact fun _ hx ↦ disjoint_left.mp hVdisj hx
  have hcomponent (i : ι) {x : X} (hx : x ∈ V i) :
      connectedComponentIn Aᶜ x = V i :=
    connectedComponentIn_eq_of_mem_of_subset (compl_subset_compl.mpr (hr i)) hx (hsub i)
  have hdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    have heq := (hcomponent i hxi).symm.trans (hcomponent j hxj)
    obtain ⟨_, _, _, hfi, _⟩ := hV i
    obtain ⟨_, _, _, hfj, _⟩ := hV j
    have hfr : range (f i) = range (f j) := by
      rw [← hfi, ← hfj, heq]
    exact disjoint_left.mp (hd hij) (mem_range_self (a i)) (hfr ▸ mem_range_self (a i))
  have hcover {x : X} (hx : x ∈ Aᶜ) : ∃ i, x ∈ V i :=
    exists_mem_positiveComponent_of_bicollared_frontier_dep hconn.nonempty f b a hb hfront hr hneg
      (fun i ↦ by
        obtain ⟨_, _, _, _, hVpos⟩ := hV i
        exact hVpos) hx
  refine ⟨V, hV, hdisj, subset_antisymm (iUnion_subset hsub) ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcover hx
    exact mem_iUnion.mpr ⟨i, hi⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcover hx
    refine ⟨i, hcomponent i hi, ?_⟩
    intro j hj
    by_contra hji
    exact disjoint_left.mp (hdisj hji) (hj ▸ mem_connectedComponentIn hx) hi


section SmallLemmas

variable {X : Type*} [TopologicalSpace X]

/-! ## 0. Small lemmas -/

/-- If `V` is open and `interior (closure V) = V` (regular open), then
`frontier (closure V) = frontier V`. -/
private lemma frontier_closure_eq_frontier_of_interior_closure_eq {V : Set X}
    (hVopen : IsOpen V) (hreg : interior (closure V) = V) :
    frontier (closure V) = frontier V := by
  rw [← closure_sdiff_interior (closure V), ← closure_sdiff_interior V,
    closure_closure, hreg, hVopen.interior_eq]

/-- In a regular open set `U`, every member of a finite pairwise disjoint open cover is regular
open. -/
private lemma interior_closure_eq_of_open_component {U : Set X}
    (hUreg : interior (closure U) = U) {ι : Type*} [Finite ι] {V : ι → Set X}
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
        simp only [mem_sdiff, hcover, mem_iUnion, mem_compl_iff, mem_singleton_iff,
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

/-- If `V ⊆ Lᶜ`, `frontier V ⊆ L`, and `V` is open, then `L ∩ closure V = frontier V`. -/
private lemma inter_eq_frontier_of_open_subset_compl {L V : Set X}
    (hVopen : IsOpen V) (hVsub : V ⊆ Lᶜ) (hfront_sub : frontier V ⊆ L) :
    L ∩ closure V = frontier V := by
  apply Subset.antisymm
  · rintro x ⟨hxL, hxcl⟩
    have hxnotV : x ∉ V := fun hxV => (hVsub hxV) hxL
    rw [← closure_sdiff_interior V, hVopen.interior_eq]
    exact ⟨hxcl, hxnotV⟩
  · intro x hx
    exact ⟨hfront_sub hx, frontier_subset_closure hx⟩

end SmallLemmas

section GeneralManifold

variable {E H : Type*} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM ∞ X]
  [T2Space X] [SigmaCompactSpace X] [LocallyPathConnectedSpace X] [LocallyConnectedSpace X]
  [PreconnectedSpace X] [NoncompactSpace X] [SimplyConnectedSpace X]

theorem exists_multibranchCover_of_regular_sublevel
    {g : X → ℝ} (hg : ContMDiff IM 𝓘(ℝ) ∞ g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hlevelCompact : IsCompact {x | g x = 0})
    (hKpre : IsPreconnected {x | g x ≤ 0})
    (hKne : (interior {x | g x ≤ 0}).Nonempty)
    (hLconn : IsConnected (relCompactFilledHull X {x | g x ≤ 0})) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → Set X),
      (∀ i, IsOpen (V i)) ∧
      (∀ i, IsConnected (V i)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (relCompactFilledHull X {x | g x ≤ 0})ᶜ = ⋃ i, V i ∧
      -- The five compatibility conditions for Z i := closure (V i):
      (∀ i, IsClosed (closure (V i))) ∧
      (∀ x, x ∈ relCompactFilledHull X {x | g x ≤ 0} ∨ ∃ i, x ∈ closure (V i)) ∧
      (∀ i j, i ≠ j → closure (V i) ∩ closure (V j) ⊆
        relCompactFilledHull X {x | g x ≤ 0}) ∧
      (∀ i, frontier (range (Subtype.val : ↥(closure (V i)) → X)) ⊆
        relCompactFilledHull X {x | g x ≤ 0}) ∧
      (∀ i, relCompactFilledHull X {x | g x ≤ 0} ∩
        range (Subtype.val : ↥(closure (V i)) → X) ⊆
        frontier (range (Subtype.val : ↥(closure (V i)) → X))) ∧
      -- Each branch frontier is connected (L2; no one-endedness needed):
      (∀ i, IsConnected (frontier (range (Subtype.val : ↥(closure (V i)) → X)))) := by
  classical
  have hH : Subsingleton (deRhamCohomology IM X 1) :=
    subsingleton_deRhamCohomology_one_of_simplyConnectedSpace (I := IM) (M := X)
  set L : Set X := relCompactFilledHull X {x | g x ≤ 0}
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull
    (isClosed_le hg.continuous continuous_const)
  -- Regular closedness of L, hence regular openness of Lᶜ.
  have hLreg : closure (interior L) = L := by
    have hFr : FilledHullRegularity (X := X) {x : X | g x ≤ 0} :=
      filledHullRegularity_of_isRegularValue hg hreg hKpre hKne
    exact closure_interior_relCompactFilledHull hFr
  have hUreg : interior (closure Lᶜ) = Lᶜ := by
    rw [closure_compl, interior_compl, hLreg]
  -- Boundary components with nonempty domains.
  obtain ⟨ι, hιfin, N, htop, hpre, hcomp, hNne, c, hdisj, hcover_fr⟩ :=
    boundaryComponentsData_relCompactFilledHull_nonempty (IM := IM)
      (g := g) hg hreg hlevelCompact hKpre hKne
  let _ : ∀ i, TopologicalSpace (N i) := htop
  let _ : ∀ i, PreconnectedSpace (N i) := hpre
  let _ : ∀ i, CompactSpace (N i) := hcomp
  have _ : ∀ i, Nonempty (N i) := hNne
  -- Flip the bicollar orientation: `BoundaryComponentData` has positive side in `interior L`,
  -- while `RootedSeparation` wants the negative side in `L`.
  let b' : ∀ i, N i × ℝ → X := fun i => (c i).b ∘ Prod.map id Neg.neg
  have hb' : ∀ i, IsBicollar (c i).f (b' i) := fun i =>
    (c i).isBicollar.comp_prodMap_id_neg
  have hfrontEq : frontier L = ⋃ i, range (c i).f := by
    apply Subset.antisymm hcover_fr
    exact iUnion_subset fun i => (c i).range_subset_frontier
  -- Each boundary component is closed and separating (H¹_dR = 0).
  have hclosed_range : ∀ i, IsClosed (range (c i).f) := by
    intro i
    have hcompct : IsCompact (range (c i).f) :=
      isCompact_range (c i).isBicollar.continuous
    exact hcompct.isClosed
  have hsep : ∀ i, ¬ IsPreconnected (range (c i).f)ᶜ := fun i =>
    IsBicollar.not_isPreconnected_compl_range hH (c i).isBicollar (hclosed_range i)
  -- Negative/positive collar sides for the flipped bicollar.
  have hneg : ∀ i, b' i '' (univ ×ˢ Iio (0 : ℝ)) ⊆ L := by
    intro i
    rintro x ⟨⟨a, t⟩, ht, rfl⟩
    have ht' : t < 0 := by simpa using ht.2
    have htpos : 0 < -t := by linarith
    have hmem : (c i).b (a, -t) ∈ (c i).b '' (univ ×ˢ Ioi (0 : ℝ)) :=
      mem_image_of_mem _ ⟨mem_univ a, htpos⟩
    exact interior_subset ((c i).positive_side_subset hmem)
  have hpos : ∀ i, Disjoint (b' i '' (univ ×ˢ Ioi (0 : ℝ))) L := by
    intro i
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨⟨a, t⟩, ht, rfl⟩ hxL
    have ht' : 0 < t := by simpa using ht.2
    have htneg : -t < 0 := by linarith
    have hmem : (c i).b (a, -t) ∈ (c i).b '' (univ ×ˢ Iio (0 : ℝ)) :=
      mem_image_of_mem _ ⟨mem_univ a, htneg⟩
    exact (c i).negative_side_subset hmem hxL
  -- Complementary components from RootedSeparation.
  obtain ⟨V, hVprop, hVdisj, hVunion, hVuniq⟩ :=
    exists_connectedComponentIn_compl_family_of_bicollared_frontier_dep (A := L)
      hLclosed hLconn (fun i => (c i).f) b' hb' hsep hfrontEq hdisj hneg hpos
  have hVopen : ∀ i, IsOpen (V i) := fun i => (hVprop i).1
  have hVconn : ∀ i, IsConnected (V i) := fun i => (hVprop i).2.1
  have hVsub : ∀ i, V i ⊆ Lᶜ := fun i x hx =>
    disjoint_left.mp (hVprop i).2.2.1 hx
  have hVfront : ∀ i, frontier (V i) = range (c i).f := fun i => (hVprop i).2.2.2.1
  have hVreg : ∀ i, interior (closure (V i)) = V i := fun i =>
    interior_closure_eq_of_open_component hUreg hVopen hVdisj hVunion.symm i
  have hfront_closure : ∀ i, frontier (closure (V i)) = frontier (V i) := fun i =>
    frontier_closure_eq_frontier_of_interior_closure_eq (hVopen i) (hVreg i)
  have hfront_sub_L : ∀ i, frontier (V i) ⊆ L := by
    intro i
    rw [hVfront i]
    intro x hx
    exact hLclosed.closure_eq ▸ frontier_subset_closure ((c i).range_subset_frontier hx)
  -- `V i` is the component of `Lᶜ` through any of its points.
  have hVcomp (i : ι) {z : X} (hz : z ∈ V i) :
      connectedComponentIn Lᶜ z = V i := by
    obtain ⟨k, hk, -⟩ := hVuniq z (hVsub i hz)
    have hki : k = i := by
      by_contra hne
      have hzVk : z ∈ V k := by
        rw [← hk]
        exact mem_connectedComponentIn (hVsub i hz)
      exact Set.disjoint_left.mp (hVdisj hne) hzVk hz
    exact hk.trans (by rw [hki])
  -- Each `frontier (V i)` is connected by L2.
  have hVfront_conn : ∀ i, IsConnected (frontier (V i)) := by
    intro i
    obtain ⟨z0, hz0⟩ := (hVconn i).nonempty
    have hL2 := isConnected_frontier_compl_component_relCompactFilledHull
      (IM := IM) (M := X) hH hg hreg hlevelCompact hKpre hKne (hVsub i hz0)
    rw [hVcomp i hz0] at hL2
    exact hL2
  refine ⟨ι, hιfin, V, hVopen, hVconn, hVdisj, hVunion.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isClosed_closure
  · intro x
    by_cases hx : x ∈ L
    · exact Or.inl hx
    · refine Or.inr ?_
      have hxU : x ∈ Lᶜ := hx
      rw [← hVunion] at hxU
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU
      exact ⟨i, subset_closure hxi⟩
  · intro i j hij
    rintro x ⟨hxi, hxj⟩
    by_contra hxL
    have hxU : x ∈ Lᶜ := hxL
    rw [← hVunion] at hxU
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
    have hxclosure_i : x ∈ closure (V i) := hxi
    have hxclosure_j : x ∈ closure (V j) := hxj
    have hki : k = i := by
      by_contra hne
      have hdisj_ki : Disjoint (V k) (V i) := hVdisj hne
      have hxVk : x ∈ V k := by
        rw [← hVcomp k hxk]
        exact mem_connectedComponentIn (hVsub k hxk)
      -- `V k` is an open neighbourhood of `x` disjoint from `V i`, contradicting x∈closure.
      have hne_inter : (V k ∩ V i).Nonempty := by
        have := mem_closure_iff.mp hxclosure_i (V k) (hVopen k) hxVk
        exact this
      obtain ⟨y, hyk, hyi⟩ := hne_inter
      exact Set.disjoint_left.mp hdisj_ki hyk hyi
    have hkj : k = j := by
      by_contra hne
      have hdisj_kj : Disjoint (V k) (V j) := hVdisj hne
      have hxVk : x ∈ V k := by
        rw [← hVcomp k hxk]
        exact mem_connectedComponentIn (hVsub k hxk)
      have hne_inter : (V k ∩ V j).Nonempty :=
        mem_closure_iff.mp hxclosure_j (V k) (hVopen k) hxVk
      obtain ⟨y, hyk, hyj⟩ := hne_inter
      exact Set.disjoint_left.mp hdisj_kj hyk hyj
    exact hij (hki.symm.trans hkj)
  · intro i
    rw [Subtype.range_coe, hfront_closure i, hVfront i]
    simpa only [L, hVfront i] using hfront_sub_L i
  · intro i
    rw [Subtype.range_coe, hfront_closure i]
    simpa only [L] using
      (inter_eq_frontier_of_open_subset_compl (hVopen i) (hVsub i) (hfront_sub_L i)).subset
  · intro i
    rw [Subtype.range_coe, hfront_closure i, hVfront i]
    simpa [hVfront i] using hVfront_conn i

end GeneralManifold

end

end TauCeti


end
