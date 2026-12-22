/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.NormalProperRay
public import TauCeti.Topology.Retraction.MultibranchCover
public import TauCeti.Topology.Retraction.BranchTameRayGaps
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic

/-!
# Instantiating the branch tame boundary ray on branches of a multi-branch cover

`TauCeti.nonempty_tameBoundaryRay_of_branch` produces a `TameBoundaryRay` on a branch `Z` at a
boundary component `c` of a closed set `D`, from the branch hypotheses and a real coordinate on the
boundary parameter space `N`.  This file discharges those hypotheses for branches that arise as
closures of complementary components.

## Main results

* `TauCeti.locallyPathConnectedSpace_of_bicollar_domain`: the domain `N` of a bicollar into a
  locally path connected space is locally path connected.
* `TauCeti.locallyPathConnectedSpace_of_branch_closure`: a closed branch `Z = closure V` whose
  frontier is the image of a boundary component and which contains the negative side of the
  bicollar is locally path connected, as soon as the ambient space is.
* `TauCeti.nonempty_tameBoundaryRay_of_branch_closure`: the general instantiation theorem.
* `TauCeti.nonempty_tameBoundaryRay_on_multibranchCover`: for a finite disjoint open cover of the
  complement of a closed set by connected components `V i`, with matching boundary components
  `c i` and charts on their parameter spaces, every branch `closure (V i)` carries a tame boundary
  ray.
* `TauCeti.exists_tameBoundaryRay_on_multibranchCover`: the unconditional version for the
  multi-branch cover of a regular filled hull of a smooth real function on a simply connected
  noncompact complex curve; the boundary components are the regular-level components through the
  branch frontier points, and the matching `frontier (closure (V i)) = range (c i).f` is proved
  from the half-space structure of a branch at its frontier.
-/

public section

open Set Topology Filter
open scoped unitInterval Manifold ContDiff

set_option linter.longDeclaration.maxLines 500

namespace TauCeti

noncomputable section

/-! ## Local path connectedness from a bicollar -/

/-- If a product with the real line is locally path connected, then the first factor is locally
path connected: the projection of an open path-connected neighbourhood is an open path-connected
neighbourhood. -/
lemma locallyPathConnectedSpace_of_prod_real {Y : Type*} [TopologicalSpace Y]
    [LocallyPathConnectedSpace (Y × ℝ)] : LocallyPathConnectedSpace Y := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun (x : Y) (U : Set Y) => U ∈ 𝓝 x ∧ IsPathConnected U)
    (s := fun _ U => U) ?_ ?_
  · intro y
    refine ⟨fun U => ?_⟩
    constructor
    · intro hU
      have hUprod : U ×ˢ (univ : Set ℝ) ∈ 𝓝 (y, (0 : ℝ)) :=
        by
          rw [nhds_prod_eq]
          exact Filter.prod_mem_prod hU Filter.univ_mem
      obtain ⟨V, ⟨hVopen, hVy, hVpc⟩, hVsub⟩ :=
        (isOpen_isPathConnected_basis (y, (0 : ℝ))).mem_iff.mp hUprod
      refine ⟨Prod.fst '' V, ⟨?_, hVpc.image continuous_fst⟩, ?_⟩
      · exact (isOpenMap_fst V hVopen).mem_nhds ⟨(y, (0 : ℝ)), hVy, rfl⟩
      · intro z hz
        obtain ⟨q, hq, rfl⟩ := hz
        exact (hVsub hq).1
    · rintro ⟨W, hW, hWU⟩
      exact Filter.mem_of_superset hW.1 hWU
  · intro y U hU
    exact hU.2

/-- The domain `N` of a bicollar `b : N × ℝ → X` into a locally path connected space `X` is
locally path connected.  Indeed `b` is an open embedding, so `N × ℝ` is an open subspace of `X`
and hence locally path connected. -/
lemma locallyPathConnectedSpace_of_bicollar_domain {X N : Type*} [TopologicalSpace X]
    [TopologicalSpace N] [LocallyPathConnectedSpace X] {D : Set X}
    (c : BoundaryComponentData X N D) : LocallyPathConnectedSpace N := by
  have hprod : LocallyPathConnectedSpace (N × ℝ) :=
    c.isBicollar.isOpenEmbedding.locallyPathConnectedSpace
  exact locallyPathConnectedSpace_of_prod_real

/-! ## Local path connectedness of a branch -/

/-- **A branch closed along a collared frontier is locally path connected.** Let `c` be a boundary
component of a closed set `D`, and let `Z = closure V` be a closed branch whose frontier is the
image of `c.f`, which meets `D` only along that image and contains the negative side of the
bicollar.  If the ambient space `X` is locally path connected and the boundary parameter space `N`
is locally path connected, then `↥Z` is locally path connected.

Interior points of `Z` inherit local path-connectedness from `X`; boundary points are covered by
collar rectangles `c.b (N' × (-ρ, 0])`, where `N'` is a path-connected neighbourhood in `N`. -/
lemma locallyPathConnectedSpace_of_branch_closure
    {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [T2Space X] [ChartedSpace ℂ X]
    {D : Set X} (c : BoundaryComponentData X N D) {V Z : Set X}
    [LocallyPathConnectedSpace N]
    (hZ : Z = closure V)
    (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    LocallyPathConnectedSpace ↥Z := by
  classical
  have hXlpc : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hZclosed : IsClosed Z := hZ ▸ isClosed_closure
  have hb := c.isBicollar
  refine LocallyPathConnectedSpace.of_bases
    (p := fun (x : ↥Z) (W : Set ↥Z) => W ∈ 𝓝 x ∧ IsPathConnected W)
    (s := fun _ W => W) ?_ ?_
  · intro z
    refine ⟨fun U => ?_⟩
    constructor
    · intro hU
      -- Write `U` as `O ∩ Z` for some open `O ⊆ X`.
      obtain ⟨O, hOopen, hzO, hOsub⟩ : ∃ O : Set X, IsOpen O ∧ (z : X) ∈ O ∧
          ∀ w : ↥Z, (w : X) ∈ O → w ∈ U := by
        obtain ⟨W, hWsub, hWopen, hzW⟩ := mem_nhds_iff.mp hU
        obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp hWopen
        refine ⟨O, hOopen, ?_, ?_⟩
        · have hz : z ∈ Subtype.val ⁻¹' O := by rw [hOeq]; exact hzW
          exact hz
        · intro w hw
          apply hWsub
          rw [← hOeq]
          exact hw
      by_cases hzf : (z : X) ∈ range c.f
      · -- A boundary point: use a collar rectangle.
        obtain ⟨y, hy⟩ := hzf
        have hpre : c.b ⁻¹' O ∈ 𝓝 (y, (0 : ℝ)) := by
          have hcont : ContinuousAt c.b (y, (0 : ℝ)) :=
            hb.isOpenEmbedding.continuous.continuousAt
          have hmemO : O ∈ 𝓝 (c.b (y, (0 : ℝ))) := by
            rw [hb.apply_zero y, hy]
            exact hOopen.mem_nhds hzO
          exact hcont.preimage_mem_nhds hmemO
        obtain ⟨N0, hN0, J0, hJ0, hN0J0⟩ := mem_nhds_prod_iff.mp hpre
        obtain ⟨N', ⟨hN'open, hyN', hN'pc⟩, hN'sub⟩ :=
          (isOpen_isPathConnected_basis y).mem_iff.mp hN0
        obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hJ0
        let ρ : ℝ := δ / 2
        have hρpos : 0 < ρ := by positivity
        have hIoo_sub : Ioo (-ρ) ρ ⊆ J0 := by
          intro t ht
          apply hδball
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          have hρeq : ρ = δ / 2 := rfl
          constructor <;> linarith [ht.1, ht.2, hδpos, hρeq]
        -- The closed collar rectangle inside the branch.
        let Q : Set X := c.b '' (N' ×ˢ Ioc (-ρ) 0)
        have hQZ : Q ⊆ Z := by
          rintro x ⟨⟨y', t⟩, ⟨_hy'N', ht⟩, rfl⟩
          change t ∈ Ioc (-ρ) 0 at ht
          rcases eq_or_lt_of_le ht.2 with ht0 | htneg
          · have : c.b (y', t) ∈ range c.f := by
              rw [ht0, hb.apply_zero]
              exact ⟨y', rfl⟩
            rw [← hfront] at this
            exact hZclosed.frontier_subset this
          · exact hneg ⟨(y', t), ⟨mem_univ _, htneg⟩, rfl⟩
        have hQpc : IsPathConnected Q := by
          have hIpc : IsPathConnected (Ioc (-ρ) (0 : ℝ)) :=
            (convex_Ioc (-ρ) 0).isPathConnected ⟨0, by constructor <;> linarith⟩
          exact (hN'pc.prod hIpc).image hb.isOpenEmbedding.continuous
        -- The open collar rectangle and its trace on `Z`.
        let O' : Set X := c.b '' (N' ×ˢ Ioo (-ρ) ρ)
        have hO'open : IsOpen O' :=
          hb.isOpenEmbedding.isOpenMap _ (hN'open.prod isOpen_Ioo)
        have hzO' : (z : X) ∈ O' :=
          ⟨(y, 0), ⟨hyN', ⟨by linarith, by linarith⟩⟩, by rw [hb.apply_zero, hy]⟩
        have hO'subO : O' ⊆ O := by
          rintro x ⟨⟨y', t⟩, ⟨hy'N', ht⟩, rfl⟩
          change t ∈ Ioo (-ρ) ρ at ht
          exact hN0J0 ⟨hN'sub hy'N', hIoo_sub ht⟩
        have hO'Z : O' ∩ Z = Q := by
          have hZB := branch_inter_bicollar c hZclosed hfront hZD hneg
          have hO'Zrange : O' ⊆ range c.b := by
            rintro x ⟨⟨y', t⟩, _, rfl⟩
            exact ⟨(y', t), rfl⟩
          have hstep1 : O' ∩ Z = O' ∩ (Z ∩ range c.b) := by
            ext x
            constructor
            · rintro ⟨hxO, hxZ⟩
              exact ⟨hxO, hxZ, hO'Zrange hxO⟩
            · rintro ⟨hxO, hxZ, -⟩
              exact ⟨hxO, hxZ⟩
          rw [hstep1, hZB]
          calc O' ∩ c.b '' (univ ×ˢ Iic (0 : ℝ))
              = c.b '' (N' ×ˢ Ioo (-ρ) ρ) ∩ c.b '' (univ ×ˢ Iic (0 : ℝ)) := rfl
            _ = c.b '' ((N' ×ˢ Ioo (-ρ) ρ) ∩ (univ ×ˢ Iic (0 : ℝ))) := by
                rw [Set.image_inter hb.isOpenEmbedding.injective]
            _ = Q := by
                congr 1
                ext p
                rcases p with ⟨y', t⟩
                simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioo, mem_Iic,
                  mem_Ioc]
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩
                  exact ⟨h1, h2.1, h3⟩
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨h1, h2, by linarith [h3, hρpos]⟩, h3⟩
        have hQnhds : Subtype.val ⁻¹' Q ∈ 𝓝 z := by
          have hO'nhds : O' ∈ 𝓝 (z : X) := hO'open.mem_nhds hzO'
          have hpre' : Subtype.val ⁻¹' O' ∈ 𝓝 z :=
            continuous_subtypeVal.continuousAt.preimage_mem_nhds hO'nhds
          have hEq : (Subtype.val : ↥Z → X) ⁻¹' O' = (Subtype.val : ↥Z → X) ⁻¹' Q := by
            ext w
            simp only [mem_preimage]
            constructor
            · intro hw
              have hmem : (w : X) ∈ O' ∩ Z := ⟨hw, w.property⟩
              rwa [hO'Z] at hmem
            · intro hw
              have hmem : (w : X) ∈ O' ∩ Z := by rw [hO'Z]; exact hw
              exact hmem.1
          rwa [← hEq]
        refine ⟨Subtype.val ⁻¹' Q, ⟨hQnhds, hQpc.preimage_coe hQZ⟩, ?_⟩
        intro w hw
        have hwQ : (w : X) ∈ Q := hw
        have hwO' : (w : X) ∈ O' := by
          have hmem : (w : X) ∈ O' ∩ Z := by rw [hO'Z]; exact hwQ
          exact hmem.1
        exact hOsub w (hO'subO hwO')
      · -- An interior point: inherit a path-connected neighbourhood from `X`.
        have hzZ : (z : X) ∈ Z := z.property
        have hzint : (z : X) ∈ interior Z := by
          rw [mem_interior_iff_notMem_frontier hzZ, hfront]
          exact hzf
        obtain ⟨P, ⟨hPopen, hzP, hPpc⟩, hPsub⟩ :=
          (isOpen_isPathConnected_basis (z : X)).mem_iff.mp
            ((hOopen.inter isOpen_interior).mem_nhds ⟨hzO, hzint⟩)
        have hPZ : P ⊆ Z := hPsub.trans inter_subset_right |>.trans interior_subset
        refine ⟨Subtype.val ⁻¹' P, ⟨?_, hPpc.preimage_coe hPZ⟩, ?_⟩
        · exact (hPopen.preimage continuous_subtypeVal).mem_nhds hzP
        · intro w hw
          have hwP : (w : X) ∈ P := hw
          exact hOsub w (hPsub hwP).1
    · rintro ⟨W, ⟨hWnhds, -⟩, hWU⟩
      exact Filter.mem_of_superset hWnhds hWU
  · intro z W hW
    exact hW.2

/-! ## General instantiation of the branch tame boundary ray -/

/-- **A tame boundary ray on a closed branch `Z = closure V`.**  Let `c` be a boundary component of
a closed set `D` and `Z = closure V` a closed branch with connected `V`, frontier equal to
`range c.f`, meeting `D` only along that frontier, and containing the negative side of the
bicollar.  Assume `Z` is noncompact (as for a complementary component of a filled hull) and that
`N` is compact and nonempty.  Then every basepoint `p` of `Z` over `c.f y0`, where `e` is a real
coordinate on `N` at `y0`, carries a `TameBoundaryRay` on `↥Z`.

This is `TauCeti.nonempty_tameBoundaryRay_of_branch` with all topological instances and the
local-path-connectedness hypotheses discharged from the geometry of the branch. -/
theorem nonempty_tameBoundaryRay_of_branch_closure
    {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [T2Space X] [ChartedSpace ℂ X]
    [SigmaCompactSpace X]
    {D : Set X} (c : BoundaryComponentData X N D) {V Z : Set X}
    [Nonempty N] [CompactSpace N]
    (hZ : Z = closure V)
    (hVconn : IsConnected V)
    (hZnoncompact : ¬ IsCompact Z)
    (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (e : OpenPartialHomeomorph N ℝ) (y0 : N) (hy0 : y0 ∈ e.source)
    (p : ↥Z) (hpX : (p : X) = c.f y0) :
    Nonempty (TameBoundaryRay ↥Z {z : ↥Z | (z : X) ∈ range c.f} p) := by
  classical
  have hZclosed : IsClosed Z := hZ ▸ isClosed_closure
  -- Ambient local compactness and local path-connectedness of a complex charted space.
  have hXlpc : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hXlc : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have hNlpc : LocallyPathConnectedSpace N := locallyPathConnectedSpace_of_bicollar_domain c
  -- The branch is preconnected, noncompact, weakly locally compact and σ-compact.
  have hZpre : IsPreconnected Z := hZ ▸ hVconn.isPreconnected.closure
  have hZpre' : PreconnectedSpace ↥Z := Subtype.preconnectedSpace hZpre
  have hZweak : WeaklyLocallyCompactSpace ↥Z := hZclosed.weaklyLocallyCompactSpace
  have hZsigma : SigmaCompactSpace ↥Z := hZclosed.sigmaCompactSpace
  have hZnoncomp : NoncompactSpace ↥Z :=
    ⟨fun hcomp => hZnoncompact (by
      simpa [Subtype.range_coe] using hcomp.image continuous_subtypeVal)⟩
  have hZlpc : LocallyPathConnectedSpace ↥Z :=
    locallyPathConnectedSpace_of_branch_closure c hZ hfront hZD hneg
  exact nonempty_tameBoundaryRay_of_branch c hZclosed hfront hZD hneg e y0 hy0 p hpX

/-! ## Instantiation on all branches of a multi-branch cover -/

/-- **Tame boundary rays on every branch of a multi-branch cover.**  Let `V : ι → Set X` be a
finite family of pairwise disjoint open connected sets covering the complement of a closed set `L`,
and let `c i : BoundaryComponentData X (N i) L` be matching boundary components with compact,
preconnected, nonempty parameter spaces.  Assume:

* `frontier (closure (V i)) = range (c i).f` (the matching of a branch with its boundary
  component);
* `L ∩ closure (V i) ⊆ frontier (closure (V i))` (the fifth compatibility condition of the cover);
* each `closure (V i)` is noncompact (the hole-filling property);
* `e i` is a real chart on `N i` at the basepoint `y0 i`.

Then every branch `closure (V i)` carries a tame boundary ray based at any point over
`(c i).f (y0 i)`.  The negative side and the intersection condition for the branch are derived
from the cover and boundary data. -/
theorem nonempty_tameBoundaryRay_on_multibranchCover
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [SigmaCompactSpace X]
    {ι : Type*} [Finite ι] {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
    [∀ i, Nonempty (N i)] [∀ i, CompactSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    {L : Set X} (V : ι → Set X) (c : ∀ i, BoundaryComponentData X (N i) L)
    (hLclosed : IsClosed L)
    (hVopen : ∀ i, IsOpen (V i)) (hVconn : ∀ i, IsConnected (V i))
    (hVdisj : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hVunion : Lᶜ = ⋃ i, V i)
    (hLinter : ∀ i, L ∩ closure (V i) ⊆ frontier (closure (V i)))
    (hfront : ∀ i, frontier (closure (V i)) = range (c i).f)
    (hZnoncompact : ∀ i, ¬ IsCompact (closure (V i)))
    (e : ∀ i, OpenPartialHomeomorph (N i) ℝ) (y0 : ∀ i, N i)
    (hy0 : ∀ i, y0 i ∈ (e i).source) :
    ∀ i : ι, ∃ p : ↥(closure (V i)),
      Nonempty (TameBoundaryRay ↥(closure (V i))
        {z : ↥(closure (V i)) | (z : X) ∈ range (c i).f} p) := by
  classical
  have hVsub : ∀ i, V i ⊆ Lᶜ := by
    intro i x hx
    rw [hVunion]
    exact mem_iUnion.mpr ⟨i, hx⟩
  -- Every `V i` is a connected component of `Lᶜ`.
  have hVcomp : ∀ i {z : X}, z ∈ V i → connectedComponentIn Lᶜ z = V i := by
    intro i z hz
    refine subset_antisymm ?_ ?_
    · have hpre : IsPreconnected (connectedComponentIn Lᶜ z) := isPreconnected_connectedComponentIn
      have hother_open : IsOpen (⋃ j ∈ ({i}ᶜ : Set ι), V j) :=
        isOpen_iUnion fun j => isOpen_iUnion fun _ => hVopen j
      have hdisj' : Disjoint (V i) (⋃ j ∈ ({i}ᶜ : Set ι), V j) := by
        rw [Set.disjoint_left]
        intro x hxi hxU
        obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxU
        have hji' : i ≠ j := by
          exact Ne.symm (by simpa using hji)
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
  -- The frontier of a branch equals the frontier of the open component it closes.
  have hfront_closure_eq : ∀ i, frontier (V i) = frontier (closure (V i)) := by
    intro i
    rw [(hVopen i).frontier_eq]
    apply subset_antisymm
    · intro x hx
      obtain ⟨hxcl, hxnotV⟩ := hx
      -- `x` lies in `L`, hence in `L ∩ closure (V i)`.
      have hxL : x ∈ L := by
        by_contra hxL
        have hxLc : x ∈ Lᶜ := hxL
        have hxU : x ∈ ⋃ j, V j := by rwa [← hVunion]
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
        by_cases hji : j = i
        · exact hxnotV (hji ▸ hxj)
        · exfalso
          obtain ⟨w, hwVj, hwVi⟩ :=
            mem_closure_iff.mp hxcl (V j) (hVopen j) hxj
          exact Set.disjoint_left.mp (hVdisj (Ne.symm hji)) hwVi hwVj
      exact hLinter i ⟨hxL, hxcl⟩
    · intro x hx
      have hxnotV : x ∉ V i := by
        intro hxV
        have hxint : x ∈ interior (closure (V i)) :=
          interior_maximal subset_closure (hVopen i) hxV
        exact Set.disjoint_left.mp disjoint_interior_frontier hxint hx
      exact ⟨by simpa using frontier_subset_closure hx, hxnotV⟩
  -- The intersection condition and the negative-side inclusion for each branch.
  have hZD : ∀ i, ∀ z ∈ L, z ∈ closure (V i) → z ∈ range (c i).f := by
    intro i z hzL hzZ
    rw [← hfront i]
    exact hLinter i ⟨hzL, hzZ⟩
  have hneg : ∀ i, (c i).b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ closure (V i) := by
    intro i
    obtain ⟨zi, hzi⟩ := (hVconn i).nonempty
    have hVeq : connectedComponentIn Lᶜ zi = V i := hVcomp i hzi
    intro x hx
    obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := hx
    have htneg : t < 0 := ht
    have hρ : 0 < -2 * t := by linarith
    have hy : (c i).f y ∈ frontier (connectedComponentIn Lᶜ zi) := by
      rw [hVeq, hfront_closure_eq i, hfront i]
      exact ⟨y, rfl⟩
    have hstrip := (c i).negative_strip_subset_of_frontier hLclosed hρ
      (Z := connectedComponentIn Lᶜ zi) rfl hy
    have hmem : (c i).b (y, t) ∈ connectedComponentIn Lᶜ zi := by
      apply hstrip
      refine ⟨(y, t), ⟨mem_univ _, ?_⟩, rfl⟩
      constructor <;> linarith
    rw [hVeq] at hmem
    exact subset_closure hmem
  intro i
  -- A basepoint over `(c i).f (y0 i)`.
  have hbase : (c i).f (y0 i) ∈ closure (V i) := by
    have hmem : (c i).f (y0 i) ∈ frontier (closure (V i)) := by
      rw [hfront i]
      exact ⟨y0 i, rfl⟩
    simpa using frontier_subset_closure hmem
  let p : ↥(closure (V i)) := ⟨(c i).f (y0 i), hbase⟩
  refine ⟨p, ?_⟩
  exact nonempty_tameBoundaryRay_of_branch_closure (c i) (V := V i) (Z := closure (V i))
    rfl (hVconn i) (hZnoncompact i) (hfront i) (hZD i) (hneg i)
    (e i) (y0 i) (hy0 i) p rfl

/-! ## The frontier of a regular filled hull is clopen in its regular level -/

/-- The frontier of a regular filled hull is clopen inside the regular level `{g = 0}`.  This is
the same statement as the private helper of `TauCeti.FilledHullBoundaryComponents`, restated here
so that the explicit branch construction below has access to it. -/
private theorem isClopen_frontier_relCompactFilledHull {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM 1 M] [T2Space M]
    [LocallyConnectedSpace M]
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0) :
    IsClopen {y : {x : M // g x = 0} |
      (y : M) ∈ frontier (relCompactFilledHull M {x | g x ≤ 0})} := by
  set L := relCompactFilledHull M {x | g x ≤ 0}
  refine ⟨?_, ?_⟩
  · exact isClosed_frontier.preimage continuous_subtypeVal
  · have hcover : {y : {x : M // g x = 0} | (y : M) ∈ frontier L} =
        ⋃ (z : M), {y : {x : M // g x = 0} | (y : M) ∈ frontier
          (closure (connectedComponentIn Lᶜ z))} := by
      ext y
      constructor
      · intro hy
        have hy' : (y : M) ∈ frontier L := hy
        rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component (g := g) hg hreg] at hy'
        obtain ⟨z, _hz, hyz⟩ := mem_iUnion₂.mp hy'
        exact mem_iUnion.mpr ⟨z, by simpa using hyz⟩
      · intro hy
        obtain ⟨z, hz⟩ := mem_iUnion.mp hy
        rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component (g := g) hg hreg]
        by_cases hzLc : z ∈ Lᶜ
        · exact mem_iUnion₂.mpr ⟨z, hzLc, by simpa using hz⟩
        · exfalso
          have hz' : (y : M) ∈ frontier (closure (connectedComponentIn Lᶜ z)) := hz
          have hzempty : connectedComponentIn Lᶜ z = ∅ := connectedComponentIn_eq_empty hzLc
          rw [hzempty, closure_empty, frontier_empty] at hz'
          exact hz'
    rw [hcover]
    exact isOpen_iUnion fun z =>
      isOpen_frontier_closure_connectedComponentIn_compl_relCompactFilledHull (g := g) hg hreg z

/-! ## A real chart on a component of a regular level -/

/-- **A real chart on a component of a two-dimensional regular level.**  This is
`TauCeti.exists_chart_of_regularLevel_component` with the smoothness assumption weakened from real
analytic to `C¹`; its proof only uses the `C¹` regular-level atlas.  The resulting chart is the
boundary coordinate `e` of the branch half-strip construction. -/
private lemma exists_chart_of_regularLevel_component' {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M]
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue IM 𝓘(ℝ) g 0) (hE : Module.finrank ℝ E = 2)
    (y0 : {x : M // g x = 0}) :
    ∃ e : OpenPartialHomeomorph ↥(connectedComponent y0) ℝ,
      (⟨y0, mem_connectedComponent⟩ : ↥(connectedComponent y0)) ∈ e.source := by
  classical
  let : ChartedSpace (Fin 1 → ℝ) {x : M // g x = 0} :=
    regularLevelChartedSpace (𝕜 := ℝ) (f := g) (c := 0) (n := 1)
      (fun x _ => hg.contMDiffAt) hreg (by rw [Module.finrank_self, hE])
  have : LocallyConnectedSpace {x : M // g x = 0} :=
    ChartedSpace.locallyConnectedSpace (Fin 1 → ℝ) {x : M // g x = 0}
  have hKopen : IsOpen (connectedComponent y0 : Set {x : M // g x = 0}) :=
    isOpen_connectedComponent
  let eY : OpenPartialHomeomorph {x : M // g x = 0} (Fin 1 → ℝ) := chartAt (Fin 1 → ℝ) y0
  let eFin : OpenPartialHomeomorph ↥(connectedComponent y0) (Fin 1 → ℝ) :=
    eY.subtypeRestr (s := ⟨connectedComponent y0, hKopen⟩) ⟨⟨y0, mem_connectedComponent⟩⟩
  let lin : (Fin 1 → ℝ) ≃ₜ ℝ :=
    { toFun := fun f => f 0
      invFun := fun r => fun _ => r
      left_inv := by intro f; funext i; fin_cases i; rfl
      right_inv := by intro r; rfl
      continuous_toFun := continuous_apply 0
      continuous_invFun := continuous_pi fun _ => continuous_id }
  refine ⟨eFin.trans lin.toOpenPartialHomeomorph, ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    Homeomorph.toOpenPartialHomeomorph_source, mem_univ, and_true]
  simpa only [eFin, eY, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using
    mem_chart_source (Fin 1 → ℝ) y0

/-! ## Concrete instantiation from a regular sublevel -/

universe u

section Concrete

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [SigmaCompactSpace X] [PreconnectedSpace X] [NoncompactSpace X] [SimplyConnectedSpace X]

/-- **Tame boundary rays on every branch of the multi-branch cover of a regular filled hull.**  Let
`X` be a simply connected noncompact complex curve, `g : X → ℝ` a smooth function with compact
regular level `{g = 0}`, preconnected sublevel `{g ≤ 0}` with nonempty interior, and connected
relatively compact filled hull.  Then there is a finite multi-branch cover `V i` of the complement
of the filled hull, together with boundary components `c i` of the filled hull whose parameter
spaces `N i` are compact, preconnected, nonempty and locally path connected, such that

* `frontier (closure (V i)) = range (c i).f`;
* each branch frontier is connected and each branch closure is closed and noncompact;
* every branch carries a tame boundary ray based at any point over `(c i).f y0`.

The boundary components are constructed from the regular-level components meeting the branch
frontiers; the chart on `N i` is supplied by
`TauCeti.exists_chart_of_regularLevel_component`, and the matching with the branches is proved by
the half-space structure of a branch at its frontier. -/
theorem exists_tameBoundaryRay_on_multibranchCover
    [IsManifold 𝓘(ℝ, ℂ) (∞ : ℕ∞ω) X]
    {g : X → ℝ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) (∞ : ℕ∞ω) g)
    (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) g 0)
    (hlevelCompact : IsCompact {x | g x = 0})
    (hKpre : IsPreconnected {x | g x ≤ 0})
    (hKne : (interior {x | g x ≤ 0}).Nonempty)
    (hLconn : IsConnected (relCompactFilledHull X {x | g x ≤ 0})) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → Set X) (N : ι → Type u)
      (_ : ∀ i, TopologicalSpace (N i))
      (_ : ∀ i, PreconnectedSpace (N i)) (_ : ∀ i, CompactSpace (N i))
      (_ : ∀ i, Nonempty (N i)) (_ : ∀ i, LocallyPathConnectedSpace (N i))
      (c : ∀ i, BoundaryComponentData X (N i) (relCompactFilledHull X {x | g x ≤ 0})),
      (∀ i, IsOpen (V i)) ∧ (∀ i, IsConnected (V i)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (relCompactFilledHull X {x | g x ≤ 0})ᶜ = ⋃ i, V i ∧
      (∀ i, frontier (closure (V i)) = range (c i).f) ∧
      (∀ i, IsClosed (closure (V i))) ∧
      (∀ i, IsConnected (frontier (closure (V i)))) ∧
      (∀ i, ∃ p : ↥(closure (V i)),
        Nonempty (TameBoundaryRay ↥(closure (V i))
          {z : ↥(closure (V i)) | (z : X) ∈ range (c i).f} p)) := by
  classical
  set K : Set X := {x | g x ≤ 0}
  set L : Set X := relCompactFilledHull X K
  have hKclosed : IsClosed K := isClosed_le hg.continuous continuous_const
  have hXlpc : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hXlc : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  have hg1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 g := hg.of_le (by simp)
  -- The multi-branch cover of the complement of the filled hull.
  obtain ⟨ι, hιfin, V, hVopen, hVconn, hVdisj, hVunion, hZclosed, _hcoverL, _hinter,
    hfrL, hLinter0, hfrontconn0⟩ :=
    exists_multibranchCover_of_regular_sublevel (IM := 𝓘(ℝ, ℂ)) (g := g) hg hreg
      hlevelCompact hKpre hKne hLconn
  have hfrL' : ∀ i, frontier (closure (V i)) ⊆ L := by
    intro i
    simpa only [Subtype.range_coe] using hfrL i
  have hLinter : ∀ i, L ∩ closure (V i) ⊆ frontier (closure (V i)) := by
    intro i
    simpa only [Subtype.range_coe] using hLinter0 i
  have hfrontconn : ∀ i, IsConnected (frontier (closure (V i))) := by
    intro i
    simpa only [Subtype.range_coe] using hfrontconn0 i
  have hVsub : ∀ i, V i ⊆ Lᶜ := by
    intro i x hx
    rw [hVunion]
    exact mem_iUnion.mpr ⟨i, hx⟩
  -- Every `V i` is a connected component of `Lᶜ`.
  have hVcomp : ∀ i {z : X}, z ∈ V i → connectedComponentIn Lᶜ z = V i := by
    intro i z hz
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
  -- The frontier of a branch equals the frontier of the open component it closes.
  have hfront_closure_eq : ∀ i, frontier (V i) = frontier (closure (V i)) := by
    intro i
    rw [(hVopen i).frontier_eq]
    apply subset_antisymm
    · intro x hx
      obtain ⟨hxcl, hxnotV⟩ := hx
      have hxL : x ∈ L := by
        by_contra hxL
        have hxLc : x ∈ Lᶜ := hxL
        have hxU : x ∈ ⋃ j, V j := by rwa [← hVunion]
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
        by_cases hji : j = i
        · exact hxnotV (hji ▸ hxj)
        · exfalso
          obtain ⟨w, hwVj, hwVi⟩ :=
            mem_closure_iff.mp hxcl (V j) (hVopen j) hxj
          exact Set.disjoint_left.mp (hVdisj (Ne.symm hji)) hwVi hwVj
      exact hLinter i ⟨hxL, hxcl⟩
    · intro x hx
      have hxnotV : x ∉ V i := by
        intro hxV
        have hxint : x ∈ interior (closure (V i)) :=
          interior_maximal subset_closure (hVopen i) hxV
        exact Set.disjoint_left.mp disjoint_interior_frontier hxint hx
      exact ⟨by simpa using frontier_subset_closure hx, hxnotV⟩
  -- A point of each branch frontier.
  let z : ι → X := fun i => Classical.choose (hVconn i).nonempty
  have hz : ∀ i, z i ∈ V i := fun i => Classical.choose_spec (hVconn i).nonempty
  let x : ι → X := fun i => Classical.choose (hfrontconn i).nonempty
  have hxT : ∀ i, x i ∈ frontier (closure (V i)) := fun i =>
    Classical.choose_spec (hfrontconn i).nonempty
  have hxT_frontierL : ∀ i, x i ∈ frontier L := by
    intro i
    have hxL : x i ∈ L := hfrL' i (hxT i)
    have hxcl : x i ∈ closure Lᶜ := by
      have hxZ : x i ∈ closure (V i) := by
        simpa using frontier_subset_closure (hxT i)
      exact closure_mono (hVsub i) hxZ
    rw [frontier_eq_closure_inter_closure]
    exact ⟨by rwa [hLclosed.closure_eq], hxcl⟩
  have hxlevel : ∀ i, g (x i) = 0 := by
    intro i
    have hmem : x i ∈ frontier (closure (connectedComponentIn Lᶜ (z i))) := by
      have hEq : closure (connectedComponentIn Lᶜ (z i)) = closure (V i) := by
        rw [hVcomp i (hz i)]
      rw [hEq]
      exact hxT i
    exact frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
      hg1.continuous hreg (z i) hmem
  let Y : Type u := {p : X // g p = 0}
  let y0 : ι → Y := fun i => ⟨x i, hxlevel i⟩
  let N : ι → Type u := fun i => ↥(connectedComponent (y0 i))
  have hNpre : ∀ i, PreconnectedSpace (N i) := fun _ =>
    Subtype.preconnectedSpace isPreconnected_connectedComponent
  have hYcompact : CompactSpace Y := isCompact_iff_compactSpace.mp hlevelCompact
  have hNcomp : ∀ i, CompactSpace (N i) := fun _ => by
    have : CompactSpace Y := hYcompact
    exact isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  have hNne : ∀ i, Nonempty (N i) := fun i => ⟨⟨y0 i, mem_connectedComponent⟩⟩
  -- The half-space structure at the branch frontier is used to match each branch with the
  -- boundary component through a chosen point of its frontier.
  have hLc_inter_Z : ∀ i, Lᶜ ∩ closure (V i) ⊆ V i := by
    intro i w hw
    obtain ⟨hwLc, hwZ⟩ := hw
    have hwU : w ∈ ⋃ j, V j := by rwa [← hVunion]
    obtain ⟨j, hwj⟩ := mem_iUnion.mp hwU
    by_cases hji : j = i
    · exact hji ▸ hwj
    · exfalso
      obtain ⟨u, huVj, huVi⟩ := mem_closure_iff.mp hwZ (V j) (hVopen j) hwj
      exact Set.disjoint_left.mp (hVdisj (Ne.symm hji)) huVi huVj
  have hT_int_disj : ∀ i, frontier (closure (V i)) ∩ interior L = ∅ := by
    intro i
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hwT, hwint⟩ := hw
    have hwZ : w ∈ closure (V i) := by simpa using frontier_subset_closure hwT
    obtain ⟨u, huL, huV⟩ := mem_closure_iff.mp hwZ (interior L) isOpen_interior hwint
    exact (hVsub i huV) (interior_subset huL)
  -- Each branch determines a boundary component of `L` through a chosen frontier point.
  have hdata : ∀ i, ∃ c : BoundaryComponentData X (N i) L,
      range c.f = frontier (closure (V i)) := by
    intro i
    let f : N i → X := fun z => ((z : Y) : X)
    obtain ⟨b, hb, hbpos, hbneg⟩ :=
      exists_isBicollar_connectedComponent_regularLevel (f := g) (a := 0)
        (m := (∞ : ℕ∞ω)) (by simp) hreg hg hlevelCompact (y0 i)
    have hbic : IsBicollar f b := by
      convert hb using 2
      rfl
    have hxfrontL : (y0 i : X) ∈ frontier L := by
      simpa [y0] using hxT_frontierL i
    have hclopen : IsClopen {p : Y | (p : X) ∈ frontier L} := by
      simpa [Y, L, K] using
        isClopen_frontier_relCompactFilledHull (IM := 𝓘(ℝ, ℂ)) (g := g) hg1 hreg
    have hrange_frontier : range f ⊆ frontier L := by
      rintro p ⟨z, rfl⟩
      have hzcomp : (z : Y) ∈ connectedComponent (y0 i) := z.property
      exact hclopen.connectedComponent_subset hxfrontL hzcomp
    have hpos_sub : b '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ interior L := by
      rintro p ⟨⟨y, t⟩, ht, rfl⟩
      have hpK : b (y, t) ∈ interior K := by
        rw [hreg.interior_setOfPred_le hg1.continuous]
        exact hbpos ht
      exact interior_mono (subset_relCompactFilledHull K) hpK
    have hneg_sub : b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Lᶜ := by
      intro p hp
      by_contra hpLc
      have hpL : p ∈ L := by simpa using hpLc
      obtain ⟨⟨y, t⟩, ht, rfl⟩ := hp
      have hxKc : b (y, t) ∈ Kᶜ := by
        have hpos : 0 < g (b (y, t)) := hbneg ht
        simpa [K, not_le] using hpos
      have hcomp : IsCompact (closure (connectedComponentIn Kᶜ (b (y, t)))) :=
        mem_relCompactFilledHull_iff.mp hpL
      -- The component of `Kᶜ` through the negative collar is closed along `Kᶜ`.
      have hcl_sub : closure (connectedComponentIn Kᶜ (b (y, t))) ∩ Kᶜ ⊆
          connectedComponentIn Kᶜ (b (y, t)) := by
        intro w hw
        obtain ⟨hwcl, hwKc⟩ := hw
        by_contra hwcomp
        let wK : ↥(Kᶜ) := ⟨w, hwKc⟩
        have hclosed : IsClosed ((Subtype.val : ↥(Kᶜ) → X) ⁻¹'
            connectedComponentIn Kᶜ (b (y, t))) := by
          have hEq : (Subtype.val : ↥(Kᶜ) → X) ⁻¹'
              connectedComponentIn Kᶜ (b (y, t)) =
              connectedComponent (⟨b (y, t), hxKc⟩ : ↥(Kᶜ)) := by
            rw [connectedComponentIn_eq_image hxKc]
            exact Set.preimage_image_eq _ Subtype.val_injective
          rw [hEq]
          exact isClosed_connectedComponent
        have hopen : IsOpen ((Subtype.val : ↥(Kᶜ) → X) ⁻¹'
            connectedComponentIn Kᶜ (b (y, t)))ᶜ := hclosed.isOpen_compl
        have hwKmem : wK ∈ ((Subtype.val : ↥(Kᶜ) → X) ⁻¹'
            connectedComponentIn Kᶜ (b (y, t)))ᶜ := by
          intro h
          exact hwcomp h
        obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp hopen
        have hwO : w ∈ O := by
          have : wK ∈ (Subtype.val : ↥(Kᶜ) → X) ⁻¹' O := by rw [hOeq]; exact hwKmem
          exact this
        obtain ⟨u, huO, hucomp⟩ := mem_closure_iff.mp hwcl O hOopen hwO
        have huKc : u ∈ Kᶜ := connectedComponentIn_subset Kᶜ (b (y, t)) hucomp
        let uK : ↥(Kᶜ) := ⟨u, huKc⟩
        have huOpre : uK ∈ (Subtype.val : ↥(Kᶜ) → X) ⁻¹' O := huO
        have huNot : uK ∈ ((Subtype.val : ↥(Kᶜ) → X) ⁻¹'
            connectedComponentIn Kᶜ (b (y, t)))ᶜ := by
          rw [← hOeq]
          exact huOpre
        exact huNot hucomp
      have hclL : closure (connectedComponentIn Kᶜ (b (y, t))) ⊆ L := by
        intro w hw
        by_cases hwK : w ∈ K
        · exact subset_relCompactFilledHull K hwK
        · have hwKc : w ∈ Kᶜ := hwK
          have hwcomp : w ∈ connectedComponentIn Kᶜ (b (y, t)) := hcl_sub ⟨hw, hwKc⟩
          rw [mem_relCompactFilledHull_iff]
          have hEq : connectedComponentIn Kᶜ w =
              connectedComponentIn Kᶜ (b (y, t)) :=
            (connectedComponentIn_eq hwcomp).symm
          rw [hEq]
          exact hcomp
      have hSpre : IsPreconnected (b '' (univ ×ˢ Iio (0 : ℝ))) :=
        (isPreconnected_univ.prod isPreconnected_Iio).image b
          hbic.isOpenEmbedding.continuous.continuousOn
      have hSKc : b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Kᶜ := by
        rintro p ⟨⟨y', t'⟩, ht', rfl⟩
        have hpos : 0 < g (b (y', t')) := hbneg ht'
        simpa [K, not_le] using hpos
      have hSsubComp : b '' (univ ×ˢ Iio (0 : ℝ)) ⊆
          connectedComponentIn Kᶜ (b (y, t)) :=
        hSpre.subset_connectedComponentIn ⟨(y, t), ht, rfl⟩ hSKc
      have hSL : b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ L :=
        hSsubComp.trans (subset_closure.trans hclL)
      -- A collar neighbourhood of the boundary point lies in `L`.
      let W : Set X := b '' (univ ×ˢ Ioo (-1 : ℝ) 1)
      have hWopen : IsOpen W :=
        hbic.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
      have hxiW : (y0 i : X) ∈ W := by
        refine ⟨(⟨y0 i, mem_connectedComponent⟩, (0 : ℝ)),
          ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
        rw [hbic.apply_zero]
      have hWL : W ⊆ L := by
        rintro p ⟨⟨y', t'⟩, _ht', rfl⟩
        rcases lt_trichotomy t' 0 with hneg | hzero | hpos
        · exact hSL ⟨(y', t'), ⟨mem_univ _, hneg⟩, rfl⟩
        · have hrange : f y' ∈ frontier L := hrange_frontier ⟨y', rfl⟩
          rw [hzero, hbic.apply_zero]
          exact hLclosed.frontier_subset hrange
        · have hpK : b (y', t') ∈ interior K := by
            rw [hreg.interior_setOfPred_le hg1.continuous]
            exact hbpos ⟨mem_univ _, by simpa using hpos⟩
          exact interior_subset (interior_mono (subset_relCompactFilledHull K) hpK)
      have hxi_int : (y0 i : X) ∈ interior L := interior_maximal hWL hWopen hxiW
      have hxi_fr : (y0 i : X) ∈ frontier L := hxfrontL
      exact (Set.disjoint_left.mp disjoint_interior_frontier hxi_int hxi_fr).elim
    let c : BoundaryComponentData X (N i) L :=
      { f := f
        b := b
        isBicollar := hbic
        range_subset_frontier := hrange_frontier
        positive_side_subset := hpos_sub
        negative_side_subset := hneg_sub }
    -- The range of `c.f` is the whole branch frontier.
    have hP_sub_T : range c.f ⊆ frontier (closure (V i)) := by
      have hy0 : c.f (⟨y0 i, mem_connectedComponent⟩ : N i) ∈
          frontier (connectedComponentIn Lᶜ (z i)) := by
        have h : c.f (⟨y0 i, mem_connectedComponent⟩ : N i) = x i := rfl
        rw [h, hVcomp i (hz i), hfront_closure_eq i]
        exact hxT i
      have hsub := c.range_subset_frontier_of_mem_frontier hLclosed hy0
      rwa [hVcomp i (hz i), hfront_closure_eq i] at hsub
    have hP_open_T : ∀ p ∈ range c.f, ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
        frontier (closure (V i)) ∩ W ⊆ range c.f := by
      intro p hp
      obtain ⟨y, rfl⟩ := hp
      let W : Set X := b '' (univ ×ˢ Ioo (-1 : ℝ) 1)
      have hWopen : IsOpen W :=
        hbic.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
      have hxW : b (y, 0) ∈ W :=
        ⟨(y, 0), ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
      refine ⟨W, hWopen, ?_, ?_⟩
      · have hcf : c.f y = b (y, 0) := by
          change f y = b (y, 0)
          rw [hbic.apply_zero]
        rw [hcf]
        exact hxW
      · rintro z ⟨hzT, hzW⟩
        obtain ⟨⟨y', t'⟩, _ht', rfl⟩ := hzW
        rcases lt_trichotomy t' 0 with hneg | hzero | hpos
        · have hzLc : b (y', t') ∈ Lᶜ :=
            hneg_sub ⟨(y', t'), ⟨mem_univ _, hneg⟩, rfl⟩
          have hzZ : b (y', t') ∈ closure (V i) := by
            simpa using frontier_subset_closure hzT
          have hzV : b (y', t') ∈ V i := hLc_inter_Z i ⟨hzLc, hzZ⟩
          have hzT' : b (y', t') ∈ frontier (V i) := by
            rw [hfront_closure_eq i]
            exact hzT
          rw [(hVopen i).frontier_eq] at hzT'
          exact (hzT'.2 hzV).elim
        · refine ⟨y', ?_⟩
          change f y' = b (y', t')
          rw [hzero, hbic.apply_zero]
        · have hzint : b (y', t') ∈ interior L :=
            hpos_sub ⟨(y', t'), ⟨mem_univ _, hpos⟩, rfl⟩
          have hmem : b (y', t') ∈ frontier (closure (V i)) ∩ interior L :=
            ⟨hzT, hzint⟩
          rw [hT_int_disj i] at hmem
          exact hmem.elim
    have hP_closed : IsClosed (range c.f) :=
      (isCompact_range c.isBicollar.continuous).isClosed
    have hT_sub_P : frontier (closure (V i)) ⊆ range c.f := by
      intro p hpT
      by_contra hpP
      let T : Set X := frontier (closure (V i))
      let S : Set ↥T := {u | (u : X) ∈ range c.f}
      have hSopen : IsOpen S := by
        rw [isOpen_iff_mem_nhds]
        intro u hu
        obtain ⟨W, hWopen, huW, hWTW⟩ := hP_open_T (u : X) hu
        have hpre : (Subtype.val : ↥T → X) ⁻¹' W ∈ 𝓝 u :=
          continuous_subtypeVal.continuousAt.preimage_mem_nhds (hWopen.mem_nhds huW)
        exact Filter.mem_of_superset hpre fun v hv => hWTW ⟨v.property, hv⟩
      have hSclosed : IsClosed S := hP_closed.preimage continuous_subtypeVal
      have hSne : S.Nonempty :=
        ⟨⟨x i, hxT i⟩, ⟨⟨y0 i, mem_connectedComponent⟩, rfl⟩⟩
      have hp_notS : (⟨p, hpT⟩ : ↥T) ∉ S := fun h => hpP h
      have hSproper : (Sᶜ).Nonempty := ⟨⟨p, hpT⟩, by simpa using hp_notS⟩
      have hTpre : PreconnectedSpace ↥T :=
        isPreconnected_iff_preconnectedSpace.mp (by
          have := (hfrontconn i).isPreconnected
          simpa [T] using this)
      have hpoly : IsPreconnected (univ : Set ↥T) := isPreconnected_univ
      obtain ⟨u, huS⟩ := hSne
      have hleft := hpoly.subset_left_of_subset_union hSopen hSclosed.isOpen_compl
        (by rw [Set.disjoint_left]; intro v hv hv'; exact hv' hv) (by
          intro v _
          by_cases hv : v ∈ S
          · exact Or.inl hv
          · exact Or.inr (by simpa using hv))
        ⟨u, mem_univ u, huS⟩
      obtain ⟨v, hv⟩ := hSproper
      exact hv (hleft (mem_univ v))
    exact ⟨c, subset_antisymm hP_sub_T hT_sub_P⟩
  choose c hc using hdata
  have hfront : ∀ i, frontier (closure (V i)) = range (c i).f := fun i => (hc i).symm
  have hZnoncompact : ∀ i, ¬ IsCompact (closure (V i)) := by
    intro i hcompact
    have hnot := not_isCompact_closure_connectedComponentIn_compl_relCompactFilledHull
      (X := X) (K := K) (x := z i) (hVsub i (hz i))
    rw [hVcomp i (hz i)] at hnot
    exact hnot hcompact
  have hNlpc : ∀ i, LocallyPathConnectedSpace (N i) := fun i =>
    locallyPathConnectedSpace_of_bicollar_domain (c i)
  have hchart : ∀ i, ∃ e : OpenPartialHomeomorph (N i) ℝ,
      (⟨y0 i, mem_connectedComponent⟩ : N i) ∈ e.source := by
    intro i
    simpa [N] using
      exists_chart_of_regularLevel_component' (g := g) (IM := 𝓘(ℝ, ℂ))
        (hg := hg1) hreg Complex.finrank_real_complex (y0 i)
  choose e he using hchart
  refine ⟨ι, hιfin, V, N, fun _ => inferInstance, hNpre, hNcomp, hNne, hNlpc, c,
    hVopen, hVconn, hVdisj, hVunion, hfront, hZclosed, hfrontconn, ?_⟩
  exact nonempty_tameBoundaryRay_on_multibranchCover V c hLclosed hVopen hVconn hVdisj
    hVunion hLinter hfront hZnoncompact e (fun i => ⟨y0 i, mem_connectedComponent⟩) he

end Concrete

end

end TauCeti

end
