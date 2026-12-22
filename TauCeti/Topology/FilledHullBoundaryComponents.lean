/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ConnectedFrontier
public import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
public import TauCeti.Geometry.Manifold.RegularValue.Level.Components
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Bicollar
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.BoundaryLoop
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import TauCeti.Topology.FilledHullExhaustion

/-!
# Boundary-component decomposition of regular filled hulls

For a compact regular sublevel set `K = {g ≤ 0}` of a smooth function `g` on a manifold with
compact regular level `{g = 0}`, this file decomposes the frontier of the filled hull
`L = relCompactFilledHull M K` into finitely many boundary components, each equipped with a
bicollar from the regular-level collar theorem.

## Main results

* `TauCeti.boundaryComponentsData_relCompactFilledHull` and
  `TauCeti.boundaryComponentsData_relCompactFilledHull_nonempty`: a finite family of
  `BoundaryComponentData M (N i) L` with pairwise disjoint ranges covering `frontier L`; the
  `_nonempty` variant additionally exposes `∀ i, Nonempty (N i)`.
* `TauCeti.isConnected_frontier_compl_component_relCompactFilledHull`: if `H¹_dR(M) = 0`, every
  complementary component of the filled hull has connected frontier.
-/

public section

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

universe uE uH uM

variable {E : Type uE} {H : Type uH} {M : Type uM}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
  [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [LocallyConnectedSpace M]
  [PreconnectedSpace M] [NoncompactSpace M]

omit [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
  [NoncompactSpace M] in
/-- The frontier of a regular filled hull lies in the regular level `{g = 0}`. -/
private theorem frontier_relCompactFilledHull_subset_level {g : M → ℝ}
    (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0) :
    frontier (relCompactFilledHull M {x | g x ≤ 0}) ⊆ {x | g x = 0} := by
  intro x hx
  rw [frontier_relCompactFilledHull_eq_iUnion_frontier_component (g := g) hg hreg] at hx
  obtain ⟨z, _hz, hxz⟩ := mem_iUnion₂.mp hx
  exact frontier_closure_connectedComponentIn_compl_relCompactFilledHull_subset
    hg.continuous hreg z hxz

omit [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
  [NoncompactSpace M] in
/-- The frontier of a regular filled hull, viewed inside the regular level `{g = 0}`, is clopen
in the level. Closedness is immediate; openness follows from the decomposition of the frontier
into frontiers of complementary components, each open in the level. -/
private theorem isClopen_frontier_relCompactFilledHull {g : M → ℝ}
    (hg : ContMDiff IM 𝓘(ℝ) 1 g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0) :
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

omit [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
  [NoncompactSpace M] in
/-- **Boundary-component decomposition of a regular filled hull, with nonempty components.**
There is a finite family of nonempty `BoundaryComponentData M (N i) L` for
`L = relCompactFilledHull M {g ≤ 0}`, with pairwise disjoint ranges covering `frontier L`.
The `Nonempty (N i)` field is needed by `RootedSeparation` for multi-branch cover constructions. -/
theorem boundaryComponentsData_relCompactFilledHull_nonempty
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) ∞ g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hlevelCompact : IsCompact {x | g x = 0})
    (hKpre : IsPreconnected {x | g x ≤ 0})
    (hKne : (interior {x | g x ≤ 0}).Nonempty) :
    ∃ (ι : Type uM) (_ : Finite ι) (N : ι → Type uM) (_ : ∀ i, TopologicalSpace (N i))
      (_ : ∀ i, PreconnectedSpace (N i)) (_ : ∀ i, CompactSpace (N i))
      (_ : ∀ i, Nonempty (N i))
      (c : ∀ i, BoundaryComponentData M (N i)
        (relCompactFilledHull M {x | g x ≤ 0})),
      (∀ i j, i ≠ j → Disjoint (range (c i).f) (range (c j).f)) ∧
      frontier (relCompactFilledHull M {x | g x ≤ 0}) ⊆ ⋃ i, range (c i).f := by
  let K : Set M := {x : M | g x ≤ 0}
  let L : Set M := relCompactFilledHull M K
  let Y : Set M := {x : M | g x = 0}
  have hg1 : ContMDiff IM 𝓘(ℝ) 1 g := hg.of_le (by simp)
  have hKclosed : IsClosed K := isClosed_le hg.continuous continuous_const
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  have hKreg : FilledHullRegularity K := by
    simpa [K] using filledHullRegularity_of_isRegularValue hg hreg hKpre hKne
  -- `ΓY`, the frontier of `L` inside the regular level, is clopen.
  have hΓclopen : IsClopen {y : Y | (y : M) ∈ frontier L} := by
    change IsClopen {y : {x : M // g x = 0} |
      (y : M) ∈ frontier (relCompactFilledHull M {x | g x ≤ 0})}
    exact isClopen_frontier_relCompactFilledHull (IM := IM) hg1 hreg
  -- Finitely many components of the compact regular level.
  have hYfin : Finite (ConnectedComponents Y) :=
    finite_connectedComponents_regularLevel (𝕜 := ℝ) (F := ℝ) (I := IM) (f := g) (c := 0)
      hreg (fun _ _ => hg1.contMDiffAt) hlevelCompact
  have : Finite (ConnectedComponents Y) := hYfin
  classical
  -- Index by level components contained in `frontier L`.
  let ι : Type _ := {C : ConnectedComponents Y // C.carrierIn ⊆ frontier L}
  have hιfin : Finite ι :=
    Finite.of_injective (fun C : ι => (C : ConnectedComponents Y)) Subtype.coe_injective
  let rep : ι → Y := fun C => Classical.choose (ConnectedComponents.surjective_coe C.val)
  have hrep : ∀ C, ConnectedComponents.mk (rep C) = C.val :=
    fun C => Classical.choose_spec (ConnectedComponents.surjective_coe C.val)
  let N : ι → Type _ := fun C => ↥(connectedComponent (rep C))
  have hNne : ∀ C : ι, Nonempty (N C) := fun C => ⟨⟨rep C, mem_connectedComponent⟩⟩
  let f : ∀ C, N C → M := fun _ z => ((z : ↥Y) : M)
  have hrange : ∀ C : ι, range (f C) = C.val.carrierIn := by
    intro C
    rw [← hrep C, ConnectedComponents.carrierIn_mk]
    have h1 : range (f C) =
        Subtype.val '' (connectedComponent (rep C) : Set ↥Y) := by
      ext x
      simp [f, N, Set.mem_range, Set.mem_image]
    rw [h1, connectedComponentIn_eq_image (rep C).property]
  -- `Y` is compact, so each component `N C` is compact and preconnected.
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hlevelCompact
  have hpreN : ∀ C : ι, PreconnectedSpace (N C) :=
    fun _ => Subtype.preconnectedSpace isPreconnected_connectedComponent
  have hcompN : ∀ C : ι, CompactSpace (N C) :=
    fun _ => isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  -- Bicollars from #61782 for each level component.
  have hbi : ∀ C : ι, ∃ b : N C × ℝ → M,
      IsBicollar (f C) b ∧
        MapsTo b (univ ×ˢ Ioi (0 : ℝ)) {x : M | g x < 0} ∧
        MapsTo b (univ ×ˢ Iio (0 : ℝ)) {x : M | 0 < g x} := by
    intro C
    have hbic := exists_isBicollar_connectedComponent_regularLevel (f := g) (a := 0)
      (m := ∞) (by simp) hreg hg hlevelCompact (rep C)
    obtain ⟨b, hb1, hb2, hb3⟩ := hbic
    refine ⟨b, ?_, hb2, hb3⟩
    convert hb1 using 2
    rfl
  choose b hb hbpos hbneg using hbi
  -- The negative side of the bicollar lies in `Lᶜ`.
  have hneg_sub : ∀ C : ι, b C '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Lᶜ := by
    intro C
    let p : M := (rep C : M)
    have hpfr : p ∈ frontier L :=
      C.property (ConnectedComponents.mem_carrierIn_iff.mpr ⟨(rep C).property, hrep C⟩)
    have hpnotintL : p ∉ interior L := by
      have h := hpfr
      rw [hLclosed.frontier_eq] at h
      exact h.2
    have hpKfr : p ∈ frontier K := by
      have hpK : p ∈ K := frontier_relCompactFilledHull_subset hKclosed hpfr
      have hpnotintK : p ∉ interior K := fun h =>
        hpnotintL (interior_mono (subset_relCompactFilledHull K) h)
      rw [hKclosed.frontier_eq]
      exact ⟨hpK, hpnotintK⟩
    obtain ⟨U, hUopen, hpU, hUpre⟩ := hKreg.local_halfspace p hpKfr
    let P : Set (N C × ℝ) := (univ : Set (N C)) ×ˢ (Iio (0 : ℝ) : Set ℝ)
    let S : Set M := b C '' P
    have hSKc : S ⊆ Kᶜ := by
      rintro x ⟨⟨z, t⟩, ht, rfl⟩
      have hxpos : b C (z, t) ∈ {x : M | 0 < g x} := hbneg C ht
      simpa [K, Set.mem_compl_iff, not_le] using hxpos
    have hSpre : IsPreconnected S := by
      have hpre : IsPreconnected P :=
        isPreconnected_univ.prod isPreconnected_Iio
      exact hpre.image (b C) (hb C).isOpenEmbedding.continuous.continuousOn
    -- `p` lies in the closure of the negative strip.
    have hpcl : p ∈ closure S := by
      let pN : N C := ⟨rep C, mem_connectedComponent⟩
      have hpzero : b C (pN, (0 : ℝ)) = p := by
        simpa [f, N, p, pN] using (hb C).apply_zero pN
      have hpt : (pN, (0 : ℝ)) ∈ closure P := by
        rw [closure_prod_eq]
        refine ⟨subset_closure (mem_univ _), ?_⟩
        rw [closure_Iio]
        exact le_rfl
      have himg : b C '' closure P ⊆ closure S := by
        simpa [S, P] using
          (image_closure_subset_closure_image (hb C).isOpenEmbedding.continuous
            (s := P))
      have : b C (pN, (0 : ℝ)) ∈ closure S := himg ⟨(pN, (0 : ℝ)), hpt, rfl⟩
      simpa [hpzero] using this
    -- `U ∩ Kᶜ` cannot be contained in `L`; otherwise `p ∈ interior L`.
    have hUnotSubL : ¬ (U ∩ Kᶜ ⊆ L) := by
      intro hsub
      have hUsubL : U ⊆ L := by
        intro z hzU
        by_cases hzK : z ∈ K
        · exact subset_relCompactFilledHull K hzK
        · exact hsub ⟨hzU, hzK⟩
      exact hpnotintL (interior_maximal hUsubL hUopen hpU)
    obtain ⟨y, hyUK, hyL⟩ := Set.not_subset.mp hUnotSubL
    -- A `Kᶜ`-component containing a point of `Lᶜ` is wholly in `Lᶜ`.
    have hcomp_sub_Lc : connectedComponentIn Kᶜ y ⊆ Lᶜ := by
      intro w hw
      by_contra hwL
      have hwL' : w ∈ L := by simpa [Set.mem_compl_iff] using hwL
      have hcompW : IsCompact (closure (connectedComponentIn Kᶜ w)) :=
        mem_relCompactFilledHull_iff.mp (by simpa [L] using hwL')
      have hcompY : IsCompact (closure (connectedComponentIn Kᶜ y)) := by
        rw [connectedComponentIn_eq hw]
        exact hcompW
      exact hyL (mem_relCompactFilledHull_iff.mpr hcompY)
    have hUsubComp : U ∩ Kᶜ ⊆ connectedComponentIn Kᶜ y :=
      hUpre.subset_connectedComponentIn hyUK inter_subset_right
    -- The negative strip meets `Lᶜ` inside `U`.
    obtain ⟨x, hxS, _, hxComp⟩ :
        ∃ x, x ∈ S ∧ x ∈ Lᶜ ∧ x ∈ connectedComponentIn Kᶜ y := by
      obtain ⟨x, hxU, hxS⟩ := mem_closure_iff.mp hpcl U hUopen hpU
      have hxKc : x ∈ Kᶜ := hSKc hxS
      have hxComp : x ∈ connectedComponentIn Kᶜ y := hUsubComp ⟨hxU, hxKc⟩
      exact ⟨x, hxS, hcomp_sub_Lc hxComp, hxComp⟩
    intro z hzS
    have hSsubX : S ⊆ connectedComponentIn Kᶜ x :=
      hSpre.subset_connectedComponentIn hxS hSKc
    have hcompXeqY : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y :=
      (connectedComponentIn_eq hxComp).symm
    have hzCompY : z ∈ connectedComponentIn Kᶜ y := by
      have hzX := hSsubX hzS
      rwa [hcompXeqY] at hzX
    exact hcomp_sub_Lc hzCompY
  -- Assemble the boundary component data.
  let c : ∀ C : ι, BoundaryComponentData M (N C) L := fun C =>
    { f := f C
      b := b C
      isBicollar := hb C
      range_subset_frontier := by
        rw [hrange C]
        exact C.property
      positive_side_subset := by
        rintro x ⟨⟨z, t⟩, ht, rfl⟩
        have hxpos : g (b C (z, t)) < 0 := by
          have h := hbpos C ht
          simpa using h
        have hKint : b C (z, t) ∈ interior K := by
          rw [hreg.interior_setOfPred_le hg1.continuous]
          exact hxpos
        exact interior_mono (subset_relCompactFilledHull K) hKint
      negative_side_subset := hneg_sub C }
  refine ⟨ι, hιfin, N, fun _ => inferInstance, hpreN, hcompN, hNne, c, ?_, ?_⟩
  · -- Pairwise disjoint ranges, from distinct ambient carriers of level components.
    intro C D hCD
    rw [Set.disjoint_left]
    intro x hxC hxD
    change x ∈ range (f C) at hxC
    change x ∈ range (f D) at hxD
    rw [hrange C] at hxC
    rw [hrange D] at hxD
    exact hCD (Subtype.ext (ConnectedComponents.eq_of_mem_carrierIn hxC hxD))
  · -- Cover: every frontier point's level component lies in `frontier L`.
    intro p hp
    have hpY : g p = 0 := frontier_relCompactFilledHull_subset_level hg1 hreg hp
    let y : Y := ⟨p, hpY⟩
    have hyΓ : y ∈ {y : Y | (y : M) ∈ frontier L} := by
      simpa [y] using hp
    let C0 : ConnectedComponents Y := ConnectedComponents.mk y
    have hC0sub : C0.carrierIn ⊆ frontier L := by
      intro x hx
      rw [show C0 = ConnectedComponents.mk y from rfl, ConnectedComponents.carrierIn_mk] at hx
      rw [connectedComponentIn_eq_image y.property] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact hΓclopen.connectedComponent_subset hyΓ hz
    let i : ι := ⟨C0, hC0sub⟩
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hpC : p ∈ C0.carrierIn := by
      rw [ConnectedComponents.mem_carrierIn_iff]
      exact ⟨hpY, rfl⟩
    change p ∈ range (f i)
    rw [hrange i]
    exact hpC

omit [SigmaCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
  [NoncompactSpace M] in
/-- **Boundary-component decomposition of a regular filled hull.** There is a finite family of
`BoundaryComponentData M (N i) L` for `L = relCompactFilledHull M {g ≤ 0}`, with pairwise
disjoint ranges covering `frontier L`. -/
theorem boundaryComponentsData_relCompactFilledHull
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) ∞ g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hlevelCompact : IsCompact {x | g x = 0})
    (hKpre : IsPreconnected {x | g x ≤ 0})
    (hKne : (interior {x | g x ≤ 0}).Nonempty) :
    ∃ (ι : Type uM) (_ : Finite ι) (N : ι → Type uM) (_ : ∀ i, TopologicalSpace (N i))
      (_ : ∀ i, PreconnectedSpace (N i)) (_ : ∀ i, CompactSpace (N i))
      (c : ∀ i, BoundaryComponentData M (N i)
        (relCompactFilledHull M {x | g x ≤ 0})),
      (∀ i j, i ≠ j → Disjoint (range (c i).f) (range (c j).f)) ∧
      frontier (relCompactFilledHull M {x | g x ≤ 0}) ⊆ ⋃ i, range (c i).f := by
  obtain ⟨ι, hι, N, htop, hpre, hcomp, _, c, hdisj, hcover⟩ :=
    boundaryComponentsData_relCompactFilledHull_nonempty (g := g) hg hreg hlevelCompact hKpre hKne
  exact ⟨ι, hι, N, htop, hpre, hcomp, c, hdisj, hcover⟩

/-- **L2 for regular filled hulls.** If `H¹_dR(M) = 0`, `0` is a regular value of `g`, `{g ≤ 0}`
is preconnected with nonempty interior, and the level `{g = 0}` is compact, then every
complementary component of `L = relCompactFilledHull M {g ≤ 0}` has connected frontier. -/
theorem isConnected_frontier_compl_component_relCompactFilledHull
    (hH : Subsingleton (deRhamCohomology IM M 1))
    {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) ∞ g) (hreg : IsRegularValue IM 𝓘(ℝ) g 0)
    (hlevelCompact : IsCompact {x | g x = 0})
    (hKpre : IsPreconnected {x | g x ≤ 0})
    (hKne : (interior {x | g x ≤ 0}).Nonempty)
    {z₀ : M} (hz₀ : z₀ ∈ (relCompactFilledHull M {x | g x ≤ 0})ᶜ) :
    IsConnected (frontier (connectedComponentIn
      (relCompactFilledHull M {x | g x ≤ 0})ᶜ z₀)) := by
  set K := {x : M | g x ≤ 0}
  set L := relCompactFilledHull M K
  have hKclosed : IsClosed K := isClosed_le hg.continuous continuous_const
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  have hLne : L.Nonempty :=
    hKne.mono fun x hx => subset_relCompactFilledHull K (interior_subset hx)
  have hLintNe : (interior L).Nonempty :=
    hKne.mono fun x hx => interior_mono (subset_relCompactFilledHull K) hx
  have hLintPre : IsPreconnected (interior L) :=
    isPreconnected_interior_relCompactFilledHull_of_isRegularValue hg hreg hKpre hKne
  have hDint : IsConnected (interior L) := ⟨hLintNe, hLintPre⟩
  obtain ⟨ι, _hιfin, N, htop, hpre, hcomp, c, hdisj, hcover⟩ :=
    boundaryComponentsData_relCompactFilledHull (g := g) hg hreg hlevelCompact hKpre hKne
  let : ∀ i, TopologicalSpace (N i) := htop
  let : ∀ i, PreconnectedSpace (N i) := hpre
  let : ∀ i, CompactSpace (N i) := hcomp
  exact isConnected_frontier_of_frontier_components (I := IM) (M := M)
    (D := relCompactFilledHull M {x | g x ≤ 0}) hH hLclosed hLne hDint c hdisj
    (z₀ := z₀) hz₀ (by simpa [L, K] using hcover)

end TauCeti

end

end
