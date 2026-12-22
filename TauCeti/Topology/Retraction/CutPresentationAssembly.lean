/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.GeneralCutSpace
public import TauCeti.Topology.Retraction.CutSlitNormality
public import TauCeti.Topology.Retraction.L5InwardFlowAssembly

/-!
# L5 assembly from per-branch cut presentations

This file feeds the cut presentations constructed in `GeneralCutSpace` into the L5 assembly.
Each closed branch `Z n i` of a finite closed cover is presented as the subtype `↥(Z n i)` of
`X`, and a `CutPresentation` of that subtype with respect to its frontier produces a retraction
of the branch onto the filled hull; the inward-flow bridge on the regular filled-hull stages is
discharged from the regularity of the defining functions. The result is an `A3Exhaustion` whose
stages are the open filled hulls `interior (relCompactFilledHull X (K n))`.

## Main definitions and results

* `TauCeti.RayCutData`: the explicit geometric data producing a `CutPresentation` of a branch: a
  proper ray `γ`, a product neighbourhood `RayProductNeighborhood`, a boundary loop
  `BoundaryLoopWithBasepoint`, and the source-level continuity `hEdgeMatch` of the boundary
  coordinate. Normality of the slit surface is derived from `[NormalSpace Z]` via
  `TauCeti.normalSpace_slitY_of_normal` (`CutSlitNormality`).
* `TauCeti.retractionOfCutPresentation`: a `CutPresentation` of a subset `Z ⊆ X` with respect to
  `frontier Z`, together with `frontier Z ⊆ L` and `L ∩ Z ⊆ frontier Z`, retracts `Z` onto `L`.
* `TauCeti.exists_a3Exhaustion_of_regularFilledHull_with_cutPresentations`: a regular
  filled-hull exhaustion, a finite closed cover compatible with it, and a `CutPresentation` of
  every branch produce an `A3Exhaustion` with the filled-hull stages identified.
* `TauCeti.nonempty_a3Exhaustion_of_regularFilledHull_with_cutPresentations`: the same as a
  `Nonempty (A3Exhaustion X)` statement.
* `TauCeti.exists_a3Exhaustion_of_regularFilledHull_with_rayCutData` and its `Nonempty`
  corollary: the same assembly from the explicit geometric data `RayCutData`.

## Assumptions

The cut-presentation inputs are explicit, not axioms: a `CutPresentation` bundles a
`CutOpenData` with normality of the cut space, and `RayCutData` unpacks the assumptions of
`TauCeti.cutPresentation_of_rayNeighborhood_of_edgeMatch`: `RayProductNeighborhood`,
`BoundaryLoopWithBasepoint`, and the source-level continuity `hEdgeMatch`. Normality of the slit
surface is *derived* from `[NormalSpace Z]` by `TauCeti.normalSpace_slitY_of_normal`
(`CutSlitNormality`), so it is not an extra hypothesis of `RayCutData`/`RayCutRaw`. The Tietze
extension property of `I` is the global instance from `RaySlit`.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace TauCeti

/-! ## Per-branch retractions from cut presentations -/

/-- **A cut presentation retracts its branch onto `L`.** If `Z` embeds in `X` as `range ι`, its
frontier lies in `L`, and `L ∩ Z` lies in the frontier of `Z`, then a `CutPresentation Z` with
respect to `frontier (range ι)` produces a retraction `r : C(Z, L)` fixing `L ∩ Z`. -/
noncomputable def retractionOfCutPresentation {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {L : Set X} {ι : Z → X} (hι : IsEmbedding ι)
    (hfront_sub_L : frontier (range ι) ⊆ L)
    (hZL_sub_front : L ∩ range ι ⊆ frontier (range ι))
    (hcut : CutPresentation Z (ι ⁻¹' frontier (range ι))) :
    { r : C(Z, L) // ∀ x : Z, ι x ∈ L → (r x : X) = ι x } := by
  classical
  letI : TopologicalSpace hcut.Y := hcut.topology
  haveI : NormalSpace hcut.Y := hcut.normal
  haveI : TietzeExtension.{0, 0} I := hcut.tietze
  let r₀ : C(Z, hcut.cut.boundary) := Classical.choose hcut.cut.exists_retraction
  have hr₀ : ∀ y : hcut.cut.boundary, r₀ y = y := Classical.choose_spec hcut.cut.exists_retraction
  let incl : C(ι ⁻¹' frontier (range ι), L) :=
    ⟨fun y => ⟨ι y.val, hfront_sub_L y.property⟩,
      (hι.continuous.comp continuous_subtypeVal).subtype_mk fun y => hfront_sub_L y.property⟩
  have hmem_of_boundary : ∀ {z : Z}, z ∈ hcut.cut.boundary → z ∈ ι ⁻¹' frontier (range ι) := by
    intro z hz
    rw [hcut.boundary_eq] at hz
    exact hz
  let e : C(hcut.cut.boundary, ι ⁻¹' frontier (range ι)) :=
    ⟨fun y => ⟨y.val, hmem_of_boundary y.property⟩, by
      apply Continuous.subtype_mk
      exact continuous_subtypeVal⟩
  refine ⟨incl.comp (e.comp r₀), fun x hxL => ?_⟩
  have hxrange : ι x ∈ range ι := mem_range_self x
  have hxfront : ι x ∈ frontier (range ι) := hZL_sub_front ⟨hxL, hxrange⟩
  have hxP : x ∈ hcut.cut.boundary := by
    rw [hcut.boundary_eq]
    exact hxfront
  have hfix : r₀ x = ⟨x, hxP⟩ := hr₀ ⟨x, hxP⟩
  change ι (e (r₀ x)).val = ι x
  rw [hfix]
  rfl

/-- The retraction of `retractionOfCutPresentation`, evaluated on a point of `L ∩ Z`. -/
theorem retractionOfCutPresentation_apply {X Z : Type} [TopologicalSpace X]
    [TopologicalSpace Z] {L : Set X} {ι : Z → X} (hι : IsEmbedding ι)
    (hfront_sub_L : frontier (range ι) ⊆ L)
    (hZL_sub_front : L ∩ range ι ⊆ frontier (range ι))
    (hcut : CutPresentation Z (ι ⁻¹' frontier (range ι))) (x : Z) (hxL : ι x ∈ L) :
    ((retractionOfCutPresentation hι hfront_sub_L hZL_sub_front hcut).val x : X) = ι x :=
  (retractionOfCutPresentation hι hfront_sub_L hZL_sub_front hcut).property x hxL

/-! ## Explicit geometric data producing a cut presentation -/

/-- The source set `Bsrc = slitMk⁻¹(B)` on which the cut-boundary coordinate `thetaSrc` must be
continuous. Here `B = slitBoundarySet c bd R R` is the cut boundary for the ray zero section
`R = rayZeroSection hN`; this set does not depend on closedness of `bd`. -/
@[expose]
def slitBoundarySource {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) OnePoint.infty} (hN : RayProductNeighborhood Z bd γ) :
    Set (SlitSource (closedSlitCoverOfRayNeighborhood hN)) :=
  (slitMk (closedSlitCoverOfRayNeighborhood hN)) ⁻¹'
    slitBoundarySet (closedSlitCoverOfRayNeighborhood hN) bd
      (rayZeroSection hN) (rayZeroSection hN)

/-- The cut boundary of `rayCutDataOfRayNeighborhood` is `slitBoundarySet c bd R R`. -/
theorem rayCutDataOfRayNeighborhood_B {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) OnePoint.infty} (hN : RayProductNeighborhood Z bd γ)
    (hbd : IsClosed bd) :
    (rayCutDataOfRayNeighborhood hN hbd).toCutGluing.B =
      slitBoundarySet (closedSlitCoverOfRayNeighborhood hN) bd
        (rayZeroSection hN) (rayZeroSection hN) := rfl

/-- The ray of a product neighbourhood meets the boundary `bd` only at its basepoint. This is
derived from `e_ray` and `hbd_iff_edge`. -/
theorem RayProductNeighborhood.hray_bd {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) OnePoint.infty} (hN : RayProductNeighborhood Z bd γ) :
    ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ OnePoint.infty),
      onePointToZ (γ t) ht ∈ bd → t = 0 := by
  intro t ht hbd
  have h1 := hN.hbd_iff_edge (onePointToZ (γ t) ht) (hN.hray_sub t ht) hbd
  rw [hN.e_ray t ht] at h1
  apply Subtype.ext
  simpa using h1

/-- Explicit geometric data producing a `CutPresentation` of `Z` with boundary `bd`:
a simple proper ray `γ` from a boundary point `p`, a product neighbourhood
`RayProductNeighborhood` of `γ`, a boundary loop `BoundaryLoopWithBasepoint`, and the source-level
continuity `hEdgeMatch` of the cut-boundary coordinate `thetaSrc` on `Bsrc = slitMk⁻¹(B)`.
Closedness of `bd` is not stored here: it is needed only to build the `CutPresentation`
(`RayCutData.toCutPresentation`), and for closed branches it is derived from `isClosed_frontier`.
Normality of `SlitY` is derived from `[NormalSpace Z]` by `normalSpace_slitY_of_normal`. -/
structure RayCutData (Z : Type) [TopologicalSpace Z] [T2Space Z] (bd : Set Z) where
  /-- The basepoint of the ray and of the boundary loop. -/
  p : Z
  /-- The basepoint lies on the boundary. -/
  hp : p ∈ bd
  /-- The proper ray in `OnePoint Z`. -/
  γ : Path (p : OnePoint Z) OnePoint.infty
  /-- A product neighbourhood of the ray. Injectivity of `γ` and the ray–boundary condition are
  derived from `hN` (`hray_injective`, `hray_bd`). -/
  hN : RayProductNeighborhood Z bd γ
  /-- A boundary loop parametrization with basepoint `p`. -/
  L : BoundaryLoopWithBasepoint Z bd p
  /-- Source-level continuity of the cut-boundary coordinate on `Bsrc = slitMk⁻¹(B)`. -/
  hEdgeMatch : Continuous (fun a : ↥(slitBoundarySource hN) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L a.val)

/-- A `RayCutData` together with closedness of `bd` and normality of `Z` produces a
`CutPresentation` via `TauCeti.cutPresentation_of_rayNeighborhood_of_edgeMatch`. Normality of the
slit surface is derived from `[NormalSpace Z]` by `normalSpace_slitY_of_normal`. -/
noncomputable def RayCutData.toCutPresentation {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [NormalSpace Z] {bd : Set Z} (D : RayCutData Z bd) (hbd : IsClosed bd) :
    CutPresentation Z bd := by
  have : NormalSpace (SlitY (closedSlitCoverOfRayNeighborhood D.hN)) :=
    normalSpace_slitY_of_normal _
  exact Classical.choice (cutPresentation_of_rayNeighborhood_of_edgeMatch (Z := Z) (bd := bd)
    hbd D.hp D.γ D.hN.hray_injective D.hN.hray_bd D.hN D.L D.hEdgeMatch)

/-- A `RayCutData` gives a `Nonempty (CutPresentation Z bd)` once `bd` is closed and `Z` is
normal. -/
theorem RayCutData.nonempty_cutPresentation {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [NormalSpace Z] {bd : Set Z} (D : RayCutData Z bd) (hbd : IsClosed bd) :
    Nonempty (CutPresentation Z bd) :=
  ⟨D.toCutPresentation hbd⟩

/-! ## Packaging the geometric inputs as `RayCutData` -/

/-- A `SimpleBoundaryLoop` whose starting point is `p` gives a `BoundaryLoopWithBasepoint` with
basepoint `p`. -/
@[expose]
def simpleBoundaryLoopToLoop {Z : Type} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    (S : SimpleBoundaryLoop Z bd) (hbase : (S.P.gamma 0 : Z) = p) :
    BoundaryLoopWithBasepoint Z bd p where
  hp := hbase ▸ (S.P.gamma 0).property
  P := S.P
  gamma_zero := hbase
  injective_Iio := S.injective_Iio

/-- **`RayCutData` from a product neighbourhood, a boundary loop, and continuity.**
All geometric inputs are explicit: `hN`, the boundary loop `L` with the same basepoint `p`, and
the source-level continuity `hEdgeMatch` of `thetaSrc`. -/
noncomputable def RayCutData.ofBoundaryLoop {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) OnePoint.infty}
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (hEdgeMatch : Continuous (fun a : ↥(slitBoundarySource hN) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L a.val)) :
    RayCutData Z bd where
  p := p
  hp := L.hp
  γ := γ
  hN := hN
  L := L
  hEdgeMatch := hEdgeMatch

/-- **`RayCutData` from a product neighbourhood, a simple boundary loop, and continuity.**
The simple boundary loop `S` is based at `p` via `hbase : (S.P.gamma 0 : Z) = p`. -/
noncomputable def RayCutData.ofSimpleBoundaryLoop {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) OnePoint.infty}
    (hN : RayProductNeighborhood Z bd γ)
    (S : SimpleBoundaryLoop Z bd) (hbase : (S.P.gamma 0 : Z) = p)
    (hEdgeMatch : Continuous (fun a : ↥(slitBoundarySource hN) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN)
        (simpleBoundaryLoopToLoop S hbase) a.val)) :
    RayCutData Z bd where
  p := p
  hp := (simpleBoundaryLoopToLoop S hbase).hp
  γ := γ
  hN := hN
  L := simpleBoundaryLoopToLoop S hbase
  hEdgeMatch := hEdgeMatch

/-- **Raw geometric data on a branch.** A `SimpleBoundaryLoop` `S`, a simple proper ray `γ` from
its starting point `p = S.P.gamma 0`, a product neighbourhood `RayProductNeighborhood`, and the
source-level continuity `hEdgeMatch` of the cut-boundary coordinate. The basepoint is not a
separate field (it is `S.P.gamma 0`), injectivity of `γ` is derived from `hN` (`hray_injective`),
and closedness of `bd` is needed only to build the `CutPresentation`. Normality of `SlitY` is
derived from `[NormalSpace Z]`. -/
structure RayCutRaw (Z : Type) [TopologicalSpace Z] [T2Space Z] (bd : Set Z) where
  /-- A simple boundary loop. -/
  S : SimpleBoundaryLoop Z bd
  /-- The proper ray in `OnePoint Z`, based at `S.P.gamma 0`. -/
  γ : Path (((S.P.gamma 0 : Z) : OnePoint Z)) OnePoint.infty
  /-- A product neighbourhood of the ray. -/
  hN : RayProductNeighborhood Z bd γ
  /-- Source-level continuity of the cut-boundary coordinate on `Bsrc = slitMk⁻¹(B)`. -/
  hEdgeMatch : Continuous (fun a : ↥(slitBoundarySource hN) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN)
        (simpleBoundaryLoopToLoop S rfl) a.val)

/-- A `RayCutRaw` produces a `RayCutData`. -/
noncomputable def RayCutRaw.toRayCutData {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} (D : RayCutRaw Z bd) : RayCutData Z bd :=
  RayCutData.ofSimpleBoundaryLoop D.hN D.S rfl D.hEdgeMatch

/-- A `RayCutRaw` together with closedness of `bd` and normality of `Z` produces a
`CutPresentation`. -/
noncomputable def RayCutRaw.toCutPresentation {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [NormalSpace Z] {bd : Set Z} (D : RayCutRaw Z bd) (hbd : IsClosed bd) :
    CutPresentation Z bd :=
  D.toRayCutData.toCutPresentation hbd

/-- A `RayCutRaw` gives a `Nonempty (CutPresentation Z bd)` once `bd` is closed and `Z` is
normal. -/
theorem RayCutRaw.nonempty_cutPresentation {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [NormalSpace Z] {bd : Set Z} (D : RayCutRaw Z bd) (hbd : IsClosed bd) :
    Nonempty (CutPresentation Z bd) :=
  ⟨D.toCutPresentation hbd⟩

/-! ## L5 assembly from per-branch cut presentations -/

/-- **L5 assembly from per-branch cut presentations, with the filled-hull stages identified.**
Given a regular exhaustion `K` with defining smooth functions `g`, a finite closed cover `Z n i`
compatible with the filled hulls, and a `CutPresentation` of every branch with respect to its
frontier, `X` admits an `A3Exhaustion` whose `n`-th stage is
`interior (relCompactFilledHull X (K n))`. -/
theorem exists_a3Exhaustion_of_regularFilledHull_with_cutPresentations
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
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hcut : ∀ n i, CutPresentation ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    ∃ E : A3Exhaustion X, ∀ n, E.stage n = interior (relCompactFilledHull X (K n)) := by
  classical
  have : LocallyPathConnectedSpace X := IM.locallyPathConnectedSpace_of_chartedSpace X
  have hKpre : ∀ n, IsPreconnected (K n) := fun n => (hK n).2.2.2.1.isPreconnected
  have hKne : ∀ n, (K n).Nonempty := fun n => ⟨p, interior_subset (hK n).2.2.1⟩
  -- Per-branch retractions from the cut presentations.
  have hRetract : ∀ n i, ∃ r : C(Z n i, relCompactFilledHull X (K n)),
      ∀ x : Z n i, (x : X) ∈ relCompactFilledHull X (K n) → (r x : X) = x := by
    intro n i
    have hcut' : CutPresentation ↥(Z n i)
        ((Subtype.val : ↥(Z n i) → X) ⁻¹'
          frontier (range (Subtype.val : ↥(Z n i) → X))) := by
      rw [Subtype.range_coe]
      exact hcut n i
    let r := retractionOfCutPresentation (L := relCompactFilledHull X (K n))
      (ι := (Subtype.val : ↥(Z n i) → X)) IsEmbedding.subtypeVal
      (hfront_sub_L n i) (hZL_sub_front n i) hcut'
    exact ⟨r.val, fun x hx => r.property x hx⟩
  choose r hr using hRetract
  -- Inward-flow data on the regular filled-hull stages.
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
    have h := oneSided_of_isRegularValue (IM := IM) (g := g n) (g n).contMDiff
      (hK n).1 hKpre' hKne' q hq'
    simpa [(hK n).2.1] using h
  have hInward : ∀ n, InwardFlowData (relCompactFilledHull X (K n)) := by
    intro n
    have hIn := inwardFlowDataOfRegularFilledHullStage K L g
      (fun n => (hK n).2.1) (fun n => (hK n).1) hL hOneSideAll n
    simpa [hL n] using hIn
  -- Assemble the retraction exhaustion and pass to the open stages.
  obtain ⟨E₀, hE₀⟩ := exists_a3RetractionExhaustion_of_finite_closed_covers_with_inwardFlow
    (X := X) K hKpre hKne p (fun n => (hK n).2.2.1) Z hZclosed hcover hinter r hr
  let E : A3Exhaustion X := E₀.toA3Exhaustion
    (fun n => by rw [hE₀ n]; exact hLpre n)
    (fun n hSC => by
      rw [hE₀ n] at hSC ⊢
      exact (hInward n).isSimplyConnected_interior hSC)
  refine ⟨E, fun n => ?_⟩
  change interior (E₀.stage n) = interior (relCompactFilledHull X (K n))
  rw [hE₀ n]

/-- **L5 assembly from per-branch cut presentations.** The `Nonempty` version of
`TauCeti.exists_a3Exhaustion_of_regularFilledHull_with_cutPresentations`. -/
theorem nonempty_a3Exhaustion_of_regularFilledHull_with_cutPresentations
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
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hcut : ∀ n i, CutPresentation ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    Nonempty (A3Exhaustion X) := by
  obtain ⟨E, _⟩ := exists_a3Exhaustion_of_regularFilledHull_with_cutPresentations
    p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front hcut
  exact ⟨E⟩

/-! ## The same assembly from the explicit geometric data `RayCutData` -/

/-- **L5 assembly from explicit ray-cut data.** Each branch `Z n i` carries a `RayCutData`
(a product neighbourhood of a proper ray, a boundary loop, and the continuity `hEdgeMatch` of the
boundary coordinate); `[NormalSpace X]` makes each closed branch `↥(Z n i)` normal, so the slit
surface is normal by `normalSpace_slitY_of_normal`. These data produce the per-branch
`CutPresentation`s of
`TauCeti.exists_a3Exhaustion_of_regularFilledHull_with_cutPresentations`. -/
theorem exists_a3Exhaustion_of_regularFilledHull_with_rayCutData
    {E H : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM ∞ X]
    [T2Space X] [NormalSpace X] [WeaklyLocallyCompactSpace X] [PreconnectedSpace X]
    [NoncompactSpace X] [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮IM, X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue IM 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hdata : ∀ n i, RayCutData ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    ∃ E : A3Exhaustion X, ∀ n, E.stage n = interior (relCompactFilledHull X (K n)) :=
  exists_a3Exhaustion_of_regularFilledHull_with_cutPresentations
    p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front
    (fun n i => by
      have : NormalSpace ↥(Z n i) := (hZclosed n i).isClosedEmbedding_subtypeVal.normalSpace
      exact (hdata n i).toCutPresentation
        (isClosed_frontier.preimage continuous_subtypeVal))

/-- **L5 assembly from explicit ray-cut data**, `Nonempty` version. -/
theorem nonempty_a3Exhaustion_of_regularFilledHull_with_rayCutData
    {E H : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM ∞ X]
    [T2Space X] [NormalSpace X] [WeaklyLocallyCompactSpace X] [PreconnectedSpace X]
    [NoncompactSpace X] [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮IM, X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue IM 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hdata : ∀ n i, RayCutData ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    Nonempty (A3Exhaustion X) := by
  obtain ⟨E, _⟩ := exists_a3Exhaustion_of_regularFilledHull_with_rayCutData
    p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front hdata
  exact ⟨E⟩

end TauCeti

end

end
