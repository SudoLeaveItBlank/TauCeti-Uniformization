/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.SimpleProperRay
public import TauCeti.Topology.Retraction.CutOpen
public import TauCeti.Topology.Retraction.SlitTopology
public import TauCeti.Topology.Retraction.RaySlit
public import TauCeti.Topology.Retraction.AngleSlit
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.BoundaryLoop
public import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Cut slit core: product neighbourhoods, closed covers and the slit quotient

This file sets up the topological core of the general cut-space construction (L5): a product
neighbourhood `RayProductNeighborhood` of a proper ray, the closed three-piece cover
`ClosedSlitCover` obtained from it, the quotient slit surface `SlitY` with closed quotient map
`slitMk` and induced quotient map `slitQ : SlitY → Z`, and the boundary data `SlitCutData` with the
assembled `CutGluing`.

## Main definitions and results

* `BoundaryLoopWithBasepoint`, `SimpleBoundaryLoop`: a simple parametrized boundary loop with a
  chosen basepoint, and `exists_boundaryTheta` giving the boundary coordinate away from the
  basepoint.
* `RayProductNeighborhood`: a product neighbourhood `N ≃ₜ [0,1) × [-1,1]` of the finite part of
  the ray (the endpoint `t = 1` is at infinity) with its boundary compatibility fields.
* `ClosedSlitCover`, `closedSlitCoverOfRayNeighborhood`: the closed cover of `Z` by `O`, `Np`,
  `Nm` and the seams `Pp`, `Pm`.
* `SlitSource`, `SlitGen`, `SlitY`, `slitMk`, `isClosedMap_slitMk`, `slitQ`,
  `isQuotientMap_slitQ`: the quotient slit surface and the quotient map `q : Y → Z`.
* `SlitCutData`, `toCutGluing`: the boundary data and the assembled `CutGluing`.
* `rayZeroSection`, `rayZeroSection_closed`: the zero section of the product neighbourhood.

The geometric inputs that are not yet constructed in the library are kept as explicit hypotheses:
`RayProductNeighborhood` (a regular product neighbourhood of the proper ray) and a simple
boundary loop (`SimpleBoundaryLoop` / `BoundaryLoopWithBasepoint`).
-/

public section

public section

noncomputable section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

/-! ## 0. Boundary loop with a basepoint and the boundary `theta` coordinate -/

/-- A parametrized boundary loop with chosen basepoint `p`, injective on `[0,1)` (so the boundary
is a simple closed curve cut at `p`; this is the `hinj` condition used in `AngleSlit`). -/
structure BoundaryLoopWithBasepoint (X : Type*) [TopologicalSpace X] (bd : Set X) (p : X) where
  /-- The basepoint lies on the boundary. -/
  hp : p ∈ bd
  /-- The boundary loop parametrization. -/
  P : BoundaryParametrization X bd
  /-- The loop starts at the basepoint. -/
  gamma_zero : (P.gamma 0 : X) = p
  injective_Iio : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t

/-- Any `BoundaryParametrization` satisfying the injectivity-on-`[0,1)` condition gives a
`BoundaryLoopWithBasepoint` by choosing `p = γ 0`. -/
theorem nonempty_boundaryLoopWithBasepoint_of_boundaryParametrization {X : Type*}
    [TopologicalSpace X] {bd : Set X} (P : BoundaryParametrization X bd)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t) :
    Nonempty (BoundaryLoopWithBasepoint X bd (P.gamma 0 : X)) :=
  ⟨⟨(P.gamma 0).property, P, rfl, hinj⟩⟩

/-- A boundary loop parametrization that is **injective on `[0,1)`** (a simple closed curve).
`BoundaryLoop.nonempty_boundaryParametrization_of_relCompactFilledHull_component` only produces
`BoundaryParametrization` (surjective loop, no injectivity), so this is the precise extra
hypothesis currently missing for `BoundaryLoopWithBasepoint`. -/
structure SimpleBoundaryLoop (X : Type*) [TopologicalSpace X] (bd : Set X) where
  /-- The boundary loop parametrization. -/
  P : BoundaryParametrization X bd
  injective_Iio : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → P.gamma s = P.gamma t → s = t

/-- A simple boundary loop gives a `BoundaryLoopWithBasepoint` at its starting point. -/
def SimpleBoundaryLoop.toBoundaryLoopWithBasepoint {X : Type*} [TopologicalSpace X]
    {bd : Set X} (S : SimpleBoundaryLoop X bd) :
    BoundaryLoopWithBasepoint X bd (S.P.gamma 0 : X) :=
  ⟨(S.P.gamma 0).property, S.P, rfl, S.injective_Iio⟩

theorem nonempty_boundaryLoopWithBasepoint_of_simpleBoundaryLoop {X : Type*}
    [TopologicalSpace X] {bd : Set X} (S : SimpleBoundaryLoop X bd) :
    Nonempty (BoundaryLoopWithBasepoint X bd (S.P.gamma 0 : X)) :=
  ⟨S.toBoundaryLoopWithBasepoint⟩

/-- **Boundary coordinate on the boundary cut at the basepoint.** For a simple boundary loop
`γ : I → bd` with `γ 0 = γ 1 = p`, there is a continuous `θ : bd \ {p} → I` with
`γ (θ b) = b` (the inverse of `γ` on `(0,1)`). -/
theorem exists_boundaryTheta {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X} {p : X}
    (h : BoundaryLoopWithBasepoint X bd p) :
    ∃ theta : C(↥{b : bd | b ≠ ⟨p, h.hp⟩}, I),
      ∀ b, (h.P.gamma (theta b) : bd) = b := by
  classical
  let pt : bd := ⟨p, h.hp⟩
  let s : Set bd := {b | b ≠ pt}
  have hsopen : IsOpen s := isClosed_singleton.isOpen_compl
  have hpt1 : (h.P.gamma 1 : bd) = pt := by
    apply Subtype.ext
    change (h.P.gamma 1 : X) = p
    rw [← h.P.gamma_zero_eq_one]
    exact h.gamma_zero
  have hlt1 : ∀ t : I, (h.P.gamma t : bd) ≠ pt → (t : ℝ) < 1 := by
    intro t ht
    rcases lt_or_eq_of_le t.property.2 with hlt | heq
    · exact hlt
    · exfalso
      apply ht
      rw [show t = (1 : I) from Subtype.ext heq, hpt1]
  have hq : IsQuotientMap (h.P.gamma : I → bd) := boundaryParam_isQuotientMap h.P
  have hqres : IsQuotientMap (s.restrictPreimage (h.P.gamma : I → bd)) :=
    hq.restrictPreimage_isOpen hsopen
  have hinjres : Function.Injective (s.restrictPreimage (h.P.gamma : I → bd)) := by
    intro a b hab
    apply Subtype.ext
    have hg : h.P.gamma a.val = h.P.gamma b.val := congrArg Subtype.val hab
    exact h.injective_Iio a.val b.val (hlt1 a.val a.property) (hlt1 b.val b.property) hg
  have hhomeo : IsHomeomorph (s.restrictPreimage (h.P.gamma : I → bd)) :=
    (isHomeomorph_iff_isQuotientMap_injective).mpr ⟨hqres, hinjres⟩
  let e : ↥(h.P.gamma ⁻¹' s) ≃ₜ ↥s :=
    hhomeo.homeomorph (s.restrictPreimage (h.P.gamma : I → bd))
  let theta : C(↥s, I) :=
    ⟨fun b => (e.symm b).val, continuous_subtypeVal.comp e.symm.continuous⟩
  refine ⟨theta, fun b => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply b)

/-- Extract the finite point of `OnePoint Z` underlying a proof that it is not `∞`. -/
noncomputable def onePointToZ {Z : Type*} (x : OnePoint Z) (hx : x ≠ ∞) : Z :=
  Classical.choose (OnePoint.ne_infty_iff_exists.mp hx)

theorem onePointToZ_coe {Z : Type*} (x : OnePoint Z) (hx : x ≠ ∞) :
    ((onePointToZ x hx : Z) : OnePoint Z) = x :=
  Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hx)

/-- A product (regular) neighbourhood of a proper ray in a space `Z`.

The model fibre is `[0,1) × [-1,1]`; the finite part of the ray sits at the zero section
`(t, 0)` for `t ∈ [0,1)`, its two sides are `s > 0` / `s < 0`, and the boundary of `Z` meets `N`
in `{0} × [-1,1]` (at least near `p`). The endpoint `t = 1` of the ray is the point at infinity.
-/
structure RayProductNeighborhood (Z : Type*) [TopologicalSpace Z] (bd : Set Z)
    {p : Z} (γ : Path (p : OnePoint Z) ∞) where
  /-- The closed regular neighbourhood in `Z`. -/
  N : Set Z
  hNclosed : IsClosed N
  /-- Product coordinates on `N`, with first coordinate in `[0,1)` (the finite part of the ray;
  `t = 1` corresponds to the point at infinity). -/
  e : ↥N ≃ₜ (↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1))
  /-- A finite point of the ray lies in the neighbourhood. -/
  hray_sub : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞), onePointToZ (γ t) ht ∈ N
  /-- The ray is the zero section: `γ t` corresponds to `(t, 0)` for `t ∈ [0,1)`. Since
  `γ 1 = ∞`, the finiteness assumption `ht` implies `t < 1`. -/
  e_ray : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞),
    e ⟨onePointToZ (γ t) ht, hray_sub t ht⟩ =
      (⟨(t : ℝ), ⟨t.property.1, by
        by_contra h
        have ht_eq : t = (1 : I) := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt h))
        exact ht (by rw [ht_eq]; exact Path.target γ)⟩⟩, ⟨0, by norm_num⟩)
  /-- The ray reaches `∞` only at its endpoint `t = 1`. Together with `e_ray` this makes the ray
  injective (`RayProductNeighborhood.hray_injective`). -/
  hfin : ∀ (t : I), (t : ℝ) < 1 → (γ t : OnePoint Z) ≠ ∞
  /-- The outer seams `s = ±1` are boundary points of the closed neighbourhood, not interior
  points of `N`. This is the minimal boundary compatibility needed to glue `Z \ interior N` to
  the two slit strips along the seams. -/
  hseam_not_interior : ∀ (z : Z) (hz : z ∈ N),
    ((e ⟨z, hz⟩).2 : ℝ) = 1 ∨ ((e ⟨z, hz⟩).2 : ℝ) = -1 → z ∉ interior N
  /-- The interior of `N` inside `Z` in product coordinates: `-1 < s < 1` (the coordinate `t`
  along the half-strip is nonnegative and does not cut out an extra boundary at `t = 0` when
  `N` is a half-disc neighbourhood of the boundary point `p`; this is what makes `p` an interior
  point of `N` and prevents an extra `O`-copy of `p` in the cut surface). -/
  hinterior : ∀ (z : Z) (hz : z ∈ N),
    z ∈ interior N ↔ -1 < ((e ⟨z, hz⟩).2 : ℝ) ∧ ((e ⟨z, hz⟩).2 : ℝ) < 1
  /-- The left edge `t = 0` of the product neighbourhood lies in the boundary `bd`. -/
  hboundary : ∀ (z : Z) (hz : z ∈ N), ((e ⟨z, hz⟩).1 : ℝ) = 0 → z ∈ bd
  /-- Every point of the zero section is a finite point of the ray `γ` (this identifies the
  abstract zero section with the ray range, needed for boundary compatibility at the banks). -/
  hzero_eq_ray : ∀ (z : Z) (hz : z ∈ N), ((e ⟨z, hz⟩).2 : ℝ) = 0 →
    ∃ t : I, (γ t : OnePoint Z) = (z : OnePoint Z)
  /-- The intersection of the product neighbourhood with `bd` is exactly the left edge `t = 0`. -/
  hbd_iff_edge : ∀ (z : Z) (hz : z ∈ N), z ∈ bd → ((e ⟨z, hz⟩).1 : ℝ) = 0
  /-- The basepoint `p` belongs to `N`. -/
  hbase_mem : p ∈ N
  /-- In product coordinates the basepoint is `(0,0)`. -/
  hbase_coord : e ⟨p, hbase_mem⟩ = (⟨0, ⟨le_rfl, zero_lt_one⟩⟩, ⟨0, by norm_num⟩)

/-- **The ray of a product neighbourhood is injective.** The product coordinates identify the
finite part of the ray with `t ↦ (t, 0)`, and `hfin` forces the only point at `∞` to be `t = 1`. -/
theorem RayProductNeighborhood.hray_injective {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    Function.Injective γ := by
  intro s t hst
  by_cases hs : (s : ℝ) < 1
  · have hsf : (γ s : OnePoint Z) ≠ ∞ := hN.hfin s hs
    have htf : (γ t : OnePoint Z) ≠ ∞ := by rw [← hst]; exact hsf
    have ht : (t : ℝ) < 1 := by
      by_contra h
      have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt h)
      have ht_eq : t = (1 : I) := Subtype.ext ht1
      exact htf (by rw [ht_eq]; exact Path.target γ)
    have hz : onePointToZ (γ s) hsf = onePointToZ (γ t) htf := by
      apply OnePoint.coe_eq_coe.mp
      rw [onePointToZ_coe, onePointToZ_coe, hst]
    have hsub : (⟨onePointToZ (γ s) hsf, hN.hray_sub s hsf⟩ : ↥hN.N) =
        ⟨onePointToZ (γ t) htf, hN.hray_sub t htf⟩ := Subtype.ext hz
    have he := congrArg hN.e hsub
    rw [hN.e_ray s hsf, hN.e_ray t htf] at he
    have hcoord : (⟨(s : ℝ), ⟨s.property.1, hs⟩⟩ : ↥(Ico (0 : ℝ) 1)) =
        ⟨(t : ℝ), ⟨t.property.1, ht⟩⟩ := congrArg Prod.fst he
    have hst_val : (s : ℝ) = (t : ℝ) :=
      congrArg (fun x : ↥(Ico (0 : ℝ) 1) => (x : ℝ)) hcoord
    exact Subtype.ext hst_val
  · have hs1 : (s : ℝ) = 1 := le_antisymm s.property.2 (le_of_not_gt hs)
    have hs_eq : s = (1 : I) := Subtype.ext hs1
    have hsz : (γ s : OnePoint Z) = ∞ := by
      rw [hs_eq]
      exact Path.target γ
    have htz : (γ t : OnePoint Z) = ∞ := by rw [← hst]; exact hsz
    have ht1 : (t : ℝ) = 1 := by
      by_contra hne
      exact hN.hfin t (lt_of_le_of_ne t.property.2 hne) htz
    exact Subtype.ext (hs1.trans ht1.symm)

/-! ## Cut presentation from a product neighbourhood of a proper ray

Given `Z`, a closed `bd ⊆ Z`, a simple proper ray `γ` meeting `bd` only at `p`, and a product
neighbourhood `N` of `γ` with the standard boundary compatibility, we construct the slit surface
`Y` as the quotient of `Z \ interior N` glued to the two sides of `N` via a closed three-piece
cover (`ClosedSlitCover`), the quotient map `q : Y → Z`, the cut boundary `B` with its coordinate
`θ`, and finally a `CutPresentation Z bd` (in `GeneralCutSpace`).

The construction is split across three modules:

* `CutSlitCore` (this file): the product neighbourhood, the closed cover, the quotient slit
  surface `SlitY` with `slitQ : SlitY → Z`, and the boundary data `SlitCutData`/`CutGluing`.
* `CutSlitGluing`: instantiation of `SlitCutData` from a product neighbourhood, the edge
  coordinates, and the `EdgeLimitMatch` interface.
* `GeneralCutSpace`: the cut-boundary coordinate `thetaSrc`/`slitTheta`, `RaySlitTheta`,
  normality criteria, and `cutPresentation_of_rayNeighborhood`.

The geometric inputs that are not available in the library are kept as explicit hypotheses of the
final theorems: a product neighbourhood (`RayProductNeighborhood`, including injectivity of the
ray via `hfin` and `hray_injective`) and a simple boundary loop (`BoundaryLoopWithBasepoint` /
`SimpleBoundaryLoop`). Normality of the slit surface is not a separate hypothesis: it is derived
from `[NormalSpace Z]` by `TauCeti.normalSpace_slitY_of_normal` (`CutSlitNormality`). -/

/-! ## 2. Intermediate interface: slit-surface data and `CutOpenData` assembly -/

/-- The data produced by the cut-space construction: a slit surface `Y`, a `CutGluing Z Y`, the
normality of `Y`, and the boundary loop/coordinate data needed for `BoundaryCoordinateData`.
`G.B` is the full cut boundary; `bd` is the original boundary of `Z`. -/
structure SlitSurfaceData (Z : Type*) [TopologicalSpace Z] (bd : Set Z) where
  /-- The slit surface. -/
  Y : Type
  /-- Topology on `Y`. -/
  [topology : TopologicalSpace Y]
  /-- The slit gluing. -/
  G : CutGluing Z Y
  /-- `Y` is normal. -/
  hnormal : NormalSpace Y
  /-- Boundary loop parametrization of `bd`. -/
  gamma : C(I, bd)
  /-- Cut-open boundary coordinate on `G.B`. -/
  theta : C(G.B, I)
  /-- The boundary of the cut space covers `bd`. -/
  image_boundary : (G.q : Y → Z) '' (G.B ∩ (G.q : Y → Z) ⁻¹' bd) = bd
  /-- On the boundary part of the cut space, `theta` lifts `G.q` through `gamma`. -/
  compatible_boundary : ∀ b : G.B, (G.q : Y → Z) b ∈ bd →
    (gamma (theta b) : Z) = (G.q : Y → Z) b
  /-- `gamma ∘ theta` is constant on the fibres of `G.q` inside `G.B`. -/
  factorsThrough_q :
    Function.FactorsThrough (fun b : G.B => gamma (theta b)) (fun b : G.B => (G.q : Y → Z) b)

/-- Build the `BoundaryCoordinateData` from `SlitSurfaceData`. -/
@[expose]
def SlitSurfaceData.toBoundaryCoordinateData {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    (d : SlitSurfaceData Z bd) :
    letI : TopologicalSpace d.Y := d.topology
    BoundaryCoordinateData d.G I := by
  letI : TopologicalSpace d.Y := d.topology
  exact
    { boundary := bd
      gamma := d.gamma
      theta := d.theta
      image_boundary := d.image_boundary
      compatible_boundary := d.compatible_boundary
      factorsThrough_q := d.factorsThrough_q }

/-- Assemble the `CutOpenData` from `SlitSurfaceData`. -/
@[expose]
def SlitSurfaceData.toCutOpenData {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    (d : SlitSurfaceData Z bd) :
    letI : TopologicalSpace d.Y := d.topology
    CutOpenData Z d.Y I := by
  letI : TopologicalSpace d.Y := d.topology
  exact d.G.toCutOpenData d.toBoundaryCoordinateData

/-! ## 3. Closed-cover quotient construction of the slit surface -/

/-- A closed cover of `Z` by three pieces: the outside `O` of the product neighbourhood and the
two sides `Np`, `Nm` of the slit strip. In the intended application `O = Z \ interior N`,
`Np = e⁻¹([0,1)×[0,1])`, `Nm = e⁻¹([0,1)×[-1,0])`, and `Pp`/`Pm` are the two outer seams
`e⁻¹([0,1)×{±1})`. -/
structure ClosedSlitCover (Z : Type*) [TopologicalSpace Z] where
  /-- The outside piece `Z \ interior N`. -/
  O : Set Z
  /-- The positive side `Np` of the slit strip. -/
  Np : Set Z
  /-- The negative side `Nm` of the slit strip. -/
  Nm : Set Z
  /-- The outer seam `Pp ⊆ O ∩ Np` where `O` is glued to `Np`. -/
  Pp : Set Z
  /-- The outer seam `Pm ⊆ O ∩ Nm` where `O` is glued to `Nm`. -/
  Pm : Set Z
  hOclosed : IsClosed O
  hNpclosed : IsClosed Np
  hNmclosed : IsClosed Nm
  hPpclosed : IsClosed Pp
  hPmclosed : IsClosed Pm
  hPpO : Pp ⊆ O
  hPpNp : Pp ⊆ Np
  hPmO : Pm ⊆ O
  hPmNm : Pm ⊆ Nm
  hPpPm_disj : Disjoint Pp Pm
  hcover : ∀ z : Z, z ∈ O ∨ z ∈ Np ∨ z ∈ Nm

/-- **Instantiate the closed slit cover from a product neighbourhood of the ray.** With
`e : N ≃ₜ [0,∞) × [-1,1]`, set
* `O = Z \ interior N`,
* `Np = e⁻¹([0,∞) × [0,1])`, `Nm = e⁻¹([0,∞) × [-1,0])`,
* `Pp = e⁻¹([0,∞) × {1})`, `Pm = e⁻¹([0,∞) × {-1})`.
Closedness and the cover follow from `hNclosed`, the homeomorphism `e`, and the seam
compatibility `hseam_not_interior`. -/
@[expose]
def closedSlitCoverOfRayNeighborhood {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ) : ClosedSlitCover Z := by
  classical
  let e := hN.e
  let NpN : Set ↥hN.N := {z | 0 ≤ ((e z).2 : ℝ)}
  let NmN : Set ↥hN.N := {z | ((e z).2 : ℝ) ≤ 0}
  let PpN : Set ↥hN.N := {z | ((e z).2 : ℝ) = 1}
  let PmN : Set ↥hN.N := {z | ((e z).2 : ℝ) = -1}
  let Np : Set Z := (Subtype.val : ↥hN.N → Z) '' NpN
  let Nm : Set Z := (Subtype.val : ↥hN.N → Z) '' NmN
  let O : Set Z := {z | z ∉ interior hN.N}
  let Pp : Set Z := {z | ∃ hz : z ∈ hN.N, ((e ⟨z, hz⟩).2 : ℝ) = 1}
  let Pm : Set Z := {z | ∃ hz : z ∈ hN.N, ((e ⟨z, hz⟩).2 : ℝ) = -1}
  have hcont : Continuous (fun z : ↥hN.N => ((e z).2 : ℝ)) :=
    continuous_subtypeVal.comp (continuous_snd.comp e.continuous)
  have hNpN_closed : IsClosed NpN := by
    simpa [NpN] using isClosed_le continuous_const hcont
  have hNmN_closed : IsClosed NmN := by
    simpa [NmN] using isClosed_le hcont continuous_const
  have hPpN_closed : IsClosed PpN := by
    simpa [PpN] using isClosed_eq hcont continuous_const
  have hPmN_closed : IsClosed PmN := by
    simpa [PmN] using isClosed_eq hcont continuous_const
  refine
    { O := O
      Np := Np
      Nm := Nm
      Pp := Pp
      Pm := Pm
      hOclosed := isOpen_interior.isClosed_compl
      hNpclosed := ?_
      hNmclosed := ?_
      hPpclosed := ?_
      hPmclosed := ?_
      hPpO := ?_
      hPpNp := ?_
      hPmO := ?_
      hPmNm := ?_
      hPpPm_disj := ?_
      hcover := ?_ }
  · simpa [Np] using hN.hNclosed.isClosedMap_subtypeVal NpN hNpN_closed
  · simpa [Nm] using hN.hNclosed.isClosedMap_subtypeVal NmN hNmN_closed
  · have hEq : Pp = (Subtype.val : ↥hN.N → Z) '' PpN := by
      ext z
      constructor
      · rintro ⟨hz, h1⟩
        exact ⟨⟨z, hz⟩, h1, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, hq⟩
    rw [hEq]
    exact hN.hNclosed.isClosedMap_subtypeVal PpN hPpN_closed
  · have hEq : Pm = (Subtype.val : ↥hN.N → Z) '' PmN := by
      ext z
      constructor
      · rintro ⟨hz, h1⟩
        exact ⟨⟨z, hz⟩, h1, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, hq⟩
    rw [hEq]
    exact hN.hNclosed.isClosedMap_subtypeVal PmN hPmN_closed
  · rintro z ⟨hz, hs⟩
    exact hN.hseam_not_interior z hz (Or.inl hs)
  · rintro z ⟨hz, hs⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    change 0 ≤ ((e ⟨z, hz⟩).2 : ℝ)
    rw [hs]
    norm_num
  · rintro z ⟨hz, hs⟩
    exact hN.hseam_not_interior z hz (Or.inr hs)
  · rintro z ⟨hz, hs⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    change ((e ⟨z, hz⟩).2 : ℝ) ≤ 0
    rw [hs]
    norm_num
  · rw [Set.disjoint_left]
    intro z hzP hzM
    rcases hzP with ⟨hz1, h1⟩
    rcases hzM with ⟨hz2, h2⟩
    have hsub : (⟨z, hz1⟩ : ↥hN.N) = ⟨z, hz2⟩ := Subtype.ext rfl
    have h01 : (1 : ℝ) = -1 := by
      calc (1 : ℝ) = ((e ⟨z, hz1⟩).2 : ℝ) := h1.symm
        _ = ((e ⟨z, hz2⟩).2 : ℝ) := by rw [hsub]
        _ = -1 := h2
    norm_num at h01
  · intro z
    by_cases hzN : z ∈ hN.N
    · let p' : ↥hN.N := ⟨z, hzN⟩
      rcases le_total (0 : ℝ) (e p').2 with hle | hle
      · exact Or.inr (Or.inl ⟨p', hle, rfl⟩)
      · exact Or.inr (Or.inr ⟨p', hle, rfl⟩)
    · refine Or.inl ?_
      intro hzint
      exact hzN (interior_subset hzint)

theorem mem_O_iff {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) {z : Z} :
    z ∈ (closedSlitCoverOfRayNeighborhood hN).O ↔ z ∉ interior hN.N := by
  unfold closedSlitCoverOfRayNeighborhood
  rfl

theorem mem_Np_iff {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) {z : Z} :
    z ∈ (closedSlitCoverOfRayNeighborhood hN).Np ↔
    ∃ hz : z ∈ hN.N, 0 ≤ ((hN.e ⟨z, hz⟩).2 : ℝ) := by
  unfold closedSlitCoverOfRayNeighborhood
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.property, hq⟩
  · rintro ⟨hz, h0⟩
    exact ⟨⟨z, hz⟩, h0, rfl⟩

theorem mem_Nm_iff {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) {z : Z} :
    z ∈ (closedSlitCoverOfRayNeighborhood hN).Nm ↔
    ∃ hz : z ∈ hN.N, ((hN.e ⟨z, hz⟩).2 : ℝ) ≤ 0 := by
  unfold closedSlitCoverOfRayNeighborhood
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.property, hq⟩
  · rintro ⟨hz, h0⟩
    exact ⟨⟨z, hz⟩, h0, rfl⟩

theorem mem_Pp_iff {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) {z : Z} :
    z ∈ (closedSlitCoverOfRayNeighborhood hN).Pp ↔
    ∃ hz : z ∈ hN.N, ((hN.e ⟨z, hz⟩).2 : ℝ) = 1 := by
  unfold closedSlitCoverOfRayNeighborhood
  rfl

theorem mem_Pm_iff {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) {z : Z} :
    z ∈ (closedSlitCoverOfRayNeighborhood hN).Pm ↔
    ∃ hz : z ∈ hN.N, ((hN.e ⟨z, hz⟩).2 : ℝ) = -1 := by
  unfold closedSlitCoverOfRayNeighborhood
  rfl

/-- The source of the pushout: `O ⊔ Np ⊔ Nm`. -/
abbrev SlitSource {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) : Type _ :=
  ↥c.O ⊕ (↥c.Np ⊕ ↥c.Nm)

/-- The fold map `O ⊔ Np ⊔ Nm → Z`. -/
@[expose]
def slitFold {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) :
    SlitSource c → Z :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

theorem continuous_slitFold {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) :
    Continuous (slitFold c) :=
  continuous_sumElim.mpr ⟨continuous_subtypeVal,
    continuous_sumElim.mpr ⟨continuous_subtypeVal, continuous_subtypeVal⟩⟩

/-- **The fold map of a closed three-piece cover is a quotient map.** This is the three-piece
version of `SlitTopology.isQuotientMap_sumElim_subtypeVal` (proved directly via closedness of the
preimage and closed images under the three closed inclusions). -/
theorem isQuotientMap_slitFold {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) :
    IsQuotientMap (slitFold c) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, ?_⟩
  · intro z
    rcases c.hcover z with hO | hNp | hNm
    · exact ⟨Sum.inl ⟨z, hO⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨z, hNp⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨z, hNm⟩), rfl⟩
  · intro s
    constructor
    · intro hs
      exact hs.preimage (continuous_slitFold c)
    · intro hpre
      have hpreO : IsClosed ((Subtype.val : ↥c.O → Z) ⁻¹' s) := by
        have h := hpre.preimage
          (continuous_inl : Continuous (Sum.inl : ↥c.O → SlitSource c))
        simpa [slitFold, Set.preimage, Sum.elim] using h
      have hpreNp : IsClosed ((Subtype.val : ↥c.Np → Z) ⁻¹' s) := by
        have h := hpre.preimage
          ((continuous_inr : Continuous (Sum.inr : ↥c.Np ⊕ ↥c.Nm → SlitSource c)).comp
            (continuous_inl : Continuous (Sum.inl : ↥c.Np → ↥c.Np ⊕ ↥c.Nm)))
        simpa [slitFold, Set.preimage, Sum.elim] using h
      have hpreNm : IsClosed ((Subtype.val : ↥c.Nm → Z) ⁻¹' s) := by
        have h := hpre.preimage
          ((continuous_inr : Continuous (Sum.inr : ↥c.Np ⊕ ↥c.Nm → SlitSource c)).comp
            (continuous_inr : Continuous (Sum.inr : ↥c.Nm → ↥c.Np ⊕ ↥c.Nm)))
        simpa [slitFold, Set.preimage, Sum.elim] using h
      have himgO : (Subtype.val : ↥c.O → Z) '' ((Subtype.val : ↥c.O → Z) ⁻¹' s) = s ∩ c.O := by
        ext z
        constructor
        · rintro ⟨o, ho, rfl⟩
          exact ⟨ho, o.property⟩
        · rintro ⟨hz, hzo⟩
          exact ⟨⟨z, hzo⟩, hz, rfl⟩
      have himgNp : (Subtype.val : ↥c.Np → Z) '' ((Subtype.val : ↥c.Np → Z) ⁻¹' s) =
          s ∩ c.Np := by
        ext z
        constructor
        · rintro ⟨n, hn, rfl⟩
          exact ⟨hn, n.property⟩
        · rintro ⟨hz, hzn⟩
          exact ⟨⟨z, hzn⟩, hz, rfl⟩
      have himgNm : (Subtype.val : ↥c.Nm → Z) '' ((Subtype.val : ↥c.Nm → Z) ⁻¹' s) =
          s ∩ c.Nm := by
        ext z
        constructor
        · rintro ⟨n, hn, rfl⟩
          exact ⟨hn, n.property⟩
        · rintro ⟨hz, hzn⟩
          exact ⟨⟨z, hzn⟩, hz, rfl⟩
      have hOcl : IsClosed (s ∩ c.O) := by
        rw [← himgO]
        exact c.hOclosed.isClosedMap_subtypeVal _ hpreO
      have hNpcl : IsClosed (s ∩ c.Np) := by
        rw [← himgNp]
        exact c.hNpclosed.isClosedMap_subtypeVal _ hpreNp
      have hNmcl : IsClosed (s ∩ c.Nm) := by
        rw [← himgNm]
        exact c.hNmclosed.isClosedMap_subtypeVal _ hpreNm
      have hEq : s = (s ∩ c.O) ∪ ((s ∩ c.Np) ∪ (s ∩ c.Nm)) := by
        ext z
        constructor
        · intro hz
          rcases c.hcover z with hO | hNp | hNm
          · exact Or.inl ⟨hz, hO⟩
          · exact Or.inr (Or.inl ⟨hz, hNp⟩)
          · exact Or.inr (Or.inr ⟨hz, hNm⟩)
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      rw [hEq]
      exact hOcl.union (hNpcl.union hNmcl)

/-- The relation generating the slit gluing: `O` is glued to `Np` along `Pp`, and to `Nm` along
`Pm`; `Np` and `Nm` are **not** glued to each other (the two banks of the ray stay distinct). -/
inductive SlitGen {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) :
    SlitSource c → SlitSource c → Prop where
  | O_Np (o : ↥c.O) (n : ↥c.Np) (h : (o : Z) = (n : Z)) (hp : (o : Z) ∈ c.Pp) :
      SlitGen c (Sum.inl o) (Sum.inr (Sum.inl n))
  | Np_O (o : ↥c.O) (n : ↥c.Np) (h : (o : Z) = (n : Z)) (hp : (o : Z) ∈ c.Pp) :
      SlitGen c (Sum.inr (Sum.inl n)) (Sum.inl o)
  | O_Nm (o : ↥c.O) (n : ↥c.Nm) (h : (o : Z) = (n : Z)) (hp : (o : Z) ∈ c.Pm) :
      SlitGen c (Sum.inl o) (Sum.inr (Sum.inr n))
  | Nm_O (o : ↥c.O) (n : ↥c.Nm) (h : (o : Z) = (n : Z)) (hp : (o : Z) ∈ c.Pm) :
      SlitGen c (Sum.inr (Sum.inr n)) (Sum.inl o)

theorem slitGen_symm {Z : Type*} [TopologicalSpace Z] {c : ClosedSlitCover Z}
    {a b : SlitSource c} (h : SlitGen c a b) : SlitGen c b a := by
  cases h with
  | O_Np o n hEq hp => exact SlitGen.Np_O o n hEq hp
  | Np_O o n hEq hp => exact SlitGen.O_Np o n hEq hp
  | O_Nm o n hEq hp => exact SlitGen.Nm_O o n hEq hp
  | Nm_O o n hEq hp => exact SlitGen.O_Nm o n hEq hp

/-- Local confluence of the two seam relations: the only possible chain of two generators is
`Np -- O -- Np`, `Nm -- O -- Nm`, or a return along the same seam; `O -- Np -- O` and
`O -- Nm -- O`; the mixed case would require `Pp ∩ Pm ≠ ∅`. -/
theorem slitGen_trans_of_disj {Z : Type*} [TopologicalSpace Z] {c : ClosedSlitCover Z}
    (hdisj : Disjoint c.Pp c.Pm) {a b d : SlitSource c}
    (hab : SlitGen c a b) (hbd : SlitGen c b d) : a = d ∨ SlitGen c a d := by
  cases hab with
  | O_Np o n h1 hp1 =>
      cases hbd with
      | Np_O o' n' h2 hp2 =>
          have ho : o = o' := Subtype.ext (by rw [h1, h2])
          exact Or.inl (by rw [ho])
  | Np_O o n h1 hp1 =>
      cases hbd with
      | O_Np o' n' h2 hp2 =>
          have hn : n = n' := Subtype.ext (by rw [← h1, h2])
          exact Or.inl (by rw [hn])
      | O_Nm o' m' h2 hp2 =>
          exfalso
          exact (Set.disjoint_left.mp hdisj hp1) hp2
  | O_Nm o n h1 hp1 =>
      cases hbd with
      | Nm_O o' n' h2 hp2 =>
          have ho : o = o' := Subtype.ext (by rw [h1, h2])
          exact Or.inl (by rw [ho])
  | Nm_O o n h1 hp1 =>
      cases hbd with
      | O_Nm o' n' h2 hp2 =>
          have hn : n = n' := Subtype.ext (by rw [← h1, h2])
          exact Or.inl (by rw [hn])
      | O_Np o' n' h2 hp2 =>
          exfalso
          exact (Set.disjoint_right.mp hdisj hp1) hp2

/-- Classification of the equivalence closure of `SlitGen`: under `Pp ∩ Pm = ∅`, two source
points are equivalent iff they are equal or directly related by a single seam generator. This is
the key input for proving that the saturation of a closed set is a finite union of closed sets. -/
theorem eqvGen_iff {Z : Type*} [TopologicalSpace Z] {c : ClosedSlitCover Z}
    (hdisj : Disjoint c.Pp c.Pm) {a b : SlitSource c} :
    Relation.EqvGen (SlitGen c) a b ↔ a = b ∨ SlitGen c a b := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact Or.inr h
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
        rcases ih with rfl | hg
        · exact Or.inl rfl
        · exact Or.inr (slitGen_symm hg)
    | trans a b d _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | hg1
        · exact ih₂
        · rcases ih₂ with rfl | hg2
          · exact Or.inr hg1
          · rcases slitGen_trans_of_disj hdisj hg1 hg2 with rfl | hg
            · exact Or.inl rfl
            · exact Or.inr hg
  · rintro (rfl | hg)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hg

/-- The quotient type `Y`: the slit surface as a quotient of `O ⊔ Np ⊔ Nm`. -/
abbrev SlitY {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) : Type _ :=
  Quotient (Relation.EqvGen.setoid (SlitGen c))

/-- The quotient map from `O ⊔ Np ⊔ Nm` to `Y`. -/
@[expose]
def slitMk {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) :
    SlitSource c → SlitY c :=
  Quotient.mk' (s := Relation.EqvGen.setoid (SlitGen c))

/-- **`slitMk` is a closed map.** Under `Pp ∩ Pm = ∅`, every equivalence class has at most two
elements (the seam pairs), so the saturation of a closed set `F` is a finite union of `F` and
four closed "swap" images: `O ↔ Np` along `Pp` and `O ↔ Nm` along `Pm`. -/
theorem isClosedMap_slitMk {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z)
    (hdisj : Disjoint c.Pp c.Pm) : IsClosedMap (slitMk c) := by
  classical
  intro F hF
  -- source subsets mapping to the seams
  let FOP : Set ↥c.O := {o | (Sum.inl o : SlitSource c) ∈ F ∧ (o : Z) ∈ c.Pp}
  let FNP : Set ↥c.Np := {n | (Sum.inr (Sum.inl n) : SlitSource c) ∈ F ∧ (n : Z) ∈ c.Pp}
  let FOM : Set ↥c.O := {o | (Sum.inl o : SlitSource c) ∈ F ∧ (o : Z) ∈ c.Pm}
  let FNM : Set ↥c.Nm := {n | (Sum.inr (Sum.inr n) : SlitSource c) ∈ F ∧ (n : Z) ∈ c.Pm}
  have hFOP : IsClosed FOP :=
    (hF.preimage continuous_inl).inter (c.hPpclosed.preimage continuous_subtypeVal)
  have hFNP : IsClosed FNP :=
    (hF.preimage (continuous_inr.comp continuous_inl)).inter
      (c.hPpclosed.preimage continuous_subtypeVal)
  have hFOM : IsClosed FOM :=
    (hF.preimage continuous_inl).inter (c.hPmclosed.preimage continuous_subtypeVal)
  have hFNM : IsClosed FNM :=
    (hF.preimage (continuous_inr.comp continuous_inr)).inter
      (c.hPmclosed.preimage continuous_subtypeVal)
  have himgOP : IsClosed ((Subtype.val : ↥c.O → Z) '' FOP) :=
    c.hOclosed.isClosedMap_subtypeVal FOP hFOP
  have himgNP : IsClosed ((Subtype.val : ↥c.Np → Z) '' FNP) :=
    c.hNpclosed.isClosedMap_subtypeVal FNP hFNP
  have himgOM : IsClosed ((Subtype.val : ↥c.O → Z) '' FOM) :=
    c.hOclosed.isClosedMap_subtypeVal FOM hFOM
  have himgNM : IsClosed ((Subtype.val : ↥c.Nm → Z) '' FNM) :=
    c.hNmclosed.isClosedMap_subtypeVal FNM hFNM
  let S1 : Set (SlitSource c) :=
    (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) ''
      ((Subtype.val : ↥c.Np → Z) ⁻¹' ((Subtype.val : ↥c.O → Z) '' FOP))
  let S2 : Set (SlitSource c) :=
    (fun o : ↥c.O => (Sum.inl o : SlitSource c)) ''
      ((Subtype.val : ↥c.O → Z) ⁻¹' ((Subtype.val : ↥c.Np → Z) '' FNP))
  let S3 : Set (SlitSource c) :=
    (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) ''
      ((Subtype.val : ↥c.Nm → Z) ⁻¹' ((Subtype.val : ↥c.O → Z) '' FOM))
  let S4 : Set (SlitSource c) :=
    (fun o : ↥c.O => (Sum.inl o : SlitSource c)) ''
      ((Subtype.val : ↥c.O → Z) ⁻¹' ((Subtype.val : ↥c.Nm → Z) '' FNM))
  have hembNp : IsClosedEmbedding
      (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) :=
    IsClosedEmbedding.inr.comp IsClosedEmbedding.inl
  have hembNm : IsClosedEmbedding
      (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) :=
    IsClosedEmbedding.inr.comp IsClosedEmbedding.inr
  have hembO : IsClosedEmbedding (fun o : ↥c.O => (Sum.inl o : SlitSource c)) :=
    IsClosedEmbedding.inl
  have hS1 : IsClosed S1 :=
    hembNp.isClosedMap _ (himgOP.preimage continuous_subtypeVal)
  have hS2 : IsClosed S2 :=
    hembO.isClosedMap _ (himgNP.preimage continuous_subtypeVal)
  have hS3 : IsClosed S3 :=
    hembNm.isClosedMap _ (himgOM.preimage continuous_subtypeVal)
  have hS4 : IsClosed S4 :=
    hembO.isClosedMap _ (himgNM.preimage continuous_subtypeVal)
  let sat : Set (SlitSource c) := {b | ∃ a ∈ F, Relation.EqvGen (SlitGen c) a b}
  have hsat_eq : sat = F ∪ (S1 ∪ (S2 ∪ (S3 ∪ S4))) := by
    ext b
    constructor
    · rintro ⟨a, ha, hrel⟩
      rcases (eqvGen_iff hdisj).mp hrel with rfl | hg
      · exact Or.inl ha
      · cases hg with
        | O_Np o n hEq hp =>
            refine Or.inr (Or.inl ?_)
            exact ⟨n, ⟨o, ⟨by simpa [Sum.elim] using ha, hp⟩, hEq⟩, rfl⟩
        | Np_O o n hEq hp =>
            refine Or.inr (Or.inr (Or.inl ?_))
            exact ⟨o, ⟨n, ⟨by simpa [Sum.elim] using ha, by rw [← hEq]; exact hp⟩,
              hEq.symm⟩, rfl⟩
        | O_Nm o n hEq hp =>
            refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
            exact ⟨n, ⟨o, ⟨by simpa [Sum.elim] using ha, hp⟩, hEq⟩, rfl⟩
        | Nm_O o n hEq hp =>
            refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
            exact ⟨o, ⟨n, ⟨by simpa [Sum.elim] using ha, by rw [← hEq]; exact hp⟩,
              hEq.symm⟩, rfl⟩
    · rintro (hb | ((⟨n, hn, rfl⟩) | (⟨o, ho, rfl⟩) | (⟨n, hn, rfl⟩) | (⟨o, ho, rfl⟩)))
      · exact ⟨b, hb, Relation.EqvGen.refl _⟩
      · rcases hn with ⟨o, homem, hEq⟩
        rcases homem with ⟨hF, hp⟩
        refine ⟨Sum.inl o, hF, ?_⟩
        exact Relation.EqvGen.rel _ _ (SlitGen.O_Np o n hEq hp)
      · rcases ho with ⟨n, hmem, hEq⟩
        rcases hmem with ⟨hF, hp⟩
        refine ⟨Sum.inr (Sum.inl n), hF, ?_⟩
        exact Relation.EqvGen.rel _ _
          (SlitGen.Np_O o n hEq.symm (by rw [← hEq]; exact hp))
      · rcases hn with ⟨o, homem, hEq⟩
        rcases homem with ⟨hF, hp⟩
        refine ⟨Sum.inl o, hF, ?_⟩
        exact Relation.EqvGen.rel _ _ (SlitGen.O_Nm o n hEq hp)
      · rcases ho with ⟨n, hmem, hEq⟩
        rcases hmem with ⟨hF, hp⟩
        refine ⟨Sum.inr (Sum.inr n), hF, ?_⟩
        exact Relation.EqvGen.rel _ _
          (SlitGen.Nm_O o n hEq.symm (by rw [← hEq]; exact hp))
  have hsat_closed : IsClosed sat := by
    rw [hsat_eq]
    exact hF.union (hS1.union (hS2.union (hS3.union hS4)))
  have hpre : (slitMk c) ⁻¹' (slitMk c '' F) = sat := by
    ext b
    constructor
    · intro hb
      rw [Set.mem_preimage] at hb
      obtain ⟨a, ha, hab⟩ := hb
      exact ⟨a, ha, Quotient.exact hab⟩
    · rintro ⟨a, ha, hrel⟩
      exact ⟨a, ha, Quotient.sound hrel⟩
  have hpre_closed : IsClosed ((slitMk c) ⁻¹' (slitMk c '' F)) := by
    rw [hpre]
    exact hsat_closed
  exact (isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage).mp hpre_closed

/-- The induced map `q : Y → Z`, well-defined because every generator of `SlitGen` maps to the
same point of `Z`. -/
@[expose]
def slitQ {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) : SlitY c → Z :=
  Quotient.lift (slitFold c) (by
    intro a b h
    induction h with
    | rel a b h =>
        cases h with
        | O_Np o n h _ => simpa [slitFold, Sum.elim] using h
        | Np_O o n h _ => simpa [slitFold, Sum.elim] using h.symm
        | O_Nm o n h _ => simpa [slitFold, Sum.elim] using h
        | Nm_O o n h _ => simpa [slitFold, Sum.elim] using h.symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem continuous_slitQ {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) :
    Continuous (slitQ c) :=
  (continuous_slitFold c).quotient_lift _

/-- **The induced map `q : Y → Z` is a quotient map.** -/
theorem isQuotientMap_slitQ {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) :
    IsQuotientMap (slitQ c) := by
  have hcomp : slitQ c ∘ slitMk c = slitFold c := by
    funext a
    rfl
  have hmk : IsQuotientMap (slitMk c) := isQuotientMap_quotient_mk'
  have hqcomp : IsQuotientMap (slitQ c ∘ slitMk c) := by
    rw [hcomp]
    exact isQuotientMap_slitFold c
  exact IsQuotientMap.of_comp_isQuotientMap hmk hqcomp

theorem slitQ_slitMk {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z)
    (a : SlitSource c) : slitQ c (slitMk c a) = slitFold c a := rfl

/-! ## 4. Cut boundary and the `CutGluing` fields -/

/-- The two banks of the slit in the source `O ⊔ Np ⊔ Nm`: copies of the sets `bankP ⊆ Np` and
`bankM ⊆ Nm` (in the intended instantiation: the zero section of the product coordinates on
`Np` and `Nm`). -/
@[expose]
def slitBankSourceP {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) (bankP : Set Z) :
    Set (SlitSource c) :=
  {a | ∃ n : ↥c.Np, (n : Z) ∈ bankP ∧ a = Sum.inr (Sum.inl n)}

/-- The negative bank of the slit in the source `O ⊔ Np ⊔ Nm`: the `Nm`-copy of `bankM`. -/
@[expose]
def slitBankSourceM {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) (bankM : Set Z) :
    Set (SlitSource c) :=
  {a | ∃ n : ↥c.Nm, (n : Z) ∈ bankM ∧ a = Sum.inr (Sum.inr n)}

/-- The bank set in `Y = SlitY c`. -/
@[expose]
def slitBankY {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z)
    (bankP bankM : Set Z) : Set (SlitY c) :=
  slitMk c '' (slitBankSourceP c bankP ∪ slitBankSourceM c bankM)

/-- The cut boundary `B = q⁻¹(bd) ∪ banks` in `Y = SlitY c`. -/
@[expose]
def slitBoundarySet {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) (bd : Set Z)
    (bankP bankM : Set Z) : Set (SlitY c) :=
  {y | slitQ c y ∈ bd} ∪ slitBankY c bankP bankM

/-- **Boundary data for the closed-cover slit surface.** The hypotheses are exactly the
geometric facts about the ray and the banks that remain to be discharged from
`RayProductNeighborhood`:
* `hbank_closed`: the bank set is closed in `Y`;
* `hbank_q_sub_R`: the image of the banks under `q` lies in the ray set `R`;
* `hRayInB`: every point of `Y` over the ray lies in `B`;
* `hOffEq`: away from `bd` and the ray `R`, two source points with the same `Z`-image have the
  same class in `Y` (they are either equal in a piece or glued along a seam `Pp/Pm`). -/
structure SlitCutData {Z : Type*} [TopologicalSpace Z] (c : ClosedSlitCover Z) (bd R : Set Z) where
  /-- The bank in the positive piece `Np`, as a subset of `Z`. -/
  bankP : Set Z
  /-- The bank in the negative piece `Nm`, as a subset of `Z`. -/
  bankM : Set Z
  hbd : IsClosed bd
  hbank_closed : IsClosed (slitBankY c bankP bankM)
  hbank_q_sub_R : slitQ c '' (slitBankY c bankP bankM) ⊆ R
  hRayInB : ∀ y : SlitY c, slitQ c y ∈ R → y ∈ slitBoundarySet c bd bankP bankM
  hOffEq : ∀ a b : SlitSource c, slitFold c a = slitFold c b →
    slitFold c a ∉ bd → slitFold c a ∉ R → slitMk c a = slitMk c b

theorem preimage_image_slitBoundary_subset {Z : Type*} [TopologicalSpace Z]
    {c : ClosedSlitCover Z} {bd R : Set Z} (d : SlitCutData c bd R) :
    (slitQ c) ⁻¹' ((slitQ c) '' (slitBoundarySet c bd d.bankP d.bankM)) ⊆
      slitBoundarySet c bd d.bankP d.bankM := by
  intro y hy
  rw [Set.mem_preimage] at hy
  obtain ⟨b, hbB, hqb⟩ := hy
  by_cases hzbd : slitQ c y ∈ bd
  · exact Or.inl hzbd
  · refine Or.inr ?_
    have hb_not_qbd : slitQ c b ∉ bd := by
      intro h
      exact hzbd (by rw [← hqb]; exact h)
    have hb : b ∈ slitBankY c d.bankP d.bankM := hbB.resolve_left hb_not_qbd
    have hqR : slitQ c b ∈ R := d.hbank_q_sub_R ⟨b, hb, rfl⟩
    have hyR : slitQ c y ∈ R := by
      rw [← hqb]
      exact hqR
    exact (d.hRayInB y hyR).resolve_left hzbd

theorem injOn_compl_slitBoundary {Z : Type*} [TopologicalSpace Z]
    {c : ClosedSlitCover Z} {bd R : Set Z} (d : SlitCutData c bd R) :
    Set.InjOn (slitQ c) (slitBoundarySet c bd d.bankP d.bankM)ᶜ := by
  intro y₁ hy₁ y₂ hy₂ hq
  have hzbd : slitQ c y₁ ∉ bd := fun h => hy₁ (Or.inl h)
  have hzR : slitQ c y₁ ∉ R := fun h => hy₁ (d.hRayInB y₁ h)
  obtain ⟨a₁, rfl⟩ := Quotient.mk_surjective y₁
  obtain ⟨a₂, rfl⟩ := Quotient.mk_surjective y₂
  have hfold : slitFold c a₁ = slitFold c a₂ := by
    change slitQ c (slitMk c a₁) = slitQ c (slitMk c a₂) at hq
    simpa [slitQ_slitMk] using hq
  exact d.hOffEq a₁ a₂ hfold hzbd hzR

/-- Assemble the `CutGluing` fields `q`, `isQuotientMap_q`, `B`, `isClosed_B`,
`preimage_image_B_subset`, `injOn_compl_B` from `SlitCutData`. -/
@[expose]
def SlitCutData.toCutGluing {Z : Type*} [TopologicalSpace Z] {c : ClosedSlitCover Z}
    {bd R : Set Z} (d : SlitCutData c bd R) : CutGluing Z (SlitY c) where
  q := ⟨slitQ c, continuous_slitQ c⟩
  isQuotientMap_q := isQuotientMap_slitQ c
  B := slitBoundarySet c bd d.bankP d.bankM
  isClosed_B := (d.hbd.preimage (continuous_slitQ c)).union d.hbank_closed
  preimage_image_B_subset := preimage_image_slitBoundary_subset d
  injOn_compl_B := injOn_compl_slitBoundary d

/-! ## 5. Instantiating `SlitCutData` from a product neighbourhood -/

/-- The zero section of the product neighbourhood: the set of points of `N` whose second
coordinate is `0` (the slit ray in the model `[0,1) × [-1,1]`). -/
@[expose]
def rayZeroSection {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) : Set Z :=
  {z | ∃ hz : z ∈ hN.N, ((hN.e ⟨z, hz⟩).2 : ℝ) = 0}

theorem rayZeroSection_closed {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    IsClosed (rayZeroSection hN) := by
  classical
  let RN : Set ↥hN.N := {q | ((hN.e q).2 : ℝ) = 0}
  have hcont : Continuous (fun q : ↥hN.N => ((hN.e q).2 : ℝ)) :=
    continuous_subtypeVal.comp (continuous_snd.comp hN.e.continuous)
  have hRN_closed : IsClosed RN := by
    simpa [RN] using isClosed_eq hcont continuous_const
  have hEq : rayZeroSection hN = (Subtype.val : ↥hN.N → Z) '' RN := by
    ext z
    constructor
    · rintro ⟨hz, h0⟩
      exact ⟨⟨z, hz⟩, h0, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
  rw [hEq]
  exact hN.hNclosed.isClosedMap_subtypeVal RN hRN_closed

end TauCeti

end

end
