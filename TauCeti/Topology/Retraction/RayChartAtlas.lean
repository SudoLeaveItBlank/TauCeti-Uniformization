/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutPresentationAssembly
public import TauCeti.Topology.Retraction.RaySlit
public import TauCeti.Topology.Retraction.BoundaryLoopSection

/-!
# Local chart atlas and weak branch-cut interfaces

This file provides the weak interfaces for the general-branch construction that avoid a global
product homeomorphism `N ≃ₜ [0,1) × [-1,1]`:

* `RayFiniteBeforeEnd` and the equivalence `ray_injective_iff_fin` between injectivity of a proper
  ray and finiteness before its endpoint;
* `isClosed_bd_of_subset_N`: closing the boundary from `bd ⊆ N`;
* `RayHalfStripChart`, `RayChartAtlas` and the proved finite-subcover step
  `exists_finite_chart_subcover_of_compact_interval`;
* `WeakEdgeRayCutRaw`: a `SlitSurfaceData` together with a simple proper ray, which already yields
  `CutPresentation` and hence a retraction, without any `RayProductNeighborhood` or
  `EdgeLimitMatch`.

The remaining geometric construction is the local-to-global gluing of compatible half-strip charts
along a proper ray (and the boundary/seam compatibility at the ray's endpoint on `bd`).
-/

public section

open Set Topology
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
  {γ : Path (p : OnePoint Z) ∞}

/-! ## Finiteness before the endpoint and injectivity of the ray -/

/-- `γ` does not hit `∞` before `t = 1`. -/
abbrev RayFiniteBeforeEnd (γ : Path (p : OnePoint Z) ∞) : Prop :=
  ∀ t : I, (t : ℝ) < 1 → (γ t : OnePoint Z) ≠ ∞

theorem ray_injective_of_fin (hN : RayProductNeighborhood Z bd γ)
    (hfin : RayFiniteBeforeEnd γ) : Function.Injective γ := by
  intro t s hts
  by_cases ht1 : (t : ℝ) = 1
  · have ht : t = (1 : I) := Subtype.ext ht1
    have hgeom : (γ s : OnePoint Z) = ∞ := by
      rw [← hts, ht]
      exact γ.target
    by_cases hs1 : (s : ℝ) = 1
    · exact ht.trans (Subtype.ext hs1).symm
    · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 hs1
      exact (hfin s hslt hgeom).elim
  · by_cases hs1 : (s : ℝ) = 1
    · have hs : s = (1 : I) := Subtype.ext hs1
      have hgeom : (γ t : OnePoint Z) = ∞ := by
        rw [hts, hs]
        exact γ.target
      have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
      exact (hfin t htlt hgeom).elim
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
      have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 hs1
      have htfin : (γ t : OnePoint Z) ≠ ∞ := hfin t htlt
      have hsfin : (γ s : OnePoint Z) ≠ ∞ := hfin s hslt
      have hz : onePointToZ (γ t) htfin = onePointToZ (γ s) hsfin := by
        apply OnePoint.coe_eq_coe.mp
        rw [onePointToZ_coe, onePointToZ_coe]
        exact hts
      have hsub : (⟨onePointToZ (γ t) htfin, hN.hray_sub t htfin⟩ : ↥hN.N) =
          ⟨onePointToZ (γ s) hsfin, hN.hray_sub s hsfin⟩ := Subtype.ext hz
      have heq := congrArg hN.e hsub
      rw [hN.e_ray t htfin, hN.e_ray s hsfin] at heq
      have hfirst : (⟨(t : ℝ), ⟨t.property.1, htlt⟩⟩ : ↥(Ico (0 : ℝ) 1)) =
          ⟨(s : ℝ), ⟨s.property.1, hslt⟩⟩ := congrArg Prod.fst heq
      have hst_val : (t : ℝ) = (s : ℝ) :=
        congrArg (fun x : ↥(Ico (0 : ℝ) 1) => (x : ℝ)) hfirst
      exact Subtype.ext hst_val

theorem fin_of_ray_injective (hγ : Function.Injective γ) : RayFiniteBeforeEnd γ := by
  intro t ht hinf
  have ht1 : t = (1 : I) := by
    apply hγ
    rw [hinf, γ.target]
  rw [ht1] at ht
  exact absurd ht (lt_irrefl (1 : ℝ))

lemma ray_injective_iff_fin (hN : RayProductNeighborhood Z bd γ) :
    Function.Injective γ ↔ RayFiniteBeforeEnd γ :=
  ⟨fun h => fin_of_ray_injective h, fun h => ray_injective_of_fin hN h⟩

/-! ## Closing the boundary from `bd ⊆ N` -/

lemma isClosed_bd_of_subset_N (hN : RayProductNeighborhood Z bd γ) (hsub : bd ⊆ hN.N) :
    IsClosed bd := by
  classical
  have hEq : bd = {z : Z | ∃ hz : z ∈ hN.N, ((hN.e ⟨z, hz⟩).1 : ℝ) = 0} := by
    ext z
    constructor
    · intro hz
      exact ⟨hsub hz, hN.hbd_iff_edge z (hsub hz) hz⟩
    · rintro ⟨hzN, h0⟩
      exact hN.hboundary z hzN h0
  rw [hEq]
  let RN : Set ↥hN.N := {q | ((hN.e q).1 : ℝ) = 0}
  have hRNclosed : IsClosed RN := by
    have hcont : Continuous (fun q : ↥hN.N => ((hN.e q).1 : ℝ)) :=
      continuous_subtypeVal.comp (continuous_fst.comp hN.e.continuous)
    have : RN = {q : ↥hN.N | ((hN.e q).1 : ℝ) = 0} := rfl
    rw [this]
    exact isClosed_eq hcont continuous_const
  have hImg : {z : Z | ∃ hz : z ∈ hN.N, ((hN.e ⟨z, hz⟩).1 : ℝ) = 0} =
      (Subtype.val : ↥hN.N → Z) '' RN := by
    ext z
    constructor
    · rintro ⟨hz, h0⟩
      exact ⟨⟨z, hz⟩, h0, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
  rw [hImg]
  exact hN.hNclosed.isClosedMap_subtypeVal RN hRNclosed

/-! ## Half-strip charts and the local-to-global interface -/

/-- A local half-strip slice chart along the ray: `U` is open in `Z`, `V` is an open subset of
`ℝ × ℝ` containing the relevant `(t,0)` points, and `e` sends finite ray points to `(t,0)`. -/
structure RayHalfStripChart (Z : Type*) [TopologicalSpace Z] (p : Z)
    (γ : Path (p : OnePoint Z) ∞) where
  U : Set Z
  hUopen : IsOpen U
  V : Set (ℝ × ℝ)
  hVopen : IsOpen V
  e : ↥U ≃ₜ ↥V
  ray_in_U : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞) (hU : onePointToZ (γ t) ht ∈ U),
    ((e ⟨onePointToZ (γ t) ht, hU⟩ : ↥V) : ℝ × ℝ) = ((t : ℝ), 0)

/-- Longitudinal coordinate of a ray chart at a point. -/
def RayHalfStripChart.tCoord (C : RayHalfStripChart Z p γ) (x : Z) (hx : x ∈ C.U) : ℝ :=
  ((C.e ⟨x, hx⟩ : ↥C.V) : ℝ × ℝ).1

/-- A finite chart subcover of a compact parameter interval `[0,R]`, `R < 1`. -/
theorem exists_finite_chart_subcover_of_compact_interval
    {ι : Type*} (hfin : RayFiniteBeforeEnd γ) {R : ℝ} (hR : R < 1) (_hR0 : 0 ≤ R)
    (C : ι → RayHalfStripChart Z p γ)
    (hcover : ∀ t : I, ∀ htR : (t : ℝ) ≤ R, ∃ i,
      onePointToZ (γ t) (hfin t (lt_of_le_of_lt htR hR)) ∈ (C i).U) :
    ∃ s : Finset ι, ∀ t : I, ∀ htR : (t : ℝ) ≤ R, ∃ i ∈ s,
      onePointToZ (γ t) (hfin t (lt_of_le_of_lt htR hR)) ∈ (C i).U := by
  classical
  let S : Set I := {t : I | (t : ℝ) ≤ R}
  let φ : S → Z := fun t =>
    onePointToZ (γ t) (hfin t (lt_of_le_of_lt t.property hR))
  have hφcont : Continuous φ := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    have hcoe : ((↑) : Z → OnePoint Z) ∘ φ = fun t : S => γ t := by
      funext t
      exact onePointToZ_coe _ _
    rw [hcoe]
    exact γ.continuous.comp continuous_subtypeVal
  have hUopen : ∀ i, IsOpen (φ ⁻¹' (C i).U) := fun i =>
    (C i).hUopen.preimage hφcont
  have hcoverS : (univ : Set S) ⊆ ⋃ i, φ ⁻¹' (C i).U := by
    intro t _
    have htR : (t : ℝ) ≤ R := t.property
    obtain ⟨i, hi⟩ := hcover t htR
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hScompact : IsCompact S := by
    have hSclosed : IsClosed S := isClosed_le continuous_subtypeVal continuous_const
    exact (isCompact_univ (X := I)).of_isClosed_subset hSclosed (subset_univ S)
  obtain ⟨s, hs⟩ := (isCompact_iff_isCompact_univ.mp hScompact).elim_finite_subcover
    (fun i => φ ⁻¹' (C i).U) hUopen hcoverS
  refine ⟨s, fun t htR => ?_⟩
  have hmem := hs (mem_univ (⟨t, htR⟩ : S))
  simpa [Set.mem_iUnion, φ] using hmem

/-- A finite chart subcover of a compact parameter interval `[a,b]` with `0 ≤ a` and `b < 1`. -/
theorem exists_finite_chart_subcover_of_compact_Icc
    {ι : Type*} (hfin : RayFiniteBeforeEnd γ) {a b : ℝ} (_ha : 0 ≤ a) (hb : b < 1)
    (C : ι → RayHalfStripChart Z p γ)
    (hcover : ∀ t : I, a ≤ (t : ℝ) → ∀ htb : (t : ℝ) ≤ b, ∃ i,
      onePointToZ (γ t) (hfin t (lt_of_le_of_lt htb hb)) ∈ (C i).U) :
    ∃ s : Finset ι, ∀ t : I, a ≤ (t : ℝ) → ∀ htb : (t : ℝ) ≤ b,
      ∃ i ∈ s, onePointToZ (γ t) (hfin t (lt_of_le_of_lt htb hb)) ∈ (C i).U := by
  classical
  let S : Set I := {t : I | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b}
  let φ : S → Z := fun t =>
    onePointToZ (γ t) (hfin t (lt_of_le_of_lt t.property.2 hb))
  have hφcont : Continuous φ := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    have hcoe : ((↑) : Z → OnePoint Z) ∘ φ = fun t : S => γ t := by
      funext t
      exact onePointToZ_coe _ _
    rw [hcoe]
    exact γ.continuous.comp continuous_subtypeVal
  have hUopen : ∀ i, IsOpen (φ ⁻¹' (C i).U) := fun i =>
    (C i).hUopen.preimage hφcont
  have hcoverS : (univ : Set S) ⊆ ⋃ i, φ ⁻¹' (C i).U := by
    intro t _
    obtain ⟨i, hi⟩ := hcover t t.property.1 t.property.2
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hScompact : IsCompact S := by
    have hSclosed : IsClosed S :=
      (isClosed_le continuous_const continuous_subtypeVal).inter
        (isClosed_le continuous_subtypeVal continuous_const)
    exact (isCompact_univ (X := I)).of_isClosed_subset hSclosed (subset_univ S)
  obtain ⟨s, hs⟩ := (isCompact_iff_isCompact_univ.mp hScompact).elim_finite_subcover
    (fun i => φ ⁻¹' (C i).U) hUopen hcoverS
  refine ⟨s, fun t hta htb => ?_⟩
  have hmem := hs (mem_univ (⟨t, hta, htb⟩ : S))
  simpa [Set.mem_iUnion, φ] using hmem

/-- A locally finite half-strip chart atlas covering the finite ray away from its basepoint.

The chart at the basepoint `t = 0` is deliberately excluded: for a ray starting at a boundary
point `p ∈ bd`, an open neighbourhood of `p` in `Z` is a half-disc and cannot be homeomorphic to
an open subset of `ℝ²`; the basepoint is covered by `TameBoundaryRay.base_halfstrip` instead. -/
structure RayChartAtlas (Z : Type*) [TopologicalSpace Z] (bd : Set Z) (p : Z)
    (γ : Path (p : OnePoint Z) ∞) where
  ι : Type*
  hfin : RayFiniteBeforeEnd γ
  chart : ι → RayHalfStripChart Z p γ
  finite_on_compact : ∀ (R : ℝ) (hR : R < 1), ∃ s : Finset ι,
    ∀ t : I, 0 < (t : ℝ) → ∀ htR : (t : ℝ) ≤ R, ∃ i ∈ s,
      onePointToZ (γ t) (hfin t (lt_of_le_of_lt htR hR)) ∈ (chart i).U
  ray_covered : ∀ (t : I), 0 < (t : ℝ) → (ht : (γ t : OnePoint Z) ≠ ∞) →
    ∃ i, onePointToZ (γ t) ht ∈ (chart i).U

/-! ## Weak branch-cut raw data -/

/-- A `SlitSurfaceData` is already enough for the final cut interface: its cut gluing and
boundary coordinate give a `CutPresentation` once the slit surface is normal. -/
def cutPresentationOfSlitSurfaceData {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    (D : SlitSurfaceData Z bd) : CutPresentation Z bd := by
  letI : TopologicalSpace D.Y := D.topology
  exact
    { Y := D.Y
      normal := D.hnormal
      tietze := inferInstance
      cut := D.toCutOpenData
      boundary_eq := rfl }

/-- An `IntervalRaySlitModel` (cut-open presentation, `I`-valued boundary coordinate, simple
proper ray) also gives a `CutPresentation` directly. -/
def cutPresentationOfIntervalRaySlitModel {X : Type*} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (M : IntervalRaySlitModel X Y) [NormalSpace Y]
    {bd : Set X} (hbd : M.cut.boundary = bd) : CutPresentation X bd :=
  { Y := Y
    normal := inferInstance
    tietze := inferInstance
    cut := M.cut
    boundary_eq := hbd }

/-- A `SlitSurfaceData` plus a basepoint, a simple proper ray from the basepoint and the loop
condition is an `IntervalRaySlitModel`. -/
def intervalRaySlitModelOfSlitSurfaceData {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    (D : SlitSurfaceData Z bd) (p : Z) (hp : p ∈ bd)
    (ray : Path (p : OnePoint Z) ∞) (hray : Function.Injective ray)
    (hloop : (D.gamma 0 : Z) = (D.gamma 1 : Z)) :
    @IntervalRaySlitModel Z _ D.Y D.topology := by
  letI : TopologicalSpace D.Y := D.topology
  exact
    { cut := D.toCutOpenData
      p := p
      hp := hp
      ray := ray
      ray_injective := hray
      gamma_loop := hloop }

/-- Weak raw data for a general branch: a slit surface datum (carrying the cut gluing and the
continuous boundary coordinate) together with a simple proper ray based on `bd`. No global product
homeomorphism and no edge-limit condition are required. -/
structure WeakEdgeRayCutRaw (Z : Type*) [TopologicalSpace Z] (bd : Set Z) where
  D : SlitSurfaceData Z bd
  p : Z
  hp : p ∈ bd
  ray : Path (p : OnePoint Z) ∞
  ray_injective : Function.Injective ray
  gamma_loop : (D.gamma 0 : Z) = (D.gamma 1 : Z)

/-- A `WeakEdgeRayCutRaw` directly yields a `CutPresentation`. -/
theorem WeakEdgeRayCutRaw.nonempty_cutPresentation {Z : Type*} [TopologicalSpace Z]
    {bd : Set Z} (W : WeakEdgeRayCutRaw Z bd) : Nonempty (CutPresentation Z bd) :=
  ⟨cutPresentationOfSlitSurfaceData W.D⟩

/-- **Exact input package for route B.** A cut gluing `G`, a boundary loop with a continuous
section (`BoundaryLoopSection`), and a continuous cut-boundary coordinate `theta : C(G.B, I)`
satisfying the three gluing compatibilities. -/
structure SlitSurfaceInputs (Z : Type*) [TopologicalSpace Z] (bd : Set Z) where
  p : Z
  hp : p ∈ bd
  Y : Type
  [topology : TopologicalSpace Y]
  G : CutGluing Z Y
  hnormal : NormalSpace Y
  loop : BoundaryLoopSection Z bd p
  theta : C(G.B, I)
  image_boundary : (G.q : Y → Z) '' (G.B ∩ (G.q : Y → Z) ⁻¹' bd) = bd
  compatible_boundary : ∀ b : G.B, (G.q : Y → Z) b ∈ bd →
    (loop.gamma (theta b) : Z) = (G.q : Y → Z) b
  factorsThrough_q : Function.FactorsThrough
    (fun b : G.B => loop.gamma (theta b)) (fun b : G.B => (G.q : Y → Z) b)

/-- Route-B constructor: the input package is exactly a `SlitSurfaceData`. -/
def slitSurfaceDataOfInputs {Z : Type*} [TopologicalSpace Z] {bd : Set Z}
    (inp : SlitSurfaceInputs Z bd) : SlitSurfaceData Z bd := by
  letI : TopologicalSpace inp.Y := inp.topology
  exact
    { Y := inp.Y
      topology := inp.topology
      G := inp.G
      hnormal := inp.hnormal
      gamma := inp.loop.gamma
      theta := inp.theta
      image_boundary := inp.image_boundary
      compatible_boundary := inp.compatible_boundary
      factorsThrough_q := inp.factorsThrough_q }

theorem slitSurfaceInputs_cutPresentation_nonempty {Z : Type*} [TopologicalSpace Z]
    {bd : Set Z} (inp : SlitSurfaceInputs Z bd) : Nonempty (CutPresentation Z bd) :=
  ⟨cutPresentationOfSlitSurfaceData (slitSurfaceDataOfInputs inp)⟩


end

end TauCeti

end
