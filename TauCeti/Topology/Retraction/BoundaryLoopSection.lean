/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutPresentationAssembly
public import TauCeti.Topology.Retraction.EdgeLimitContinuity

/-!
# `BoundaryLoopSection`: loop + continuous section interface for the cut construction

This file provides a weaker boundary interface than `SimpleBoundaryLoop` for the cut
construction, so that a future construction from a smooth collar/flow can supply a continuous
section without proving injectivity or the compact connected 1-manifold = circle classification.
The structure is called `BoundaryLoopSection` to distinguish it from the existing
`TauCeti.BoundaryCoordinateData` of `SlitTopology` (which is the boundary-coordinate layer of a
`CutGluing`, with a different signature).

## Main definitions and results

* `TauCeti.BoundaryLoopSection X bd p`: a boundary loop `gamma : C(I, bd)` based at `p`
  together with a continuous right inverse `theta : C(bd \ {p}, I)` (`gamma (theta b) = b`).
  No injectivity or surjectivity is required; surjectivity follows from `theta_spec`.
* `TauCeti.BoundaryLoopWithBasepoint.toBoundaryLoopSection` and
  `TauCeti.SimpleBoundaryLoop.toBoundaryLoopSection`: conversions from the existing loop
  interfaces, using `boundaryTheta`.
* `TauCeti.EdgeThetaLimitsAt hN hp theta`: the two raw edge limits for an arbitrary boundary
  section `theta`. `TauCeti.edgeThetaLimitsAt_boundaryTheta_iff` identifies it with
  `EdgeLimitMatch hN L` for `theta = boundaryTheta L`.
* `TauCeti.EdgeRayCutRawData`: the `EdgeRayCutRaw` analogue with `BoundaryLoopSection` in place
  of `SimpleBoundaryLoop`; `TauCeti.EdgeRayCutRaw.toRawData` converts the current raw data to it.
* `TauCeti.BoundaryLoopSection.toSimpleBoundaryLoop`: a `BoundaryLoopSection` whose loop is
  injective on `[0,1)` gives a `SimpleBoundaryLoop`; this is the only missing field for a full
  equivalence.

## Relation to the existing cut code

The cut construction uses injectivity of the boundary loop only in `exists_boundaryTheta`
(`CutSlitCore`) and in the `SimpleBoundaryLoop` packaging; `CutSlitGluing`, `GeneralCutSpace` and
`EdgeLimitContinuity` use only `gamma`, `gamma_zero`, `gamma_one_eq_base`, `boundaryTheta` and
`boundaryTheta_spec`. Thus replacing `SimpleBoundaryLoop` by `BoundaryLoopSection` in future
smooth-collar constructions is mechanical.
-/

public section

noncomputable section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

/-- A boundary loop together with a continuous section on the boundary minus its basepoint.
No injectivity is required; surjectivity follows from `theta_spec` and `gamma_zero`. -/
structure BoundaryLoopSection (X : Type*) [TopologicalSpace X] (bd : Set X) (p : X) where
  /-- The basepoint lies on the boundary. -/
  hp : p ∈ bd
  /-- The boundary loop. -/
  gamma : C(I, bd)
  /-- The loop starts at the basepoint. -/
  gamma_zero : (gamma 0 : X) = p
  /-- The loop ends at the basepoint. -/
  gamma_one : (gamma 1 : X) = p
  /-- Continuous section of the loop away from the basepoint. -/
  theta : C(↥{b : bd | b ≠ ⟨p, hp⟩}, I)
  /-- The section is a right inverse of the loop. -/
  theta_spec : ∀ b, (gamma (theta b) : bd) = b

namespace BoundaryLoopSection

variable {X : Type*} [TopologicalSpace X] {bd : Set X} {p : X}

/-- The loop is closed: both endpoints equal the basepoint. -/
theorem gamma_zero_eq_one (D : BoundaryLoopSection X bd p) :
    (D.gamma 0 : X) = (D.gamma 1 : X) :=
  D.gamma_zero.trans D.gamma_one.symm

/-- The endpoint `1` of the loop is the basepoint. -/
theorem gamma_one_eq_base (D : BoundaryLoopSection X bd p) : (D.gamma 1 : X) = p :=
  D.gamma_one

/-- The loop is surjective onto the boundary; the basepoint is attained at `0` and every other
point via the section `theta`. -/
theorem surjective (D : BoundaryLoopSection X bd p) : Function.Surjective D.gamma := by
  intro b
  by_cases hb : b = ⟨p, D.hp⟩
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    simpa [hb] using D.gamma_zero
  · refine ⟨D.theta ⟨b, hb⟩, ?_⟩
    exact D.theta_spec ⟨b, hb⟩

end BoundaryLoopSection

/-- `BoundaryLoopWithBasepoint` → `BoundaryLoopSection` (uses `boundaryTheta`). -/
noncomputable def BoundaryLoopWithBasepoint.toBoundaryLoopSection
    {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X} {p : X}
    (L : BoundaryLoopWithBasepoint X bd p) : BoundaryLoopSection X bd p where
  hp := L.hp
  gamma := L.P.gamma
  gamma_zero := L.gamma_zero
  gamma_one := gamma_one_eq_base L
  theta := boundaryTheta L
  theta_spec := boundaryTheta_spec L

/-- `SimpleBoundaryLoop` based at `p` → `BoundaryLoopSection`. -/
noncomputable def SimpleBoundaryLoop.toBoundaryLoopSection
    {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X} {p : X}
    (S : SimpleBoundaryLoop X bd) (hbase : (S.P.gamma 0 : X) = p) :
    BoundaryLoopSection X bd p :=
  (⟨hbase ▸ (S.P.gamma 0).property, S.P, hbase, S.injective_Iio⟩ :
    BoundaryLoopWithBasepoint X bd p).toBoundaryLoopSection

/-! ## Edge limits for an arbitrary boundary section -/

/-- The `Np`-edge point is not the basepoint, as a subtype of `bd`. -/
theorem edgePointNp_ne_base {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) (hp : p ∈ bd)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (⟨edgePointNp hN s hs0.le hs1, edgePointNp_mem_bd hN s hs0.le hs1⟩ : bd) ≠ ⟨p, hp⟩ := by
  intro h
  exact edgePointNp_ne_p hN s hs0 hs1 (congrArg Subtype.val h)

/-- The `Nm`-edge point is not the basepoint, as a subtype of `bd`. -/
theorem edgePointNm_ne_base {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) (hp : p ∈ bd)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (⟨edgePointNm hN r hr0.le hr1, edgePointNm_mem_bd hN r hr0.le hr1⟩ : bd) ≠ ⟨p, hp⟩ := by
  intro h
  exact edgePointNm_ne_p hN r hr0 hr1 (congrArg Subtype.val h)

/-- The two raw edge limits at `p`, expressed for an arbitrary boundary section `theta`. -/
structure EdgeThetaLimitsAt {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (hp : p ∈ bd)
    (theta : C(↥{b : bd | b ≠ ⟨p, hp⟩}, I)) : Prop where
  /-- The `Np`-edge coordinate tends to `0` as the edge parameter tends to `0`. -/
  hNp : Tendsto (fun s : ℝ =>
      if hs : 0 < s ∧ s ≤ 1 then
        theta ⟨⟨edgePointNp hN s hs.1.le hs.2, edgePointNp_mem_bd hN s hs.1.le hs.2⟩,
          edgePointNp_ne_base hN hp s hs.1 hs.2⟩
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 (0 : I))
  /-- The `Nm`-edge coordinate tends to `1` as the edge parameter tends to `0`. -/
  hNm : Tendsto (fun r : ℝ =>
      if hr : 0 < r ∧ r ≤ 1 then
        theta ⟨⟨edgePointNm hN r hr.1.le hr.2, edgePointNm_mem_bd hN r hr.1.le hr.2⟩,
          edgePointNm_ne_base hN hp r hr.1 hr.2⟩
      else 1) (𝓝[>] (0 : ℝ)) (𝓝 (1 : I))

/-- `EdgeLimitMatch hN L` is exactly the edge-limit condition for `boundaryTheta L`. -/
theorem edgeThetaLimitsAt_boundaryTheta_iff {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) :
    EdgeLimitMatch hN L ↔ EdgeThetaLimitsAt hN L.hp (boundaryTheta L) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hfun : (fun s : ℝ =>
          if hs : 0 < s ∧ s ≤ 1 then
            boundaryTheta L ⟨⟨edgePointNp hN s hs.1.le hs.2,
              edgePointNp_mem_bd hN s hs.1.le hs.2⟩, edgePointNp_ne_base hN L.hp s hs.1 hs.2⟩
          else 0) = edgeThetaNpFun hN L := by
        funext s
        unfold edgeThetaNpFun edgeThetaNp
        by_cases hs : 0 < s ∧ s ≤ 1 <;> simp [hs]
      rw [hfun]
      exact h.hNp
    · have hfun : (fun r : ℝ =>
          if hr : 0 < r ∧ r ≤ 1 then
            boundaryTheta L ⟨⟨edgePointNm hN r hr.1.le hr.2,
              edgePointNm_mem_bd hN r hr.1.le hr.2⟩, edgePointNm_ne_base hN L.hp r hr.1 hr.2⟩
          else 1) = edgeThetaNmFun hN L := by
        funext r
        unfold edgeThetaNmFun edgeThetaNm
        by_cases hr : 0 < r ∧ r ≤ 1 <;> simp [hr]
      rw [hfun]
      exact h.hNm
  · rintro ⟨hP, hM⟩
    refine ⟨?_, ?_⟩
    · have hfun : edgeThetaNpFun hN L = (fun s : ℝ =>
          if hs : 0 < s ∧ s ≤ 1 then
            boundaryTheta L ⟨⟨edgePointNp hN s hs.1.le hs.2,
              edgePointNp_mem_bd hN s hs.1.le hs.2⟩, edgePointNp_ne_base hN L.hp s hs.1 hs.2⟩
          else 0) := by
        funext s
        unfold edgeThetaNpFun edgeThetaNp
        by_cases hs : 0 < s ∧ s ≤ 1 <;> simp [hs]
      rw [hfun]
      exact hP
    · have hfun : edgeThetaNmFun hN L = (fun r : ℝ =>
          if hr : 0 < r ∧ r ≤ 1 then
            boundaryTheta L ⟨⟨edgePointNm hN r hr.1.le hr.2,
              edgePointNm_mem_bd hN r hr.1.le hr.2⟩, edgePointNm_ne_base hN L.hp r hr.1 hr.2⟩
          else 1) := by
        funext r
        unfold edgeThetaNmFun edgeThetaNm
        by_cases hr : 0 < r ∧ r ≤ 1 <;> simp [hr]
      rw [hfun]
      exact hM

/-! ## Raw structure with `BoundaryLoopSection` -/

/-- Analogue of the 4-field `EdgeRayCutRaw` with a `BoundaryLoopSection` in place of
`SimpleBoundaryLoop`: fields `D`, `γ` based at `D.p`, `hN`, `hEdge` (and `p`/`hp` are fields of
`D`, recorded explicitly for the `Path` basepoint). -/
structure EdgeRayCutRawData (Z : Type) [TopologicalSpace Z] (bd : Set Z) where
  /-- The basepoint of the ray and of the boundary loop. -/
  p : Z
  /-- Boundary coordinate data (loop + continuous section). -/
  D : BoundaryLoopSection Z bd p
  /-- The proper ray in `OnePoint Z`, based at `p`. -/
  γ : Path (p : OnePoint Z) OnePoint.infty
  /-- A product neighbourhood of the ray. -/
  hN : RayProductNeighborhood Z bd γ
  /-- Edge limits for the section `D.theta`. -/
  hEdge : EdgeThetaLimitsAt hN D.hp D.theta

/-- Convert the current 4-field `EdgeRayCutRaw` to the `BoundaryLoopSection` raw structure. -/
noncomputable def EdgeRayCutRaw.toRawData {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} (D : EdgeRayCutRaw Z bd) : EdgeRayCutRawData Z bd where
  p := (D.S.P.gamma 0 : Z)
  D := (simpleBoundaryLoopToLoop D.S rfl).toBoundaryLoopSection
  γ := D.γ
  hN := D.hN
  hEdge := (edgeThetaLimitsAt_boundaryTheta_iff D.hN (simpleBoundaryLoopToLoop D.S rfl)).mp
    D.hEdge

/-- If the loop `gamma` of a `BoundaryLoopSection` is injective on `[0,1)`, it is a
`SimpleBoundaryLoop`; consequently `EdgeRayCutRawData` can be converted back to `EdgeRayCutRaw`
(with the basepoint transported along `gamma_zero`). This is the only missing field for a full
equivalence. -/
theorem BoundaryLoopSection.toSimpleBoundaryLoop {X : Type*} [TopologicalSpace X]
    {bd : Set X} {p : X} (D : BoundaryLoopSection X bd p)
    (hinj : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → D.gamma s = D.gamma t → s = t) :
    ∃ S : SimpleBoundaryLoop X bd, (S.P.gamma 0 : X) = p := by
  let P : BoundaryParametrization X bd :=
    { gamma := D.gamma
      gamma_zero_eq_one := D.gamma_zero_eq_one
      surjective := D.surjective }
  exact ⟨⟨P, hinj⟩, D.gamma_zero⟩

end TauCeti

end

end
