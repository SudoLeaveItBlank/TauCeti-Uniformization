/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutPresentationAssembly
public import TauCeti.Topology.Retraction.CutSlitNormality

/-!
# From edge limits to source continuity of the cut-boundary coordinate

This file closes the gap between the raw edge-limit interface `EdgeLimitMatch` and the
source-level continuity hypothesis `hEdgeMatch` of `GeneralCutSpace`:

* `TauCeti.mem_Bsrc_inl_iff` / `mem_Bsrc_inr_inl_iff` / `mem_Bsrc_inr_inr_iff` identify membership
  in `Bsrc = slitMk⁻¹(B)` on the three source pieces `O`, `Np`, `Nm`.
* `TauCeti.npCoordIcc` / `nmCoordIcc` are the interval coordinates `[0,1]` of the `Np`/`Nm`
  boundary edges; `thetaSrc_inr_inl_eq_edgeThetaNpInterval` and
  `thetaSrc_inr_inr_eq_edgeThetaNmInterval` identify `thetaSrc` on the edge points with
  `edgeThetaNpInterval` / `edgeThetaNmInterval`.
* `TauCeti.continuous_thetaSrc_of_edgeLimitMatch` combines these identities over the closed cover
  `Bsrc = BO ∪ BNp ∪ BNm` using the continuity of `boundaryTheta` and the edge limit functions, and
  derives the source-level continuity `hEdgeMatch`.
* `TauCeti.cutPresentation_of_rayNeighborhood_of_edgeLimit` is the `CutPresentation` theorem with
  the bare `EdgeLimitMatch` hypothesis; `TauCeti.RayCutData.ofEdgeLimitMatch`,
  `TauCeti.RayCutRaw.ofEdgeLimitMatch` and `TauCeti.EdgeRayCutRaw` package the same data for the
  L5 assembly and the conditional uniformization theorem.

All geometric hypotheses (`hbd`, `hN`, the boundary loop `L` with basepoint `p`, and the edge
limits `EdgeLimitMatch`) remain explicit; injectivity of the ray is derived from `hN`
(`hray_injective`), closedness of `bd` from `isClosed_frontier` on closed branches, and normality
of the slit surface from `[NormalSpace Z]` by `normalSpace_slitY_of_normal`. The old
source-continuity interface `cutPresentation_of_rayNeighborhood_of_edgeMatch` is retained
unchanged.
-/

public section

noncomputable section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

section Coords

variable {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
  {γ : Path (p : OnePoint Z) ∞}


/-! ## 1. Membership of the source pieces in `Bsrc` -/

private theorem mem_Bsrc_inl_iff (hN : RayProductNeighborhood Z bd γ)
    (o : ↥(closedSlitCoverOfRayNeighborhood hN).O) :
    (Sum.inl o : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∈
        slitBoundarySource hN ↔ (o : Z) ∈ bd := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  change (Sum.inl o : SlitSource c) ∈ (slitMk c) ⁻¹' (slitBoundarySet c bd R R) ↔ (o : Z) ∈ bd
  rw [Set.mem_preimage, slitBoundarySet, Set.mem_union]
  constructor
  · rintro (hq | ⟨s, hs, hEq⟩)
    · simpa [slitQ_slitMk, slitFold] using hq
    · have hrel : Relation.EqvGen (SlitGen c) s (Sum.inl o) := Quotient.exact hEq
      rcases (eqvGen_iff c.hPpPm_disj).mp hrel with hEq' | hg
      · subst hEq'
        rcases hs with hP | hM
        · exact (not_mem_slitBankSourceP_inl c R o hP).elim
        · exact (not_mem_slitBankSourceM_inl c R o hM).elim
      · cases hg with
        | Np_O _ n h hp =>
            have hnR : (n : Z) ∈ R := by
              rcases hs with hP | hM
              · exact (mem_slitBankSourceP_iff c R).mp hP
              · exact (not_mem_slitBankSourceM_inr_inl c R n hM).elim
            exact (ray_p_not_mem_bank_of_mem_Pp hN (by rw [h]; exact hnR) hp).elim
        | Nm_O _ n h hp =>
            have hnR : (n : Z) ∈ R := by
              rcases hs with hP | hM
              · exact (not_mem_slitBankSourceP_inr_inr c R n hP).elim
              · exact (mem_slitBankSourceM_iff c R).mp hM
            exact (ray_p_not_mem_bank_of_mem_Pm hN (by rw [h]; exact hnR) hp).elim
  · intro h
    exact Or.inl (by simpa [slitQ_slitMk, slitFold] using h)

private theorem mem_Bsrc_inr_inl_iff (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np) :
    (Sum.inr (Sum.inl n) : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∈
        slitBoundarySource hN ↔
      (n : Z) ∈ bd ∨ (n : Z) ∈ rayZeroSection hN := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  change (Sum.inr (Sum.inl n) : SlitSource c) ∈
      (slitMk c) ⁻¹' (slitBoundarySet c bd R R) ↔ (n : Z) ∈ bd ∨ (n : Z) ∈ R
  rw [Set.mem_preimage, slitBoundarySet, Set.mem_union]
  constructor
  · rintro (hq | ⟨s, hs, hEq⟩)
    · exact Or.inl (by simpa [slitQ_slitMk, slitFold] using hq)
    · have hrel : Relation.EqvGen (SlitGen c) s (Sum.inr (Sum.inl n)) := Quotient.exact hEq
      rcases (eqvGen_iff c.hPpPm_disj).mp hrel with hEq' | hg
      · subst hEq'
        rcases hs with hP | hM
        · exact Or.inr ((mem_slitBankSourceP_iff c R).mp hP)
        · exact (not_mem_slitBankSourceM_inr_inl c R n hM).elim
      · cases hg with
        | O_Np o _ _ _ =>
            rcases hs with hP | hM
            · exact (not_mem_slitBankSourceP_inl c R o hP).elim
            · exact (not_mem_slitBankSourceM_inl c R o hM).elim
  · rintro (hbd | hnR)
    · exact Or.inl (by simpa [slitQ_slitMk, slitFold] using hbd)
    · exact Or.inr ⟨Sum.inr (Sum.inl n), Or.inl ⟨n, hnR, rfl⟩, rfl⟩

private theorem mem_Bsrc_inr_inr_iff (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) :
    (Sum.inr (Sum.inr n) : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∈
        slitBoundarySource hN ↔
      (n : Z) ∈ bd ∨ (n : Z) ∈ rayZeroSection hN := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  change (Sum.inr (Sum.inr n) : SlitSource c) ∈
      (slitMk c) ⁻¹' (slitBoundarySet c bd R R) ↔ (n : Z) ∈ bd ∨ (n : Z) ∈ R
  rw [Set.mem_preimage, slitBoundarySet, Set.mem_union]
  constructor
  · rintro (hq | ⟨s, hs, hEq⟩)
    · exact Or.inl (by simpa [slitQ_slitMk, slitFold] using hq)
    · have hrel : Relation.EqvGen (SlitGen c) s (Sum.inr (Sum.inr n)) := Quotient.exact hEq
      rcases (eqvGen_iff c.hPpPm_disj).mp hrel with hEq' | hg
      · subst hEq'
        rcases hs with hP | hM
        · exact (not_mem_slitBankSourceP_inr_inr c R n hP).elim
        · exact Or.inr ((mem_slitBankSourceM_iff c R).mp hM)
      · cases hg with
        | O_Nm o _ _ _ =>
            rcases hs with hP | hM
            · exact (not_mem_slitBankSourceP_inl c R o hP).elim
            · exact (not_mem_slitBankSourceM_inl c R o hM).elim
  · rintro (hbd | hnR)
    · exact Or.inl (by simpa [slitQ_slitMk, slitFold] using hbd)
    · exact Or.inr ⟨Sum.inr (Sum.inr n), Or.inr ⟨n, hnR, rfl⟩, rfl⟩

/-! ## 2. Coordinates of the `Np`/`Nm` edges -/

private theorem npN (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np) : (n : Z) ∈ hN.N :=
  ((mem_Np_iff (z := (n : Z)) hN).mp n.property).choose

private theorem npN_spec (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np) :
    0 ≤ ((hN.e ⟨(n : Z), npN hN n⟩).2 : ℝ) :=
  ((mem_Np_iff (z := (n : Z)) hN).mp n.property).choose_spec

private def npCoord (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np) : ℝ :=
  ((hN.e ⟨(n : Z), npN hN n⟩).2 : ℝ)

private theorem npCoord_le_one (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np) : npCoord hN n ≤ 1 :=
  (hN.e ⟨(n : Z), npN hN n⟩).2.property.2

private def npCoordIcc (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np) : ↥(Icc (0 : ℝ) 1) :=
  ⟨npCoord hN n, npN_spec hN n, npCoord_le_one hN n⟩

private theorem nmN (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) : (n : Z) ∈ hN.N :=
  ((mem_Nm_iff (z := (n : Z)) hN).mp n.property).choose

private theorem nmN_spec (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) :
    ((hN.e ⟨(n : Z), nmN hN n⟩).2 : ℝ) ≤ 0 :=
  ((mem_Nm_iff (z := (n : Z)) hN).mp n.property).choose_spec

private def nmCoord (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) : ℝ :=
  -((hN.e ⟨(n : Z), nmN hN n⟩).2 : ℝ)

private theorem nmCoord_nonneg (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) : 0 ≤ nmCoord hN n := by
  unfold nmCoord
  linarith [nmN_spec hN n]

private theorem nmCoord_le_one (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) : nmCoord hN n ≤ 1 := by
  unfold nmCoord
  have h := (hN.e ⟨(n : Z), nmN hN n⟩).2.property.1
  linarith

private def nmCoordIcc (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) : ↥(Icc (0 : ℝ) 1) :=
  ⟨nmCoord hN n, nmCoord_nonneg hN n, nmCoord_le_one hN n⟩

private theorem npCoord_zero_of_mem_R (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np)
    (hnR : (n : Z) ∈ rayZeroSection hN) : npCoord hN n = 0 := by
  unfold npCoord
  rcases hnR with ⟨hzN, hs0⟩
  have hsub : (⟨(n : Z), npN hN n⟩ : ↥hN.N) = ⟨(n : Z), hzN⟩ := Subtype.ext rfl
  simpa [hsub] using hs0

private theorem nmCoord_zero_of_mem_R (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm)
    (hnR : (n : Z) ∈ rayZeroSection hN) : nmCoord hN n = 0 := by
  unfold nmCoord
  rcases hnR with ⟨hzN, hs0⟩
  have hsub : (⟨(n : Z), nmN hN n⟩ : ↥hN.N) = ⟨(n : Z), hzN⟩ := Subtype.ext rfl
  simpa [hsub] using hs0

private theorem np_eq_edgePointNp_of_coord (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np)
    (hbdn : (n : Z) ∈ bd)
    (hs0 : 0 < npCoord hN n) :
    (n : Z) = edgePointNp hN (npCoord hN n) hs0.le (npCoord_le_one hN n) := by
  let s := npCoord hN n
  have hs0' : 0 < s := hs0
  have hs1 : s ≤ 1 := npCoord_le_one hN n
  have hcoord0 : ((hN.e ⟨(n : Z), npN hN n⟩).1 : ℝ) = 0 :=
    hN.hbd_iff_edge (n : Z) (npN hN n) hbdn
  have hcoord2 : ((hN.e ⟨(n : Z), npN hN n⟩).2 : ℝ) = s := rfl
  have htarget : hN.e ⟨(n : Z), npN hN n⟩ = slitEdgeTarget s hs0'.le hs1 := by
    apply Prod.ext
    · apply Subtype.ext
      simpa [slitEdgeTarget] using hcoord0
    · apply Subtype.ext
      simpa [slitEdgeTarget] using hcoord2
  have hedge : hN.e ⟨edgePointNp hN s hs0'.le hs1,
      (hN.e.symm (slitEdgeTarget s hs0'.le hs1)).property⟩ = slitEdgeTarget s hs0'.le hs1 :=
    e_edgePointNp hN s hs0'.le hs1
  exact congrArg Subtype.val (hN.e.injective (htarget.trans hedge.symm))

private theorem nm_eq_edgePointNm_of_coord (hN : RayProductNeighborhood Z bd γ)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm)
    (hbdn : (n : Z) ∈ bd)
    (hr0 : 0 < nmCoord hN n) :
    (n : Z) = edgePointNm hN (nmCoord hN n) hr0.le (nmCoord_le_one hN n) := by
  let r := nmCoord hN n
  have hr0' : 0 < r := hr0
  have hr1 : r ≤ 1 := nmCoord_le_one hN n
  have hcoord0 : ((hN.e ⟨(n : Z), nmN hN n⟩).1 : ℝ) = 0 :=
    hN.hbd_iff_edge (n : Z) (nmN hN n) hbdn
  have hcoord2 : ((hN.e ⟨(n : Z), nmN hN n⟩).2 : ℝ) = -r := by
    dsimp only [r, nmCoord]
    ring
  have htarget : hN.e ⟨(n : Z), nmN hN n⟩ = slitEdgeTargetNeg r hr0'.le hr1 := by
    apply Prod.ext
    · apply Subtype.ext
      simpa [slitEdgeTargetNeg] using hcoord0
    · apply Subtype.ext
      simpa [slitEdgeTargetNeg] using hcoord2
  have hedge : hN.e ⟨edgePointNm hN r hr0'.le hr1,
      (hN.e.symm (slitEdgeTargetNeg r hr0'.le hr1)).property⟩ =
      slitEdgeTargetNeg r hr0'.le hr1 :=
    e_edgePointNm hN r hr0'.le hr1
  exact congrArg Subtype.val (hN.e.injective (htarget.trans hedge.symm))

end Coords

section Helpers

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
  {γ : Path (p : OnePoint Z) ∞}

/-! ## 3. Pointwise `thetaSrc` formulas on the `Np`/`Nm` boundary pieces -/

private theorem thetaSrc_inr_inl_eq_edgeThetaNpInterval
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np) (hbdn : (n : Z) ∈ bd) :
    thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L
        (Sum.inr (Sum.inl n)) =
      edgeThetaNpInterval hN L (npCoordIcc hN n) := by
  classical
  by_cases hR : (n : Z) ∈ rayZeroSection hN
  · have hbank : (Sum.inr (Sum.inl n) : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∈
        slitBankSourceP (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN) :=
      (mem_slitBankSourceP_iff _ _).mpr hR
    rw [thetaSrc_of_mem_bankSourceP L hbank]
    have hzero : npCoordIcc hN n = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
      apply Subtype.ext
      simp [npCoordIcc, npCoord_zero_of_mem_R hN n hR]
    rw [hzero]
    simp [edgeThetaNpInterval]
  · have hnp : (n : Z) ≠ p := by
      intro h
      apply hR
      rw [h]
      exact p_mem_rayZeroSection hN
    have hS : thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L
        (Sum.inr (Sum.inl n)) =
        boundaryTheta L ⟨⟨(n : Z), hbdn⟩, by
          intro h
          exact hnp (congrArg Subtype.val h)⟩ :=
      thetaSrc_inr_inl_of_mem_bd_of_notMem_R hN L n hbdn hR
    rw [hS]
    have hs0 : 0 < npCoord hN n := by
      rcases lt_or_eq_of_le (npN_spec hN n) with hlt | heq
      · exact hlt
      · exfalso
        apply hR
        exact ⟨npN hN n, heq.symm⟩
    have hcoord_eq := np_eq_edgePointNp_of_coord hN n hbdn hs0
    have hInt : edgeThetaNpInterval hN L (npCoordIcc hN n) =
        edgeThetaNp hN L (npCoord hN n) hs0 (npCoord_le_one hN n) := by
      simp [edgeThetaNpInterval, npCoordIcc, hs0]
    rw [hInt]
    unfold edgeThetaNp
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact hcoord_eq

private theorem thetaSrc_inr_inr_eq_edgeThetaNmInterval
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) (hbdn : (n : Z) ∈ bd) :
    thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L
        (Sum.inr (Sum.inr n)) =
      edgeThetaNmInterval hN L (nmCoordIcc hN n) := by
  classical
  by_cases hR : (n : Z) ∈ rayZeroSection hN
  · have hbank : (Sum.inr (Sum.inr n) : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∈
        slitBankSourceM (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN) :=
      (mem_slitBankSourceM_iff _ _).mpr hR
    rw [thetaSrc_of_mem_bankSourceM L hbank]
    have hzero : nmCoordIcc hN n = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
      apply Subtype.ext
      simp [nmCoordIcc, nmCoord_zero_of_mem_R hN n hR]
    rw [hzero]
    simp [edgeThetaNmInterval]
  · have hnp : (n : Z) ≠ p := by
      intro h
      apply hR
      rw [h]
      exact p_mem_rayZeroSection hN
    have hS : thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L
        (Sum.inr (Sum.inr n)) =
        boundaryTheta L ⟨⟨(n : Z), hbdn⟩, by
          intro h
          exact hnp (congrArg Subtype.val h)⟩ :=
      thetaSrc_inr_inr_of_mem_bd_of_notMem_R hN L n hbdn hR
    rw [hS]
    have hr0 : 0 < nmCoord hN n := by
      have hle : ((hN.e ⟨(n : Z), nmN hN n⟩).2 : ℝ) ≤ 0 := nmN_spec hN n
      have hne : ((hN.e ⟨(n : Z), nmN hN n⟩).2 : ℝ) ≠ 0 := by
        intro h
        apply hR
        exact ⟨nmN hN n, h⟩
      have hlt : ((hN.e ⟨(n : Z), nmN hN n⟩).2 : ℝ) < 0 := lt_of_le_of_ne hle hne
      unfold nmCoord
      linarith
    have hcoord_eq := nm_eq_edgePointNm_of_coord hN n hbdn hr0
    have hInt : edgeThetaNmInterval hN L (nmCoordIcc hN n) =
        edgeThetaNm hN L (nmCoord hN n) hr0 (nmCoord_le_one hN n) := by
      simp [edgeThetaNmInterval, nmCoordIcc, hr0]
    rw [hInt]
    unfold edgeThetaNm
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact hcoord_eq

private theorem edgeThetaNpInterval_zero_eq (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) :
    edgeThetaNpInterval hN L (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1)) = 0 := by
  unfold edgeThetaNpInterval
  simp

private theorem edgeThetaNmInterval_zero_eq (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) :
    edgeThetaNmInterval hN L (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1)) = 1 := by
  unfold edgeThetaNmInterval
  simp

/-! ## 4. Continuity on the closed pieces and assembly -/

private theorem continuous_thetaSrc_on_BO
    (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) :
    ContinuousOn (thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L)
      ((fun o : ↥(closedSlitCoverOfRayNeighborhood hN).O =>
        (Sum.inl o : SlitSource (closedSlitCoverOfRayNeighborhood hN))) ''
        {o | (o : Z) ∈ bd}) := by
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  let O_bd : Set ↥c.O := {o | (o : Z) ∈ bd}
  let BO : Set (SlitSource c) := (fun o : ↥c.O => (Sum.inl o : SlitSource c)) '' O_bd
  have hEmbO : IsClosedEmbedding (fun o : ↥c.O => (Sum.inl o : SlitSource c)) :=
    IsClosedEmbedding.inl
  change ContinuousOn (thetaSrc (c := c) (R := R) L) BO
  let gO : ↥O_bd → I := fun o =>
    boundaryTheta L ⟨⟨(o : Z), o.property⟩, by
      intro h
      exact not_mem_O_of_ne_p hN (congrArg Subtype.val h)⟩
  have hgO : Continuous gO := by
    apply (boundaryTheta L).continuous.comp
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.comp continuous_subtypeVal
  have hBO : ContinuousOn (thetaSrc (c := c) (R := R) L) BO := by
    have hfun : O_bd.domRestrict (thetaSrc (c := c) (R := R) L ∘
        fun o : ↥c.O => (Sum.inl o : SlitSource c)) = gO := by
      funext o
      rw [Set.domRestrict_def]
      exact thetaSrc_inl_of_mem_bd hN L o.val o.property
    rw [show BO = (fun o : ↥c.O => (Sum.inl o : SlitSource c)) '' O_bd from rfl,
      hEmbO.isEmbedding.isInducing.continuousOn_image_iff,
      continuousOn_iff_continuous_domRestrict, hfun]
    exact hgO
  exact hBO

private theorem continuous_thetaSrc_on_BNp
    (hN : RayProductNeighborhood Z bd γ) (hbd : IsClosed bd)
    (L : BoundaryLoopWithBasepoint Z bd p) (hEdge : EdgeLimitMatch hN L) :
    ContinuousOn (thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L)
      ((fun n : ↥(closedSlitCoverOfRayNeighborhood hN).Np =>
        (Sum.inr (Sum.inl n) : SlitSource (closedSlitCoverOfRayNeighborhood hN))) ''
        {n | (n : Z) ∈ bd ∨ (n : Z) ∈ rayZeroSection hN}) := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  let Np_bdR : Set ↥c.Np := {n | (n : Z) ∈ bd ∨ (n : Z) ∈ R}
  let BNp : Set (SlitSource c) :=
    (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) '' Np_bdR
  have hEmbNp : IsClosedEmbedding
      (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) :=
    IsClosedEmbedding.inr.comp IsClosedEmbedding.inl
  change ContinuousOn (thetaSrc (c := c) (R := R) L) BNp
  -- Np piece.
  let gNp : ↥Np_bdR → I := fun n =>
    if hR : ((n : ↥c.Np) : Z) ∈ R then 0
    else boundaryTheta L ⟨⟨((n : ↥c.Np) : Z), n.property.resolve_right hR⟩, by
      intro h
      apply hR
      have hz : ((n : ↥c.Np) : Z) = p := congrArg Subtype.val h
      rw [hz]
      exact p_mem_rayZeroSection hN⟩
  have hgNp : Continuous gNp := by
    let E0 : Set ↥Np_bdR := {n | ((n : ↥c.Np) : Z) ∈ bd}
    let S0 : Set ↥Np_bdR := {n | ((n : ↥c.Np) : Z) ∈ R}
    have hcontE0 : Continuous (fun n : ↥Np_bdR => ((n : ↥c.Np) : Z)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have hE0_closed : IsClosed E0 := hbd.preimage hcontE0
    have hS0_closed : IsClosed S0 := (rayZeroSection_closed hN).preimage hcontE0
    have hE0 : ContinuousOn gNp E0 := by
      rw [continuousOn_iff_continuous_domRestrict]
      let sMap : ↥E0 → ↥(Icc (0 : ℝ) 1) := fun n => npCoordIcc hN (n.val : ↥c.Np)
      have hsMap : Continuous sMap := by
        have hnpCoord_cont : Continuous (fun n : ↥c.Np => npCoord hN n) := by
          unfold npCoord
          have h1 : Continuous (fun n : ↥c.Np => (⟨(n : Z), npN hN n⟩ : ↥hN.N)) :=
            continuous_subtypeVal.subtype_mk (fun n => npN hN n)
          exact continuous_subtypeVal.comp
            (continuous_snd.comp (hN.e.continuous.comp h1))
        have hcontE : Continuous (fun n : ↥E0 => (n.val : ↥c.Np)) :=
          continuous_subtypeVal.comp continuous_subtypeVal
        have hbase : Continuous (fun n : ↥E0 => npCoord hN (n.val : ↥c.Np)) :=
          hnpCoord_cont.comp hcontE
        exact hbase.subtype_mk (fun n => ⟨npN_spec hN (n.val : ↥c.Np),
          npCoord_le_one hN (n.val : ↥c.Np)⟩)
      have hcomp : Continuous (fun n : ↥E0 => edgeThetaNpInterval hN L (sMap n)) :=
        (continuous_edgeThetaNpInterval hN L hEdge).comp hsMap
      have hdom : E0.domRestrict gNp = fun n : ↥E0 => edgeThetaNpInterval hN L (sMap n) := by
        funext n
        rw [Set.domRestrict_def]
        change gNp n = edgeThetaNpInterval hN L (sMap n)
        dsimp only [sMap]
        by_cases hR : (n : Z) ∈ R
        · have hzero : npCoordIcc hN (n.val : ↥c.Np) = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
            apply Subtype.ext
            simp [npCoordIcc, npCoord_zero_of_mem_R hN (n.val : ↥c.Np) hR]
          rw [hzero]
          simp only [gNp]
          rw [dite_eq_left hR]
          exact (edgeThetaNpInterval_zero_eq hN L).symm
        · have hR' : (n : Z) ∉ R := hR
          have hbdn : (n : Z) ∈ bd := n.property
          have hS := thetaSrc_inr_inl_eq_edgeThetaNpInterval hN L (n.val : ↥c.Np) hbdn
          rw [← hS]
          simp only [gNp]
          rw [dite_eq_right hR']
          exact (thetaSrc_inr_inl_of_mem_bd_of_notMem_R hN L (n.val : ↥c.Np) hbdn hR).symm
      rw [hdom]
      exact hcomp
    have hS0 : ContinuousOn gNp S0 := by
      have hEq : EqOn gNp (fun _ : ↥Np_bdR => (0 : I)) S0 := by
        intro n hn
        have hnR : (n : Z) ∈ R := hn
        simp only [gNp]
        rw [dite_eq_left hnR]
      exact continuousOn_const.congr hEq
    have hcov : (univ : Set ↥Np_bdR) = E0 ∪ S0 := by
      ext n
      simp only [Set.mem_univ, Set.mem_union, E0, S0, true_iff]
      exact n.property
    rw [← continuousOn_univ, hcov]
    exact hE0.union_of_isClosed hS0 hE0_closed hS0_closed
  have hBNp : ContinuousOn (thetaSrc (c := c) (R := R) L) BNp := by
    have hfun : Np_bdR.domRestrict (thetaSrc (c := c) (R := R) L ∘
        fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) = gNp := by
      funext n
      rw [Set.domRestrict_def]
      change thetaSrc (c := c) (R := R) L (Sum.inr (Sum.inl (n : ↥c.Np))) = gNp n
      rcases n.property with hbdn | hnR
      · by_cases hR : ((n : ↥c.Np) : Z) ∈ R
        · have hbank : (Sum.inr (Sum.inl (n : ↥c.Np)) : SlitSource c) ∈ slitBankSourceP c R :=
            (mem_slitBankSourceP_iff c R).mpr hR
          rw [thetaSrc_of_mem_bankSourceP L hbank]
          simp only [gNp]
          rw [dite_eq_left hR]
        · rw [thetaSrc_inr_inl_of_mem_bd_of_notMem_R hN L (n : ↥c.Np) hbdn hR]
          simp only [gNp]
          rw [dite_eq_right hR]
      · have hbank : (Sum.inr (Sum.inl (n : ↥c.Np)) : SlitSource c) ∈ slitBankSourceP c R :=
          (mem_slitBankSourceP_iff c R).mpr hnR
        rw [thetaSrc_of_mem_bankSourceP L hbank]
        simp only [gNp]
        rw [dite_eq_left hnR]
    rw [show BNp = (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) '' Np_bdR from rfl,
      hEmbNp.isEmbedding.isInducing.continuousOn_image_iff,
      continuousOn_iff_continuous_domRestrict, hfun]
    exact hgNp
  exact hBNp

private theorem continuous_thetaSrc_on_BNm
    (hN : RayProductNeighborhood Z bd γ) (hbd : IsClosed bd)
    (L : BoundaryLoopWithBasepoint Z bd p) (hEdge : EdgeLimitMatch hN L) :
    ContinuousOn (thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L)
      ((fun n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm =>
        (Sum.inr (Sum.inr n) : SlitSource (closedSlitCoverOfRayNeighborhood hN))) ''
        {n | (n : Z) ∈ bd ∨ (n : Z) ∈ rayZeroSection hN}) := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  let Nm_bdR : Set ↥c.Nm := {n | (n : Z) ∈ bd ∨ (n : Z) ∈ R}
  let BNm : Set (SlitSource c) :=
    (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) '' Nm_bdR
  have hEmbNm : IsClosedEmbedding
      (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) :=
    IsClosedEmbedding.inr.comp IsClosedEmbedding.inr
  change ContinuousOn (thetaSrc (c := c) (R := R) L) BNm
  -- Nm piece (symmetric; the same proof as Np with `nmCoord`/`edgeThetaNmInterval`).
  let gNm : ↥Nm_bdR → I := fun n =>
    if hR : ((n : ↥c.Nm) : Z) ∈ R then 1
    else boundaryTheta L ⟨⟨((n : ↥c.Nm) : Z), n.property.resolve_right hR⟩, by
      intro h
      apply hR
      have hz : ((n : ↥c.Nm) : Z) = p := congrArg Subtype.val h
      rw [hz]
      exact p_mem_rayZeroSection hN⟩
  have hgNm : Continuous gNm := by
    let E0 : Set ↥Nm_bdR := {n | ((n : ↥c.Nm) : Z) ∈ bd}
    let S0 : Set ↥Nm_bdR := {n | ((n : ↥c.Nm) : Z) ∈ R}
    have hcontE0 : Continuous (fun n : ↥Nm_bdR => ((n : ↥c.Nm) : Z)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have hE0_closed : IsClosed E0 := hbd.preimage hcontE0
    have hS0_closed : IsClosed S0 := (rayZeroSection_closed hN).preimage hcontE0
    have hE0 : ContinuousOn gNm E0 := by
      rw [continuousOn_iff_continuous_domRestrict]
      let rMap : ↥E0 → ↥(Icc (0 : ℝ) 1) := fun n => nmCoordIcc hN (n.val : ↥c.Nm)
      have hrMap : Continuous rMap := by
        have hnmCoord_cont : Continuous (fun n : ↥c.Nm => nmCoord hN n) := by
          unfold nmCoord
          have h1 : Continuous (fun n : ↥c.Nm => (⟨(n : Z), nmN hN n⟩ : ↥hN.N)) :=
            continuous_subtypeVal.subtype_mk (fun n => nmN hN n)
          have h2 : Continuous (fun n : ↥c.Nm => ((hN.e ⟨(n : Z), nmN hN n⟩).2 : ℝ)) :=
            continuous_subtypeVal.comp
              (continuous_snd.comp (hN.e.continuous.comp h1))
          exact continuous_neg.comp h2
        have hcontE : Continuous (fun n : ↥E0 => (n.val : ↥c.Nm)) :=
          continuous_subtypeVal.comp continuous_subtypeVal
        have hbase : Continuous (fun n : ↥E0 => nmCoord hN (n.val : ↥c.Nm)) :=
          hnmCoord_cont.comp hcontE
        exact hbase.subtype_mk (fun n => ⟨nmCoord_nonneg hN (n.val : ↥c.Nm),
          nmCoord_le_one hN (n.val : ↥c.Nm)⟩)
      have hcomp : Continuous (fun n : ↥E0 => edgeThetaNmInterval hN L (rMap n)) :=
        (continuous_edgeThetaNmInterval hN L hEdge).comp hrMap
      have hdom : E0.domRestrict gNm = fun n : ↥E0 => edgeThetaNmInterval hN L (rMap n) := by
        funext n
        rw [Set.domRestrict_def]
        change gNm n = edgeThetaNmInterval hN L (rMap n)
        dsimp only [rMap]
        by_cases hR : (n : Z) ∈ R
        · have hzero : nmCoordIcc hN (n.val : ↥c.Nm) = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
            apply Subtype.ext
            simp [nmCoordIcc, nmCoord_zero_of_mem_R hN (n.val : ↥c.Nm) hR]
          rw [hzero]
          simp only [gNm]
          rw [dite_eq_left hR]
          exact (edgeThetaNmInterval_zero_eq hN L).symm
        · have hR' : (n : Z) ∉ R := hR
          have hbdn : (n : Z) ∈ bd := n.property
          have hS := thetaSrc_inr_inr_eq_edgeThetaNmInterval hN L (n.val : ↥c.Nm) hbdn
          rw [← hS]
          simp only [gNm]
          rw [dite_eq_right hR']
          exact (thetaSrc_inr_inr_of_mem_bd_of_notMem_R hN L (n.val : ↥c.Nm) hbdn hR).symm
      rw [hdom]
      exact hcomp
    have hS0 : ContinuousOn gNm S0 := by
      have hEq : EqOn gNm (fun _ : ↥Nm_bdR => (1 : I)) S0 := by
        intro n hn
        have hnR : (n : Z) ∈ R := hn
        simp only [gNm]
        rw [dite_eq_left hnR]
      exact continuousOn_const.congr hEq
    have hcov : (univ : Set ↥Nm_bdR) = E0 ∪ S0 := by
      ext n
      simp only [Set.mem_univ, Set.mem_union, E0, S0, true_iff]
      exact n.property
    rw [← continuousOn_univ, hcov]
    exact hE0.union_of_isClosed hS0 hE0_closed hS0_closed
  have hBNm : ContinuousOn (thetaSrc (c := c) (R := R) L) BNm := by
    have hfun : Nm_bdR.domRestrict (thetaSrc (c := c) (R := R) L ∘
        fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) = gNm := by
      funext n
      rw [Set.domRestrict_def]
      change thetaSrc (c := c) (R := R) L (Sum.inr (Sum.inr (n : ↥c.Nm))) = gNm n
      rcases n.property with hbdn | hnR
      · by_cases hR : ((n : ↥c.Nm) : Z) ∈ R
        · have hbank : (Sum.inr (Sum.inr (n : ↥c.Nm)) : SlitSource c) ∈ slitBankSourceM c R :=
            (mem_slitBankSourceM_iff c R).mpr hR
          rw [thetaSrc_of_mem_bankSourceM L hbank]
          simp only [gNm]
          rw [dite_eq_left hR]
        · rw [thetaSrc_inr_inr_of_mem_bd_of_notMem_R hN L (n : ↥c.Nm) hbdn hR]
          simp only [gNm]
          rw [dite_eq_right hR]
      · have hbank : (Sum.inr (Sum.inr (n : ↥c.Nm)) : SlitSource c) ∈ slitBankSourceM c R :=
          (mem_slitBankSourceM_iff c R).mpr hnR
        rw [thetaSrc_of_mem_bankSourceM L hbank]
        simp only [gNm]
        rw [dite_eq_left hnR]
    rw [show BNm = (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) '' Nm_bdR from rfl,
      hEmbNm.isEmbedding.isInducing.continuousOn_image_iff,
      continuousOn_iff_continuous_domRestrict, hfun]
    exact hgNm
  exact hBNm

private theorem continuous_thetaSrc_of_edgeLimitMatch_core
    (hN : RayProductNeighborhood Z bd γ) (hbd : IsClosed bd)
    (L : BoundaryLoopWithBasepoint Z bd p) (hEdge : EdgeLimitMatch hN L) :
    Continuous (fun a : ↥(slitBoundarySource hN) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L a.val) := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  let Bsrc : Set (SlitSource c) := slitBoundarySource hN
  let O_bd : Set ↥c.O := {o | (o : Z) ∈ bd}
  let Np_bdR : Set ↥c.Np := {n | (n : Z) ∈ bd ∨ (n : Z) ∈ R}
  let Nm_bdR : Set ↥c.Nm := {n | (n : Z) ∈ bd ∨ (n : Z) ∈ R}
  let BO : Set (SlitSource c) := (fun o : ↥c.O => (Sum.inl o : SlitSource c)) '' O_bd
  let BNp : Set (SlitSource c) :=
    (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) '' Np_bdR
  let BNm : Set (SlitSource c) :=
    (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) '' Nm_bdR
  have hO_bd_closed : IsClosed O_bd := hbd.preimage continuous_subtypeVal
  have hNp_bdR_closed : IsClosed Np_bdR :=
    (hbd.preimage continuous_subtypeVal).union
      ((rayZeroSection_closed hN).preimage continuous_subtypeVal)
  have hNm_bdR_closed : IsClosed Nm_bdR :=
    (hbd.preimage continuous_subtypeVal).union
      ((rayZeroSection_closed hN).preimage continuous_subtypeVal)
  have hEmbO : IsClosedEmbedding (fun o : ↥c.O => (Sum.inl o : SlitSource c)) :=
    IsClosedEmbedding.inl
  have hEmbNp : IsClosedEmbedding
      (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) :=
    IsClosedEmbedding.inr.comp IsClosedEmbedding.inl
  have hEmbNm : IsClosedEmbedding
      (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) :=
    IsClosedEmbedding.inr.comp IsClosedEmbedding.inr
  have hBO_closed : IsClosed BO := hEmbO.isClosedMap O_bd hO_bd_closed
  have hBNp_closed : IsClosed BNp := hEmbNp.isClosedMap Np_bdR hNp_bdR_closed
  have hBNm_closed : IsClosed BNm := hEmbNm.isClosedMap Nm_bdR hNm_bdR_closed
  have hcover : Bsrc = BO ∪ (BNp ∪ BNm) := by
    ext a
    constructor
    · intro ha
      rcases a with o | (n | m)
      · exact Or.inl ⟨o, (mem_Bsrc_inl_iff hN o).mp ha, rfl⟩
      · exact Or.inr (Or.inl ⟨n, (mem_Bsrc_inr_inl_iff hN n).mp ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨m, (mem_Bsrc_inr_inr_iff hN m).mp ha, rfl⟩)
    · rintro (⟨o, ho, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact (mem_Bsrc_inl_iff hN o).mpr ho
      · exact (mem_Bsrc_inr_inl_iff hN n).mpr hn
      · exact (mem_Bsrc_inr_inr_iff hN m).mpr hm
  have hBO : ContinuousOn (thetaSrc (c := c) (R := R) L) BO :=
    continuous_thetaSrc_on_BO hN L
  have hBNp : ContinuousOn (thetaSrc (c := c) (R := R) L) BNp :=
    continuous_thetaSrc_on_BNp hN hbd L hEdge
  have hBNm : ContinuousOn (thetaSrc (c := c) (R := R) L) BNm :=
    continuous_thetaSrc_on_BNm hN hbd L hEdge
  have hcontOn : ContinuousOn (thetaSrc (c := c) (R := R) L) Bsrc := by
    rw [hcover]
    exact hBO.union_of_isClosed (hBNp.union_of_isClosed hBNm hBNp_closed hBNm_closed)
      hBO_closed (hBNp_closed.union hBNm_closed)
  simpa only [Set.domRestrict_def] using continuousOn_iff_continuous_domRestrict.mp hcontOn

/-- **Continuity of the source cut-boundary coordinate from the edge limits.**
`continuous_thetaSrc_of_edgeLimitMatch` derives the source-level continuity hypothesis
`hEdgeMatch` of `cutPresentation_of_rayNeighborhood_of_edgeMatch` from `EdgeLimitMatch hN L`: the
piecewise coordinate `thetaSrc` on `Bsrc = slitMk⁻¹(B)` is continuous when the `Np` and `Nm` edge
limits at the basepoint `p` are `0` and `1`. -/
theorem continuous_thetaSrc_of_edgeLimitMatch
    (hN : RayProductNeighborhood Z bd γ) (hbd : IsClosed bd)
    (L : BoundaryLoopWithBasepoint Z bd p) (hEdge : EdgeLimitMatch hN L) :
    Continuous (fun a : ↥(slitBoundarySource hN) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L a.val) :=
  continuous_thetaSrc_of_edgeLimitMatch_core hN hbd L hEdge

end Helpers


/-! ## `CutPresentation` and raw-data packaging from `EdgeLimitMatch` -/

/-- **Cut presentation from a product neighbourhood with bare edge limits.**
This is the `EdgeLimitMatch` form of `cutPresentation_of_rayNeighborhood_of_edgeMatch`: the
source-level continuity `hEdgeMatch` is replaced by `EdgeLimitMatch hN L`. The ray-boundary
condition is derived from the product coordinates (`RayProductNeighborhood.hray_bd`). -/
theorem cutPresentation_of_rayNeighborhood_of_edgeLimit {Z : Type} [TopologicalSpace Z]
    [T2Space Z] {bd : Set Z} (hbd : IsClosed bd) {p : Z} (_hp : p ∈ bd)
    (γ : Path (p : OnePoint Z) OnePoint.infty)
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (hEdge : EdgeLimitMatch hN L) [NormalSpace Z] :
    Nonempty (CutPresentation Z bd) := by
  have : NormalSpace (SlitY (closedSlitCoverOfRayNeighborhood hN)) :=
    normalSpace_slitY_of_normal _
  have hEdgeMatch : Continuous (fun a :
      ↥((slitMk (closedSlitCoverOfRayNeighborhood hN)) ⁻¹'
        (rayCutDataOfRayNeighborhood hN hbd).toCutGluing.B) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L a.val) := by
    rw [rayCutDataOfRayNeighborhood_B hN hbd]
    exact continuous_thetaSrc_of_edgeLimitMatch hN hbd L hEdge
  exact ⟨rayCutPresentationOfRayNeighborhood hN hbd hN.hray_bd
    (raySlitThetaOfRayNeighborhood hN hbd hN.hray_bd L hEdgeMatch)⟩

/-- **`RayCutData` from a product neighbourhood and bare edge limits.** Closedness of `bd` is
needed to derive continuity at the frontier (`EdgeLimitMatch` plus closedness of `bd`); it is not
stored in the resulting `RayCutData`, and normality is derived later from `[NormalSpace Z]`. -/
noncomputable def RayCutData.ofEdgeLimitMatch {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) OnePoint.infty}
    (hbd : IsClosed bd) (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) (hEdge : EdgeLimitMatch hN L) :
    RayCutData Z bd :=
  RayCutData.ofBoundaryLoop hN L
    (continuous_thetaSrc_of_edgeLimitMatch hN hbd L hEdge)

/-- **`RayCutRaw` from a product neighbourhood and bare edge limits.** The boundary loop is a
`SimpleBoundaryLoop` and the ray is based at `S.P.gamma 0`; closedness of `bd` is used to derive
`hEdgeMatch`. -/
noncomputable def RayCutRaw.ofEdgeLimitMatch {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} (hbd : IsClosed bd) {S : SimpleBoundaryLoop Z bd}
    {γ : Path (((S.P.gamma 0 : Z) : OnePoint Z)) OnePoint.infty}
    (hN : RayProductNeighborhood Z bd γ)
    (hEdge : EdgeLimitMatch hN (simpleBoundaryLoopToLoop S rfl)) : RayCutRaw Z bd where
  S := S
  γ := γ
  hN := hN
  hEdgeMatch := continuous_thetaSrc_of_edgeLimitMatch hN hbd
    (simpleBoundaryLoopToLoop S rfl) hEdge

/-- **Raw geometric data on a branch with bare edge limits instead of `hEdgeMatch`.**
A `SimpleBoundaryLoop` `S`, a simple proper ray `γ` based at `S.P.gamma 0`, a product
neighbourhood `RayProductNeighborhood`, and the edge limits `EdgeLimitMatch` at the basepoint
(`0` on the `Np` edge, `1` on the `Nm` edge). Closedness of `bd`, injectivity of the ray, and
normality of the slit surface are not stored: closedness is derived from `isClosed_frontier` on
closed branches, injectivity from `hN.hray_injective`, and normality from `[NormalSpace Z]` via
`normalSpace_slitY_of_normal`. -/
structure EdgeRayCutRaw (Z : Type) [TopologicalSpace Z] [T2Space Z] (bd : Set Z) where
  /-- A simple boundary loop. -/
  S : SimpleBoundaryLoop Z bd
  /-- The proper ray in `OnePoint Z`, based at `S.P.gamma 0`. -/
  γ : Path (((S.P.gamma 0 : Z) : OnePoint Z)) OnePoint.infty
  /-- A product neighbourhood of the ray. -/
  hN : RayProductNeighborhood Z bd γ
  /-- The edge limits at the basepoint `S.P.gamma 0`
  (`0` on the `Np` edge, `1` on the `Nm` edge). -/
  hEdge : EdgeLimitMatch hN (simpleBoundaryLoopToLoop S rfl)

/-- An `EdgeRayCutRaw` together with closedness of `bd` gives a `RayCutData` via
`RayCutData.ofEdgeLimitMatch`. -/
noncomputable def EdgeRayCutRaw.toRayCutData {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} (D : EdgeRayCutRaw Z bd) (hbd : IsClosed bd) : RayCutData Z bd :=
  RayCutData.ofEdgeLimitMatch hbd D.hN
    (simpleBoundaryLoopToLoop D.S rfl) D.hEdge

/-- An `EdgeRayCutRaw` together with closedness of `bd` and normality of `Z` gives a
`CutPresentation`. -/
noncomputable def EdgeRayCutRaw.toCutPresentation {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [NormalSpace Z] {bd : Set Z} (D : EdgeRayCutRaw Z bd) (hbd : IsClosed bd) :
    CutPresentation Z bd :=
  (D.toRayCutData hbd).toCutPresentation hbd

/-- An `EdgeRayCutRaw` gives a `Nonempty (CutPresentation Z bd)` once `bd` is closed and `Z` is
normal. -/
theorem EdgeRayCutRaw.nonempty_cutPresentation {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [NormalSpace Z] {bd : Set Z} (D : EdgeRayCutRaw Z bd) (hbd : IsClosed bd) :
    Nonempty (CutPresentation Z bd) :=
  ⟨D.toCutPresentation hbd⟩

end TauCeti

end

end
