/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutSlitGluing

/-!
# General cut space along a proper ray (L5)

This file assembles the cut presentation of a noncompact surface with boundary along a proper ray:
the piecewise cut-boundary coordinate `thetaSrc` on the source pieces `O ⊔ Np ⊔ Nm`, its descent
to the slit surface as `slitTheta`, the boundary-coordinate interface `RaySlitTheta`, normality
criteria for the slit surface, and the final `CutPresentation Z bd`.

## Main definitions and results

* `thetaOfZ`, `thetaSrc`, `slitTheta`, `thetaSrc_gamma_of_mem_bd`, `thetaSrc_eq_of_gen`,
  `thetaSrc_eq_of_eqvGen`: the piecewise cut-boundary coordinate on the source and its descent to
  the slit surface.
* `RaySlitTheta`, `raySlitThetaOfRayNeighborhood`: the boundary-coordinate interface for a slit
  cut, and its construction from a product neighbourhood, a boundary loop and a continuity
  hypothesis on `thetaSrc`.
* `normalSpace_slitY_of_pseudoMetrizable`, `normalSpace_slitY_of_metrizable`,
  `normalSpace_slitY_of_inducing_pseudoMetrizable`, `normalSpace_slitY_of_closedEmbedding`:
  sufficient conditions for the normality of the slit surface.
* `CutPresentation`: a `CutOpenData Z Y I` with boundary `bd` and normal cut space.
* `cutPresentation_of_rayNeighborhood`, `cutPresentation_of_rayNeighborhood_of_edgeMatch`:
  a `CutPresentation Z bd` from `RayProductNeighborhood`, `RaySlitTheta`,
  `[NormalSpace (SlitY c)]`; the latter with the source-level continuity hypothesis `hEdgeMatch`.

## Assumptions

The geometric inputs that are not yet constructed in the library remain explicit hypotheses:
`RayProductNeighborhood` (a regular product neighbourhood of the proper ray),
`BoundaryLoopWithBasepoint` (or `SimpleBoundaryLoop`, a simple parametrized boundary loop),
`hEdgeMatch` (or `EdgeLimitMatch`, continuity of the piecewise boundary coordinate at the two
copies of the basepoint), and `[NormalSpace (SlitY c)]`. The Tietze extension property of `I` is
supplied by the global instance in `RaySlit`.
-/

public section

noncomputable section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

/-- Value of the candidate cut-boundary coordinate determined by the folded point `z ∈ Z`:
`boundaryTheta` on `bd \ {p}`, and `0` at `p` or outside `bd`. -/
noncomputable def thetaOfZ {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    (L : BoundaryLoopWithBasepoint Z bd p) (z : Z) : I := by
  classical
  exact if hz : z ∈ bd then
    if hzp : z = p then 0
    else boundaryTheta L ⟨⟨z, hz⟩, by
      intro h
      exact hzp (congrArg Subtype.val h)⟩
  else 0

theorem thetaOfZ_of_not_mem_bd {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    (L : BoundaryLoopWithBasepoint Z bd p) {z : Z} (hz : z ∉ bd) : thetaOfZ L z = 0 := by
  unfold thetaOfZ
  rw [dite_eq_right hz]

theorem thetaOfZ_gamma_of_mem_bd {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z}
    {p : Z} (L : BoundaryLoopWithBasepoint Z bd p) {z : Z} (hz : z ∈ bd) :
    (L.P.gamma (thetaOfZ L z) : Z) = z := by
  unfold thetaOfZ
  rw [dite_eq_left hz]
  by_cases hzp : z = p
  · rw [dite_eq_left hzp]
    simpa [hzp] using L.gamma_zero
  · rw [dite_eq_right hzp]
    have h := boundaryTheta_spec L ⟨⟨z, hz⟩, by
      intro h
      exact hzp (congrArg Subtype.val h)⟩
    simpa using congrArg Subtype.val h

/-- Candidate cut-boundary coordinate on source points `O ⊔ Np ⊔ Nm`:
* on the `Np`-bank (zero section): `0`;
* on the `Nm`-bank: `1`;
* elsewhere: `thetaOfZ` of the folded point. -/
noncomputable def thetaSrc {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {c : ClosedSlitCover Z} {R : Set Z}
    (L : BoundaryLoopWithBasepoint Z bd p) (a : SlitSource c) : I := by
  classical
  exact if a ∈ slitBankSourceP c R then 0
    else if a ∈ slitBankSourceM c R then 1
    else thetaOfZ L (slitFold c a)

theorem thetaSrc_of_not_mem_bank {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z}
    {p : Z} {c : ClosedSlitCover Z} {R : Set Z}
    (L : BoundaryLoopWithBasepoint Z bd p) {a : SlitSource c}
    (hP : a ∉ slitBankSourceP c R) (hM : a ∉ slitBankSourceM c R) :
    thetaSrc (c := c) (R := R) L a = thetaOfZ L (slitFold c a) := by
  unfold thetaSrc
  rw [ite_eq_right hP, ite_eq_right hM]

/-- On source points folded into `bd`, `gamma` of the candidate coordinate is the folded
point. This is compatibility of the boundary pieces; on the banks it uses
`hzero_eq_ray` + `hray_bd` to show that a bank point in `bd` is the basepoint `p`. -/
theorem thetaSrc_gamma_of_mem_bd {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ)
    (hray_bd : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞), onePointToZ (γ t) ht ∈ bd → t = 0)
    (L : BoundaryLoopWithBasepoint Z bd p)
    {a : SlitSource (closedSlitCoverOfRayNeighborhood hN)}
    (hzbd : slitFold (closedSlitCoverOfRayNeighborhood hN) a ∈ bd) :
    (L.P.gamma (thetaSrc (R := rayZeroSection hN) L a) : Z) =
      slitFold (closedSlitCoverOfRayNeighborhood hN) a := by
  by_cases hP : a ∈ slitBankSourceP (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN)
  · unfold thetaSrc
    rw [ite_eq_left hP]
    -- `a` is a bank point in `Np`; its folded value lies in `bd` and in the zero section.
    rcases hP with ⟨n, hnR, rfl⟩
    have hnbd : (n : Z) ∈ bd := by simpa [slitFold, Sum.elim] using hzbd
    have hnp : (n : Z) = p := rayZeroSection_eq_p_of_mem_bd hN hray_bd hnR hnbd
    simpa [slitFold, Sum.elim, hnp] using L.gamma_zero
  · unfold thetaSrc
    rw [ite_eq_right hP]
    by_cases hM : a ∈ slitBankSourceM (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN)
    · rw [ite_eq_left hM]
      rcases hM with ⟨n, hnR, rfl⟩
      have hnbd : (n : Z) ∈ bd := by simpa [slitFold, Sum.elim] using hzbd
      have hnp : (n : Z) = p := rayZeroSection_eq_p_of_mem_bd hN hray_bd hnR hnbd
      simpa [slitFold, Sum.elim, hnp] using gamma_one_eq_base L
    · rw [ite_eq_right hM]
      exact thetaOfZ_gamma_of_mem_bd L hzbd

/-- `thetaSrc` is constant on the generators of the slit gluing: seam generators only identify
points with the same folded value, and seam points are never bank points. -/
theorem thetaSrc_eq_of_gen {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p)
    {a b : SlitSource (closedSlitCoverOfRayNeighborhood hN)}
    (h : SlitGen (closedSlitCoverOfRayNeighborhood hN) a b) :
    thetaSrc (R := rayZeroSection hN) L a = thetaSrc (R := rayZeroSection hN) L b := by
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  have hnot_a : a ∉ slitBankSourceP c R ∪ slitBankSourceM c R := by
    cases h with
    | O_Np o n hEq hp => exact not_mem_Bsrc_inl c R o
    | Np_O o n hEq hp =>
        have hnoP : (n : Z) ∉ R := by
          intro hR
          have hoR : (o : Z) ∈ R := by rw [hEq]; exact hR
          exact ray_p_not_mem_bank_of_mem_Pp hN hoR hp
        exact not_mem_Bsrc_inr_inl_of_notMem c R hnoP
    | O_Nm o n hEq hp => exact not_mem_Bsrc_inl c R o
    | Nm_O o n hEq hp =>
        have hnoM : (n : Z) ∉ R := by
          intro hR
          have hoR : (o : Z) ∈ R := by rw [hEq]; exact hR
          exact ray_p_not_mem_bank_of_mem_Pm hN hoR hp
        exact not_mem_Bsrc_inr_inr_of_notMem c R hnoM
  have hnot_b : b ∉ slitBankSourceP c R ∪ slitBankSourceM c R := by
    cases h with
    | O_Np o n hEq hp =>
        have hnoP : (n : Z) ∉ R := by
          intro hR
          have hoR : (o : Z) ∈ R := by rw [hEq]; exact hR
          exact ray_p_not_mem_bank_of_mem_Pp hN hoR hp
        exact not_mem_Bsrc_inr_inl_of_notMem c R hnoP
    | Np_O o n hEq hp => exact not_mem_Bsrc_inl c R o
    | O_Nm o n hEq hp =>
        have hnoM : (n : Z) ∉ R := by
          intro hR
          have hoR : (o : Z) ∈ R := by rw [hEq]; exact hR
          exact ray_p_not_mem_bank_of_mem_Pm hN hoR hp
        exact not_mem_Bsrc_inr_inr_of_notMem c R hnoM
    | Nm_O o n hEq hp => exact not_mem_Bsrc_inl c R o
  have hfold : slitFold c a = slitFold c b := by
    cases h with
    | O_Np o n hEq hp => simpa [slitFold, Sum.elim] using hEq
    | Np_O o n hEq hp => simpa [slitFold, Sum.elim] using hEq.symm
    | O_Nm o n hEq hp => simpa [slitFold, Sum.elim] using hEq
    | Nm_O o n hEq hp => simpa [slitFold, Sum.elim] using hEq.symm
  change thetaSrc (c := c) (R := R) L a = thetaSrc (c := c) (R := R) L b
  rw [thetaSrc_of_not_mem_bank L (fun hP => hnot_a (Or.inl hP)) (fun hM => hnot_a (Or.inr hM)),
    thetaSrc_of_not_mem_bank L (fun hP => hnot_b (Or.inl hP)) (fun hM => hnot_b (Or.inr hM)),
    hfold]

theorem thetaSrc_eq_of_eqvGen {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p)
    {a b : SlitSource (closedSlitCoverOfRayNeighborhood hN)}
    (h : Relation.EqvGen (SlitGen (closedSlitCoverOfRayNeighborhood hN)) a b) :
    thetaSrc (R := rayZeroSection hN) L a = thetaSrc (R := rayZeroSection hN) L b := by
  induction h with
  | rel _ _ h => exact thetaSrc_eq_of_gen hN L h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The candidate boundary coordinate descended to
`Y = SlitY (closedSlitCoverOfRayNeighborhood hN)`. -/
noncomputable def slitTheta {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) :
    SlitY (closedSlitCoverOfRayNeighborhood hN) → I :=
  Quotient.lift (thetaSrc (R := rayZeroSection hN) L)
    (fun _ _ h => thetaSrc_eq_of_eqvGen hN L h)

theorem slitTheta_mk {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p)
    (a : SlitSource (closedSlitCoverOfRayNeighborhood hN)) :
    slitTheta hN L (slitMk (closedSlitCoverOfRayNeighborhood hN) a) =
      thetaSrc (R := rayZeroSection hN) L a := by
  unfold slitTheta
  rfl

theorem thetaSrc_of_mem_bankSourceP {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z}
    {c : ClosedSlitCover Z} {R : Set Z}
    (L : BoundaryLoopWithBasepoint Z bd p) {a : SlitSource c}
    (ha : a ∈ slitBankSourceP c R) : thetaSrc (c := c) (R := R) L a = 0 := by
  unfold thetaSrc
  rw [ite_eq_left ha]

theorem thetaSrc_of_mem_bankSourceM {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z}
    {c : ClosedSlitCover Z} {R : Set Z}
    (L : BoundaryLoopWithBasepoint Z bd p) {a : SlitSource c}
    (ha : a ∈ slitBankSourceM c R) : thetaSrc (c := c) (R := R) L a = 1 := by
  have hP : a ∉ slitBankSourceP c R := by
    rintro ⟨n, _, hEq⟩
    rcases ha with ⟨m, _, hEq'⟩
    cases hEq
    cases hEq'
  unfold thetaSrc
  rw [ite_eq_right hP, ite_eq_left ha]

theorem p_mem_rayZeroSection {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    p ∈ rayZeroSection hN := by
  refine ⟨hN.hbase_mem, ?_⟩
  have h := congrArg (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) => (q.2 : ℝ))
    hN.hbase_coord
  simpa using h

/-- No point of `O` (hence of the "outside" piece) is the basepoint `p`, read off the local
product coordinates: `p` is an interior point of `N`, while `O = Z \ interior N`. -/
theorem not_mem_O_of_ne_p {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    {o : ↥(closedSlitCoverOfRayNeighborhood hN).O} : (o : Z) ≠ p := by
  intro h
  have hnot : (o : Z) ∉ interior hN.N := (mem_O_iff hN).mp o.property
  exact (h ▸ hnot) (p_mem_interior_of_rayNeighborhood hN)

theorem thetaSrc_inl_of_mem_bd {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) (o : ↥(closedSlitCoverOfRayNeighborhood hN).O)
    (hbd : (o : Z) ∈ bd) :
    thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L (Sum.inl o) =
      boundaryTheta L ⟨⟨(o : Z), hbd⟩, by
        intro h
        exact not_mem_O_of_ne_p hN (congrArg Subtype.val h)⟩ := by
  have hP : (Sum.inl o : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∉
      slitBankSourceP (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN) :=
    not_mem_slitBankSourceP_inl _ _ o
  have hM : (Sum.inl o : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∉
      slitBankSourceM (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN) :=
    not_mem_slitBankSourceM_inl _ _ o
  have hnp : (o : Z) ≠ p := not_mem_O_of_ne_p hN
  rw [thetaSrc_of_not_mem_bank L hP hM]
  have hfold : slitFold (closedSlitCoverOfRayNeighborhood hN) (Sum.inl o) = (o : Z) := rfl
  rw [hfold]
  unfold thetaOfZ
  rw [dite_eq_left hbd, dite_eq_right hnp]

theorem thetaSrc_inr_inl_of_mem_bd_of_notMem_R {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Np) (hbd : (n : Z) ∈ bd)
    (hR : (n : Z) ∉ rayZeroSection hN) :
    thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L
        (Sum.inr (Sum.inl n)) =
      boundaryTheta L ⟨⟨(n : Z), hbd⟩, by
        intro h
        apply hR
        have hz : (n : Z) = p := congrArg Subtype.val h
        rw [hz]
        exact p_mem_rayZeroSection hN⟩ := by
  have hnp : (n : Z) ≠ p := by
    intro h
    apply hR
    rw [h]
    exact p_mem_rayZeroSection hN
  have hP : (Sum.inr (Sum.inl n) : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∉
      slitBankSourceP (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN) := by
    intro h
    rw [mem_slitBankSourceP_iff] at h
    exact hR h
  have hM : (Sum.inr (Sum.inl n) : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∉
      slitBankSourceM (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN) :=
    not_mem_slitBankSourceM_inr_inl _ _ n
  rw [thetaSrc_of_not_mem_bank L hP hM]
  have hfold : slitFold (closedSlitCoverOfRayNeighborhood hN) (Sum.inr (Sum.inl n)) = (n : Z) := rfl
  rw [hfold]
  unfold thetaOfZ
  rw [dite_eq_left hbd, dite_eq_right hnp]

theorem thetaSrc_inr_inr_of_mem_bd_of_notMem_R {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p)
    (n : ↥(closedSlitCoverOfRayNeighborhood hN).Nm) (hbd : (n : Z) ∈ bd)
    (hR : (n : Z) ∉ rayZeroSection hN) :
    thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L
        (Sum.inr (Sum.inr n)) =
      boundaryTheta L ⟨⟨(n : Z), hbd⟩, by
        intro h
        apply hR
        have hz : (n : Z) = p := congrArg Subtype.val h
        rw [hz]
        exact p_mem_rayZeroSection hN⟩ := by
  have hnp : (n : Z) ≠ p := by
    intro h
    apply hR
    rw [h]
    exact p_mem_rayZeroSection hN
  have hP : (Sum.inr (Sum.inr n) : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∉
      slitBankSourceP (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN) :=
    not_mem_slitBankSourceP_inr_inr _ _ n
  have hM : (Sum.inr (Sum.inr n) : SlitSource (closedSlitCoverOfRayNeighborhood hN)) ∉
      slitBankSourceM (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN) := by
    intro h
    rw [mem_slitBankSourceM_iff] at h
    exact hR h
  rw [thetaSrc_of_not_mem_bank L hP hM]
  have hfold : slitFold (closedSlitCoverOfRayNeighborhood hN) (Sum.inr (Sum.inr n)) = (n : Z) := rfl
  rw [hfold]
  unfold thetaOfZ
  rw [dite_eq_left hbd, dite_eq_right hnp]

private theorem thetaSrc_gamma_of_mem_bank {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z}
    {c : ClosedSlitCover Z} {R : Set Z}
    (L : BoundaryLoopWithBasepoint Z bd p) {a : SlitSource c}
    (ha : a ∈ slitBankSourceP c R ∪ slitBankSourceM c R) :
    (L.P.gamma (thetaSrc (c := c) (R := R) L a) : Z) = p := by
  rcases ha with hP | hM
  · rw [thetaSrc_of_mem_bankSourceP L hP]
    exact L.gamma_zero
  · rw [thetaSrc_of_mem_bankSourceM L hM]
    exact gamma_one_eq_base L

/-- **Descending continuity from `Bsrc` to `B` via closedness of `slitMk`.** If `slitMk c` is
closed (proved in `isClosedMap_slitMk` under `Pp ∩ Pm = ∅`), its restriction to the closed
saturated set `Bsrc = slitMk⁻¹(B)` is a quotient map `qB : Bsrc → B`. Hence continuity of
`thetaSrc` on `Bsrc` is equivalent to continuity of the descended `theta` on `B`. -/
theorem continuous_slitTheta_of_src_continuous {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p)
    (d : SlitCutData (closedSlitCoverOfRayNeighborhood hN) bd (rayZeroSection hN))
    (hdisj : Disjoint (closedSlitCoverOfRayNeighborhood hN).Pp
      (closedSlitCoverOfRayNeighborhood hN).Pm)
    (hcont : Continuous (fun a :
      ↥((slitMk (closedSlitCoverOfRayNeighborhood hN)) ⁻¹' d.toCutGluing.B) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L a.val)) :
    Continuous (fun b : d.toCutGluing.B => slitTheta hN L b.val) := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let Bsrc : Set (SlitSource c) := (slitMk c) ⁻¹' d.toCutGluing.B
  let qB : ↥Bsrc → d.toCutGluing.B := fun a => ⟨slitMk c a.val, a.property⟩
  have hqB_cont : Continuous qB :=
    (continuous_quotient_mk'.comp continuous_subtypeVal).subtype_mk _
  have hqB_surj : Function.Surjective qB := by
    intro b
    obtain ⟨a, ha⟩ := Quotient.mk_surjective b.val
    refine ⟨⟨a, ?_⟩, ?_⟩
    · change slitMk c a ∈ d.toCutGluing.B
      rw [show slitMk c a = b.val from ha]
      exact b.property
    · apply Subtype.ext
      exact ha
  have hclosedMk : IsClosedMap (slitMk c) := isClosedMap_slitMk c hdisj
  have hqB_closed : IsClosedMap qB := by
    intro F hF
    have hBsrc_closed : IsClosed Bsrc :=
      d.toCutGluing.isClosed_B.preimage continuous_quotient_mk'
    have hF_closed : IsClosed (Subtype.val '' F) :=
      hBsrc_closed.isClosedMap_subtypeVal F hF
    let C : Set (SlitY c) := slitMk c '' (Subtype.val '' F)
    have hC_closed : IsClosed C := hclosedMk _ hF_closed
    have hEq : qB '' F = (Subtype.val : ↥d.toCutGluing.B → SlitY c) ⁻¹' C := by
      ext b
      constructor
      · rintro ⟨a, haF, rfl⟩
        exact ⟨a.val, ⟨a, haF, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨a', ha'F, rfl⟩, hba⟩
        refine ⟨a', ha'F, ?_⟩
        apply Subtype.ext
        exact hba
    rw [hEq]
    exact hC_closed.preimage continuous_subtypeVal
  have hquot : IsQuotientMap qB := hqB_closed.isQuotientMap hqB_cont hqB_surj
  have hcomp : (fun b : d.toCutGluing.B => slitTheta hN L b.val) ∘ qB =
      (fun a : ↥Bsrc => thetaSrc (c := c) (R := rayZeroSection hN) L a.val) := by
    funext a
    exact slitTheta_mk hN L a.val
  exact hquot.continuous_iff.mpr (by
    rw [hcomp]
    exact hcont)

/-- **Theta/boundary-coordinate interface for the slit cut.** This packages the continuous
boundary coordinate `theta` on `B = q⁻¹(bd) ∪ banks` together with its three compatibility
fields. With it, `BoundaryCoordinateData` and `SlitSurfaceData` are assembled.

The intended construction of `theta` is:
* on the `Np` bank copy of the zero section: `bankTheta true = 0`;
* on the `Nm` bank copy: `bankTheta false = 1`;
* on `q⁻¹(bd) \ banks`: `theta_bd (q b)` from `exists_boundaryTheta L` (for `q b ≠ p`), and
  `0` (or `1`) at the finitely many preimages of `p` that are not banks.
The construction `raySlitThetaOfRayNeighborhood` below starts from the source-level continuity
hypothesis `hEdgeMatch` for `thetaSrc` on `Bsrc = slitMk⁻¹(B)`. -/
structure RaySlitTheta {Z : Type} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {c : ClosedSlitCover Z} {R : Set Z} (d : SlitCutData c bd R) where
  /-- The basepoint lies on the boundary. -/
  hp : p ∈ bd
  /-- The boundary loop parametrization. -/
  loop : BoundaryLoopWithBasepoint Z bd p
  /-- The cut-boundary coordinate on `B`. -/
  theta : C(d.toCutGluing.B, I)
  image_boundary : (d.toCutGluing.q : SlitY c → Z) ''
      (d.toCutGluing.B ∩ (d.toCutGluing.q : SlitY c → Z) ⁻¹' bd) = bd
  compatible_boundary : ∀ b : d.toCutGluing.B,
    (d.toCutGluing.q : SlitY c → Z) b ∈ bd →
      (loop.P.gamma (theta b) : Z) = (d.toCutGluing.q : SlitY c → Z) b
  factorsThrough_q : Function.FactorsThrough
    (fun b : d.toCutGluing.B => loop.P.gamma (theta b))
    (fun b : d.toCutGluing.B => (d.toCutGluing.q : SlitY c → Z) b)

/-- **Theta data from a product neighbourhood.** From the product neighbourhood `hN`, the boundary
loop `L` and the source-level continuity `hEdgeMatch` of `thetaSrc` on `Bsrc`, assemble the
`RaySlitTheta` interface: the coordinate is the descended `slitTheta`, and the compatibility
fields follow from `thetaSrc_gamma_of_mem_bd` and `thetaSrc_gamma_of_mem_bank`. -/
noncomputable def raySlitThetaOfRayNeighborhood {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (hbd : IsClosed bd)
    (hray_bd : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞), onePointToZ (γ t) ht ∈ bd → t = 0)
    (L : BoundaryLoopWithBasepoint Z bd p)
    (hEdgeMatch : Continuous (fun a :
      ↥((slitMk (closedSlitCoverOfRayNeighborhood hN)) ⁻¹'
        (rayCutDataOfRayNeighborhood hN hbd).toCutGluing.B) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L a.val)) :
    RaySlitTheta (p := p) (rayCutDataOfRayNeighborhood hN hbd) := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  let d := rayCutDataOfRayNeighborhood hN hbd
  let G := d.toCutGluing
  have htheta_cont : Continuous (fun b : G.B => slitTheta hN L b.val) :=
    continuous_slitTheta_of_src_continuous hN L d c.hPpPm_disj hEdgeMatch
  let theta : C(G.B, I) :=
    ⟨fun b => slitTheta hN L b.val, htheta_cont⟩
  refine
    { hp := L.hp
      loop := L
      theta := theta
      image_boundary := ?_
      compatible_boundary := ?_
      factorsThrough_q := ?_ }
  · -- `q '' (B ∩ q⁻¹(bd)) = bd`; `B` contains `q⁻¹(bd)`.
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb.2
    · intro hz
      obtain ⟨y, hy⟩ := (isQuotientMap_slitQ c).surjective z
      have hyb : slitQ c y ∈ bd := by rw [hy]; exact hz
      refine ⟨y, ⟨?_, ?_⟩, hy⟩
      · -- `y ∈ B`
        exact Or.inl hyb
      · -- `q y ∈ bd`
        change slitQ c y ∈ bd
        exact hyb
  · -- compatibility on the boundary part
    intro b hb
    obtain ⟨a, ha⟩ := Quotient.mk_surjective b.val
    have hq : slitQ c b.val = slitFold c a := by
      rw [← ha]
      exact slitQ_slitMk c a
    have hzbd : slitFold c a ∈ bd := by
      rw [← hq]
      exact hb
    change (L.P.gamma (slitTheta hN L b.val) : Z) = slitQ c b.val
    rw [hq, ← ha]
    change (L.P.gamma (slitTheta hN L (slitMk (closedSlitCoverOfRayNeighborhood hN) a)) : Z) =
      slitFold (closedSlitCoverOfRayNeighborhood hN) a
    rw [slitTheta_mk hN L a, thetaSrc_gamma_of_mem_bd hN hray_bd L hzbd]
  · -- `factorsThrough_q` on `B`: over `bd` both sides use `thetaSrc_gamma_of_mem_bd`;
    -- outside `bd` both points are bank points, and their `theta` values `0`/`1` both map to `p`.
    intro b₁ b₂ hq
    obtain ⟨a₁, ha₁⟩ := Quotient.mk_surjective b₁.val
    obtain ⟨a₂, ha₂⟩ := Quotient.mk_surjective b₂.val
    dsimp only at hq
    have hfold : slitFold c a₁ = slitFold c a₂ := by
      rw [← ha₁, ← ha₂] at hq
      change slitQ (closedSlitCoverOfRayNeighborhood hN)
          (slitMk (closedSlitCoverOfRayNeighborhood hN) a₁) =
        slitQ (closedSlitCoverOfRayNeighborhood hN)
          (slitMk (closedSlitCoverOfRayNeighborhood hN) a₂) at hq
      simpa [slitQ_slitMk] using hq
    dsimp only
    dsimp only [theta]
    apply Subtype.ext
    change (L.P.gamma (slitTheta hN L (↑b₁ : SlitY (closedSlitCoverOfRayNeighborhood hN))) : Z) =
      (L.P.gamma (slitTheta hN L (↑b₂ : SlitY (closedSlitCoverOfRayNeighborhood hN))) : Z)
    rw [← ha₁, ← ha₂]
    change (L.P.gamma (slitTheta hN L (slitMk (closedSlitCoverOfRayNeighborhood hN) a₁)) : Z) =
      (L.P.gamma (slitTheta hN L (slitMk (closedSlitCoverOfRayNeighborhood hN) a₂)) : Z)
    rw [slitTheta_mk hN L a₁, slitTheta_mk hN L a₂]
    by_cases hzbd : slitFold c a₁ ∈ bd
    · have hzbd₂ : slitFold c a₂ ∈ bd := by rwa [← hfold]
      have h1 := thetaSrc_gamma_of_mem_bd hN hray_bd L hzbd
      have h2 := thetaSrc_gamma_of_mem_bd hN hray_bd L hzbd₂
      rw [h1, h2, hfold]
    · -- both points are in `slitBankY`, hence their `thetaSrc` values map to `p`.
      have hbank₁ : slitMk c a₁ ∈ slitBankY c R R := by
        have hb := b₁.property
        rcases hb with h | h
        · rw [← ha₁] at h
          exact (hzbd h).elim
        · rwa [← ha₁] at h
      have hbank₂ : slitMk c a₂ ∈ slitBankY c R R := by
        have hb := b₂.property
        rcases hb with h | h
        · rw [← ha₂] at h
          change slitQ (closedSlitCoverOfRayNeighborhood hN)
              (slitMk (closedSlitCoverOfRayNeighborhood hN) a₂) ∈ bd at h
          have h' : slitFold c a₂ ∈ bd := by
            simpa [slitQ_slitMk] using h
          rw [← hfold] at h'
          exact (hzbd h').elim
        · rwa [← ha₂] at h
      rcases hbank₁ with ⟨s₁, hs₁, hs₁eq⟩
      rcases hbank₂ with ⟨s₂, hs₂, hs₂eq⟩
      have heq₁ : thetaSrc (c := c) (R := R) L a₁ = thetaSrc (c := c) (R := R) L s₁ :=
        thetaSrc_eq_of_eqvGen hN L (Quotient.exact hs₁eq.symm)
      have heq₂ : thetaSrc (c := c) (R := R) L a₂ = thetaSrc (c := c) (R := R) L s₂ :=
        thetaSrc_eq_of_eqvGen hN L (Quotient.exact hs₂eq.symm)
      rw [heq₁, heq₂]
      exact (thetaSrc_gamma_of_mem_bank L hs₁).trans (thetaSrc_gamma_of_mem_bank L hs₂).symm

/-- The `BoundaryCoordinateData` assembled from the `RaySlitTheta` interface. -/
def RaySlitTheta.toBoundaryCoordinateData {Z : Type} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {c : ClosedSlitCover Z} {R : Set Z}
    {d : SlitCutData c bd R} (T : RaySlitTheta (p := p) d) :
    BoundaryCoordinateData d.toCutGluing I where
  boundary := bd
  gamma := T.loop.P.gamma
  theta := T.theta
  image_boundary := T.image_boundary
  compatible_boundary := T.compatible_boundary
  factorsThrough_q := T.factorsThrough_q

/-- Assemble `SlitSurfaceData` (and hence `CutOpenData`) from `SlitCutData`, `RaySlitTheta`,
and normality of the slit surface. -/
def RaySlitTheta.toSlitSurfaceData {Z : Type} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {c : ClosedSlitCover Z} {R : Set Z}
    {d : SlitCutData c bd R} (T : RaySlitTheta (p := p) d)
    [NormalSpace (SlitY c)] : SlitSurfaceData Z bd where
  Y := SlitY c
  topology := inferInstance
  G := d.toCutGluing
  hnormal := inferInstance
  gamma := T.loop.P.gamma
  theta := T.theta
  image_boundary := T.image_boundary
  compatible_boundary := T.compatible_boundary
  factorsThrough_q := T.factorsThrough_q

/-- Assemble the `CutOpenData` from `SlitCutData` and `RaySlitTheta`; the boundary is `bd` by
construction. -/
@[expose]
def RaySlitTheta.toCutOpenData {Z : Type} [TopologicalSpace Z] {bd : Set Z}
    {p : Z} {c : ClosedSlitCover Z} {R : Set Z}
    {d : SlitCutData c bd R} (T : RaySlitTheta (p := p) d) :
    CutOpenData Z (SlitY c) I where
  q := d.toCutGluing.q
  isQuotientMap_q := d.toCutGluing.isQuotientMap_q
  B := d.toCutGluing.B
  isClosed_B := d.toCutGluing.isClosed_B
  boundary := bd
  preimage_image_B_subset := d.toCutGluing.preimage_image_B_subset
  injOn_compl_B := d.toCutGluing.injOn_compl_B
  gamma := T.loop.P.gamma
  theta := T.theta
  image_boundary := T.image_boundary
  compatible_boundary := T.compatible_boundary
  factorsThrough_q := T.factorsThrough_q

/-! ## 7. `NormalSpace` interface and final `cutPresentation_of_rayNeighborhood` -/

/-- A **pseudometrizable** slit surface is normal (Mathlib instance
`PseudoMetrizableSpace → NormalSpace`). For a surface with boundary, this is the natural
sufficient condition to target via surface charts: second-countable regular Hausdorff surfaces are
metrizable, hence pseudometrizable. -/
theorem normalSpace_slitY_of_pseudoMetrizable {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z)
    [TopologicalSpace.PseudoMetrizableSpace (SlitY c)] : NormalSpace (SlitY c) :=
  inferInstance

/-- Minimal assumption package for `NormalSpace (SlitY c)`: either an explicit normality
instance, or the pseudometrizable condition above. The general closed-pushout normality lemma is
not available in a2/Mathlib; see `general-cut-space-feasibility.md` §10.3. -/
theorem normalSpace_slitY_of_metrizable {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) [TopologicalSpace.MetrizableSpace (SlitY c)] : NormalSpace (SlitY c) :=
  inferInstance

/-- **Sufficient normality via an embedding into a pseudometrizable space.** If `SlitY c` embeds
inducingly into a pseudometrizable space `Y` (for example `Y = Z × I` or `Y = Z × ℝ` via a global
angle/coordinate map), then it is pseudometrizable, hence normal. -/
theorem normalSpace_slitY_of_inducing_pseudoMetrizable {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) {Y : Type*} [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y]
    (f : SlitY c → Y) (hf : IsInducing f) : NormalSpace (SlitY c) :=
  @normalSpace_slitY_of_pseudoMetrizable Z _ c hf.pseudoMetrizableSpace

/-- **Sufficient metrizability via an embedding into a metrizable space.** -/
theorem metrizableSpace_slitY_of_embedding {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (f : SlitY c → Y) (hf : IsEmbedding f) : TopologicalSpace.MetrizableSpace (SlitY c) :=
  hf.metrizableSpace

/-- **Sufficient normality via a closed embedding into a normal space** (e.g. a product `Z × I`). -/
theorem normalSpace_slitY_of_closedEmbedding {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    (f : SlitY c → Y) (hf : IsClosedEmbedding f) : NormalSpace (SlitY c) :=
  hf.normalSpace

/-- A cut presentation: a `CutOpenData Z Y I` with boundary `bd`, a normal cut space `Y`, and
the Tietze extension property of `I`. This is the interface consumed by
`CutOpenData.exists_retraction` to retract `Z` onto `bd`. -/
structure CutPresentation (Z : Type*) [TopologicalSpace Z] (bd : Set Z) where
  /-- The slit surface. -/
  Y : Type
  /-- Topology on `Y`. -/
  [topology : TopologicalSpace Y]
  /-- `Y` is normal. -/
  normal : NormalSpace Y
  /-- The coordinate space `I` is a Tietze extension space. -/
  tietze : TietzeExtension.{0, 0} I
  /-- The cut-open presentation. -/
  cut : CutOpenData Z Y I
  /-- Its boundary is `bd`. -/
  boundary_eq : cut.boundary = bd

/-- **Final cut presentation from theta data + normality.** Takes the continuous cut-boundary
coordinate data `T : RaySlitTheta` explicitly; `NormalSpace (SlitY c)` is also explicit, and the
Tietze extension property of `I` is the global instance from `RaySlit`. -/
noncomputable def rayCutPresentationOfRayNeighborhood {Z : Type} [TopologicalSpace Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (hbd : IsClosed bd)
    (_hray_bd : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞), onePointToZ (γ t) ht ∈ bd → t = 0)
    (T : RaySlitTheta (p := p) (rayCutDataOfRayNeighborhood hN hbd))
    [NormalSpace (SlitY (closedSlitCoverOfRayNeighborhood hN))] :
    CutPresentation Z bd := by
  exact
    { Y := SlitY (closedSlitCoverOfRayNeighborhood hN)
      topology := inferInstance
      normal := inferInstance
      tietze := inferInstance
      cut := T.toCutOpenData
      boundary_eq := rfl }

/-- **Cut presentation from a product neighbourhood of a simple proper ray** (explicit form).
All geometric assumptions are explicit: `hN` (product neighbourhood), `T : RaySlitTheta`
(continuous cut-boundary coordinate with compatibility fields), and `[NormalSpace (SlitY c)]`.
The Tietze extension property of `I` is supplied by the global instance in `RaySlit`. -/
theorem cutPresentation_of_rayNeighborhood {Z : Type} [TopologicalSpace Z]
    {bd : Set Z} (hbd : IsClosed bd) {p : Z} (_hp : p ∈ bd)
    (γ : Path (p : OnePoint Z) ∞) (_hγ : Function.Injective γ)
    (_hγ_bd : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞), onePointToZ (γ t) ht ∈ bd → t = 0)
    (hN : RayProductNeighborhood Z bd γ)
    (T : RaySlitTheta (p := p) (rayCutDataOfRayNeighborhood hN hbd))
    [NormalSpace (SlitY (closedSlitCoverOfRayNeighborhood hN))] :
    Nonempty (CutPresentation Z bd) :=
  ⟨rayCutPresentationOfRayNeighborhood hN hbd _hγ_bd T⟩

/-- **Cut presentation with the source-level continuity hypothesis `hEdgeMatch` isolated.**
`hEdgeMatch` asks only for continuity of `thetaSrc` on `Bsrc = slitMk⁻¹(B)`. Since `slitMk` is a
closed map (`isClosedMap_slitMk`), this descends to continuity of `theta` on `B`
(`continuous_slitTheta_of_src_continuous`), and is strictly weaker/more local than asserting
continuity on the quotient. Its geometric content is: `O`-piece `boundaryTheta ∘ q`; `Np`-piece
bank `s=0` (value `0`) together with the edge `t=0` (`boundaryTheta ∘ q`) glued at `p` by the
edge limit `→ 0`; `Nm`-piece symmetrically with limit `→ 1`. The derivation of `hEdgeMatch` from
the raw edge limits `EdgeLimitMatch` is proved in
`TauCeti.Topology.Retraction.EdgeLimitContinuity` (`continuous_thetaSrc_of_edgeLimitMatch`), where
`cutPresentation_of_rayNeighborhood_of_edgeLimit` takes `EdgeLimitMatch` directly. -/
theorem cutPresentation_of_rayNeighborhood_of_edgeMatch {Z : Type} [TopologicalSpace Z]
    [T2Space Z] {bd : Set Z} (hbd : IsClosed bd) {p : Z} (_hp : p ∈ bd)
    (γ : Path (p : OnePoint Z) ∞) (_hγ : Function.Injective γ)
    (hγ_bd : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞), onePointToZ (γ t) ht ∈ bd → t = 0)
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (hEdgeMatch : Continuous (fun a :
      ↥((slitMk (closedSlitCoverOfRayNeighborhood hN)) ⁻¹'
        (rayCutDataOfRayNeighborhood hN hbd).toCutGluing.B) =>
      thetaSrc (c := closedSlitCoverOfRayNeighborhood hN) (R := rayZeroSection hN) L a.val))
    [NormalSpace (SlitY (closedSlitCoverOfRayNeighborhood hN))] :
    Nonempty (CutPresentation Z bd) :=
  ⟨rayCutPresentationOfRayNeighborhood hN hbd hγ_bd
    (raySlitThetaOfRayNeighborhood hN hbd hγ_bd L hEdgeMatch)⟩

/-! ## The quotient-of-sums route -/

/- The naive quotient `(Z \ range γ) ⊔ (range γ × Bool)` has the wrong topology unless
one-sided neighbourhoods of the ray are specified: points of `Z \ range γ` approach a ray point
from both sides, so both bank copies must be allowed as limits; the quotient topology is then
either non-Hausdorff (if the two banks are not separated) or too fine/coarse. The product
neighbourhood `RayProductNeighborhood` supplies exactly the missing side information.
See `general-cut-space-feasibility.md` for the analysis. -/

end TauCeti

end

end
