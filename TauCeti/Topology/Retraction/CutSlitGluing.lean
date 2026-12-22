/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutSlitCore

/-!
# Cut slit gluing: banks, edge coordinates and boundary theta sources

This file instantiates the boundary data `SlitCutData` of `CutSlitCore` from a product
neighbourhood of the ray, defines the edge points and their boundary coordinates, and isolates the
boundary-coordinate continuity hypotheses.

## Main definitions and results

* `rayCutDataOfRayNeighborhood`: the `SlitCutData` whose banks are the two copies of the zero
  section of the product neighbourhood.
* `bankTheta`, `boundaryTheta`: the bank coordinate (`0` on the `Np` bank, `1` on the `Nm` bank)
  and the boundary coordinate on `bd \ {p}`.
* `edgePointNp`, `edgePointNm`, `edgeThetaNp`, `edgeThetaNm`, `edgeThetaNpInterval`,
  `edgeThetaNmInterval`: the edge points and coordinates on the `t = 0` edge of the product
  neighbourhood.
* `EdgeLimitMatch`: the raw edge-limit conditions at the two copies of the basepoint. Together with
  the closedness of `slitMk` these imply continuity of the cut-boundary coordinate on the source.
-/

public section

noncomputable section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

theorem ray_p_not_mem_bank_of_mem_Pp
    {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    {z : Z} (hzR : z ∈ rayZeroSection hN)
    (hzPp : z ∈ (closedSlitCoverOfRayNeighborhood hN).Pp) : False := by
  rcases hzR with ⟨hzN, h0⟩
  rcases hzPp with ⟨hzN', h1⟩
  have hsub : (⟨z, hzN⟩ : ↥hN.N) = ⟨z, hzN'⟩ := Subtype.ext rfl
  have h01 : (0 : ℝ) = 1 := by
    calc (0 : ℝ) = ((hN.e ⟨z, hzN⟩).2 : ℝ) := h0.symm
      _ = ((hN.e ⟨z, hzN'⟩).2 : ℝ) := by rw [hsub]
      _ = 1 := h1
  norm_num at h01

theorem ray_p_not_mem_bank_of_mem_Pm
    {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    {z : Z} (hzR : z ∈ rayZeroSection hN)
    (hzPm : z ∈ (closedSlitCoverOfRayNeighborhood hN).Pm) : False := by
  rcases hzR with ⟨hzN, h0⟩
  rcases hzPm with ⟨hzN', h1⟩
  have hsub : (⟨z, hzN⟩ : ↥hN.N) = ⟨z, hzN'⟩ := Subtype.ext rfl
  have h01 : (0 : ℝ) = -1 := by
    calc (0 : ℝ) = ((hN.e ⟨z, hzN⟩).2 : ℝ) := h0.symm
      _ = ((hN.e ⟨z, hzN'⟩).2 : ℝ) := by rw [hsub]
      _ = -1 := h1
  norm_num at h01

private theorem slitBankSourceP_closed_of_ray
    {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    IsClosed (slitBankSourceP (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN)) := by
  let c := closedSlitCoverOfRayNeighborhood hN
  have hRclosed : IsClosed (rayZeroSection hN) := rayZeroSection_closed hN
  have hPre : IsClosed ((Subtype.val : ↥c.Np → Z) ⁻¹' rayZeroSection hN) :=
    hRclosed.preimage continuous_subtypeVal
  have hemb : IsClosedEmbedding (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) :=
    IsClosedEmbedding.inr.comp IsClosedEmbedding.inl
  have hEq : slitBankSourceP c (rayZeroSection hN) =
      (fun n : ↥c.Np => (Sum.inr (Sum.inl n) : SlitSource c)) ''
        ((Subtype.val : ↥c.Np → Z) ⁻¹' rayZeroSection hN) := by
    ext a
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
  rw [hEq]
  exact hemb.isClosedMap _ hPre

private theorem slitBankSourceM_closed_of_ray
    {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    IsClosed (slitBankSourceM (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN)) := by
  let c := closedSlitCoverOfRayNeighborhood hN
  have hRclosed : IsClosed (rayZeroSection hN) := rayZeroSection_closed hN
  have hPre : IsClosed ((Subtype.val : ↥c.Nm → Z) ⁻¹' rayZeroSection hN) :=
    hRclosed.preimage continuous_subtypeVal
  have hemb : IsClosedEmbedding (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) :=
    IsClosedEmbedding.inr.comp IsClosedEmbedding.inr
  have hEq : slitBankSourceM c (rayZeroSection hN) =
      (fun n : ↥c.Nm => (Sum.inr (Sum.inr n) : SlitSource c)) ''
        ((Subtype.val : ↥c.Nm → Z) ⁻¹' rayZeroSection hN) := by
    ext a
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
  rw [hEq]
  exact hemb.isClosedMap _ hPre

theorem mem_slitBankSourceP_iff {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) {n : ↥c.Np} :
    (Sum.inr (Sum.inl n) : SlitSource c) ∈ slitBankSourceP c R ↔ (n : Z) ∈ R := by
  constructor
  · rintro ⟨n', hn', h⟩
    have : n' = n := by cases h; rfl
    subst this
    exact hn'
  · intro hn
    exact ⟨n, hn, rfl⟩

theorem mem_slitBankSourceM_iff {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) {n : ↥c.Nm} :
    (Sum.inr (Sum.inr n) : SlitSource c) ∈ slitBankSourceM c R ↔ (n : Z) ∈ R := by
  constructor
  · rintro ⟨n', hn', h⟩
    have : n' = n := by cases h; rfl
    subst this
    exact hn'
  · intro hn
    exact ⟨n, hn, rfl⟩

theorem not_mem_slitBankSourceP_inl {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) (o : ↥c.O) :
    (Sum.inl o : SlitSource c) ∉ slitBankSourceP c R := by
  rintro ⟨n, _, h⟩
  cases h

theorem not_mem_slitBankSourceM_inl {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) (o : ↥c.O) :
    (Sum.inl o : SlitSource c) ∉ slitBankSourceM c R := by
  rintro ⟨n, _, h⟩
  cases h

theorem not_mem_slitBankSourceP_inr_inr {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) (n : ↥c.Nm) :
    (Sum.inr (Sum.inr n) : SlitSource c) ∉ slitBankSourceP c R := by
  rintro ⟨n', _, h⟩
  cases h

theorem not_mem_slitBankSourceM_inr_inl {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) (n : ↥c.Np) :
    (Sum.inr (Sum.inl n) : SlitSource c) ∉ slitBankSourceM c R := by
  rintro ⟨n', _, h⟩
  cases h

theorem not_mem_Bsrc_inl {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) (o : ↥c.O) :
    (Sum.inl o : SlitSource c) ∉ slitBankSourceP c R ∪ slitBankSourceM c R := by
  rintro (h | h)
  · exact not_mem_slitBankSourceP_inl c R o h
  · exact not_mem_slitBankSourceM_inl c R o h

theorem not_mem_Bsrc_inr_inl_of_notMem {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) {n : ↥c.Np} (hn : (n : Z) ∉ R) :
    (Sum.inr (Sum.inl n) : SlitSource c) ∉ slitBankSourceP c R ∪ slitBankSourceM c R := by
  rintro (h | h)
  · exact hn ((mem_slitBankSourceP_iff c R).mp h)
  · exact not_mem_slitBankSourceM_inr_inl c R n h

theorem not_mem_Bsrc_inr_inr_of_notMem {Z : Type*} [TopologicalSpace Z]
    (c : ClosedSlitCover Z) (R : Set Z) {n : ↥c.Nm} (hn : (n : Z) ∉ R) :
    (Sum.inr (Sum.inr n) : SlitSource c) ∉ slitBankSourceP c R ∪ slitBankSourceM c R := by
  rintro (h | h)
  · exact not_mem_slitBankSourceP_inr_inr c R n h
  · exact hn ((mem_slitBankSourceM_iff c R).mp h)

theorem slitBankY_closed_of_rayNeighborhood
    {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    IsClosed (slitBankY (closedSlitCoverOfRayNeighborhood hN) (rayZeroSection hN)
      (rayZeroSection hN)) := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  let R := rayZeroSection hN
  let Bsrc : Set (SlitSource c) := slitBankSourceP c R ∪ slitBankSourceM c R
  have hBsrc_closed : IsClosed Bsrc :=
    (slitBankSourceP_closed_of_ray hN).union (slitBankSourceM_closed_of_ray hN)
  have hgen : ∀ a b : SlitSource c, SlitGen c a b → (a ∈ Bsrc ↔ b ∈ Bsrc) := by
    intro a b h
    have hnot : a ∉ Bsrc ∧ b ∉ Bsrc := by
      cases h with
      | O_Np o n hEq hp =>
          have hnoP : (n : Z) ∉ R := by
            intro hR
            have hoR : (o : Z) ∈ R := by rw [hEq]; exact hR
            exact ray_p_not_mem_bank_of_mem_Pp hN hoR (by dsimp [c]; exact hp)
          exact ⟨not_mem_Bsrc_inl c R o, not_mem_Bsrc_inr_inl_of_notMem c R hnoP⟩
      | Np_O o n hEq hp =>
          have hnoP : (n : Z) ∉ R := by
            intro hR
            have hoR : (o : Z) ∈ R := by rw [hEq]; exact hR
            exact ray_p_not_mem_bank_of_mem_Pp hN hoR (by dsimp [c]; exact hp)
          exact ⟨not_mem_Bsrc_inr_inl_of_notMem c R hnoP, not_mem_Bsrc_inl c R o⟩
      | O_Nm o n hEq hp =>
          have hnoM : (n : Z) ∉ R := by
            intro hR
            have hoR : (o : Z) ∈ R := by rw [hEq]; exact hR
            exact ray_p_not_mem_bank_of_mem_Pm hN hoR (by dsimp [c]; exact hp)
          exact ⟨not_mem_Bsrc_inl c R o, not_mem_Bsrc_inr_inr_of_notMem c R hnoM⟩
      | Nm_O o n hEq hp =>
          have hnoM : (n : Z) ∉ R := by
            intro hR
            have hoR : (o : Z) ∈ R := by rw [hEq]; exact hR
            exact ray_p_not_mem_bank_of_mem_Pm hN hoR (by dsimp [c]; exact hp)
          exact ⟨not_mem_Bsrc_inr_inr_of_notMem c R hnoM, not_mem_Bsrc_inl c R o⟩
    exact ⟨fun ha => (hnot.1 ha).elim, fun hb => (hnot.2 hb).elim⟩
  have hEquiv : ∀ a b : SlitSource c,
      Relation.EqvGen (SlitGen c) a b → (a ∈ Bsrc ↔ b ∈ Bsrc) := by
    intro a b h
    induction h with
    | rel a b h => exact hgen a b h
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hpre : (slitMk c) ⁻¹' (slitMk c '' Bsrc) = Bsrc := by
    ext a
    constructor
    · intro ha
      rw [Set.mem_preimage] at ha
      obtain ⟨b, hb, hba⟩ := ha
      exact (hEquiv a b (Quotient.exact hba.symm)).mpr hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  have hclosed_pre : IsClosed ((slitMk c) ⁻¹' (slitMk c '' Bsrc)) := by
    rw [hpre]
    exact hBsrc_closed
  exact (isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage).mp hclosed_pre

/-- **`SlitCutData` from a product neighbourhood.** `rayCutDataOfRayNeighborhood` marks the two
banks as the two copies of the zero section `rayZeroSection hN` in `Np` and `Nm`, and takes
`R = rayZeroSection hN`. All four geometric fields are proved:
* `hbank_closed`: the bank set in `SlitY` is closed (`slitBankY_closed_of_rayNeighborhood`);
* `hbank_q_sub_R`: the banks fold into the zero section;
* `hRayInB`: every point over the ray lies in the cut boundary;
* `hOffEq`: case analysis on the three pieces `O, Np, Nm`: equal pieces fold equally; `O ~ Np`
  (resp. `O ~ Nm`) with `z ∉ bd` forces the outer seam `s = 1` (resp. `s = -1`), so the seam
  generator applies; `Np ~ Nm` forces the folded point into `rayZeroSection`, contradicting
  `z ∉ R`. -/
@[expose]
def rayCutDataOfRayNeighborhood {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) (hbd : IsClosed bd) :
    SlitCutData (closedSlitCoverOfRayNeighborhood hN) bd (rayZeroSection hN) := by
  classical
  let c := closedSlitCoverOfRayNeighborhood hN
  refine
    { bankP := rayZeroSection hN
      bankM := rayZeroSection hN
      hbd := hbd
      hbank_closed := ?_
      hbank_q_sub_R := ?_
      hRayInB := ?_
      hOffEq := ?_ }
  · -- The two bank-source sets are closed and saturated; quotient by `slitMk` preserves
    -- closedness of saturated sets.
    exact slitBankY_closed_of_rayNeighborhood hN
  · intro y hy
    rcases hy with ⟨y', hy', rfl⟩
    rcases hy' with ⟨a, ha, rfl⟩
    rcases ha with hP | hM
    · rcases hP with ⟨n, hnR, rfl⟩
      simpa [c, slitQ_slitMk, slitFold] using hnR
    · rcases hM with ⟨n, hnR, rfl⟩
      simpa [c, slitQ_slitMk, slitFold] using hnR
  · intro y hy
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
    have hy' : slitQ c (slitMk c a) ∈ rayZeroSection hN := hy
    have hfoldR : slitFold c a ∈ rayZeroSection hN := by
      simpa [slitQ_slitMk] using hy'
    rcases hfoldR with ⟨hzN, hs0⟩
    rcases a with o | (n | m)
    · -- `a` is in `O`; `z = o` is in `N` with `s = 0` and not in `interior N`. But
      -- `s = 0` lies in `(-1,1)`, so `hinterior` puts it in `interior N`: contradiction.
      have ho_not_int : (o : Z) ∉ interior hN.N := by
        have h := o.property
        rw [mem_O_iff] at h
        exact h
      have hzN' : (o : Z) ∈ hN.N := by simpa [slitFold, Sum.elim] using hzN
      have hs0' : ((hN.e ⟨(o : Z), hzN'⟩).2 : ℝ) = 0 := by
        simpa [slitFold, Sum.elim] using hs0
      exact (ho_not_int ((hN.hinterior (o : Z) hzN').mpr
        ⟨by rw [hs0']; norm_num, by rw [hs0']; norm_num⟩)).elim
    · -- `a` is in `Np`; `z = n` lies in the zero section, hence in `bankP`.
      have hzN' : (n : Z) ∈ hN.N := by simpa [slitFold, Sum.elim] using hzN
      have hs0' : ((hN.e ⟨(n : Z), hzN'⟩).2 : ℝ) = 0 := by
        simpa [slitFold, Sum.elim] using hs0
      have hnR : (n : Z) ∈ rayZeroSection hN := ⟨hzN', hs0'⟩
      refine Or.inr ⟨Sum.inr (Sum.inl n), Or.inl ?_, rfl⟩
      exact ⟨n, hnR, rfl⟩
    · -- `a` is in `Nm`; symmetric.
      have hzN' : (m : Z) ∈ hN.N := by simpa [slitFold, Sum.elim] using hzN
      have hs0' : ((hN.e ⟨(m : Z), hzN'⟩).2 : ℝ) = 0 := by
        simpa [slitFold, Sum.elim] using hs0
      have hmR : (m : Z) ∈ rayZeroSection hN := ⟨hzN', hs0'⟩
      refine Or.inr ⟨Sum.inr (Sum.inr m), Or.inr ?_, rfl⟩
      exact ⟨m, hmR, rfl⟩
  · -- Off-`bd`/off-ray injectivity: case analysis on the three source pieces.
    intro a b hfold hzbd hzR
    -- Useful conversion of `bd`/`R` non-membership between `slitFold` and the point.
    have hONp : ∀ (o : ↥c.O) (n : ↥c.Np), (o : Z) = (n : Z) →
        (o : Z) ∉ bd → (o : Z) ∉ rayZeroSection hN →
        slitMk c (Sum.inl o) = slitMk c (Sum.inr (Sum.inl n)) := by
      intro o n hEq _ _
      have ho_not_int : (o : Z) ∉ interior hN.N := by
        have h := o.property
        rw [mem_O_iff] at h
        exact h
      have hn_mem := n.property
      rw [mem_Np_iff] at hn_mem
      rcases hn_mem with ⟨hnN, hs_nonneg⟩
      have hs_le_one : ((hN.e ⟨(n : Z), hnN⟩).2 : ℝ) ≤ 1 :=
        (hN.e ⟨(n : Z), hnN⟩).2.property.2
      have hs_eq_one : ((hN.e ⟨(n : Z), hnN⟩).2 : ℝ) = 1 := by
        by_contra hsne
        have hslt : ((hN.e ⟨(n : Z), hnN⟩).2 : ℝ) < 1 := lt_of_le_of_ne hs_le_one hsne
        have hnotint : (n : Z) ∉ interior hN.N := by
          rw [← hEq]
          exact ho_not_int
        rw [hN.hinterior (n : Z) hnN] at hnotint
        have hs_gt_neg : -1 < ((hN.e ⟨(n : Z), hnN⟩).2 : ℝ) := by linarith
        exact hnotint ⟨hs_gt_neg, hslt⟩
      have hoN : (o : Z) ∈ hN.N := by rw [hEq]; exact hnN
      have hPp : (o : Z) ∈ c.Pp := by
        rw [mem_Pp_iff]
        refine ⟨hoN, ?_⟩
        have hsub : (⟨(o : Z), hoN⟩ : ↥hN.N) = ⟨(n : Z), hnN⟩ := Subtype.ext hEq
        rw [hsub]
        exact hs_eq_one
      -- the generator needs `(o : Z) = (n : Z)`; `hEq` has this orientation
      exact Quotient.sound (Relation.EqvGen.rel _ _ (SlitGen.O_Np o n hEq hPp))
    have hONm : ∀ (o : ↥c.O) (m : ↥c.Nm), (o : Z) = (m : Z) →
        (o : Z) ∉ bd → (o : Z) ∉ rayZeroSection hN →
        slitMk c (Sum.inl o) = slitMk c (Sum.inr (Sum.inr m)) := by
      intro o m hEq _ _
      have ho_not_int : (o : Z) ∉ interior hN.N := by
        have h := o.property
        rw [mem_O_iff] at h
        exact h
      have hm_mem := m.property
      rw [mem_Nm_iff] at hm_mem
      rcases hm_mem with ⟨hmN, hs_nonpos⟩
      have hs_ge_neg : -1 ≤ ((hN.e ⟨(m : Z), hmN⟩).2 : ℝ) :=
        (hN.e ⟨(m : Z), hmN⟩).2.property.1
      have hs_eq_neg : ((hN.e ⟨(m : Z), hmN⟩).2 : ℝ) = -1 := by
        by_contra hsne
        have hsgt : -1 < ((hN.e ⟨(m : Z), hmN⟩).2 : ℝ) :=
          lt_of_le_of_ne hs_ge_neg (Ne.symm hsne)
        have hnotint : (m : Z) ∉ interior hN.N := by
          rw [← hEq]
          exact ho_not_int
        rw [hN.hinterior (m : Z) hmN] at hnotint
        have hslt_one : ((hN.e ⟨(m : Z), hmN⟩).2 : ℝ) < 1 := by linarith
        exact hnotint ⟨hsgt, hslt_one⟩
      have hoN : (o : Z) ∈ hN.N := by rw [hEq]; exact hmN
      have hPm : (o : Z) ∈ c.Pm := by
        rw [mem_Pm_iff]
        refine ⟨hoN, ?_⟩
        have hsub : (⟨(o : Z), hoN⟩ : ↥hN.N) = ⟨(m : Z), hmN⟩ := Subtype.ext hEq
        rw [hsub]
        exact hs_eq_neg
      exact Quotient.sound (Relation.EqvGen.rel _ _ (SlitGen.O_Nm o m hEq hPm))
    rcases a with o | n | m <;> rcases b with o' | n' | m'
    · -- O / O
      have hval : (o : Z) = (o' : Z) := hfold
      have hsub : o = o' := Subtype.ext hval
      rw [hsub]
    · -- O / Np
      exact hONp o n' hfold (by simpa [slitFold, Sum.elim] using hzbd)
        (by simpa [slitFold, Sum.elim] using hzR)
    · -- O / Nm
      exact hONm o m' hfold (by simpa [slitFold, Sum.elim] using hzbd)
        (by simpa [slitFold, Sum.elim] using hzR)
    · -- Np / O
      have hfold' : (o' : Z) = (n : Z) := hfold.symm
      have hzbd' : (o' : Z) ∉ bd := by
        rw [hfold']
        simpa [slitFold, Sum.elim] using hzbd
      have hzR' : (o' : Z) ∉ rayZeroSection hN := by
        rw [hfold']
        simpa [slitFold, Sum.elim] using hzR
      exact (hONp o' n hfold' hzbd' hzR').symm
    · -- Np / Np
      have hval : (n : Z) = (n' : Z) := hfold
      have hsub : n = n' := Subtype.ext hval
      rw [hsub]
    · -- Np / Nm
      have hn_mem := n.property
      rw [mem_Np_iff] at hn_mem
      rcases hn_mem with ⟨hnN, hs_nonneg⟩
      have hm_mem := m'.property
      rw [mem_Nm_iff] at hm_mem
      rcases hm_mem with ⟨hmN, hs_nonpos⟩
      have hzN_eq : (n : Z) = (m' : Z) := hfold
      have hs_eq_zero : ((hN.e ⟨(n : Z), hnN⟩).2 : ℝ) = 0 := by
        have hEqN : (⟨(n : Z), hnN⟩ : ↥hN.N) = ⟨(m' : Z), hmN⟩ := Subtype.ext hzN_eq
        have hle : ((hN.e ⟨(n : Z), hnN⟩).2 : ℝ) ≤ 0 := by
          rw [hEqN]
          exact hs_nonpos
        exact le_antisymm hle hs_nonneg
      have hRmem : (n : Z) ∈ rayZeroSection hN := ⟨hnN, hs_eq_zero⟩
      have hzR' : (n : Z) ∉ rayZeroSection hN := by
        simpa [slitFold, Sum.elim] using hzR
      exact (hzR' hRmem).elim
    · -- Nm / O
      have hfold' : (o' : Z) = (m : Z) := hfold.symm
      have hzbd' : (o' : Z) ∉ bd := by
        rw [hfold']
        simpa [slitFold, Sum.elim] using hzbd
      have hzR' : (o' : Z) ∉ rayZeroSection hN := by
        rw [hfold']
        simpa [slitFold, Sum.elim] using hzR
      exact (hONm o' m hfold' hzbd' hzR').symm
    · -- Nm / Np
      have hn_mem := n'.property
      rw [mem_Np_iff] at hn_mem
      rcases hn_mem with ⟨hnN, hs_nonneg⟩
      have hm_mem := m.property
      rw [mem_Nm_iff] at hm_mem
      rcases hm_mem with ⟨hmN, hs_nonpos⟩
      have hzN_eq : (m : Z) = (n' : Z) := hfold
      have hs_eq_zero : ((hN.e ⟨(m : Z), hmN⟩).2 : ℝ) = 0 := by
        have hEqN : (⟨(m : Z), hmN⟩ : ↥hN.N) = ⟨(n' : Z), hnN⟩ := Subtype.ext hzN_eq
        have hle : ((hN.e ⟨(m : Z), hmN⟩).2 : ℝ) ≤ 0 := hs_nonpos
        have hge : 0 ≤ ((hN.e ⟨(m : Z), hmN⟩).2 : ℝ) := by
          rw [hEqN]
          exact hs_nonneg
        exact le_antisymm hle hge
      have hRmem : (m : Z) ∈ rayZeroSection hN := ⟨hmN, hs_eq_zero⟩
      have hzR' : (m : Z) ∉ rayZeroSection hN := by
        simpa [slitFold, Sum.elim] using hzR
      exact (hzR' hRmem).elim
    · -- Nm / Nm
      have hval : (m : Z) = (m' : Z) := hfold
      have hsub : m = m' := Subtype.ext hval
      rw [hsub]

/-! ### Membership of the source pieces in `Bsrc` -/

/-! ## 6. Theta/banks on the cut boundary -/

/-- Intended bank coordinate: `0` on the `Np`-copy of the zero section, `1` on the `Nm`-copy.
Because the boundary loop starts and ends at `p`, both values map under `gamma` to `p`, which is
what makes `factorsThrough_q` hold on the two banks over the ray. -/
@[expose]
noncomputable def bankTheta (b : Bool) : I := if b then 0 else 1

lemma bankTheta_zero : bankTheta true = 0 := rfl
lemma bankTheta_one : bankTheta false = 1 := rfl

/-- The boundary loop values at the two bank coordinates are the basepoint `p`. -/
theorem bankTheta_gamma_eq {X : Type*} [TopologicalSpace X] {bd : Set X} {p : X}
    (L : BoundaryLoopWithBasepoint X bd p) :
    (L.P.gamma (bankTheta true) : X) = p ∧ (L.P.gamma (bankTheta false) : X) = p := by
  constructor
  · simpa [bankTheta] using L.gamma_zero
  · have h := L.P.gamma_zero_eq_one
    have : (L.P.gamma 1 : X) = p := by
      rw [← h]
      exact L.gamma_zero
    simpa [bankTheta] using this

/-- The boundary coordinate on `bd \ {p}` chosen from `exists_boundaryTheta`. -/
noncomputable def boundaryTheta {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X}
    {p : X} (L : BoundaryLoopWithBasepoint X bd p) :
    C(↥{b : bd | b ≠ ⟨p, L.hp⟩}, I) :=
  Classical.choose (exists_boundaryTheta L)

theorem boundaryTheta_spec {X : Type*} [TopologicalSpace X] [T2Space X] {bd : Set X}
    {p : X} (L : BoundaryLoopWithBasepoint X bd p)
    (b : ↥{b : bd | b ≠ ⟨p, L.hp⟩}) :
    (L.P.gamma (boundaryTheta L b) : bd) = b :=
  Classical.choose_spec (exists_boundaryTheta L) b

theorem gamma_one_eq_base {X : Type*} [TopologicalSpace X] {bd : Set X} {p : X}
    (L : BoundaryLoopWithBasepoint X bd p) : (L.P.gamma 1 : X) = p := by
  have h := L.P.gamma_zero_eq_one
  rw [← h]
  exact L.gamma_zero

theorem gamma_zero_ne_infty {Z : Type*} [TopologicalSpace Z] {p : Z}
    (γ : Path (p : OnePoint Z) ∞) :
    (γ 0 : OnePoint Z) ≠ ∞ := by
  have h : (γ 0 : OnePoint Z) = (p : OnePoint Z) := γ.source
  rw [h]
  exact OnePoint.coe_ne_infty p

theorem gamma_zero_eq_base {Z : Type*} [TopologicalSpace Z] {p : Z}
    (γ : Path (p : OnePoint Z) ∞) :
    onePointToZ (γ 0) (gamma_zero_ne_infty γ) = p := by
  apply OnePoint.coe_eq_coe.mp
  rw [onePointToZ_coe]
  exact γ.source

theorem rayZeroSection_eq_p_of_mem_bd {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (hray_bd : ∀ (t : I) (ht : (γ t : OnePoint Z) ≠ ∞), onePointToZ (γ t) ht ∈ bd → t = 0) {z : Z}
    (hzR : z ∈ rayZeroSection hN) (hzbd : z ∈ bd) : z = p := by
  rcases hzR with ⟨hzN, hs0⟩
  obtain ⟨t, htz⟩ := hN.hzero_eq_ray z hzN hs0
  have htfin : (γ t : OnePoint Z) ≠ ∞ := by
    rw [htz]
    exact OnePoint.coe_ne_infty z
  have htzZ : onePointToZ (γ t) htfin = z := by
    apply OnePoint.coe_eq_coe.mp
    rw [onePointToZ_coe]
    exact htz
  have ht0 : t = (0 : I) := hray_bd t htfin (by rw [htzZ]; exact hzbd)
  apply OnePoint.coe_eq_coe.mp
  rw [← htz, ht0]
  exact γ.source

/-! ### Edge points and raw edge-limit conditions -/

/-- Target coordinates of the `Np` edge `t = 0`, `s ∈ [0,1]`. -/
@[expose]
def slitEdgeTarget (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) :=
  (⟨0, ⟨le_rfl, zero_lt_one⟩⟩, ⟨s, ⟨by linarith, hs1⟩⟩)

/-- Target coordinates of the `Nm` edge `t = 0`, `s = -r`, `r ∈ [0,1]`. -/
@[expose]
def slitEdgeTargetNeg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) :=
  (⟨0, ⟨le_rfl, zero_lt_one⟩⟩, ⟨-r, ⟨by linarith, by linarith⟩⟩)

/-- The point of `Z` at parameter `s ∈ [0,1]` on the `Np` edge `t = 0` of the product
neighbourhood. -/
@[expose]
noncomputable def edgePointNp {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Z :=
  (hN.e.symm (slitEdgeTarget s hs0 hs1)).val

/-- The point of `Z` at parameter `r ∈ [0,1]` (`s = -r`) on the `Nm` edge `t = 0` of the product
neighbourhood. -/
@[expose]
noncomputable def edgePointNm {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Z :=
  (hN.e.symm (slitEdgeTargetNeg r hr0 hr1)).val

theorem e_edgePointNp {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hN.e ⟨edgePointNp hN s hs0 hs1,
      (hN.e.symm (slitEdgeTarget s hs0 hs1)).property⟩ = slitEdgeTarget s hs0 hs1 := by
  simp [edgePointNp]

theorem e_edgePointNm {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    hN.e ⟨edgePointNm hN r hr0 hr1,
      (hN.e.symm (slitEdgeTargetNeg r hr0 hr1)).property⟩ =
        slitEdgeTargetNeg r hr0 hr1 := by
  simp [edgePointNm]

theorem edgePointNp_mem_bd {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : edgePointNp hN s hs0 hs1 ∈ bd := by
  apply hN.hboundary _ ((hN.e.symm (slitEdgeTarget s hs0 hs1)).property)
  simp [slitEdgeTarget]

theorem edgePointNm_mem_bd {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : edgePointNm hN r hr0 hr1 ∈ bd := by
  apply hN.hboundary _ ((hN.e.symm (slitEdgeTargetNeg r hr0 hr1)).property)
  simp [slitEdgeTargetNeg]

theorem edgePointNp_ne_p {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) : edgePointNp hN s hs0.le hs1 ≠ p := by
  intro h
  have hsub : (⟨edgePointNp hN s hs0.le hs1,
      (hN.e.symm (slitEdgeTarget s hs0.le hs1)).property⟩ : ↥hN.N) =
      ⟨p, hN.hbase_mem⟩ := Subtype.ext h
  have heq := congrArg hN.e hsub
  rw [e_edgePointNp, hN.hbase_coord] at heq
  have hs : s = 0 := by
    have := congrArg (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) => (q.2 : ℝ)) heq
    simpa [slitEdgeTarget] using this
  linarith

theorem edgePointNm_ne_p {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) : edgePointNm hN r hr0.le hr1 ≠ p := by
  intro h
  have hsub : (⟨edgePointNm hN r hr0.le hr1,
      (hN.e.symm (slitEdgeTargetNeg r hr0.le hr1)).property⟩ : ↥hN.N) =
      ⟨p, hN.hbase_mem⟩ := Subtype.ext h
  have heq := congrArg hN.e hsub
  rw [e_edgePointNm, hN.hbase_coord] at heq
  have hr : r = 0 := by
    have := congrArg (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) => (q.2 : ℝ)) heq
    simpa [slitEdgeTargetNeg] using this
  linarith

theorem p_mem_interior_of_rayNeighborhood {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    p ∈ interior hN.N := by
  have hs : ((hN.e ⟨p, hN.hbase_mem⟩).2 : ℝ) = 0 := by
    have h := congrArg (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) => (q.2 : ℝ))
      hN.hbase_coord
    simpa using h
  rw [hN.hinterior p hN.hbase_mem]
  constructor <;> rw [hs] <;> norm_num

theorem p_not_mem_O {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    p ∉ (closedSlitCoverOfRayNeighborhood hN).O := by
  rw [mem_O_iff, not_not]
  exact p_mem_interior_of_rayNeighborhood hN

theorem edgePointNp_mem_Np {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    edgePointNp hN s hs0 hs1 ∈ (closedSlitCoverOfRayNeighborhood hN).Np := by
  rw [mem_Np_iff]
  refine ⟨(hN.e.symm (slitEdgeTarget s hs0 hs1)).property, ?_⟩
  have h : ((hN.e ⟨edgePointNp hN s hs0 hs1,
      (hN.e.symm (slitEdgeTarget s hs0 hs1)).property⟩).2 : ℝ) = s := by
    have h := congrArg (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) => (q.2 : ℝ))
      (e_edgePointNp hN s hs0 hs1)
    simpa [slitEdgeTarget] using h
  rw [h]
  exact hs0

theorem edgePointNm_mem_Nm {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    edgePointNm hN r hr0 hr1 ∈ (closedSlitCoverOfRayNeighborhood hN).Nm := by
  rw [mem_Nm_iff]
  refine ⟨(hN.e.symm (slitEdgeTargetNeg r hr0 hr1)).property, ?_⟩
  have h : ((hN.e ⟨edgePointNm hN r hr0 hr1,
      (hN.e.symm (slitEdgeTargetNeg r hr0 hr1)).property⟩).2 : ℝ) = -r := by
    have h := congrArg (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) => (q.2 : ℝ))
      (e_edgePointNm hN r hr0 hr1)
    simpa [slitEdgeTargetNeg] using h
  rw [h]
  linarith

/-- Boundary coordinate at the `Np` edge point `s > 0`. -/
@[expose]
noncomputable def edgeThetaNp {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) : I :=
  boundaryTheta L
    ⟨⟨edgePointNp hN s hs0.le hs1, edgePointNp_mem_bd hN s hs0.le hs1⟩,
      by
        intro h
        exact edgePointNp_ne_p hN s hs0 hs1 (congrArg Subtype.val h)⟩

/-- Boundary coordinate at the `Nm` edge point `r > 0` (`s = -r`). -/
@[expose]
noncomputable def edgeThetaNm {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) : I :=
  boundaryTheta L
    ⟨⟨edgePointNm hN r hr0.le hr1, edgePointNm_mem_bd hN r hr0.le hr1⟩,
      by
        intro h
        exact edgePointNm_ne_p hN r hr0 hr1 (congrArg Subtype.val h)⟩

/-- Totalized `Np`-edge coordinate: `edgeThetaNp` on `(0,1]`, and `0` otherwise. -/
@[expose]
noncomputable def edgeThetaNpFun {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) : ℝ → I := fun s =>
  if hs : 0 < s ∧ s ≤ 1 then edgeThetaNp hN L s hs.1 hs.2 else 0

/-- Totalized `Nm`-edge coordinate: `edgeThetaNm` on `(0,1]`, and `1` otherwise. -/
@[expose]
noncomputable def edgeThetaNmFun {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) : ℝ → I := fun r =>
  if hr : 0 < r ∧ r ≤ 1 then edgeThetaNm hN L r hr.1 hr.2 else 1

/-- Interval form of the `Np`-edge coordinate on `[0,1]`, with the bank value `0` at the endpoint
`0`. Its continuity at `0` is the `EdgeLimitMatch` condition on the `Np` edge. -/
@[expose]
noncomputable def edgeThetaNpInterval {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) (s : ↥(Icc (0 : ℝ) 1)) : I :=
  if hs : 0 < (s : ℝ) then edgeThetaNp hN L s.val hs s.property.2 else 0

/-- Interval form of the `Nm`-edge coordinate on `[0,1]`, with the bank value `1` at the endpoint
`0`. Its continuity at `0` is the `EdgeLimitMatch` condition on the `Nm` edge. -/
@[expose]
noncomputable def edgeThetaNmInterval {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) (r : ↥(Icc (0 : ℝ) 1)) : I :=
  if hr : 0 < (r : ℝ) then edgeThetaNm hN L r.val hr r.property.2 else 1

lemma edgeThetaNpInterval_eq_fun {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) (s : ↥(Icc (0 : ℝ) 1)) :
    edgeThetaNpInterval hN L s = edgeThetaNpFun hN L s.val := by
  unfold edgeThetaNpInterval edgeThetaNpFun
  by_cases hs : 0 < (s : ℝ)
  · simp [hs, s.property.2]
  · simp [hs]

lemma edgeThetaNmInterval_eq_fun {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) (r : ↥(Icc (0 : ℝ) 1)) :
    edgeThetaNmInterval hN L r = edgeThetaNmFun hN L r.val := by
  unfold edgeThetaNmInterval edgeThetaNmFun
  by_cases hr : 0 < (r : ℝ)
  · simp [hr, r.property.2]
  · simp [hr]

/-- **Raw edge-limit conditions.** As the `Np` edge approaches `p` (`s → 0+`), the boundary
coordinate tends to `0`; on the `Nm` edge (`s = -r → 0-`) it tends to `1`. Together with the
closed map property of `slitMk` these are expected to imply continuity of `thetaSrc` on `Bsrc`;
the closed-cover gluing from `EdgeLimitMatch` to `hEdgeMatch` is proved in
`TauCeti.Topology.Retraction.EdgeLimitContinuity` (`continuous_thetaSrc_of_edgeLimitMatch`);
`cutPresentation_of_rayNeighborhood_of_edgeLimit` there takes `EdgeLimitMatch` directly, while the
older `cutPresentation_of_rayNeighborhood_of_edgeMatch` keeps the source-level hypothesis. -/
structure EdgeLimitMatch {Z : Type*} [TopologicalSpace Z] [T2Space Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (L : BoundaryLoopWithBasepoint Z bd p) : Prop where
  hNp : Tendsto (edgeThetaNpFun hN L) (𝓝[>] (0 : ℝ)) (𝓝 (0 : I))
  hNm : Tendsto (edgeThetaNmFun hN L) (𝓝[>] (0 : ℝ)) (𝓝 (1 : I))

/-- The `Np` edge point as a continuous function of `s ∈ [0,1]`. -/
noncomputable def edgePointNpMap {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    ↥(Icc (0 : ℝ) 1) → Z :=
  fun s => edgePointNp hN s.val s.property.1 s.property.2

theorem continuous_edgePointNpMap {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    Continuous (edgePointNpMap hN) := by
  let τ : ↥(Icc (0 : ℝ) 1) → ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) := fun s =>
    (⟨0, ⟨le_rfl, zero_lt_one⟩⟩, ⟨(s : ℝ), ⟨by linarith [s.property.1], s.property.2⟩⟩)
  have hτ : Continuous τ := by
    apply continuous_const.prodMk
    exact (continuous_subtypeVal : Continuous fun s : ↥(Icc (0 : ℝ) 1) => (s : ℝ)).subtype_mk _
  have hEq : edgePointNpMap hN = fun s => (hN.e.symm (τ s)).val := by
    funext s
    rfl
  rw [hEq]
  exact continuous_subtypeVal.comp (hN.e.symm.continuous.comp hτ)

theorem edgePointNpMap_mem_bd {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (s : ↥(Icc (0 : ℝ) 1)) : edgePointNpMap hN s ∈ bd :=
  edgePointNp_mem_bd hN s.val s.property.1 s.property.2

theorem edgePointNpMap_ne_p {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (s : ↥(Icc (0 : ℝ) 1)) (hs : 0 < (s : ℝ)) : edgePointNpMap hN s ≠ p :=
  edgePointNp_ne_p hN s.val hs s.property.2

theorem continuousAt_edgeThetaNpInterval_of_pos {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (s₀ : ↥(Icc (0 : ℝ) 1)) (hs₀ : 0 < (s₀ : ℝ)) :
    ContinuousAt (edgeThetaNpInterval hN L) s₀ := by
  let U : Set ↥(Icc (0 : ℝ) 1) := {s | 0 < (s : ℝ)}
  have hUopen : IsOpen U :=
    isOpen_lt continuous_const
      (continuous_subtypeVal : Continuous fun s : ↥(Icc (0 : ℝ) 1) => (s : ℝ))
  let φ : ↥U → ↥{b : bd | b ≠ ⟨p, L.hp⟩} := fun s =>
    ⟨⟨edgePointNpMap hN s.val, edgePointNpMap_mem_bd hN s.val⟩, by
      intro h
      exact edgePointNpMap_ne_p hN s.val s.property (congrArg Subtype.val h)⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_edgePointNpMap hN).comp continuous_subtypeVal
  have hcontU : ContinuousOn (edgeThetaNpInterval hN L) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (fun s : ↥U => boundaryTheta L (φ s)) :=
      (boundaryTheta L).continuous.comp hφ
    convert hcomp using 1
    funext s
    dsimp only [Set.domRestrict]
    unfold edgeThetaNpInterval edgeThetaNp
    have hs : 0 < (((s : ↥U) : ↥(Icc (0 : ℝ) 1)) : ℝ) := s.property
    rw [dite_eq_left hs]
    rfl
  exact hcontU.continuousAt (hUopen.mem_nhds hs₀)

theorem tendsto_edgeThetaNpInterval_zero {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (hEdge : EdgeLimitMatch hN L) :
    Tendsto (edgeThetaNpInterval hN L)
      (𝓝[≠] (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1))) (𝓝 (0 : I)) := by
  let a : ↥(Icc (0 : ℝ) 1) := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hval : Tendsto (Subtype.val : ↥(Icc (0 : ℝ) 1) → ℝ) (𝓝[{a}ᶜ] a)
      (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [a] using
        (continuous_subtypeVal.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := a) (s := {a}ᶜ)] with s hs
      have hne : (s : ℝ) ≠ 0 := by
        intro h
        exact (show s ≠ a from hs) (Subtype.ext h)
      exact lt_of_le_of_ne s.property.1 (Ne.symm hne)
  have hcomp : Tendsto (fun s : ↥(Icc (0 : ℝ) 1) => edgeThetaNpFun hN L s.val)
      (𝓝[{a}ᶜ] a) (𝓝 (0 : I)) :=
    hEdge.hNp.comp hval
  have hEq : (fun s : ↥(Icc (0 : ℝ) 1) => edgeThetaNpFun hN L s.val) =
      edgeThetaNpInterval hN L := by
    funext s
    exact (edgeThetaNpInterval_eq_fun hN L s).symm
  rw [hEq] at hcomp
  exact hcomp

theorem continuous_edgeThetaNpInterval {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (hEdge : EdgeLimitMatch hN L) : Continuous (edgeThetaNpInterval hN L) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : 0 < (s : ℝ)
  · exact continuousAt_edgeThetaNpInterval_of_pos hN L s hs
  · have hs0 : (s : ℝ) = 0 := le_antisymm (not_lt.mp hs) s.property.1
    have hsa : s = (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1)) := Subtype.ext hs0
    rw [hsa]
    rw [continuousAt_iff_punctured_nhds]
    have h0 : edgeThetaNpInterval hN L (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1)) = 0 := by
      simp [edgeThetaNpInterval]
    rw [h0]
    exact tendsto_edgeThetaNpInterval_zero hN L hEdge

/-- The `Nm` edge point as a continuous function of `r ∈ [0,1]`. -/
noncomputable def edgePointNmMap {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    ↥(Icc (0 : ℝ) 1) → Z :=
  fun r => edgePointNm hN r.val r.property.1 r.property.2

theorem continuous_edgePointNmMap {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ) :
    Continuous (edgePointNmMap hN) := by
  let τ : ↥(Icc (0 : ℝ) 1) → ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) := fun r =>
    (⟨0, ⟨le_rfl, zero_lt_one⟩⟩, ⟨-(r : ℝ), ⟨by linarith [r.property.2], by linarith [r.property.1]⟩⟩)
  have hτ : Continuous τ := by
    apply continuous_const.prodMk
    have hval : Continuous (fun r : ↥(Icc (0 : ℝ) 1) => -(r : ℝ)) :=
      continuous_neg.comp (continuous_subtypeVal : Continuous fun r : ↥(Icc (0 : ℝ) 1) => (r : ℝ))
    exact hval.subtype_mk _
  have hEq : edgePointNmMap hN = fun r => (hN.e.symm (τ r)).val := by
    funext r
    rfl
  rw [hEq]
  exact continuous_subtypeVal.comp (hN.e.symm.continuous.comp hτ)

theorem edgePointNmMap_mem_bd {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (r : ↥(Icc (0 : ℝ) 1)) : edgePointNmMap hN r ∈ bd :=
  edgePointNm_mem_bd hN r.val r.property.1 r.property.2

theorem edgePointNmMap_ne_p {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}
    {γ : Path (p : OnePoint Z) ∞} (hN : RayProductNeighborhood Z bd γ)
    (r : ↥(Icc (0 : ℝ) 1)) (hr : 0 < (r : ℝ)) : edgePointNmMap hN r ≠ p :=
  edgePointNm_ne_p hN r.val hr r.property.2

theorem continuousAt_edgeThetaNmInterval_of_pos {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (r₀ : ↥(Icc (0 : ℝ) 1)) (hr₀ : 0 < (r₀ : ℝ)) :
    ContinuousAt (edgeThetaNmInterval hN L) r₀ := by
  let U : Set ↥(Icc (0 : ℝ) 1) := {r | 0 < (r : ℝ)}
  have hUopen : IsOpen U :=
    isOpen_lt continuous_const
      (continuous_subtypeVal : Continuous fun r : ↥(Icc (0 : ℝ) 1) => (r : ℝ))
  let φ : ↥U → ↥{b : bd | b ≠ ⟨p, L.hp⟩} := fun r =>
    ⟨⟨edgePointNmMap hN r.val, edgePointNmMap_mem_bd hN r.val⟩, by
      intro h
      exact edgePointNmMap_ne_p hN r.val r.property (congrArg Subtype.val h)⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_edgePointNmMap hN).comp continuous_subtypeVal
  have hcontU : ContinuousOn (edgeThetaNmInterval hN L) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (fun s : ↥U => boundaryTheta L (φ s)) :=
      (boundaryTheta L).continuous.comp hφ
    convert hcomp using 1
    funext r
    dsimp only [Set.domRestrict]
    unfold edgeThetaNmInterval edgeThetaNm
    have hr : 0 < (((r : ↥U) : ↥(Icc (0 : ℝ) 1)) : ℝ) := r.property
    rw [dite_eq_left hr]
    rfl
  exact hcontU.continuousAt (hUopen.mem_nhds hr₀)

theorem tendsto_edgeThetaNmInterval_zero {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (hEdge : EdgeLimitMatch hN L) :
    Tendsto (edgeThetaNmInterval hN L)
      (𝓝[≠] (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1))) (𝓝 (1 : I)) := by
  let a : ↥(Icc (0 : ℝ) 1) := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hval : Tendsto (Subtype.val : ↥(Icc (0 : ℝ) 1) → ℝ) (𝓝[{a}ᶜ] a)
      (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa [a] using
        (continuous_subtypeVal.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := a) (s := {a}ᶜ)] with s hs
      have hne : (s : ℝ) ≠ 0 := by
        intro h
        exact (show s ≠ a from hs) (Subtype.ext h)
      exact lt_of_le_of_ne s.property.1 (Ne.symm hne)
  have hcomp : Tendsto (fun s : ↥(Icc (0 : ℝ) 1) => edgeThetaNmFun hN L s.val)
      (𝓝[{a}ᶜ] a) (𝓝 (1 : I)) :=
    hEdge.hNm.comp hval
  have hEq : (fun s : ↥(Icc (0 : ℝ) 1) => edgeThetaNmFun hN L s.val) =
      edgeThetaNmInterval hN L := by
    funext s
    exact (edgeThetaNmInterval_eq_fun hN L s).symm
  rw [hEq] at hcomp
  exact hcomp

theorem continuous_edgeThetaNmInterval {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {bd : Set Z} {p : Z} {γ : Path (p : OnePoint Z) ∞}
    (hN : RayProductNeighborhood Z bd γ) (L : BoundaryLoopWithBasepoint Z bd p)
    (hEdge : EdgeLimitMatch hN L) : Continuous (edgeThetaNmInterval hN L) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : 0 < (r : ℝ)
  · exact continuousAt_edgeThetaNmInterval_of_pos hN L r hr
  · have hr0 : (r : ℝ) = 0 := le_antisymm (not_lt.mp hr) r.property.1
    have hra : r = (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1)) := Subtype.ext hr0
    rw [hra]
    rw [continuousAt_iff_punctured_nhds]
    have h0 : edgeThetaNmInterval hN L (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : ↥(Icc (0 : ℝ) 1)) = 1 := by
      simp [edgeThetaNmInterval]
    rw [h0]
    exact tendsto_edgeThetaNmInterval_zero hN L hEdge

end TauCeti

end

end
