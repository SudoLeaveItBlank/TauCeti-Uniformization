/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.ArcTameness

/-!
# Simple proper rays with a prescribed collar-normal initial segment

This file constructs, on a branch `Z` of a filled hull at a boundary component `c`, a simple
proper ray starting at `p = c.f y0` whose initial segment is the collar-normal ray
`t ↦ c.b (y0, -t)` and which avoids the frontier of `Z` away from its basepoint.  The
construction removes a collar band around the whole frontier, on whose complement a retraction
of the branch onto its core provides preconnectedness and local path-connectedness; a simple
proper ray in the core is then prepended with the normal segment.

The ray is used to instantiate `TauCeti.exists_tameBoundaryRay_of_branch_of_manifold` without
any ray, arc-tameness, normal-germ or boundary-avoidance hypothesis.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint Manifold ContDiff

namespace TauCeti

noncomputable section

/-! ## Collar coordinates and the core of a branch -/

/-! ## Reading collar coordinates and the collar band -/

section CollarCoordinates

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [Nonempty (N × ℝ)] {D : Set X}

/-- The inverse of the bicollar map, read on its range. -/
noncomputable def collarInv (c : BoundaryComponentData X N D) (x : X) : N × ℝ :=
  (c.isBicollar.isOpenEmbedding.toOpenPartialHomeomorph c.b).symm x

omit [Nonempty (N × ℝ)] in
/-- The range of a bicollar is open. -/
lemma range_collar_b_isOpen (c : BoundaryComponentData X N D) : IsOpen (range c.b) :=
  c.isBicollar.isOpenEmbedding.isOpen_range

/-- The inverse collar coordinate is continuous on the range of the bicollar. -/
lemma continuousOn_collarInv (c : BoundaryComponentData X N D) :
    ContinuousOn (collarInv c) (range c.b) := by
  have h : (c.isBicollar.isOpenEmbedding.toOpenPartialHomeomorph c.b).symm.source = range c.b := by
    simp
  rw [← h]
  exact (c.isBicollar.isOpenEmbedding.toOpenPartialHomeomorph c.b).symm.continuousOn

@[simp]
lemma collarInv_apply (c : BoundaryComponentData X N D) (y : N) (s : ℝ) :
    collarInv c (c.b (y, s)) = (y, s) := by
  have h := (c.isBicollar.isOpenEmbedding.toOpenPartialHomeomorph c.b).left_inv (mem_univ (y, s))
  simpa [collarInv] using h

lemma collar_b_collarInv (c : BoundaryComponentData X N D) {x : X} (hx : x ∈ range c.b) :
    c.b (collarInv c x) = x := by
  obtain ⟨⟨y, s⟩, rfl⟩ := hx
  rw [collarInv_apply]

@[simp]
lemma collarInv_f (c : BoundaryComponentData X N D) (y : N) :
    collarInv c (c.f y) = (y, 0) := by
  rw [← c.isBicollar.apply_zero y, collarInv_apply]

/-- In a branch, a point of the collar range has nonpositive normal coordinate. -/
lemma collarInv_snd_nonpos {c : BoundaryComponentData X N D} {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) {z : X} (hzZ : z ∈ Z)
    (hzr : z ∈ range c.b) : (collarInv c z).2 ≤ 0 := by
  have h := branch_inter_bicollar (Z := Z) c hZclosed hfront hZD hneg
  have hzI : z ∈ c.b '' (univ ×ˢ Iic (0 : ℝ)) := by
    have hmem : z ∈ Z ∩ range c.b := ⟨hzZ, hzr⟩
    rwa [h] at hmem
  obtain ⟨⟨y, s⟩, ⟨-, hs⟩, hEq⟩ := hzI
  have hβ : collarInv c z = (y, s) := by rw [← hEq]; exact collarInv_apply c y s
  rw [hβ]
  exact hs

/-- The collar band of depth `1/2` around the frontier. -/
def collarBand (c : BoundaryComponentData X N D) : Set X :=
  c.b '' (univ ×ˢ Ioc (-(1 / 2 : ℝ)) 0)

lemma mem_collarBand_iff (c : BoundaryComponentData X N D) {z : X} :
    z ∈ collarBand c ↔ z ∈ range c.b ∧ (collarInv c z).2 ∈ Ioc (-(1 / 2 : ℝ)) 0 := by
  constructor
  · rintro ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
    refine ⟨⟨(y, s), rfl⟩, ?_⟩
    rw [collarInv_apply]
    exact hs
  · rintro ⟨hzr, hz⟩
    refine ⟨collarInv c z, ⟨mem_univ _, hz⟩, ?_⟩
    exact collar_b_collarInv c hzr

lemma collarBand_subset_Z {c : BoundaryComponentData X N D} {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) : collarBand c ⊆ Z := by
  intro z hz
  rw [mem_collarBand_iff] at hz
  have h := branch_inter_bicollar (Z := Z) c hZclosed hfront hZD hneg
  have hmem : z ∈ c.b '' (univ ×ˢ Iic (0 : ℝ)) := by
    refine ⟨collarInv c z, ⟨mem_univ _, ?_⟩, collar_b_collarInv c hz.1⟩
    exact hz.2.2
  have hzI : z ∈ Z ∩ range c.b := h.symm ▸ hmem
  exact hzI.1

/-- The collar band, viewed in the branch, is open. -/
lemma collarBand_isOpen_subtype (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    IsOpen {z : ↥Z | (z : X) ∈ collarBand c} := by
  let O' : Set X := c.b '' (univ ×ˢ Ioo (-(1 / 2 : ℝ)) 1)
  have hO'open : IsOpen O' :=
    c.isBicollar.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hpre : {z : ↥Z | (z : X) ∈ collarBand c} =
      (Subtype.val : ↥Z → X) ⁻¹' O' := by
    ext z
    constructor
    · intro hz
      change (z : X) ∈ collarBand c at hz
      rw [mem_collarBand_iff] at hz
      refine ⟨collarInv c (z : X), ⟨mem_univ _, ?_⟩, collar_b_collarInv c hz.1⟩
      refine ⟨hz.2.1, ?_⟩
      have hle : (collarInv c (z : X)).2 ≤ 0 := hz.2.2
      linarith
    · intro hz
      change (z : X) ∈ O' at hz
      change (z : X) ∈ collarBand c
      rw [mem_collarBand_iff]
      rcases hz with ⟨⟨y, s⟩, ⟨-, hs⟩, hEq⟩
      refine ⟨⟨(y, s), hEq⟩, ?_⟩
      rw [← hEq, collarInv_apply]
      have hle : s ≤ 0 := by
        have hβ := collarInv_snd_nonpos (Z := Z) hZclosed hfront hZD hneg z.property
          (by rw [← hEq]; exact ⟨(y, s), rfl⟩)
        rw [← hEq, collarInv_apply] at hβ
        exact hβ
      exact ⟨hs.1, hle⟩
  rw [hpre]
  exact hO'open.preimage continuous_subtypeVal

end CollarCoordinates

/-! ## The core of a branch and its retraction -/

section CollarCore

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] [Nonempty (N × ℝ)]
  {D : Set X} (c : BoundaryComponentData X N D) {Z : Set X}

/-- The core of a branch: the complement of the collar band around its frontier. -/
def collarCore (c : BoundaryComponentData X N D) (Z : Set X) : Set ↥Z :=
  {z : ↥Z | (z : X) ∉ collarBand c}

/-- The raw retraction of the branch onto its core, before imposing the codomain subtype. -/
noncomputable def coreRetract (c : BoundaryComponentData X N D) (Z : Set X) (z : ↥Z) : X :=
  by
    classical
    exact if _h : (z : X) ∈ range c.b then
      c.b ((collarInv c (z : X)).1, min (collarInv c (z : X)).2 (-(1 / 2 : ℝ)))
    else (z : X)

lemma coreRetract_mem_Z {c : BoundaryComponentData X N D} {Z : Set X}
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) (z : ↥Z) :
    coreRetract c Z z ∈ Z := by
  unfold coreRetract
  split_ifs with hz
  · refine hneg ⟨((collarInv c (z : X)).1, min (collarInv c (z : X)).2 (-(1 / 2 : ℝ))),
      ⟨mem_univ _, ?_⟩, rfl⟩
    have hmin : min (collarInv c (z : X)).2 (-(1 / 2 : ℝ)) ≤ -(1 / 2 : ℝ) := min_le_right _ _
    change min (collarInv c (z : X)).2 (-(1 / 2 : ℝ)) < 0
    linarith
  · exact z.property

lemma coreRetract_mem_core (c : BoundaryComponentData X N D) {Z : Set X}
    (z : ↥Z) :
    coreRetract c Z z ∉ collarBand c := by
  classical
  unfold coreRetract
  split_ifs with hz
  · intro hband
    rw [mem_collarBand_iff] at hband
    have hβ : collarInv c (c.b ((collarInv c (z : X)).1,
        min (collarInv c (z : X)).2 (-(1 / 2 : ℝ)))) =
        ((collarInv c (z : X)).1, min (collarInv c (z : X)).2 (-(1 / 2 : ℝ))) :=
      collarInv_apply c _ _
    rw [hβ] at hband
    have hmin : min (collarInv c (z : X)).2 (-(1 / 2 : ℝ)) ≤ -(1 / 2 : ℝ) := min_le_right _ _
    linarith [hband.2.1]
  · intro hband
    rw [mem_collarBand_iff] at hband
    exact hz hband.1

/-- The retraction of a branch onto its core. -/
noncomputable def coreRetractFun (c : BoundaryComponentData X N D) {Z : Set X}
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) (z : ↥Z) :
    ↥(collarCore c Z) :=
  ⟨⟨coreRetract c Z z, coreRetract_mem_Z (c := c) hneg z⟩,
    coreRetract_mem_core c z⟩

lemma coreRetract_fixes (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) (z : ↥Z)
    (hz : (z : X) ∉ collarBand c) : coreRetract c Z z = (z : X) := by
  classical
  unfold coreRetract
  split_ifs with hmem
  · have hle : (collarInv c (z : X)).2 ≤ 0 :=
      collarInv_snd_nonpos (Z := Z) hZclosed hfront hZD hneg z.property hmem
    have hle' : (collarInv c (z : X)).2 ≤ -(1 / 2 : ℝ) := by
      by_contra hnot
      have hgt : -(1 / 2 : ℝ) < (collarInv c (z : X)).2 := lt_of_not_ge hnot
      exact hz (by rw [mem_collarBand_iff]; exact ⟨hmem, hgt, hle⟩)
    have hmin : min (collarInv c (z : X)).2 (-(1 / 2 : ℝ)) =
        (collarInv c (z : X)).2 := min_eq_left hle'
    rw [show ((collarInv c (z : X)).1, min (collarInv c (z : X)).2 (-(1 / 2 : ℝ))) =
        collarInv c (z : X) from Prod.ext rfl (by rw [hmin])]
    exact collar_b_collarInv c hmem
  · rfl

lemma coreRetractFun_fixes (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) (z : ↥Z)
    (hz : (z : X) ∉ collarBand c) :
    coreRetractFun c hneg z = ⟨z, by simpa [collarCore] using hz⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  exact coreRetract_fixes c hZclosed hfront hZD hneg z hz

lemma coreRetractFun_surjective (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    Function.Surjective (coreRetractFun c hneg) := by
  intro z
  refine ⟨z.val, ?_⟩
  have hz : (z.val : X) ∉ collarBand c := by simpa [collarCore] using z.property
  exact coreRetractFun_fixes c hZclosed hfront hZD hneg z.val hz

lemma continuous_coreRetract {c : BoundaryComponentData X N D} {Z : Set X}
    [CompactSpace N] [T2Space ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    Continuous (coreRetract c Z) := by
  classical
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : (z : X) ∈ range c.b
  · -- near a collar point the retraction is the collar formula
    let G : ↥Z → X := fun w =>
      c.b ((collarInv c (w : X)).1, min (collarInv c (w : X)).2 (-(1 / 2 : ℝ)))
    have hβ_at : ContinuousAt (fun w : ↥Z => collarInv c (w : X)) z := by
      have hcont : ContinuousAt (collarInv c) (z : X) :=
        (continuousOn_collarInv c).continuousAt ((range_collar_b_isOpen c).mem_nhds hz)
      exact hcont.comp continuous_subtypeVal.continuousAt
    have hg_at : ContinuousAt (fun w : ↥Z =>
        ((collarInv c (w : X)).1, min (collarInv c (w : X)).2 (-(1 / 2 : ℝ)))) z := by
      have h1 : ContinuousAt (fun w : ↥Z => (collarInv c (w : X)).1) z :=
        continuousAt_fst.comp hβ_at
      have h2 : ContinuousAt (fun w : ↥Z => (collarInv c (w : X)).2) z :=
        continuousAt_snd.comp hβ_at
      exact h1.prodMk (h2.min continuousAt_const)
    have hG_at : ContinuousAt G z :=
      (c.isBicollar.isOpenEmbedding.continuous.continuousAt).comp hg_at
    have hopen : IsOpen {w : ↥Z | (w : X) ∈ range c.b} :=
      (range_collar_b_isOpen c).preimage continuous_subtypeVal
    refine hG_at.congr ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [G, coreRetract, dite_eq_left hw]
  · -- away from the collar the retraction is the identity
    let K : Set X := c.b '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0)
    have hKcompact : IsCompact K := by
      have hprod : IsCompact (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0 : Set (N × ℝ)) :=
        isCompact_univ.prod isCompact_Icc
      exact hprod.image c.isBicollar.isOpenEmbedding.continuous
    have hKsubZ : K ⊆ Z := by
      rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
      have hmem : c.b (y, s) ∈ c.b '' (univ ×ˢ Iic (0 : ℝ)) :=
        ⟨(y, s), ⟨mem_univ _, hs.2⟩, rfl⟩
      have h := branch_inter_bicollar (Z := Z) c hZclosed hfront hZD hneg
      exact (h.symm ▸ hmem).1
    let KZ : Set ↥Z := {w : ↥Z | (w : X) ∈ K}
    have hKZcompact : IsCompact KZ := by
      rw [IsEmbedding.subtypeVal.isCompact_iff]
      have himg : (Subtype.val : ↥Z → X) '' KZ = K := by
        ext x
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact hw
        · intro hx
          exact ⟨⟨x, hKsubZ hx⟩, hx, rfl⟩
      rw [himg]
      exact hKcompact
    have hKZclosed : IsClosed KZ := hKZcompact.isClosed
    have hzK : z ∉ KZ := by
      rintro ⟨⟨y, s⟩, ⟨-, _⟩, hEq⟩
      exact hz ⟨(y, s), hEq⟩
    have hopen : IsOpen KZᶜ := hKZclosed.isOpen_compl
    have hnot : z ∈ KZᶜ := hzK
    refine (continuous_subtypeVal.continuousAt (x := z)).congr ?_
    filter_upwards [hopen.mem_nhds hnot] with w hw
    have hwK : w ∉ KZ := hw
    by_cases hwr : (w : X) ∈ range c.b
    · have hsle : (collarInv c (w : X)).2 ≤ 0 :=
        collarInv_snd_nonpos (Z := Z) hZclosed hfront hZD hneg w.property hwr
      have hslt : (collarInv c (w : X)).2 ≤ -(1 / 2 : ℝ) := by
        by_contra hnot
        have hgt : -(1 / 2 : ℝ) < (collarInv c (w : X)).2 := lt_of_not_ge hnot
        apply hwK
        exact ⟨collarInv c (w : X), ⟨mem_univ _, hgt.le, hsle⟩, collar_b_collarInv c hwr⟩
      have hmin : min (collarInv c (w : X)).2 (-(1 / 2 : ℝ)) =
          (collarInv c (w : X)).2 := min_eq_left hslt
      have hcoll := collar_b_collarInv c hwr
      simp only [coreRetract, dite_eq_left hwr, hmin]
      exact hcoll.symm
    · simp only [coreRetract, dite_eq_right hwr]

lemma continuous_coreRetractFun {c : BoundaryComponentData X N D} {Z : Set X}
    [CompactSpace N] [T2Space ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    Continuous (coreRetractFun c hneg) := by
  have hval : Continuous (fun z : ↥Z => (coreRetractFun (Z := Z) c hneg z : ↥Z)) := by
    have hfun : (fun z : ↥Z => (coreRetractFun (Z := Z) c hneg z : ↥Z)) =
        fun z : ↥Z => (⟨coreRetract c Z z, coreRetract_mem_Z hneg z⟩ : ↥Z) := by
      funext z
      rfl
    rw [hfun]
    exact (continuous_coreRetract (Z := Z) (c := c) hZclosed hfront hZD hneg).subtype_mk _
  exact hval.subtype_mk _

/-- The core of a branch with preconnected branch is preconnected. -/
lemma preconnectedSpace_collarCore (c : BoundaryComponentData X N D) {Z : Set X}
    [CompactSpace N] [T2Space ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) [PreconnectedSpace ↥Z] :
    PreconnectedSpace ↥(collarCore c Z) := by
  rw [preconnectedSpace_iff_univ]
  have hcont := continuous_coreRetractFun (Z := Z) (c := c) hZclosed hfront hZD hneg
  have hsurj := coreRetractFun_surjective c hZclosed hfront hZD hneg
  have himg : coreRetractFun c hneg '' (univ : Set ↥Z) = univ := by
    rw [image_univ, Set.range_eq_univ.mpr hsurj]
  have hpre := (isPreconnected_univ (α := ↥Z)).image
    (coreRetractFun c hneg) hcont.continuousOn
  rwa [himg] at hpre

omit [Nonempty (N × ℝ)] in
/-- **Noncompactness of the core.** Removing the compact collar band from a noncompact branch
leaves a noncompact core. -/
lemma noncompactSpace_collarCore (c : BoundaryComponentData X N D) {Z : Set X}
    [CompactSpace N] [NoncompactSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    NoncompactSpace ↥(collarCore c Z) := by
  rw [← not_compactSpace_iff]
  intro hcomp
  let K : Set X := c.b '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0)
  have hKcompact : IsCompact K := by
    have hprod : IsCompact (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0 : Set (N × ℝ)) :=
      isCompact_univ.prod isCompact_Icc
    exact hprod.image c.isBicollar.isOpenEmbedding.continuous
  have hKsubZ : K ⊆ Z := by
    rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
    have hmem : c.b (y, s) ∈ c.b '' (univ ×ˢ Iic (0 : ℝ)) :=
      ⟨(y, s), ⟨mem_univ _, hs.2⟩, rfl⟩
    have h := branch_inter_bicollar (Z := Z) c hZclosed hfront hZD hneg
    exact (h.symm ▸ hmem).1
  -- compactness of the core as a subset of the branch
  have hcoreCompact : IsCompact (collarCore c Z : Set ↥Z) := by
    have h := isCompact_univ.image
      (continuous_subtypeVal (p := fun w : ↥Z => w ∈ collarCore c Z))
    have hrange : range (Subtype.val : ↥(collarCore c Z) → ↥Z) = collarCore c Z := by
      ext w
      constructor
      · rintro ⟨v, rfl⟩
        exact v.property
      · intro hw
        exact ⟨⟨w, hw⟩, rfl⟩
    rw [image_univ] at h
    rwa [hrange] at h
  let KZ : Set ↥Z := {w : ↥Z | (w : X) ∈ K}
  have hKZcompact : IsCompact KZ := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : ↥Z → X) '' KZ = K := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hx
        exact ⟨⟨x, hKsubZ hx⟩, hx, rfl⟩
    rw [himg]
    exact hKcompact
  have hunion : collarCore c Z ∪ KZ = univ := by
    ext w
    constructor
    · intro _
      exact mem_univ w
    · intro _
      by_cases hw : (w : X) ∈ K
      · exact Or.inr hw
      · left
        change (w : X) ∉ collarBand c
        intro hband
        apply hw
        rcases hband with ⟨⟨y, s⟩, ⟨-, hs⟩, hEq⟩
        exact ⟨(y, s), ⟨mem_univ _, le_of_lt hs.1, hs.2⟩, hEq⟩
  have hcompactUniv : IsCompact (univ : Set ↥Z) := by
    rw [← hunion]
    exact hcoreCompact.union hKZcompact
  exact NoncompactSpace.noncompact_univ hcompactUniv

/-- The core is closed in the branch. -/
lemma isClosed_collarCore (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    IsClosed (collarCore c Z) :=
  (collarBand_isOpen_subtype c hZclosed hfront hZD hneg).isClosed_compl

/-- The core is a σ-compact space when the branch is. -/
lemma sigmaCompactSpace_collarCore (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) [SigmaCompactSpace ↥Z] :
    SigmaCompactSpace ↥(collarCore c Z) := by
  rw [← isSigmaCompact_iff_sigmaCompactSpace]
  have hclosed := isClosed_collarCore c hZclosed hfront hZD hneg
  have h := (isSigmaCompact_univ (X := ↥Z)).of_isClosed_subset hclosed (subset_univ _)
  simpa using h

omit [Nonempty (N × ℝ)] in
lemma isCompact_collarBandClosure (c : BoundaryComponentData X N D) [CompactSpace N] :
    IsCompact (c.b '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0)) := by
  have hprod : IsCompact (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0 : Set (N × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  exact hprod.image c.isBicollar.isOpenEmbedding.continuous

omit [Nonempty (N × ℝ)] in
lemma collarBandClosure_subset_Z (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    c.b '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0) ⊆ Z := by
  rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
  have hmem : c.b (y, s) ∈ c.b '' (univ ×ˢ Iic (0 : ℝ)) :=
    ⟨(y, s), ⟨mem_univ _, hs.2⟩, rfl⟩
  have h := branch_inter_bicollar (Z := Z) c hZclosed hfront hZD hneg
  exact (h.symm ▸ hmem).1

omit [Nonempty (N × ℝ)] in
/-- Path-connectedness of subsets of the core, read in the ambient space. -/
lemma isPathConnected_core_iff_imageX {c : BoundaryComponentData X N D} {Z : Set X}
    {S : Set ↥(collarCore c Z)} :
    IsPathConnected S ↔
      IsPathConnected ((fun w : ↥(collarCore c Z) => (w.val : X)) '' S) := by
  have hemb : IsEmbedding (fun w : ↥(collarCore c Z) => (w.val : X)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact hemb.isInducing.isPathConnected_iff

omit [Nonempty (N × ℝ)] in
/-- The image of a path-connected product under the bicollar is path-connected. -/
lemma isPathConnected_collarImage {c : BoundaryComponentData X N D}
    {N' : Set N} {J : Set ℝ} (hN : IsPathConnected N') (hJ : IsPathConnected J) :
    IsPathConnected (c.b '' (N' ×ˢ J)) :=
  (hN.prod hJ).image c.isBicollar.isOpenEmbedding.continuous

omit [Nonempty (N × ℝ)] in
/-- The closed collar band, read as a subset of the branch, is compact. -/
lemma isCompact_collarBandClosure_subtype (c : BoundaryComponentData X N D) {Z : Set X}
    [CompactSpace N] (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    IsCompact {w : ↥Z | (w : X) ∈ c.b '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0)} := by
  let K : Set X := c.b '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0)
  have hKcompact : IsCompact K := isCompact_collarBandClosure c
  have hKsubZ : K ⊆ Z := collarBandClosure_subset_Z c hZclosed hfront hZD hneg
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have himg : (Subtype.val : ↥Z → X) '' {w : ↥Z | (w : X) ∈ K} = K := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hx
      exact ⟨⟨x, hKsubZ hx⟩, hx, rfl⟩
  rw [himg]
  exact hKcompact

omit [Nonempty (N × ℝ)] in
lemma exists_pathConnected_nhds_offCollar (c : BoundaryComponentData X N D) {Z : Set X}
    [CompactSpace N] [T2Space ↥Z] [LocallyPathConnectedSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (O : Set X) (hOopen : IsOpen O) (x : ↥(collarCore c Z))
    (hxO : (x.val : X) ∈ O) (hzr : (x.val : X) ∉ range c.b) :
    ∃ W : Set ↥(collarCore c Z), x ∈ W ∧ IsPathConnected W ∧
      (∀ w ∈ W, (w.val : X) ∈ O) ∧ W ∈ 𝓝 x := by
  classical
  let KZ : Set ↥Z := {w : ↥Z | (w : X) ∈ c.b '' (univ ×ˢ Icc (-(1 / 2 : ℝ)) 0)}
  have hKZcompact : IsCompact KZ :=
    isCompact_collarBandClosure_subtype c hZclosed hfront hZD hneg
  have hKZclosed : IsClosed KZ := hKZcompact.isClosed
  let OZ : Set ↥Z := (Subtype.val : ↥Z → X) ⁻¹' O ∩ KZᶜ
  have hOZopen : IsOpen OZ := (hOopen.preimage continuous_subtypeVal).inter hKZclosed.isOpen_compl
  let z : ↥Z := x.val
  have hzK : z ∉ KZ := by
    intro hzmem
    rcases hzmem with ⟨⟨y, s⟩, ⟨-, _⟩, hEq⟩
    exact hzr ⟨(y, s), hEq⟩
  have hzOZ : z ∈ OZ := ⟨hxO, hzK⟩
  obtain ⟨P, ⟨hPopen, hzP, hPpc⟩, hPsub⟩ :=
    (isOpen_isPathConnected_basis z).mem_iff.mp (hOZopen.mem_nhds hzOZ)
  have hPcore : ∀ p ∈ P, p ∈ collarCore c Z := by
    intro p hp
    have hpOZ := hPsub hp
    have hnotK : p ∉ KZ := hpOZ.2
    change (p : X) ∉ collarBand c
    intro hband
    apply hnotK
    rcases hband with ⟨⟨y, s⟩, ⟨-, hs⟩, hEq⟩
    exact ⟨(y, s), ⟨mem_univ _, le_of_lt hs.1, hs.2⟩, hEq⟩
  let W : Set ↥(collarCore c Z) := {w | w.val ∈ P}
  refine ⟨W, hzP, ?_, ?_, ?_⟩
  · rw [isPathConnected_core_iff_imageX]
    have himg : (fun w : ↥(collarCore c Z) => (w.val : X)) '' W =
        (Subtype.val : ↥Z → X) '' P := by
      ext a
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.val, hw, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have hpcore : p ∈ collarCore c Z := hPcore p hp
        exact ⟨⟨p, hpcore⟩, hp, rfl⟩
    rw [himg]
    exact (IsEmbedding.subtypeVal.isInducing.isPathConnected_iff).mp hPpc
  · intro w hw
    exact (hPsub hw).1
  · have hWopen : IsOpen W :=
      hPopen.preimage (continuous_subtypeVal (p := fun w : ↥Z => w ∈ collarCore c Z))
    exact hWopen.mem_nhds hzP

omit [Nonempty (N × ℝ)] in
private lemma exists_collar_product_nhds (c : BoundaryComponentData X N D) {O : Set X}
    (hOopen : IsOpen O) {y : N} {s : ℝ} (hmem : c.b (y, s) ∈ O) :
    ∃ N0 : Set N, ∃ J0 : Set ℝ, N0 ∈ 𝓝 y ∧ J0 ∈ 𝓝 s ∧
      ∀ y' ∈ N0, ∀ s' ∈ J0, c.b (y', s') ∈ O := by
  have hpre : c.b ⁻¹' O ∈ 𝓝 (y, s) := by
    have hcont : ContinuousAt c.b (y, s) := c.isBicollar.isOpenEmbedding.continuous.continuousAt
    exact hcont.preimage_mem_nhds (hOopen.mem_nhds hmem)
  obtain ⟨N0, hN0, J0, hJ0, hsub⟩ := mem_nhds_prod_iff.mp hpre
  exact ⟨N0, J0, hN0, hJ0, fun y' hy' s' hs' => hsub ⟨hy', hs'⟩⟩

omit [Nonempty (N × ℝ)] in
private lemma exists_pathConnected_open_subset_N [LocallyPathConnectedSpace N]
    {y : N} {N0 : Set N} (hN0 : N0 ∈ 𝓝 y) :
    ∃ N' : Set N, IsOpen N' ∧ y ∈ N' ∧ IsPathConnected N' ∧ N' ⊆ N0 := by
  obtain ⟨N1, hN1sub, hN1open, hyN1⟩ := mem_nhds_iff.mp hN0
  obtain ⟨N', ⟨hN'open, hyN', hN'pc⟩, hN'sub⟩ :=
    (isOpen_isPathConnected_basis y).mem_iff.mp (hN1open.mem_nhds hyN1)
  exact ⟨N', hN'open, hyN', hN'pc, hN'sub.trans hN1sub⟩

omit [Nonempty (N × ℝ)] in
private lemma exists_eps_ball_subset {s : ℝ} {J0 : Set ℝ} (hJ0 : J0 ∈ 𝓝 s) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (s - δ) (s + δ) ⊆ J0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hJ0
  refine ⟨δ, hδ, fun t ht => hball ?_⟩
  change dist t s < δ
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma exists_pathConnected_nhds_collar (c : BoundaryComponentData X N D) {Z : Set X}
    [CompactSpace N] [T2Space ↥Z] [LocallyPathConnectedSpace N]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (O : Set X) (hOopen : IsOpen O) (x : ↥(collarCore c Z))
    (hxO : (x.val : X) ∈ O) (hzr : (x.val : X) ∈ range c.b) :
    ∃ W : Set ↥(collarCore c Z), x ∈ W ∧ IsPathConnected W ∧
      (∀ w ∈ W, (w.val : X) ∈ O) ∧ W ∈ 𝓝 x := by
  classical
  have hxcore : (x.val : X) ∉ collarBand c := by simpa [collarCore] using x.property
  have hnonpos : (collarInv c (x.val : X)).2 ≤ 0 :=
    collarInv_snd_nonpos (Z := Z) hZclosed hfront hZD hneg x.val.property hzr
  have hsle : (collarInv c (x.val : X)).2 ≤ -(1 / 2 : ℝ) := by
    by_contra hnot
    have hgt : -(1 / 2 : ℝ) < (collarInv c (x.val : X)).2 := lt_of_not_ge hnot
    exact hxcore (by rw [mem_collarBand_iff]; exact ⟨hzr, hgt, hnonpos⟩)
  let y : N := (collarInv c (x.val : X)).1
  let s : ℝ := (collarInv c (x.val : X)).2
  have hbz : c.b (y, s) = (x.val : X) := collar_b_collarInv c hzr
  have hxO' : c.b (y, s) ∈ O := by rw [hbz]; exact hxO
  obtain ⟨N0, J0, hN0, hJ0, hN0J0⟩ := exists_collar_product_nhds c hOopen hxO'
  obtain ⟨N', hN'open, hyN', hN'pc, hN'sub⟩ := exists_pathConnected_open_subset_N hN0
  obtain ⟨δ, hδ, hJδ⟩ := exists_eps_ball_subset hJ0
  let ε : ℝ := min δ (1 / 2) / 2
  have hεpos : 0 < ε := by
    have hmin : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
    dsimp [ε]
    linarith
  have hεδ : ε < δ := by
    have hmin : min δ (1 / 2) ≤ δ := min_le_left _ _
    dsimp [ε]
    linarith
  let J : Set ℝ := Ioo (s - ε) (s + ε)
  have hJopen : IsOpen J := isOpen_Ioo
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have hJsub : J ⊆ J0 := by
    intro t ht
    exact hJδ ⟨by linarith [ht.1, hεδ], by linarith [ht.2, hεδ]⟩
  let V : Set X := c.b '' (N' ×ˢ J)
  have hVopen : IsOpen V := by
    have h := c.isBicollar.isOpenEmbedding.isOpenMap (N' ×ˢ J) (hN'open.prod hJopen)
    simpa [V] using h
  let W : Set ↥(collarCore c Z) := {w | (w.val : X) ∈ V}
  have hxW : x ∈ W := by
    refine ⟨(y, s), ⟨hyN', hsJ⟩, hbz⟩
  refine ⟨W, hxW, ?_, ?_, ?_⟩
  · rw [isPathConnected_core_iff_imageX]
    have himg : (fun w : ↥(collarCore c Z) => (w.val : X)) '' W =
        c.b '' (N' ×ˢ (J ∩ Iic (-(1 / 2 : ℝ)))) := by
      ext a
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hw with ⟨⟨y', t⟩, ⟨hy'N', htJ⟩, hEq⟩
        have hwZ : c.b (y', t) ∈ Z := by rw [hEq]; exact w.val.property
        have htle0 : t ≤ 0 := by
          have h := collarInv_snd_nonpos (Z := Z) hZclosed hfront hZD hneg hwZ
            ⟨(y', t), rfl⟩
          rwa [collarInv_apply] at h
        have hwcore : c.b (y', t) ∉ collarBand c := by
          rw [hEq]
          simpa [collarCore] using w.property
        have htle : t ≤ -(1 / 2 : ℝ) := by
          by_contra hnot
          have hgt : -(1 / 2 : ℝ) < t := lt_of_not_ge hnot
          exact hwcore (by rw [mem_collarBand_iff]; exact ⟨⟨(y', t), rfl⟩,
            by rw [collarInv_apply]; exact ⟨hgt, htle0⟩⟩)
        exact ⟨(y', t), ⟨hy'N', htJ, htle⟩, hEq⟩
      · rintro ⟨⟨y', t⟩, ⟨hy'N', htJ, htle⟩, rfl⟩
        have htZ : c.b (y', t) ∈ Z := by
          exact hneg ⟨(y', t), ⟨mem_univ _, lt_of_le_of_lt htle (by norm_num)⟩, rfl⟩
        have hnotband : c.b (y', t) ∉ collarBand c := by
          intro hb
          rw [mem_collarBand_iff] at hb
          have hβ : collarInv c (c.b (y', t)) = (y', t) := collarInv_apply c y' t
          rw [hβ] at hb
          exact (not_lt_of_ge htle) hb.2.1
        have hcore : (⟨c.b (y', t), htZ⟩ : ↥Z) ∈ collarCore c Z := by
          change (c.b (y', t) : X) ∉ collarBand c
          exact hnotband
        exact ⟨⟨⟨c.b (y', t), htZ⟩, hcore⟩, ⟨(y', t), ⟨hy'N', htJ⟩, rfl⟩, rfl⟩
    rw [himg]
    have hJcpc : IsPathConnected (J ∩ Iic (-(1 / 2 : ℝ))) := by
      have hconv : Convex ℝ (J ∩ Iic (-(1 / 2 : ℝ))) :=
        (convex_Ioo (s - ε) (s + ε)).inter (convex_Iic _)
      exact hconv.isPathConnected ⟨s, hsJ, hsle⟩
    exact isPathConnected_collarImage (c := c) hN'pc hJcpc
  · intro w hw
    rcases hw with ⟨⟨y', t⟩, ⟨hy'N', htJ⟩, hEq⟩
    have hmemO : c.b (y', t) ∈ O := hN0J0 y' (hN'sub hy'N') t (hJsub htJ)
    rwa [hEq] at hmemO
  · have hcont : Continuous (fun w : ↥(collarCore c Z) => (w.val : X)) :=
      (continuous_subtypeVal (p := fun z : X => z ∈ Z)).comp
        (continuous_subtypeVal (p := fun z : ↥Z => z ∈ collarCore c Z))
    have hWopen : IsOpen W := hVopen.preimage hcont
    exact hWopen.mem_nhds hxW

lemma exists_pathConnected_nhds_subset (c : BoundaryComponentData X N D) {Z : Set X}
    [CompactSpace N] [T2Space ↥Z] [LocallyPathConnectedSpace N]
    [LocallyPathConnectedSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (x : ↥(collarCore c Z)) {U : Set ↥(collarCore c Z)}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ W : Set ↥(collarCore c Z), x ∈ W ∧ IsPathConnected W ∧ W ⊆ U ∧ W ∈ 𝓝 x := by
  obtain ⟨O', hO'open, hO'eq⟩ :=
    isOpen_induced_iff (f := (Subtype.val : ↥(collarCore c Z) → ↥Z)).mp hU
  obtain ⟨O, hOopen, hOeq⟩ :=
    isOpen_induced_iff (f := (Subtype.val : ↥Z → X)).mp hO'open
  have hUiff : ∀ w : ↥(collarCore c Z), w ∈ U ↔ (w.val : X) ∈ O := by
    intro w
    rw [← hO'eq, ← hOeq]
    rfl
  have hxO : (x.val : X) ∈ O := (hUiff x).mp hxU
  by_cases hzr : (x.val : X) ∈ range c.b
  · obtain ⟨W, hxW, hWpc, hWO, hWnhds⟩ :=
      exists_pathConnected_nhds_collar c hZclosed hfront hZD hneg O hOopen x hxO hzr
    exact ⟨W, hxW, hWpc, fun w hw => (hUiff w).mpr (hWO w hw), hWnhds⟩
  · obtain ⟨W, hxW, hWpc, hWO, hWnhds⟩ :=
      exists_pathConnected_nhds_offCollar c hZclosed hfront hZD hneg O hOopen x hxO hzr
    exact ⟨W, hxW, hWpc, fun w hw => (hUiff w).mpr (hWO w hw), hWnhds⟩

/-- **Local path-connectedness of the core.** A branch is locally path-connected near its
frontier (from the collar and local path-connectedness of the boundary parameter space) and in its
interior (from the branch itself); removing the collar band preserves this. -/
lemma locallyPathConnectedSpace_collarCore (c : BoundaryComponentData X N D) {Z : Set X}
    [CompactSpace N] [T2Space ↥Z] [LocallyPathConnectedSpace N]
    [LocallyPathConnectedSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    LocallyPathConnectedSpace ↥(collarCore c Z) := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun (x : ↥(collarCore c Z)) (W : Set ↥(collarCore c Z)) =>
      W ∈ 𝓝 x ∧ IsPathConnected W)
    (s := fun _ W => W) ?_ ?_
  · intro x
    refine ⟨fun U => ?_⟩
    constructor
    · intro hUmem
      obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hUmem
      obtain ⟨W, _, hWpc, hWV, hWnhds⟩ :=
        exists_pathConnected_nhds_subset c hZclosed hfront hZD hneg x hVopen hxV
      exact ⟨W, ⟨hWnhds, hWpc⟩, fun w hw => hVU (hWV hw)⟩
    · rintro ⟨W, ⟨hWnhds, -⟩, hWU⟩
      exact Filter.mem_of_superset hWnhds hWU
  · intro x W hW
    exact hW.2

end CollarCore

@[simp] lemma mem_collarCore_iff {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    {D : Set X} {c : BoundaryComponentData X N D} {Z : Set X}
    {z : ↥Z} : z ∈ collarCore c Z ↔ (z : X) ∉ collarBand c := Iff.rfl

end

end TauCeti

end
