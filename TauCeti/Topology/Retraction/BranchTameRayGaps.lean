/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.BranchTameRay
public import TauCeti.Topology.Retraction.MultibranchCover
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic

/-!
# Remaining geometry for `TameBoundaryRay` on a branch

This file isolates the two geometric inputs of
`TauCeti.exists_tameBoundaryRay_of_injective_path_and_base` for a branch
`Z = closure (V i)` of the multi-branch cover of a regular filled hull.

## The local structure at the boundary

`TauCeti.branch_inter_bicollar`: near its frontier, a branch is exactly the closed negative
side of the boundary bicollar.  Consequently the boundary component is a collar chart of the
branch, and `TauCeti.exists_baseHalfStrip_of_branch` constructs the half-plane chart
`φ : OpenPartialHomeomorph ↥Z HalfPlaneModel` required by `TameBoundaryRay.base_halfstrip`.
The construction also records that the chart maps the collar-normal ray
`t ↦ c.b (y0, -t)` to `(t, 0)`.

## The interior of the ray

The remaining input is local flatness (slice charts) of the finite part of a simple proper ray
in the interior of the branch at the parameters `t ∈ (0,1)`.  This is the 2-dimensional
arc-tameness input: in a surface every arc is locally flat, but that theorem is not available in
the library (only locally flat / bicollared spheres and the circle Schoenflies theorem are).  It
is kept as an explicit hypothesis `hflat`, of the exact form used by
`TauCeti.exists_tameBoundaryRay_of_injective_path_and_base`.

## Main results

* `TauCeti.branch_inter_bicollar`: `Z ∩ range c.b = c.b '' (univ ×ˢ Iic 0)`.
* `TauCeti.exists_baseHalfStrip_of_branch`: the half-plane base chart from a branch bicollar.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint Manifold ContDiff

set_option linter.longDeclaration.maxLines 400

namespace TauCeti

noncomputable section

/-! ## A branch near its boundary is a closed half-space -/

section BranchBicollar

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]

/-- **Local structure of a branch at its boundary.**  Let `c` be a boundary component of a closed
set `D`, and let `Z` be a closed set whose frontier is the image of `c.f`, which meets `D` only
in that image and contains the negative side of the bicollar.  Then inside the collar of `c` the
branch `Z` is exactly the closed negative side `c.b (N × (-∞, 0])`. -/
theorem branch_inter_bicollar {D : Set X} (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z) :
    Z ∩ range c.b = c.b '' (univ ×ˢ Iic (0 : ℝ)) := by
  have hb := c.isBicollar
  have hfront' : range c.f = c.b '' (univ ×ˢ ({0} : Set ℝ)) :=
    hb.image_prod_singleton_zero.symm
  have hfront_sub_Z : range c.f ⊆ Z := by
    rw [← hfront]
    exact hZclosed.frontier_subset
  apply Subset.antisymm
  · rintro z ⟨hzZ, ⟨⟨y, s⟩, -, rfl⟩⟩
    by_cases hs : s ≤ 0
    · exact ⟨(y, s), ⟨mem_univ _, hs⟩, rfl⟩
    · exfalso
      have hspos : 0 < s := lt_of_not_ge hs
      have hzD : c.b (y, s) ∈ D :=
        interior_subset (c.positive_side_subset ⟨(y, s), ⟨mem_univ _, hspos⟩, rfl⟩)
      have hzrange : c.b (y, s) ∈ range c.f := hZD _ hzD hzZ
      rw [hfront'] at hzrange
      obtain ⟨⟨y', s'⟩, ⟨-, hs'⟩, heq⟩ := hzrange
      have hs'0 : s' = 0 := hs'
      have hpair : (y', s') = (y, s) := hb.isOpenEmbedding.injective heq
      have h2 : s' = s := (Prod.ext_iff.mp hpair).2
      have : s = 0 := h2 ▸ hs'0
      linarith
  · rintro z ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
    change s ≤ 0 at hs
    rcases eq_or_lt_of_le hs with hs0 | hsneg
    · refine ⟨?_, ⟨(y, s), rfl⟩⟩
      rw [hs0, hb.apply_zero]
      exact hfront_sub_Z ⟨y, rfl⟩
    · exact ⟨hneg ⟨(y, s), ⟨mem_univ _, hsneg⟩, rfl⟩, ⟨(y, s), rfl⟩⟩

/-- The negative side of a boundary-component bicollar lies in the closure of a complementary
domain whose frontier contains the boundary component. -/
lemma negative_side_subset_closure_of_frontier {D : Set X}
    (c : BoundaryComponentData X N D) [PreconnectedSpace N] (hDclosed : IsClosed D)
    {V : Set X} {z0 : X} (hV : V = connectedComponentIn Dᶜ z0)
    (hfront : frontier V = range c.f) :
    c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ closure V := by
  rintro z ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
  have hsneg : s < 0 := hs
  have hmem := c.negative_strip_subset_of_frontier hDclosed
    (show 0 < -2 * s by linarith) (Z := V) hV (y := y) (by rw [hfront]; exact ⟨y, rfl⟩)
  exact subset_closure (hmem ⟨(y, s), ⟨mem_univ _, ⟨by linarith, hsneg⟩⟩, rfl⟩)

end BranchBicollar

/-! ## The base half-plane chart from the collar -/

section BaseHalfStrip

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]

/-- **Base half-strip chart of a branch.**  Let `c` be a boundary component of a closed set `D`,
`Z` a branch as in `branch_inter_bicollar`, `y0 : N` a boundary parameter and `e` a local
real coordinate on `N` at `y0`.  Let `W` be an open neighbourhood of the closed normal segment
`{c.b (y0, s) : s ∈ [-L, 0]}` in the ambient space.  Then `Z` admits a half-plane chart at
`c.f y0` whose source lies in `W`, whose boundary is `{x = 0}`, and which maps the collar-normal
ray `t ↦ c.b (y0, -t)` to `(t, 0)`.

The chart is the inverse of the bicollar, written in the boundary coordinate `e` and in the normal
coordinate `-s` (pointing into the branch). -/
theorem exists_baseHalfStrip_of_branch {D : Set X} (c : BoundaryComponentData X N D) {Z : Set X}
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (e : OpenPartialHomeomorph N ℝ) (y0 : N) (hy0 : y0 ∈ e.source)
    {W : Set X} (hWopen : IsOpen W) {L : ℝ} (hL : 0 < L)
    (hWmem : ∀ s ∈ Icc (-L) 0, c.b (y0, s) ∈ W) :
    ∃ (φ : OpenPartialHomeomorph ↥Z HalfPlaneModel) (p : ↥Z),
      (p : X) = c.f y0 ∧ p ∈ φ.source ∧
      (∀ z ∈ φ.source, z ∈ {z : ↥Z | (z : X) ∈ range c.f} ↔ (φ z).val.1 = 0) ∧
      (∀ z ∈ φ.source, (z : X) ∈ W) ∧
      (∀ t : ℝ, ∀ hz : c.b (y0, -t) ∈ Z,
        (⟨c.b (y0, -t), hz⟩ : ↥Z) ∈ φ.source → (φ ⟨c.b (y0, -t), hz⟩).val = (t, 0)) := by
  classical
  have hb := c.isBicollar
  have hpZ : c.f y0 ∈ Z := by
    have : c.f y0 ∈ range c.f := ⟨y0, rfl⟩
    rw [← hfront] at this
    exact hZclosed.frontier_subset this
  let p : ↥Z := ⟨c.f y0, hpZ⟩
  have hnegIic : c.b '' (univ ×ˢ Iic (0 : ℝ)) ⊆ Z := by
    have h := branch_inter_bicollar (Z := Z) c hZclosed hfront hZD hneg
    exact h ▸ inter_subset_left
  -- The inverse of the bicollar.
  have : Nonempty (N × ℝ) := ⟨(y0, 0)⟩
  let B : OpenPartialHomeomorph (N × ℝ) X := hb.isOpenEmbedding.toOpenPartialHomeomorph c.b
  let β : X → N × ℝ := B.symm
  have hβcont : ContinuousOn β (range c.b) := by
    have h : B.symm.source = range c.b := by simp [B]
    rw [← h] at *
    exact B.symm.continuousOn
  have hβ_eq : ∀ (y : N) (s : ℝ), β (c.b (y, s)) = (y, s) := by
    intro y s
    have h := B.left_inv (mem_univ (y, s))
    simpa [β, B] using h
  -- The normal segment is contained in `W`, so a tube gives a product neighbourhood of it in
  -- `c.b ⁻¹' W`.
  have hWpre : IsOpen (c.b ⁻¹' W) := hWopen.preimage hb.isOpenEmbedding.continuous
  have hseg : ({y0} : Set N) ×ˢ Icc (-L) 0 ⊆ c.b ⁻¹' W := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    simp only [mem_singleton_iff] at hy
    subst hy
    exact hWmem s hs
  obtain ⟨U, V, hUopen, hVopen, hyU, hsegV, hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := y0)) isCompact_Icc hWpre hseg
  -- An interval of the coordinate `e` around `e y0` such that its inverse lies in `U`.
  have hopen_image : IsOpen (e '' (e.source ∩ U)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hUopen) inter_subset_left
  have he_mem : e y0 ∈ e '' (e.source ∩ U) := ⟨y0, ⟨hy0, by simpa using hyU⟩, rfl⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hopen_image (e y0) he_mem
  -- The normal radius: inside `V` and inside `(-L, L)`.
  have hV0 : (0 : ℝ) ∈ V := hsegV ⟨by simp [hL.le], by linarith⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hVopen 0 hV0
  let ρ : ℝ := min (δ / 2) (L / 2)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (half_pos hL)
  have hρδ : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  -- Sets in the model and in the branch.
  let J : Set ℝ := Ioo (e y0 - ε) (e y0 + ε)
  let S : Set N := e.source ∩ e ⁻¹' J
  let Ux : Set X := c.b '' (S ×ˢ Ioo (-ρ) ρ)
  let src : Set ↥Z := Subtype.val ⁻¹' Ux
  let tgt : Set HalfPlaneModel := {q : HalfPlaneModel | q.val.1 < ρ ∧ q.val.2 ∈ Ioo (-ε) ε}
  have hJopen : IsOpen J := isOpen_Ioo
  have hSopen : IsOpen S := e.isOpen_inter_preimage hJopen
  have hUxopen : IsOpen Ux := hb.isOpenEmbedding.isOpenMap _ (hSopen.prod isOpen_Ioo)
  have hsrc_open : IsOpen src := hUxopen.preimage continuous_subtypeVal
  have htgt_open : IsOpen tgt := by
    have h1 : Continuous fun q : HalfPlaneModel => q.val.1 :=
      continuous_fst.comp continuous_subtypeVal
    have h2 : Continuous fun q : HalfPlaneModel => q.val.2 :=
      continuous_snd.comp continuous_subtypeVal
    have : tgt = (fun q : HalfPlaneModel => q.val.1) ⁻¹' Iio ρ ∩
        (fun q : HalfPlaneModel => q.val.2) ⁻¹' Ioo (-ε) ε := by
      ext q; simp [tgt]
    rw [this]
    exact (isOpen_Iio.preimage h1).inter (isOpen_Ioo.preimage h2)
  -- `J` lies in the chart target of `e`, and `e.symm` sends `J` into `S`.
  have hJtoTarget : J ⊆ e.target := by
    intro r hr
    have hrball : r ∈ Metric.ball (e y0) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    obtain ⟨y, ⟨hy, -⟩, hEq⟩ := hεsub hrball
    rw [← hEq]
    exact e.map_source hy
  have heS : ∀ y ∈ S, e y ∈ J := fun y hy => hy.2
  have heS_symm : ∀ r ∈ J, e.symm r ∈ S := by
    intro r hr
    refine ⟨e.map_target (hJtoTarget hr), ?_⟩
    change e (e.symm r) ∈ J
    rwa [e.right_inv (hJtoTarget hr)]
  have heS_map : ∀ y ∈ S, e.symm (e y) = y := fun y hy => e.left_inv hy.1
  -- `β` of a point of the branch in the collar has nonpositive normal coordinate.
  have hβnonpos : ∀ z ∈ Z, z ∈ range c.b → (β z).2 ≤ 0 := by
    intro z hzZ hzb
    have hmem := branch_inter_bicollar (Z := Z) c hZclosed hfront hZD hneg
    have hzIic : z ∈ c.b '' (univ ×ˢ Iic (0 : ℝ)) := by
      rw [← hmem]; exact ⟨hzZ, hzb⟩
    obtain ⟨⟨y', s'⟩, ⟨-, hs'⟩, hEq⟩ := hzIic
    have hβ : β z = (y', s') := by
      rw [← hEq]
      exact hβ_eq y' s'
    rw [hβ]
    exact hs'
  -- The chart maps.
  let toF : ↥Z → HalfPlaneModel := fun z =>
    if hz : (z : X) ∈ Ux then
      ⟨(-(β (z : X)).2, e (β (z : X)).1 - e y0), by
        have hzrange : (z : X) ∈ range c.b := by
          obtain ⟨⟨y, s⟩, -, hEq⟩ := hz
          exact ⟨(y, s), hEq⟩
        have hle : (β (z : X)).2 ≤ 0 := hβnonpos (z : X) z.property hzrange
        linarith⟩
    else ⟨(0, 0), le_rfl⟩
  let fromF : HalfPlaneModel → ↥Z := fun q =>
    if _hq : q.val.1 < ρ ∧ q.val.2 ∈ Ioo (-ε) ε then
      ⟨c.b (e.symm (e y0 + q.val.2), -q.val.1), by
        refine hnegIic ⟨(e.symm (e y0 + q.val.2), -q.val.1), ⟨mem_univ _, ?_⟩, rfl⟩
        change -q.val.1 ≤ 0
        have h1 : 0 ≤ q.val.1 := q.property
        linarith⟩
    else p
  have htoF_val : ∀ (z : ↥Z), (z : X) ∈ Ux →
      (toF z).val = (-(β (z : X)).2, e (β (z : X)).1 - e y0) := by
    intro z hz
    simp only [toF, dite_eq_left hz]
  have hfromF_val : ∀ (q : HalfPlaneModel), q.val.1 < ρ ∧ q.val.2 ∈ Ioo (-ε) ε →
      ((fromF q : ↥Z) : X) = c.b (e.symm (e y0 + q.val.2), -q.val.1) := by
    intro q hq
    simp only [fromF, dite_eq_left hq]
  have htoF_mem : ∀ z ∈ src, toF z ∈ tgt := by
    intro z hz
    have hzU : (z : X) ∈ Ux := hz
    obtain ⟨⟨y, s⟩, ⟨hyS, hs⟩, hEq⟩ := hzU
    have hβz : β (z : X) = (y, s) := by rw [← hEq]; exact hβ_eq y s
    change (toF z).val.1 < ρ ∧ (toF z).val.2 ∈ Ioo (-ε) ε
    rw [htoF_val z hz, hβz]
    refine ⟨?_, ?_⟩
    · change -s < ρ
      linarith [hs.1]
    · change e y - e y0 ∈ Ioo (-ε) ε
      have hJ := heS y hyS
      constructor <;> linarith [hJ.1, hJ.2]
  have hfromF_mem : ∀ q ∈ tgt, fromF q ∈ src := by
    intro q hq
    have hq' : q.val.1 < ρ ∧ q.val.2 ∈ Ioo (-ε) ε := hq
    change ((fromF q : ↥Z) : X) ∈ Ux
    rw [hfromF_val q hq']
    refine ⟨(e.symm (e y0 + q.val.2), -q.val.1), ⟨?_, ?_⟩, rfl⟩
    · have hJ : e y0 + q.val.2 ∈ J := by
        constructor <;> linarith [hq'.2.1, hq'.2.2]
      exact heS_symm _ hJ
    · change -q.val.1 ∈ Ioo (-ρ) ρ
      constructor
      · linarith [q.property, hq'.1]
      · linarith [q.property]
  have hleft : ∀ z ∈ src, fromF (toF z) = z := by
    intro z hz
    have hzU : (z : X) ∈ Ux := hz
    obtain ⟨⟨y, s⟩, ⟨hyS, -⟩, hEq⟩ := hzU
    have hβz : β (z : X) = (y, s) := by rw [← hEq]; exact hβ_eq y s
    have hmem : toF z ∈ tgt := htoF_mem z hz
    apply Subtype.ext
    rw [hfromF_val (toF z) hmem]
    simp only [htoF_val z hz, hβz]
    have h1 : e y0 + (e y - e y0) = e y := by ring
    rw [h1, heS_map y hyS, ← hEq]
    simp only [neg_neg]
  have hright : ∀ q ∈ tgt, toF (fromF q) = q := by
    intro q hq
    have hq' : q.val.1 < ρ ∧ q.val.2 ∈ Ioo (-ε) ε := hq
    have hmem : fromF q ∈ src := hfromF_mem q hq
    apply Subtype.ext
    change (toF (fromF q)).val = q.val
    rw [htoF_val (fromF q) hmem]
    simp only [hfromF_val q hq', hβ_eq]
    apply Prod.ext
    · change -(-q.val.1) = q.val.1
      ring
    · change e (e.symm (e y0 + q.val.2)) - e y0 = q.val.2
      have hJ : e y0 + q.val.2 ∈ J := by
        constructor <;> linarith [hq'.2.1, hq'.2.2]
      rw [e.right_inv (hJtoTarget hJ)]
      ring
  -- Continuity of the two directions.
  have hcont_toF : ContinuousOn toF src := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous fun z : ↥src => (((z : ↥Z) : X)) :=
      Continuous.comp (g := fun z : ↥Z => (z : X)) (f := fun z : ↥src => (z : ↥Z))
        (continuous_subtypeVal (p := fun x : X => x ∈ Z))
        (continuous_subtypeVal (p := fun z : ↥Z => z ∈ src))
    have hmaps : ∀ z : ↥src, (((z : ↥Z) : X)) ∈ range c.b := by
      intro z
      obtain ⟨⟨y, s⟩, -, hEq⟩ := show ((z : ↥Z) : X) ∈ Ux from z.property
      exact ⟨(y, s), hEq⟩
    have hβc : Continuous fun z : ↥src => β (((z : ↥Z) : X)) := by
      simpa [Function.comp_def] using hβcont.comp_continuous hval hmaps
    have hβ1 : Continuous fun z : ↥src => (β (((z : ↥Z) : X))).1 :=
      continuous_fst.comp hβc
    have hmaps_e : ∀ z : ↥src, (β (((z : ↥Z) : X))).1 ∈ e.source := by
      intro z
      obtain ⟨⟨y, s⟩, ⟨hyS, -⟩, hEq⟩ := show ((z : ↥Z) : X) ∈ Ux from z.property
      have hβz : β (((z : ↥Z) : X)) = (y, s) := by rw [← hEq]; exact hβ_eq y s
      rw [hβz]
      exact hyS.1
    have heβ : Continuous fun z : ↥src => e (β (((z : ↥Z) : X))).1 := by
      simpa [Function.comp_def] using e.continuousOn.comp_continuous hβ1 hmaps_e
    have hpair : Continuous fun z : ↥src =>
        (-(β (((z : ↥Z) : X))).2, e (β (((z : ↥Z) : X))).1 - e y0) :=
      (continuous_snd.comp hβc).neg.prodMk (heβ.sub continuous_const)
    have hsub : Continuous fun z : ↥src =>
        (⟨(-(β (((z : ↥Z) : X))).2, e (β (((z : ↥Z) : X))).1 - e y0), by
          have hzrange : (((z : ↥Z) : X)) ∈ range c.b := hmaps z
          have hle : (β (((z : ↥Z) : X))).2 ≤ 0 :=
            hβnonpos (((z : ↥Z) : X)) (z : ↥Z).property hzrange
          linarith⟩ : HalfPlaneModel) :=
      hpair.subtype_mk _
    have hfun : (fun z : ↥src =>
        (⟨(-(β (((z : ↥Z) : X))).2, e (β (((z : ↥Z) : X))).1 - e y0), by
          have hzrange : (((z : ↥Z) : X)) ∈ range c.b := hmaps z
          have hle : (β (((z : ↥Z) : X))).2 ≤ 0 :=
            hβnonpos (((z : ↥Z) : X)) (z : ↥Z).property hzrange
          linarith⟩ : HalfPlaneModel)) = src.domRestrict toF := by
      funext z
      apply Subtype.ext
      rw [Set.domRestrict]
      exact (htoF_val (z : ↥Z) z.property).symm
    rw [← hfun]
    exact hsub
  have hcont_fromF : ContinuousOn fromF tgt := by
    rw [continuousOn_iff_continuous_domRestrict]
    let qv : ↥tgt → ℝ × ℝ := fun q => (q : HalfPlaneModel).val
    have hqv : Continuous qv := by
      change Continuous fun q : ↥tgt => ((q : HalfPlaneModel) : ℝ × ℝ)
      exact Continuous.comp (g := fun q : HalfPlaneModel => (q : ℝ × ℝ))
        (f := fun q : ↥tgt => (q : HalfPlaneModel))
        (continuous_subtypeVal (p := fun q : ℝ × ℝ => 0 ≤ q.1))
        (continuous_subtypeVal (p := fun q : HalfPlaneModel => q ∈ tgt))
    have hq1 : Continuous fun q : ↥tgt => (qv q).1 := continuous_fst.comp hqv
    have hq2 : Continuous fun q : ↥tgt => (qv q).2 := continuous_snd.comp hqv
    have harg : Continuous fun q : ↥tgt => e y0 + (qv q).2 := continuous_const.add hq2
    have hmemJ : ∀ q : ↥tgt, e y0 + (qv q).2 ∈ J := by
      intro q
      have hq := q.property
      constructor <;> linarith [hq.2.1, hq.2.2]
    have hsymm : Continuous fun q : ↥tgt => e.symm (e y0 + (qv q).2) := by
      have h := (e.continuousOn_symm).comp_continuous harg (fun q => hJtoTarget (hmemJ q))
      simpa [Function.comp_def] using h
    have hpair : Continuous fun q : ↥tgt =>
        (e.symm (e y0 + (qv q).2), -(qv q).1) := hsymm.prodMk hq1.neg
    have hbcont : Continuous fun q : ↥tgt =>
        c.b (e.symm (e y0 + (qv q).2), -(qv q).1) :=
      hb.isOpenEmbedding.continuous.comp hpair
    have hsub : Continuous fun q : ↥tgt =>
        (⟨c.b (e.symm (e y0 + (qv q).2), -(qv q).1), by
          refine hnegIic ⟨(e.symm (e y0 + (qv q).2), -(qv q).1), ⟨mem_univ _, ?_⟩, rfl⟩
          change -(qv q).1 ≤ 0
          have hq0 : 0 ≤ (qv q).1 := (q : HalfPlaneModel).property
          linarith⟩ : ↥Z) :=
      hbcont.subtype_mk _
    have hfun : (fun q : ↥tgt =>
        (⟨c.b (e.symm (e y0 + (qv q).2), -(qv q).1), by
          refine hnegIic ⟨(e.symm (e y0 + (qv q).2), -(qv q).1), ⟨mem_univ _, ?_⟩, rfl⟩
          change -(qv q).1 ≤ 0
          have hq0 : 0 ≤ (qv q).1 := (q : HalfPlaneModel).property
          linarith⟩ : ↥Z)) = tgt.domRestrict fromF := by
      funext q
      apply Subtype.ext
      rw [Set.domRestrict]
      exact (hfromF_val (q : HalfPlaneModel) q.property).symm
    rw [← hfun]
    exact hsub
  -- Package the chart.
  let φ : OpenPartialHomeomorph ↥Z HalfPlaneModel :=
    { toFun := toF
      invFun := fromF
      source := src
      target := tgt
      map_source' := htoF_mem
      map_target' := hfromF_mem
      left_inv' := hleft
      right_inv' := hright
      open_source := hsrc_open
      open_target := htgt_open
      continuousOn_toFun := hcont_toF
      continuousOn_invFun := hcont_fromF }
  refine ⟨φ, p, rfl, ?_, ?_, ?_, ?_⟩
  · -- `p ∈ φ.source`
    change (c.f y0 : X) ∈ Ux
    refine ⟨(y0, 0), ⟨?_, ?_⟩, hb.apply_zero y0⟩
    · refine ⟨hy0, ?_⟩
      change e y0 ∈ J
      constructor <;> linarith
    · change (0 : ℝ) ∈ Ioo (-ρ) ρ
      constructor <;> linarith
  · -- boundary is `{x = 0}`
    intro z hz
    have hzU : (z : X) ∈ Ux := hz
    obtain ⟨⟨y, s⟩, ⟨-, -⟩, hEq⟩ := hzU
    have hβz : β (z : X) = (y, s) := by rw [← hEq]; exact hβ_eq y s
    have hval : (φ z).val = (-s, e y - e y0) := by
      change (toF z).val = _
      rw [htoF_val z hz, hβz]
    rw [hval]
    change (z : X) ∈ range c.f ↔ -s = 0
    have hmemrange : (z : X) ∈ range c.f ↔ s = 0 := by
      rw [← hEq]
      exact hb.apply_mem_range_iff
    rw [hmemrange]
    constructor <;> intro h <;> linarith
  · -- source lies in `W`
    intro z hz
    have hzU : (z : X) ∈ Ux := hz
    obtain ⟨⟨y, s⟩, ⟨hyS, hs⟩, hEq⟩ := hzU
    have hβz : β (z : X) = (y, s) := by rw [← hEq]; exact hβ_eq y s
    have hle : s ≤ 0 := by
      simpa [hβz] using hβnonpos (z : X) z.property ⟨(y, s), hEq⟩
    have hmemV : s ∈ V := by
      apply hδsub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hle]
      have hs' : -ρ < s := hs.1
      linarith [hρδ, hs']
    have hyU : y ∈ U := by
      have hball : e y ∈ Metric.ball (e y0) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hJ := heS y hyS
        constructor <;> linarith [hJ.1, hJ.2]
      have hmem := hεsub hball
      obtain ⟨y', ⟨hy'src, hy'U⟩, hEq'⟩ := hmem
      have hyy : y' = y := e.injOn hy'src hyS.1 hEq'
      rw [← hyy]
      exact hy'U
    have hpairU : (y, s) ∈ U ×ˢ V := ⟨hyU, hmemV⟩
    have hW := hUV hpairU
    simpa [hEq] using hW
  · -- the normal ray maps to `(t, 0)`
    intro t hz hmem
    have hzU : (c.b (y0, -t) : X) ∈ Ux := hmem
    obtain ⟨⟨y, s⟩, ⟨-, -⟩, hEq⟩ := hzU
    have hβeq : β (c.b (y0, -t)) = (y, s) := by rw [← hEq]; exact hβ_eq y s
    have hβy0 : β (c.b (y0, -t)) = (y0, -t) := hβ_eq y0 (-t)
    have hpair : (y, s) = (y0, -t) := hβeq.symm.trans hβy0
    have hy : y = y0 := congrArg Prod.fst hpair
    have hs : s = -t := congrArg Prod.snd hpair
    have hval : (φ ⟨c.b (y0, -t), hz⟩).val = (-s, e y - e y0) := by
      change (toF ⟨c.b (y0, -t), hz⟩).val = _
      rw [htoF_val ⟨c.b (y0, -t), hz⟩ hmem, hβeq]
    rw [hval]
    apply Prod.ext
    · change -s = t
      rw [hs]
      ring
    · change e y - e y0 = 0
      rw [hy]
      ring

/-! ## The branch form of `exists_tameBoundaryRay_of_injective_path_and_base` -/

/-- **Boundary tame ray on a branch.**  Let `Z` be a branch of a filled hull with boundary
component `c`, `y0 : N` a boundary parameter and `p = c.f y0`.  Let `γ` be an injective proper
ray in `↥Z` based at `p` which
* is locally flat at every interior parameter (`hflat`, the arc-tameness input);
* enters an open neighbourhood `W` of a collar-normal segment `{c.b (y0, s) : s ∈ [-L, 0]}`
  only along that normal segment (`hsep`);
* avoids the boundary away from its basepoint (`hboundary`).

Then there is a `TameBoundaryRay ↥Z bd p`.  The base half-strip chart is supplied by
`exists_baseHalfStrip_of_branch`; the interior flatness and the reduction are those of
`exists_tameBoundaryRay_of_injective_path_and_base`. -/
theorem exists_tameBoundaryRay_of_branch {D : Set X}
    (c : BoundaryComponentData X N D) {Z : Set X} [T2Space ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (e : OpenPartialHomeomorph N ℝ) (y0 : N) (hy0 : y0 ∈ e.source)
    (p : ↥Z) (hpX : (p : X) = c.f y0)
    (γ : Path (p : OnePoint ↥Z) ∞) (hγ : Function.Injective γ)
    (hflat : ∀ t : ↥(Ioo (0 : ℝ) 1),
      ∃ φ : OpenPartialHomeomorph ↥Z (ℝ × ℝ),
        rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ
            ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈ φ.source ∧
          IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
            (range (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ)))
    (hsep : ∃ (L : ℝ) (W : Set X), 0 < L ∧ IsOpen W ∧
      (∀ s ∈ Icc (-L) 0, c.b (y0, s) ∈ W) ∧
      (∀ t : ↥(Ico (0 : ℝ) 1), (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t : X) ∈ W →
        (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t : X) = c.b (y0, -(t : ℝ))))
    (hboundary : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 →
      rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t ∉ {z : ↥Z | (z : X) ∈ range c.f}) :
    Nonempty (TameBoundaryRay ↥Z {z : ↥Z | (z : X) ∈ range c.f} p) := by
  classical
  obtain ⟨L, W, hL, hWopen, hWmem, hWsep⟩ := hsep
  obtain ⟨φ, p0, hp0X, hp0mem, hbd, hWsrc, hray⟩ :=
    exists_baseHalfStrip_of_branch c hZclosed hfront hZD hneg e y0 hy0 hWopen hL hWmem
  have hp0p : p0 = p := Subtype.ext (hp0X.trans hpX.symm)
  have hp_mem : p ∈ φ.source := by
    rw [← hp0p]; exact hp0mem
  have hray_apply : ∀ t : ↥(Ico (0 : ℝ) 1),
      rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t ∈ φ.source →
      (φ (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t)).val = ((t : ℝ), 0) := by
    intro t hmem
    have hWt : (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t : X) ∈ W := hWsrc _ hmem
    have ht : (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t : X) = c.b (y0, -(t : ℝ)) := hWsep t hWt
    have hz : c.b (y0, -(t : ℝ)) ∈ Z := by
      rw [← ht]; exact (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t).property
    have heq : (⟨c.b (y0, -(t : ℝ)), hz⟩ : ↥Z) = rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t := Subtype.ext ht.symm
    have hsrc : (⟨c.b (y0, -(t : ℝ)), hz⟩ : ↥Z) ∈ φ.source := by rw [heq]; exact hmem
    have h := hray (t : ℝ) hz hsrc
    rw [← heq]
    exact h
  refine exists_tameBoundaryRay_of_injective_path_and_base (Z := ↥Z)
    (bd := {z : ↥Z | (z : X) ∈ range c.f}) γ hγ hflat ?_ ?_ ?_
  · exact ⟨y0, hpX.symm⟩
  · exact hboundary
  · refine ⟨φ, hp_mem, ?_, ?_⟩
    · intro z hz
      exact hbd z hz
    · intro t ht
      have h := hray_apply t ht
      exact ⟨by rw [h], by rw [h]⟩

end BaseHalfStrip

/-! ## The collar-normal germ gives the separation from the chart source -/

section NormalGerm

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]

/-- A closed subspace of a normal space is normal. -/
lemma normalSpace_subtype_of_isClosed {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    {Z : Set Y} (hZ : IsClosed Z) : NormalSpace Z := by
  refine ⟨fun s t hs ht hst => ?_⟩
  obtain ⟨S, hS, hsEq⟩ := isClosed_induced_iff.mp hs
  obtain ⟨T, hT, htEq⟩ := isClosed_induced_iff.mp ht
  have hdisj : Disjoint (S ∩ Z) (T ∩ Z) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have hxZ : x ∈ Z := hx.2
    have hxS : (⟨x, hxZ⟩ : Z) ∈ s := by
      rw [← hsEq]
      exact hx.1
    have hxT : (⟨x, hxZ⟩ : Z) ∈ t := by
      rw [← htEq]
      exact hx'.1
    exact Set.disjoint_left.mp hst hxS hxT
  obtain ⟨U, V, hUopen, hVopen, hS0U, hT0V, hUV⟩ :=
    NormalSpace.normal (S ∩ Z) (T ∩ Z) (hS.inter hZ) (hT.inter hZ) hdisj
  refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hUopen.preimage continuous_subtypeVal,
    hVopen.preimage continuous_subtypeVal, ?_, ?_, ?_⟩
  · intro z hz
    rw [hsEq.symm] at hz
    exact hS0U ⟨hz, z.property⟩
  · intro z hz
    rw [htEq.symm] at hz
    exact hT0V ⟨hz, z.property⟩
  · rw [Set.disjoint_left]
    intro z hzU hzV
    exact Set.disjoint_left.mp hUV hzU hzV

/-- A compact parameter interval inside `[0,1)` is compact. -/
lemma isCompact_param_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) :
    IsCompact {t : ↥(Ico (0 : ℝ) 1) | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b} := by
  let f : ↥(Icc a b) → ↥(Ico (0 : ℝ) 1) := fun r =>
    ⟨r.val, ⟨le_trans ha r.property.1, lt_of_le_of_lt r.property.2 hb⟩⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have himg : f '' univ = {t : ↥(Ico (0 : ℝ) 1) | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b} := by
    ext t; constructor
    · rintro ⟨r, -, rfl⟩; exact r.property
    · intro ht; exact ⟨⟨(t : ℝ), ht⟩, mem_univ _, Subtype.ext rfl⟩
  rw [← himg]
  have : CompactSpace ↥(Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_univ.image hf

/-- **The tail of a proper ray is closed.**  For a continuous injective proper ray in a Hausdorff
weakly locally compact space, the image of the parameter tail `[a,1)` is closed. -/
lemma isClosed_range_tail_of_escapes {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [WeaklyLocallyCompactSpace Y] {ρ : ↥(Ico (0 : ℝ) 1) → Y} (hcont : Continuous ρ)
    (hesc : ∀ K : Set Y, IsCompact K → ∃ R : ℝ, R < 1 ∧
      ∀ t : ↥(Ico (0 : ℝ) 1), R < (t : ℝ) → ρ t ∉ K) {a : ℝ} (ha : 0 < a) :
    IsClosed (ρ '' {t : ↥(Ico (0 : ℝ) 1) | a ≤ (t : ℝ)}) := by
  classical
  set T : Set Y := ρ '' {t : ↥(Ico (0 : ℝ) 1) | a ≤ (t : ℝ)}
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨K, hKcomp, hKnhds⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds z
  have hzint : z ∈ interior K := mem_interior_iff_mem_nhds.mpr hKnhds
  obtain ⟨R, hR1, hR⟩ := hesc K hKcomp
  by_cases hRa : a ≤ R
  · let C : Set ↥(Ico (0 : ℝ) 1) := {t | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ R}
    have hCcomp : IsCompact C := isCompact_param_Icc ha.le hR1
    have hsub : T ∩ K ⊆ ρ '' C := by
      rintro y ⟨⟨t, ht, rfl⟩, hyK⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      by_contra hnot
      exact hR t (lt_of_not_ge hnot) hyK
    have hzcl : z ∈ closure (T ∩ K) := by
      rw [mem_closure_iff]
      intro V hVopen hzV
      obtain ⟨y, hy⟩ :=
        mem_closure_iff.mp hz (V ∩ interior K) (hVopen.inter isOpen_interior) ⟨hzV, hzint⟩
      exact ⟨y, hy.1.1, hy.2, interior_subset hy.1.2⟩
    have hρCclosed : IsClosed (ρ '' C) := (hCcomp.image hcont).isClosed
    have hzC : z ∈ ρ '' C := by
      have h := closure_mono hsub hzcl
      rwa [hρCclosed.closure_eq] at h
    obtain ⟨t, ht, rfl⟩ := hzC
    exact ⟨t, ht.1, rfl⟩
  · exfalso
    have hRa' : R < a := lt_of_not_ge hRa
    obtain ⟨y, hy⟩ :=
      mem_closure_iff.mp hz (interior K) isOpen_interior hzint
    obtain ⟨t, ht, rfl⟩ := hy.2
    exact hR t (lt_of_lt_of_le hRa' ht) (interior_subset hy.1)

end NormalGerm

section NormalGermRay

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]

/-- **Boundary tame ray on a branch from a collar-normal germ.**  This is the branch form of
`exists_tameBoundaryRay_of_branch` in which the separation condition `hsep` is replaced by the
local condition that the ray starts along the collar-normal segment `t ↦ c.b (y0, -t)`.  In a
normal weakly locally compact branch the remaining hypothesis `hsep` follows from properness:
the closed tail of the ray is disjoint from the compact initial normal segment, so they can be
separated by an open neighbourhood of the normal segment. -/
theorem exists_tameBoundaryRay_of_branch_normal {D : Set X}
    (c : BoundaryComponentData X N D) {Z : Set X}
    [T2Space ↥Z] [NormalSpace ↥Z] [WeaklyLocallyCompactSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (e : OpenPartialHomeomorph N ℝ) (y0 : N) (hy0 : y0 ∈ e.source)
    (p : ↥Z) (hpX : (p : X) = c.f y0)
    (γ : Path (p : OnePoint ↥Z) ∞) (hγ : Function.Injective γ)
    (hflat : ∀ t : ↥(Ioo (0 : ℝ) 1),
      ∃ φ : OpenPartialHomeomorph ↥Z (ℝ × ℝ),
        rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ
            ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈ φ.source ∧
          IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
            (range (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ)))
    (hnormal : ∃ a : ℝ, 0 < a ∧ ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) < a →
      (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t : X) = c.b (y0, -(t : ℝ)))
    (hboundary : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 →
      rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t ∉ {z : ↥Z | (z : X) ∈ range c.f}) :
    Nonempty (TameBoundaryRay ↥Z {z : ↥Z | (z : X) ∈ range c.f} p) := by
  classical
  obtain ⟨a0, ha0, hnorm0⟩ := hnormal
  let a : ℝ := min a0 (1 / 2)
  have ha : 0 < a := lt_min ha0 (by norm_num)
  have ha_le : a ≤ a0 := min_le_left _ _
  have ha_half : a ≤ 1 / 2 := min_le_right _ _
  have hnorm : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) < a →
      (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t : X) = c.b (y0, -(t : ℝ)) :=
    fun t ht => hnorm0 t (lt_of_lt_of_le ht ha_le)
  set ρ : ↥(Ico (0 : ℝ) 1) → ↥Z := rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ
  have hcont : Continuous ρ := continuous_rhoOfInjectivePath γ hγ
  have hinj : Function.Injective ρ := injective_rhoOfInjectivePath γ hγ
  have hesc := escapes_rhoOfInjectivePath γ hγ
  let C0 : Set ↥(Ico (0 : ℝ) 1) := {t | 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ a / 2}
  let S0 : Set ↥Z := ρ '' C0
  let T : Set ↥Z := ρ '' {t : ↥(Ico (0 : ℝ) 1) | a ≤ (t : ℝ)}
  have hC0comp : IsCompact C0 := isCompact_param_Icc le_rfl (by linarith)
  have hS0comp : IsCompact S0 := hC0comp.image hcont
  have hTclosed : IsClosed T := isClosed_range_tail_of_escapes hcont hesc ha
  have hdisj : Disjoint S0 T := by
    rw [Set.disjoint_left]
    rintro z ⟨t1, ht1, rfl⟩ ⟨t2, ht2, hEq⟩
    have hval : (t2 : ℝ) = (t1 : ℝ) := congrArg Subtype.val (hinj hEq)
    have ht2' : a ≤ (t2 : ℝ) := ht2
    linarith [ht1.2, ht2']
  obtain ⟨U1, U2, hU1open, -, hS0U1, hTU2, hUdisj⟩ :=
    NormalSpace.normal S0 T hS0comp.isClosed hTclosed hdisj
  -- an ambient open set cutting out `U1` in `Z`
  obtain ⟨W, hWopen, hWpre⟩ := isOpen_induced_iff.mp hU1open
  have hWmem : ∀ s ∈ Icc (-(a / 4)) 0, c.b (y0, s) ∈ W := by
    intro s hs
    let t : ↥(Ico (0 : ℝ) 1) := ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1, ha]⟩⟩
    have ht_lt : (t : ℝ) < a := by
      change -s < a
      linarith [hs.1, ha]
    have hρt : (ρ t : X) = c.b (y0, s) := by
      have h := hnorm t ht_lt
      have hneg : -(t : ℝ) = s := by change -(-s) = s; ring
      rw [hneg] at h
      exact h
    have hρtU1 : ρ t ∈ U1 := by
      refine hS0U1 ⟨t, ?_, rfl⟩
      change 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ a / 2
      constructor <;> linarith [hs.1, hs.2, ha]
    have hmemW : (ρ t : X) ∈ W := by
      have hmem : ρ t ∈ Subtype.val ⁻¹' W := by rwa [hWpre]
      exact hmem
    rw [← hρt]
    exact hmemW
  have hWsep : ∀ t : ↥(Ico (0 : ℝ) 1), (ρ t : X) ∈ W → (ρ t : X) = c.b (y0, -(t : ℝ)) := by
    intro t htW
    have hρtU1 : ρ t ∈ U1 := by
      have hmem : ρ t ∈ Subtype.val ⁻¹' W := htW
      rwa [hWpre] at hmem
    have hnotT : ρ t ∉ T := fun hT => Set.disjoint_left.mp hUdisj hρtU1 (hTU2 hT)
    have ht_lt : (t : ℝ) < a := by
      by_contra hnot
      exact hnotT ⟨t, le_of_not_gt hnot, rfl⟩
    exact hnorm t ht_lt
  exact exists_tameBoundaryRay_of_branch c hZclosed hfront hZD hneg e y0 hy0 p hpX γ hγ hflat
    ⟨a / 4, W, by linarith, hWopen, hWmem, hWsep⟩ hboundary

end NormalGermRay

/-! ## The arc-tameness form of the remaining gap -/

section ArcTame

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]

/-- **Branch ray modulo 2-dimensional arc tameness.**  The three ray hypotheses of
`exists_tameBoundaryRay_of_branch_normal` are reduced to a single geometric principle `harc`:
every injective proper ray in the branch `↥Z` is locally flat at interior parameters.  This is
the classical "every arc in a surface is tame" theorem.  It is not available in the library:
`TauCeti` has local flatness only for smooth/PL/bicollared embeddings and Schoenflies only for
(locally) bicollared spheres and for the circle, not for arbitrary Jordan curves or arcs.

The remaining concrete ray input is a simple proper ray in `↥Z` based at `p` which starts along
the collar-normal segment (`hnormal`) and avoids the boundary away from its basepoint
(`hboundary`).  `hsep` is then derived in `exists_tameBoundaryRay_of_branch_normal` from
normality and properness. -/
theorem exists_tameBoundaryRay_of_branch_of_arcTame {D : Set X}
    (c : BoundaryComponentData X N D) {Z : Set X}
    [T2Space ↥Z] [NormalSpace ↥Z] [WeaklyLocallyCompactSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (e : OpenPartialHomeomorph N ℝ) (y0 : N) (hy0 : y0 ∈ e.source)
    (p : ↥Z) (hpX : (p : X) = c.f y0)
    (harc : ∀ (q : ↥Z) (γ : Path (q : OnePoint ↥Z) ∞) (hγ : Function.Injective γ),
      ∀ t : ↥(Ioo (0 : ℝ) 1),
        ∃ φ : OpenPartialHomeomorph ↥Z (ℝ × ℝ),
          rhoOfInjectivePath (Z := ↥Z) (p := q) γ hγ
              ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈ φ.source ∧
            IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
              (range (rhoOfInjectivePath (Z := ↥Z) (p := q) γ hγ)))
    (γ : Path (p : OnePoint ↥Z) ∞) (hγ : Function.Injective γ)
    (hnormal : ∃ a : ℝ, 0 < a ∧ ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) < a →
      (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t : X) = c.b (y0, -(t : ℝ)))
    (hboundary : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 →
      rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t ∉ {z : ↥Z | (z : X) ∈ range c.f}) :
    Nonempty (TameBoundaryRay ↥Z {z : ↥Z | (z : X) ∈ range c.f} p) :=
  exists_tameBoundaryRay_of_branch_normal c hZclosed hfront hZD hneg e y0 hy0 p hpX γ hγ
    (fun t => harc p γ hγ t) hnormal hboundary

end ArcTame

/-! ## A real local coordinate on a connected component of a regular level -/

section RegularLevelComponentChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- **A local real coordinate on a component of a one-dimensional regular level.**
Let `g` be smooth on a two-dimensional boundaryless manifold and let `0` be a regular value.
With the regular-level atlas `regularLevelChartedSpace` on `Y = {x : M // g x = 0}`, every
connected component of `Y` carries a real chart at each of its points.  This is the chart of
the boundary parameter space `N i` used by `exists_baseHalfStrip_of_branch`. -/
lemma exists_chart_of_regularLevel_component {g : M → ℝ} (hg : ContMDiff IM 𝓘(ℝ) (⊤ : WithTop ℕ∞) g)
    (hreg : IsRegularValue IM 𝓘(ℝ) g 0) (hE : Module.finrank ℝ E = 2)
    (y0 : {x : M // g x = 0}) :
    ∃ e : OpenPartialHomeomorph ↥(connectedComponent y0) ℝ,
      (⟨y0, mem_connectedComponent⟩ : ↥(connectedComponent y0)) ∈ e.source := by
  classical
  have hg1 : ContMDiff IM 𝓘(ℝ) 1 g := hg.of_le le_top
  let : ChartedSpace (Fin 1 → ℝ) {x : M // g x = 0} :=
    regularLevelChartedSpace (𝕜 := ℝ) (f := g) (c := 0) (n := 1)
      (fun x _ => hg1.contMDiffAt) hreg (by rw [Module.finrank_self, hE])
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

end RegularLevelComponentChart

end

end TauCeti

end
