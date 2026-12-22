/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutPresentationFromTameRay
public import TauCeti.Topology.Retraction.CutNormalityAux
public import Mathlib.Topology.Separation.Regular

/-!
# Normality of the tame cut space

The tame cut space `TameCutSpace R hbd` is the quotient of the sigma of local cut spaces
`cutY R hbd i` over the cut cover `cutCover R hbd` by the overlap identifications.  The quotient
map `tameCutMk R hbd` is an open quotient map.

This file proves the topological properties of `TameCutSpace R hbd` leading to normality:

* `weaklyLocallyCompactSpace_tameCutSpace`: the tame cut space is weakly locally compact;
* `secondCountableTopology_tameCutSpace`: if `Z` is second countable then so is the tame cut space;
* `t2Space_tameCutSpace`: the tame cut space is Hausdorff;
* `normalSpace_tameCutSpace`: if `Z` is second countable then the tame cut space is normal.

Hausdorffness follows from the local analysis in `CutNormalityAux`: the quotient map is injective
on each local cut space, and the local cut spaces are Hausdorff; two points over the same point of
`Z` are separated inside a local chart, while points over different points of `Z` are separated by
disjoint neighbourhoods in `Z`.  Normality then follows from local compactness, Hausdorffness and
second countability (`WeaklyLocallyCompactSpace` + `T2Space` gives `RegularSpace`, and a regular
second-countable space is normal). -/

public section

noncomputable section

open Set Topology

namespace TauCeti

section TopologicalAux

/-! ### Auxiliary instances for the local models -/

instance weaklyLocallyCompactSpace_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace X] [WeaklyLocallyCompactSpace Y] :
    WeaklyLocallyCompactSpace (X ⊕ Y) where
  exists_compact_mem_nhds x := by
    cases x with
    | inl a =>
        obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds a
        exact ⟨Sum.inl '' K, hK.image continuous_inl, isOpenMap_inl.image_mem_nhds hKmem⟩
    | inr b =>
        obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds b
        exact ⟨Sum.inr '' K, hK.image continuous_inr, isOpenMap_inr.image_mem_nhds hKmem⟩

instance weaklyLocallyCompactSpace_sigma {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, WeaklyLocallyCompactSpace (Y i)] :
    WeaklyLocallyCompactSpace (Σ i, Y i) where
  exists_compact_mem_nhds a := by
    obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds a.2
    exact ⟨Sigma.mk a.1 '' K, hK.image continuous_sigmaMk,
      (isOpenMap_sigmaMk (i := a.1)).image_mem_nhds hKmem⟩

theorem weaklyLocallyCompactSpace_open_subtype {X : Type*} [TopologicalSpace X] [T2Space X]
    [WeaklyLocallyCompactSpace X] {U : Set X} (hU : IsOpen U) : WeaklyLocallyCompactSpace U := by
  have : LocallyCompactSpace X := inferInstance
  have : LocallyCompactSpace U := IsOpen.locallyCompactSpace hU
  infer_instance

instance weaklyLocallyCompactSpace_halfPlaneModel : WeaklyLocallyCompactSpace HalfPlaneModel :=
  (isClosed_le continuous_const (continuous_fst (X := ℝ) (Y := ℝ))).weaklyLocallyCompactSpace

instance weaklyLocallyCompactSpace_Qup : WeaklyLocallyCompactSpace ↥Qup :=
  isClosed_Qup.weaklyLocallyCompactSpace

instance weaklyLocallyCompactSpace_Qdown : WeaklyLocallyCompactSpace ↥Qdown :=
  isClosed_Qdown.weaklyLocallyCompactSpace

instance weaklyLocallyCompactSpace_slitUpperHalfPlane :
    WeaklyLocallyCompactSpace ↥SlitUpperHalfPlane :=
  (isClosed_le continuous_const continuous_snd).weaklyLocallyCompactSpace

instance weaklyLocallyCompactSpace_slitLowerHalfPlane :
    WeaklyLocallyCompactSpace ↥SlitLowerHalfPlane :=
  (isClosed_le continuous_snd continuous_const).weaklyLocallyCompactSpace

end TopologicalAux

section TameCutSpace

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z] {bd : Set Z}
  {p : Z}

instance weaklyLocallyCompactSpace_cutY (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) : WeaklyLocallyCompactSpace (cutY R hbd i) := by
  cases i with
  | none =>
      change WeaklyLocallyCompactSpace ↥((range R.ray.rho)ᶜ)
      exact weaklyLocallyCompactSpace_open_subtype (isClosed_range_ray R).isOpen_compl
  | some j =>
      cases j with
      | none =>
          change WeaklyLocallyCompactSpace
            ↥(((baseLocalCutGluing.q : (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹'
              (goodBaseChart R).target))
          exact weaklyLocallyCompactSpace_open_subtype
            ((goodBaseChart R).open_target.preimage baseLocalCutGluing.q.continuous)
      | some t =>
          change WeaklyLocallyCompactSpace
            ↥(((planeSlitGluing.q :
                (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
              (interiorChart R hbd t).target))
          exact weaklyLocallyCompactSpace_open_subtype
            ((interiorChart R hbd t).open_target.preimage planeSlitGluing.q.continuous)

/-- **The tame cut space is weakly locally compact.** -/
instance weaklyLocallyCompactSpace_tameCutSpace (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    WeaklyLocallyCompactSpace (TameCutSpace R hbd) :=
  (isOpenQuotientMap_tameCutMk R hbd).weaklyLocallyCompactSpace

instance secondCountableTopology_cutY (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    [SecondCountableTopology Z] (i : CutIndex) : SecondCountableTopology (cutY R hbd i) := by
  cases i with
  | none =>
      change SecondCountableTopology ↥((range R.ray.rho)ᶜ)
      infer_instance
  | some j =>
      cases j with
      | none =>
          change SecondCountableTopology
            ↥(((baseLocalCutGluing.q : (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹'
              (goodBaseChart R).target))
          infer_instance
      | some t =>
          change SecondCountableTopology
            ↥(((planeSlitGluing.q :
                (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
              (interiorChart R hbd t).target))
          infer_instance

lemma cutGluing_q_mem_cover (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) (x : cutY R hbd i) :
    ((tameLocalCutGluing R hbd i).q x : Z) ∈ cutCover R hbd i := by
  cases i with
  | none => exact x.property
  | some j =>
      cases j with
      | none =>
          change ((baseLocalCut R).q x : Z) ∈ (goodBaseChart R).source
          rw [baseLocalCut_q_apply R x]
          exact (goodBaseChart R).map_target x.property
      | some t =>
          change ((interiorLocalCut R hbd t).q x : Z) ∈ (interiorChart R hbd t).source
          rw [interiorLocalCut_q_apply R hbd t x]
          exact (interiorChart R hbd t).map_target x.property

/-- The piece of the cut space above the cover member `cutCover i`. -/
def tameCutPiece (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    Set (TameCutSpace R hbd) :=
  (tameCutGluing R hbd).q ⁻¹' (cutCover R hbd i)

lemma isOpen_tameCutPiece (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    IsOpen (tameCutPiece R hbd i) :=
  (isOpen_cutCover R hbd i).preimage (tameCutGluing R hbd).q.continuous

lemma tameCutPiece_eq_range (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    tameCutPiece R hbd i =
      range (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩) := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective (s := Relation.EqvGen.setoid (tameGlueRel R hbd)) y
    rcases a with ⟨j, aj⟩
    have hqj : ((tameLocalCutGluing R hbd j).q aj : Z) ∈ cutCover R hbd i := by
      have := hy
      change ((tameLocalCutGluing R hbd j).q aj : Z) ∈ cutCover R hbd i at this
      exact this
    let ov : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) j i := ⟨aj, hqj⟩
    let x : cutY R hbd i := (tameOverlapHomeo R hbd j i ov).val
    refine ⟨x, ?_⟩
    exact Quotient.sound
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨j, i, ov, rfl, rfl⟩))
  · rintro ⟨x, rfl⟩
    change ((tameLocalCutGluing R hbd i).q x : Z) ∈ cutCover R hbd i
    exact cutGluing_q_mem_cover R hbd i x

/-- The piece above `cutCover i` as an open quotient of the local cut space `cutY i`. -/
noncomputable def tamePieceMap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    cutY R hbd i → ↥(tameCutPiece R hbd i) :=
  fun x => ⟨tameCutMk R hbd ⟨i, x⟩, by
    have hmem : tameCutMk R hbd ⟨i, x⟩ ∈
        range (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩) := ⟨x, rfl⟩
    rwa [← tameCutPiece_eq_range R hbd i] at hmem⟩

lemma continuous_tamePieceMap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    Continuous (tamePieceMap R hbd i) :=
  (continuous_tameCutMk_sigma R hbd i).subtype_mk _

lemma surjective_tamePieceMap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    Function.Surjective (tamePieceMap R hbd i) := by
  intro y
  have hy : (y : TameCutSpace R hbd) ∈
      range (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩) := by
    rw [← tameCutPiece_eq_range R hbd i]
    exact y.property
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

lemma isOpenMap_tamePieceMap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    IsOpenMap (tamePieceMap R hbd i) := by
  have hfun : (tamePieceMap R hbd i) =
      (tameCutPiece R hbd i).codRestrict
        (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩)
        (fun x => (tamePieceMap R hbd i x).property) := by
    funext x; rfl
  rw [hfun]
  exact ((isOpenMap_tameCutMk R hbd).comp isOpenMap_sigmaMk).codRestrict _

lemma isOpenQuotientMap_tamePieceMap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) : IsOpenQuotientMap (tamePieceMap R hbd i) :=
  ⟨surjective_tamePieceMap R hbd i, continuous_tamePieceMap R hbd i,
    isOpenMap_tamePieceMap R hbd i⟩

instance secondCountableTopology_tameCutPiece (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    [SecondCountableTopology Z] (i : CutIndex) :
    SecondCountableTopology ↥(tameCutPiece R hbd i) :=
  (isOpenQuotientMap_tamePieceMap R hbd i).secondCountableTopology

/-- **Second countability of the tame cut space.** -/
theorem secondCountableTopology_tameCutSpace (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    [SecondCountableTopology Z] : SecondCountableTopology (TameCutSpace R hbd) := by
  have hL : IsLindelof (univ : Set Z) := isLindelof_univ
  obtain ⟨r, hr, hcov⟩ := hL.elim_countable_subcover (cutCover R hbd) (isOpen_cutCover R hbd)
    (by intro z _; exact mem_iUnion.mpr (cutCover_covers R hbd z))
  have : Countable r := hr
  let V : r → Set (TameCutSpace R hbd) := fun i => tameCutPiece R hbd i.val
  have hVo : ∀ i : r, IsOpen (V i) := fun i => isOpen_tameCutPiece R hbd i.val
  have hcov' : (⋃ i : r, V i) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    have hy : ((tameCutGluing R hbd).q y : Z) ∈ ⋃ i ∈ r, cutCover R hbd i :=
      hcov (mem_univ _)
    rcases mem_iUnion.mp hy with ⟨i, hi⟩
    rcases mem_iUnion.mp hi with ⟨hir, hzi⟩
    exact ⟨⟨i, hir⟩, hzi⟩
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hVo hcov'

/-- **Hausdorffness of the tame cut space.** -/
theorem t2Space_tameCutSpace (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    T2Space (TameCutSpace R hbd) := by
  rw [t2Space_iff_disjoint_nhds]
  intro y1 y2 hne
  by_cases hq : ((tameCutGluing R hbd).q y1 : Z) = ((tameCutGluing R hbd).q y2 : Z)
  · -- the two points lie over the same point of `Z`: separate them in one local chart
    obtain ⟨i, hi⟩ := cutCover_covers R hbd ((tameCutGluing R hbd).q y1 : Z)
    have hy1 : y1 ∈ tameCutPiece R hbd i := by
      change ((tameCutGluing R hbd).q y1 : Z) ∈ cutCover R hbd i
      exact hi
    have hy2 : y2 ∈ tameCutPiece R hbd i := by
      change ((tameCutGluing R hbd).q y2 : Z) ∈ cutCover R hbd i
      rw [← hq]
      exact hi
    have hy1' : y1 ∈ range (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩) := by
      rw [← tameCutPiece_eq_range R hbd i]; exact hy1
    have hy2' : y2 ∈ range (fun x : cutY R hbd i => tameCutMk R hbd ⟨i, x⟩) := by
      rw [← tameCutPiece_eq_range R hbd i]; exact hy2
    obtain ⟨a1, ha1⟩ := hy1'
    obtain ⟨a2, ha2⟩ := hy2'
    have ha_ne : a1 ≠ a2 := by
      intro h
      apply hne
      rw [← ha1, ← ha2, h]
    obtain ⟨A1, A2, hA1o, hA2o, ha1A, ha2A, hA12⟩ := t2_separation ha_ne
    let τ : cutY R hbd i → TameCutSpace R hbd := fun x => tameCutMk R hbd ⟨i, x⟩
    have hτ_open : IsOpenMap τ := isOpenMap_tameCutMk_sigma R hbd i
    have hτ_inj : Function.Injective τ := injective_tameCutMk_sigma R hbd i
    refine Filter.disjoint_iff.mpr ⟨τ '' A1, ?_, τ '' A2, ?_, ?_⟩
    · exact (hτ_open A1 hA1o).mem_nhds (by rw [← ha1]; exact ⟨a1, ha1A, rfl⟩)
    · exact (hτ_open A2 hA2o).mem_nhds (by rw [← ha2]; exact ⟨a2, ha2A, rfl⟩)
    · rw [Set.disjoint_left]
      rintro w ⟨x1, hx1, rfl⟩ ⟨x2, hx2, hxEq⟩
      have hx : x1 = x2 := hτ_inj hxEq.symm
      subst hx
      exact Set.disjoint_left.mp hA12 hx1 hx2
  · -- the images in `Z` are distinct: pull back disjoint neighbourhoods from `Z`
    obtain ⟨U, V, hUo, hVo, hq1U, hq2V, hUV⟩ := t2_separation hq
    refine Filter.disjoint_iff.mpr
      ⟨((tameCutGluing R hbd).q : TameCutSpace R hbd → Z) ⁻¹' U,
        (hUo.preimage (tameCutGluing R hbd).q.continuous).mem_nhds hq1U,
        ((tameCutGluing R hbd).q : TameCutSpace R hbd → Z) ⁻¹' V,
        (hVo.preimage (tameCutGluing R hbd).q.continuous).mem_nhds hq2V,
        hUV.preimage (tameCutGluing R hbd).q⟩

/-- **Normality of the tame cut space** from second countability of `Z` and Hausdorffness of the
tame cut space. -/
theorem normalSpace_tameCutSpace_of_t2 (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    [SecondCountableTopology Z] [T2Space (TameCutSpace R hbd)] :
    NormalSpace (TameCutSpace R hbd) := by
  have : SecondCountableTopology (TameCutSpace R hbd) := secondCountableTopology_tameCutSpace R hbd
  have : RegularSpace (TameCutSpace R hbd) := inferInstance
  exact NormalSpace.of_regularSpace_secondCountableTopology

/-- **Normality of the tame cut space.**  If `Z` is second countable then the tame cut space
`TameCutSpace R hbd` is normal; no normality assumption on `Z` is needed. -/
theorem normalSpace_tameCutSpace (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    [SecondCountableTopology Z] : NormalSpace (TameCutSpace R hbd) := by
  have : T2Space (TameCutSpace R hbd) := t2Space_tameCutSpace R hbd
  exact normalSpace_tameCutSpace_of_t2 R hbd

/-! ### Typeclass instances

These instances let the typeclass mechanism supply the Hausdorffness, second countability and
normality of `TameCutSpace R hbd` in the applications, in particular to discharge the
`[NormalSpace (TameCutSpace R hbd)]` argument of `exists_cutPresentation_of_tameBoundaryRay` from
`[SecondCountableTopology Z]`. -/

instance instT2Space_tameCutSpace (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    T2Space (TameCutSpace R hbd) :=
  t2Space_tameCutSpace R hbd

instance instSecondCountableTopology_tameCutSpace (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    [SecondCountableTopology Z] : SecondCountableTopology (TameCutSpace R hbd) :=
  secondCountableTopology_tameCutSpace R hbd

instance instNormalSpace_tameCutSpace (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    [SecondCountableTopology Z] : NormalSpace (TameCutSpace R hbd) :=
  normalSpace_tameCutSpace R hbd

end TameCutSpace

section TameBoundaryRayPresentation

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z] {bd : Set Z}
  {p : Z}

/-- **A cut presentation from a tame boundary ray**, with the normality of the cut space derived
from second countability of `Z` rather than assumed.  This is
`exists_cutPresentation_of_tameBoundaryRay` with its `[NormalSpace (TameCutSpace R hbd)]` argument
discharged by `normalSpace_tameCutSpace`; the bank-coherence and boundary-continuity inputs remain
explicit. -/
theorem exists_cutPresentation_of_tameBoundaryRay_of_secondCountable
    [SecondCountableTopology Z] (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D)) :
    Nonempty (CutPresentation Z bd) :=
  @exists_cutPresentation_of_tameBoundaryRay Z _ bd p _ _ R hbd D hbank hcont
    (normalSpace_tameCutSpace R hbd)

end TameBoundaryRayPresentation

end TauCeti

end

end
