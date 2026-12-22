/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.PlaneSlitBridge

/-!
# Base slit model over the positive half-plane

Identification of the base slit model over `{x > 0}` with the plane slit model, the
base/interior transition and the tail overlaps.
-/

public section

open Set Topology Filter

namespace TauCeti
noncomputable section

/-! ### The base model over `{x > 0}` and the plane slit model -/

/-- The underlying plane region of a set `T` of points of the base half-plane model. -/
@[expose] def baseTargetPlane (T : Set HalfPlaneModel) : Set (ℝ × ℝ) :=
  {p | ∃ h : 0 ≤ p.1, (⟨p, h⟩ : HalfPlaneModel) ∈ T}

lemma baseTargetPlane_mem_of_mem (T : Set HalfPlaneModel) {q : HalfPlaneModel} (hq : q ∈ T) :
    q.val ∈ baseTargetPlane T :=
  ⟨q.property, by simpa using hq⟩

@[simp] lemma baseLocalCutGluing_q_inl (a : ↥Qup) :
    baseLocalCutGluing.q (Sum.inl a) = a.val := rfl

@[simp] lemma baseLocalCutGluing_q_inr (b : ↥Qdown) :
    baseLocalCutGluing.q (Sum.inr b) = b.val := rfl

@[expose] def baseCutUpperPiece (T : Set HalfPlaneModel) :
    Set ↥(baseLocalCutGluing.q ⁻¹' T) :=
  {y | ∃ a : ↥Qup, y.val = Sum.inl a}

@[expose] def baseCutLowerPiece (T : Set HalfPlaneModel) :
    Set ↥(baseLocalCutGluing.q ⁻¹' T) :=
  {y | ∃ b : ↥Qdown, y.val = Sum.inr b}

lemma isOpen_baseCutUpperPiece (T : Set HalfPlaneModel) : IsOpen (baseCutUpperPiece T) := by
  have hpre : baseCutUpperPiece T =
      (fun y : ↥(baseLocalCutGluing.q ⁻¹' T) => y.val) ⁻¹'
        (Set.range (Sum.inl : ↥Qup → ↥Qup ⊕ ↥Qdown)) := by
    ext y; constructor
    · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
    · rintro ⟨a, ha⟩; exact ⟨a, ha.symm⟩
  rw [hpre]
  exact isOpen_range_inl.preimage continuous_subtypeVal

lemma isOpen_baseCutLowerPiece (T : Set HalfPlaneModel) : IsOpen (baseCutLowerPiece T) := by
  have hpre : baseCutLowerPiece T =
      (fun y : ↥(baseLocalCutGluing.q ⁻¹' T) => y.val) ⁻¹'
        (Set.range (Sum.inr : ↥Qdown → ↥Qup ⊕ ↥Qdown)) := by
    ext y; constructor
    · rintro ⟨b, hb⟩; exact ⟨b, hb.symm⟩
    · rintro ⟨b, hb⟩; exact ⟨b, hb.symm⟩
  rw [hpre]
  exact isOpen_range_inr.preimage continuous_subtypeVal

lemma baseCut_piece_cover (T : Set HalfPlaneModel) (y : ↥(baseLocalCutGluing.q ⁻¹' T)) :
    y ∈ baseCutUpperPiece T ∨ y ∈ baseCutLowerPiece T := by
  rcases y with ⟨s, hy⟩
  cases s with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr b => exact Or.inr ⟨b, rfl⟩

/-- The canonical map from the base slit model to the plane slit model (identity on values). -/
def baseModelToPlaneFun (T : Set HalfPlaneModel) :
    ↥(baseLocalCutGluing.q ⁻¹' T) → PlaneSlit (baseTargetPlane T)
  | ⟨Sum.inl a, hy⟩ =>
      mkUpperSlit a.val.val (baseTargetPlane_mem_of_mem T (by simpa using hy)) a.property
  | ⟨Sum.inr b, hy⟩ =>
      mkLowerSlit b.val.val (baseTargetPlane_mem_of_mem T (by simpa using hy)) b.property

/-- The inverse map from the plane slit model to the base slit model. -/
noncomputable def planeToBaseFun (T : Set HalfPlaneModel) :
    PlaneSlit (baseTargetPlane T) → ↥(baseLocalCutGluing.q ⁻¹' T)
  | ⟨Sum.inl a, hz⟩ =>
      let h : 0 ≤ a.val.1 := Classical.choose hz
      have hT : (⟨a.val, h⟩ : HalfPlaneModel) ∈ T := by
        simpa [planeSlitMap] using Classical.choose_spec hz
      ⟨Sum.inl (⟨⟨a.val, h⟩, a.property⟩ : ↥Qup), by simpa using hT⟩
  | ⟨Sum.inr b, hz⟩ =>
      let h : 0 ≤ b.val.1 := Classical.choose hz
      have hT : (⟨b.val, h⟩ : HalfPlaneModel) ∈ T := by
        simpa [planeSlitMap] using Classical.choose_spec hz
      ⟨Sum.inr (⟨⟨b.val, h⟩, b.property⟩ : ↥Qdown), by simpa using hT⟩

def baseUpperPieceFun (T : Set HalfPlaneModel)
    (y : {y : ↥(baseLocalCutGluing.q ⁻¹' T) // y ∈ baseCutUpperPiece T}) :
    PlaneSlit (baseTargetPlane T) :=
  mkUpperSlit (baseLocalCutGluing.q y.val.val).val
    (baseTargetPlane_mem_of_mem T y.val.property)
    (by
      rcases y.property with ⟨a, ha⟩
      rw [ha]
      change 0 ≤ (a.val.val).2
      exact a.property)

def baseLowerPieceFun (T : Set HalfPlaneModel)
    (y : {y : ↥(baseLocalCutGluing.q ⁻¹' T) // y ∈ baseCutLowerPiece T}) :
    PlaneSlit (baseTargetPlane T) :=
  mkLowerSlit (baseLocalCutGluing.q y.val.val).val
    (baseTargetPlane_mem_of_mem T y.val.property)
    (by
      rcases y.property with ⟨b, hb⟩
      rw [hb]
      change (b.val.val).2 ≤ 0
      exact b.property)

lemma continuous_baseUpperPieceFun (T : Set HalfPlaneModel) :
    Continuous (baseUpperPieceFun T) := by
  have hz : Continuous
      (fun y : {y : ↥(baseLocalCutGluing.q ⁻¹' T) // y ∈ baseCutUpperPiece T} =>
        (baseLocalCutGluing.q y.val.val).val) :=
    continuous_subtypeVal.comp (baseLocalCutGluing.q.continuous.comp
      (continuous_subtypeVal.comp continuous_subtypeVal))
  have h := continuous_mkUpperSlit hz
    (fun y => baseTargetPlane_mem_of_mem T y.val.property)
    (fun y => by
      rcases y.property with ⟨a, ha⟩
      rw [ha]
      change 0 ≤ (a.val.val).2
      exact a.property)
  exact h.congr (fun y => Subtype.ext rfl)

lemma continuous_baseLowerPieceFun (T : Set HalfPlaneModel) :
    Continuous (baseLowerPieceFun T) := by
  have hz : Continuous
      (fun y : {y : ↥(baseLocalCutGluing.q ⁻¹' T) // y ∈ baseCutLowerPiece T} =>
        (baseLocalCutGluing.q y.val.val).val) :=
    continuous_subtypeVal.comp (baseLocalCutGluing.q.continuous.comp
      (continuous_subtypeVal.comp continuous_subtypeVal))
  have h := continuous_mkLowerSlit hz
    (fun y => baseTargetPlane_mem_of_mem T y.val.property)
    (fun y => by
      rcases y.property with ⟨b, hb⟩
      rw [hb]
      change (b.val.val).2 ≤ 0
      exact b.property)
  exact h.congr (fun y => Subtype.ext rfl)

lemma continuous_baseModelToPlaneFun (T : Set HalfPlaneModel) :
    Continuous (baseModelToPlaneFun T) := by
  have hA : IsOpen (baseCutUpperPiece T) := isOpen_baseCutUpperPiece T
  have hB : IsOpen (baseCutLowerPiece T) := isOpen_baseCutLowerPiece T
  have hcover : ∀ y : ↥(baseLocalCutGluing.q ⁻¹' T),
      y ∈ baseCutUpperPiece T ∨ y ∈ baseCutLowerPiece T := baseCut_piece_cover T
  refine continuous_of_open_cover hA hB hcover ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (baseCutUpperPiece T).domRestrict (baseModelToPlaneFun T) =
        baseUpperPieceFun T := by
      funext y
      rcases y with ⟨⟨s, hy⟩, hpiece⟩
      cases s with
      | inl a => apply Subtype.ext; rfl
      | inr b =>
          exfalso
          rcases hpiece with ⟨a, ha⟩
          exact Sum.inr_ne_inl ha
    rw [hEq]
    exact continuous_baseUpperPieceFun T
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (baseCutLowerPiece T).domRestrict (baseModelToPlaneFun T) =
        baseLowerPieceFun T := by
      funext y
      rcases y with ⟨⟨s, hy⟩, hpiece⟩
      cases s with
      | inl a =>
          exfalso
          rcases hpiece with ⟨b, hb⟩
          exact Sum.inl_ne_inr hb
      | inr b => apply Subtype.ext; rfl
    rw [hEq]
    exact continuous_baseLowerPieceFun T


lemma planeSlit_mem_baseTargetPlane {T : Set HalfPlaneModel} (s : PlaneSlit (baseTargetPlane T)) :
    ∃ h : 0 ≤ (planeSlitMap s.val).1, (⟨planeSlitMap s.val, h⟩ : HalfPlaneModel) ∈ T := by
  simpa [baseTargetPlane] using s.property

lemma planeSlit_choose_mem {T : Set HalfPlaneModel} (s : PlaneSlit (baseTargetPlane T)) :
    (⟨planeSlitMap s.val, Classical.choose (planeSlit_mem_baseTargetPlane s)⟩ : HalfPlaneModel) ∈ T :=
  Classical.choose_spec (planeSlit_mem_baseTargetPlane s)
@[expose] noncomputable def planeUpperHalfPlane (T : Set HalfPlaneModel)
    (z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitUpperPiece (baseTargetPlane T)}) :
    HalfPlaneModel :=
  ⟨planeSlitMap z.val.val, Classical.choose (planeSlit_mem_baseTargetPlane z.val)⟩

lemma continuous_planeUpperHalfPlane (T : Set HalfPlaneModel) :
    Continuous (planeUpperHalfPlane T) :=
  (continuous_planeSlitMap.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
    (fun z => Classical.choose (planeSlit_mem_baseTargetPlane z.val))

@[expose] noncomputable def planeUpperBaseY (T : Set HalfPlaneModel)
    (z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitUpperPiece (baseTargetPlane T)}) :
    ↥Qup :=
  ⟨planeUpperHalfPlane T z, by
    rcases z.property with ⟨a, ha⟩
    have hval : planeSlitMap z.val.val = a.val := by
      rw [show z.val.val = Sum.inl a from ha]; rfl
    change 0 ≤ (planeSlitMap z.val.val).2
    rw [hval]
    exact a.property⟩

lemma continuous_planeUpperBaseY (T : Set HalfPlaneModel) :
    Continuous (planeUpperBaseY T) :=
  (continuous_planeUpperHalfPlane T).subtype_mk (fun z => by
    rcases z.property with ⟨a, ha⟩
    have hval : planeSlitMap z.val.val = a.val := by
      rw [show z.val.val = Sum.inl a from ha]; rfl
    change 0 ≤ (planeSlitMap z.val.val).2
    rw [hval]
    exact a.property)

lemma planeUpperToBaseMem (T : Set HalfPlaneModel)
    (z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitUpperPiece (baseTargetPlane T)}) :
    baseLocalCutGluing.q (Sum.inl (planeUpperBaseY T z)) ∈ T := by
  have hT : planeUpperHalfPlane T z ∈ T := by
    rcases z.property with ⟨a, ha⟩
    have hval : planeSlitMap z.val.val = a.val := by
      rw [show z.val.val = Sum.inl a from ha]; rfl
    simpa [planeUpperHalfPlane, hval] using planeSlit_choose_mem z.val
  exact hT

@[expose] noncomputable def planeUpperToBasePieceFun (T : Set HalfPlaneModel)
    (z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitUpperPiece (baseTargetPlane T)}) :
    ↥(baseLocalCutGluing.q ⁻¹' T) :=
  ⟨Sum.inl (planeUpperBaseY T z), planeUpperToBaseMem T z⟩

lemma continuous_planeUpperToBasePieceFun (T : Set HalfPlaneModel) :
    Continuous (planeUpperToBasePieceFun T) := by
  have hsum : Continuous
      (fun z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitUpperPiece (baseTargetPlane T)} =>
        (Sum.inl (planeUpperBaseY T z) : ↥Qup ⊕ ↥Qdown)) :=
    continuous_inl.comp (continuous_planeUpperBaseY T)
  exact hsum.subtype_mk (fun z => planeUpperToBaseMem T z)

@[expose] noncomputable def planeLowerHalfPlane (T : Set HalfPlaneModel)
    (z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitLowerPiece (baseTargetPlane T)}) :
    HalfPlaneModel :=
  ⟨planeSlitMap z.val.val, Classical.choose (planeSlit_mem_baseTargetPlane z.val)⟩

lemma continuous_planeLowerHalfPlane (T : Set HalfPlaneModel) :
    Continuous (planeLowerHalfPlane T) :=
  (continuous_planeSlitMap.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
    (fun z => Classical.choose (planeSlit_mem_baseTargetPlane z.val))

@[expose] noncomputable def planeLowerBaseY (T : Set HalfPlaneModel)
    (z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitLowerPiece (baseTargetPlane T)}) :
    ↥Qdown :=
  ⟨planeLowerHalfPlane T z, by
    rcases z.property with ⟨b, hb⟩
    have hval : planeSlitMap z.val.val = b.val := by
      rw [show z.val.val = Sum.inr b from hb]; rfl
    change (planeSlitMap z.val.val).2 ≤ 0
    rw [hval]
    exact b.property⟩

lemma continuous_planeLowerBaseY (T : Set HalfPlaneModel) :
    Continuous (planeLowerBaseY T) :=
  (continuous_planeLowerHalfPlane T).subtype_mk (fun z => by
    rcases z.property with ⟨b, hb⟩
    have hval : planeSlitMap z.val.val = b.val := by
      rw [show z.val.val = Sum.inr b from hb]; rfl
    change (planeSlitMap z.val.val).2 ≤ 0
    rw [hval]
    exact b.property)

lemma planeLowerToBaseMem (T : Set HalfPlaneModel)
    (z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitLowerPiece (baseTargetPlane T)}) :
    baseLocalCutGluing.q (Sum.inr (planeLowerBaseY T z)) ∈ T := by
  have hT : planeLowerHalfPlane T z ∈ T := by
    rcases z.property with ⟨b, hb⟩
    have hval : planeSlitMap z.val.val = b.val := by
      rw [show z.val.val = Sum.inr b from hb]; rfl
    simpa [planeLowerHalfPlane, hval] using planeSlit_choose_mem z.val
  exact hT

@[expose] noncomputable def planeLowerToBasePieceFun (T : Set HalfPlaneModel)
    (z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitLowerPiece (baseTargetPlane T)}) :
    ↥(baseLocalCutGluing.q ⁻¹' T) :=
  ⟨Sum.inr (planeLowerBaseY T z), planeLowerToBaseMem T z⟩

lemma continuous_planeLowerToBasePieceFun (T : Set HalfPlaneModel) :
    Continuous (planeLowerToBasePieceFun T) := by
  have hsum : Continuous
      (fun z : {z : PlaneSlit (baseTargetPlane T) // z ∈ PlaneSlitLowerPiece (baseTargetPlane T)} =>
        (Sum.inr (planeLowerBaseY T z) : ↥Qup ⊕ ↥Qdown)) :=
    continuous_inr.comp (continuous_planeLowerBaseY T)
  exact hsum.subtype_mk (fun z => planeLowerToBaseMem T z)

lemma continuous_planeToBaseFun (T : Set HalfPlaneModel) :
    Continuous (planeToBaseFun T) := by
  have hA : IsOpen (PlaneSlitUpperPiece (baseTargetPlane T)) :=
    isOpen_planeSlitUpperPiece (baseTargetPlane T)
  have hB : IsOpen (PlaneSlitLowerPiece (baseTargetPlane T)) :=
    isOpen_planeSlitLowerPiece (baseTargetPlane T)
  have hcover : ∀ z : PlaneSlit (baseTargetPlane T),
      z ∈ PlaneSlitUpperPiece (baseTargetPlane T) ∨ z ∈ PlaneSlitLowerPiece (baseTargetPlane T) :=
    planeSlit_piece_cover (baseTargetPlane T)
  refine continuous_of_open_cover hA hB hcover ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (PlaneSlitUpperPiece (baseTargetPlane T)).domRestrict (planeToBaseFun T) =
        planeUpperToBasePieceFun T := by
      funext z
      rcases z with ⟨⟨s, hz⟩, hpiece⟩
      cases s with
      | inl a => apply Subtype.ext; rfl
      | inr b =>
          exfalso
          rcases hpiece with ⟨q, hq⟩
          exact Sum.inr_ne_inl hq
    rw [hEq]
    exact continuous_planeUpperToBasePieceFun T
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (PlaneSlitLowerPiece (baseTargetPlane T)).domRestrict (planeToBaseFun T) =
        planeLowerToBasePieceFun T := by
      funext z
      rcases z with ⟨⟨s, hz⟩, hpiece⟩
      cases s with
      | inl a =>
          exfalso
          rcases hpiece with ⟨q, hq⟩
          exact Sum.inl_ne_inr hq
      | inr b => apply Subtype.ext; rfl
    rw [hEq]
    exact continuous_planeLowerToBasePieceFun T

/-- **Identification of the base slit model with the plane slit model** (identity on values). -/
@[expose] noncomputable def baseModelToPlane (T : Set HalfPlaneModel) :
    ↥(baseLocalCutGluing.q ⁻¹' T) ≃ₜ PlaneSlit (baseTargetPlane T) where
  toFun := baseModelToPlaneFun T
  invFun := planeToBaseFun T
  left_inv := by
    intro y
    rcases y with ⟨s, hy⟩
    cases s with
    | inl a =>
        apply Subtype.ext
        apply congrArg Sum.inl
        apply Subtype.ext
        apply Subtype.ext
        rfl
    | inr b =>
        apply Subtype.ext
        apply congrArg Sum.inr
        apply Subtype.ext
        apply Subtype.ext
        rfl
  right_inv := by
    intro z
    rcases z with ⟨s, hz⟩
    cases s with
    | inl a =>
        apply Subtype.ext
        rfl
    | inr b =>
        apply Subtype.ext
        rfl
  continuous_toFun := continuous_baseModelToPlaneFun T
  continuous_invFun := continuous_planeToBaseFun T

@[simp] lemma planeSlitMap_baseModelToPlane (T : Set HalfPlaneModel)
    (z : ↥(baseLocalCutGluing.q ⁻¹' T)) :
    planeSlitMap (baseModelToPlane T z).val = (baseLocalCutGluing.q z.val).val := by
  rcases z with ⟨s, hs⟩
  cases s with
  | inl a => rfl
  | inr b => rfl

end
end TauCeti
