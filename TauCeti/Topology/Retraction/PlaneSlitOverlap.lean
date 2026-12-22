/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.PlaneSlitBase
public import TauCeti.Topology.Retraction.PlaneSlitHomeo

/-!
# Overlap homeomorphisms for the tame boundary ray cut cover

For the open cover `cutCover R hbd` of a tame boundary ray, we construct the overlap
homeomorphisms `hq` between the local cut models over chart intersections and prove their
compatibility with the folding maps.
-/

public section

open Set Topology Filter

namespace TauCeti
noncomputable section

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z]
  {bd : Set Z} {p : Z}

/-- The overlap space between the local cut models indexed by `i` and `j`. -/
abbrev CutOv (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i j : CutIndex) : Type :=
  @Overlap Z _ CutIndex (cutCover R hbd) (cutY R hbd) (fun _ => inferInstance)
    (cutGluing R hbd) i j

/-! ### Generic helpers -/

lemma homeomorph_setCongr_apply_val {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : s = t) (x : ↥s) : ((Homeomorph.setCongr h) x).val = x.val := rfl

/-- Transporting a plane slit model along an equality of the base regions. -/
@[expose] def planeSlitSetCongr {T T' : Set (ℝ × ℝ)} (h : T = T') :
    PlaneSlit T ≃ₜ PlaneSlit T' :=
  Homeomorph.ofEqSubtypes (by funext s; apply propext; rw [h])

@[simp] lemma planeSlitSetCongr_apply_val {T T' : Set (ℝ × ℝ)} (h : T = T')
    (y : PlaneSlit T) : (planeSlitSetCongr h y).val = y.val := rfl

/-- Restricting the base region of a plane slit model. -/
@[expose] def planeSlitRestrict {X Y : Set (ℝ × ℝ)} (hsub : Y ⊆ X) :
    {y : PlaneSlit X // planeSlitMap y.val ∈ Y} ≃ₜ PlaneSlit Y := by
  have hpred : (fun s : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane =>
      planeSlitMap s ∈ X ∧ planeSlitMap s ∈ Y) =
      (fun s => planeSlitMap s ∈ Y) := by
    funext s; apply propext; constructor
    · exact fun h => h.2
    · intro h; exact ⟨hsub h, h⟩
  exact (subtypeSubtypeHomeo (fun s : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane =>
      planeSlitMap s ∈ X) (fun s : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane =>
      planeSlitMap s ∈ Y)).trans
    (Homeomorph.ofEqSubtypes hpred)

@[simp] lemma planeSlitRestrict_apply_val {X Y : Set (ℝ × ℝ)} (hsub : Y ⊆ X)
    (y : {y : PlaneSlit X // planeSlitMap y.val ∈ Y}) :
    (planeSlitRestrict hsub y).val = y.val.val := by
  unfold planeSlitRestrict
  rfl

@[simp] lemma planeSlitRestrict_symm_apply_val {X Y : Set (ℝ × ℝ)} (hsub : Y ⊆ X)
    (z : PlaneSlit Y) :
    ((planeSlitRestrict hsub).symm z).val.val = z.val := by
  have h := planeSlitRestrict_apply_val hsub ((planeSlitRestrict hsub).symm z)
  have h2 : (planeSlitRestrict hsub) ((planeSlitRestrict hsub).symm z) = z :=
    (planeSlitRestrict hsub).apply_symm_apply z
  rw [h2] at h
  exact h.symm

/-- The image of an open subset of the source of a chart is open. -/
lemma isOpen_chartImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y) {W : Set X} (hW : IsOpen W)
    (hWsub : W ⊆ φ.source) : IsOpen (φ '' W) := by
  let h := φ.toHomeomorphSourceTarget
  let W' : Set ↥φ.source := {z | z.val ∈ W}
  have hW' : IsOpen W' := hW.preimage continuous_subtypeVal
  have himg : h '' W' = {q : ↥φ.target | q.val ∈ φ '' W} := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro ⟨z, hzW, hq⟩
      have hzsrc : z ∈ φ.source := hWsub hzW
      refine ⟨⟨z, hzsrc⟩, hzW, ?_⟩
      apply Subtype.ext
      exact hq
  have h1 : IsOpen {q : ↥φ.target | q.val ∈ φ '' W} := by
    rw [← himg]
    exact h.isOpenMap W' hW'
  have h2 : IsOpen ((Subtype.val : ↥φ.target → Y) '' {q : ↥φ.target | q.val ∈ φ '' W}) :=
    φ.open_target.isOpenMap_subtypeVal _ h1
  have hsub : φ '' W ⊆ φ.target := by
    rintro x ⟨z, hz, rfl⟩
    exact φ.map_source (hWsub hz)
  have hset : (Subtype.val : ↥φ.target → Y) '' {q : ↥φ.target | q.val ∈ φ '' W} = φ '' W := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hx; exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  rw [hset] at h2
  exact h2

/-! ### Folding maps on the cut cover -/

lemma planeSlitGluing_q_apply (y : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) :
    planeSlitGluing.q y = planeSlitMap y := rfl

lemma cutGluing_none_q_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (y : cutY R hbd none) : (((cutGluing R hbd none).q y : Z)) = y.val := rfl

lemma cutGluing_base_q_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (y : cutY R hbd (some none)) :
    (((cutGluing R hbd (some none)).q y : Z)) =
      (goodBaseChart R).symm (baseLocalCutGluing.q y.val) := by
  change (((baseLocalCut R).q y : ↥(goodBaseChart R).source) : Z) =
    (goodBaseChart R).symm (baseLocalCutGluing.q y.val)
  exact baseLocalCut_q_apply R y

lemma cutGluing_int_q_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) (y : cutY R hbd (some (some t))) :
    (((cutGluing R hbd (some (some t))).q y : Z)) =
      (interiorChart R hbd t).symm (planeSlitMap y.val) := by
  change (((interiorLocalCut R hbd t).q y : ↥(interiorChart R hbd t).source) : Z) =
    (interiorChart R hbd t).symm (planeSlitMap y.val)
  exact interiorLocalCut_q_apply R hbd t y

/-! ### Interior/interior overlaps -/

/-- The plane region covered by the intersection of two interior charts. -/
@[expose] def intOverlapImage (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) : Set (ℝ × ℝ) :=
  (interiorChart R hbd t) ''
    ((interiorChart R hbd t).source ∩ (interiorChart R hbd s).source)

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_intOverlapImage (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) : IsOpen (intOverlapImage R hbd t s) :=
  isOpen_chartImage (interiorChart R hbd t)
    ((interiorChart R hbd t).open_source.inter (interiorChart R hbd s).open_source)
    Set.inter_subset_left

lemma overlapIntInt_cond_iff (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) (y : cutY R hbd (some (some t))) :
    (((cutGluing R hbd (some (some t))).q y : Z)) ∈ (interiorChart R hbd s).source ↔
      planeSlitMap y.val ∈ intOverlapImage R hbd t s := by
  rw [cutGluing_int_q_apply R hbd t y]
  rw [OpenPartialHomeomorph.symm_mem_source_iff (interiorChart R hbd t)
    (by simpa [planeSlitGluing_q_apply] using y.property)]
  rfl

@[expose] noncomputable def overlapIntIntToPlane (R : TameBoundaryRay Z bd p)
    (hbd : IsClosed bd) (t s : ↥(Ioo (0 : ℝ) 1)) :
    CutOv R hbd (some (some t)) (some (some s)) ≃ₜ PlaneSlit (intOverlapImage R hbd t s) := by
  let φ := interiorChart R hbd t
  let T := intOverlapImage R hbd t s
  have hTsub : T ⊆ φ.target := by
    rintro q ⟨z, ⟨hzφ, _⟩, rfl⟩
    exact φ.map_source hzφ
  have hpred : (fun y : cutY R hbd (some (some t)) =>
      (((cutGluing R hbd (some (some t))).q y : Z) ∈ cutCover R hbd (some (some s)))) =
      (fun y : cutY R hbd (some (some t)) => planeSlitMap y.val ∈ T) := by
    funext y; apply propext; exact overlapIntInt_cond_iff R hbd t s y
  exact (Homeomorph.ofEqSubtypes hpred).trans (planeSlitRestrict hTsub)

lemma overlapIntIntToPlane_apply_val (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) (y : CutOv R hbd (some (some t)) (some (some s))) :
    (overlapIntIntToPlane R hbd t s y).val = y.val.val := by
  unfold overlapIntIntToPlane
  rfl

lemma overlapIntIntToPlane_symm_apply_val (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) (z : PlaneSlit (intOverlapImage R hbd t s)) :
    ((overlapIntIntToPlane R hbd t s).symm z).val.val = z.val := by
  have h := overlapIntIntToPlane_apply_val R hbd t s ((overlapIntIntToPlane R hbd t s).symm z)
  have h2 := (overlapIntIntToPlane R hbd t s).apply_symm_apply z
  rw [h2] at h
  exact h

/-- The transition between the plane models of two interior charts. -/
@[expose] noncomputable def intTransition (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) :
    ↥(intOverlapImage R hbd t s) ≃ₜ ↥(intOverlapImage R hbd s t) := by
  let φ := interiorChart R hbd t
  let ψ := interiorChart R hbd s
  let W : Set Z := φ.source ∩ ψ.source
  have hset : ψ '' W = intOverlapImage R hbd s t := by
    simp only [W, intOverlapImage]
    rw [Set.inter_comm (φ.source) (ψ.source)]
  exact (chartTransition φ ψ W subset_rfl).trans (Homeomorph.setCongr hset)

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma intTransition_apply_val (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) (q : ↥(intOverlapImage R hbd t s)) :
    (intTransition R hbd t s q).val =
      (interiorChart R hbd s) ((interiorChart R hbd t).symm q.val) := by
  have hset : (interiorChart R hbd s) ''
      ((interiorChart R hbd t).source ∩ (interiorChart R hbd s).source) =
      intOverlapImage R hbd s t := by
    simp only [intOverlapImage]
    rw [Set.inter_comm (interiorChart R hbd t).source (interiorChart R hbd s).source]
  change ((Homeomorph.setCongr hset)
    (chartTransition (interiorChart R hbd t) (interiorChart R hbd s)
      ((interiorChart R hbd t).source ∩ (interiorChart R hbd s).source) subset_rfl q)).val = _
  rw [homeomorph_setCongr_apply_val]
  rfl

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma intTransition_ray (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) (q : ↥(intOverlapImage R hbd t s)) :
    q.val.2 = 0 ↔ (intTransition R hbd t s q).val.2 = 0 := by
  let φ := interiorChart R hbd t
  obtain ⟨z, hzW, hzq⟩ := q.property
  have hzsrc : z ∈ φ.source := hzW.1
  have hsymm : φ.symm q.val = z := by
    rw [← hzq, φ.left_inv hzsrc]
  rw [intTransition_apply_val, hsymm]
  have hφ : q.val.2 = 0 ↔ z ∈ range R.ray.rho := by
    rw [← hzq]
    exact (interiorChart_mem_ray_iff R hbd t hzsrc).symm
  exact hφ.trans (interiorChart_mem_ray_iff R hbd s hzW.2)

/-- The lifted map between the plane models of two interior charts. -/
@[expose] noncomputable def intLift (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) :
    PlaneSlit (intOverlapImage R hbd t s) ≃ₜ PlaneSlit (intOverlapImage R hbd s t) :=
  planeSlitLift (intTransition R hbd t s) (fun q => intTransition_ray R hbd t s q)
    (isOpen_intOverlapImage R hbd t s) (isOpen_intOverlapImage R hbd s t)

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma intLift_planeSlitMap_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) (y : PlaneSlit (intOverlapImage R hbd t s)) :
    planeSlitMap (intLift R hbd t s y).val =
      (intTransition R hbd t s (planeSlitBase y)).val :=
  planeSlitMap_planeSlitLift (intTransition R hbd t s) (fun q => intTransition_ray R hbd t s q)
    (isOpen_intOverlapImage R hbd t s) (isOpen_intOverlapImage R hbd s t) y

/-- **Interior/interior overlap homeomorphism.** -/
@[expose] noncomputable def overlapIntInt (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1)) :
    CutOv R hbd (some (some t)) (some (some s)) ≃ₜ
      CutOv R hbd (some (some s)) (some (some t)) :=
  (overlapIntIntToPlane R hbd t s).trans
    ((intLift R hbd t s).trans (overlapIntIntToPlane R hbd s t).symm)

lemma overlapIntInt_q_comm (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t s : ↥(Ioo (0 : ℝ) 1))
    (y : CutOv R hbd (some (some t)) (some (some s))) :
    (((cutGluing R hbd (some (some s))).q (overlapIntInt R hbd t s y).val : Z)) =
      (((cutGluing R hbd (some (some t))).q y.val : Z)) := by
  let y1 : PlaneSlit (intOverlapImage R hbd t s) := overlapIntIntToPlane R hbd t s y
  have hz : (overlapIntInt R hbd t s y).val =
      ((overlapIntIntToPlane R hbd s t).symm (intLift R hbd t s y1)).val := rfl
  rw [hz, cutGluing_int_q_apply R hbd s, cutGluing_int_q_apply R hbd t]
  rw [overlapIntIntToPlane_symm_apply_val R hbd s t (intLift R hbd t s y1)]
  have hy1val : y1.val = y.val.val := overlapIntIntToPlane_apply_val R hbd t s y
  have hmap : planeSlitMap (intLift R hbd t s y1).val =
      (interiorChart R hbd s) ((interiorChart R hbd t).symm (planeSlitMap y.val.val)) := by
    rw [intLift_planeSlitMap_apply, intTransition_apply_val]
    rw [show (planeSlitBase y1).val = planeSlitMap y1.val from rfl, hy1val]
  rw [hmap]
  have hmem : (interiorChart R hbd t).symm (planeSlitMap y.val.val) ∈
      (interiorChart R hbd s).source := by
    have hp : planeSlitMap y.val.val ∈ intOverlapImage R hbd t s := by
      rw [← hy1val]; exact y1.property
    rcases hp with ⟨z, hzW, hz⟩
    have hzsrc : z ∈ (interiorChart R hbd t).source := hzW.1
    have hsymm : (interiorChart R hbd t).symm (planeSlitMap y.val.val) = z := by
      rw [← hz, (interiorChart R hbd t).left_inv hzsrc]
    rw [hsymm]; exact hzW.2
  rw [(interiorChart R hbd s).left_inv hmem]

/-! ### Tail overlaps -/

@[expose] def tailBaseSet (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    Set ↥(cutCover R hbd i) :=
  {z | (z : Z) ∈ (range R.ray.rho)ᶜ}

lemma isOpen_tailBaseSet (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    IsOpen (tailBaseSet R hbd i) :=
  (isClosed_range_ray R).isOpen_compl.preimage continuous_subtypeVal

@[expose] noncomputable def overlapTailChart (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex)
    (hinj : Set.InjOn ((cutGluing R hbd i).q : cutY R hbd i → ↥(cutCover R hbd i))
      ((cutGluing R hbd i).q ⁻¹' tailBaseSet R hbd i)) :
    CutOv R hbd none i ≃ₜ CutOv R hbd i none :=
  (subtypeInterComm (cutCover R hbd i) ((range R.ray.rho)ᶜ)).symm.trans
    (CutGluing.homeomorphOfInjOn (cutGluing R hbd i) (isOpen_tailBaseSet R hbd i) hinj).symm

lemma overlapTailChart_q_comm (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex)
    (hinj : Set.InjOn ((cutGluing R hbd i).q : cutY R hbd i → ↥(cutCover R hbd i))
      ((cutGluing R hbd i).q ⁻¹' tailBaseSet R hbd i))
    (y : CutOv R hbd none i) :
    (((cutGluing R hbd i).q (overlapTailChart R hbd i hinj y).val : Z)) =
      (((cutGluing R hbd none).q y.val : Z)) := by
  let z : ↥(tailBaseSet R hbd i) :=
    (subtypeInterComm (cutCover R hbd i) ((range R.ray.rho)ᶜ)).symm y
  let h := CutGluing.homeomorphOfInjOn (cutGluing R hbd i) (isOpen_tailBaseSet R hbd i) hinj
  have hz : h (h.symm z) = z := h.apply_symm_apply z
  have hval : (((cutGluing R hbd i).q (h.symm z).val : Z)) = (z.val : Z) := by
    have := congrArg (fun t : ↥(tailBaseSet R hbd i) => (t.val : Z)) hz
    rw [CutGluing.homeomorphOfInjOn_apply_val] at this
    exact this
  have hq : overlapTailChart R hbd i hinj y = h.symm z := by
    unfold overlapTailChart
    exact Homeomorph.trans_apply _ _ y
  rw [hq, hval, cutGluing_none_q_apply R hbd y.val]
  rfl

/-! ### Injectivity of the folding maps over the tail -/

lemma baseLocalCutGluing_q_inj_of_snd_ne_zero {y1 y2 : ↥Qup ⊕ ↥Qdown}
    (h : baseLocalCutGluing.q y1 = baseLocalCutGluing.q y2)
    (hne : (baseLocalCutGluing.q y1).val.2 ≠ 0) : y1 = y2 := by
  cases y1 with
  | inl a1 =>
      cases y2 with
      | inl a2 =>
          have hval : a1.val = a2.val := by
            simpa [baseLocalCutGluing_q_inl] using h
          exact congrArg Sum.inl (Subtype.ext hval)
      | inr b2 =>
          exfalso
          have hval : a1.val = b2.val := by
            simpa [baseLocalCutGluing_q_inl, baseLocalCutGluing_q_inr] using h
          have h2 : a1.val.val.2 = b2.val.val.2 :=
            congrArg (fun q : HalfPlaneModel => q.val.2) hval
          have hge : 0 ≤ a1.val.val.2 := a1.property
          have hle : b2.val.val.2 ≤ 0 := b2.property
          apply hne
          have hzero : a1.val.val.2 = 0 := le_antisymm (h2 ▸ hle) hge
          simpa [baseLocalCutGluing_q_inl] using hzero
  | inr b1 =>
      cases y2 with
      | inl a2 =>
          exfalso
          have hval : b1.val = a2.val := by
            simpa [baseLocalCutGluing_q_inl, baseLocalCutGluing_q_inr] using h
          have h2 : b1.val.val.2 = a2.val.val.2 :=
            congrArg (fun q : HalfPlaneModel => q.val.2) hval
          have hle : b1.val.val.2 ≤ 0 := b1.property
          have hge : 0 ≤ a2.val.val.2 := a2.property
          apply hne
          have hzero : b1.val.val.2 = 0 := le_antisymm hle (h2 ▸ hge)
          simpa [baseLocalCutGluing_q_inr] using hzero
      | inr b2 =>
          have hval : b1.val = b2.val := by
            simpa [baseLocalCutGluing_q_inr] using h
          exact congrArg Sum.inr (Subtype.ext hval)

lemma baseTail_inj (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Set.InjOn ((cutGluing R hbd (some none)).q :
        cutY R hbd (some none) → ↥(cutCover R hbd (some none)))
      ((cutGluing R hbd (some none)).q ⁻¹' tailBaseSet R hbd (some none)) := by
  intro y1 hy1 y2 _hy2 hq
  let G := cutGluing R hbd (some none)
  have hqZ : (G.q y1 : Z) = (G.q y2 : Z) := congrArg Subtype.val hq
  have hq1 : (G.q y1 : Z) = (goodBaseChart R).symm (baseLocalCutGluing.q y1.val) :=
    cutGluing_base_q_apply R hbd y1
  have hq2 : (G.q y2 : Z) = (goodBaseChart R).symm (baseLocalCutGluing.q y2.val) :=
    cutGluing_base_q_apply R hbd y2
  have hsymm : (goodBaseChart R).symm (baseLocalCutGluing.q y1.val) =
      (goodBaseChart R).symm (baseLocalCutGluing.q y2.val) := by
    rw [← hq1, ← hq2]; exact hqZ
  have ht1 : baseLocalCutGluing.q y1.val ∈ (goodBaseChart R).target := y1.property
  have ht2 : baseLocalCutGluing.q y2.val ∈ (goodBaseChart R).target := y2.property
  have hbase : baseLocalCutGluing.q y1.val = baseLocalCutGluing.q y2.val := by
    have h1 := (goodBaseChart R).right_inv ht1
    have h2 := (goodBaseChart R).right_inv ht2
    rw [← h1, ← h2]
    exact congrArg (goodBaseChart R) hsymm
  have hzsrc : (goodBaseChart R).symm (baseLocalCutGluing.q y1.val) ∈
      (goodBaseChart R).source := (goodBaseChart R).map_target ht1
  have hnotray : (goodBaseChart R).symm (baseLocalCutGluing.q y1.val) ∉
      range R.ray.rho := by
    have hy : ((G.q y1 : ↥(goodBaseChart R).source) : Z) ∈ (range R.ray.rho)ᶜ := hy1
    rw [hq1] at hy
    exact hy
  have hne : (baseLocalCutGluing.q y1.val).val.2 ≠ 0 := by
    intro hzero
    apply hnotray
    rw [goodBaseChart_mem_ray_iff R hzsrc, (goodBaseChart R).right_inv ht1]
    exact hzero
  exact Subtype.ext (baseLocalCutGluing_q_inj_of_snd_ne_zero hbase hne)

lemma planeSlitMap_inj_of_snd_ne_zero
    {y1 y2 : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane}
    (h : planeSlitMap y1 = planeSlitMap y2) (hne : (planeSlitMap y1).2 ≠ 0) : y1 = y2 := by
  have h1 : y1 ∉ planeSlitGluing.B := by
    intro hmem
    have hz : planeSlitBankCoord y1 = 0 := by
      simpa [planeSlitGluing, planeSlitBoundary, planeSlitBoundary] using hmem
    exact hne (by rw [planeSlitMap_snd_eq_bankCoord]; exact hz)
  have h2 : y2 ∉ planeSlitGluing.B := by
    intro hmem
    have hz : planeSlitBankCoord y2 = 0 := by
      simpa [planeSlitGluing, planeSlitBoundary] using hmem
    have hp2 : (planeSlitMap y2).2 = 0 := by
      rw [planeSlitMap_snd_eq_bankCoord]; exact hz
    rw [← h] at hp2
    exact hne hp2
  exact planeSlitGluing.injOn_compl_B h1 h2 h

lemma intTail_inj (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    Set.InjOn ((cutGluing R hbd (some (some t))).q :
        cutY R hbd (some (some t)) → ↥(cutCover R hbd (some (some t))))
      ((cutGluing R hbd (some (some t))).q ⁻¹' tailBaseSet R hbd (some (some t))) := by
  intro y1 hy1 y2 _hy2 hq
  let G := cutGluing R hbd (some (some t))
  have hqZ : (G.q y1 : Z) = (G.q y2 : Z) := congrArg Subtype.val hq
  have hq1 : (G.q y1 : Z) = (interiorChart R hbd t).symm (planeSlitMap y1.val) :=
    cutGluing_int_q_apply R hbd t y1
  have hq2 : (G.q y2 : Z) = (interiorChart R hbd t).symm (planeSlitMap y2.val) :=
    cutGluing_int_q_apply R hbd t y2
  have hsymm : (interiorChart R hbd t).symm (planeSlitMap y1.val) =
      (interiorChart R hbd t).symm (planeSlitMap y2.val) := by
    rw [← hq1, ← hq2]; exact hqZ
  have ht1 : planeSlitMap y1.val ∈ (interiorChart R hbd t).target := by
    simpa [planeSlitGluing_q_apply] using y1.property
  have ht2 : planeSlitMap y2.val ∈ (interiorChart R hbd t).target := by
    simpa [planeSlitGluing_q_apply] using y2.property
  have hmap : planeSlitMap y1.val = planeSlitMap y2.val := by
    have h1 := (interiorChart R hbd t).right_inv ht1
    have h2 := (interiorChart R hbd t).right_inv ht2
    rw [← h1, ← h2]
    exact congrArg (interiorChart R hbd t) hsymm
  have hzsrc : (interiorChart R hbd t).symm (planeSlitMap y1.val) ∈
      (interiorChart R hbd t).source := (interiorChart R hbd t).map_target ht1
  have hnotray : (interiorChart R hbd t).symm (planeSlitMap y1.val) ∉ range R.ray.rho := by
    have hy : ((G.q y1 : ↥(interiorChart R hbd t).source) : Z) ∈ (range R.ray.rho)ᶜ := hy1
    rw [hq1] at hy
    exact hy
  have hne : (planeSlitMap y1.val).2 ≠ 0 := by
    intro hzero
    apply hnotray
    rw [interiorChart_mem_ray_iff R hbd t hzsrc, (interiorChart R hbd t).right_inv ht1]
    exact hzero
  exact Subtype.ext (planeSlitMap_inj_of_snd_ne_zero hmap hne)

@[expose] noncomputable def overlapTailBase (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    CutOv R hbd none (some none) ≃ₜ CutOv R hbd (some none) none :=
  overlapTailChart R hbd (some none) (baseTail_inj R hbd)

@[expose] noncomputable def overlapTailInt (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    CutOv R hbd none (some (some t)) ≃ₜ CutOv R hbd (some (some t)) none :=
  overlapTailChart R hbd (some (some t)) (intTail_inj R hbd t)

lemma overlapTailBase_q_comm (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (y : CutOv R hbd none (some none)) :
    (((cutGluing R hbd (some none)).q (overlapTailBase R hbd y).val : Z)) =
      (((cutGluing R hbd none).q y.val : Z)) :=
  overlapTailChart_q_comm R hbd (some none) (baseTail_inj R hbd) y

lemma overlapTailInt_q_comm (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) (y : CutOv R hbd none (some (some t))) :
    (((cutGluing R hbd (some (some t))).q (overlapTailInt R hbd t y).val : Z)) =
      (((cutGluing R hbd none).q y.val : Z)) :=
  overlapTailChart_q_comm R hbd (some (some t)) (intTail_inj R hbd t) y

/-! ### Base/interior overlaps -/

@[expose] def baseIntW (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : Set Z :=
  (goodBaseChart R).source ∩ (interiorChart R hbd t).source

@[expose] def baseIntTb (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : Set HalfPlaneModel :=
  (goodBaseChart R) '' baseIntW R hbd t

@[expose] def baseIntTi (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : Set (ℝ × ℝ) :=
  (interiorChart R hbd t) '' baseIntW R hbd t

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_baseIntW (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : IsOpen (baseIntW R hbd t) :=
  (goodBaseChart R).open_source.inter (interiorChart R hbd t).open_source

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_baseIntTb (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : IsOpen (baseIntTb R hbd t) :=
  isOpen_chartImage (goodBaseChart R) (isOpen_baseIntW R hbd t) Set.inter_subset_left

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_baseIntTi (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : IsOpen (baseIntTi R hbd t) :=
  isOpen_chartImage (interiorChart R hbd t) (isOpen_baseIntW R hbd t) Set.inter_subset_right

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma baseIntTb_subset_target (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : baseIntTb R hbd t ⊆ (goodBaseChart R).target := by
  rintro q ⟨z, hzW, rfl⟩
  exact (goodBaseChart R).map_source hzW.1

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma baseIntTi_subset_target (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : baseIntTi R hbd t ⊆ (interiorChart R hbd t).target := by
  rintro q ⟨z, hzW, rfl⟩
  exact (interiorChart R hbd t).map_source hzW.2

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma baseIntTb_pos (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : ∀ q ∈ baseIntTb R hbd t, 0 < q.val.1 := by
  intro q hq
  rcases hq with ⟨z, hzW, rfl⟩
  have hznotbd : z ∉ bd := interiorChart_avoid_bd R hbd t hzW.2
  have hq1 : ((goodBaseChart R) z).val.1 ≠ 0 := by
    intro hzero
    exact hznotbd ((goodBaseChart_mem_bd_iff R hzW.1).mpr hzero)
  exact lt_of_le_of_ne ((goodBaseChart R) z).property (Ne.symm hq1)

lemma isOpen_baseTargetPlane_of_pos {T : Set HalfPlaneModel} (hTopen : IsOpen T)
    (hpos : ∀ q ∈ T, 0 < q.val.1) : IsOpen (baseTargetPlane T) := by
  obtain ⟨O, hO, hOT⟩ := isOpen_induced_iff.mp hTopen
  have hEq : baseTargetPlane T = O ∩ {q : ℝ × ℝ | 0 < q.1} := by
    ext p
    constructor
    · rintro ⟨h, hpT⟩
      have hpO : p ∈ O := by
        have hmem : (⟨p, h⟩ : HalfPlaneModel) ∈
            (Subtype.val : HalfPlaneModel → ℝ × ℝ) ⁻¹' O := by
          rw [hOT]; exact hpT
        exact hmem
      exact ⟨hpO, hpos ⟨p, h⟩ hpT⟩
    · rintro ⟨hpO, hp1⟩
      refine ⟨le_of_lt hp1, ?_⟩
      have hmem : (⟨p, le_of_lt hp1⟩ : HalfPlaneModel) ∈
          (Subtype.val : HalfPlaneModel → ℝ × ℝ) ⁻¹' O := hpO
      rw [hOT] at hmem
      exact hmem
  rw [hEq]
  exact hO.inter (isOpen_Ioi.preimage continuous_fst)

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma isOpen_baseTargetPlane_baseIntTb (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) : IsOpen (baseTargetPlane (baseIntTb R hbd t)) :=
  isOpen_baseTargetPlane_of_pos (isOpen_baseIntTb R hbd t) (baseIntTb_pos R hbd t)

/-- The value-identity homeomorphism `baseTargetPlane T ≃ T`. -/
@[expose] noncomputable def baseTargetPlaneHomeo (T : Set HalfPlaneModel) :
    ↥(baseTargetPlane T) ≃ₜ ↥T where
  toFun p := ⟨⟨p.val, Classical.choose p.property⟩, Classical.choose_spec p.property⟩
  invFun q := ⟨q.val.val, ⟨q.val.property, q.property⟩⟩
  left_inv p := Subtype.ext rfl
  right_inv q := Subtype.ext rfl
  continuous_toFun := by
    have h : Continuous (fun p : ↥(baseTargetPlane T) =>
        (⟨p.val, Classical.choose p.property⟩ : HalfPlaneModel)) :=
      continuous_subtypeVal.subtype_mk (fun p => Classical.choose p.property)
    exact h.subtype_mk (fun p => Classical.choose_spec p.property)
  continuous_invFun := by
    have h : Continuous (fun q : ↥T => q.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact h.subtype_mk (fun q => ⟨q.val.property, q.property⟩)

@[simp] lemma baseTargetPlaneHomeo_apply_val (T : Set HalfPlaneModel)
    (p : ↥(baseTargetPlane T)) : (baseTargetPlaneHomeo T p).val.val = p.val := rfl

@[simp] lemma baseTargetPlaneHomeo_symm_apply_val (T : Set HalfPlaneModel)
    (q : ↥T) : ((baseTargetPlaneHomeo T).symm q).val = q.val.val := rfl

/-- The transition between the base chart and an interior chart over their overlap. -/
@[expose] noncomputable def baseIntTransition (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    ↥(baseTargetPlane (baseIntTb R hbd t)) ≃ₜ ↥(baseIntTi R hbd t) :=
  (baseTargetPlaneHomeo (baseIntTb R hbd t)).trans
    (chartTransition (goodBaseChart R) (interiorChart R hbd t) (baseIntW R hbd t) subset_rfl)

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma baseIntTransition_apply_val (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) (p : ↥(baseTargetPlane (baseIntTb R hbd t))) :
    (baseIntTransition R hbd t p).val =
      (interiorChart R hbd t)
        ((goodBaseChart R).symm ((baseTargetPlaneHomeo (baseIntTb R hbd t) p).val)) := by
  unfold baseIntTransition
  change (chartTransition (goodBaseChart R) (interiorChart R hbd t) (baseIntW R hbd t)
    subset_rfl (baseTargetPlaneHomeo (baseIntTb R hbd t) p)).val = _
  exact chartTransition_apply_val _ _ _ _ _

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma baseIntTransition_ray (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) (p : ↥(baseTargetPlane (baseIntTb R hbd t))) :
    p.val.2 = 0 ↔ (baseIntTransition R hbd t p).val.2 = 0 := by
  rw [baseIntTransition_apply_val]
  let T := baseTargetPlaneHomeo (baseIntTb R hbd t) p
  let z := (goodBaseChart R).symm T.val
  have hTtgt : T.val ∈ (goodBaseChart R).target := baseIntTb_subset_target R hbd t T.property
  have hzsrc : z ∈ (goodBaseChart R).source := (goodBaseChart R).map_target hTtgt
  have hzW : z ∈ baseIntW R hbd t := by
    rcases T.property with ⟨w, hwW, hwT⟩
    have hz : z = w := by
      have hval : T.val = (goodBaseChart R) w := hwT.symm
      rw [show z = (goodBaseChart R).symm ((goodBaseChart R) w) from congrArg (goodBaseChart R).symm hval,
        (goodBaseChart R).left_inv hwW.1]
    rw [hz]; exact hwW
  have hpval : T.val.val = p.val := rfl
  have h1 : p.val.2 = 0 ↔ z ∈ range R.ray.rho := by
    rw [← hpval]
    have hzv : ((goodBaseChart R) z).val = T.val.val := by
      rw [show z = (goodBaseChart R).symm T.val from rfl, (goodBaseChart R).right_inv hTtgt]
    rw [← hzv]
    exact ((goodBaseChart_mem_ray_iff R hzsrc).trans (by rfl)).symm
  exact h1.trans (interiorChart_mem_ray_iff R hbd t hzW.2)

lemma overlapBaseInt_cond_iff (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) (y : cutY R hbd (some none)) :
    (((cutGluing R hbd (some none)).q y : Z)) ∈ (interiorChart R hbd t).source ↔
      baseLocalCutGluing.q y.val ∈ baseIntTb R hbd t := by
  rw [cutGluing_base_q_apply R hbd y]
  rw [OpenPartialHomeomorph.symm_mem_source_iff (goodBaseChart R) y.property]
  rfl

lemma overlapIntBase_cond_iff (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) (y : cutY R hbd (some (some t))) :
    (((cutGluing R hbd (some (some t))).q y : Z)) ∈ (goodBaseChart R).source ↔
      planeSlitMap y.val ∈ baseIntTi R hbd t := by
  rw [cutGluing_int_q_apply R hbd t y]
  rw [OpenPartialHomeomorph.symm_mem_source_iff (interiorChart R hbd t)
    (by simpa [planeSlitGluing_q_apply] using y.property)]
  simp only [baseIntTi, baseIntW]
  rw [Set.inter_comm (goodBaseChart R).source (interiorChart R hbd t).source]

@[expose] noncomputable def overlapBaseIntToCut (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    CutOv R hbd (some none) (some (some t)) ≃ₜ ↥(baseLocalCutGluing.q ⁻¹' baseIntTb R hbd t) := by
  let Tb := baseIntTb R hbd t
  have hsub : Tb ⊆ (goodBaseChart R).target := baseIntTb_subset_target R hbd t
  have hpred : (fun y : cutY R hbd (some none) =>
      (((cutGluing R hbd (some none)).q y : Z) ∈ cutCover R hbd (some (some t)))) =
      (fun y : cutY R hbd (some none) => baseLocalCutGluing.q y.val ∈ Tb) := by
    funext y; apply propext; exact overlapBaseInt_cond_iff R hbd t y
  let h1 := Homeomorph.ofEqSubtypes hpred
  let h2 := subtypeSubtypeHomeo
    (fun s : ↥Qup ⊕ ↥Qdown => baseLocalCutGluing.q s ∈ (goodBaseChart R).target)
    (fun s : ↥Qup ⊕ ↥Qdown => baseLocalCutGluing.q s ∈ Tb)
  have hpred2 : (fun s : ↥Qup ⊕ ↥Qdown =>
      baseLocalCutGluing.q s ∈ (goodBaseChart R).target ∧ baseLocalCutGluing.q s ∈ Tb) =
      (fun s : ↥Qup ⊕ ↥Qdown => baseLocalCutGluing.q s ∈ Tb) := by
    funext s; apply propext; constructor
    · exact fun h => h.2
    · intro h; exact ⟨hsub h, h⟩
  let h3 := Homeomorph.ofEqSubtypes hpred2
  exact h1.trans (h2.trans h3)

lemma overlapBaseIntToCut_apply_val (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1))
    (y : CutOv R hbd (some none) (some (some t))) :
    (overlapBaseIntToCut R hbd t y).val = y.val.val := by
  unfold overlapBaseIntToCut
  dsimp only
  rfl

@[expose] noncomputable def overlapBaseIntToPlane (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    CutOv R hbd (some none) (some (some t)) ≃ₜ
      PlaneSlit (baseTargetPlane (baseIntTb R hbd t)) :=
  (overlapBaseIntToCut R hbd t).trans (baseModelToPlane (baseIntTb R hbd t))

lemma overlapBaseIntToPlane_baseVal (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1))
    (y : CutOv R hbd (some none) (some (some t))) :
    planeSlitMap (overlapBaseIntToPlane R hbd t y).val =
      (baseLocalCutGluing.q y.val.val).val := by
  unfold overlapBaseIntToPlane
  change planeSlitMap (baseModelToPlane (baseIntTb R hbd t)
    (overlapBaseIntToCut R hbd t y)).val = _
  rw [planeSlitMap_baseModelToPlane, overlapBaseIntToCut_apply_val]

@[expose] noncomputable def overlapIntBaseToPlane (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    CutOv R hbd (some (some t)) (some none) ≃ₜ PlaneSlit (baseIntTi R hbd t) := by
  let Ti := baseIntTi R hbd t
  have hsub : Ti ⊆ (interiorChart R hbd t).target := baseIntTi_subset_target R hbd t
  have hpred : (fun y : cutY R hbd (some (some t)) =>
      (((cutGluing R hbd (some (some t))).q y : Z) ∈ cutCover R hbd (some none))) =
      (fun y : cutY R hbd (some (some t)) => planeSlitMap y.val ∈ Ti) := by
    funext y; apply propext; exact overlapIntBase_cond_iff R hbd t y
  exact (Homeomorph.ofEqSubtypes hpred).trans (planeSlitRestrict hsub)

lemma overlapIntBaseToPlane_apply_val (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1))
    (y : CutOv R hbd (some (some t)) (some none)) :
    (overlapIntBaseToPlane R hbd t y).val = y.val.val := by
  unfold overlapIntBaseToPlane
  rfl

lemma overlapIntBaseToPlane_symm_apply_val (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) (z : PlaneSlit (baseIntTi R hbd t)) :
    ((overlapIntBaseToPlane R hbd t).symm z).val.val = z.val := by
  have h := overlapIntBaseToPlane_apply_val R hbd t ((overlapIntBaseToPlane R hbd t).symm z)
  have h2 := (overlapIntBaseToPlane R hbd t).apply_symm_apply z
  rw [h2] at h
  exact h

@[expose] noncomputable def baseIntLift (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    PlaneSlit (baseTargetPlane (baseIntTb R hbd t)) ≃ₜ PlaneSlit (baseIntTi R hbd t) :=
  planeSlitLift (baseIntTransition R hbd t) (fun p => baseIntTransition_ray R hbd t p)
    (isOpen_baseTargetPlane_baseIntTb R hbd t) (isOpen_baseIntTi R hbd t)

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma baseIntLift_planeSlitMap_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1))
    (y : PlaneSlit (baseTargetPlane (baseIntTb R hbd t))) :
    planeSlitMap (baseIntLift R hbd t y).val =
      (baseIntTransition R hbd t (planeSlitBase y)).val :=
  planeSlitMap_planeSlitLift (baseIntTransition R hbd t)
    (fun p => baseIntTransition_ray R hbd t p)
    (isOpen_baseTargetPlane_baseIntTb R hbd t) (isOpen_baseIntTi R hbd t) y

/-- **Base/interior overlap homeomorphism.** -/
@[expose] noncomputable def overlapBaseInt (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    CutOv R hbd (some none) (some (some t)) ≃ₜ CutOv R hbd (some (some t)) (some none) :=
  (overlapBaseIntToPlane R hbd t).trans
    ((baseIntLift R hbd t).trans (overlapIntBaseToPlane R hbd t).symm)

lemma overlapBaseInt_q_comm (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1))
    (y : CutOv R hbd (some none) (some (some t))) :
    (((cutGluing R hbd (some (some t))).q (overlapBaseInt R hbd t y).val : Z)) =
      (((cutGluing R hbd (some none)).q y.val : Z)) := by
  let y1 : PlaneSlit (baseTargetPlane (baseIntTb R hbd t)) := overlapBaseIntToPlane R hbd t y
  have hz : (overlapBaseInt R hbd t y).val =
      ((overlapIntBaseToPlane R hbd t).symm (baseIntLift R hbd t y1)).val := rfl
  rw [hz, cutGluing_int_q_apply R hbd t, cutGluing_base_q_apply R hbd]
  rw [overlapIntBaseToPlane_symm_apply_val R hbd t (baseIntLift R hbd t y1)]
  have hy1base : planeSlitMap y1.val = (baseLocalCutGluing.q y.val.val).val :=
    overlapBaseIntToPlane_baseVal R hbd t y
  have hmap : planeSlitMap (baseIntLift R hbd t y1).val =
      (interiorChart R hbd t) ((goodBaseChart R).symm
        ((baseTargetPlaneHomeo (baseIntTb R hbd t) (planeSlitBase y1)).val)) := by
    rw [baseIntLift_planeSlitMap_apply, baseIntTransition_apply_val]
  have hqeq : (baseTargetPlaneHomeo (baseIntTb R hbd t) (planeSlitBase y1)).val =
      baseLocalCutGluing.q y.val.val := by
    apply Subtype.ext
    rw [baseTargetPlaneHomeo_apply_val]
    exact hy1base
  have hmem : (goodBaseChart R).symm (baseLocalCutGluing.q y.val.val) ∈
      (interiorChart R hbd t).source := by
    have hqT : baseLocalCutGluing.q y.val.val ∈ baseIntTb R hbd t := by
      rw [← hqeq]; exact (baseTargetPlaneHomeo (baseIntTb R hbd t) (planeSlitBase y1)).property
    rcases hqT with ⟨z, hzW, hz⟩
    have hzsrc : z ∈ (goodBaseChart R).source := hzW.1
    have hsymm : (goodBaseChart R).symm (baseLocalCutGluing.q y.val.val) = z := by
      rw [← hz, (goodBaseChart R).left_inv hzsrc]
    rw [hsymm]; exact hzW.2
  rw [hmap, hqeq]
  rw [(interiorChart R hbd t).left_inv hmem]

end
end TauCeti
