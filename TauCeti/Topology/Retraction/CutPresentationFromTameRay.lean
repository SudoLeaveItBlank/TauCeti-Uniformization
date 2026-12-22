/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.PlaneSlitLift

/-!
# Cut presentations from a tame boundary ray

This file connects the global cut gluing of `PlaneSlitLift` with the existing
`CutOpenData`/`CutPresentation` interfaces.

## Main results

* `tameCutGluing`: the global `CutGluing Z (TameCutSpace R hbd)` for a tame boundary ray,
  obtained by the open-cover quotient construction with the explicit cut locus
  `tameCutS R = range R.ray.rho ∪ bd`.
* `isOpenMap_tameCutMk`: the quotient map from the sigma of local cut spaces is open.
* `tameThetaSrc`, `tameTheta`: the cut-boundary coordinate, first on the source of the cut
  boundary and then descended to `G.B`; on the original boundary away from the basepoint it is
  the given boundary section, while on the ray it is the local bank value `0`/`1`.
* `tameBoundaryCoordinateData`, `tameCutOpenData`: the `BoundaryCoordinateData`/`CutOpenData`
  assembly.
* `exists_cutPresentation_of_tameBoundaryRay`: the final `Nonempty (CutPresentation Z bd)`.

## Explicit remaining inputs

The final theorem takes two hypotheses that are not yet derivable from `TameBoundaryRay`:

* `hbank`: coherence of the local `0`/`1` bank sides under the overlap homeomorphisms.  This is
  needed because the chosen `TameRay.interior_flat` slice charts may be reflected from chart to
  chart; the overlap lifts then exchange the two banks.  A sufficient condition is that every
  chart transition (`baseIntTransition`, `intTransition`) is `UpperToUpper` on the ray overlap.
* `hcont`: continuity of `tameThetaSrc` on the source of the cut boundary.  Away from the base
  point this is local continuity of the boundary section; at the two base-point copies it reduces
  to the one-sided `0`/`1` edge limits of the section along the two boundary rays of
  `goodBaseChart`.

Normality of the concrete cut space is kept as the explicit type class
`[NormalSpace (TameCutSpace R hbd)]`.  The open-cover quotient map is open but not closed (the
tail piece is an open, non-closed subset of `Z`), so `normalSpace_of_closedMap` does not apply;
deriving normality from `[NormalSpace Z]` would require either a closed normal cover or a
second-countable manifold atlas for the quotient.

The global gluing is rebuilt here with the explicit cut locus `tameCutS`, because the existential
`exists_cutGluing_of_tameBoundaryRay_apply` hides the boundary set and the imported definition
`cutS` is opaque outside `GlobalCut`.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type} [TopologicalSpace Z] {bd : Set Z} {p : Z}

/-! ### The concrete global cut space of a tame boundary ray -/

/-! The explicit cut locus: the ray together with the original boundary. -/
@[expose] def tameCutS (R : TameBoundaryRay Z bd p) : Set Z :=
  range R.ray.rho ∪ bd

lemma isClosed_tameCutS [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : IsClosed (tameCutS R) :=
  (isClosed_range_ray R).union hbd

lemma cutGluing_preimage_image_preimage_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (G : CutGluing X Y) (S : Set X) :
    (G.q : Y → X) ⁻¹' ((G.q : Y → X) '' ((G.q : Y → X) ⁻¹' S)) ⊆ (G.q : Y → X) ⁻¹' S := by
  rintro y ⟨y0, hy0, hq⟩
  change (G.q : Y → X) y ∈ S
  rw [← hq]
  exact hy0

@[expose]
noncomputable def tameTailCutGluing [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    CutGluing ↥((range R.ray.rho)ᶜ) ↥((range R.ray.rho)ᶜ) where
  q := ⟨id, continuous_id⟩
  isQuotientMap_q := by
    simpa using (IsQuotientMap.id :
      IsQuotientMap (id : ↥((range R.ray.rho)ᶜ) → ↥((range R.ray.rho)ᶜ)))
  B := (Subtype.val : ↥((range R.ray.rho)ᶜ) → Z) ⁻¹' tameCutS R
  isClosed_B := (isClosed_tameCutS R hbd).preimage continuous_subtypeVal
  preimage_image_B_subset := by
    intro y hy
    change (Subtype.val : ↥((range R.ray.rho)ᶜ) → Z) y ∈ tameCutS R
    rcases hy with ⟨y0, hy0, hEq⟩
    have hEq' : y = y0 := by simpa using hEq.symm
    rw [hEq']
    exact hy0
  injOn_compl_B := by
    intro y1 _ y2 _ hq
    exact hq

@[expose]
noncomputable def tameBaseCutGluing [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    CutGluing (cutCover R hbd (some none)) (cutY R hbd (some none)) := by
  classical
  let G0 := baseLocalCut R
  refine
    { q := G0.q
      isQuotientMap_q := G0.isQuotientMap_q
      B := G0.q ⁻¹' ((Subtype.val : ↥(goodBaseChart R).source → Z) ⁻¹' tameCutS R)
      isClosed_B := (isClosed_tameCutS R hbd).preimage
        (continuous_subtypeVal.comp G0.q.continuous)
      preimage_image_B_subset := by
        intro y hy
        rcases hy with ⟨y0, hy0, hEq⟩
        have hEq' : ((G0.q y0 : ↥(goodBaseChart R).source) : Z) =
            ((G0.q y : ↥(goodBaseChart R).source) : Z) := congrArg Subtype.val hEq
        change ((G0.q y : ↥(goodBaseChart R).source) : Z) ∈ tameCutS R
        rw [← hEq']
        exact hy0
      injOn_compl_B := by
        intro y1 hy1 y2 hy2 hq
        rcases y1 with ⟨s1, hs1t⟩
        rcases y2 with ⟨s2, hs2t⟩
        let q1 := baseLocalCutGluing.q s1
        let q2 := baseLocalCutGluing.q s2
        have hq1target : q1 ∈ (goodBaseChart R).target := hs1t
        have hq2target : q2 ∈ (goodBaseChart R).target := hs2t
        have hqval1 : (((baseLocalCut R).q ⟨s1, hs1t⟩ : ↥(goodBaseChart R).source) : Z) =
            (goodBaseChart R).symm q1 := baseLocalCut_q_apply R ⟨s1, hs1t⟩
        have hqval2 : (((baseLocalCut R).q ⟨s2, hs2t⟩ : ↥(goodBaseChart R).source) : Z) =
            (goodBaseChart R).symm q2 := baseLocalCut_q_apply R ⟨s2, hs2t⟩
        have hqZ : (((baseLocalCut R).q ⟨s1, hs1t⟩ : ↥(goodBaseChart R).source) : Z) =
            (((baseLocalCut R).q ⟨s2, hs2t⟩ : ↥(goodBaseChart R).source) : Z) :=
          congrArg Subtype.val hq
        have hq0eq : q1 = q2 := by
          have h1 : (goodBaseChart R)
                (((baseLocalCut R).q ⟨s1, hs1t⟩ : ↥(goodBaseChart R).source) : Z) =
              (goodBaseChart R)
                (((baseLocalCut R).q ⟨s2, hs2t⟩ : ↥(goodBaseChart R).source) : Z) :=
            congrArg (goodBaseChart R) hqZ
          rw [hqval1, hqval2] at h1
          rwa [(goodBaseChart R).right_inv hq1target,
            (goodBaseChart R).right_inv hq2target] at h1
        let z : Z := (goodBaseChart R).symm q1
        have hzsrcZ : z ∈ (goodBaseChart R).source := (goodBaseChart R).map_target hq1target
        have hchartz : (goodBaseChart R) z = q1 := (goodBaseChart R).right_inv hq1target
        have hznot : z ∉ tameCutS R := by
          intro hz
          apply hy1
          change (((baseLocalCut R).q ⟨s1, hs1t⟩ : ↥(goodBaseChart R).source) : Z) ∈ tameCutS R
          rw [hqval1]
          exact hz
        have hznotray : z ∉ range R.ray.rho := fun h => hznot (Or.inl h)
        have hznotbd : z ∉ bd := fun h => hznot (Or.inr h)
        have hq1snd : q1.val.2 ≠ 0 := by
          intro h
          apply hznotray
          rw [goodBaseChart_mem_ray_iff R hzsrcZ]
          rw [hchartz]
          exact h
        have hq1fst : q1.val.1 ≠ 0 := by
          intro h
          apply hznotbd
          rw [goodBaseChart_mem_bd_iff R hzsrcZ]
          rw [hchartz]
          exact h
        have hq0eq' : baseLocalCutGluing.q s1 = baseLocalCutGluing.q s2 := hq0eq
        rcases s1 with a1 | b1 <;> rcases s2 with a2 | b2
        · have hval : (a1 : HalfPlaneModel) = a2 := by
            simpa [baseLocalCutGluing_q_inl, baseLocalCutGluing_q_inr] using hq0eq'
          apply Subtype.ext
          exact congrArg Sum.inl (Subtype.ext hval)
        · have hval : (a1 : HalfPlaneModel) = b2 := by
            simpa [baseLocalCutGluing_q_inl, baseLocalCutGluing_q_inr] using hq0eq'
          have hzero : (a1 : HalfPlaneModel).val.2 = 0 := by
            have hle : (a1 : HalfPlaneModel).val.2 ≤ 0 := by
              rw [hval]; exact b2.property
            exact le_antisymm hle a1.property
          have hq1snd' : (a1 : HalfPlaneModel).val.2 ≠ 0 := by
            simpa [q1, baseLocalCutGluing_q_inl] using hq1snd
          exact absurd hzero hq1snd'
        · have hval : (b1 : HalfPlaneModel) = a2 := by
            simpa [baseLocalCutGluing_q_inl, baseLocalCutGluing_q_inr] using hq0eq'
          have hzero : (b1 : HalfPlaneModel).val.2 = 0 := by
            have hnonneg : 0 ≤ (b1 : HalfPlaneModel).val.2 := by
              rw [hval]; exact a2.property
            exact le_antisymm b1.property hnonneg
          have hq1snd' : (b1 : HalfPlaneModel).val.2 ≠ 0 := by
            simpa [q1, baseLocalCutGluing_q_inr] using hq1snd
          exact absurd hzero hq1snd'
        · have hval : (b1 : HalfPlaneModel) = b2 := by
            simpa [baseLocalCutGluing_q_inl, baseLocalCutGluing_q_inr] using hq0eq'
          apply Subtype.ext
          exact congrArg Sum.inr (Subtype.ext hval) }

@[expose]
noncomputable def tameInteriorCutGluing [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (t : ↥(Ioo (0 : ℝ) 1)) :
    CutGluing (cutCover R hbd (some (some t))) (cutY R hbd (some (some t))) := by
  classical
  let G0 := interiorLocalCut R hbd t
  refine
    { q := G0.q
      isQuotientMap_q := G0.isQuotientMap_q
      B := G0.q ⁻¹' ((Subtype.val : ↥(interiorChart R hbd t).source → Z) ⁻¹' tameCutS R)
      isClosed_B := (isClosed_tameCutS R hbd).preimage
        (continuous_subtypeVal.comp G0.q.continuous)
      preimage_image_B_subset := by
        intro y hy
        rcases hy with ⟨y0, hy0, hEq⟩
        have hEq' : ((G0.q y0 : ↥(interiorChart R hbd t).source) : Z) =
            ((G0.q y : ↥(interiorChart R hbd t).source) : Z) := congrArg Subtype.val hEq
        change ((G0.q y : ↥(interiorChart R hbd t).source) : Z) ∈ tameCutS R
        rw [← hEq']
        exact hy0
      injOn_compl_B := by
        intro y1 hy1 y2 hy2 hq
        rcases y1 with ⟨s1, hs1t⟩
        rcases y2 with ⟨s2, hs2t⟩
        let q1 := planeSlitMap s1
        let q2 := planeSlitMap s2
        have hq1target : q1 ∈ (interiorChart R hbd t).target := hs1t
        have hq2target : q2 ∈ (interiorChart R hbd t).target := hs2t
        have hqval1 : (((interiorLocalCut R hbd t).q ⟨s1, hs1t⟩ :
              ↥(interiorChart R hbd t).source) : Z) = (interiorChart R hbd t).symm q1 :=
          interiorLocalCut_q_apply R hbd t ⟨s1, hs1t⟩
        have hqval2 : (((interiorLocalCut R hbd t).q ⟨s2, hs2t⟩ :
              ↥(interiorChart R hbd t).source) : Z) = (interiorChart R hbd t).symm q2 :=
          interiorLocalCut_q_apply R hbd t ⟨s2, hs2t⟩
        have hqZ : (((interiorLocalCut R hbd t).q ⟨s1, hs1t⟩ :
              ↥(interiorChart R hbd t).source) : Z) =
            (((interiorLocalCut R hbd t).q ⟨s2, hs2t⟩ :
              ↥(interiorChart R hbd t).source) : Z) :=
          congrArg Subtype.val hq
        have hmap : q1 = q2 := by
          have h1 : (interiorChart R hbd t)
                (((interiorLocalCut R hbd t).q ⟨s1, hs1t⟩ :
                  ↥(interiorChart R hbd t).source) : Z) =
              (interiorChart R hbd t)
                (((interiorLocalCut R hbd t).q ⟨s2, hs2t⟩ :
                  ↥(interiorChart R hbd t).source) : Z) :=
            congrArg (interiorChart R hbd t) hqZ
          rw [hqval1, hqval2] at h1
          rwa [(interiorChart R hbd t).right_inv hq1target,
            (interiorChart R hbd t).right_inv hq2target] at h1
        let z : Z := (interiorChart R hbd t).symm q1
        have hzsrcZ : z ∈ (interiorChart R hbd t).source :=
          (interiorChart R hbd t).map_target hq1target
        have hchartz : (interiorChart R hbd t) z = q1 := (interiorChart R hbd t).right_inv hq1target
        have hznotbd : z ∉ bd := interiorChart_avoid_bd R hbd t hzsrcZ
        have hznot : z ∉ tameCutS R := by
          intro hz
          apply hy1
          change (((interiorLocalCut R hbd t).q ⟨s1, hs1t⟩ :
              ↥(interiorChart R hbd t).source) : Z) ∈ tameCutS R
          rw [hqval1]
          exact hz
        have hznotray : z ∉ range R.ray.rho := fun h => hznot (Or.inl h)
        have hq1snd : q1.2 ≠ 0 := by
          intro h
          apply hznotray
          rw [interiorChart_mem_ray_iff R hbd t hzsrcZ]
          rw [hchartz]
          exact h
        have hmapsum : planeSlitMap s1 = planeSlitMap s2 := hmap
        rw [← planeSlitGluing_q_apply, ← planeSlitGluing_q_apply] at hmapsum
        rcases s1 with a1 | b1 <;> rcases s2 with a2 | b2
        · have hval : (a1 : ℝ × ℝ) = a2 := by
            simpa [planeSlitGluing_q_inl, planeSlitGluing_q_inr] using hmapsum
          apply Subtype.ext
          exact congrArg Sum.inl (Subtype.ext hval)
        · have hval : (a1 : ℝ × ℝ) = b2 := by
            simpa [planeSlitGluing_q_inl, planeSlitGluing_q_inr] using hmapsum
          have hzero : (a1 : ℝ × ℝ).2 = 0 := by
            have hle : (a1 : ℝ × ℝ).2 ≤ 0 := by rw [hval]; exact b2.property
            exact le_antisymm hle a1.property
          have hq1snd' : (a1 : ℝ × ℝ).2 ≠ 0 := by
            have htmp : (planeSlitMap (Sum.inl a1)).2 ≠ 0 := by simpa [q1] using hq1snd
            rw [← planeSlitGluing_q_apply] at htmp
            simpa [planeSlitGluing_q_inl] using htmp
          exact absurd hzero hq1snd'
        · have hval : (b1 : ℝ × ℝ) = a2 := by
            simpa [planeSlitGluing_q_inl, planeSlitGluing_q_inr] using hmapsum
          have hzero : (b1 : ℝ × ℝ).2 = 0 := by
            have hnonneg : 0 ≤ (b1 : ℝ × ℝ).2 := by rw [hval]; exact a2.property
            exact le_antisymm b1.property hnonneg
          have hq1snd' : (b1 : ℝ × ℝ).2 ≠ 0 := by
            have htmp : (planeSlitMap (Sum.inr b1)).2 ≠ 0 := by simpa [q1] using hq1snd
            rw [← planeSlitGluing_q_apply] at htmp
            simpa [planeSlitGluing_q_inr] using htmp
          exact absurd hzero hq1snd'
        · have hval : (b1 : ℝ × ℝ) = b2 := by
            simpa [planeSlitGluing_q_inl, planeSlitGluing_q_inr] using hmapsum
          apply Subtype.ext
          exact congrArg Sum.inr (Subtype.ext hval) }

@[expose]
noncomputable def tameLocalCutGluing [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ i, CutGluing (cutCover R hbd i) (cutY R hbd i)
  | none => tameTailCutGluing R hbd
  | some none => tameBaseCutGluing R hbd
  | some (some t) => tameInteriorCutGluing R hbd t

lemma tameLocalCutGluing_q_eq [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    (tameLocalCutGluing R hbd i).q = (cutGluing R hbd i).q := by
  cases i with
  | none => rfl
  | some j =>
      cases j with
      | none => rfl
      | some t => rfl

/-- The overlap of the new local cut models is homeomorphic to the old overlap by identity. -/
@[expose]
noncomputable def tameOverlapEq [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i j : CutIndex) :
    Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j ≃ₜ
      CutOv R hbd i j :=
  Homeomorph.ofEqSubtypes (by
    funext y
    apply propext
    have hq := congrArg (fun f : C(cutY R hbd i, cutCover R hbd i) =>
        (f y : Z)) (tameLocalCutGluing_q_eq R hbd i)
    rw [hq])

lemma tameOverlapEq_apply_val [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i j : CutIndex)
    (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j) :
    (tameOverlapEq R hbd i j y).val = y.val := rfl

lemma tameOverlapEq_symm_apply_val [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i j : CutIndex)
    (z : CutOv R hbd i j) :
    ((tameOverlapEq R hbd i j).symm z).val = z.val := rfl

/-- The overlap homeomorphism for the new local cut gluings. -/
@[expose]
noncomputable def tameOverlapHomeo [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i j : CutIndex) :
    Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j ≃ₜ
      Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) j i :=
  (tameOverlapEq R hbd i j).trans
    ((cutOverlapHomeo R hbd i j).trans (tameOverlapEq R hbd j i).symm)

lemma tameOverlapHomeo_q_comm [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i j : CutIndex)
    (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j) :
    ((tameLocalCutGluing R hbd j).q (tameOverlapHomeo R hbd i j y).val : Z) =
      ((tameLocalCutGluing R hbd i).q y.val : Z) := by
  let eij := tameOverlapEq R hbd i j y
  have hval : (tameOverlapHomeo R hbd i j y).val =
      ((cutOverlapHomeo R hbd i j) eij).val := rfl
  have hqj := congrArg (fun f : C(cutY R hbd j, cutCover R hbd j) =>
      (f ((cutOverlapHomeo R hbd i j) eij).val : Z))
    (tameLocalCutGluing_q_eq R hbd j)
  have hqi := congrArg (fun f : C(cutY R hbd i, cutCover R hbd i) =>
      (f y.val : Z)) (tameLocalCutGluing_q_eq R hbd i)
  have hqold := cutOverlapHomeo_q_comm R hbd i j eij
  rw [hval, hqj, hqold]
  have hval' : eij.val = y.val := rfl
  rw [hval', ← hqi]

/-- The source of the global cut gluing: the sigma of the local cut spaces over the cut cover. -/
abbrev TameCutSource (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : Type :=
  GlueSource (cutY R hbd)

/-- The folding map from the sigma of local cut spaces to `Z`. -/
@[expose] def tameGlueQ [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameCutSource R hbd) : Z :=
  ((tameLocalCutGluing R hbd a.1).q a.2 : Z)

/-- The base relation identifying points in an overlap via the overlap homeomorphism. -/
@[expose] def tameGlueRel [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a b : TameCutSource R hbd) : Prop :=
  ∃ (i j : CutIndex)
    (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
    a = ⟨i, y.val⟩ ∧ b = ⟨j, (tameOverlapHomeo R hbd i j y).val⟩

lemma tameGlueQ_rel [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {a b : TameCutSource R hbd}
    (h : tameGlueRel R hbd a b) : tameGlueQ R hbd a = tameGlueQ R hbd b := by
  rcases h with ⟨i, j, y, rfl, rfl⟩
  simpa [tameGlueQ] using (tameOverlapHomeo_q_comm R hbd i j y).symm

/-- The concrete cut space of a tame boundary ray, as the quotient of the local cut spaces by
the overlap identifications. -/
noncomputable abbrev TameCutSpace [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : Type :=
  Quotient (Relation.EqvGen.setoid (tameGlueRel R hbd))

/-- The quotient map from the sigma of local cut spaces to the cut space. -/
@[expose]
noncomputable def tameCutMk [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    TameCutSource R hbd → TameCutSpace R hbd :=
  Quotient.mk' (s := Relation.EqvGen.setoid (tameGlueRel R hbd))

/-- The cut boundary of every local cut gluing in the cover is the preimage of `tameCutS R`. -/
lemma tameCutGluing_B_eq [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    (tameLocalCutGluing R hbd i).B =
      (tameLocalCutGluing R hbd i).q ⁻¹'
        ((Subtype.val : cutCover R hbd i → Z) ⁻¹' tameCutS R) := by
  cases i with
  | none => rfl
  | some j =>
      cases j with
      | none => rfl
      | some t => rfl

/-- **The global cut gluing of a tame boundary ray, with the concrete cut space.**  This is the
open-cover construction of `exists_cutGluing_of_openCover`, specialized to the cut cover of a
tame boundary ray; the cut boundary is the preimage of `tameCutS R`. -/
@[expose]
noncomputable def tameCutGluing [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    CutGluing Z (TameCutSpace R hbd) := by
  classical
  let U := cutCover R hbd
  let Y := cutY R hbd
  let G := tameLocalCutGluing R hbd
  let hq := tameOverlapHomeo R hbd
  let S := tameCutS R
  let Rel : TameCutSource R hbd → TameCutSource R hbd → Prop := tameGlueRel R hbd
  let Yq := TameCutSpace R hbd
  let π : TameCutSource R hbd → Yq := tameCutMk R hbd
  have hqsrc_cont : Continuous (tameGlueQ R hbd) := by
    apply continuous_sigma
    intro i
    exact continuous_subtypeVal.comp (G i).q.continuous
  have hqsrc_const : ∀ a b : TameCutSource R hbd, Relation.EqvGen Rel a b →
      tameGlueQ R hbd a = tameGlueQ R hbd b := by
    intro a b h
    induction h with
    | rel a b hrel =>
        rcases hrel with ⟨i, j, y, rfl, rfl⟩
        simpa [tameGlueQ] using (tameOverlapHomeo_q_comm R hbd i j y).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let qglue : Yq → Z := Quotient.lift (tameGlueQ R hbd) hqsrc_const
  have hqglue_cont : Continuous qglue := hqsrc_cont.quotient_lift hqsrc_const
  have hqsrc_quot : IsQuotientMap (tameGlueQ R hbd) := by
    rw [isQuotientMap_iff]
    constructor
    · refine IsCoinducing.of_isOpen_preimage_iff_isOpen ?_
      intro s
      constructor
      · intro hs
        have hUi : ∀ i, IsOpen (s ∩ U i) := by
          intro i
          have hEq0 : (tameGlueQ R hbd ∘ Sigma.mk i) ⁻¹' s =
              (G i).q ⁻¹' ((Subtype.val : U i → Z) ⁻¹' s) := by
            ext y
            rfl
          have hpre : IsOpen ((G i).q ⁻¹' ((Subtype.val : U i → Z) ⁻¹' s)) := by
            rw [← hEq0]
            exact hs.preimage (continuous_sigmaMk (i := i))
          have hV : IsOpen ((Subtype.val : U i → Z) ⁻¹' s) :=
            ((G i).isQuotientMap_q.isCoinducing.isOpen_preimage).mp hpre
          rw [isOpen_induced_iff] at hV
          obtain ⟨W, hW, hWV⟩ := hV
          have hEq : s ∩ U i = W ∩ U i := by
            ext z
            constructor
            · rintro ⟨hzS, hzU⟩
              have hzV : (⟨z, hzU⟩ : U i) ∈ (Subtype.val : U i → Z) ⁻¹' s := hzS
              rw [← hWV] at hzV
              exact ⟨hzV, hzU⟩
            · rintro ⟨hzW, hzU⟩
              have hzV : (⟨z, hzU⟩ : U i) ∈ (Subtype.val : U i → Z) ⁻¹' s := by
                rw [← hWV]
                exact hzW
              exact ⟨hzV, hzU⟩
          rw [hEq]
          exact hW.inter (isOpen_cutCover R hbd i)
        have hs_eq : s = ⋃ i, s ∩ U i := by
          ext z
          constructor
          · intro hz
            obtain ⟨i, hi⟩ := cutCover_covers R hbd z
            exact mem_iUnion.mpr ⟨i, hz, hi⟩
          · intro hz
            rcases mem_iUnion.mp hz with ⟨i, hzS, _⟩
            exact hzS
        rw [hs_eq]
        exact isOpen_iUnion hUi
      · intro hs
        exact hs.preimage hqsrc_cont
    · intro z
      obtain ⟨i, hi⟩ := cutCover_covers R hbd z
      obtain ⟨y, hy⟩ := (G i).isQuotientMap_q.surjective ⟨z, hi⟩
      refine ⟨⟨i, y⟩, ?_⟩
      change (G i).q y = ⟨z, hi⟩ at hy
      change ((G i).q y : Z) = z
      exact congrArg Subtype.val hy
  have hπ_quot : IsQuotientMap π := isQuotientMap_quotient_mk'
  have hqglue_quot : IsQuotientMap qglue := by
    have hcomp : qglue ∘ π = tameGlueQ R hbd := by
      funext a
      rfl
    exact IsQuotientMap.of_comp_isQuotientMap hπ_quot (by rw [hcomp]; exact hqsrc_quot)
  refine
    { q := ⟨qglue, hqglue_cont⟩
      isQuotientMap_q := hqglue_quot
      B := qglue ⁻¹' S
      isClosed_B := (isClosed_tameCutS R hbd).preimage hqglue_cont
      preimage_image_B_subset := ?_
      injOn_compl_B := ?_ }
  · intro y hy
    change qglue y ∈ qglue '' (qglue ⁻¹' S) at hy
    rw [Set.mem_image] at hy
    obtain ⟨y0, hy0, hq0⟩ := hy
    change qglue y0 ∈ S at hy0
    change qglue y ∈ S
    rw [← hq0]
    exact hy0
  · intro y1 hy1 y2 hy2 hqeq
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective (s := Relation.EqvGen.setoid Rel) y1
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective (s := Relation.EqvGen.setoid Rel) y2
    change qglue (π a) = qglue (π b) at hqeq
    have hqab : tameGlueQ R hbd a = tameGlueQ R hbd b := hqeq
    rcases a with ⟨i, yi⟩
    rcases b with ⟨j, yj⟩
    have hqval : ((G i).q yi : Z) = ((G j).q yj : Z) := hqab
    have _hxiU : ((G i).q yi : Z) ∈ U i := ((G i).q yi).property
    have hxjU : ((G j).q yj : Z) ∈ U j := ((G j).q yj).property
    have hxij : ((G i).q yi : Z) ∈ U j := by rw [hqval]; exact hxjU
    have hxnotS : ((G i).q yi : Z) ∉ S := by
      intro hxS
      apply hy1
      change qglue (π ⟨i, yi⟩) ∈ S
      change ((G i).q yi : Z) ∈ S
      exact hxS
    have hxnotSj : ((G j).q yj : Z) ∉ S := by
      intro hxS
      apply hy2
      change qglue (π ⟨j, yj⟩) ∈ S
      change ((G j).q yj : Z) ∈ S
      exact hxS
    let yi' : Overlap U Y G i j := ⟨yi, hxij⟩
    have hyj_notB : yj ∉ (G j).B := by
      rw [tameCutGluing_B_eq R hbd j]
      intro hmem
      exact hxnotSj hmem
    have hhy_notB : (hq i j yi').val ∉ (G j).B := by
      rw [tameCutGluing_B_eq R hbd j]
      intro hmem
      have hxS : ((G j).q (hq i j yi').val : Z) ∈ S := hmem
      rw [tameOverlapHomeo_q_comm R hbd i j yi'] at hxS
      exact hxnotS hxS
    have hhy_eq : (hq i j yi').val = yj := by
      have hqeqj : ((G j).q (hq i j yi').val : Z) = ((G j).q yj : Z) :=
        (tameOverlapHomeo_q_comm R hbd i j yi').trans hqval
      apply (G j).injOn_compl_B (by exact hhy_notB) (by exact hyj_notB)
      exact Subtype.ext hqeqj
    have hrel : Rel ⟨i, yi⟩ ⟨j, yj⟩ := by
      refine ⟨i, j, yi', rfl, ?_⟩
      exact Sigma.ext rfl (heq_of_eq hhy_eq.symm)
    exact Quotient.sound (Relation.EqvGen.rel _ _ hrel)

/-! ### Openness of the quotient map -/

section OpenMap

variable [T2Space Z] [WeaklyLocallyCompactSpace Z]

lemma isOpen_overlap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i j : CutIndex) :
    IsOpen {y : cutY R hbd i | ((tameLocalCutGluing R hbd i).q y : Z) ∈ cutCover R hbd j} :=
  ((isOpen_cutCover R hbd j).preimage continuous_subtypeVal).preimage
    (tameLocalCutGluing R hbd i).q.continuous

lemma isOpen_image_subtypeVal_of_isOpen {X : Type*} [TopologicalSpace X] {s : Set X}
    {t : Set s} (hs : IsOpen s) (ht : IsOpen t) :
    IsOpen ((Subtype.val : s → X) '' t) := by
  rw [isOpen_induced_iff] at ht
  obtain ⟨O, hO, hOV⟩ := ht
  have himg : (Subtype.val : s → X) '' t = O ∩ s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hxO : (y : X) ∈ O := by
        have : y ∈ (Subtype.val : s → X) ⁻¹' O := by rw [hOV]; exact hy
        exact this
      exact ⟨hxO, y.property⟩
    · rintro ⟨hxO, hxs⟩
      refine ⟨⟨x, hxs⟩, ?_, rfl⟩
      have : (⟨x, hxs⟩ : s) ∈ (Subtype.val : s → X) ⁻¹' O := hxO
      rw [hOV] at this
      exact this
  rw [himg]
  exact hO.inter hs

/-- One forward relational step from an open set. -/
@[expose] def tameSatFwd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (T : Set (TameCutSource R hbd)) : Set (TameCutSource R hbd) :=
  {b | ∃ a ∈ T, tameGlueRel R hbd a b}

/-- One backward relational step from an open set. -/
@[expose] def tameSatBwd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (T : Set (TameCutSource R hbd)) : Set (TameCutSource R hbd) :=
  {a | ∃ b ∈ T, tameGlueRel R hbd a b}

@[expose] def tameSatStep (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (T : Set (TameCutSource R hbd)) : Set (TameCutSource R hbd) :=
  tameSatFwd R hbd T ∪ tameSatBwd R hbd T

lemma isOpen_tameSatFwd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {T : Set (TameCutSource R hbd)} (hT : IsOpen T) :
    IsOpen (tameSatFwd R hbd T) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro b hb
  rcases hb with ⟨a, haT, hrel⟩
  rcases hrel with ⟨i, j, y, rfl, rfl⟩
  let U := cutCover R hbd
  let Y := cutY R hbd
  let G := tameLocalCutGluing R hbd
  let hq := tameOverlapHomeo R hbd
  let Ti : Set (Y i) := (Sigma.mk i) ⁻¹' T
  have hTi : IsOpen Ti := (isOpen_sigma_iff.mp hT) i
  let W : Set (Y i) := Ti ∩ {z | ((G i).q z : Z) ∈ U j}
  have hW : IsOpen W :=
    hTi.inter (((isOpen_cutCover R hbd j).preimage continuous_subtypeVal).preimage
      (G i).q.continuous)
  have hyW : y.val ∈ W := ⟨by simpa [Ti] using haT, y.property⟩
  let Wov : Set (Overlap U Y G i j) := {z | z.val ∈ W}
  have hWov : IsOpen Wov := hW.preimage continuous_subtypeVal
  let Vov : Set (Overlap U Y G j i) := (hq i j) '' Wov
  have hVov : IsOpen Vov := (hq i j).isOpenMap Wov hWov
  let Vj : Set (Y j) := (Subtype.val : Overlap U Y G j i → Y j) '' Vov
  have hVj : IsOpen Vj :=
    isOpen_image_subtypeVal_of_isOpen (isOpen_overlap R hbd j i) hVov
  let V : Set (TameCutSource R hbd) := Sigma.mk j '' Vj
  have hV : IsOpen V := isOpenMap_sigmaMk Vj hVj
  have hbV : (⟨j, (hq i j y).val⟩ : TameCutSource R hbd) ∈ V := by
    refine ⟨(hq i j y).val, ?_, rfl⟩
    exact ⟨hq i j y, ⟨y, hyW, rfl⟩, rfl⟩
  refine Filter.mem_of_superset (hV.mem_nhds hbV) ?_
  rintro a ha
  rcases ha with ⟨zj, hzj, heq⟩
  cases heq
  rcases hzj with ⟨qj, hqj, rfl⟩
  rcases hqj with ⟨z0, hz0W, rfl⟩
  have hz0W' : z0.val ∈ Ti := hz0W.1
  have hmemT : (⟨i, z0.val⟩ : TameCutSource R hbd) ∈ T := by
    simpa [Ti] using hz0W'
  refine ⟨⟨i, z0.val⟩, hmemT, ?_⟩
  exact ⟨i, j, z0, rfl, rfl⟩

lemma isOpen_tameSatBwd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {T : Set (TameCutSource R hbd)} (hT : IsOpen T) :
    IsOpen (tameSatBwd R hbd T) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro a ha
  rcases ha with ⟨b, hbT, hrel⟩
  rcases hrel with ⟨i, j, y, rfl, rfl⟩
  let U := cutCover R hbd
  let Y := cutY R hbd
  let G := tameLocalCutGluing R hbd
  let hq := tameOverlapHomeo R hbd
  let Tj : Set (Y j) := (Sigma.mk j) ⁻¹' T
  have hTj : IsOpen Tj := (isOpen_sigma_iff.mp hT) j
  let W : Set (Y j) := Tj ∩ {z | ((G j).q z : Z) ∈ U i}
  have hW : IsOpen W :=
    hTj.inter (((isOpen_cutCover R hbd i).preimage continuous_subtypeVal).preimage
      (G j).q.continuous)
  have hbW : (hq i j y).val ∈ W :=
    ⟨by simpa [Tj] using hbT, (hq i j y).property⟩
  let Wov : Set (Overlap U Y G j i) := {z | z.val ∈ W}
  have hWov : IsOpen Wov := hW.preimage continuous_subtypeVal
  let Vov : Set (Overlap U Y G i j) := (hq i j).symm '' Wov
  have hVov : IsOpen Vov := (hq i j).symm.isOpenMap Wov hWov
  let Vi : Set (Y i) := (Subtype.val : Overlap U Y G i j → Y i) '' Vov
  have hVi : IsOpen Vi :=
    isOpen_image_subtypeVal_of_isOpen (isOpen_overlap R hbd i j) hVov
  let V : Set (TameCutSource R hbd) := Sigma.mk i '' Vi
  have hV : IsOpen V := isOpenMap_sigmaMk Vi hVi
  have haV : (⟨i, y.val⟩ : TameCutSource R hbd) ∈ V := by
    refine ⟨y.val, ?_, rfl⟩
    refine ⟨y, ?_, rfl⟩
    refine ⟨hq i j y, ?_, ?_⟩
    · exact hbW
    · exact (hq i j).symm_apply_apply y
  refine Filter.mem_of_superset (hV.mem_nhds haV) ?_
  rintro a ha
  rcases ha with ⟨zi, hzi, heq⟩
  cases heq
  rcases hzi with ⟨qi, hqi, rfl⟩
  rcases hqi with ⟨z0, hz0W, rfl⟩
  have hz0W' : z0.val ∈ Tj := hz0W.1
  have hmemT : (⟨j, z0.val⟩ : TameCutSource R hbd) ∈ T := by
    simpa [Tj] using hz0W'
  refine ⟨⟨j, z0.val⟩, hmemT, ?_⟩
  rcases z0 with ⟨y0, hy0⟩
  have hval : (hq i j) ((hq i j).symm ⟨y0, hy0⟩) = ⟨y0, hy0⟩ :=
    (hq i j).apply_symm_apply _
  have hrel : tameGlueRel R hbd (⟨i, ((hq i j).symm ⟨y0, hy0⟩).val⟩ : TameCutSource R hbd)
      (⟨j, y0⟩ : TameCutSource R hbd) := by
    refine ⟨i, j, (hq i j).symm ⟨y0, hy0⟩, rfl, ?_⟩
    have hval2 : (hq i j ((hq i j).symm ⟨y0, hy0⟩)).val = y0 := by
      exact congrArg (fun z : Overlap (cutCover R hbd) (cutY R hbd)
        (tameLocalCutGluing R hbd) j i => z.val) hval
    exact congrArg (Sigma.mk j) hval2.symm
  exact hrel

lemma isOpen_tameSatStep (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {T : Set (TameCutSource R hbd)} (hT : IsOpen T) :
    IsOpen (tameSatStep R hbd T) :=
  (isOpen_tameSatFwd R hbd hT).union (isOpen_tameSatBwd R hbd hT)

/-- The saturation of an open set under the gluing relation, built by finite relational steps. -/
@[expose] def tameSatIter (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) : ℕ → Set (TameCutSource R hbd)
  | 0 => O
  | n + 1 => tameSatIter R hbd O n ∪ tameSatStep R hbd (tameSatIter R hbd O n)

lemma isOpen_tameSatIter (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {O : Set (TameCutSource R hbd)} (hO : IsOpen O) :
    ∀ n, IsOpen (tameSatIter R hbd O n)
  | 0 => hO
  | n + 1 => (isOpen_tameSatIter R hbd hO n).union
      (isOpen_tameSatStep R hbd (isOpen_tameSatIter R hbd hO n))

@[expose] def tameSatSet (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) : Set (TameCutSource R hbd) :=
  ⋃ n, tameSatIter R hbd O n

lemma isOpen_tameSatSet (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {O : Set (TameCutSource R hbd)} (hO : IsOpen O) :
    IsOpen (tameSatSet R hbd O) :=
  isOpen_iUnion fun n => isOpen_tameSatIter R hbd hO n

lemma tameSatIter_subset_eqvGen (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) (n : ℕ) :
    tameSatIter R hbd O n ⊆ {x | ∃ y ∈ O, Relation.EqvGen (tameGlueRel R hbd) x y} := by
  induction n with
  | zero => intro x hx; exact ⟨x, hx, Relation.EqvGen.refl x⟩
  | succ n ih =>
      intro x hx
      rcases hx with hx | hx
      · exact ih hx
      · rcases hx with hx | hx
        · rcases hx with ⟨a, ha, hrel⟩
          obtain ⟨y, hyO, haEq⟩ := ih ha
          exact ⟨y, hyO, Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hrel)) haEq⟩
        · rcases hx with ⟨b, hb, hrel⟩
          obtain ⟨y, hyO, hbEq⟩ := ih hb
          exact ⟨y, hyO, Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ hrel) hbEq⟩

lemma tameSatSet_subset_eqvGen (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) :
    tameSatSet R hbd O ⊆ {x | ∃ y ∈ O, Relation.EqvGen (tameGlueRel R hbd) x y} := by
  intro x hx
  rcases mem_iUnion.mp hx with ⟨n, hn⟩
  exact tameSatIter_subset_eqvGen R hbd O n hn

lemma tameSatSet_contains (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) : O ⊆ tameSatSet R hbd O := by
  intro x hx
  exact mem_iUnion.mpr ⟨0, hx⟩

lemma tameSatSet_rel_fwd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) {x y : TameCutSource R hbd}
    (hx : x ∈ tameSatSet R hbd O) (hrel : tameGlueRel R hbd x y) :
    y ∈ tameSatSet R hbd O := by
  rcases mem_iUnion.mp hx with ⟨n, hn⟩
  refine mem_iUnion.mpr ⟨n + 1, ?_⟩
  exact Or.inr (Or.inl ⟨x, hn, hrel⟩)

lemma tameSatSet_rel_bwd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) {x y : TameCutSource R hbd}
    (hy : y ∈ tameSatSet R hbd O) (hrel : tameGlueRel R hbd x y) :
    x ∈ tameSatSet R hbd O := by
  rcases mem_iUnion.mp hy with ⟨n, hn⟩
  refine mem_iUnion.mpr ⟨n + 1, ?_⟩
  exact Or.inr (Or.inr ⟨y, hn, hrel⟩)

lemma tameSatSet_eqvGen_iff (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) {x y : TameCutSource R hbd}
    (h : Relation.EqvGen (tameGlueRel R hbd) x y) :
    x ∈ tameSatSet R hbd O ↔ y ∈ tameSatSet R hbd O := by
  induction h with
  | rel a b hrel =>
      constructor
      · exact fun hx => tameSatSet_rel_fwd R hbd O hx hrel
      · exact fun hy => tameSatSet_rel_bwd R hbd O hy hrel
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma tameSatSet_eq_preimage (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (O : Set (TameCutSource R hbd)) :
    tameSatSet R hbd O = (tameCutMk R hbd) ⁻¹' ((tameCutMk R hbd) '' O) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hyO, hxy⟩ := tameSatSet_subset_eqvGen R hbd O hx
    exact ⟨y, hyO, (Quotient.sound hxy).symm⟩
  · rintro ⟨y, hyO, hxy⟩
    have hEq : Relation.EqvGen (tameGlueRel R hbd) x y := (Quotient.exact hxy).symm
    have hySat : y ∈ tameSatSet R hbd O := tameSatSet_contains R hbd O hyO
    exact (tameSatSet_eqvGen_iff R hbd O hEq).mpr hySat

/-- **The quotient map of the global cut space is open.** -/
theorem isOpenMap_tameCutMk (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsOpenMap (tameCutMk R hbd) := by
  intro O hO
  have hSat : IsOpen ((tameCutMk R hbd) ⁻¹' ((tameCutMk R hbd) '' O)) := by
    rw [← tameSatSet_eq_preimage R hbd O]
    exact isOpen_tameSatSet R hbd hO
  exact (isQuotientMap_quotient_mk'.isOpen_preimage).mp hSat

theorem isOpenQuotientMap_tameCutMk (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsOpenQuotientMap (tameCutMk R hbd) :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap (isOpenMap_tameCutMk R hbd)
    isQuotientMap_quotient_mk'

end OpenMap

/-! ### The boundary coordinate on the cut boundary -/

section Boundary

variable [T2Space Z] [WeaklyLocallyCompactSpace Z]

/-- The source of the cut boundary in the sigma of local cut spaces. -/
abbrev TameBsrcSet (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Set (TameCutSource R hbd) :=
  (tameCutMk R hbd) ⁻¹' (tameCutGluing R hbd).B

abbrev TameBsrc (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) : Type :=
  TameBsrcSet R hbd

/-- The restriction of the quotient map to the preimage of the cut boundary. -/
@[expose] noncomputable def tameBsrcToB (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    TameBsrc R hbd → (tameCutGluing R hbd).B :=
  (tameCutGluing R hbd).B.restrictPreimage (tameCutMk R hbd)

theorem isOpenQuotientMap_tameBsrcToB (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsOpenQuotientMap (tameBsrcToB R hbd) :=
  (isOpenQuotientMap_tameCutMk R hbd).restrictPreimage (tameCutGluing R hbd).B

@[expose] noncomputable def tameBsrcToBMap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    C(TameBsrc R hbd, (tameCutGluing R hbd).B) :=
  ⟨tameBsrcToB R hbd, (isOpenQuotientMap_tameBsrcToB R hbd).continuous⟩

theorem isQuotientMap_tameBsrcToBMap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsQuotientMap (tameBsrcToBMap R hbd) :=
  (isOpenQuotientMap_tameBsrcToB R hbd).isQuotientMap

/-! The local bank side: `true` is the `0`-side (`Qup`/upper half-plane), `false` the `1`-side
(`Qdown`/lower half-plane). -/
@[expose] def tameSide (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ i, cutY R hbd i → Bool
  | none, _ => true
  | some none, y =>
      match y.val with
      | Sum.inl _ => true
      | Sum.inr _ => false
  | some (some _), y =>
      match y.val with
      | Sum.inl _ => true
      | Sum.inr _ => false

lemma tameBsrc_glueQ_mem (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameBsrc R hbd) : tameGlueQ R hbd a.val ∈ tameCutS R := by
  have h := a.property
  change tameGlueQ R hbd a.val ∈ tameCutS R at h
  exact h

/-- The candidate cut-boundary coordinate on the source of the cut boundary.  On the original
boundary away from the basepoint it is the boundary section; on the ray (and at the basepoint)
it is the local bank value `0`/`1`. -/
noncomputable def tameThetaSrc (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (a : TameBsrc R hbd) : I := by
  classical
  let z : Z := tameGlueQ R hbd a.val
  by_cases hzbd : z ∈ bd
  · by_cases hzp : z = p
    · exact if tameSide R hbd a.val.1 a.val.2 then 0 else 1
    · exact D.theta ⟨⟨z, hzbd⟩, by intro h; exact hzp (congrArg Subtype.val h)⟩
  · exact if tameSide R hbd a.val.1 a.val.2 then 0 else 1

lemma tameThetaSrc_eq_of_not_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (a : TameBsrc R hbd)
    (hz : tameGlueQ R hbd a.val ∉ bd) :
    tameThetaSrc R hbd D a = if tameSide R hbd a.val.1 a.val.2 then 0 else 1 := by
  unfold tameThetaSrc
  rw [dite_eq_right hz]

lemma tameThetaSrc_eq_of_mem_bd_of_ne (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (a : TameBsrc R hbd)
    (hzbd : tameGlueQ R hbd a.val ∈ bd) (hzp : tameGlueQ R hbd a.val ≠ p) :
    tameThetaSrc R hbd D a =
      D.theta ⟨⟨tameGlueQ R hbd a.val, hzbd⟩,
        by intro h; exact hzp (congrArg Subtype.val h)⟩ := by
  unfold tameThetaSrc
  rw [dite_eq_left hzbd, dite_eq_right hzp]

lemma tameThetaSrc_eq_of_eq_p (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (a : TameBsrc R hbd)
    (hzp : tameGlueQ R hbd a.val = p) :
    tameThetaSrc R hbd D a = if tameSide R hbd a.val.1 a.val.2 then 0 else 1 := by
  unfold tameThetaSrc
  have hzbd : tameGlueQ R hbd a.val ∈ bd := by rw [hzp]; exact D.hp
  rw [dite_eq_left hzbd, dite_eq_left hzp]

lemma tameThetaSrc_eq_of_glueQ_eq (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) {a b : TameBsrc R hbd}
    (hz : tameGlueQ R hbd a.val = tameGlueQ R hbd b.val)
    (hside : tameGlueQ R hbd a.val ∈ range R.ray.rho →
      (if tameSide R hbd a.val.1 a.val.2 then (0 : I) else 1) =
        (if tameSide R hbd b.val.1 b.val.2 then (0 : I) else 1)) :
    tameThetaSrc R hbd D a = tameThetaSrc R hbd D b := by
  classical
  by_cases hzbd : tameGlueQ R hbd a.val ∈ bd
  · by_cases hzp : tameGlueQ R hbd a.val = p
    · have hzp' : tameGlueQ R hbd b.val = p := by rw [← hz]; exact hzp
      rw [tameThetaSrc_eq_of_eq_p R hbd D a hzp, tameThetaSrc_eq_of_eq_p R hbd D b hzp']
      exact hside (by rw [hzp]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩)
    · have hzbd' : tameGlueQ R hbd b.val ∈ bd := by rw [← hz]; exact hzbd
      have hzp' : tameGlueQ R hbd b.val ≠ p := by
        intro h; apply hzp; rw [hz]; exact h
      rw [tameThetaSrc_eq_of_mem_bd_of_ne R hbd D a hzbd hzp,
        tameThetaSrc_eq_of_mem_bd_of_ne R hbd D b hzbd' hzp']
      simp only [hz]
  · have hray : tameGlueQ R hbd a.val ∈ range R.ray.rho := by
      rcases tameBsrc_glueQ_mem R hbd a with hr | hb
      · exact hr
      · exact absurd hb hzbd
    have hzbd' : tameGlueQ R hbd b.val ∉ bd := by
      intro h; apply hzbd; rw [hz]; exact h
    rw [tameThetaSrc_eq_of_not_mem_bd R hbd D a hzbd,
      tameThetaSrc_eq_of_not_mem_bd R hbd D b hzbd']
    exact hside hray

lemma tameThetaSrc_rel (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    {a b : TameBsrc R hbd} (hrel : tameGlueRel R hbd a.val b.val) :
    tameThetaSrc R hbd D a = tameThetaSrc R hbd D b := by
  rcases hrel with ⟨i, j, y, haeq, hbeq⟩
  have hq : tameGlueQ R hbd a.val = tameGlueQ R hbd b.val := by
    rw [haeq, hbeq]
    simpa [tameGlueQ] using (tameOverlapHomeo_q_comm R hbd i j y).symm
  apply tameThetaSrc_eq_of_glueQ_eq R hbd D
  · exact hq
  · intro hray
    have hray' : ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho := by
      rw [tameGlueQ, haeq] at hray
      simpa using hray
    have hside := hbank i j y hray'
    rw [haeq, hbeq]
    simp only [hside]

lemma tameBsrc_eqvGen_iff (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {a b : TameCutSource R hbd}
    (h : Relation.EqvGen (tameGlueRel R hbd) a b) :
    a ∈ TameBsrcSet R hbd ↔ b ∈ TameBsrcSet R hbd := by
  induction h with
  | rel a b hrel =>
      constructor
      · intro ha
        change tameGlueQ R hbd b ∈ tameCutS R
        have ha' : tameGlueQ R hbd a ∈ tameCutS R := ha
        rw [← tameGlueQ_rel R hbd hrel]
        exact ha'
      · intro hb
        change tameGlueQ R hbd a ∈ tameCutS R
        have hb' : tameGlueQ R hbd b ∈ tameCutS R := hb
        rw [tameGlueQ_rel R hbd hrel]
        exact hb'
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma tameThetaSrc_eq_of_eqvGen (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    {a0 b0 : TameCutSource R hbd}
    (h : Relation.EqvGen (tameGlueRel R hbd) a0 b0) :
    ∀ (ha : a0 ∈ TameBsrcSet R hbd) (hb : b0 ∈ TameBsrcSet R hbd),
      tameThetaSrc R hbd D ⟨a0, ha⟩ = tameThetaSrc R hbd D ⟨b0, hb⟩ := by
  induction h with
  | rel a b hrel =>
      intro ha hb
      exact tameThetaSrc_rel R hbd D hbank hrel
  | refl a => intro _ha _hb; rfl
  | symm a b _h ih =>
      intro ha hb
      exact (ih hb ha).symm
  | trans a b c h₁ _h₂ ih₁ ih₂ =>
      intro ha hc
      have hb : b ∈ TameBsrcSet R hbd := (tameBsrc_eqvGen_iff R hbd h₁).mp ha
      exact (ih₁ ha hb).trans (ih₂ hb hc)

lemma tameThetaSrc_factorsThrough (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val) :
    Function.FactorsThrough (tameThetaSrc R hbd D) (tameBsrcToB R hbd) := by
  intro a b hq
  have hval : tameCutMk R hbd a.val = tameCutMk R hbd b.val := congrArg Subtype.val hq
  have hEqv : Relation.EqvGen (tameGlueRel R hbd) a.val b.val := Quotient.exact hval
  exact tameThetaSrc_eq_of_eqvGen R hbd D hbank hEqv a.property b.property

/-- The descended cut-boundary coordinate on `B`. -/
@[expose] noncomputable def tameTheta (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D)) :
    C((tameCutGluing R hbd).B, I) :=
  (isQuotientMap_tameBsrcToBMap R hbd).lift
    ⟨tameThetaSrc R hbd D, hcont⟩ (tameThetaSrc_factorsThrough R hbd D hbank)

lemma tameTheta_comp (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D)) :
    (tameTheta R hbd D hbank hcont).comp (tameBsrcToBMap R hbd) =
      ⟨tameThetaSrc R hbd D, hcont⟩ := by
  unfold tameTheta
  exact (isQuotientMap_tameBsrcToBMap R hbd).lift_comp _ _

lemma tameTheta_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D)) (a : TameBsrc R hbd) :
    tameTheta R hbd D hbank hcont (tameBsrcToBMap R hbd a) = tameThetaSrc R hbd D a := by
  have h := congrArg (fun f : C(TameBsrc R hbd, I) => f a) (tameTheta_comp R hbd D hbank hcont)
  simpa using h

lemma tameGammaThetaSrc_of_mem_bd_of_ne (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (a : TameBsrc R hbd)
    (hzbd : tameGlueQ R hbd a.val ∈ bd) (hzp : tameGlueQ R hbd a.val ≠ p) :
    (D.gamma (tameThetaSrc R hbd D a) : Z) = tameGlueQ R hbd a.val := by
  rw [tameThetaSrc_eq_of_mem_bd_of_ne R hbd D a hzbd hzp]
  exact congrArg Subtype.val (D.theta_spec _)

lemma tameGammaThetaSrc_of_mem_range_ray (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (a : TameBsrc R hbd)
    (hray : tameGlueQ R hbd a.val ∈ range R.ray.rho) :
    (D.gamma (tameThetaSrc R hbd D a) : Z) = p := by
  by_cases hzp : tameGlueQ R hbd a.val = p
  · rw [tameThetaSrc_eq_of_eq_p R hbd D a hzp]
    by_cases hs : tameSide R hbd a.val.1 a.val.2
    · simp [hs, D.gamma_zero]
    · simp [hs, D.gamma_one]
  · have hznotbd : tameGlueQ R hbd a.val ∉ bd := by
      intro hbdmem
      rcases hray with ⟨t, ht⟩
      rw [← ht] at hzp hbdmem
      by_cases ht0 : (t : ℝ) = 0
      · exact hzp (by rw [show t = ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ from Subtype.ext ht0,
          R.ray.rho_zero])
      · exact R.boundary t ht0 hbdmem
    rw [tameThetaSrc_eq_of_not_mem_bd R hbd D a hznotbd]
    by_cases hs : tameSide R hbd a.val.1 a.val.2
    · simp [hs, D.gamma_zero]
    · simp [hs, D.gamma_one]

theorem tameTheta_image_boundary (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ((tameCutGluing R hbd).q : TameCutSpace R hbd → Z) ''
      ((tameCutGluing R hbd).B ∩
        ((tameCutGluing R hbd).q : TameCutSpace R hbd → Z) ⁻¹' bd) = bd := by
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb.2
  · intro hz
    obtain ⟨y, hy⟩ := (tameCutGluing R hbd).isQuotientMap_q.surjective z
    have hyB : y ∈ (tameCutGluing R hbd).B := by
      change (tameCutGluing R hbd).q y ∈ tameCutS R
      rw [hy]
      exact Or.inr hz
    refine ⟨y, ⟨hyB, ?_⟩, hy⟩
    change (tameCutGluing R hbd).q y ∈ bd
    rw [hy]
    exact hz

lemma tameTheta_compatible_boundary (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D)) (b : (tameCutGluing R hbd).B)
    (hb : (tameCutGluing R hbd).q b ∈ bd) :
    (D.gamma (tameTheta R hbd D hbank hcont b) : Z) = (tameCutGluing R hbd).q b := by
  obtain ⟨a, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b
  rw [tameTheta_apply R hbd D hbank hcont a]
  change (D.gamma (tameThetaSrc R hbd D a) : Z) = tameGlueQ R hbd a.val
  by_cases hzp : tameGlueQ R hbd a.val = p
  · have hray : tameGlueQ R hbd a.val ∈ range R.ray.rho := by
      rw [hzp]
      exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
    rw [tameGammaThetaSrc_of_mem_range_ray R hbd D a hray, hzp]
  · exact tameGammaThetaSrc_of_mem_bd_of_ne R hbd D a hb hzp

lemma tameTheta_factorsThrough_q (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D)) :
    Function.FactorsThrough
      (fun b : (tameCutGluing R hbd).B => D.gamma (tameTheta R hbd D hbank hcont b))
      (fun b : (tameCutGluing R hbd).B => (tameCutGluing R hbd).q b) := by
  intro b1 b2 hq
  obtain ⟨a1, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b1
  obtain ⟨a2, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b2
  dsimp only
  apply Subtype.ext
  rw [tameTheta_apply R hbd D hbank hcont a1,
    tameTheta_apply R hbd D hbank hcont a2]
  have hz : tameGlueQ R hbd a1.val = tameGlueQ R hbd a2.val := hq
  by_cases hzbd : tameGlueQ R hbd a1.val ∈ bd
  · by_cases hzp : tameGlueQ R hbd a1.val = p
    · have hzp2 : tameGlueQ R hbd a2.val = p := by rw [← hz]; exact hzp
      have hray1 : tameGlueQ R hbd a1.val ∈ range R.ray.rho := by
        rw [hzp]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
      have hray2 : tameGlueQ R hbd a2.val ∈ range R.ray.rho := by
        rw [hzp2]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
      rw [tameGammaThetaSrc_of_mem_range_ray R hbd D a1 hray1,
        tameGammaThetaSrc_of_mem_range_ray R hbd D a2 hray2]
    · have hzbd2 : tameGlueQ R hbd a2.val ∈ bd := by rw [← hz]; exact hzbd
      have hzp2 : tameGlueQ R hbd a2.val ≠ p := by
        intro h; apply hzp; rw [hz]; exact h
      rw [tameGammaThetaSrc_of_mem_bd_of_ne R hbd D a1 hzbd hzp,
        tameGammaThetaSrc_of_mem_bd_of_ne R hbd D a2 hzbd2 hzp2, hz]
  · have hzbd2 : tameGlueQ R hbd a2.val ∉ bd := by
      intro h; apply hzbd; rw [hz]; exact h
    have hray1 : tameGlueQ R hbd a1.val ∈ range R.ray.rho := by
      rcases tameBsrc_glueQ_mem R hbd a1 with hr | hb
      · exact hr
      · exact absurd hb hzbd
    have hray2 : tameGlueQ R hbd a2.val ∈ range R.ray.rho := by
      rcases tameBsrc_glueQ_mem R hbd a2 with hr | hb
      · exact hr
      · exact absurd hb hzbd2
    rw [tameGammaThetaSrc_of_mem_range_ray R hbd D a1 hray1,
      tameGammaThetaSrc_of_mem_range_ray R hbd D a2 hray2]

/-! ### Assembling the boundary-coordinate and cut-open data -/

noncomputable def tameBoundaryCoordinateData (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D)) :
    BoundaryCoordinateData (tameCutGluing R hbd) I where
  boundary := bd
  gamma := D.gamma
  theta := tameTheta R hbd D hbank hcont
  image_boundary := tameTheta_image_boundary R hbd
  compatible_boundary := tameTheta_compatible_boundary R hbd D hbank hcont
  factorsThrough_q := tameTheta_factorsThrough_q R hbd D hbank hcont

noncomputable def tameCutOpenData (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D)) :
    CutOpenData Z (TameCutSpace R hbd) I :=
  (tameCutGluing R hbd).toCutOpenData (tameBoundaryCoordinateData R hbd D hbank hcont)

/-- **A cut presentation from a tame boundary ray**, conditional on the two currently open
inputs: coherence of the local bank sides across the overlap homeomorphisms, and continuity of
the source boundary coordinate.  Normality of the constructed cut space is kept as an explicit
type class because it is not derivable from `TameBoundaryRay` alone. -/
theorem exists_cutPresentation_of_tameBoundaryRay (R : TameBoundaryRay Z bd p)
    (hbd : IsClosed bd) (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrc R hbd D))
    [NormalSpace (TameCutSpace R hbd)] :
    Nonempty (CutPresentation Z bd) :=
  ⟨{ Y := TameCutSpace R hbd
     topology := inferInstance
     normal := inferInstance
     tietze := inferInstance
     cut := tameCutOpenData R hbd D hbank hcont
     boundary_eq := rfl }⟩

end Boundary

end

end TauCeti

end
