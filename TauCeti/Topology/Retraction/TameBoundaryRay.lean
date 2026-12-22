/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.TameRay
public import TauCeti.Topology.Retraction.RayProductModel

/-!
# Tame proper rays with a basepoint on the boundary

`TameBoundaryRay` adds to the corrected `TameProperRay` (domain `↥(Ico 0 1)`) a basepoint
`p ∈ bd`, the condition that the ray meets `bd` only at `p`, and a half-space base chart
`φ : OpenPartialHomeomorph Z HalfPlaneModel` in which `bd` is the boundary line `{x = 0}` and
the ray is `(t, 0)`.

The model is the closed right half-plane, with `ρ t = t / (1 - t)` and base chart
`z ↦ (z.re / (1 + z.re), z.im)`.

**Note on the model for the base chart.** An `OpenPartialHomeomorph Z (ℝ × ℝ)` whose source
contains a boundary point `p ∈ bd` cannot exist when `Z` is a manifold with boundary at `p`
(its source would be a half-disc, not homeomorphic to an open subset of `ℝ²`). Hence the base
model is the half-plane `HalfPlaneModel := {q : ℝ × ℝ // 0 ≤ q.1}` instead of `ℝ × ℝ`.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

/-- The half-plane model for a base half-strip chart. -/
abbrev HalfPlaneModel : Type := {q : ℝ × ℝ // 0 ≤ q.1}

/-- The closed right half-plane (as in `RayProductModel`). -/
abbrev RHalf : Type := RightHalfPlane

/-- The basepoint `0` and the boundary of the closed right half-plane. -/
@[expose] def rhBase : RHalf := ⟨0, by simp⟩
@[expose] def rhBoundary : Set RHalf := {z | z.val.re = 0}

/-- A tame proper ray with basepoint on the boundary and a half-space base chart. -/
structure TameBoundaryRay (Z : Type*) [TopologicalSpace Z] (bd : Set Z) (p : Z) where
  ray : TameProperRay Z p
  hp : p ∈ bd
  /-- The ray meets the boundary only at its basepoint. -/
  boundary : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 → ray.rho t ∉ bd
  /-- Half-space chart at the base: `bd` is `{x = 0}` and the ray maps to `(t, 0)`. -/
  base_halfstrip : ∃ φ : OpenPartialHomeomorph Z HalfPlaneModel,
    p ∈ φ.source ∧
      (∀ z ∈ φ.source, z ∈ bd ↔ (φ z).val.1 = 0) ∧
      (∀ t : ↥(Ico (0 : ℝ) 1), ray.rho t ∈ φ.source →
        (φ (ray.rho t)).val.1 = (t : ℝ) ∧ (φ (ray.rho t)).val.2 = 0)

namespace TameBoundaryRay

variable {Z : Type*} [TopologicalSpace Z] {bd : Set Z} {p : Z}

/-- The one-point compactified path of a boundary tame ray. -/
def path (R : TameBoundaryRay Z bd p) : Path (p : OnePoint Z) ∞ := R.ray.path

lemma rho_zero (R : TameBoundaryRay Z bd p) : R.ray.rho ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ = p :=
  R.ray.rho_zero

lemma rayFiniteBeforeEnd (R : TameBoundaryRay Z bd p) : RayFiniteBeforeEnd R.path :=
  R.ray.rayFiniteBeforeEnd

lemma path_injective (R : TameBoundaryRay Z bd p) : Function.Injective R.path :=
  R.ray.path_injective

end TameBoundaryRay



/-- The parameterized ray `t ↦ t/(1-t)` in the closed right half-plane, for `t ∈ [0,1)`. -/
def rightHalfPlaneTameRho (t : ↥(Ico (0 : ℝ) 1)) : RightHalfPlane :=
  ⟨(((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ), by
    change 0 ≤ ((((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    exact div_nonneg t.property.1 (by linarith [t.property.2])⟩

lemma rightHalfPlaneTameRho_re (t : ↥(Ico (0 : ℝ) 1)) :
    (rightHalfPlaneTameRho t).val.re = (t : ℝ) / (1 - (t : ℝ)) := by
  change ((((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ)).re = _
  rw [Complex.ofReal_re]

lemma rightHalfPlaneTameRho_im (t : ↥(Ico (0 : ℝ) 1)) :
    (rightHalfPlaneTameRho t).val.im = 0 := by
  change ((((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ)).im = 0
  rw [Complex.ofReal_im]

lemma continuous_rightHalfPlaneTameRho : Continuous rightHalfPlaneTameRho := by
  have hreal : Continuous (fun t : ↥(Ico (0 : ℝ) 1) => (t : ℝ) / (1 - (t : ℝ))) :=
    continuous_subtypeVal.div (continuous_const.sub continuous_subtypeVal)
      (fun t => ne_of_gt (sub_pos.mpr t.property.2))
  have hcontC : Continuous (fun t : ↥(Ico (0 : ℝ) 1) =>
      (((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hreal
  exact Continuous.subtype_mk hcontC (fun t => by
    change 0 ≤ ((((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    exact div_nonneg t.property.1 (by linarith [t.property.2]))

lemma injective_rightHalfPlaneTameRho : Function.Injective rightHalfPlaneTameRho := by
  intro t s h
  apply Subtype.ext
  have hre := congrArg (fun z : RightHalfPlane => z.val.re) h
  simp only [rightHalfPlaneTameRho_re] at hre
  have ht : 0 < 1 - (t : ℝ) := by linarith [t.property.2]
  have hs : 0 < 1 - (s : ℝ) := by linarith [s.property.2]
  field_simp [ht.ne', hs.ne'] at hre
  linarith

/-- Real-coordinate inverse formula for the base chart on the half-plane model. -/
lemma ofReal_add_mul_I_re (a b : ℝ) :
    (((a : ℂ) + (b : ℂ) * Complex.I).re) = a := by
  simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

lemma ofReal_add_mul_I_im (a b : ℝ) :
    (((a : ℂ) + (b : ℂ) * Complex.I).im) = b := by
  simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]

noncomputable def rhBaseInv (q : HalfPlaneModel) : RightHalfPlane :=
  if h : q.val.1 < 1 then
    ⟨(((q.val.1 / (1 - q.val.1) : ℝ) : ℂ) + (q.val.2 : ℂ) * Complex.I), by
      change 0 ≤ ((((q.val.1 / (1 - q.val.1) : ℝ) : ℂ) + (q.val.2 : ℂ) * Complex.I)).re
      have hd : 0 ≤ q.val.1 / (1 - q.val.1) :=
        div_nonneg q.property (le_of_lt (sub_pos.mpr h))
      rwa [ofReal_add_mul_I_re]⟩
  else rhBase

lemma rhBaseInv_re {q : HalfPlaneModel} (h : q.val.1 < 1) :
    (rhBaseInv q).val.re = q.val.1 / (1 - q.val.1) := by
  simp only [rhBaseInv, dite_eq_left h]
  rw [ofReal_add_mul_I_re]

lemma rhBaseInv_im {q : HalfPlaneModel} (h : q.val.1 < 1) :
    (rhBaseInv q).val.im = q.val.2 := by
  simp only [rhBaseInv, dite_eq_left h]
  rw [ofReal_add_mul_I_im]

/-- The base half-strip chart `z ↦ (re/(1+re), im)` from the right half-plane to the half-plane
model. -/
@[expose] def rhBaseChart : OpenPartialHomeomorph RightHalfPlane HalfPlaneModel where
  toFun z := ⟨(z.val.re / (1 + z.val.re), z.val.im), by
    change 0 ≤ z.val.re / (1 + z.val.re)
    exact div_nonneg z.property (by have hre : 0 ≤ z.val.re := z.property; linarith)⟩
  invFun := rhBaseInv
  source := univ
  target := {q : HalfPlaneModel | q.val.1 < 1}
  map_source' := by
    intro z _
    have hre : 0 ≤ z.val.re := z.property
    change z.val.re / (1 + z.val.re) < 1
    rw [div_lt_one (by linarith)]
    linarith
  map_target' := by
    intro q _
    exact mem_univ _
  left_inv' := by
    intro z _
    have hre : 0 ≤ z.val.re := z.property
    have hlt : z.val.re / (1 + z.val.re) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    apply Subtype.ext
    apply Complex.ext
    · rw [rhBaseInv_re hlt]
      have h1p : 1 + z.val.re ≠ 0 := by linarith
      have hden : 1 - z.val.re / (1 + z.val.re) ≠ 0 := by
        have : 1 - z.val.re / (1 + z.val.re) = 1 / (1 + z.val.re) := by
          field_simp [h1p]
          ring
        rw [this]
        positivity
      field_simp [h1p, hden]
      ring
    · rw [rhBaseInv_im hlt]
  right_inv' := by
    intro q hq
    have hq1 : q.val.1 < 1 := hq
    have hq0 : 0 ≤ q.val.1 := q.property
    apply Subtype.ext
    apply Prod.ext
    · change (rhBaseInv q).val.re / (1 + (rhBaseInv q).val.re) = q.val.1
      rw [rhBaseInv_re hq1]
      have hden : 1 - q.val.1 ≠ 0 := by linarith
      field_simp [hden]
      ring
    · change (rhBaseInv q).val.im = q.val.2
      rw [rhBaseInv_im hq1]
  open_source := isOpen_univ
  open_target := by
    have hcont : Continuous fun q : HalfPlaneModel => q.val.1 :=
      continuous_fst.comp continuous_subtypeVal
    exact isOpen_Iio.preimage hcont
  continuousOn_toFun := by
    have hre : Continuous fun z : RightHalfPlane => z.val.re :=
      Complex.continuous_re.comp continuous_subtypeVal
    have hcont : Continuous fun z : RightHalfPlane =>
        (z.val.re / (1 + z.val.re), z.val.im) :=
      (hre.div (continuous_const.add hre) (fun z => by
        have h : 0 ≤ z.val.re := z.property
        change (1 : ℝ) + z.val.re ≠ 0
        linarith)).prodMk (Complex.continuous_im.comp continuous_subtypeVal)
    have hsub : Continuous fun z : RightHalfPlane =>
        (⟨(z.val.re / (1 + z.val.re), z.val.im), by
          change 0 ≤ z.val.re / (1 + z.val.re)
          exact div_nonneg z.property (by have hre : 0 ≤ z.val.re := z.property; linarith)⟩ : HalfPlaneModel) :=
      hcont.subtype_mk (fun z => by
        change 0 ≤ z.val.re / (1 + z.val.re)
        exact div_nonneg z.property (by have hre : 0 ≤ z.val.re := z.property; linarith))
    exact hsub.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun q : ↥{q : HalfPlaneModel | q.val.1 < 1} => rhBaseInv q.val)
    let T := {q : HalfPlaneModel | q.val.1 < 1}
    have hfun : Continuous fun q : ↥T =>
        (⟨(((q.val.val.1 / (1 - q.val.val.1) : ℝ) : ℂ) +
          (q.val.val.2 : ℂ) * Complex.I), by
          change 0 ≤ ((((q.val.val.1 / (1 - q.val.val.1) : ℝ) : ℂ) +
            (q.val.val.2 : ℂ) * Complex.I)).re
          have hd : 0 ≤ q.val.val.1 / (1 - q.val.val.1) :=
            div_nonneg q.val.property (le_of_lt (sub_pos.mpr q.property))
          rwa [ofReal_add_mul_I_re]⟩ : RightHalfPlane) := by
      have hcoeff : Continuous fun q : ↥T =>
          ((q.val.val.1 / (1 - q.val.val.1) : ℝ) : ℂ) := by
        have hreal : Continuous fun q : ↥T => q.val.val.1 / (1 - q.val.val.1) :=
          (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).div
            (continuous_const.sub
              (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)))
            (fun q => ne_of_gt (sub_pos.mpr (show q.val.val.1 < 1 from q.property)))
        exact Complex.continuous_ofReal.comp hreal
      have him : Continuous fun q : ↥T => (q.val.val.2 : ℂ) * Complex.I :=
        (Complex.continuous_ofReal.comp
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))).mul
          continuous_const
      have hz : Continuous fun q : ↥T =>
          (((q.val.val.1 / (1 - q.val.val.1) : ℝ) : ℂ) +
            (q.val.val.2 : ℂ) * Complex.I) := hcoeff.add him
      exact hz.subtype_mk (fun q => by
        change 0 ≤ ((((q.val.val.1 / (1 - q.val.val.1) : ℝ) : ℂ) +
          (q.val.val.2 : ℂ) * Complex.I)).re
        have hd : 0 ≤ q.val.val.1 / (1 - q.val.val.1) :=
          div_nonneg q.val.property (le_of_lt (sub_pos.mpr (show q.val.val.1 < 1 from q.property)))
        rwa [ofReal_add_mul_I_re])
    convert hfun using 1
    funext q
    simp [rhBaseInv, dite_eq_left (show q.val.val.1 < 1 from q.property)]

/-- Interior slice chart `z ↦ (re,im)` on the open half-plane `{re > 0}`. -/
@[expose] def rhInteriorChart : OpenPartialHomeomorph RightHalfPlane (ℝ × ℝ) where
  toFun z := (z.val.re, z.val.im)
  invFun q := ⟨((max q.1 0 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I, by
    change 0 ≤ ((((max q.1 0 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I).re)
    simp [Complex.add_re, Complex.ofReal_re]⟩
  source := {z : RightHalfPlane | 0 < z.val.re}
  target := {q : ℝ × ℝ | 0 < q.1}
  map_source' := by
    intro z hz
    exact hz
  map_target' := by
    intro q hq
    have hq1 : 0 < q.1 := hq
    change 0 < ((((max q.1 0 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I).re)
    rw [ofReal_add_mul_I_re, max_eq_left (le_of_lt hq1)]
    exact hq1
  left_inv' := by
    intro z hz
    have hz1 : 0 < z.val.re := hz
    apply Subtype.ext
    apply Complex.ext
    · simp [max_eq_left (le_of_lt hz1)]
    · simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im]
  right_inv' := by
    intro q hq
    have hq1 : 0 < q.1 := hq
    apply Prod.ext
    · simp [Complex.add_re, Complex.ofReal_re, max_eq_left (le_of_lt hq1)]
    · simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im]
  open_source := by
    have hcont : Continuous fun z : RightHalfPlane => z.val.re :=
      Complex.continuous_re.comp continuous_subtypeVal
    have h : IsOpen ((fun z : RightHalfPlane => z.val.re) ⁻¹' Ioi (0 : ℝ)) :=
      isOpen_Ioi.preimage hcont
    convert h using 1
    ext z
    simp [Set.mem_Ioi]
  open_target := by
    have h : IsOpen (Prod.fst ⁻¹' Ioi (0 : ℝ) : Set (ℝ × ℝ)) :=
      isOpen_Ioi.preimage continuous_fst
    convert h using 1
    ext q
    simp [Set.mem_Ioi]
  continuousOn_toFun := by
    have hcont : Continuous fun z : RightHalfPlane => (z.val.re, z.val.im) :=
      (Complex.continuous_re.comp continuous_subtypeVal).prodMk
        (Complex.continuous_im.comp continuous_subtypeVal)
    exact hcont.continuousOn
  continuousOn_invFun := by
    have hcont : Continuous fun q : ℝ × ℝ =>
        (⟨((max q.1 0 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I, by
          change 0 ≤ ((((max q.1 0 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I).re)
          simp [Complex.add_re, Complex.ofReal_re]⟩ : RightHalfPlane) :=
      Continuous.subtype_mk
        ((Complex.continuous_ofReal.comp (continuous_fst.max continuous_const)).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
        (fun q => by
          change 0 ≤ ((((max q.1 0 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I).re)
          simp [Complex.add_re, Complex.ofReal_re])
    exact hcont.continuousOn

/-- The right half-plane is a nonempty `TameBoundaryRay`. -/
noncomputable def rightHalfPlaneTameBoundaryRay :
    TameBoundaryRay RightHalfPlane rhBoundary rhBase where
  ray :=
    { rho := rightHalfPlaneTameRho
      rho_zero := by
        apply Subtype.ext
        apply Complex.ext
        · simp [rightHalfPlaneTameRho, rhBase]
        · simp [rightHalfPlaneTameRho, rhBase]
      continuous_rho := continuous_rightHalfPlaneTameRho
      injective_rho := injective_rightHalfPlaneTameRho
      interior_flat := by
        intro t
        refine ⟨rhInteriorChart, ?_, ?_⟩
        · change 0 < (rightHalfPlaneTameRho
            ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩).val.re
          rw [rightHalfPlaneTameRho_re]
          exact div_pos t.property.1 (sub_pos.mpr t.property.2)
        · rw [isSliceChart_iff]
          intro z hz
          constructor
          · intro hzrange
            obtain ⟨s, hs⟩ := hzrange
            simp only [mem_prod, mem_univ, true_and]
            change z.val.im = 0
            rw [← hs]
            exact rightHalfPlaneTameRho_im s
          · intro hzslice
            have hre : 0 ≤ z.val.re := by
              exact le_of_lt (by simpa [rhInteriorChart] using hz)
            have hzim : z.val.im = 0 := by
              have := (mem_prod.1 hzslice).2
              simpa [rhInteriorChart] using this
            refine ⟨⟨z.val.re / (1 + z.val.re), ⟨?_, ?_⟩⟩, ?_⟩
            · exact div_nonneg hre (by linarith)
            · rw [div_lt_one (by linarith)]
              linarith
            · apply Subtype.ext
              apply Complex.ext
              · rw [rightHalfPlaneTameRho_re]
                have h1p : 1 + z.val.re ≠ 0 := by linarith
                field_simp [h1p]
                ring
              · rw [rightHalfPlaneTameRho_im, hzim]
      escapes := by
        intro K hKcompact
        obtain ⟨M, hM⟩ := hKcompact.bddAbove_image
          ((Complex.continuous_re.comp
            (continuous_subtypeVal : Continuous fun z : RightHalfPlane => (z : ℂ))).continuousOn)
        let B : ℝ := max M 0
        have hB : 0 ≤ B := le_max_right M 0
        let t0 : ℝ := (B + 1) / (B + 2)
        have ht0_lt : t0 < 1 := by
          change (B + 1) / (B + 2) < 1
          rw [div_lt_one (by linarith)]
          linarith
        refine ⟨t0, ht0_lt, ?_⟩
        intro t htR hmem
        have ht_lt1 : (t : ℝ) < 1 := t.property.2
        have h3 : B + 1 < (t : ℝ) * (B + 2) := by
          change (B + 1) / (B + 2) < (t : ℝ) at htR
          rwa [div_lt_iff₀ (by linarith : (0 : ℝ) < B + 2)] at htR
        have hden : 0 < 1 - (t : ℝ) := sub_pos.mpr ht_lt1
        have h4 : B * (1 - (t : ℝ)) < (t : ℝ) := by nlinarith
        have hs_gt : B < (t : ℝ) / (1 - (t : ℝ)) := by
          rwa [lt_div_iff₀ hden]
        have hle : (rightHalfPlaneTameRho t).val.re ≤ M := by
          exact hM ⟨rightHalfPlaneTameRho t, hmem, rfl⟩
        have hgt : B < (rightHalfPlaneTameRho t).val.re := by
          simpa [rightHalfPlaneTameRho_re] using hs_gt
        linarith [le_max_left M 0] }
  hp := by
    change (rhBase : RightHalfPlane).val.re = 0
    simp [rhBase]
  boundary := by
    intro t ht
    change ¬ (rightHalfPlaneTameRho t).val.re = 0
    rw [rightHalfPlaneTameRho_re]
    have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    exact ne_of_gt (div_pos htpos (by linarith [t.property.2]))
  base_halfstrip := by
    refine ⟨rhBaseChart, mem_univ _, ?_, ?_⟩
    · intro z _
      change z ∈ rhBoundary ↔ (rhBaseChart z).val.1 = 0
      change z.val.re = 0 ↔ z.val.re / (1 + z.val.re) = 0
      constructor
      · intro hz; rw [hz, zero_div]
      · intro hz
        rcases div_eq_zero_iff.1 hz with h | h
        · exact h
        · exfalso; have hre : 0 ≤ z.val.re := z.property; linarith
    · intro t _
      constructor
      · change (rightHalfPlaneTameRho t).val.re / (1 + (rightHalfPlaneTameRho t).val.re) = (t : ℝ)
        rw [rightHalfPlaneTameRho_re]
        have hden : 1 - (t : ℝ) ≠ 0 := by linarith [t.property.2]
        field_simp [hden]
        ring
      · change (rightHalfPlaneTameRho t).val.im = 0
        rw [rightHalfPlaneTameRho_im]

theorem rightHalfPlaneTameBoundaryRay_nonempty :
    Nonempty (TameBoundaryRay RightHalfPlane rhBoundary rhBase) :=
  ⟨rightHalfPlaneTameBoundaryRay⟩

end

end TauCeti

end
