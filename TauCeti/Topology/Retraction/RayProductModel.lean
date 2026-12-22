/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutPresentationAssembly

/-!
# A concrete model of `RayProductNeighborhood`

This file constructs an inhabitant of `RayProductNeighborhood` on the closed right half-plane
`RightHalfPlane = {z : ℂ | 0 ≤ z.re}` with boundary `bd = {z | z.re = 0}`, the tube
`N = {z | -1 ≤ z.im ≤ 1}` and the ray `γ t = t / (1 - t)` along the positive real axis
(`γ 1 = ∞`). The product coordinates are `e(z) = (z.re / (1 + z.re), z.im)`.

This witnesses that the corrected definition (first coordinate in `Ico 0 1`) is consistent, and
that `RayProductNeighborhood` is nonempty.
-/

public section

noncomputable section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

/-- The closed right half-plane. -/
abbrev RightHalfPlane : Type := {z : ℂ | 0 ≤ z.re}

/-- The imaginary-axis boundary of the closed right half-plane. -/
def rightHalfPlaneBoundary : Set RightHalfPlane := {z | z.val.re = 0}

/-- The basepoint `0` on the boundary of the right half-plane. -/
def rightHalfPlaneBase : RightHalfPlane := ⟨0, by simp⟩

/-- The tube `{z | -1 ≤ z.im ≤ 1}` around the positive real axis in the right half-plane. -/
def rightHalfPlaneTube : Set RightHalfPlane := {z | z.val.im ∈ Icc (-1 : ℝ) 1}

lemma rightHalfPlaneBase_mem_boundary : rightHalfPlaneBase ∈ rightHalfPlaneBoundary := by
  simp [rightHalfPlaneBase, rightHalfPlaneBoundary]

lemma rightHalfPlaneBase_mem_tube : rightHalfPlaneBase ∈ rightHalfPlaneTube := by
  simp [rightHalfPlaneBase, rightHalfPlaneTube]

/-- Product coordinate `z ↦ (z.re / (1 + z.re), z.im)`. -/
def halfPlaneCoord (z : ↥rightHalfPlaneTube) :
    ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) :=
  (⟨(z.val.val).re / (1 + (z.val.val).re), by
      have hre : 0 ≤ (z.val.val).re := z.val.property
      exact ⟨div_nonneg hre (by linarith), by
        rw [div_lt_one (by linarith)]
        linarith⟩⟩,
   ⟨(z.val.val).im, z.property⟩)

/-- Inverse product coordinate `(t, s) ↦ (t / (1 - t)) + s i`. -/
def halfPlaneInv (q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1)) : ↥rightHalfPlaneTube :=
  let a : ℝ := (q.1 : ℝ)
  let s : ℝ := (q.2 : ℝ)
  let r : ℝ := a / (1 - a)
  have hr : 0 ≤ r := div_nonneg q.1.property.1 (by linarith [q.1.property.2])
  let z : ℂ := (r : ℂ) + (s : ℂ) * Complex.I
  have hzre : z.re = r := by
    simp [z]
  have hzim : z.im = s := by
    simp [z]
  ⟨⟨z, by simpa [hzre] using hr⟩, by
    change z.im ∈ Icc (-1 : ℝ) 1
    rw [hzim]
    exact q.2.property⟩

lemma halfPlaneInv_re (q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1)) :
    (halfPlaneInv q).val.val.re = (q.1 : ℝ) / (1 - (q.1 : ℝ)) := by
  dsimp only [halfPlaneInv]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero]
  ring

lemma halfPlaneInv_im (q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1)) :
    (halfPlaneInv q).val.val.im = (q.2 : ℝ) := by
  dsimp only [halfPlaneInv]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero]
  ring

lemma halfPlaneCoord_inv (q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1)) :
    halfPlaneCoord (halfPlaneInv q) = q := by
  apply Prod.ext
  · apply Subtype.ext
    have ha0 : 0 ≤ (q.1 : ℝ) := q.1.property.1
    have ha1 : (q.1 : ℝ) < 1 := q.1.property.2
    have h1a : 0 < 1 - (q.1 : ℝ) := by linarith
    have h1a' : (1 : ℝ) - (q.1 : ℝ) ≠ 0 := ne_of_gt h1a
    have h1p : 0 < 1 + (q.1 : ℝ) / (1 - (q.1 : ℝ)) := by
      have : 0 ≤ (q.1 : ℝ) / (1 - (q.1 : ℝ)) := div_nonneg ha0 (le_of_lt h1a)
      linarith
    have h1p' : (1 : ℝ) + (q.1 : ℝ) / (1 - (q.1 : ℝ)) ≠ 0 := ne_of_gt h1p
    simp only [halfPlaneCoord]
    rw [halfPlaneInv_re]
    field_simp [h1a', h1p']
    ring
  · apply Subtype.ext
    simp only [halfPlaneCoord]
    rw [halfPlaneInv_im]

lemma halfPlaneInv_coord (z : ↥rightHalfPlaneTube) :
    halfPlaneInv (halfPlaneCoord z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  apply Complex.ext
  · -- real part
    have hre : 0 ≤ (z.val.val).re := z.val.property
    have h1p : 0 < 1 + (z.val.val).re := by linarith
    have h1p' : (1 : ℝ) + (z.val.val).re ≠ 0 := ne_of_gt h1p
    rw [halfPlaneInv_re]
    simp only [halfPlaneCoord]
    field_simp [h1p']
    ring
  · -- imaginary part
    rw [halfPlaneInv_im]
    simp only [halfPlaneCoord]

lemma continuous_halfPlaneCoord : Continuous halfPlaneCoord := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    have hre : Continuous (fun z : ↥rightHalfPlaneTube => (z.val.val).re) :=
      Complex.continuous_re.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact hre.div (continuous_const.add hre) (fun z => by
      have hz : 0 ≤ (z.val.val).re := z.val.property
      linarith)
  · exact Continuous.subtype_mk
      (Complex.continuous_im.comp (continuous_subtypeVal.comp continuous_subtypeVal)) _

lemma continuous_halfPlaneInv : Continuous halfPlaneInv := by
  -- first show continuity of the complex point
  have ha : Continuous (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) => (q.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hs : Continuous (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) => (q.2 : ℝ)) :=
    continuous_subtypeVal.comp continuous_snd
  have hden : ∀ q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1), 1 - (q.1 : ℝ) ≠ 0 := by
    intro q h
    have hq := q.1.property.2
    linarith
  have hr : Continuous (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) =>
      (q.1 : ℝ) / (1 - (q.1 : ℝ))) :=
    ha.div (continuous_const.sub ha) hden
  have hz : Continuous (fun q : ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) =>
      (((q.1 : ℝ) / (1 - (q.1 : ℝ)) : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hr).add (Complex.continuous_ofReal.comp hs |>.mul continuous_const)
  exact Continuous.subtype_mk (Continuous.subtype_mk hz _) _

/-- The product-coordinate homeomorphism `N ≃ₜ [0,1) × [-1,1]`. -/
def halfPlaneHomeomorph : ↥rightHalfPlaneTube ≃ₜ ↥(Ico (0 : ℝ) 1) × ↥(Icc (-1 : ℝ) 1) where
  toFun := halfPlaneCoord
  invFun := halfPlaneInv
  left_inv := halfPlaneInv_coord
  right_inv := halfPlaneCoord_inv
  continuous_toFun := continuous_halfPlaneCoord
  continuous_invFun := continuous_halfPlaneInv


/-! ## The ray `t ↦ t / (1 - t)` along the positive real axis -/

/-- The finite point `t / (1 - t)` of the ray in the right half-plane (at `t = 1` the formula
gives `0`, but `halfPlaneRayFun` sends `t = 1` to `∞`). -/
def halfPlaneRayZ (t : I) : RightHalfPlane :=
  ⟨(((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ), by
    change 0 ≤ ((((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    exact div_nonneg t.property.1 (by linarith [t.property.2])⟩

lemma halfPlaneRayZ_re (t : I) :
    (halfPlaneRayZ t).val.re = (t : ℝ) / (1 - (t : ℝ)) := by
  change (((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ).re = _
  rw [Complex.ofReal_re]

lemma halfPlaneRayZ_im (t : I) : (halfPlaneRayZ t).val.im = 0 := by
  change (((t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ).im = 0
  rw [Complex.ofReal_im]

/-- The ray `t ↦ t / (1 - t)` in the one-point compactification, with `t = 1` sent to `∞`. -/
def halfPlaneRayFun (t : I) : OnePoint RightHalfPlane :=
  if (t : ℝ) < 1 then (↑(halfPlaneRayZ t) : OnePoint RightHalfPlane) else ∞

lemma halfPlaneRayFun_of_lt {t : I} (ht : (t : ℝ) < 1) :
    halfPlaneRayFun t = (↑(halfPlaneRayZ t) : OnePoint RightHalfPlane) := by
  simp [halfPlaneRayFun, ht]

lemma halfPlaneRayFun_ne_infty {t : I} (ht : (t : ℝ) < 1) : halfPlaneRayFun t ≠ ∞ := by
  rw [halfPlaneRayFun_of_lt ht]
  exact OnePoint.coe_ne_infty _

lemma halfPlaneRayFun_lt_one {t : I} (ht : halfPlaneRayFun t ≠ ∞) : (t : ℝ) < 1 := by
  by_contra h
  have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt h)
  have htI : t = (1 : I) := Subtype.ext ht1
  exact ht (by rw [htI]; simp [halfPlaneRayFun])

/-- Continuity of the finite part `t ↦ t / (1 - t)` at `t < 1`. -/
lemma continuousAt_halfPlaneRayZ {t : I} (ht : (t : ℝ) < 1) :
    ContinuousAt halfPlaneRayZ t := by
  have hden : (1 : ℝ) - (t : ℝ) ≠ 0 := by linarith
  have hreal : ContinuousAt (fun u : I => (u : ℝ) / (1 - (u : ℝ))) t :=
    (continuous_subtypeVal : Continuous fun u : I => (u : ℝ)).continuousAt.div
      ((continuous_const.sub continuous_subtypeVal).continuousAt) hden
  have hcont : ContinuousAt (fun u : I => (((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp hreal
  have hmem : ∀ u : I, (((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ) ∈ {z : ℂ | 0 ≤ z.re} := by
    intro u
    change 0 ≤ (Complex.ofReal ((u : ℝ) / (1 - (u : ℝ)))).re
    rw [Complex.ofReal_re]
    exact div_nonneg u.property.1 (by linarith [u.property.2])
  have hcod : ContinuousAt (fun u : I =>
      (⟨(((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ), hmem u⟩ : RightHalfPlane)) t :=
    (continuousAt_codRestrict_iff (f := fun u : I => (((u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ))
      (t := {z : ℂ | 0 ≤ z.re}) hmem).mpr hcont
  convert hcod using 1
  funext u
  apply Subtype.ext
  rfl

lemma continuous_halfPlaneRayFun : Continuous halfPlaneRayFun := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : ℝ) < 1
  · have hcont_z := continuousAt_halfPlaneRayZ ht
    have hcont_coe : ContinuousAt (fun u : I => (↑(halfPlaneRayZ u) : OnePoint RightHalfPlane))
        t :=
      (OnePoint.continuous_coe (X := RightHalfPlane)).continuousAt.comp hcont_z
    have hev : halfPlaneRayFun =ᶠ[𝓝 t]
        fun u : I => (↑(halfPlaneRayZ u) : OnePoint RightHalfPlane) := by
      have hU : {u : I | (u : ℝ) < 1} ∈ 𝓝 t :=
        (isOpen_Iio.preimage continuous_subtypeVal).mem_nhds ht
      filter_upwards [hU] with u hu
      exact halfPlaneRayFun_of_lt hu
    exact hcont_coe.congr hev.symm
  · have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt ht)
    have htI : t = (1 : I) := Subtype.ext ht1
    rw [htI]
    have hval : halfPlaneRayFun 1 = ∞ := by
      simp [halfPlaneRayFun]
    rw [ContinuousAt, hval]
    change map halfPlaneRayFun (𝓝 (1 : I)) ≤ 𝓝 (∞ : OnePoint RightHalfPlane)
    rw [OnePoint.le_nhds_infty]
    intro K _hKclosed hKcompact
    rw [Filter.mem_map]
    obtain ⟨M, hM⟩ := hKcompact.bddAbove_image
      ((Complex.continuous_re.comp
        (continuous_subtypeVal : Continuous fun z : RightHalfPlane => (z : ℂ))).continuousOn)
    let B : ℝ := max M 0
    have hB : 0 ≤ B := le_max_right M 0
    let t0 : I := ⟨(B + 1) / (B + 2), by
      constructor
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]
        linarith⟩
    have ht0 : (t0 : ℝ) < 1 := by
      change (B + 1) / (B + 2) < 1
      rw [div_lt_one (by linarith)]
      linarith
    let U0 : Set I := {t : I | (t0 : ℝ) < (t : ℝ)}
    have hU0open : IsOpen U0 := isOpen_Ioi.preimage continuous_subtypeVal
    have h1mem : (1 : I) ∈ U0 := ht0
    have hsub : U0 ⊆ halfPlaneRayFun ⁻¹' ((↑) '' Kᶜ ∪ {∞}) := by
      intro t ht
      have htle : (t : ℝ) ≤ 1 := t.property.2
      by_cases hteq : (t : ℝ) = 1
      · have htI' : t = (1 : I) := Subtype.ext hteq
        rw [htI']
        change halfPlaneRayFun 1 ∈ (↑) '' Kᶜ ∪ {∞}
        rw [show halfPlaneRayFun 1 = ∞ from by simp [halfPlaneRayFun]]
        exact Or.inr rfl
      · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne htle hteq
        have hstep : (t0 : ℝ) < (t : ℝ) := ht
        have h3 : B + 1 < (t : ℝ) * (B + 2) := by
          change (B + 1) / (B + 2) < (t : ℝ) at hstep
          rwa [div_lt_iff₀ (by linarith : (0 : ℝ) < B + 2)] at hstep
        have hden : 0 < 1 - (t : ℝ) := sub_pos.mpr htlt
        have h4 : B * (1 - (t : ℝ)) < (t : ℝ) := by nlinarith
        have hs_gt : B < (t : ℝ) / (1 - (t : ℝ)) := by
          rwa [lt_div_iff₀ hden]
        change halfPlaneRayFun t ∈ (↑) '' Kᶜ ∪ {∞}
        rw [halfPlaneRayFun_of_lt htlt]
        refine Or.inl ⟨halfPlaneRayZ t, ?_, rfl⟩
        intro hmemK
        have hle : (halfPlaneRayZ t).val.re ≤ M := by
          have hmemimg : (halfPlaneRayZ t).val.re ∈
              (fun z : RightHalfPlane => z.val.re) '' K :=
            ⟨halfPlaneRayZ t, hmemK, rfl⟩
          exact hM hmemimg
        have hgt : B < (halfPlaneRayZ t).val.re := by
          simpa [halfPlaneRayZ_re] using hs_gt
        linarith [le_max_left M 0]
    exact Filter.mem_of_superset (hU0open.mem_nhds h1mem) hsub

/-- The simple proper ray `t ↦ t / (1 - t)` of the closed right half-plane, from `0` to `∞`. -/
def halfPlaneRay : Path (rightHalfPlaneBase : OnePoint RightHalfPlane) ∞ where
  toFun := halfPlaneRayFun
  continuous_toFun := continuous_halfPlaneRayFun
  source' := by
    rw [halfPlaneRayFun_of_lt (by norm_num : ((0 : ℝ) < 1))]
    congr 1
    apply Subtype.ext
    apply Complex.ext
    · simp [halfPlaneRayZ, rightHalfPlaneBase]
    · simp [halfPlaneRayZ, rightHalfPlaneBase]
  target' := by
    simp [halfPlaneRayFun]


/-! ## Interior and boundary computations for the tube -/

lemma rightHalfPlaneTube_im_eq_neg_one_not_mem_interior (z : RightHalfPlane)
    (h : z.val.im = -1) : z ∉ interior rightHalfPlaneTube := by
  intro hzint
  have hcl : z ∈ closure rightHalfPlaneTubeᶜ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let w : RightHalfPlane :=
      ⟨z.val - ((ε / 2 : ℝ) : ℂ) * Complex.I, by
        have hre : (z.val - ((ε / 2 : ℝ) : ℂ) * Complex.I).re = z.val.re := by
          simp
        change 0 ≤ (z.val - ((ε / 2 : ℝ) : ℂ) * Complex.I).re
        rw [hre]
        exact z.property⟩
    refine ⟨w, ?_, ?_⟩
    · intro hw
      have hmem : w.val.im ∈ Icc (-1 : ℝ) 1 := hw
      have himw : w.val.im = -1 - ε / 2 := by
        change (z.val - ((ε / 2 : ℝ) : ℂ) * Complex.I).im = -1 - ε / 2
        simp [h]
      linarith [hε, hmem.1]
    · rw [Subtype.dist_eq, dist_eq_norm]
      have hdiff : z.val - w.val = ((ε / 2 : ℝ) : ℂ) * Complex.I := by
        change z.val - (z.val - ((ε / 2 : ℝ) : ℂ) * Complex.I) = _
        ring
      rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]
      linarith
  rw [interior_eq_compl_closure_compl] at hzint
  exact hzint hcl

lemma rightHalfPlaneTube_im_eq_one_not_mem_interior (z : RightHalfPlane)
    (h : z.val.im = 1) : z ∉ interior rightHalfPlaneTube := by
  intro hzint
  have hcl : z ∈ closure rightHalfPlaneTubeᶜ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let w : RightHalfPlane :=
      ⟨z.val + ((ε / 2 : ℝ) : ℂ) * Complex.I, by
        have hre : (z.val + ((ε / 2 : ℝ) : ℂ) * Complex.I).re = z.val.re := by
          simp
        change 0 ≤ (z.val + ((ε / 2 : ℝ) : ℂ) * Complex.I).re
        rw [hre]
        exact z.property⟩
    refine ⟨w, ?_, ?_⟩
    · intro hw
      have hmem : w.val.im ∈ Icc (-1 : ℝ) 1 := hw
      have himw : w.val.im = 1 + ε / 2 := by
        change (z.val + ((ε / 2 : ℝ) : ℂ) * Complex.I).im = 1 + ε / 2
        simp [h]
      linarith [hε, hmem.2]
    · rw [Subtype.dist_eq, dist_eq_norm]
      have hdiff : z.val - w.val = -(((ε / 2 : ℝ) : ℂ) * Complex.I) := by
        change z.val - (z.val + ((ε / 2 : ℝ) : ℂ) * Complex.I) = _
        ring
      rw [hdiff, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]
      linarith
  rw [interior_eq_compl_closure_compl] at hzint
  exact hzint hcl

lemma rightHalfPlaneTube_interior_iff (z : RightHalfPlane) :
    z ∈ interior rightHalfPlaneTube ↔ -1 < z.val.im ∧ z.val.im < 1 := by
  constructor
  · intro hzint
    have hz : z ∈ rightHalfPlaneTube := interior_subset hzint
    have hN : z.val.im ∈ Icc (-1 : ℝ) 1 := hz
    constructor
    · by_contra h
      have him : z.val.im = -1 := le_antisymm (not_lt.mp h) hN.1
      exact rightHalfPlaneTube_im_eq_neg_one_not_mem_interior z him hzint
    · by_contra h
      have him : z.val.im = 1 := le_antisymm hN.2 (not_lt.mp h)
      exact rightHalfPlaneTube_im_eq_one_not_mem_interior z him hzint
  · rintro ⟨h1, h2⟩
    have hOpen : IsOpen {w : RightHalfPlane | w.val.im ∈ Ioo (-1 : ℝ) 1} :=
      isOpen_Ioo.preimage
        (Complex.continuous_im.comp (continuous_subtypeVal : Continuous fun w : RightHalfPlane => (w : ℂ)))
    have hsub : {w : RightHalfPlane | w.val.im ∈ Ioo (-1 : ℝ) 1} ⊆ rightHalfPlaneTube := by
      intro w hw
      exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    exact interior_maximal hsub hOpen ⟨h1, h2⟩


/-! ## The concrete `RayProductNeighborhood` on the closed right half-plane -/

/-- The concrete `RayProductNeighborhood` on the closed right half-plane with boundary the
imaginary axis, tube `{z | -1 ≤ z.im ≤ 1}` and ray `t ↦ t / (1 - t)`. -/
def halfPlaneRayProductNeighborhood :
    RayProductNeighborhood RightHalfPlane rightHalfPlaneBoundary halfPlaneRay where
  N := rightHalfPlaneTube
  hNclosed := by
    change IsClosed {z : RightHalfPlane | z.val.im ∈ Icc (-1 : ℝ) 1}
    exact isClosed_Icc.preimage
      (Complex.continuous_im.comp
        (continuous_subtypeVal : Continuous fun z : RightHalfPlane => (z : ℂ)))
  e := halfPlaneHomeomorph
  hray_sub := by
    intro t ht
    have htlt : (t : ℝ) < 1 := halfPlaneRayFun_lt_one ht
    have hz : onePointToZ (halfPlaneRay t) ht = halfPlaneRayZ t := by
      exact OnePoint.coe_injective (X := RightHalfPlane) (by
        rw [onePointToZ_coe]
        change halfPlaneRayFun t = (↑(halfPlaneRayZ t) : OnePoint RightHalfPlane)
        exact halfPlaneRayFun_of_lt htlt)
    change (onePointToZ (halfPlaneRay t) ht).val.im ∈ Icc (-1 : ℝ) 1
    rw [hz, halfPlaneRayZ_im]
    norm_num
  e_ray := by
    intro t ht
    have htlt : (t : ℝ) < 1 := halfPlaneRayFun_lt_one ht
    have hz : onePointToZ (halfPlaneRay t) ht = halfPlaneRayZ t := by
      exact OnePoint.coe_injective (X := RightHalfPlane) (by
        rw [onePointToZ_coe]
        change halfPlaneRayFun t = (↑(halfPlaneRayZ t) : OnePoint RightHalfPlane)
        exact halfPlaneRayFun_of_lt htlt)
    have hmem : halfPlaneRayZ t ∈ rightHalfPlaneTube := by
      change (halfPlaneRayZ t).val.im ∈ Icc (-1 : ℝ) 1
      rw [halfPlaneRayZ_im]
      norm_num
    rw [show (⟨onePointToZ (halfPlaneRay t) ht, _⟩ : ↥rightHalfPlaneTube) =
      ⟨halfPlaneRayZ t, hmem⟩ from Subtype.ext hz]
    change halfPlaneCoord ⟨halfPlaneRayZ t, hmem⟩ = _
    apply Prod.ext
    · apply Subtype.ext
      change (halfPlaneRayZ t).val.re / (1 + (halfPlaneRayZ t).val.re) = (t : ℝ)
      rw [halfPlaneRayZ_re]
      have h1 : 0 ≤ (t : ℝ) := t.property.1
      field_simp
      ring
    · apply Subtype.ext
      change (halfPlaneRayZ t).val.im = 0
      rw [halfPlaneRayZ_im]
  hfin := fun t ht => halfPlaneRayFun_ne_infty ht
  hseam_not_interior := by
    intro z hz hs
    change (halfPlaneCoord ⟨z, hz⟩).2.val = 1 ∨ (halfPlaneCoord ⟨z, hz⟩).2.val = -1 at hs
    change z.val.im = 1 ∨ z.val.im = -1 at hs
    rw [rightHalfPlaneTube_interior_iff z]
    rintro ⟨h1, h2⟩
    rcases hs with h | h <;> linarith
  hinterior := by
    intro z hz
    change z ∈ interior rightHalfPlaneTube ↔ -1 < z.val.im ∧ z.val.im < 1
    exact rightHalfPlaneTube_interior_iff z
  hboundary := by
    intro z hz he
    change z.val.re / (1 + z.val.re) = 0 at he
    have hzre : 0 ≤ z.val.re := z.property
    have h1p : (1 : ℝ) + z.val.re ≠ 0 := by
      intro h
      linarith
    have hre : z.val.re = 0 := by
      have h := (div_eq_zero_iff).mp he
      rcases h with h | h
      · exact h
      · exact absurd h h1p
    exact hre
  hzero_eq_ray := by
    intro z hz hsecond
    change z.val.im = 0 at hsecond
    have hzre : 0 ≤ z.val.re := z.property
    have h1p : (1 : ℝ) + z.val.re ≠ 0 := by
      intro h
      linarith
    have h1ppos : 0 < 1 + z.val.re := by linarith
    have htmem : z.val.re / (1 + z.val.re) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hzre h1ppos.le
      · rw [div_le_one h1ppos]
        linarith
    let t : I := ⟨z.val.re / (1 + z.val.re), htmem⟩
    have htlt : (t : ℝ) < 1 := by
      change z.val.re / (1 + z.val.re) < 1
      rw [div_lt_one h1ppos]
      linarith
    refine ⟨t, ?_⟩
    change halfPlaneRayFun t = (z : OnePoint RightHalfPlane)
    rw [halfPlaneRayFun_of_lt htlt]
    congr 1
    apply Subtype.ext
    apply Complex.ext
    · rw [halfPlaneRayZ_re]
      change (z.val.re / (1 + z.val.re)) / (1 - z.val.re / (1 + z.val.re)) = z.val.re
      field_simp [h1p]
      ring
    · rw [halfPlaneRayZ_im, hsecond]
  hbd_iff_edge := by
    intro z hz hbd
    change z.val.re / (1 + z.val.re) = 0
    change z.val.re = 0 at hbd
    rw [hbd, zero_div]
  hbase_mem := by
    change (rightHalfPlaneBase : RightHalfPlane).val.im ∈ Icc (-1 : ℝ) 1
    norm_num [rightHalfPlaneBase]
  hbase_coord := by
    change halfPlaneCoord ⟨rightHalfPlaneBase, _⟩ = _
    apply Prod.ext
    · apply Subtype.ext
      change (rightHalfPlaneBase : RightHalfPlane).val.re /
        (1 + (rightHalfPlaneBase : RightHalfPlane).val.re) = 0
      norm_num [rightHalfPlaneBase]
    · apply Subtype.ext
      change (rightHalfPlaneBase : RightHalfPlane).val.im = 0
      norm_num [rightHalfPlaneBase]

/-- **Nonemptiness of the corrected `RayProductNeighborhood`**: there is a concrete product
neighbourhood of the ray `t ↦ t / (1 - t)` on the closed right half-plane. This witnesses that
the target `Ico 0 1 × Icc (-1) 1` makes the structure consistent; the boundary of this model is
noncompact, so it cannot support a `BoundaryLoopWithBasepoint` or `EdgeRayCutRaw`. -/
theorem halfPlaneRayProductNeighborhood_nonempty :
    Nonempty (RayProductNeighborhood RightHalfPlane rightHalfPlaneBoundary halfPlaneRay) :=
  ⟨halfPlaneRayProductNeighborhood⟩

end TauCeti

end

end
