/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
public import TauCeti.Analysis.Complex.Harmonic.Barrier
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Barrier
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.LocalBarrier
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningChart
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import TauCeti.Topology.FilledHullGlue

/-!
# Tangent-ball bridge for regular boundary points

This file supplies the analytic bridge from a regular boundary point of a filled hull to
`TangentBallAt` data: a nonzero real-linear functional on the chart coordinate is represented as
an imaginary coordinate after a conformal rotation, the implicit function theorem produces a
`C²` graph, and the planar tangent-ball theorem is pulled back through the chart.

## Main results

* `TauCeti.realCLM_apply_eq_im_mul`, `TauCeti.realCLM_coeff_ne_zero`: real-linear functionals on
  `ℂ` as imaginary coordinates.
* `TauCeti.mfderiv_chartRep_deriv_nonzero`: nonvanishing chart derivative from `IsRegularValue`.
* `TauCeti.exists_implicitParameter_of_chartRep`, `TauCeti.exists_implicitGraph_of_chartRep`:
  the implicit graph in rotated chart coordinates.
* `TauCeti.tangentBallAt_of_implicitGraph` and
  `TauCeti.RiemannSurface.tangentBallAt_of_upperGraphData`: pullback of a planar tangent ball to
  `TangentBallAt`.
-/

public section

noncomputable section
open Filter InnerProductSpace IsManifold Metric Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ## (a) Real-linear functionals on `ℂ` as `Im (α * z)` -/

/-- **Every real-linear functional on `ℂ` is an imaginary-coordinate functional.** For
`A : ℂ →L[ℝ] ℝ`, put `α := (A I : ℂ) + I * (A 1 : ℂ)`. Then `A z = Im (α * z)`. -/
theorem realCLM_apply_eq_im_mul (A : ℂ →L[ℝ] ℝ) (z : ℂ) :
    A z = (((A Complex.I : ℂ) + Complex.I * (A 1 : ℂ)) * z).im := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hz, map_add]
  have hre : A (z.re : ℂ) = z.re * A 1 := by
    have := A.map_smul z.re (1 : ℂ)
    simpa using this
  have him : A ((z.im : ℂ) * Complex.I) = z.im * A Complex.I := by
    have := A.map_smul z.im Complex.I
    simpa using this
  rw [hre, him]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- If `A ≠ 0`, then the coefficient `α = A I + I * A 1` in
`realCLM_apply_eq_im_mul` is nonzero. Thus `w = α * (z - z₀)` is a conformal linear coordinate
with `A (z - z₀) = Im w`, and the level `A = 0` is horizontal in `w`-coordinates. -/
theorem realCLM_coeff_ne_zero {A : ℂ →L[ℝ] ℝ} (hA : A ≠ 0) :
    (A Complex.I : ℂ) + Complex.I * (A 1 : ℂ) ≠ 0 := by
  intro h
  apply hA
  apply ContinuousLinearMap.ext
  intro z
  rw [realCLM_apply_eq_im_mul, h]
  simp

/-! ## (a') Chart derivative of a regular value -/

/-- **Chart derivative of a regular value is nonzero.** Let `X` be a complex manifold with its
real-analytic structure, `g : X → ℝ` `C¹`, `0` a regular value of `g`, and `e = chartAt ℂ q` with
`g q = 0`. Then the chart representative `G := g ∘ e.symm` at `z₀ := e q` has nonzero real
derivative.

Proof plan: `IsRegularValue` gives surjectivity (hence nonvanishing) of `mfderiv I 𝓘(ℝ) g q`;
write `mfderiv` in the preferred chart `e` as `fderiv ℝ (g ∘ e.symm) (e q) ∘L ...`; the derivative
of `e.symm` at `e q` is a linear equivalence (chart transition), so nonzero `mfderiv` implies
nonzero `fderiv`. -/
theorem mfderiv_chartRep_deriv_nonzero
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {g : X → ℝ} (_hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 g)
    (hreg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) g 0)
    {q : X} (hq : g q = 0) :
    fderiv ℝ (fun z : ℂ => g ((chartAt ℂ q).symm z)) (chartAt ℂ q q) ≠ 0 := by
  -- `IsRegularPoint` in the real analytic structure gives surjectivity of the derivative in the
  -- preferred extended real chart.
  have hpoint : IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ) g q := hreg.isRegularPoint hq
  have hsurj_ext : Function.Surjective (fderiv ℝ
      (g ∘ (extChartAt 𝓘(ℝ, ℂ) q).symm) (extChartAt 𝓘(ℝ, ℂ) q q)) :=
    hpoint.surjective_fderiv_comp_extChartAt_symm
  -- For the identity models `𝓘(ℝ, ℂ)` and `𝓘(ℂ)`, the extended chart agrees with `chartAt ℂ q`.
  have h_ext_coe : ⇑(extChartAt 𝓘(ℝ, ℂ) q) = ⇑(chartAt ℂ q) := by
    rw [extChartAt_coe, modelWithCornersSelf_coe]
    rfl
  have h_ext_symm : ⇑(extChartAt 𝓘(ℝ, ℂ) q).symm = ⇑(chartAt ℂ q).symm := by
    rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm]
    rfl
  have hpt : extChartAt 𝓘(ℝ, ℂ) q q = chartAt ℂ q q := by
    exact congrFun h_ext_coe q
  let f₁ : ℂ → ℝ := fun z => g ((chartAt ℂ q).symm z)
  let f₂ : ℂ → ℝ := g ∘ (extChartAt 𝓘(ℝ, ℂ) q).symm
  have hf : f₁ = f₂ := by
    funext z
    simp only [f₁, f₂, Function.comp_apply]
    rw [show (extChartAt 𝓘(ℝ, ℂ) q).symm z = (chartAt ℂ q).symm z from
      congrFun h_ext_symm z]
  have hsurj : Function.Surjective (fderiv ℝ f₁ (chartAt ℂ q q)) := by
    rw [hf, ← hpt]
    exact hsurj_ext
  intro h0
  obtain ⟨v, hv⟩ := hsurj 1
  rw [h0] at hv
  simp at hv

/-! ## (b) Implicit graph from a `C²` chart representative -/

/-- **First half of (b): rotated coordinates, `H`, `fderiv H`, and the implicit-parameter
call.** Let `G : ℂ → ℝ` be `C²` on an open `S ∋ z₀`, with `G z₀ = 0` and `fderiv ℝ G z₀ ≠ 0`.
Put `A := fderiv ℝ G z₀`, `α := A I + I * A 1 ≠ 0`, `G' w := G (z₀ + α⁻¹ * w)`, and
`H (λ, x) := G' (x + i λ)`.

Then:
* `fderiv ℝ G' 0 v = v.im` (in particular `= 0` on `1`, `= 1` on `I`);
* `HasFDerivAt H (fst) (0,0)`, i.e. `∂H/∂λ = 1` and `∂H/∂x = 0` at `0`;
* `exists_isOpen_contDiffOn_implicitParameter` applies with `ℓ = id`, producing a `C²` function
  `Λ : ℝ → ℝ` on an open `V ∋ 0` with `Λ 0 = 0`, `deriv Λ 0 = 0`, graph property
  `G (z₀ + α⁻¹ * (x + i Λ x)) = 0`, and local uniqueness
  `G (z₀ + α⁻¹ * (x + i λ)) = 0 → λ = Λ x` near `(0,0)`.

This theorem is complete (no `sorry`); only the conversion to `exists_implicitGraph_of_chartRep`
(choosing `W`, the `Ioo (-1) 1` restriction and the upper/lower side) is left there. -/
theorem exists_implicitParameter_of_chartRep
    {G : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S) {z₀ : ℂ} (hz₀ : z₀ ∈ S)
    (hG : ContDiffOn ℝ 2 G S) (hG0 : G z₀ = 0) (hdG : fderiv ℝ G z₀ ≠ 0) :
    ∃ (α : ℂ) (Λ : ℝ → ℝ) (V : Set ℝ),
      α ≠ 0 ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧ ContDiffOn ℝ 2 Λ V ∧ Λ 0 = 0 ∧ deriv Λ 0 = 0 ∧
      (∀ x ∈ V, G (z₀ + α⁻¹ * ((x : ℂ) + (Λ x : ℂ) * Complex.I)) = 0) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        G (z₀ + α⁻¹ * ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I)) = 0 → p.1 = Λ p.2) ∧
      (∀ v : ℂ, fderiv ℝ G z₀ (α⁻¹ * v) = v.im) := by
  let A : ℂ →L[ℝ] ℝ := fderiv ℝ G z₀
  let α : ℂ := (A Complex.I : ℂ) + Complex.I * (A 1 : ℂ)
  have hA : A ≠ 0 := hdG
  have hα : α ≠ 0 := realCLM_coeff_ne_zero (A := A) hA
  -- Affine coordinate change `φ w = z₀ + α⁻¹ * w` and `G' := G ∘ φ`.
  let φ : ℂ → ℂ := fun w => z₀ + α⁻¹ * w
  let G' : ℂ → ℝ := fun w => G (φ w)
  let S' : Set ℂ := φ ⁻¹' S
  have hφ2 : ContDiff ℝ 2 φ := by
    dsimp only [φ]
    exact contDiff_const.add (contDiff_const.mul contDiff_id)
  have hS'open : IsOpen S' := hS.preimage hφ2.continuous
  have h0S' : (0 : ℂ) ∈ S' := by
    change φ 0 ∈ S
    simpa [φ] using hz₀
  have hG'2 : ContDiffOn ℝ 2 G' S' :=
    hG.comp hφ2.contDiffOn (fun _ hw => hw)
  -- `fderiv ℝ G' 0 v = v.im`.
  have hGd : HasFDerivAt G A z₀ := by
    have hd : DifferentiableAt ℝ G z₀ :=
      (hG.contDiffAt (hS.mem_nhds hz₀)).differentiableAt (by norm_num)
    exact hd.hasFDerivAt
  have hφd : HasFDerivAt φ (α⁻¹ • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h1 : HasFDerivAt (fun w : ℂ => α⁻¹ * w)
        (α⁻¹ • ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).const_smul α⁻¹
    simpa [φ, add_comm] using h1.const_add z₀
  have hGd' : HasFDerivAt G A (φ 0) := by simpa [φ] using hGd
  have hG'd : HasFDerivAt G' (A.comp (α⁻¹ • ContinuousLinearMap.id ℝ ℂ)) 0 :=
    hGd'.comp 0 hφd
  have hG'0 : G' 0 = 0 := by
    change G (z₀ + α⁻¹ * 0) = 0
    simpa using hG0
  have hdG' : ∀ v : ℂ, fderiv ℝ G' 0 v = v.im := by
    intro v
    rw [hG'd.fderiv]
    change A (α⁻¹ • v) = v.im
    rw [smul_eq_mul]
    rw [realCLM_apply_eq_im_mul A (α⁻¹ * v)]
    have hmul : α * (α⁻¹ * v) = v := by
      rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    rw [hmul]
  have hAα : ∀ v : ℂ, fderiv ℝ G z₀ (α⁻¹ * v) = v.im := by
    intro v
    have h := hdG' v
    rw [hG'd.fderiv] at h
    have hcomp : (A.comp (α⁻¹ • ContinuousLinearMap.id ℝ ℂ)) v = A (α⁻¹ * v) := by
      rw [ContinuousLinearMap.comp_apply]
      change A (α⁻¹ • v) = A (α⁻¹ * v)
      rw [smul_eq_mul]
    rw [hcomp] at h
    exact h
  -- `H (λ, x) = G' (x + i λ)`, derivative `(λ, x) ↦ λ = fst`.
  let L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I
  have hL_apply : ∀ p : ℝ × ℝ, L p = (p.2 : ℂ) + (p.1 : ℂ) * Complex.I := by
    intro p
    simp [L]
  let H : ℝ × ℝ → ℝ := fun p => G' (L p)
  let O : Set (ℝ × ℝ) := L ⁻¹' S'
  have hOopen : IsOpen O := hS'open.preimage L.continuous
  have h0O : (0 : ℝ × ℝ) ∈ O := by
    change L 0 ∈ S'
    simpa [L] using h0S'
  have hH2 : ContDiffOn ℝ 2 H O :=
    hG'2.comp L.contDiff.contDiffOn (fun _ hp => hp)
  have hH0 : H 0 = 0 := by
    change G' (L 0) = 0
    simpa [L] using hG'0
  have hHd : HasFDerivAt H (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    have hG'd0 : HasFDerivAt G' (fderiv ℝ G' 0) 0 :=
      (hG'd.differentiableAt).hasFDerivAt
    have hG'd0' : HasFDerivAt G' (fderiv ℝ G' 0) (L 0) := by simpa [L] using hG'd0
    have hcomp : HasFDerivAt H ((fderiv ℝ G' 0).comp L) 0 :=
      hG'd0'.comp (f := L) (0 : ℝ × ℝ) L.hasFDerivAt
    have hderiv : (fderiv ℝ G' 0).comp L = ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro p
      change (fderiv ℝ G' 0) (L p) = p.1
      rw [hdG' (L p)]
      simp [L]
    rw [← hderiv]
    exact hcomp
  -- Apply the scalar implicit-parameter theorem.
  obtain ⟨Λ, V, hVopen, h0V, hΛ2V, hΛ0, hΛd, hgraph, hloc⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitParameter
      (𝕜 := ℝ) (E := ℝ) (C := ℝ) (H := H) (O := O) (n := 2)
      hH2 hOopen h0O (by norm_num) (A := ContinuousLinearMap.fst ℝ ℝ ℝ) hHd hH0
      (ContinuousLinearMap.id ℝ ℝ) (by simp)
  have hΛd0 : HasFDerivAt Λ (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) := by
    have hzero : -(ContinuousLinearMap.id ℝ ℝ ∘L ContinuousLinearMap.fst ℝ ℝ ℝ ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ) = (0 : ℝ →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext
      intro x
      simp
    simpa [hzero] using hΛd
  have hderivΛ : deriv Λ 0 = 0 := by
    simpa using hΛd0.hasDerivAt.deriv
  have hH_eq : ∀ lam x : ℝ,
      H (lam, x) = G (z₀ + α⁻¹ * ((x : ℂ) + (lam : ℂ) * Complex.I)) := by
    intro lam x
    simp [H, G', φ, hL_apply]
  refine ⟨α, Λ, V, hα, hVopen, h0V, hΛ2V, hΛ0, hderivΛ, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : H (Λ x, x) = 0 := by
      have h := (hgraph x hx).2
      simpa using h
    have hEq := hH_eq (Λ x) x
    rw [hEq] at hx0
    exact hx0
  · filter_upwards [hloc] with p hp hGzero
    apply hp
    rw [hH_eq p.1 p.2]
    exact hGzero
  · intro v
    exact hAα v

/-- **Local `C²` graph from a regular scalar equation.** The first half (rotated coordinates,
`fderiv`/`H` computation and the implicit-parameter call) is
`exists_implicitParameter_of_chartRep` above; this wrapper only converts its output to the
`Ioo (-1) 1` graph statement and chooses the open neighbourhood `W`.

Let `G : ℂ → ℝ` be `C²` on an open
neighbourhood `S` of `z₀`, with `G z₀ = 0` and `fderiv ℝ G z₀ ≠ 0`. Then there are:
* a nonzero `α : ℂ` (the coefficient from `realCLM_apply_eq_im_mul` for `fderiv ℝ G z₀`, so that
  `fderiv ℝ G z₀ (v) = Im (α * v)`);
* an open `W ⊆ ℂ` with `z₀ ∈ W` and `W ⊆ S`;
* a function `f : ℝ → ℝ` with `ContDiffOn ℝ 2 f U` for an open `U ∋ 0`, `f 0 = 0`,
  `deriv f 0 = 0`, and a neighbourhood `W' ⊆ W` of `z₀` such that in `w = α * (z - z₀)`
  coordinates the level is the upper graph `y = f x`, and `G` has one sign on `{f x < y}`.

Proof plan (Lean):
1. Let `A := fderiv ℝ G z₀` and `α := (A I : ℂ) + I * (A 1 : ℂ) ≠ 0` by (a).
2. Put `G' w := G (z₀ + α⁻¹ * w)` (so `w = α * (z - z₀)`); then `G'` is `C²` near `0`,
   `G' 0 = 0`, and `fderiv ℝ G' 0 (v) = Im v`: its partial derivative in the real direction is
   `0`, and in the imaginary direction is `1`. In particular `∂G'/∂y (0) = 1`.
3. Define `H : ℝ × ℝ → ℝ` by `H (λ, x) := G' (x + i λ)`; then `H 0 = 0`,
   `fderiv ℝ H 0 (1,0) = 1`, and `fderiv ℝ H 0 (0,1) = 0`.
4. Apply `ContDiffOn.exists_isOpen_contDiffOn_implicitParameter` with `𝕜 = ℝ`, `E = ℝ`,
   `C = ℝ`, `n = 2`, `H := H`, `O := {p | x + i λ ∈ S'}`, `ℓ := id` (`hℓ` is
   `fderiv ℝ H 0 (1,0) = 1`). Get `Λ : ℝ → ℝ`, open `V ∋ 0`, `ContDiffOn ℝ 2 Λ V`,
   `Λ 0 = 0`, `HasFDerivAt Λ (-(id ∘L A ∘L inr)) 0`, graph property and local uniqueness.
5. From `HasFDerivAt Λ ...` and `A (0,1) = 0`, get `deriv Λ 0 = 0`; set `f := Λ`.
6. Convert the graph property to the upper-graph containment for the side of `interior L`
   (or lower side; replace `w` by `-w` if needed).
-/
theorem exists_implicitGraph_of_chartRep
    {G : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S) {z₀ : ℂ} (hz₀ : z₀ ∈ S)
    (hG : ContDiffOn ℝ 2 G S) (hG0 : G z₀ = 0) (hdG : fderiv ℝ G z₀ ≠ 0) :
    ∃ (α : ℂ) (W : Set ℂ) (f : ℝ → ℝ),
      α ≠ 0 ∧ IsOpen W ∧ z₀ ∈ W ∧ W ⊆ S ∧
        ContDiffOn ℝ 2 f (Ioo (-1) 1) ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
        (∀ z ∈ W, G z = 0 ↔
          f ((α * (z - z₀)).re) = (α * (z - z₀)).im) ∧
        0 < fderiv ℝ G z₀ (α⁻¹ * Complex.I) := by
  obtain ⟨α₀, Λ, V, hα₀, hVopen, h0V, hΛ2V, hΛ0, hderivΛ, hgraph, hloc, hAα₀⟩ :=
    exists_implicitParameter_of_chartRep hS hz₀ hG hG0 hdG
  -- Small parameters: `ball 0 ε ⊆ V`, `ball (0,0) r ⊆ hloc`'s eventual set.
  obtain ⟨ε, hεpos, hballV⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds h0V)
  obtain ⟨r, hrpos, hballR⟩ := Metric.mem_nhds_iff.mp hloc
  let δ : ℝ := min (min r ε) 1
  have hδpos : 0 < δ := lt_min (lt_min hrpos hεpos) zero_lt_one
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  -- Rescaled chart coordinate `w' = α * (z - z₀)`, with `α = ε⁻¹ * α₀`.
  let wfun : ℂ → ℂ := fun z => α₀ * (z - z₀)
  let α : ℂ := (ε⁻¹ : ℂ) * α₀
  let f : ℝ → ℝ := fun x => ε⁻¹ * Λ (ε * x)
  have hα : α ≠ 0 := by
    refine mul_ne_zero ?_ hα₀
    exact_mod_cast (inv_ne_zero hεpos.ne')
  have hf0 : f 0 = 0 := by simp [f, hΛ0]
  -- `f` is `C²` on `Ioo (-1) 1` via `x ↦ ε x ∈ V`.
  have hlin2 : ContDiff ℝ 2 (fun x : ℝ => ε * x) :=
    contDiff_const.mul contDiff_id
  have hΛcomp2 : ContDiffOn ℝ 2 (fun x : ℝ => Λ (ε * x)) (Ioo (-1) 1) := by
    refine hΛ2V.comp hlin2.contDiffOn ?_
    intro x hx
    have hxabs : |x| < 1 := abs_lt.mpr hx
    have hxε : |ε * x| < ε := by
      rw [abs_mul, abs_of_pos hεpos]
      nlinarith
    exact hballV (by simpa [Metric.mem_ball, Real.dist_eq] using hxε)
  have hf2 : ContDiffOn ℝ 2 f (Ioo (-1) 1) := by
    have h := ContDiffOn.const_smul (ε⁻¹ : ℝ) hΛcomp2
    simpa [f, smul_eq_mul] using h
  -- `deriv f 0 = 0` by the chain rule.
  have hΛdiff : DifferentiableAt ℝ Λ 0 :=
    (hΛ2V.contDiffAt (hVopen.mem_nhds h0V)).differentiableAt (by norm_num)
  have hΛderiv0 : HasDerivAt Λ 0 0 := by
    have h := hΛdiff.hasDerivAt
    rwa [hderivΛ] at h
  have hlin_d : HasDerivAt (fun x : ℝ => ε * x) ε 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε
  have hcomp_d : HasDerivAt (fun x : ℝ => Λ (ε * x)) 0 0 := by
    have hΛ0' : HasDerivAt Λ 0 (ε * 0) := by simpa using hΛderiv0
    have h := hΛ0'.comp 0 hlin_d
    simpa [Function.comp_def] using h
  have hfderiv0 : HasDerivAt f 0 0 := by
    have h := hcomp_d.const_mul (ε⁻¹)
    simpa [f, mul_zero] using h
  have hderivf0 : deriv f 0 = 0 := hfderiv0.deriv
  -- Where the graph is read: `W = S ∩ wfun⁻¹ (ball 0 δ)`.
  let W : Set ℂ := S ∩ wfun ⁻¹' Metric.ball (0 : ℂ) δ
  have hwfun_cont : Continuous wfun :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hWopen : IsOpen W := hS.inter (Metric.isOpen_ball.preimage hwfun_cont)
  have hz₀W : z₀ ∈ W := by
    refine ⟨hz₀, ?_⟩
    change wfun z₀ ∈ Metric.ball (0 : ℂ) δ
    simp [wfun, Metric.mem_ball, hδpos]
  have hWsub : W ⊆ S := fun _ hz => hz.1
  have hαinv : α⁻¹ = (ε : ℂ) * α₀⁻¹ := by
    dsimp only [α]
    rw [mul_inv, inv_inv]
  have hderiv_pos : 0 < fderiv ℝ G z₀ (α⁻¹ * Complex.I) := by
    rw [hαinv]
    have harg : ((ε : ℂ) * α₀⁻¹) * Complex.I = α₀⁻¹ * ((ε : ℂ) * Complex.I) := by
      ring
    rw [harg, hAα₀ ((ε : ℂ) * Complex.I)]
    simp [Complex.mul_im, hεpos]
  -- Coordinate identities.
  have hw_eq : ∀ z : ℂ, z = z₀ + α₀⁻¹ * wfun z := by
    intro z
    dsimp only [wfun]
    rw [← mul_assoc, inv_mul_cancel₀ hα₀, one_mul]
    ring
  have hw' : ∀ z : ℂ, α * (z - z₀) = (ε⁻¹ : ℂ) * wfun z := by
    intro z
    dsimp only [α, wfun]
    ring
  have hre' : ∀ z : ℂ, (α * (z - z₀)).re = ε⁻¹ * (wfun z).re := by
    intro z
    rw [hw' z]
    simp [Complex.mul_re]
  have him' : ∀ z : ℂ, (α * (z - z₀)).im = ε⁻¹ * (wfun z).im := by
    intro z
    rw [hw' z]
    simp [Complex.mul_im]
  have hgraph_iff : ∀ z : ℂ,
      f ((α * (z - z₀)).re) = (α * (z - z₀)).im ↔
        Λ (wfun z).re = (wfun z).im := by
    intro z
    rw [hre' z, him' z]
    simp only [f]
    have hεne : ε ≠ 0 := hεpos.ne'
    have hxε : ε * (ε⁻¹ * (wfun z).re) = (wfun z).re := by
      rw [← mul_assoc, mul_inv_cancel₀ hεne, one_mul]
    constructor
    · intro h
      have h1 := mul_left_cancel₀ (inv_ne_zero hεne) h
      simpa [hxε] using h1
    · intro h
      rw [hxε]
      exact congrArg (fun t => ε⁻¹ * t) h
  -- Graph iff on `W`.
  refine ⟨α, W, f, hα, hWopen, hz₀W, hWsub, hf2, hf0, hderivf0, ?_, hderiv_pos⟩
  intro z hzW
  have hw_ball : wfun z ∈ Metric.ball (0 : ℂ) δ := hzW.2
  have hwnorm : ‖wfun z‖ < δ := by
    simpa [Metric.mem_ball, dist_zero_right] using hw_ball
  have hxabs : |(wfun z).re| < δ := (Complex.abs_re_le_norm _).trans_lt hwnorm
  have hlamabs : |(wfun z).im| < δ := (Complex.abs_im_le_norm _).trans_lt hwnorm
  have hz_eq : z = z₀ + α₀⁻¹ *
      (((wfun z).re : ℂ) + ((wfun z).im : ℂ) * Complex.I) := by
    have hw : wfun z = ((wfun z).re : ℂ) + ((wfun z).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    calc
      z = z₀ + α₀⁻¹ * wfun z := hw_eq z
      _ = z₀ + α₀⁻¹ * (((wfun z).re : ℂ) + ((wfun z).im : ℂ) * Complex.I) :=
        congrArg (fun t : ℂ => z₀ + α₀⁻¹ * t) hw
  -- `(λ, x)` lies in `hloc`'s neighbourhood.
  have hmemR : ((wfun z).im, (wfun z).re) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero]
    exact max_lt (hlamabs.trans_le hδr) (hxabs.trans_le hδr)
  have hloc_z : G (z₀ + α₀⁻¹ *
      (((wfun z).re : ℂ) + ((wfun z).im : ℂ) * Complex.I)) = 0 →
      (wfun z).im = Λ (wfun z).re := hballR hmemR
  have hxV : (wfun z).re ∈ V := by
    have hxε : |(wfun z).re| < ε := lt_of_lt_of_le hxabs hδε
    exact hballV (by simpa [Metric.mem_ball, Real.dist_eq] using hxε)
  constructor
  · intro hGz
    have hG' : G (z₀ + α₀⁻¹ *
        (((wfun z).re : ℂ) + ((wfun z).im : ℂ) * Complex.I)) = 0 := by
      rwa [← hz_eq]
    have hlameq : (wfun z).im = Λ (wfun z).re := hloc_z hG'
    exact (hgraph_iff z).mpr hlameq.symm
  · intro hf
    have hlameq : Λ (wfun z).re = (wfun z).im := (hgraph_iff z).mp hf
    have hGx := hgraph (wfun z).re hxV
    rw [hz_eq]
    simpa [hlameq] using hGx

/-! ## (c) Graph → `TangentBallAt` chart pullback -/

/-- **From a chart graph to tangent-ball data.** Suppose `e` is a holomorphic chart at `q`,
`U` is a set with `q ∈ frontier U`, and in `w = α * (e z - z₀)` coordinates a neighbourhood of
`q` is the upper graph `y = f x` with tangent-ball data `c', R, W'` from
`exists_planarTangentBall_of_c2_upperGraph`. Then `TangentBallAt U q` holds (with the original
chart `e` and the ball rotated back to `z`-coordinates).

This is the pullback bookkeeping: `V := e.source ∩ e ⁻¹' (z₀ + α⁻¹ • W)`; `closure (U ∩ V)` is
compact and inside `e.source`; `q ∈ frontier (U ∩ V)` because `q ∈ frontier U` and `V ∈ 𝓝 q`;
and `e '' (U ∩ V)` maps into the rotated complement ball. -/
theorem tangentBallAt_of_implicitGraph
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : Set X} {q : X} {e : OpenPartialHomeomorph X ℂ}
    (_he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (_hqsrc : q ∈ e.source)
    (hqfr : q ∈ frontier U)
    {α : ℂ} (hα : α ≠ 0) {f : ℝ → ℝ} (_hf0 : f 0 = 0)
    (_hquad : ∃ C δ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ioo (-δ) δ, |f x| ≤ C * x ^ 2)
    -- Planar tangent-ball data in rotated coordinates `w = α * (z - e q)`
    -- (`exists_planarTangentBall_of_upperGraph` / `..._of_c2_upperGraph` in
    -- `LocalBarrierDraft.lean`).
    (hplanar : ∃ (c' : ℂ) (R' : ℝ) (W' : Set ℂ),
      0 < R' ∧ ‖(0 : ℂ) - c'‖ = R' ∧ IsOpen W' ∧ (0 : ℂ) ∈ W' ∧
        ({w : ℂ | f w.re < w.im} ∩ W') ⊆ {w : ℂ | R' < ‖w - c'‖})
    (hV : ∃ V : Set X, IsOpen V ∧ q ∈ V ∧ V ⊆ e.source ∧
      IsCompact (closure V) ∧ closure V ⊆ e.source ∧
      (∀ z ∈ e '' (U ∩ V),
        f ((α * (z - e q)).re) < (α * (z - e q)).im)) :
    -- TODO: package `U`, `e`, `α`, the planar tangent ball, and the pullback as
    -- `TauCeti.RiemannSurface.TangentBallAt U q`.
    ∃ (c : ℂ) (R : ℝ) (V : Set X), 0 < R ∧ ‖e q - c‖ = R ∧ IsOpen V ∧ q ∈ V ∧
      IsCompact (closure (U ∩ V)) ∧ closure (U ∩ V) ⊆ e.source ∧
      q ∈ frontier (U ∩ V) ∧ e '' (U ∩ V) ⊆ {z : ℂ | R < ‖z - c‖} := by
  obtain ⟨c', R', W', hR'pos, hR'circle, hW'open, h0W', hW'cont⟩ := hplanar
  obtain ⟨V, hVopen, hqV, hVsub, hVcompact, hVclosuresub, hVgraph⟩ := hV
  have hαnorm : 0 < ‖α‖ := norm_pos_iff.mpr hα
  let W : Set ℂ := {z : ℂ | α * (z - e q) ∈ W'}
  have hWopen : IsOpen W :=
    hW'open.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have heqW : e q ∈ W := by
    change α * (e q - e q) ∈ W'
    simpa using h0W'
  let V' : Set X := V ∩ e ⁻¹' W
  have hV'open : IsOpen V' :=
    (e.continuousOn.mono hVsub).isOpen_inter_preimage hVopen hWopen
  have hqV' : q ∈ V' := ⟨hqV, heqW⟩
  let c : ℂ := e q + α⁻¹ * c'
  let R : ℝ := R' / ‖α‖
  have hRpos : 0 < R := div_pos hR'pos hαnorm
  have hc'norm : ‖c'‖ = R' := by
    simpa using hR'circle
  have hcircle : ‖e q - c‖ = R := by
    have hsub : e q - c = -(α⁻¹ * c') := by simp only [c]; ring
    rw [hsub, norm_neg, norm_mul, norm_inv, hc'norm]
    change ‖α‖⁻¹ * R' = R' / ‖α‖
    rw [div_eq_mul_inv, mul_comm]
  have hK : IsCompact (closure (U ∩ V')) := by
    refine hVcompact.of_isClosed_subset isClosed_closure ?_
    exact closure_mono (s := U ∩ V') (t := V) (fun x hx => hx.2.1)
  have hDsrc : closure (U ∩ V') ⊆ e.source := by
    refine (closure_mono ?_).trans hVclosuresub
    intro x hx
    exact hx.2.1
  have hqnotint : q ∉ interior (U ∩ V') := by
    intro hqint
    have hsub : U ∩ V' ⊆ U := fun _ hx => hx.1
    exact hqfr.2 (interior_mono hsub hqint)
  have hqcl : q ∈ closure (U ∩ V') := by
    rw [_root_.mem_closure_iff]
    intro O hO hqO
    have hO' : IsOpen (O ∩ V') := hO.inter hV'open
    have hqO' : q ∈ O ∩ V' := ⟨hqO, hqV'⟩
    obtain ⟨u, huO', huU⟩ := _root_.mem_closure_iff.mp hqfr.1 (O ∩ V') hO' hqO'
    exact ⟨u, huO'.1, ⟨huU, huO'.2⟩⟩
  have hfront : q ∈ frontier (U ∩ V') := ⟨hqcl, hqnotint⟩
  have hDcomp : e '' (U ∩ V') ⊆ {z : ℂ | R < ‖z - c‖} := by
    rintro z ⟨x, hx, rfl⟩
    have hxU : x ∈ U := hx.1
    have hxV' : x ∈ V' := hx.2
    have hxV : x ∈ V := hxV'.1
    have hxW : e x ∈ W := hxV'.2
    have hgraph : f ((α * (e x - e q)).re) < (α * (e x - e q)).im :=
      hVgraph (e x) ⟨x, ⟨hxU, hxV⟩, rfl⟩
    have hwW' : α * (e x - e q) ∈ W' := by
      simpa [W] using hxW
    have hwle := hW'cont ⟨hgraph, hwW'⟩
    have hdiff : α * (e x - e q) - c' = α * (e x - c) := by
      simp only [c]
      field_simp [hα]
      ring
    have hnorm : ‖α * (e x - e q) - c'‖ = ‖α‖ * ‖e x - c‖ := by
      rw [hdiff, norm_mul]
    have hR'lt : R' < ‖α‖ * ‖e x - c‖ := by simpa [hnorm] using hwle
    change R' / ‖α‖ < ‖e x - c‖
    rw [div_lt_iff₀ hαnorm]
    simpa [mul_comm] using hR'lt
  refine ⟨c, R, V', hRpos, hcircle, hV'open, hqV', hK, hDsrc, hfront, hDcomp⟩

end TauCeti
namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- **Composition of `exists_planarTangentBall_of_contDiffOn_upperGraph` and
`tangentBallAt_of_implicitGraph`.** Given a chart `e` at `q`, a nonzero `α`, a `C²` graph
function `f` on `Ioo (-1) 1` with `f 0 = 0`, `deriv f 0 = 0`, and a chart neighbourhood `V ∋ q`
whose `e`-image of `U ∩ V` is in the upper-graph region `f (Re w) < Im w` with
`w = α (e z - e q)`, this produces `TangentBallAt U q`. -/
theorem tangentBallAt_of_upperGraphData
    {U : Set X} {q : X} {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hqsrc : q ∈ e.source)
    (hqfr : q ∈ frontier U)
    {α : ℂ} (hα : α ≠ 0) {f : ℝ → ℝ}
    (hf2 : ContDiffOn ℝ 2 f (Ioo (-1) 1)) (hf0 : f 0 = 0) (hfd0 : deriv f 0 = 0)
    (hV : ∃ V : Set X, IsOpen V ∧ q ∈ V ∧ V ⊆ e.source ∧
      IsCompact (closure V) ∧ closure V ⊆ e.source ∧
      (∀ z ∈ e '' (U ∩ V),
        f ((α * (z - e q)).re) < (α * (z - e q)).im)) :
    TangentBallAt U q := by
  have hplanar := TauCeti.exists_planarTangentBall_of_contDiffOn_upperGraph hf2 hf0 hfd0
  have hquad := TauCeti.exists_quadratic_bound_of_contDiffOn_two hf2 hf0 hfd0
  obtain ⟨c, R, V, hR, hcirc, hVopen, hqV, hK, hDsrc, hfront, hDcomp⟩ :=
    TauCeti.tangentBallAt_of_implicitGraph he hqsrc hqfr hα hf0 hquad hplanar hV
  simp only [TangentBallAt]
  exact ⟨e, he, c, R, hR, hcirc, V, hVopen, hqV, hK, hDsrc, hfront, hDcomp, trivial⟩

end TauCeti.RiemannSurface
