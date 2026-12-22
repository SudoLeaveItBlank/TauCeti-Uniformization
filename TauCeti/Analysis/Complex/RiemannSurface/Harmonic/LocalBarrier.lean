/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Harmonic.Barrier
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Barrier
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningChart
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullBoundary
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullInterior
public import TauCeti.Topology.FilledHullGlue

/-!
# Local barriers at regular boundary points of filled hulls

This file assembles local barriers for the interior of a regular filled hull
`L = relCompactFilledHull X {g ≤ 0}` from the smooth regular-boundary geometry.

## Main results

* `TauCeti.frontier_interior_relCompactFilledHull`: the frontier of the open stage equals the
  frontier of the closed filled hull.
* `TauCeti.isPlaneBarrier_exterior_ball`: the planar exterior-ball barrier.
* `TauCeti.exists_quadratic_bound_of_contDiff_two`: a local quadratic bound for a `C²` function
  with vanishing value and derivative at the origin.
* `TauCeti.exists_planarTangentBall_of_c2_upperGraph`: a complement-side tangent ball for an upper
  `C²` graph.
* `TauCeti.RiemannSurface.TangentBallAt` and
  `TauCeti.RiemannSurface.isLocalBarrierAt_of_tangentBallAt`: chart/tangent-ball data and the
  resulting local barrier.
* `TauCeti.RiemannSurface.isLocalBarrierAt_interior_relCompactFilledHull_of_tangentBalls`:
  conditional assembly from tangent-ball data at every frontier point.
-/

public section

noncomputable section
open Filter InnerProductSpace IsManifold Metric Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ## 1. Frontier of the interior of a regular filled hull -/

/-- **The frontier of the open stage equals the frontier of the closed filled hull.** This is
the bridge needed to feed `isLocalBarrierAt_interior_relCompactFilledHull` with the frontier
hypotheses of `FilledHullRegularity`/`BoundaryLoop`. -/
theorem frontier_interior_relCompactFilledHull {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X] {K : Set X} (hK : FilledHullRegularity K) :
    frontier (interior (relCompactFilledHull X K)) = frontier (relCompactFilledHull X K) := by
  set L := relCompactFilledHull X K
  have hKclosed : IsClosed K := by
    rw [← hK.closure_interior_eq]
    exact isClosed_closure
  have hLclosed : IsClosed L := isClosed_relCompactFilledHull hKclosed
  rw [isOpen_interior.frontier_eq, closure_interior_relCompactFilledHull hK,
    hLclosed.frontier_eq]

/-! ## 2. Planar barrier on the exterior of a round ball -/

/-- For `p` on the unit circle and `ζ` in the closed exterior of the unit disc, with `p ≠ ζ`,
`Re (p / ζ) < 1`. -/
private lemma re_div_lt_one {p ζ : ℂ} (hp : ‖p‖ = 1) (hζ : 1 ≤ ‖ζ‖) (hne : p ≠ ζ) :
    (p / ζ).re < 1 := by
  by_cases hlt : 1 < ‖ζ‖
  · have hnorm : ‖p / ζ‖ < 1 := by
      rw [norm_div, hp, one_div]
      exact inv_lt_one_of_one_lt₀ hlt
    exact (Complex.re_le_norm _).trans_lt hnorm
  · have hζeq : ‖ζ‖ = 1 := le_antisymm (not_lt.mp hlt) hζ
    rw [div_eq_mul_inv, Complex.inv_eq_conj hζeq]
    exact Complex.re_mul_conj_lt_one (le_of_eq hp) (le_of_eq hζeq) hne

/-- Restricting a planar barrier to a smaller domain keeps it a planar barrier. -/
theorem isPlaneBarrier_mono {D E : Set ℂ} {q : ℂ} {b : ℂ → ℝ} (hb : IsPlaneBarrier E q b)
    (hDE : D ⊆ E) : IsPlaneBarrier D q b where
  harmonic := hb.harmonic.mono hDE
  continuousOn := hb.continuousOn.mono (closure_mono hDE)
  eq_zero := hb.eq_zero
  pos := fun z hz hzne => hb.pos z (closure_mono hDE hz) hzne

/-- The closure of the exterior `{z | R < ‖z - c‖}` lies in the closed exterior
`{z | R ≤ ‖z - c‖}`. -/
private lemma closure_exterior_subset {c : ℂ} {R : ℝ} :
    closure {z : ℂ | R < ‖z - c‖} ⊆ {z : ℂ | R ≤ ‖z - c‖} := by
  refine closure_minimal (fun z hz => show R ≤ ‖z - c‖ from le_of_lt hz) ?_
  exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm

/-- **Planar barrier on the exterior of a ball.** For `R > 0` and `q` on the circle of radius `R`
around `c`, `z ↦ 1 - Re(((q - c)/R) / ((z - c)/R))` is a planar barrier at `q` on the exterior
`{z | R < ‖z - c‖}`.

The function is `1 - Re(a / (z - c))` with `a = (q - c) / R`; it is harmonic as the real part of
the holomorphic function `1 - a / (z - c)` (via `AnalyticAt.harmonicAt_re`), is continuous on the
closed exterior, vanishes at `q` (`(q - c)/R` cancels), and is positive on the closed exterior
except at `q` because `|a / ((z - c)/R)| = R / ‖z - c‖ ≤ 1` and equality of real part with `1`
forces `z = q`. -/
theorem isPlaneBarrier_exterior_ball {c q : ℂ} {R : ℝ} (hR : 0 < R) (hq : ‖q - c‖ = R) :
    IsPlaneBarrier {z : ℂ | R < ‖z - c‖} q
      (fun z => 1 - (((q - c) / R) / ((z - c) / R)).re) := by
  let p : ℂ := (q - c) / R
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hp : ‖p‖ = 1 := by
    dsimp only [p]
    rw [norm_div, hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_self hR.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzc : z - c ≠ 0 := by
      intro h
      have hz' : R < ‖z - c‖ := hz
      rw [h, norm_zero] at hz'
      linarith
    have hzden : (z - c) / R ≠ 0 := div_ne_zero hzc hRc
    have hanalytic : AnalyticAt ℂ (fun w : ℂ => ((q - c) / R) / ((w - c) / R)) z := by
      have hden : AnalyticAt ℂ (fun w : ℂ => (w - c) / R) z := by
        have h1 : AnalyticAt ℂ (fun w : ℂ => w - c) z :=
          (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) z).sub analyticAt_const
        have h2 : AnalyticAt ℂ (fun w : ℂ => (w - c) / (R : ℂ)) z :=
          h1.div_const (c := (R : ℂ))
        simpa using h2
      exact analyticAt_const.div hden hzden
    exact (InnerProductSpace.harmonicAt_const (1 : ℝ)).sub (AnalyticAt.harmonicAt_re hanalytic)
  · have hcont : ContinuousOn (fun z : ℂ => 1 - (((q - c) / R) / ((z - c) / R)).re)
        {z : ℂ | R ≤ ‖z - c‖} := by
      refine continuousOn_const.sub ?_
      refine Complex.continuous_re.comp_continuousOn ?_
      refine continuousOn_const.div ?_ ?_
      · exact ((((continuous_id : Continuous fun z : ℂ => z).sub continuous_const).div_const
          (R : ℂ))).continuousOn
      · intro z hz
        have hzc : z - c ≠ 0 := by
          intro h
          have hz' : R ≤ ‖z - c‖ := hz
          rw [h, norm_zero] at hz'
          linarith
        exact div_ne_zero hzc hRc
    exact hcont.mono (closure_exterior_subset (c := c) (R := R))
  · have hqden : (q - c) / R ≠ 0 := by
      refine div_ne_zero ?_ hRc
      intro h
      rw [h, norm_zero] at hq
      linarith
    have hpq : ((q - c) / R) / ((q - c) / R) = 1 := div_self hqden
    simp [hpq]
  · intro z hz hzne
    have hzle : R ≤ ‖z - c‖ := closure_exterior_subset hz
    let ζ : ℂ := (z - c) / R
    have hζ : 1 ≤ ‖ζ‖ := by
      dsimp only [ζ]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      rw [le_div_iff₀ hR]
      linarith
    have hne : p ≠ ζ := by
      intro h
      apply hzne
      have hqeq : c + (R : ℂ) * p = q := by
        dsimp only [p]
        field_simp [hRc]
        ring
      have hzeq : c + (R : ℂ) * ζ = z := by
        dsimp only [ζ]
        field_simp [hRc]
        ring
      rw [← hqeq, ← hzeq, h]
    have hlt : (p / ζ).re < 1 := re_div_lt_one hp hζ hne
    have hfun : (((q - c) / R) / ((z - c) / R)).re = (p / ζ).re := rfl
    rw [hfun]
    exact sub_pos.mpr hlt

/-! ## 3. Planar tangent-ball lemma for an upper `C²` graph -/

/-- **Complement-side tangent ball for an upper graph.** Let `f : ℝ → ℝ` satisfy `f 0 = 0` and
`|f x| ≤ C x²` near `0`. Then for the upper region `U = {z : ℂ | f z.re < z.im}` there is a
round ball tangent to the graph at `0` and lying on the complement side: with
`c = -R * I` and `V = ball 0 δ'`, every point of `U ∩ V` lies outside the ball, i.e.
`R < ‖z - c‖`.

Proof: write `z = x + i y`. The inequality `R < ‖z - c‖` is `x² + y² + 2 R y > 0`. On `U`,
`y > f x ≥ -C x²`; for `y ≥ 0` this is immediate (unless `x = y = 0`, excluded by `y > f 0 = 0`),
and for `y < 0` one has `|y| < C x²`, so
`x² + y² + 2Ry = x² + |y|² - 2R|y| ≥ x² - 2RC x² > 0` for `R < 1 / (2C)`. -/
theorem exists_planarTangentBall_of_upperGraph {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hquad : ∃ C δ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ioo (-δ) δ, |f x| ≤ C * x ^ 2) :
    ∃ (c : ℂ) (R : ℝ) (V : Set ℂ), 0 < R ∧ ‖(0 : ℂ) - c‖ = R ∧ IsOpen V ∧ (0 : ℂ) ∈ V ∧
      ({z : ℂ | f z.re < z.im} ∩ V) ⊆ {z : ℂ | R < ‖z - c‖} := by
  obtain ⟨C, δ, hC, hδ, hbound⟩ := hquad
  let R : ℝ := 1 / (4 * (C + 1))
  let δ' : ℝ := min δ 1
  have hR : 0 < R := by
    dsimp only [R]
    positivity
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have h2RC : 2 * R * C < 1 := by
    have hC1 : 0 < C + 1 := by linarith
    have hEq : 2 * R * C = C / (2 * (C + 1)) := by
      dsimp only [R]
      field_simp [hC1.ne']
      ring
    rw [hEq, div_lt_one (by positivity)]
    nlinarith
  refine ⟨-(R : ℂ) * Complex.I, R, Metric.ball (0 : ℂ) δ', hR, ?_,
    Metric.isOpen_ball, ?_, ?_⟩
  · have h0 : (0 : ℂ) - (-(R : ℂ) * Complex.I) = (R : ℂ) * Complex.I := by ring
    rw [h0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_I, mul_one]
  · exact Metric.mem_ball.mpr (by simpa using hδ')
  · rintro z ⟨hzU, hzV⟩
    have hzδ' : ‖z‖ < δ' := by simpa [Metric.mem_ball, dist_zero_right] using hzV
    set x : ℝ := z.re
    set y : ℝ := z.im
    have hxlt : |x| < δ := by
      have hxle : |x| ≤ ‖z‖ := Complex.abs_re_le_norm z
      exact hxle.trans_lt (hzδ'.trans_le (min_le_left δ 1))
    have hxδ : x ∈ Ioo (-δ) δ := by
      rw [mem_Ioo]
      exact abs_lt.mp hxlt
    have hboundx : |f x| ≤ C * x ^ 2 := hbound x hxδ
    have hf_ge : -(C * x ^ 2) ≤ f x := (abs_le.mp hboundx).1
    have hfx_lt : f x < y := by simpa [x, y] using hzU
    have hmain : 0 < x ^ 2 + y ^ 2 + 2 * R * y := by
      by_cases hy0 : 0 ≤ y
      · by_cases hx0 : x = 0
        · have hypos : 0 < y := by
            have hfy : f 0 < y := by simpa [hx0] using hfx_lt
            linarith [hfy, hf0]
          have hx2 : x ^ 2 = 0 := by simp [hx0]
          nlinarith [hypos, hx2]
        · have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
          nlinarith [sq_nonneg y, mul_nonneg hR.le hy0]
      · have hyneg : y < 0 := lt_of_not_ge hy0
        have hx0 : x ≠ 0 := by
          intro hx0
          have hfy : f 0 < y := by simpa [hx0] using hfx_lt
          linarith [hfy, hf0, hyneg]
        have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        have hyabs : |y| < C * x ^ 2 := by
          rw [abs_of_neg hyneg]
          linarith
        have h2 : y ^ 2 + 2 * R * y = |y| ^ 2 - 2 * R * |y| := by
          rw [← sq_abs y, abs_of_neg hyneg]
          ring
        have h3 : |y| ^ 2 - 2 * R * |y| ≥ -2 * R * |y| := by
          nlinarith [sq_nonneg |y|]
        have h4 : 2 * R * |y| < 2 * R * (C * x ^ 2) := by
          exact mul_lt_mul_of_pos_left hyabs (by positivity)
        have h5 : 2 * R * (C * x ^ 2) = (2 * R * C) * x ^ 2 := by ring
        have hx_ineq : (2 * R * C) * x ^ 2 < x ^ 2 := by
          have := mul_lt_mul_of_pos_right h2RC hx2pos
          simpa using this
        rw [show x ^ 2 + y ^ 2 + 2 * R * y = x ^ 2 + (y ^ 2 + 2 * R * y) by ring, h2]
        nlinarith [h3, h4, h5, hx_ineq]
    have hre : (z - (-(R : ℂ) * Complex.I)).re = x := by
      simp [x, Complex.mul_re]
    have him : (z - (-(R : ℂ) * Complex.I)).im = y + R := by
      simp [y, Complex.mul_im]
    have hsq : ‖z - (-(R : ℂ) * Complex.I)‖ ^ 2 = x ^ 2 + (y + R) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      ring
    have hR2 : R ^ 2 < ‖z - (-(R : ℂ) * Complex.I)‖ ^ 2 := by
      nlinarith
    have hlt : R < ‖z - (-(R : ℂ) * Complex.I)‖ := by
      have h := (sq_lt_sq (a := R) (b := ‖z - (-(R : ℂ) * Complex.I)‖)).mp hR2
      rwa [abs_of_pos hR, abs_of_nonneg (norm_nonneg _)] at h
    exact hlt

/-- **`C²` upper-graph tangent-ball lemma (exact `C²` form).** The geometric core is
`exists_planarTangentBall_of_upperGraph`; the only missing step here is the Taylor/mean-value
estimate deriving `|f x| ≤ C x²` near `0` from `ContDiff ℝ 2 f`, `f 0 = 0`, `deriv f 0 = 0`
(see `README.md`, step 4 of the bridge plan). -/
theorem exists_quadratic_bound_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hfd0 : deriv f 0 = 0) :
    ∃ C δ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ioo (-δ) δ, |f x| ≤ C * x ^ 2 := by
  -- `deriv f` is `C¹`, hence locally Lipschitz at `0`; at `0` its value is `0`.
  have hfd : ContDiff ℝ 1 (deriv f) := by simpa using hf.deriv'
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := (hfd.contDiffAt (x := 0)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp ht
  have hKnonneg : (0 : ℝ) ≤ K := K.coe_nonneg
  have h0t : (0 : ℝ) ∈ t := hδsub (Metric.mem_ball_self hδ)
  -- `K`-Lipschitz bound for `deriv f` on `Ioo (-δ) δ`.
  have hderiv_bound : ∀ c ∈ Ioo (-δ) δ, |deriv f c| ≤ (K : ℝ) * |c| := by
    intro c hc
    have hcball : c ∈ Metric.ball (0 : ℝ) δ := by
      have hcabs : |c| < δ := abs_lt.mpr hc
      simpa [Metric.mem_ball, Real.dist_eq] using hcabs
    have hct : c ∈ t := hδsub hcball
    have hdist := hK.dist_le_mul c hct 0 h0t
    have hdist' : ‖deriv f c‖ ≤ (K : ℝ) * |c| := by
      rw [hfd0, dist_zero_right] at hdist
      simpa [Real.dist_eq] using hdist
    simpa [Real.norm_eq_abs] using hdist'
  refine ⟨(K : ℝ) + 1, δ, by linarith, hδ, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0, hf0]
  · rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · -- `x < 0`: mean value theorem on `[x, 0]`.
      have hcont : ContinuousOn f (Icc x 0) := hdiff.continuous.continuousOn
      have hdiffOn : DifferentiableOn ℝ f (Ioo x 0) :=
        hdiff.differentiableOn.mono (fun _ _ => mem_univ _)
      obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope f hxneg hcont hdiffOn
      have hcδ : c ∈ Ioo (-δ) δ :=
        ⟨by linarith [hc.1, hx.1], by linarith [hc.2, hxneg]⟩
      have hbc := hderiv_bound c hcδ
      have hcabs : |c| ≤ |x| := by
        rw [abs_of_neg hc.2, abs_of_neg hxneg]
        linarith [hc.1]
      have hfx : f x = deriv f c * x := by
        have hden : (0 : ℝ) - x ≠ 0 := by linarith
        have hmul : f 0 - f x = deriv f c * (0 - x) := by
          rw [hder]
          field_simp [hden]
        rw [hf0] at hmul
        have := congrArg Neg.neg hmul
        simpa [neg_mul, mul_neg, neg_neg] using this
      calc
        |f x| = |deriv f c| * |x| := by rw [hfx, abs_mul]
        _ ≤ ((K : ℝ) * |c|) * |x| :=
          mul_le_mul_of_nonneg_right hbc (abs_nonneg x)
        _ ≤ ((K : ℝ) * |x|) * |x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
          exact mul_le_mul_of_nonneg_left hcabs hKnonneg
        _ = (K : ℝ) * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ ((K : ℝ) + 1) * x ^ 2 := by
          nlinarith [sq_nonneg x, hKnonneg]
    · -- `0 < x`: mean value theorem on `[0, x]`.
      have hcont : ContinuousOn f (Icc 0 x) := hdiff.continuous.continuousOn
      have hdiffOn : DifferentiableOn ℝ f (Ioo 0 x) :=
        hdiff.differentiableOn.mono (fun _ _ => mem_univ _)
      obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope f hxpos hcont hdiffOn
      have hcδ : c ∈ Ioo (-δ) δ :=
        ⟨by linarith [hc.1, hxpos], by linarith [hc.2, hx.2]⟩
      have hbc := hderiv_bound c hcδ
      have hcabs : |c| ≤ |x| := by
        rw [abs_of_pos hc.1, abs_of_pos hxpos]
        exact le_of_lt hc.2
      have hfx : f x = deriv f c * x := by
        have hden : x - 0 ≠ 0 := by linarith
        have hmul : f x - f 0 = deriv f c * (x - 0) := by
          rw [hder]
          field_simp [hden]
        simpa [hf0] using hmul
      calc
        |f x| = |deriv f c| * |x| := by rw [hfx, abs_mul]
        _ ≤ ((K : ℝ) * |c|) * |x| :=
          mul_le_mul_of_nonneg_right hbc (abs_nonneg x)
        _ ≤ ((K : ℝ) * |x|) * |x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
          exact mul_le_mul_of_nonneg_left hcabs hKnonneg
        _ = (K : ℝ) * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ ((K : ℝ) + 1) * x ^ 2 := by
          nlinarith [sq_nonneg x, hKnonneg]

theorem exists_planarTangentBall_of_c2_upperGraph {f : ℝ → ℝ} (_hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (_hfd0 : deriv f 0 = 0) :
    ∃ (c : ℂ) (R : ℝ) (V : Set ℂ), 0 < R ∧ ‖(0 : ℂ) - c‖ = R ∧ IsOpen V ∧ (0 : ℂ) ∈ V ∧
      ({z : ℂ | f z.re < z.im} ∩ V) ⊆ {z : ℂ | R < ‖z - c‖} := by
  have hquad : ∃ C δ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ioo (-δ) δ, |f x| ≤ C * x ^ 2 :=
    exists_quadratic_bound_of_contDiff_two _hf hf0 _hfd0
  exact exists_planarTangentBall_of_upperGraph hf0 hquad

/-- **`ContDiffOn` quadratic bound.** If `f` is `C²` on `Ioo (-1) 1`, `f 0 = 0`, and
`deriv f 0 = 0`, then `|f x| ≤ C x²` for `x` near `0`. This is the local version needed for the
chart graph produced by `exists_implicitGraph_of_chartRep`, whose smoothness is only
`ContDiffOn ℝ 2 f (Ioo (-1) 1)` (not global `ContDiff ℝ 2 f`). -/
theorem exists_quadratic_bound_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo (-1) 1)) (hf0 : f 0 = 0) (hfd0 : deriv f 0 = 0) :
    ∃ C δ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ Ioo (-δ) δ, |f x| ≤ C * x ^ 2 := by
  have hfat : ContDiffAt ℝ 2 f 0 :=
    hf.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hderivAt : ContDiffAt ℝ 1 (deriv f) 0 :=
    hfat.derivWithin (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := hderivAt.exists_lipschitzOnWith
  obtain ⟨r, hrpos, hballt⟩ := Metric.mem_nhds_iff.mp ht
  have hKnonneg : (0 : ℝ) ≤ K := K.coe_nonneg
  let δ : ℝ := min r 1
  have hδpos : 0 < δ := lt_min hrpos zero_lt_one
  have hδr : δ ≤ r := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδt : Ioo (-δ) δ ⊆ t := by
    intro c hc
    apply hballt
    rw [Metric.mem_ball, Real.dist_eq]
    have hcabs : |c| < δ := abs_lt.mpr hc
    rw [show c - 0 = c by ring]
    exact hcabs.trans_le hδr
  have h0t : (0 : ℝ) ∈ t := hδt ⟨by linarith, hδpos⟩
  have hderiv_bound : ∀ c ∈ Ioo (-δ) δ, |deriv f c| ≤ (K : ℝ) * |c| := by
    intro c hc
    have hdist := hK.dist_le_mul c (hδt hc) 0 h0t
    have hdist' : ‖deriv f c‖ ≤ (K : ℝ) * |c| := by
      rw [hfd0, dist_zero_right] at hdist
      simpa [Real.dist_eq] using hdist
    simpa [Real.norm_eq_abs] using hdist'
  refine ⟨(K : ℝ) + 1, δ, by linarith, hδpos, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0, hf0]
  · rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · have hcont : ContinuousOn f (Icc x 0) :=
        hf.continuousOn.mono (by
          intro y hy
          exact ⟨by linarith [hy.1, hx.1, hδ1], by linarith [hy.2]⟩)
      have hdiffOn : DifferentiableOn ℝ f (Ioo x 0) :=
        (hf.differentiableOn (by norm_num)).mono (by
          intro y hy
          exact ⟨by linarith [hy.1, hx.1, hδ1], by linarith [hy.2]⟩)
      obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope f hxneg hcont hdiffOn
      have hcδ : c ∈ Ioo (-δ) δ :=
        ⟨by linarith [hc.1, hx.1], by linarith [hc.2, hxneg]⟩
      have hbc := hderiv_bound c hcδ
      have hcabs : |c| ≤ |x| := by
        rw [abs_of_neg hc.2, abs_of_neg hxneg]
        linarith [hc.1]
      have hfx : f x = deriv f c * x := by
        have hden : (0 : ℝ) - x ≠ 0 := by linarith
        have hmul : f 0 - f x = deriv f c * (0 - x) := by
          rw [hder]
          field_simp [hden]
        rw [hf0] at hmul
        have := congrArg Neg.neg hmul
        simpa [neg_mul, mul_neg, neg_neg] using this
      calc
        |f x| = |deriv f c| * |x| := by rw [hfx, abs_mul]
        _ ≤ ((K : ℝ) * |c|) * |x| :=
          mul_le_mul_of_nonneg_right hbc (abs_nonneg x)
        _ ≤ ((K : ℝ) * |x|) * |x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
          exact mul_le_mul_of_nonneg_left hcabs hKnonneg
        _ = (K : ℝ) * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ ((K : ℝ) + 1) * x ^ 2 := by nlinarith [sq_nonneg x, hKnonneg]
    · have hcont : ContinuousOn f (Icc 0 x) :=
        hf.continuousOn.mono (by
          intro y hy
          exact ⟨by linarith [hy.1], by linarith [hy.2, hx.2, hδ1]⟩)
      have hdiffOn : DifferentiableOn ℝ f (Ioo 0 x) :=
        (hf.differentiableOn (by norm_num)).mono (by
          intro y hy
          exact ⟨by linarith [hy.1], by linarith [hy.2, hx.2, hδ1]⟩)
      obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope f hxpos hcont hdiffOn
      have hcδ : c ∈ Ioo (-δ) δ :=
        ⟨by linarith [hc.1, hxpos], by linarith [hc.2, hx.2]⟩
      have hbc := hderiv_bound c hcδ
      have hcabs : |c| ≤ |x| := by
        rw [abs_of_pos hc.1, abs_of_pos hxpos]
        exact le_of_lt hc.2
      have hfx : f x = deriv f c * x := by
        have hden : x - 0 ≠ 0 := by linarith
        have hmul : f x - f 0 = deriv f c * (x - 0) := by
          rw [hder]
          field_simp [hden]
        simpa [hf0] using hmul
      calc
        |f x| = |deriv f c| * |x| := by rw [hfx, abs_mul]
        _ ≤ ((K : ℝ) * |c|) * |x| :=
          mul_le_mul_of_nonneg_right hbc (abs_nonneg x)
        _ ≤ ((K : ℝ) * |x|) * |x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
          exact mul_le_mul_of_nonneg_left hcabs hKnonneg
        _ = (K : ℝ) * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ ((K : ℝ) + 1) * x ^ 2 := by nlinarith [sq_nonneg x, hKnonneg]

/-- **`ContDiffOn` upper-graph tangent-ball lemma (the `hplanar` interface).** Local version of
`exists_planarTangentBall_of_c2_upperGraph` for a graph that is only `C²` on `Ioo (-1) 1`. -/
theorem exists_planarTangentBall_of_contDiffOn_upperGraph {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo (-1) 1)) (hf0 : f 0 = 0) (hfd0 : deriv f 0 = 0) :
    ∃ (c : ℂ) (R : ℝ) (V : Set ℂ), 0 < R ∧ ‖(0 : ℂ) - c‖ = R ∧ IsOpen V ∧ (0 : ℂ) ∈ V ∧
      ({z : ℂ | f z.re < z.im} ∩ V) ⊆ {z : ℂ | R < ‖z - c‖} := by
  obtain ⟨C, δ, hC, hδ, hbound⟩ :=
    exists_quadratic_bound_of_contDiffOn_two hf hf0 hfd0
  exact exists_planarTangentBall_of_upperGraph hf0 ⟨C, δ, hC, hδ, hbound⟩

/-! ## 4. Manifold tangent-ball data and assembly -/

end TauCeti

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- There is a holomorphic chart at `q` and a round ball tangent to the boundary of `U` at `q`,
lying in the complement of `U`, with `e '' (U ∩ V)` inside the exterior of the ball. -/
@[expose]
def TangentBallAt (U : Set X) (q : X) : Prop :=
  ∃ (e : OpenPartialHomeomorph X ℂ) (_ : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (c : ℂ) (R : ℝ) (_ : 0 < R) (_ : ‖e q - c‖ = R)
    (V : Set X) (_ : IsOpen V) (_ : q ∈ V) (_ : IsCompact (closure (U ∩ V)))
    (_ : closure (U ∩ V) ⊆ e.source) (_ : q ∈ frontier (U ∩ V))
    (_ : e '' (U ∩ V) ⊆ {z : ℂ | R < ‖z - c‖}), True

/-- From tangent-ball data and the planar exterior-ball barrier, produce `IsLocalBarrierAt`. -/
theorem isLocalBarrierAt_of_tangentBallAt {U : Set X} {q : X} (h : TangentBallAt U q) :
    ∃ b : X → ℝ, IsLocalBarrierAt U q b := by
  obtain ⟨e, he, c, R, hR, hq_circle, V, hVopen, hqV, hK, hDsrc, hfront, hDcomp, _⟩ := h
  let b0 : ℂ → ℝ :=
    fun z => 1 - (((e q - c) / R) / ((z - c) / R)).re
  have hb0 : IsPlaneBarrier (e '' (U ∩ V)) (e q) b0 :=
    isPlaneBarrier_mono (isPlaneBarrier_exterior_ball hR hq_circle) hDcomp
  refine ⟨fun x => b0 (e x), V, hVopen.mem_nhds hqV, ?_⟩
  exact isBarrierAt_chart_of_planar_barrier_of_closure_subset
    he hK hDsrc hfront hb0

/-- Conditional assembly: if every frontier point of the open filled hull has tangent-ball data,
then every frontier point admits a local barrier. -/
theorem isLocalBarrierAt_interior_relCompactFilledHull_of_tangentBalls [T2Space X] {g : X → ℝ}
    (hball : ∀ q ∈ frontier (interior (relCompactFilledHull X {x | g x ≤ 0})),
      TangentBallAt (interior (relCompactFilledHull X {x | g x ≤ 0})) q) :
    ∀ q ∈ frontier (interior (relCompactFilledHull X {x | g x ≤ 0})),
      ∃ b : X → ℝ, IsLocalBarrierAt (interior (relCompactFilledHull X {x | g x ≤ 0})) q b :=
  fun q hq => isLocalBarrierAt_of_tangentBallAt (hball q hq)

end TauCeti.RiemannSurface

end

end
