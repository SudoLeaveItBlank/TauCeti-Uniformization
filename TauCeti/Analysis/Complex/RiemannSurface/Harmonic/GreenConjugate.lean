/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimit
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Conjugate
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.LogPole
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Local holomorphic factors of the Green function

The Green function of `U` with pole `e.symm c` is normalized with a `(2π)⁻¹ log` singularity.
Consequently `exp (-2π * G)` has a simple zero at the pole. This file specializes the local
holomorphic-factor theorem for harmonic functions to the Green function, providing the local
factors used in the bordered-disc embedding construction.

## Main declarations

* `TauCeti.RiemannSurface.exists_local_holomorphic_factor_at_log_pole`: a harmonic function
  with the logarithmic pole `-(2π)⁻¹ log ‖e x - c‖` has a local holomorphic factor of modulus
  `exp (-2π G)` on a neighborhood of the pole, with a zero at the pole.
* `TauCeti.RiemannSurface.greenFunction_exists_local_holomorphic_factor`: near every point of
  `U \ {e.symm c}`, the Green function has a local holomorphic factor of modulus
  `exp (-2π * greenFunction ...)`.
* `TauCeti.RiemannSurface.greenFunction_exists_holomorphic_factor_at_pole`: the local factor
  extends across the pole with a zero there.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

/-- **A holomorphic factor at a logarithmic pole.** Let `G` be harmonic on a coordinate ball
`coordBall e c R` minus the pole `e.symm c`, and suppose that `G + (2π)⁻¹ log ‖e x - c‖` is
bounded near the pole. Then there is an open neighborhood `V` of the pole and holomorphic
functions `f` and `g` on `V` such that `f = (e - c) * g` with `g (e.symm c) ≠ 0`, `f (e.symm c) = 0`
and `‖f x‖ = exp (-2π G x)` on `V` away from the pole. In particular `f` has a simple zero at the
pole. -/
theorem exists_local_holomorphic_factor_at_log_pole {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hball : Metric.closedBall c R ⊆ e.target) {G : X → ℝ}
    (hG : HarmonicOnNhd G (coordBall e c R \ {e.symm c}))
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
      fun x => |G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|) :
    ∃ V : Set X, IsOpen V ∧ e.symm c ∈ V ∧ V ⊆ coordBall e c R ∧ ∃ f g : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V ∧
        g (e.symm c) ≠ 0 ∧ f (e.symm c) = 0 ∧
        EqOn f (fun y => (e y - c) * g y) V ∧
        EqOn (fun y => ‖f y‖) (fun y => Real.exp (-(2 * Real.pi * G y)))
          (V \ {e.symm c}) := by
  classical
  set p := e.symm c
  have hp_mem : p ∈ coordBall e c R := by
    refine ⟨c, Metric.mem_ball_self hR, rfl⟩
  have hUe : coordBall e c R ⊆ e.source := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_target (hball (Metric.ball_subset_closedBall hz))
  have hp_src : p ∈ e.source := e.map_target (hball (Metric.mem_closedBall_self hR.le))
  have hRclosed : c ∈ Metric.closedBall c R := Metric.mem_closedBall_self hR.le
  have hep : e p = c := e.right_inv (hball hRclosed)
  -- Scaling `G` by `2π` turns the pole into the coefficient `-1` of the logarithmic term.
  let G' : X → ℝ := (2 * Real.pi) • G
  have hG' : HarmonicOnNhd G' (coordBall e c R \ {p}) := hG.const_smul
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hb' : IsBoundedUnder (· ≤ ·) (𝓝[≠] p)
      fun x => |G' x + Real.log ‖e x - e p‖| := by
    obtain ⟨M, hM⟩ := hb.eventually_le
    refine isBoundedUnder_of_eventually_le (a := 2 * Real.pi * max M 0) ?_
    filter_upwards [hM] with x hx
    have hrewrite : G' x + Real.log ‖e x - e p‖ =
        2 * Real.pi * (G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖) := by
      rw [hep]
      simp only [G', Pi.smul_apply, smul_eq_mul]
      field_simp [Real.pi_ne_zero]
    rw [hrewrite, abs_mul, abs_of_pos hpi_pos]
    refine mul_le_mul_of_nonneg_left ?_ hpi_pos.le
    exact hx.trans (le_max_left _ _)
  obtain ⟨H, hHharm, hHeq⟩ :=
    exists_harmonicOnNhd_eqOn_add_log_norm_sub he (isOpen_coordBall hball) hp_mem hUe hG' hb'
  have hHharmAt : HarmonicAt H p := (harmonicOnNhd_def H (coordBall e c R)).1 hHharm p hp_mem
  obtain ⟨V₀, hV₀open, hpV₀, F, hFmd, hFre⟩ :=
    hHharmAt.exists_mdifferentiableOn_re_eq
  -- Shrink the neighbourhood to lie in the chart and in the coordinate ball.
  let V : Set X := V₀ ∩ e.source ∩ coordBall e c R
  have hVopen : IsOpen V := (hV₀open.inter e.open_source).inter (isOpen_coordBall hball)
  have hpV : p ∈ V := ⟨⟨hpV₀, hp_src⟩, hp_mem⟩
  have hVsub : V ⊆ e.source := fun _ hy => hy.1.2
  have hVball : V ⊆ coordBall e c R := fun _ hy => hy.2
  have hFmd' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V :=
    hFmd.mono fun _ hy => hy.1.1
  have hFre' : EqOn (fun y => (F y).re) H V := fun _ hy => hFre hy.1.1
  -- The candidate factor `(e y - c) exp (-F y)` has a zero at the pole, and the unit factor
  -- `exp (-F y)` is holomorphic and nonzero there.
  let g : X → ℂ := fun y => Complex.exp (-F y)
  let f : X → ℂ := fun y => (e y - c) * g y
  have he_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e V :=
    (mdifferentiable_of_mem_maximalAtlas he).1.mono hVsub
  have hsub_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => e y - c) V :=
    he_md.sub mdifferentiableOn_const
  have hexp_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V := by
    intro y hy
    have hneg : MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) (fun z => -F z) V y :=
      (hFmd' y hy).neg
    have hexp_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Complex.exp (-F y) :=
      mdifferentiableAt_iff_differentiableAt.2 Complex.differentiable_exp.differentiableAt
    have hexp_within : MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) Complex.exp Set.univ (-F y) :=
      hexp_md.mdifferentiableWithinAt
    exact (hexp_within.comp y hneg (fun _ _ => Set.mem_univ _))
  have hfmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V := hsub_md.mul hexp_md
  refine ⟨V, hVopen, hpV, hVball, f, g, hfmd, hexp_md, ?_, ?_, ?_, ?_⟩
  · simp [g]
  · simp only [f, g, hep, sub_self, zero_mul]
  · intro y _
    simp [f, g]
  · intro y hy
    obtain ⟨hyV, hyp⟩ := hy
    have hy_src : y ∈ e.source := hVsub hyV
    have hy_ne : e y ≠ c := by
      intro h
      apply hyp
      calc y = e.symm (e y) := (e.left_inv hy_src).symm
        _ = e.symm c := by rw [h]
        _ = p := rfl
    have hHval : H y = 2 * Real.pi * G y + Real.log ‖e y - c‖ := by
      have hyU : y ∈ coordBall e c R \ {p} := ⟨hVball hyV, hyp⟩
      have h := hHeq hyU
      rw [hep] at h
      simpa [G', Pi.smul_apply, smul_eq_mul] using h
    have hnormpos : 0 < ‖e y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy_ne)
    change ‖(e y - c) * g y‖ = Real.exp (-(2 * Real.pi * G y))
    rw [norm_mul, Complex.norm_exp]
    have hre : (-F y).re = -H y := by
      have hFy_re : (F y).re = H y := hFre' hyV
      rw [Complex.neg_re, hFy_re]
    rw [hre, ← Real.exp_log hnormpos, ← Real.exp_add]
    congr 1
    rw [hHval]
    ring

/-- Near every point of `U \ {e.symm c}`, the Green function has a local holomorphic factor of
modulus `exp (-2π * G)`. -/
theorem greenFunction_exists_local_holomorphic_factor {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) {x : X} (hx : x ∈ U) (hxne : x ≠ e.symm c) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U \ {e.symm c} ∧ ∃ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧
        EqOn (fun y => ‖f y‖)
          (fun y => Real.exp (-(2 * Real.pi * greenFunction hU hUpre he hρ hρR hball hcoord
            hKcomp hfront hne y))) V := by
  have hharm : HarmonicOnNhd (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
      (U \ {e.symm c}) :=
    greenFunction_harmonicOnNhd hU hUpre he hρ hρR hball hcoord hKcomp hfront hne
  have hx' : x ∈ U \ {e.symm c} := ⟨hx, by simpa using hxne⟩
  have hharmAt : HarmonicAt (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne) x :=
    (harmonicOnNhd_def _ _).1 hharm x hx'
  obtain ⟨V, hVopen, hxV, f, hFmd, hFnorm⟩ :=
    HarmonicAt.exists_mdifferentiableOn_exp_neg_const_mul_re_eq (2 * Real.pi) hharmAt
  refine ⟨V ∩ (U \ {e.symm c}), hVopen.inter (hU.sdiff isClosed_singleton), ⟨hxV, hx'⟩,
    inter_subset_right, f, hFmd.mono inter_subset_left, ?_⟩
  intro y hy
  exact hFnorm hy.1

/-- **A holomorphic factor of the Green function at its pole.** Near the pole `e.symm c`, the
Green function has a local holomorphic factor of modulus `exp (-2π G)` that extends across the
pole with a zero there. -/
theorem greenFunction_exists_holomorphic_factor_at_pole {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    ∃ V : Set X, IsOpen V ∧ e.symm c ∈ V ∧ V ⊆ U ∧ ∃ f g : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g V ∧
        g (e.symm c) ≠ 0 ∧ f (e.symm c) = 0 ∧
        EqOn f (fun y => (e y - c) * g y) V ∧
        EqOn (fun y => ‖f y‖)
          (fun y => Real.exp (-(2 * Real.pi * greenFunction hU hUpre he hρ hρR hball hcoord
            hKcomp hfront hne y))) (V \ {e.symm c}) := by
  have hR : 0 < R := hρ.trans hρR
  have hcoordBall : coordBall e c R ⊆ U := by
    rintro y ⟨z, hz, rfl⟩
    exact hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hG' : HarmonicOnNhd (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
      (coordBall e c R \ {e.symm c}) := by
    refine (greenFunction_harmonicOnNhd hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).mono ?_
    intro y hy
    exact ⟨hcoordBall hy.1, hy.2⟩
  obtain ⟨V, hVopen, hpV, hVball, f, g, hfmd, hgmd, hgp, hfp, hfeq, hfnorm⟩ :=
    exists_local_holomorphic_factor_at_log_pole (G := greenFunction hU hUpre he hρ hρR hball
      hcoord hKcomp hfront hne) he hR hball
      hG'
      (greenFunction_log_bounded hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
  refine ⟨V, hVopen, hpV, ?_, f, g, hfmd, hgmd, hgp, hfp, hfeq, hfnorm⟩
  intro y hy
  rcases hVball hy with ⟨z, hz, rfl⟩
  exact hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩

end TauCeti.RiemannSurface

end
