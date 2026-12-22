/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Subharmonic
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Harmonic conjugates and holomorphic factors on Riemann surfaces

On a Riemann surface, a harmonic function is locally the real part of a holomorphic function:
in a coordinate chart this is the planar harmonic-conjugate theorem
(`InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_re_eq_of_isSimplyConnected`), transported
back to the surface. Equivalently, every harmonic function has local holomorphic factors of
modulus `exp (-u)`.

These local factors are the starting point for the Green-function construction of the
bordered-disc embedding: the Green function is harmonic off its pole, so it has local holomorphic
factors there; gluing them into a global proper map to the unit disc is the next step.

## Main declarations

* `TauCeti.RiemannSurface.HarmonicAt.exists_mdifferentiableOn_re_eq`: a harmonic function is
  locally the real part of a holomorphic function.
* `TauCeti.RiemannSurface.HarmonicAt.exists_mdifferentiableOn_exp_neg_re_eq`: a harmonic function
  has local holomorphic factors of modulus `exp (-u)`.
* `TauCeti.RiemannSurface.HarmonicAt.exists_mdifferentiableOn_exp_neg_const_mul_re_eq`: more
  generally, local holomorphic factors of modulus `exp (-c * u)` for any real `c`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {u : X → ℝ}

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A function harmonic at `x` is harmonic in the preferred chart on a coordinate ball around the
coordinate of `x`. -/
private theorem exists_ball_harmonicOnNhd_of_harmonicAt {x : X} (hf : HarmonicAt u x) :
    ∃ r > 0, Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∧
      InnerProductSpace.HarmonicOnNhd (u ∘ (chartAt ℂ x).symm)
        (Metric.ball (chartAt ℂ x x) r) := by
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hreal : InnerProductSpace.HarmonicAt (u ∘ c.symm) (c x) := (harmonicAt_def u x).1 hf
  have htarget : ∀ᶠ z in 𝓝 (c x), z ∈ c.target := c.open_target.mem_nhds (c.map_source hcx)
  obtain ⟨r, hr, hprop⟩ := Metric.eventually_nhds_iff.mp (htarget.and hreal.eventually)
  exact ⟨r, hr, fun z hz => (hprop (Metric.mem_ball.mp hz)).1,
    fun z hz => (hprop (Metric.mem_ball.mp hz)).2⟩

/-- **Local harmonic conjugates on a Riemann surface.** A function harmonic at `x` is the real
part of a holomorphic function on an open neighbourhood of `x`. -/
theorem HarmonicAt.exists_mdifferentiableOn_re_eq {x : X} (hu : HarmonicAt u x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ F : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧ EqOn (fun y => (F y).re) u V := by
  classical
  set c := chartAt ℂ x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hballtarget, hharm⟩ := exists_ball_harmonicOnNhd_of_harmonicAt hu
  obtain ⟨F0, hF0, hF0re⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  let V : Set X := c.symm '' Metric.ball (c x) r
  have hVopen : IsOpen V := c.isOpen_image_symm_of_subset_target Metric.isOpen_ball hballtarget
  have hxV : x ∈ V := ⟨c x, Metric.mem_ball_self hr, c.left_inv hcx⟩
  let F : X → ℂ := fun y => if y ∈ V then F0 (c y) else 0
  have hFval : ∀ y ∈ V, F y = F0 (c y) := fun y hy => by simp only [F, hy, ite_true]
  have hFmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V := by
    intro y hy
    have hcy_mem : c y ∈ Metric.ball (c x) r := by
      rcases hy with ⟨z, hz, hzy⟩
      rw [← hzy, c.right_inv (hballtarget hz)]
      exact hz
    have hF0md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F0 (c y) :=
      mdifferentiableAt_iff_differentiableAt.2 (hF0 _ hcy_mem).differentiableAt
    have hcmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c y :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ x) (by
        rcases hy with ⟨z, hz, hzy⟩
        rw [← hzy]
        exact c.map_target (hballtarget hz))
    have heq : F =ᶠ[𝓝 y] (F0 ∘ c) := by
      filter_upwards [hVopen.mem_nhds hy] with z hz
      exact hFval z hz
    exact ((hF0md.comp y hcmd).congr_of_eventuallyEq heq).mdifferentiableWithinAt
  have hFre : EqOn (fun y => (F y).re) u V := by
    intro y hy
    rcases hy with ⟨z, hz, hzy⟩
    have hcy_mem : c y ∈ Metric.ball (c x) r := by
      rw [← hzy, c.right_inv (hballtarget hz)]
      exact hz
    have hcy : c.symm (c y) = y := by
      rw [← hzy]
      exact congrArg c.symm (c.right_inv (hballtarget hz))
    have h := hF0re hcy_mem
    change (F0 (c y)).re = u (c.symm (c y)) at h
    rw [hcy] at h
    change (F y).re = u y
    rw [hFval y ⟨z, hz, hzy⟩]
    exact h
  exact ⟨V, hVopen, hxV, F, hFmd, hFre⟩

/-- **Local holomorphic factors of a harmonic function.** A function harmonic at `x` has, on an
open neighbourhood of `x`, a holomorphic factor of modulus `exp (-u)`. -/
theorem HarmonicAt.exists_mdifferentiableOn_exp_neg_re_eq {x : X} (hu : HarmonicAt u x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ EqOn (fun y => ‖f y‖) (fun y => Real.exp (-u y)) V := by
  obtain ⟨V, hVopen, hxV, F, hFmd, hFre⟩ := hu.exists_mdifferentiableOn_re_eq
  refine ⟨V, hVopen, hxV, fun y => Complex.exp (-F y), ?_, ?_⟩
  · intro y hy
    have hexp : Differentiable ℂ Complex.exp := Complex.differentiable_exp
    have hexp_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Complex.exp (-F y) :=
      mdifferentiableAt_iff_differentiableAt.2 hexp.differentiableAt
    have hneg : MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) (fun z => -F z) V y :=
      (hFmd y hy).neg
    have hexp_within : MDifferentiableWithinAt 𝓘(ℂ) 𝓘(ℂ) Complex.exp Set.univ (-F y) :=
      hexp_md.mdifferentiableWithinAt
    exact hexp_within.comp y hneg (subset_univ _)
  · intro y hy
    change ‖Complex.exp (-F y)‖ = Real.exp (-u y)
    have hfy : (F y).re = u y := hFre hy
    rw [Complex.norm_exp, Complex.neg_re, hfy]

/-- **Local holomorphic factors with a scalar normalization.** For any real `c`, a function
harmonic at `x` has, on an open neighbourhood of `x`, a holomorphic factor of modulus
`exp (-c * u)`. -/
theorem HarmonicAt.exists_mdifferentiableOn_exp_neg_const_mul_re_eq (c : ℝ) {x : X}
    (hu : HarmonicAt u x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ f : X → ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧
        EqOn (fun y => ‖f y‖) (fun y => Real.exp (-(c * u y))) V := by
  have hcu : HarmonicAt (c • u) x := hu.const_smul
  obtain ⟨V, hVopen, hxV, f, hFmd, hFre⟩ := hcu.exists_mdifferentiableOn_exp_neg_re_eq
  refine ⟨V, hVopen, hxV, f, hFmd, ?_⟩
  intro y hy
  have h := hFre hy
  simpa only [Pi.smul_apply, smul_eq_mul] using h

end TauCeti.RiemannSurface

end
