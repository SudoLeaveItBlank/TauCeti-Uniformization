/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Harmonic.Pullback
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# The comparison characterization of subharmonic functions

`TauCeti.SubharmonicOn` is defined by the local sub-mean-value inequality on balls. This file
records the equivalent comparison characterization for continuous functions on an open subset of
`ℂ`: a continuous function `u` is subharmonic on `U` exactly when, for every closed ball
`closedBall x r ⊆ U` and every harmonic function `h` on `ball x r` continuous on `closedBall x r`,
the inequality `u ≤ h` on the boundary circle `sphere x r` forces `u ≤ h` on the whole closed
ball. The forward direction is `TauCeti.SubharmonicOn.le_of_le_sphere`; the converse is proved by
comparing `u` with the Dirichlet solution on balls, which gives the sphere sub-mean-value
inequality, and integrating the sphere averages in polar coordinates.

The comparison characterization makes the invariance of subharmonicity under a holomorphic change
of variables transparent: a biholomorphism maps balls to bounded open sets and boundary circles to
their frontiers, and harmonic majorants pull back along the inverse map.

## Main declarations

* `TauCeti.subharmonicOn_iff_forall_le_sphere`: the comparison characterization of subharmonic
  functions on an open subset of `ℂ`.
* `TauCeti.SubharmonicOn.comp_localBiholomorph`: subharmonicity is preserved by composition with
  a holomorphic map that has a holomorphic local inverse.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.8.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter Topology

open scoped Real

namespace TauCeti

/-! ### Auxiliary integral estimates -/

/-- The translate `y ↦ u (y + x)` of a function continuous on `closedBall x r` is continuous on
`closedBall 0 r`. -/
private theorem continuousOn_comp_add {u : ℂ → ℝ} {x : ℂ} {r : ℝ}
    (hcont : ContinuousOn u (closedBall x r)) :
    ContinuousOn (fun y : ℂ => u (y + x)) (closedBall (0 : ℂ) r) := by
  refine hcont.comp (continuous_add_const x).continuousOn fun y hy => ?_
  rw [mem_closedBall] at hy ⊢
  simpa only [dist_eq_norm, add_sub_cancel_right, sub_zero] using hy

/-- **Integration over a ball in polar coordinates.** For a continuous function on the closed disc
`closedBall x r`, the integral over the open ball is the integral over the radii `s ∈ (0, r)` of
the sphere integrals against the radial Jacobian `s`. -/
private theorem integral_ball_eq_integral_Ioo_toSphere {u : ℂ → ℝ} {x : ℂ} {r : ℝ}
    (hcont : ContinuousOn u (closedBall x r)) :
    ∫ y in ball x r, u y ∂(volume : Measure ℂ) =
      ∫ s in Ioo (0 : ℝ) r, s • ∫ θ : sphere (0 : ℂ) 1,
        u (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere := by
  have hcont0 := continuousOn_comp_add hcont
  have hint0 : IntegrableOn (fun y : ℂ => u (y + x)) (ball (0 : ℂ) r) (volume : Measure ℂ) :=
    (hcont0.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set ball_subset_closedBall
  rw [setIntegral_ball_eq_setIntegral_ball_zero_add u x r]
  have h := setIntegral_ball_zero_eq_integral_Ioo (μ := (volume : Measure ℂ)) (R := r)
    (f := fun y : ℂ => u (y + x)) hint0
  rw [Complex.finrank_real_complex] at h
  have hpow : (2 : ℕ) - 1 = 1 := rfl
  simpa only [hpow, pow_one, add_comm] using h

/-- Multiplying a sphere sub-mean-value inequality by the surface measure of the unit sphere. -/
private theorem mul_toSphere_le_integral_of_le_average {u : ℂ → ℝ} {x : ℂ} {s : ℝ}
    (h : u x ≤ ⨍ θ : sphere (0 : ℂ) 1,
      u (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere) :
    (volume : Measure ℂ).toSphere.real univ * u x ≤
      ∫ θ : sphere (0 : ℂ) 1, u (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere := by
  have hν : 0 < (volume : Measure ℂ).toSphere.real univ :=
    (volume : Measure ℂ).toSphere_real_univ_pos
  rw [average_eq] at h
  have h' := mul_le_mul_of_nonneg_left h hν.le
  rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul] at h'

/-- **Radial lower bound.** If `u` satisfies the sphere sub-mean-value inequality on every sphere
of radius `0 < s < r`, then the weighted integral of the sphere averages over `(0, r)` dominates
the measure of the ball times `u x`. -/
private theorem integral_Ioo_sphere_ge {u : ℂ → ℝ} {x : ℂ} {r : ℝ}
    (hcont : ContinuousOn u (closedBall x r))
    (hsphere : ∀ s, 0 < s → s < r →
      u x ≤ ⨍ θ : sphere (0 : ℂ) 1, u (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere) :
    (volume : Measure ℂ).real (ball x r) * u x ≤
      ∫ s in Ioo (0 : ℝ) r, s • ∫ θ : sphere (0 : ℂ) 1,
        u (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere := by
  set μ : Measure ℂ := volume
  set ν : ℝ := μ.toSphere.real univ
  -- The sphere average inequality, multiplied by the positive surface measure.
  have hlow : ∀ s ∈ Ioo (0 : ℝ) r,
      ν * u x ≤ ∫ θ : sphere (0 : ℂ) 1, u (x + s • (θ : ℂ)) ∂μ.toSphere := by
    intro s hs
    simpa only [μ, ν] using mul_toSphere_le_integral_of_le_average (hsphere s hs.1 hs.2)
  -- Integrability of the radial integrands over `(0, r)`.
  have hrad_cont : ContinuousOn (fun s : ℝ => ∫ θ : sphere (0 : ℂ) 1,
      u (x + s • (θ : ℂ)) ∂μ.toSphere) (Icc 0 r) :=
    by simpa only [add_comm] using ((continuousOn_comp_add hcont).integral_toSphere_smul
      (μ := volume))
  have hFint : IntegrableOn (fun s : ℝ => s • ∫ θ : sphere (0 : ℂ) 1,
      u (x + s • (θ : ℂ)) ∂μ.toSphere) (Ioo 0 r) := by
    have hc : ContinuousOn (fun s : ℝ => s • ∫ θ : sphere (0 : ℂ) 1,
        u (x + s • (θ : ℂ)) ∂μ.toSphere) (Icc 0 r) :=
      continuousOn_id.smul hrad_cont
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hGint : IntegrableOn (fun s : ℝ => ν * u x * s) (Ioo 0 r) := by
    have hc : ContinuousOn (fun s : ℝ => ν * u x * s) (Icc 0 r) :=
      (continuous_const.mul continuous_id).continuousOn
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  -- Compare the radial integrands.
  have hmono : ∫ s in Ioo (0 : ℝ) r, ν * u x * s ≤
      ∫ s in Ioo (0 : ℝ) r, s • ∫ θ : sphere (0 : ℂ) 1,
        u (x + s • (θ : ℂ)) ∂μ.toSphere := by
    refine setIntegral_mono_on hGint hFint measurableSet_Ioo fun s hs => ?_
    rw [smul_eq_mul]
    calc ν * u x * s = s * (ν * u x) := by ring
      _ ≤ s * ∫ θ : sphere (0 : ℂ) 1, u (x + s • (θ : ℂ)) ∂μ.toSphere :=
          mul_le_mul_of_nonneg_left (hlow s hs) hs.1.le
  -- Evaluate the left side in terms of the ball measure.
  have hG_eq : ∫ s in Ioo (0 : ℝ) r, ν * u x * s = μ.real (ball x r) * u x := by
    rw [integral_const_mul]
    have hball : (∫ s in Ioo (0 : ℝ) r, s ^ (Module.finrank ℝ ℂ - 1)) * ν =
        μ.real (ball (0 : ℂ) r) := integral_Ioo_pow_mul_toSphere_real_univ (μ := μ) (R := r)
    rw [Complex.finrank_real_complex] at hball
    simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hball
    rw [← Measure.addHaar_real_ball_center μ x r] at hball
    calc ν * u x * ∫ s in Ioo (0 : ℝ) r, s
        = (∫ s in Ioo (0 : ℝ) r, s) * ν * u x := by ring
      _ = μ.real (ball x r) * u x := by rw [hball]
  rw [← hG_eq]
  exact hmono

/-- Polar coordinates lower bound for the ball average: a continuous function on a closed disc
satisfying the sphere sub-mean-value inequality on all inner spheres has its centre value at most
its average over the disc. -/
private theorem le_setAverage_ball_of_le_average_toSphere {u : ℂ → ℝ} {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hcont : ContinuousOn u (closedBall x r))
    (hsphere : ∀ s, 0 < s → s < r →
      u x ≤ ⨍ θ : sphere (0 : ℂ) 1, u (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere) :
    u x ≤ ⨍ y in ball x r, u y := by
  have hrad := integral_Ioo_sphere_ge hcont hsphere
  have hkey : (volume : Measure ℂ).real (ball x r) * u x ≤ ∫ y in ball x r, u y := by
    rw [integral_ball_eq_integral_Ioo_toSphere hcont]
    exact hrad
  have hpos : 0 < (volume : Measure ℂ).real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  exact hkey

/-! ### The comparison characterization -/

/-- The sphere sub-mean-value inequality obtained from comparison with harmonic majorants on
balls: apply the comparison hypothesis to the Dirichlet solution on `ball x s`. -/
private theorem le_average_toSphere_of_comparison {u : ℂ → ℝ} {U : Set ℂ}
    (hcont : ContinuousOn u U)
    (hcomp : ∀ x ∈ U, ∀ r > 0, closedBall x r ⊆ U → ∀ h : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd h (ball x r) → ContinuousOn h (closedBall x r) →
      (∀ y ∈ sphere x r, u y ≤ h y) → ∀ y ∈ closedBall x r, u y ≤ h y)
    {x : ℂ} (hx : x ∈ U) {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hrU : closedBall x r ⊆ U) :
    u x ≤ ⨍ θ : sphere (0 : ℂ) 1, u (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere := by
  have hcont_closed : ContinuousOn u (closedBall x r) := hcont.mono hrU
  have hs_r : s ≤ r := hsr.le
  have hsphere_cont : ContinuousOn u (sphere x s) :=
    hcont_closed.mono ((sphere_subset_closedBall).trans (closedBall_subset_closedBall hs_r))
  obtain ⟨h, hh, hhc, hhu⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := x) (r := s) (g := u) hsphere_cont
  have hle : ∀ y ∈ closedBall x s, u y ≤ h y := by
    refine hcomp x hx s hs ((closedBall_subset_closedBall hs_r).trans hrU) h hh hhc fun y hy => ?_
    rw [hhu hy]
  have hxs : u x ≤ h x := hle x (mem_closedBall_self hs.le)
  have havg : ⨍ θ : sphere (0 : ℂ) 1, h (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere =
      h x := by
    rw [average_eq, InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq_of_continuousOn hh hhc hs,
      smul_smul, inv_mul_cancel₀ (volume : Measure ℂ).toSphere_real_univ_pos.ne', one_smul]
  have hcongr : (fun θ : sphere (0 : ℂ) 1 => h (x + s • (θ : ℂ))) =
      fun θ : sphere (0 : ℂ) 1 => u (x + s • (θ : ℂ)) := by
    funext θ
    apply hhu
    rw [mem_sphere]
    have hθ : ‖(θ : ℂ)‖ = 1 := by simp
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, hθ, mul_one, Real.norm_eq_abs,
      abs_of_pos hs]
  calc u x ≤ h x := hxs
    _ = ⨍ θ : sphere (0 : ℂ) 1, h (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere := havg.symm
    _ = ⨍ θ : sphere (0 : ℂ) 1, u (x + s • (θ : ℂ)) ∂(volume : Measure ℂ).toSphere := by
        rw [hcongr]

/-- **Comparison characterization of subharmonic functions.** A continuous function `u` on an
open subset `U` of `ℂ` is subharmonic on `U` exactly when it lies below every harmonic function on
a ball inside `U` that dominates it on the boundary circle. -/
theorem subharmonicOn_iff_forall_le_sphere {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) :
    SubharmonicOn u U ↔ ContinuousOn u U ∧
      ∀ x ∈ U, ∀ r > 0, closedBall x r ⊆ U → ∀ h : ℂ → ℝ,
        InnerProductSpace.HarmonicOnNhd h (ball x r) → ContinuousOn h (closedBall x r) →
        (∀ y ∈ sphere x r, u y ≤ h y) → ∀ y ∈ closedBall x r, u y ≤ h y := by
  constructor
  · intro hu
    refine ⟨hu.continuousOn, fun x _ r _ hrU h hh hhc hle y hy => ?_⟩
    exact (hu.mono (Metric.ball_subset_closedBall.trans hrU)).le_of_le_sphere
      (hu.continuousOn.mono hrU) hh hhc hle y hy
  · rintro ⟨hcont, hcomp⟩
    refine ⟨hcont, fun x hx => ?_⟩
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
    have hballavg : ∀ r ∈ Ioo (0 : ℝ) r₀, u x ≤ ⨍ y in ball x r, u y := by
      intro r hr
      have hclosed : closedBall x r ⊆ U :=
        (Metric.closedBall_subset_closedBall hr.2.le).trans hr₀U
      refine le_setAverage_ball_of_le_average_toSphere hr.1 (hcont.mono hclosed) fun s hs hsr => ?_
      exact le_average_toSphere_of_comparison hcont hcomp hx hs hsr hclosed
    exact (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr₀) hballavg).frequently

/-! ### Invariance under a holomorphic change of variables -/

/-- The image of a coordinate ball under a holomorphic map is bounded, since it lies in the image
of the compact closed ball. -/
private theorem isBounded_image_ball {m : ℂ → ℂ} {U : Set ℂ} (hm : AnalyticOnNhd ℂ m U)
    {x : ℂ} {r : ℝ} (hrU : closedBall x r ⊆ U) :
    Bornology.IsBounded (m '' ball x r) := by
  have hcomp : IsCompact (m '' closedBall x r) :=
    (isCompact_closedBall x r).image_of_continuousOn (hm.continuousOn.mono hrU)
  refine hcomp.isBounded.subset ?_
  rintro z ⟨w, hw, rfl⟩
  exact ⟨w, ball_subset_closedBall hw, rfl⟩

/-- The geometry of the image of a coordinate ball under a holomorphic map with a holomorphic left
inverse: the image is open and bounded, its frontier and closure are the images of the frontier
and closure of the ball, it lies in the target set, and the inverse maps it and its closure back
to the ball and the closed ball. -/
private theorem image_ball_properties {m ψ : ℂ → ℂ} {U V : Set ℂ}
    (hm : AnalyticOnNhd ℂ m U) (hmaps : MapsTo m U V)
    (hleft : ∀ z ∈ U, ψ (m z) = z) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hrU : closedBall x r ⊆ U) :
    IsOpen (m '' ball x r) ∧ Bornology.IsBounded (m '' ball x r) ∧
      frontier (m '' ball x r) = m '' sphere x r ∧
      m '' closure (ball x r) = closure (m '' ball x r) ∧
      closure (m '' ball x r) ⊆ V ∧ ψ '' (m '' ball x r) = ball x r ∧
      MapsTo ψ (closure (m '' ball x r)) (closedBall x r) := by
  have hBU : ball x r ⊆ U := Metric.ball_subset_closedBall.trans hrU
  have hclB : closure (ball x r) = closedBall x r := closure_ball x hr.ne'
  have hm_diff : DifferentiableOn ℂ m (ball x r) := hm.differentiableOn.mono hBU
  have hm_inj : InjOn m (ball x r) := by
    intro z₁ hz₁ z₂ hz₂ heq
    calc z₁ = ψ (m z₁) := (hleft z₁ (hBU hz₁)).symm
      _ = ψ (m z₂) := by rw [heq]
      _ = z₂ := hleft z₂ (hBU hz₂)
  have hm_cont_cl : ContinuousOn m (closure (ball x r)) := by
    rw [hclB]
    exact hm.continuousOn.mono hrU
  have hΩ_open : IsOpen (m '' ball x r) :=
    isOpen_image_of_differentiableOn_of_injOn isOpen_ball hm_diff hm_inj
  have hΩ_frontier : frontier (m '' ball x r) = m '' frontier (ball x r) :=
    (image_frontier_eq_frontier_image isOpen_ball Metric.isBounded_ball hm_diff hm_inj
      hm_cont_cl (fun _ _ => rfl)).symm
  have hΩ_bounded : Bornology.IsBounded (m '' ball x r) := isBounded_image_ball hm hrU
  have hclΩ : m '' closure (ball x r) = closure (m '' ball x r) :=
    image_closure_eq_closure_image Metric.isBounded_ball hm_cont_cl (fun _ _ => rfl)
  have hΩ_cl_subV : closure (m '' ball x r) ⊆ V := by
    have hsub : m '' closedBall x r ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩
      exact hmaps (hrU hz)
    rwa [← hclΩ, hclB]
  have hψ_image : ψ '' (m '' ball x r) = ball x r := by
    ext z
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [hleft y (hBU hy)] using hy
    · intro hz
      exact ⟨m z, ⟨z, hz, rfl⟩, hleft z (hBU hz)⟩
  have hψ_maps_cl : MapsTo ψ (closure (m '' ball x r)) (closedBall x r) := by
    rw [← hclΩ]
    rintro _ ⟨z, hz, rfl⟩
    have hz_cl : z ∈ closedBall x r := by
      rw [hclB] at hz
      exact hz
    simpa only [hleft z (hrU hz_cl)] using hz_cl
  refine ⟨hΩ_open, hΩ_bounded, ?_, hclΩ, hΩ_cl_subV, hψ_image, hψ_maps_cl⟩
  rwa [frontier_ball x hr.ne'] at hΩ_frontier

/-- **Invariance of subharmonicity under a holomorphic change of variables.** Let `U` be open,
let `m : U → V` and `ψ : V → U` be holomorphic with `m U ⊆ V` and `ψ (m z) = z` for every `z ∈ U`
(for a biholomorphism `m : U → V`, `ψ` is its inverse). Then `u` is subharmonic on `V` only if
`u ∘ m` is subharmonic on `U`. -/
theorem SubharmonicOn.comp_localBiholomorph {u : ℂ → ℝ} {m ψ : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hu : SubharmonicOn u V)
    (hm : AnalyticOnNhd ℂ m U) (hψ : AnalyticOnNhd ℂ ψ V)
    (hmaps : MapsTo m U V) (hleft : ∀ z ∈ U, ψ (m z) = z) :
    SubharmonicOn (u ∘ m) U := by
  have hcont : ContinuousOn (u ∘ m) U := hu.continuousOn.comp hm.continuousOn hmaps
  rw [subharmonicOn_iff_forall_le_sphere hU]
  refine ⟨hcont, fun x _ r hr hrU h hh hhc hle => ?_⟩
  have hBU : ball x r ⊆ U := Metric.ball_subset_closedBall.trans hrU
  have hclB : closure (ball x r) = closedBall x r := closure_ball x hr.ne'
  obtain ⟨hΩ_open, hΩ_bounded, hΩ_frontier, hclΩ, hΩ_cl_subV, hψ_image, hψ_maps_cl⟩ :=
    image_ball_properties hm hmaps hleft hr hrU
  have hΩ_subV : m '' ball x r ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (hBU hz)
  -- Pull the harmonic majorant back along the inverse map.
  have hH_harm : InnerProductSpace.HarmonicOnNhd (h ∘ ψ) (m '' ball x r) := by
    have h' := InnerProductSpace.HarmonicOnNhd.comp_analyticOnNhd (f := h) (m := ψ)
      (U := m '' ball x r) (by rw [hψ_image]; exact hh) (hψ.mono hΩ_subV)
    simpa only [Function.comp_def] using h'
  have hψ_cont_cl : ContinuousOn ψ (closure (m '' ball x r)) :=
    hψ.continuousOn.mono hΩ_cl_subV
  have hH_cont_cl : ContinuousOn (h ∘ ψ) (closure (m '' ball x r)) := by
    exact hhc.comp hψ_cont_cl hψ_maps_cl
  -- Compare `u` with the pulled-back majorant on the image ball.
  have hle_frontier : ∀ w ∈ frontier (m '' ball x r), u w ≤ (h ∘ ψ) w := by
    intro w hw
    rw [hΩ_frontier] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hz_cl : z ∈ closedBall x r := sphere_subset_closedBall hz
    calc u (m z) ≤ h z := hle z hz
      _ = (h ∘ ψ) (m z) := by rw [Function.comp_apply, hleft z (hrU hz_cl)]
  have hle_closure : ∀ w ∈ closure (m '' ball x r), u w ≤ (h ∘ ψ) w :=
    (hu.mono hΩ_subV).le_of_le_frontier hΩ_open hΩ_bounded
      (hu.continuousOn.mono hΩ_cl_subV) hH_harm hH_cont_cl hle_frontier
  -- Pull the comparison back to the closed ball.
  intro y hy
  have hmy : m y ∈ closure (m '' ball x r) := by
    rw [← hclΩ]
    exact ⟨y, by rwa [hclB], rfl⟩
  have hbound := hle_closure (m y) hmy
  simpa only [Function.comp_apply, hleft y (hrU hy)] using hbound

/-! ### Harmonic replacement preserves subharmonicity -/

/-- A harmonic function on one ball is at most a harmonic function on another ball if it is at
most it on the frontier of the intersection. -/
private theorem harmonic_le_of_le_frontier_inter_balls {H q : ℂ → ℝ} {c x : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hH : InnerProductSpace.HarmonicOnNhd H (Metric.ball c r))
    (hHc : ContinuousOn H (Metric.closedBall c r))
    (hq : InnerProductSpace.HarmonicOnNhd q (Metric.ball x s))
    (hqc : ContinuousOn q (Metric.closedBall x s))
    (hfront : ∀ z ∈ frontier (Metric.ball c r ∩ Metric.ball x s), H z ≤ q z) :
    ∀ z ∈ Metric.ball c r ∩ Metric.ball x s, H z ≤ q z := by
  let U : Set ℂ := Metric.ball c r ∩ Metric.ball x s
  have hU_open : IsOpen U := isOpen_ball.inter isOpen_ball
  have hU_bounded : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_left
  have hH_sub : TauCeti.SubharmonicOn H U := hH.subharmonicOn.mono inter_subset_left
  have hU_cont : ContinuousOn H (closure U) := by
    have hsub : closure U ⊆ Metric.closedBall c r := by
      simpa only [closure_ball c hr.ne'] using
        (closure_mono (s := U) inter_subset_left : closure U ⊆ closure (Metric.ball c r))
    exact hHc.mono hsub
  have hq_cont : ContinuousOn q (closure U) := by
    have hsub : closure U ⊆ Metric.closedBall x s := by
      simpa only [closure_ball x hs.ne'] using
        (closure_mono (s := U) inter_subset_right : closure U ⊆ closure (Metric.ball x s))
    exact hqc.mono hsub
  have hq_U : InnerProductSpace.HarmonicOnNhd q U := hq.mono inter_subset_right
  have h := hH_sub.le_of_le_frontier hU_open hU_bounded hU_cont hq_U hq_cont hfront
  intro z hz
  exact h z (subset_closure hz)

open Classical in
/-- Comparison of the original subharmonic function with a harmonic majorant above the ball. -/
private theorem harmonic_replacement_le_q {u H : ℂ → ℝ} {c x : ℂ} {r s : ℝ} {Ω : Set ℂ}
    (hu : TauCeti.SubharmonicOn u Ω)
    (hball : Metric.closedBall c r ⊆ Ω)
    (hH : InnerProductSpace.HarmonicOnNhd H (Metric.ball c r))
    (hHc : ContinuousOn H (Metric.closedBall c r))
    (hHv : EqOn H u (Metric.sphere c r))
    (hDsub : Metric.closedBall x s ⊆ Ω)
    {q : ℂ → ℝ} (hq : InnerProductSpace.HarmonicOnNhd q (Metric.ball x s))
    (hqc : ContinuousOn q (Metric.closedBall x s))
    (hle : ∀ w ∈ Metric.sphere x s,
      (if w ∈ Metric.ball c r then H w else u w) ≤ q w) :
    ∀ w ∈ Metric.closedBall x s, u w ≤ q w := by
  let L : ℂ → ℝ := fun z => if z ∈ Metric.ball c r then H z else u z
  have hu_le_L : ∀ z ∈ Ω, u z ≤ L z := by
    intro z _
    by_cases hzB : z ∈ Metric.ball c r
    · have hsub : TauCeti.SubharmonicOn u (Metric.ball c r) :=
        hu.mono (Metric.ball_subset_closedBall.trans hball)
      have h := hsub.le_of_le_sphere (hu.continuousOn.mono hball) hH hHc
        (fun w hw => (hHv hw).ge) z (Metric.ball_subset_closedBall hzB)
      simpa only [L, ite_eq_left hzB] using h
    · simpa only [L, ite_eq_right hzB] using le_rfl
  refine (hu.mono (Metric.ball_subset_closedBall.trans hDsub)).le_of_le_sphere
    (hu.continuousOn.mono hDsub) hq hqc fun w hw => ?_
  have hwD : w ∈ Metric.closedBall x s := Metric.sphere_subset_closedBall hw
  have hwΩ : w ∈ Ω := hDsub hwD
  have hLw : L w ≤ q w := hle w hw
  by_cases hwB : w ∈ Metric.ball c r
  · exact (hu_le_L w hwΩ).trans (by simpa only [L, ite_eq_left hwB] using hLw)
  · simpa only [L, ite_eq_right hwB] using hLw

open Classical in
/-- Auxiliary comparison step for `SubharmonicOn.harmonic_replacement`. -/
private theorem harmonic_replacement_aux {u H : ℂ → ℝ} {c x : ℂ} {r s : ℝ} {Ω : Set ℂ}
    (hu : TauCeti.SubharmonicOn u Ω) (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ Ω)
    (hH : InnerProductSpace.HarmonicOnNhd H (Metric.ball c r))
    (hHc : ContinuousOn H (Metric.closedBall c r))
    (hHv : EqOn H u (Metric.sphere c r)) (hs : 0 < s)
    (hDsub : Metric.closedBall x s ⊆ Ω)
    {q : ℂ → ℝ} (hq : InnerProductSpace.HarmonicOnNhd q (Metric.ball x s))
    (hqc : ContinuousOn q (Metric.closedBall x s))
    (hle : ∀ w ∈ Metric.sphere x s,
      (if w ∈ Metric.ball c r then H w else u w) ≤ q w) :
    ∀ w ∈ Metric.closedBall x s, (if w ∈ Metric.ball c r then H w else u w) ≤ q w := by
  let L : ℂ → ℝ := fun z => if z ∈ Metric.ball c r then H z else u z
  have hcl : closure (Metric.ball c r) = Metric.closedBall c r := closure_ball c hr.ne'
  have hu_le_q : ∀ w ∈ Metric.closedBall x s, u w ≤ q w :=
    harmonic_replacement_le_q hu hball hH hHc hHv hDsub hq hqc hle
  have hH_le_q : ∀ w ∈ Metric.ball c r ∩ Metric.ball x s, H w ≤ q w := by
    refine harmonic_le_of_le_frontier_inter_balls hr hs hH hHc hq hqc fun w hw => ?_
    have hwcl : w ∈ closure (Metric.ball c r ∩ Metric.ball x s) := frontier_subset_closure hw
    have hwDclosed : w ∈ Metric.closedBall x s := by
      have hwR : w ∈ closure (Metric.ball x s) := closure_mono inter_subset_right hwcl
      rwa [closure_ball x hs.ne'] at hwR
    have hwBclosed : w ∈ Metric.closedBall c r := by
      have hwR : w ∈ closure (Metric.ball c r) := closure_mono inter_subset_left hwcl
      rwa [hcl] at hwR
    by_cases hwB : w ∈ Metric.ball c r
    · have hw_not_ballx : w ∉ Metric.ball x s := by
        intro hwint
        have hwint' : w ∈ interior (Metric.ball c r ∩ Metric.ball x s) :=
          mem_interior_iff_mem_nhds.mpr ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hwB, hwint⟩)
        exact (Set.disjoint_left.mp disjoint_interior_frontier hwint') hw
      have hw_sphere : w ∈ Metric.sphere x s := by
        rw [Metric.mem_sphere]
        exact le_antisymm (Metric.mem_closedBall.mp hwDclosed)
          (le_of_not_gt fun hlt => hw_not_ballx (Metric.mem_ball.mpr hlt))
      simpa only [L, ite_eq_left hwB] using hle w hw_sphere
    · have hw_sphere : w ∈ Metric.sphere c r := by
        rw [Metric.mem_sphere]
        exact le_antisymm (Metric.mem_closedBall.mp hwBclosed)
          (le_of_not_gt fun hlt => hwB (Metric.mem_ball.mpr hlt))
      rw [hHv hw_sphere]
      exact hu_le_q w hwDclosed
  intro z hz
  by_cases hzB : z ∈ Metric.ball c r
  · by_cases hzballx : z ∈ Metric.ball x s
    · simpa only [L, ite_eq_left hzB] using hH_le_q z ⟨hzB, hzballx⟩
    · have hzD : z ∈ Metric.closedBall x s := hz
      have hz_sphere : z ∈ Metric.sphere x s := by
        rw [Metric.mem_sphere]
        exact le_antisymm (Metric.mem_closedBall.mp hzD)
          (le_of_not_gt fun hlt => hzballx (Metric.mem_ball.mpr hlt))
      simpa only [L, ite_eq_left hzB] using hle z hz_sphere
  · simpa only [L, ite_eq_right hzB] using hu_le_q z hz

open Classical in
/-- **Harmonic replacement in a ball preserves subharmonicity.** Replacing a subharmonic function
by the harmonic function with the same boundary values on a closed ball contained in the domain
leaves it subharmonic. -/
theorem SubharmonicOn.harmonic_replacement {u H : ℂ → ℝ} {c : ℂ} {r : ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hu : TauCeti.SubharmonicOn u Ω) (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ Ω)
    (hH : InnerProductSpace.HarmonicOnNhd H (Metric.ball c r))
    (hHc : ContinuousOn H (Metric.closedBall c r))
    (hHv : EqOn H u (Metric.sphere c r)) :
    TauCeti.SubharmonicOn (fun z => if z ∈ Metric.ball c r then H z else u z) Ω := by
  let L : ℂ → ℝ := fun z => if z ∈ Metric.ball c r then H z else u z
  have hcl : closure (Metric.ball c r) = Metric.closedBall c r := closure_ball c hr.ne'
  have hfr : frontier (Metric.ball c r) = Metric.sphere c r := frontier_ball c hr.ne'
  have hL_cont : ContinuousOn L Ω := by
    change ContinuousOn ((Metric.ball c r).piecewise H u) Ω
    refine ContinuousOn.piecewise (fun z hz => ?_) ?_ (hu.continuousOn.mono inter_subset_left)
    · rw [hfr] at hz
      exact hHv hz.2
    · rw [hcl]
      exact hHc.mono inter_subset_right
  rw [subharmonicOn_iff_forall_le_sphere hΩ]
  refine ⟨hL_cont, fun x _ s hs hDsub q hq hqc hle => ?_⟩
  exact harmonic_replacement_aux hu hr hball hH hHc hHv hs hDsub hq hqc hle

end TauCeti
