/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.BorderedDiscExhaustion
public import TauCeti.Topology.UniformSpace.Equicontinuity
public import TauCeti.Topology.ContinuousMap.Ascoli
public import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Normal families from a bordered-disc exhaustion (C2)

Given a bordered-disc exhaustion `E` with stages `U n`, the C1 Green factors are normalized at the
base point. This file puts continuous cutoffs around the stages so that the resulting family
`stageFunction E n : X → ℂ` is globally continuous, bounded by `1`, and equicontinuous.
Arzelà--Ascoli then yields a locally uniformly convergent subsequence.

## Main declarations

* `TauCeti.RiemannSurface.BorderedDiscExhaustion.cutoff`: a continuous cutoff equal to `1` on
  `closure (U n)` and `0` outside `U (n+1)`.
* `TauCeti.RiemannSurface.BorderedDiscExhaustion.stageFunction`: the normalized Green factor of
  stage `n+1`, multiplied by the cutoff.
* `TauCeti.RiemannSurface.BorderedDiscExhaustion.exists_stageFunction_subseq`: Arzelà--Ascoli
  gives a subsequence converging locally uniformly on the whole surface.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.RiemannSurface

section NormalSpace

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [SecondCountableTopology X]

/-- A second-countable Riemann surface is a normal topological space. -/
instance instNormalSpaceRiemannSurface : NormalSpace X := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  infer_instance

end NormalSpace

namespace BorderedDiscExhaustion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [SecondCountableTopology X] (E : BorderedDiscExhaustion X)

/-- A continuous cutoff equal to `1` on `closure (U n)` and `0` outside `U (n+1)`. -/
noncomputable def cutoff (n : ℕ) : C(X, ℝ) :=
  Classical.choose (exists_continuous_zero_one_of_isClosed
    (s := (E.U (n + 1))ᶜ) (t := closure (E.U n))
    (E.isBordered (n + 1)).isOpen.isClosed_compl isClosed_closure
    (by
      refine Set.disjoint_left.mpr ?_
      intro x hx hx'
      exact hx (E.nested n hx')))

theorem cutoff_continuous (n : ℕ) : Continuous (E.cutoff n) :=
  (E.cutoff n).continuous

theorem cutoff_eq_zero {n : ℕ} {x : X} (hx : x ∉ E.U (n + 1)) : E.cutoff n x = 0 :=
  (Classical.choose_spec (exists_continuous_zero_one_of_isClosed
    (s := (E.U (n + 1))ᶜ) (t := closure (E.U n))
    (E.isBordered (n + 1)).isOpen.isClosed_compl isClosed_closure
    (by
      refine Set.disjoint_left.mpr ?_
      intro y hy hy'
      exact hy (E.nested n hy')))).1 (by simpa using hx)

theorem cutoff_eq_one {n : ℕ} {x : X} (hx : x ∈ closure (E.U n)) : E.cutoff n x = 1 :=
  (Classical.choose_spec (exists_continuous_zero_one_of_isClosed
    (s := (E.U (n + 1))ᶜ) (t := closure (E.U n))
    (E.isBordered (n + 1)).isOpen.isClosed_compl isClosed_closure
    (by
      refine Set.disjoint_left.mpr ?_
      intro y hy hy'
      exact hy (E.nested n hy')))).2.1 hx

theorem cutoff_mem_Icc (n : ℕ) (x : X) : E.cutoff n x ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec (exists_continuous_zero_one_of_isClosed
    (s := (E.U (n + 1))ᶜ) (t := closure (E.U n))
    (E.isBordered (n + 1)).isOpen.isClosed_compl isClosed_closure
    (by
      refine Set.disjoint_left.mpr ?_
      intro y hy hy'
      exact hy (E.nested n hy')))).2.2 x

/-- The normalized Green factor of stage `n+1`, cut off between stages `n` and `n+1`. -/
noncomputable def stageFunction (n : ℕ) : X → ℂ :=
  by
    classical
    exact fun x =>
      if hx : x ∈ (E.stageData (n + 1)).U then
        ((E.cutoff n x : ℝ) : ℂ) * (E.stageData (n + 1)).normalizedFactor ⟨x, hx⟩
      else 0

theorem stageFunction_of_mem {n : ℕ} {x : X} (hx : x ∈ (E.stageData (n + 1)).U) :
    E.stageFunction n x =
      ((E.cutoff n x : ℝ) : ℂ) * (E.stageData (n + 1)).normalizedFactor ⟨x, hx⟩ := by
  simp [stageFunction, hx]

theorem stageFunction_of_not_mem {n : ℕ} {x : X} (hx : x ∉ (E.stageData (n + 1)).U) :
    E.stageFunction n x = 0 := by
  simp [stageFunction, hx]

theorem stageFunction_eq_normalizedFactor {n : ℕ} {x : X} (hx : x ∈ closure (E.U n)) :
    E.stageFunction n x =
      (E.stageData (n + 1)).normalizedFactor
        ⟨x, by rw [E.stageData_U (n + 1)]; exact E.nested n hx⟩ := by
  have hx' : x ∈ (E.stageData (n + 1)).U := by
    rw [E.stageData_U (n + 1)]
    exact E.nested n hx
  rw [stageFunction_of_mem E hx', cutoff_eq_one E hx]
  simp

theorem stageFunction_basepoint (n : ℕ) : E.stageFunction n E.basepoint = 0 := by
  have hp_cl : E.basepoint ∈ closure (E.U n) :=
    subset_closure (E.monotone (Nat.zero_le n) E.basepoint_mem)
  rw [E.stageFunction_eq_normalizedFactor hp_cl]
  have hval : (⟨E.basepoint,
      by rw [E.stageData_U (n + 1)]; exact E.nested n hp_cl⟩ : (E.stageData (n + 1)).U) =
      ⟨(E.stageData (n + 1)).p, (E.stageData (n + 1)).p_mem⟩ := by
    apply Subtype.ext
    exact (E.stageData_p (n + 1)).symm
  rw [hval]
  exact (E.stageData (n + 1)).normalizedFactor_p

theorem stageFunction_norm_le_one (n : ℕ) (x : X) : ‖E.stageFunction n x‖ ≤ 1 := by
  by_cases hx : x ∈ (E.stageData (n + 1)).U
  · rw [stageFunction_of_mem E hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoff_mem_Icc E n x).1]
    have hc : E.cutoff n x ≤ 1 := (cutoff_mem_Icc E n x).2
    have hF : ‖(E.stageData (n + 1)).normalizedFactor ⟨x, hx⟩‖ < 1 :=
      (E.stageData (n + 1)).normalizedFactor_norm_lt_one ⟨x, hx⟩
    nlinarith [norm_nonneg ((E.stageData (n + 1)).normalizedFactor ⟨x, hx⟩),
      (cutoff_mem_Icc E n x).1]
  · rw [stageFunction_of_not_mem E hx, norm_zero]
    norm_num

private lemma continuousAt_stageFunction_of_mem {n : ℕ} {x : X}
    (hx : x ∈ (E.stageData (n + 1)).U) : ContinuousAt (E.stageFunction n) x := by
  classical
  let d := E.stageData (n + 1)
  let G : ↥d.U → ℂ := fun y => ((E.cutoff n y.val : ℝ) : ℂ) * d.normalizedFactor y
  have hG : Continuous G := by
    have h1 : Continuous (fun y : ↥d.U => ((E.cutoff n y.val : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((E.cutoff n).continuous.comp continuous_subtypeVal)
    exact h1.mul d.normalizedFactor_mdifferentiable.continuous
  let φ : X → ↥d.U := fun y => if hy : y ∈ d.U then ⟨y, hy⟩ else ⟨x, hx⟩
  have hφ : Tendsto φ (𝓝 x) (𝓝 ⟨x, hx⟩) := by
    rw [tendsto_subtype_rng]
    have heq : (fun y => ((φ y : ↥d.U) : X)) =ᶠ[𝓝 x] id := by
      filter_upwards [d.isOpen.mem_nhds hx] with y hy
      simp [φ, hy]
    exact Filter.Tendsto.congr' heq.symm tendsto_id
  have hcomp : Tendsto (fun y => G (φ y)) (𝓝 x) (𝓝 (G ⟨x, hx⟩)) :=
    (hG.continuousAt (x := ⟨x, hx⟩)).tendsto.comp hφ
  have heq : (fun y => G (φ y)) =ᶠ[𝓝 x] E.stageFunction n := by
    filter_upwards [d.isOpen.mem_nhds hx] with y hy
    have hφy : φ y = ⟨y, hy⟩ := by simp [φ, hy]
    rw [hφy]
    exact (stageFunction_of_mem E hy).symm
  have hcomp' : Tendsto (E.stageFunction n) (𝓝 x) (𝓝 (G ⟨x, hx⟩)) :=
    Filter.Tendsto.congr' heq hcomp
  have hval : E.stageFunction n x = G ⟨x, hx⟩ := by
    simpa only [G] using stageFunction_of_mem E hx
  change Tendsto (E.stageFunction n) (𝓝 x) (𝓝 (E.stageFunction n x))
  rw [hval]
  exact hcomp'

private lemma continuousAt_stageFunction_of_not_mem {n : ℕ} {x : X}
    (hx : x ∉ (E.stageData (n + 1)).U) : ContinuousAt (E.stageFunction n) x := by
  let d := E.stageData (n + 1)
  have hU : d.U = E.U (n + 1) := E.stageData_U (n + 1)
  have hxU : x ∉ E.U (n + 1) := by rwa [← hU]
  have hbound : ∀ y, ‖E.stageFunction n y‖ ≤ |E.cutoff n y| := by
    intro y
    by_cases hy : y ∈ d.U
    · rw [stageFunction_of_mem E hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hF : ‖d.normalizedFactor ⟨y, hy⟩‖ < 1 := d.normalizedFactor_norm_lt_one ⟨y, hy⟩
      nlinarith [abs_nonneg (E.cutoff n y), norm_nonneg (d.normalizedFactor ⟨y, hy⟩)]
    · rw [stageFunction_of_not_mem E hy, norm_zero]
      exact abs_nonneg _
  have hcut0 : E.cutoff n x = 0 := cutoff_eq_zero E hxU
  have htend : Tendsto (fun y => |E.cutoff n y|) (𝓝 x) (𝓝 0) := by
    have hcont : ContinuousAt (fun y => E.cutoff n y) x :=
      (E.cutoff n).continuous.continuousAt
    simpa [hcut0] using hcont.abs.tendsto
  have hstage0 : E.stageFunction n x = 0 := stageFunction_of_not_mem E hx
  change Tendsto (E.stageFunction n) (𝓝 x) (𝓝 (E.stageFunction n x))
  rw [hstage0]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact squeeze_zero (fun y => norm_nonneg _) (fun y => hbound y) htend

theorem stageFunction_continuousAt (n : ℕ) (x : X) : ContinuousAt (E.stageFunction n) x := by
  by_cases hx : x ∈ (E.stageData (n + 1)).U
  · exact continuousAt_stageFunction_of_mem E hx
  · exact continuousAt_stageFunction_of_not_mem E hx

theorem stageFunction_continuous (n : ℕ) : Continuous (E.stageFunction n) :=
  continuous_iff_continuousAt.mpr (E.stageFunction_continuousAt n)

theorem mdifferentiableAt_stageFunction {n : ℕ} {x : X} (hx : x ∈ E.U n) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.stageFunction n) x := by
  classical
  let d := E.stageData (n + 1)
  have hxn : x ∈ d.U := by
    rw [E.stageData_U (n + 1)]
    exact E.monotone (Nat.le_succ n) hx
  let Uo : Opens X := ⟨d.U, d.isOpen⟩
  let G : Uo → ℂ := fun y => d.normalizedFactor ⟨y.val, y.property⟩
  have hG : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 G ⟨x, hxn⟩ := by
    have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) d.normalizedFactor :=
      d.normalizedFactor_mdifferentiable
    have h := _root_.MDifferentiable.contMDiff (n := 1) (f := d.normalizedFactor) hmd
      (⟨x, hxn⟩ : ↥d.U)
    exact h
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (Subtype.val.extend G (0 : X → ℂ)) x :=
    (hG.extend_subtypeVal (0 : X → ℂ)).mdifferentiableAt one_ne_zero
  have heq : E.stageFunction n =ᶠ[𝓝 x] Subtype.val.extend G (0 : X → ℂ) := by
    filter_upwards [(E.isBordered n).isOpen.mem_nhds hx] with y hy
    have hyn : y ∈ d.U := by
      rw [E.stageData_U (n + 1)]
      exact E.monotone (Nat.le_succ n) hy
    rw [E.stageFunction_of_mem hyn]
    have hcut : E.cutoff n y = 1 := E.cutoff_eq_one (subset_closure hy)
    simp only [hcut, Complex.ofReal_one, one_mul]
    have happly := Subtype.val_injective.extend_apply G (0 : X → ℂ) (⟨y, hyn⟩ : ↥d.U)
    simpa [G] using happly.symm
  exact hmd.congr_of_eventuallyEq heq

omit [T2Space X] [SecondCountableTopology X] in
/-- The pole chart of a bordered-disc datum is the chart of the ambient surface at the pole,
restricted to the domain. -/
theorem poleChart_eq_subtypeRestr {d : BorderedDiscData X} {p : X} (hdp : d.p = p)
    {e : OpenPartialHomeomorph X ℂ} (he : e = chartAt ℂ p) :
    d.poleChart = e.subtypeRestr
      (⟨⟨p, by rw [← hdp]; exact d.p_mem⟩⟩ : Nonempty ↥(⟨d.U, d.isOpen⟩ : Opens X)) := by
  let Uo : Opens X := ⟨d.U, d.isOpen⟩
  let x₀ : Uo := ⟨p, by rw [← hdp]; exact d.p_mem⟩
  have hx_eq : (⟨d.p, d.p_mem⟩ : Uo) = x₀ := Subtype.ext hdp
  have h := TopologicalSpace.Opens.chartAt_eq (H := ℂ) (M := X) (s := Uo) (x := x₀)
  rw [← hx_eq] at h
  have hxval : (↑(⟨d.p, d.p_mem⟩ : Uo) : X) = p := hdp
  change chartAt ℂ (⟨d.p, d.p_mem⟩ : Uo) = _
  rw [h, hxval, he]

omit [T2Space X] [SecondCountableTopology X] in
/-- The inverse of the pole chart of a bordered-disc datum reads a coordinate through the ambient
chart at the pole. -/
theorem poleChart_symm_eq_of_chart {d : BorderedDiscData X} {p : X} (hdp : d.p = p)
    {e : OpenPartialHomeomorph X ℂ} (he : e = chartAt ℂ p)
    {z : ℂ} (hzT : z ∈ e.target) (hzU : e.symm z ∈ d.U) :
    d.poleChart.symm z = ⟨e.symm z, hzU⟩ := by
  let Uo : Opens X := ⟨d.U, d.isOpen⟩
  let x₀ : Uo := ⟨p, by rw [← hdp]; exact d.p_mem⟩
  have hchart : d.poleChart = e.subtypeRestr (⟨x₀⟩ : Nonempty ↥Uo) :=
    poleChart_eq_subtypeRestr hdp he
  have hmemT : z ∈ (e.subtypeRestr (⟨x₀⟩ : Nonempty ↥Uo)).target := by
    rw [OpenPartialHomeomorph.subtypeRestr_def]
    simp only [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
    exact ⟨hzT, by simpa [Uo] using hzU⟩
  have hval : ((d.poleChart.symm z : ↥d.U) : X) = e.symm z := by
    have := OpenPartialHomeomorph.subtypeRestr_symm_apply e (U := Uo)
      (⟨x₀⟩ : Nonempty ↥Uo) (y := z) (by simpa [hchart] using hmemT)
    simpa [hchart, Function.comp_def] using this
  exact Subtype.ext hval

omit [T2Space X] [SecondCountableTopology X] in
/-- The pole chart of a bordered-disc datum takes the pole to the ambient chart coordinate of the
pole. -/
theorem poleChart_pole_eq_of_chart {d : BorderedDiscData X} {p : X} (hdp : d.p = p)
    {e : OpenPartialHomeomorph X ℂ} (he : e = chartAt ℂ p) :
    d.poleChart ⟨d.p, d.p_mem⟩ = e p := by
  let Uo : Opens X := ⟨d.U, d.isOpen⟩
  let x₀ : Uo := ⟨p, by rw [← hdp]; exact d.p_mem⟩
  have hchart : d.poleChart = e.subtypeRestr (⟨x₀⟩ : Nonempty ↥Uo) :=
    poleChart_eq_subtypeRestr hdp he
  rw [hchart]
  rw [show (e.subtypeRestr (⟨x₀⟩ : Nonempty ↥Uo)) ⟨d.p, d.p_mem⟩ =
      e (⟨d.p, d.p_mem⟩ : ↥d.U).val by
    rw [OpenPartialHomeomorph.subtypeRestr_coe]
    rfl]
  exact congrArg e hdp

omit [T2Space X] [SecondCountableTopology X] in
/-- The pole chart of a bordered-disc datum evaluated at a point of its domain equals the ambient
chart coordinate of that point. -/
theorem poleChart_apply_of_chart {d : BorderedDiscData X} {p : X} (hdp : d.p = p)
    {e : OpenPartialHomeomorph X ℂ} (he : e = chartAt ℂ p) {x : X} (hx : x ∈ d.U) :
    d.poleChart ⟨x, hx⟩ = e x := by
  let Uo : Opens X := ⟨d.U, d.isOpen⟩
  let x₀ : Uo := ⟨p, by rw [← hdp]; exact d.p_mem⟩
  have hchart : d.poleChart = e.subtypeRestr (⟨x₀⟩ : Nonempty ↥Uo) :=
    poleChart_eq_subtypeRestr hdp he
  rw [hchart]
  rw [OpenPartialHomeomorph.subtypeRestr_coe]
  rfl

/-- The conformal radius at the base point of the `n`-th stage, i.e. the magnitude of the
normalized Green factor derivative there. -/
@[expose]
noncomputable def tailDerivative (n : ℕ) : ℝ :=
  ‖(E.stageData (n + 1)).poleDerivative‖

omit [SecondCountableTopology X] in
/-- The conformal radius is the norm of the pole derivative of the corresponding stage. -/
theorem tailDerivative_eq (n : ℕ) :
    E.tailDerivative n = ‖(E.stageData (n + 1)).poleDerivative‖ := rfl

omit [SecondCountableTopology X] in
theorem tailDerivative_pos (n : ℕ) : 0 < E.tailDerivative n :=
  (E.stageData (n + 1)).normalizedFactor_chart_deriv_pos

theorem stageFunction_chart_deriv (n : ℕ) :
    deriv (fun z => E.stageFunction n (E.chart.symm z)) (E.chart E.basepoint) =
      (E.tailDerivative n : ℂ) := by
  classical
  let p := E.basepoint
  let e0 : OpenPartialHomeomorph X ℂ := E.chart
  let c0 : ℂ := e0 p
  let d := E.stageData (n + 1)
  have hdp : d.p = p := E.stageData_p (n + 1)
  have he0 : e0 = chartAt ℂ p := rfl
  obtain ⟨R, hR, hball, hcoord⟩ :=
    exists_closedBall_subset_of_mem_open (e := e0) (p := p)
      (mem_chart_source ℂ p) (E.isBordered 0).isOpen E.basepoint_mem
  let Ω : Set ℂ := Metric.ball c0 R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hc0 : c0 ∈ Ω := Metric.mem_ball_self hR
  have hΩ_target : Ω ⊆ e0.target := Metric.ball_subset_closedBall.trans hball
  have hΩ_U0 : ∀ z ∈ Ω, e0.symm z ∈ E.U 0 := fun z hz =>
    hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hev : (fun z => E.stageFunction n (e0.symm z)) =ᶠ[𝓝 c0]
      (fun z => d.normalizedFactor (d.poleChart.symm z)) := by
    filter_upwards [hΩ_open.mem_nhds hc0] with z hz
    have hzT : z ∈ e0.target := hΩ_target hz
    have hzU0 : e0.symm z ∈ E.U 0 := hΩ_U0 z hz
    have hzUn : e0.symm z ∈ E.U n := E.monotone (Nat.zero_le n) hzU0
    have hzdU : e0.symm z ∈ d.U := by
      rw [E.stageData_U (n + 1)]
      exact E.monotone (Nat.le_succ n) hzUn
    have hsymm := poleChart_symm_eq_of_chart hdp he0 hzT hzdU
    rw [E.stageFunction_eq_normalizedFactor (subset_closure hzUn), hsymm]
  have hderiv_eq : deriv (fun z => E.stageFunction n (e0.symm z)) c0 =
      deriv (fun z => d.normalizedFactor (d.poleChart.symm z)) c0 := hev.deriv_eq
  rw [hderiv_eq]
  have hcoord_eq : c0 = d.poleChart ⟨d.p, d.p_mem⟩ := by
    rw [poleChart_pole_eq_of_chart hdp he0]
  rw [hcoord_eq]
  have h := d.normalizedFactor_chart_deriv
  exact h.trans (by rfl)

/-- The `m`-th cut-off Green factor is holomorphic in any chart whose coordinate domain maps into
the `m`-th stage. -/
theorem differentiableOn_stageFunction_chart {m : ℕ}
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {Ω : Set ℂ}
    (hΩ_target : Ω ⊆ e.target) (hΩ_map : ∀ z ∈ Ω, e.symm z ∈ E.U m) :
    DifferentiableOn ℂ (fun z => E.stageFunction m (e.symm z)) Ω := by
  intro z hz
  have hmem : e.symm z ∈ E.U m := hΩ_map z hz
  have hg : ∀ᶠ w in 𝓝 (e.symm z),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (E.stageFunction m) w := by
    filter_upwards [(E.isBordered m).isOpen.mem_nhds hmem] with w hw
    exact E.mdifferentiableAt_stageFunction hw
  have hsrc : e.symm z ∈ e.source := e.map_target (hΩ_target hz)
  have h := TauCeti.analyticAt_comp_symm (e := e) he hsrc hg
  have heq : e (e.symm z) = z := e.right_inv (hΩ_target hz)
  have hd : DifferentiableAt ℂ (E.stageFunction m ∘ e.symm) z := by
    simpa [heq] using h.differentiableAt
  convert hd.differentiableWithinAt using 1
  rfl

private lemma differentiableOn_stageFunction_chart_add {N : ℕ}
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {Ω : Set ℂ}
    (hΩ_target : Ω ⊆ e.target) (hΩ_map : ∀ z ∈ Ω, e.symm z ∈ E.U N) :
    ∀ k, DifferentiableOn ℂ (fun z => E.stageFunction (k + N) (e.symm z)) Ω :=
  fun k => E.differentiableOn_stageFunction_chart e he hΩ_target fun z hz =>
    E.monotone (Nat.le_add_left N k) (hΩ_map z hz)

private lemma equicontinuousAt_stageFunction_tail (x : X) {N : ℕ} (hxN : x ∈ E.U N) :
    EquicontinuousAt (fun k => E.stageFunction (k + N)) x := by
  classical
  let e : OpenPartialHomeomorph X ℂ := chartAt ℂ x
  let c : ℂ := e x
  obtain ⟨R, hR, hball, hcoord⟩ :=
    exists_closedBall_subset_of_mem_open (e := e) (p := x)
      (mem_chart_source ℂ x) (E.isBordered N).isOpen hxN
  let Ω : Set ℂ := Metric.ball c R
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_sub_ball : Ω ⊆ Metric.closedBall c R := Metric.ball_subset_closedBall
  have hΩ_target : Ω ⊆ e.target := hΩ_sub_ball.trans hball
  have hΩ_map : ∀ z ∈ Ω, e.symm z ∈ E.U N := fun z hz =>
    hcoord ⟨z, hΩ_sub_ball hz, rfl⟩
  let F : ℕ → ℂ → ℂ := fun k z => E.stageFunction (k + N) (e.symm z)
  have hF_diff : ∀ k, DifferentiableOn ℂ (F k) Ω :=
    E.differentiableOn_stageFunction_chart_add e (chart_mem_maximalAtlas x) hΩ_target hΩ_map
  have hbounded : IsLocallyBoundedOn F Ω :=
    isLocallyBoundedOn_of_forall_norm_le (C := 1) fun k z _ =>
      E.stageFunction_norm_le_one (k + N) (e.symm z)
  have heqΩ : EquicontinuousOn F Ω := hbounded.equicontinuousOn hΩ_open hF_diff
  have hchart : EquicontinuousOn (fun k => E.stageFunction (k + N))
      (e.source ∩ e ⁻¹' Ω) := by
    refine OpenPartialHomeomorph.equicontinuousOn_source_inter_preimage (q := e)
      (u := fun k => E.stageFunction (k + N)) (W := Ω) ?_
    simpa [F, Function.comp_def] using heqΩ
  have hxS : x ∈ e.source ∩ e ⁻¹' Ω := by
    refine ⟨mem_chart_source ℂ x, ?_⟩
    simp only [mem_preimage, Ω, c, mem_ball_self hR]
  have hS_nhds : e.source ∩ e ⁻¹' Ω ∈ 𝓝 x := by
    have hsrc_nhds : e.source ∈ 𝓝 x := e.open_source.mem_nhds (mem_chart_source ℂ x)
    have hpre : e ⁻¹' Ω ∈ 𝓝 x := by
      have hcont : ContinuousAt (e : X → ℂ) x := e.continuousOn.continuousAt hsrc_nhds
      exact hcont.preimage_mem_nhds (hΩ_open.mem_nhds (Metric.mem_ball_self hR))
    exact Filter.inter_mem hsrc_nhds hpre
  exact (hchart x hxS).equicontinuousAt hS_nhds

theorem equicontinuous_stageFunction : Equicontinuous E.stageFunction := by
  intro x
  obtain ⟨N, hxN⟩ := E.covering x
  exact TauCeti.equicontinuousAt_of_equicontinuousAt_add N
    (E.equicontinuousAt_stageFunction_tail x hxN)
    fun n _ => (E.stageFunction_continuous n).continuousAt

/-- Arzelà--Ascoli gives a subsequence of the cutoff Green factors converging locally uniformly on
the whole surface. -/
theorem exists_stageFunction_subseq :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → ℂ, ContinuousOn g Set.univ ∧
      TendstoLocallyUniformlyOn (fun n => E.stageFunction (φ n)) g atTop Set.univ := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have heq : EquicontinuousOn E.stageFunction Set.univ :=
    fun x _ => (E.equicontinuous_stageFunction x).equicontinuousWithinAt Set.univ
  have hbd : ∀ x ∈ (Set.univ : Set X),
      ∃ Q : Set ℂ, IsCompact Q ∧ ∀ n, E.stageFunction n x ∈ Q := by
    intro x _
    refine ⟨Metric.closedBall (0 : ℂ) 1, isCompact_closedBall (0 : ℂ) 1, fun n => ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using E.stageFunction_norm_le_one n x
  exact TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    isOpen_univ heq hbd

end BorderedDiscExhaustion

end TauCeti.RiemannSurface

end

end
