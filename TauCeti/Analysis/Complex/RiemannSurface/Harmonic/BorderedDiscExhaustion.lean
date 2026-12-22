/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.BorderedDisc
import TauCeti.Geometry.Manifold.Opens
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import Mathlib.Topology.Connected.Basic

/-!
# Bordered-disc exhaustions and normalized Green embeddings (C2)

This file packages the hypotheses needed for the normalized limit embedding (C2) while the
bordered-surface exhaustion (A3) is not yet merged: an explicit exhaustion by compact simply
connected bordered-disc domains, with strict nesting, a base point and a fixed chart. It also
normalizes the C1 Green embedding at the base point so that its derivative in the fixed chart is
positive real.

## Main declarations

* `TauCeti.RiemannSurface.IsBorderedDiscDomain`: the structural hypotheses of a bordered-disc
  domain, without a chosen pole or chart.
* `TauCeti.RiemannSurface.BorderedDiscExhaustion`: a nested exhaustion by bordered-disc domains
  with a chosen base point and chart.
* `TauCeti.RiemannSurface.BorderedDiscData.normalizedFactor` and its properties.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.RiemannSurface

/-- A **bordered-disc domain** in a Riemann surface: a relatively compact, preconnected and simply
connected open set with compact closure, nonempty frontier, and a local barrier at every frontier
point. This is the domain-level part of `BorderedDiscData`, without a chosen pole or chart. -/
structure IsBorderedDiscDomain (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (U : Set X) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The domain is preconnected. -/
  isPreconnected : IsPreconnected U
  /-- The domain is simply connected. -/
  isSimplyConnected : IsSimplyConnected U
  /-- The closure of the domain is compact. -/
  isCompact_closure : IsCompact (closure U)
  /-- The frontier of the domain is nonempty. -/
  frontier_nonempty : (frontier U).Nonempty
  /-- Every frontier point admits a local barrier. -/
  localBarrier : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b

namespace BorderedDiscData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A `BorderedDiscData` is a bordered-disc domain. -/
theorem isBorderedDiscDomain (d : BorderedDiscData X) : IsBorderedDiscDomain X d.U :=
  ⟨d.isOpen, d.isPreconnected, d.isSimplyConnected, d.isCompact_closure,
    d.frontier_nonempty, d.localBarrier⟩

end BorderedDiscData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- A coordinate ball around a point of an open set. -/
public lemma exists_closedBall_subset_of_mem_open {e : OpenPartialHomeomorph X ℂ} {p : X}
    (hp : p ∈ e.source) {U : Set X} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall (e p) R ⊆ e.target ∧
      e.symm '' Metric.closedBall (e p) R ⊆ U := by
  have hcT : e p ∈ e.target := e.map_source hp
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 e.open_target (e p) hcT
  have hcont : ContinuousAt e.symm (e p) := e.continuousOn_symm.continuousAt
    (e.open_target.mem_nhds hcT)
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    hcont.preimage_mem_nhds (by simpa [e.left_inv hp] using hU.mem_nhds hpU)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hpre
  let R : ℝ := min r₁ r₂ / 2
  have hR : 0 < R := div_pos (lt_min hr₁ hr₂) two_pos
  have hR₁ : R < r₁ := (div_lt_iff₀ two_pos).2 (by linarith [min_le_left r₁ r₂])
  have hR₂ : R < r₂ := (div_lt_iff₀ two_pos).2 (by linarith [min_le_right r₁ r₂])
  refine ⟨R, hR, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball hR₁).trans hball₁
  · rintro y ⟨z, hz, rfl⟩
    exact hball₂ (Metric.closedBall_subset_ball hR₂ hz)

/-- Every bordered-disc domain containing a point `p` can be given the structure of a
`BorderedDiscData` with pole `p`, using the preferred chart at `p`. -/
theorem exists_borderedDiscData_of_domain {U : Set X} (h : IsBorderedDiscDomain X U) {p : X}
    (hp : p ∈ U) :
    ∃ d : BorderedDiscData X, d.U = U ∧ d.p = p := by
  let e := chartAt ℂ p
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas p
  have hpsrc : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨R, hR, hball, hcoord⟩ := exists_closedBall_subset_of_mem_open hpsrc h.isOpen hp
  refine ⟨⟨U, h.isOpen, h.isPreconnected, h.isSimplyConnected, h.isCompact_closure,
    h.frontier_nonempty, h.localBarrier, e, he, e p, R / 2, R, by linarith, by linarith,
    hball, hcoord⟩, rfl, ?_⟩
  exact e.left_inv hpsrc

/-- A `BorderedDiscData` on a bordered-disc domain with a prescribed chart at the pole. -/
@[expose]
noncomputable def BorderedDiscData.ofChart {U : Set X} (h : IsBorderedDiscDomain X U) {p : X}
    (hp : p ∈ U) (e : OpenPartialHomeomorph X ℂ) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hpsrc : p ∈ e.source) : BorderedDiscData X :=
  let spec := exists_closedBall_subset_of_mem_open hpsrc h.isOpen hp
  let R := Classical.choose spec
  have hspec := Classical.choose_spec spec
  { U := U
    isOpen := h.isOpen
    isPreconnected := h.isPreconnected
    isSimplyConnected := h.isSimplyConnected
    isCompact_closure := h.isCompact_closure
    frontier_nonempty := h.frontier_nonempty
    localBarrier := h.localBarrier
    e := e
    he := he
    c := e p
    ρ := R / 2
    R := R
    hρ := by linarith [hspec.1]
    hρR := by linarith [hspec.1]
    hball := hspec.2.1
    hcoord := hspec.2.2 }

namespace BorderedDiscData

theorem ofChart_U {U : Set X} (h : IsBorderedDiscDomain X U) {p : X} (hp : p ∈ U)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hpsrc : p ∈ e.source) :
    (ofChart h hp e he hpsrc).U = U := rfl

theorem ofChart_p {U : Set X} (h : IsBorderedDiscDomain X U) {p : X} (hp : p ∈ U)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hpsrc : p ∈ e.source) :
    (ofChart h hp e he hpsrc).p = p := by
  change e.symm (e p) = p
  exact e.left_inv hpsrc

theorem ofChart_e {U : Set X} (h : IsBorderedDiscDomain X U) {p : X} (hp : p ∈ U)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hpsrc : p ∈ e.source) :
    (ofChart h hp e he hpsrc).e = e := rfl

theorem ofChart_c {U : Set X} (h : IsBorderedDiscDomain X U) {p : X} (hp : p ∈ U)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hpsrc : p ∈ e.source) :
    (ofChart h hp e he hpsrc).c = e p := rfl

end BorderedDiscData

/-- A **bordered-disc exhaustion** of a Riemann surface: an increasing sequence of bordered-disc
domains whose closures are nested and whose union is the whole surface, together with a base
point and a fixed chart at it. This is the explicit interface supplying the A3 exhaustion while
the bordered-surface theory is not yet merged. -/
structure BorderedDiscExhaustion (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] where
  /-- The exhausting domains. -/
  U : ℕ → Set X
  /-- Each stage is a bordered-disc domain. -/
  isBordered : ∀ n, IsBorderedDiscDomain X (U n)
  /-- The closures are nested strictly inside the next domain. -/
  nested : ∀ n, closure (U n) ⊆ U (n + 1)
  /-- The domains cover the surface. -/
  covering : ∀ x : X, ∃ n, x ∈ U n
  /-- The base point where the embeddings are normalized. -/
  basepoint : X
  /-- The base point lies in the first stage. -/
  basepoint_mem : basepoint ∈ U 0

namespace BorderedDiscExhaustion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  (E : BorderedDiscExhaustion X)

/-- The nestedness also gives inclusion of the domains themselves. -/
theorem monotone : Monotone E.U := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact subset_closure.trans (E.nested n)

theorem basepoint_mem_stage (n : ℕ) : E.basepoint ∈ E.U n := by
  induction n with
  | zero => exact E.basepoint_mem
  | succ n ih => exact E.monotone (Nat.le_succ n) ih

/-- The fixed chart at the base point: the preferred chart of the surface at `E.basepoint`. -/
@[expose]
def chart : OpenPartialHomeomorph X ℂ :=
  chartAt ℂ E.basepoint

theorem chart_mem : E.chart ∈ maximalAtlas 𝓘(ℂ) 1 X :=
  chart_mem_maximalAtlas E.basepoint

theorem basepoint_mem_source : E.basepoint ∈ E.chart.source :=
  mem_chart_source ℂ E.basepoint

/-- The `BorderedDiscData` structure on the `n`-th stage, with pole at the base point. -/
noncomputable def stageData (n : ℕ) : BorderedDiscData X :=
  BorderedDiscData.ofChart (E.isBordered n) (E.basepoint_mem_stage n) E.chart E.chart_mem
    E.basepoint_mem_source

theorem stageData_U (n : ℕ) : (E.stageData n).U = E.U n :=
  BorderedDiscData.ofChart_U _ _ _ _ _

theorem stageData_p (n : ℕ) : (E.stageData n).p = E.basepoint :=
  BorderedDiscData.ofChart_p _ _ _ _ _

theorem stageData_e (n : ℕ) : (E.stageData n).e = E.chart :=
  BorderedDiscData.ofChart_e _ _ _ _ _

theorem stageData_c (n : ℕ) : (E.stageData n).c = E.chart E.basepoint :=
  BorderedDiscData.ofChart_c _ _ _ _ _

end BorderedDiscExhaustion

/-! ### Normalizing the derivative at the pole -/

namespace BorderedDiscData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  (d : BorderedDiscData X)

/-- The preferred chart at the pole of a bordered-disc datum, viewed as a chart of the open
subset `U`. -/
noncomputable abbrev poleChart : OpenPartialHomeomorph ↥d.U ℂ :=
  chartAt ℂ ⟨d.p, d.p_mem⟩

/-- The chart representative of the Green factor around its pole. -/
noncomputable abbrev poleChartRep : ℂ → ℂ :=
  fun z => d.greenFactor (d.poleChart.symm z)

/-- The derivative of the Green factor at the pole, in the preferred chart of the open subset. -/
noncomputable abbrev poleDerivative : ℂ :=
  deriv d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩)

theorem analyticAt_poleChartRep :
    AnalyticAt ℂ d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩) := by
  have hf : ∀ᶠ y in 𝓝 (⟨d.p, d.p_mem⟩ : ↥d.U),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) d.greenFactor y :=
    Filter.Eventually.of_forall d.greenFactor_mdifferentiable
  have h := TauCeti.analyticAt_chartAt_comp_comp_chartAt_symm
    (f := d.greenFactor) (x := ⟨d.p, d.p_mem⟩) hf
  simpa only [poleChartRep, poleChart, greenFactor_p, chartAt_self_eq,
    OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq] using h

theorem poleDerivative_ne_zero : d.poleDerivative ≠ 0 := by
  have hnat : analyticOrderNatAt d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩) = 1 := by
    have := d.greenFactor_localMultiplicity
    rw [localMultiplicity_def] at this
    simpa only [poleChartRep, poleChart, greenFactor_p, chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, sub_zero]
      using this
  have hord : analyticOrderAt d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩) = 1 := by
    have hne : analyticOrderAt d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩) ≠ ⊤ := by
      intro htop
      have hnat' : (analyticOrderAt d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩)).toNat = 1 := hnat
      rw [htop] at hnat'
      simp at hnat'
    have hcast := Nat.cast_analyticOrderNatAt hne
    rw [hnat] at hcast
    simpa using hcast.symm
  have hval0 : d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩) = 0 := by
    rw [poleChartRep, d.poleChart.left_inv (mem_chart_source ℂ _)]
    exact d.greenFactor_p
  have hsub : (fun z => d.poleChartRep z - d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩)) =
      d.poleChartRep := by
    funext z
    rw [hval0, sub_zero]
  have hiff := d.analyticAt_poleChartRep.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
  rw [hsub] at hiff
  exact hiff.mp hord

/-- The unit rotation making the derivative of the Green factor at the pole positive real. -/
noncomputable def poleRotation : ℂ :=
  (‖d.poleDerivative‖ : ℂ) / d.poleDerivative

theorem poleRotation_norm : ‖d.poleRotation‖ = 1 := by
  rw [poleRotation, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr d.poleDerivative_ne_zero)]

theorem poleRotation_mul_derivative :
    d.poleRotation * d.poleDerivative = (‖d.poleDerivative‖ : ℂ) := by
  rw [poleRotation, div_mul_cancel₀ _ d.poleDerivative_ne_zero]

/-- The Green factor rotated so that its derivative at the pole is positive real. -/
noncomputable def normalizedFactor : ↥d.U → ℂ :=
  fun x => d.poleRotation * d.greenFactor x

theorem normalizedFactor_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) d.normalizedFactor := by
  intro x
  exact (mdifferentiableAt_const (c := d.poleRotation)).mul (d.greenFactor_mdifferentiable x)

@[simp]
theorem normalizedFactor_p : d.normalizedFactor ⟨d.p, d.p_mem⟩ = 0 := by
  rw [normalizedFactor, greenFactor_p, mul_zero]

theorem normalizedFactor_norm {x : ↥d.U} (hx : x ≠ ⟨d.p, d.p_mem⟩) :
    ‖d.normalizedFactor x‖ = d.greenModulus x.val := by
  rw [normalizedFactor, norm_mul, d.poleRotation_norm, one_mul, d.greenFactor_norm hx]

theorem normalizedFactor_norm_lt_one (x : ↥d.U) : ‖d.normalizedFactor x‖ < 1 := by
  rw [normalizedFactor, norm_mul, d.poleRotation_norm, one_mul]
  exact d.greenFactor_norm_lt_one x

theorem normalizedFactor_mem_unitDisc (x : ↥d.U) : d.normalizedFactor x ∈ unitDiscOpens := by
  simpa [unitDiscOpens, Metric.mem_ball, dist_zero_right] using d.normalizedFactor_norm_lt_one x

theorem normalizedFactor_injective : Function.Injective d.normalizedFactor := by
  intro x y h
  have hmul : d.greenFactor x = d.greenFactor y := by
    have hu : d.poleRotation ≠ 0 := by
      intro h0
      have := d.poleRotation_norm
      rw [h0, norm_zero] at this
      norm_num at this
    exact mul_left_cancel₀ hu h
  have hmap : d.greenFactorMap x = d.greenFactorMap y := Subtype.ext hmul
  exact d.greenFactorMap_bijective.1 hmap

theorem normalizedFactor_chart_deriv :
    deriv (fun z => d.normalizedFactor (d.poleChart.symm z)) (d.poleChart ⟨d.p, d.p_mem⟩) =
      (‖d.poleDerivative‖ : ℂ) := by
  have hfun : (fun z => d.normalizedFactor (d.poleChart.symm z)) =
      fun z => d.poleRotation * d.poleChartRep z := by
    funext z
    rfl
  rw [hfun]
  have hderiv : HasDerivAt (fun z => d.poleRotation * d.poleChartRep z)
      (d.poleRotation * deriv d.poleChartRep (d.poleChart ⟨d.p, d.p_mem⟩))
      (d.poleChart ⟨d.p, d.p_mem⟩) :=
    d.analyticAt_poleChartRep.differentiableAt.hasDerivAt.const_mul d.poleRotation
  rw [hderiv.deriv, d.poleRotation_mul_derivative]

theorem normalizedFactor_chart_deriv_pos :
    (0 : ℝ) < ‖d.poleDerivative‖ :=
  norm_pos_iff.mpr d.poleDerivative_ne_zero

end BorderedDiscData

end TauCeti.RiemannSurface

end

end
