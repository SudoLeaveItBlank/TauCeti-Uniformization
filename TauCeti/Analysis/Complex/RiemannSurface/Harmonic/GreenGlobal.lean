/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenSection
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
public import TauCeti.Analysis.Analytic.Order
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# A global holomorphic factor of the Green function

The local holomorphic factors of `exp (-2π G)` form a covering over the punctured domain
`U \ {p}`. This file turns the continuous section of that covering, constructed by
`TauCeti.RiemannSurface.greenFunction_exists_section_punctured`, into a holomorphic function on
`U` with a simple zero at the pole and modulus `exp (-2π G)` away from it. Near the pole, the
section agrees with a unit multiple of the local factor at the pole; this extends the factor
across the pole and identifies its zero there as simple.

## Main declarations

* `TauCeti.RiemannSurface.greenFunction_exists_global_holomorphic_factor`: the Green function
  `exp (-2π G)` of a simply connected domain has a global holomorphic factor `f` on `U` with a
  simple zero at the pole and modulus `exp (-2π G)` on `U \ {p}`.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

/-- On a preconnected set carrying a local factor, a continuous section of the local-factor covering
is the graph of a unit multiple of that factor. -/
private lemma eqOn_const_mul_of_section {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) 1 B] {ρ : B → ℝ} (hρ : ∀ x, 0 < ρ x)
    (hcover : IsCoveringMap (LocalFactorSpace.proj (ρ := ρ)))
    {s : C(B, LocalFactorSpace ρ)}
    (hproj : LocalFactorSpace.proj ∘ s = id)
    {f : B → ℂ} {V : Set B} (hf : IsLocalFactor ρ f V) (hVpre : IsPreconnected V)
    {x₀ : B} (hx₀ : x₀ ∈ V) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ V, LocalFactorSpace.value (s x) = c * f x := by
  classical
  have hfx₀ : f x₀ ≠ 0 := hf.nonzero hρ hx₀
  have hsx₀ : ‖LocalFactorSpace.value (s x₀)‖ = ρ x₀ := by
    have h := (s x₀).property
    have hp : (s x₀).val.fst = x₀ := congrFun hproj x₀
    rw [hp] at h
    simpa [LocalFactorSpace.value] using h
  let c : ℂ := LocalFactorSpace.value (s x₀) / f x₀
  have hc : ‖c‖ = 1 := by
    rw [show c = LocalFactorSpace.value (s x₀) / f x₀ from rfl, norm_div, hsx₀,
      hf.norm_eq x₀ hx₀, div_self (hρ x₀).ne']
  have hf' : IsLocalFactor ρ (fun x => c * f x) V := hf.const_mul hc
  let g₂ : B → LocalFactorSpace ρ := fun x => if hx : x ∈ V then hf'.graph ⟨x, hx⟩ else s x
  have hg₂cont : ContinuousOn g₂ V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : V.domRestrict g₂ = hf'.graph := by
      funext x
      dsimp only [Set.domRestrict, g₂]
      rw [dite_eq_left x.property]
    rw [hcomp]
    exact LocalFactorSpace.continuous_graph hρ hf'
  have hproj₂ : V.EqOn (LocalFactorSpace.proj ∘ s) (LocalFactorSpace.proj ∘ g₂) := by
    intro x hx
    have hg₂x : LocalFactorSpace.proj (g₂ x) = x := by
      dsimp only [g₂]
      rw [dite_eq_left hx]
      exact LocalFactorSpace.proj_graph hf' ⟨x, hx⟩
    rw [Function.comp_apply, Function.comp_apply, hg₂x]
    exact congrFun hproj x
  have hx₀eq : s x₀ = g₂ x₀ := by
    have hg₂x₀ : g₂ x₀ = hf'.graph ⟨x₀, hx₀⟩ := by simp [g₂, hx₀]
    apply LocalFactorSpace.ext
    · rw [hg₂x₀, LocalFactorSpace.proj_graph]
      exact congrFun hproj x₀
    · rw [hg₂x₀]
      simp only [LocalFactorSpace.value_graph]
      dsimp only [c]
      field_simp [hfx₀]
  have heq := hcover.eqOn_of_comp_eqOn hVpre s.continuous.continuousOn hg₂cont hproj₂ hx₀ hx₀eq
  refine ⟨c, hc, fun x hx => ?_⟩
  have hval := congrArg LocalFactorSpace.value (heq hx)
  simpa [g₂, hx, LocalFactorSpace.value, IsLocalFactor.graph] using hval

/-! ### The bordered-disc interface -/

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A coordinate ball around the pole contained in an open neighbourhood of the pole. -/
private lemma exists_coordBall_subset_of_open {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {V : Set X} (hVopen : IsOpen V)
    (hpV : e.symm c ∈ V) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ Metric.closedBall c r ⊆ e.target ∧ coordBall e c r ⊆ V := by
  have hcR : c ∈ Metric.closedBall c R := Metric.mem_closedBall_self hR.le
  have hp_src : e.symm c ∈ e.source := e.map_target (hball hcR)
  have hc_image : c ∈ e '' (V ∩ e.source) :=
    ⟨e.symm c, ⟨hpV, hp_src⟩, e.right_inv (hball hcR)⟩
  have hImageOpen : IsOpen (e '' (V ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hVopen.inter e.open_source) inter_subset_right
  obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.isOpen_iff.1 hImageOpen c hc_image
  let r : ℝ := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (by linarith)
  have hrR : r ≤ R := (min_le_right _ _).trans (by linarith)
  refine ⟨r, hr, hrR, (Metric.closedBall_subset_closedBall hrR).trans hball, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  rcases hr₀sub (Metric.ball_subset_ball (min_le_left _ _) hz) with ⟨y₀, hy₀, hyz⟩
  have : e.symm z = y₀ := by rw [← hyz, e.left_inv hy₀.2]
  rw [this]
  exact hy₀.1

/-- The data of a bordered-disc domain in a Riemann surface: a relatively compact, preconnected
and simply connected open set `U` with compact closure, nonempty frontier, and a local barrier at
every frontier point, together with a coordinate chart around a chosen pole and a closed coordinate
ball inside `U`. This is the explicit interface supplying the bordered-disc hypotheses while the
bordered-surface theory (A3) is not yet merged. -/
structure BorderedDiscData (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] where
  /-- The underlying open subset. -/
  U : Set X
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
  /-- The chart around the chosen pole. -/
  e : OpenPartialHomeomorph X ℂ
  /-- The chart belongs to the maximal atlas. -/
  he : e ∈ maximalAtlas 𝓘(ℂ) 1 X
  /-- The coordinate of the chosen pole. -/
  c : ℂ
  /-- The auxiliary radius parameter of the Green function. -/
  ρ : ℝ
  /-- The coordinate-ball radius. -/
  R : ℝ
  /-- The auxiliary radius is positive. -/
  hρ : 0 < ρ
  /-- The auxiliary radius is smaller than the coordinate-ball radius. -/
  hρR : ρ < R
  /-- A closed coordinate ball around the pole lies in the chart target. -/
  hball : Metric.closedBall c R ⊆ e.target
  /-- The closed coordinate ball around the pole lies in the domain. -/
  hcoord : e.symm '' Metric.closedBall c R ⊆ U

namespace BorderedDiscData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- The pole of the Green function, as a point of `X`. -/
abbrev p (d : BorderedDiscData X) : X := d.e.symm d.c

/-- The pole lies in the domain. -/
theorem p_mem (d : BorderedDiscData X) : d.p ∈ d.U :=
  d.hcoord ⟨d.c, Metric.mem_closedBall_self (d.hρ.trans d.hρR).le, rfl⟩

variable [T2Space X]

omit [T2Space X] in
/-- The complex manifold structure on the open domain `d.U`. -/
instance instChartedSpaceDomain (d : BorderedDiscData X) : ChartedSpace ℂ ↥d.U :=
  inferInstanceAs (ChartedSpace ℂ ↥(⟨d.U, d.isOpen⟩ : Opens X))

omit [T2Space X] in
/-- The complex analytic manifold structure on the open domain `d.U`. -/
instance instIsManifoldDomain (d : BorderedDiscData X) : IsManifold 𝓘(ℂ) 1 ↥d.U :=
  inferInstanceAs (IsManifold 𝓘(ℂ) 1 ↥(⟨d.U, d.isOpen⟩ : Opens X))

/-- The Green function of the bordered-disc domain with pole `d.p`. -/
noncomputable abbrev green (d : BorderedDiscData X) : X → ℝ :=
  greenFunction d.isOpen d.isPreconnected d.he d.hρ d.hρR d.hball d.hcoord
    d.isCompact_closure d.localBarrier d.frontier_nonempty

/-- The modulus `exp (-2π G)` of the Green function on the domain. -/
noncomputable abbrev greenModulus (d : BorderedDiscData X) : X → ℝ :=
  fun x => Real.exp (-(2 * Real.pi * d.green x))

omit [T2Space X] in
/-- The domain with the pole removed. -/
abbrev punctured (d : BorderedDiscData X) : Opens ↥d.U :=
  puncturedOpens ⟨d.U, d.isOpen⟩ ⟨d.p, d.p_mem⟩

/-- The local-factor covering of `exp (-2π G)` over the punctured domain. -/
abbrev factorCover (d : BorderedDiscData X) : Type _ :=
  LocalFactorSpace (X := ↥d.punctured)
    (puncturedPullback ⟨d.U, d.isOpen⟩ ⟨d.p, d.p_mem⟩ d.greenModulus)

instance instTopologicalSpaceFactorCover (d : BorderedDiscData X) :
    TopologicalSpace d.factorCover :=
  inferInstanceAs (TopologicalSpace (LocalFactorSpace
    (X := ↥(puncturedOpens ⟨d.U, d.isOpen⟩ ⟨d.p, d.p_mem⟩))
    (puncturedPullback ⟨d.U, d.isOpen⟩ ⟨d.p, d.p_mem⟩ d.greenModulus)))

/-- The local-factor covering of the punctured Green domain is a covering map. -/
private lemma isCoveringMap_factorCover (d : BorderedDiscData X) :
    IsCoveringMap (LocalFactorSpace.proj (X := ↥d.punctured)
      (ρ := puncturedPullback ⟨d.U, d.isOpen⟩ ⟨d.p, d.p_mem⟩ d.greenModulus)) := by
  simpa only [BorderedDiscData.punctured, BorderedDiscData.greenModulus,
    BorderedDiscData.green, BorderedDiscData.p] using
    (greenFunction_isCoveringMap_punctured d.isOpen d.isPreconnected d.he d.hρ d.hρR
      d.hball d.hcoord d.isCompact_closure d.localBarrier d.frontier_nonempty)

/-- The function on `U` determined by a continuous section of the punctured local-factor covering,
with value `0` at the pole. -/
@[expose] def sectionFactor (d : BorderedDiscData X)
    (s : C(↥d.punctured, d.factorCover)) : ↥d.U → ℂ :=
  by
    classical
    exact fun x => if hx : x = ⟨d.p, d.p_mem⟩ then 0 else LocalFactorSpace.value (s ⟨x, hx⟩)

/-- The section factor vanishes at the pole. -/
@[simp]
theorem sectionFactor_p (d : BorderedDiscData X) (s : C(↥d.punctured, d.factorCover)) :
    d.sectionFactor s ⟨d.p, d.p_mem⟩ = 0 := by
  simp [sectionFactor]

/-- Away from the pole, the section factor is the value of the section. -/
theorem sectionFactor_of_ne (d : BorderedDiscData X) (s : C(↥d.punctured, d.factorCover))
    {x : ↥d.U} (hx : x ≠ ⟨d.p, d.p_mem⟩) :
    d.sectionFactor s x = LocalFactorSpace.value (s ⟨x, hx⟩) := by
  simp [sectionFactor, hx]

/-- Away from the pole, the modulus of the section factor is `exp (-2π G)`. -/
theorem sectionFactor_norm (d : BorderedDiscData X) (s : C(↥d.punctured, d.factorCover))
    (hproj : LocalFactorSpace.proj ∘ s = id)
    {x : ↥d.U} (hx : x ≠ ⟨d.p, d.p_mem⟩) :
    ‖d.sectionFactor s x‖ = d.greenModulus x.val := by
  rw [sectionFactor_of_ne d s hx]
  have hp : (s ⟨x, hx⟩).val.fst = ⟨x, hx⟩ := by
    simpa [LocalFactorSpace.proj] using congrFun hproj ⟨x, hx⟩
  have h := (s ⟨x, hx⟩).property
  rw [hp] at h
  simpa only [LocalFactorSpace.value, puncturedPullback, puncturedIncl, Function.comp_apply,
    Subtype.coe_mk] using h

/-- Away from the pole, the section factor does not vanish. -/
theorem sectionFactor_ne_zero (d : BorderedDiscData X) (s : C(↥d.punctured, d.factorCover))
    (hproj : LocalFactorSpace.proj ∘ s = id)
    {x : ↥d.U} (hx : x ≠ ⟨d.p, d.p_mem⟩) : d.sectionFactor s x ≠ 0 := by
  intro hzero
  have h := d.sectionFactor_norm s hproj hx
  rw [hzero, norm_zero] at h
  exact (Real.exp_pos _).ne' h.symm

variable (d : BorderedDiscData X)

private lemma exists_localFactor_sectionFactor_eq {s : C(↥d.punctured, d.factorCover)}
    (hproj : LocalFactorSpace.proj ∘ s = id) {x : ↥d.U} (hx : x ≠ ⟨d.p, d.p_mem⟩) :
    ∃ (f₀ : X → ℂ) (W : Set X) (c : ℂ),
      IsOpen W ∧ x.val ∈ W ∧ (∀ y ∈ W, y ≠ d.p) ∧
      IsLocalFactor d.greenModulus f₀ W ∧
      ∀ y : ↥d.U, y.val ∈ W → y ≠ ⟨d.p, d.p_mem⟩ →
        d.sectionFactor s y = c * f₀ y.val := by
  classical
  let Uo : Opens X := ⟨d.U, d.isOpen⟩
  let pU : Uo := ⟨d.p, d.p_mem⟩
  have hxU : x.val ∈ d.U := x.property
  have hxne : x.val ≠ d.p := by
    intro h
    exact hx (Subtype.ext h)
  obtain ⟨V₀, hV₀open, hxV₀, hV₀sub, f₀, hf₀md, hf₀norm⟩ :=
    greenFunction_exists_local_holomorphic_factor d.isOpen d.isPreconnected d.he d.hρ d.hρR
      d.hball d.hcoord d.isCompact_closure d.localBarrier d.frontier_nonempty hxU hxne
  have hf₀ : IsLocalFactor d.greenModulus f₀ V₀ := by
    refine ⟨hV₀open, hf₀md, fun y hy => ?_⟩
    simpa only [BorderedDiscData.greenModulus, BorderedDiscData.green] using hf₀norm hy
  obtain ⟨W, hWopen, hxW, hWpre, hWV₀⟩ := hf₀.exists_preconnected_subset hxV₀
  have hWU : W ⊆ d.U := fun y hy => (hV₀sub (hWV₀ hy)).1
  have hWp : ∀ y ∈ W, y ≠ d.p := fun y hy => by
    simpa [BorderedDiscData.p] using (hV₀sub (hWV₀ hy)).2
  have hWBpre : IsPreconnected (puncturedIncl Uo pU ⁻¹' W) :=
    isPreconnected_preimage_puncturedIncl Uo pU hWpre hWU hWp
  have hfB : IsLocalFactor (puncturedPullback Uo pU d.greenModulus)
      (f₀ ∘ puncturedIncl Uo pU) (puncturedIncl Uo pU ⁻¹' W) :=
    (hf₀.mono hWopen hWV₀).comp_puncturedIncl Uo pU
  have hcover : IsCoveringMap (LocalFactorSpace.proj (X := ↥d.punctured)
      (ρ := puncturedPullback Uo pU d.greenModulus)) := isCoveringMap_factorCover d
  have hρB : ∀ z, 0 < puncturedPullback Uo pU d.greenModulus z := fun _ => Real.exp_pos _
  let z₀ : ↥d.punctured := ⟨x, hx⟩
  obtain ⟨c, _, hEq⟩ := eqOn_const_mul_of_section hρB hcover hproj hfB hWBpre (x₀ := z₀) hxW
  refine ⟨f₀, W, c, hWopen, hxW, hWp, hf₀.mono hWopen hWV₀, ?_⟩
  intro y hyW hyne
  rw [sectionFactor_of_ne d s hyne]
  have hyW' : y.val ∈ W := hyW
  have h := hEq ⟨y, hyne⟩ (show (⟨y, hyne⟩ : ↥d.punctured) ∈ puncturedIncl Uo pU ⁻¹' W from hyW')
  simpa only [Function.comp_apply, puncturedIncl, Subtype.coe_mk] using h

/-- **Local holomorphy away from the pole.** At every point of the punctured domain, the section
factor agrees near the point with a holomorphic function obtained from a local factor on `X`. -/
private lemma sectionFactor_eventuallyEq_localFactor {s : C(↥d.punctured, d.factorCover)}
    (hproj : LocalFactorSpace.proj ∘ s = id) {x : ↥d.U} (hx : x ≠ ⟨d.p, d.p_mem⟩) :
    ∃ (f : ↥d.U → ℂ) (V : Set ↥d.U), IsOpen V ∧ x ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V ∧ (∀ y ∈ V, y ≠ ⟨d.p, d.p_mem⟩) ∧
      ∀ᶠ y in 𝓝 x, d.sectionFactor s y = f y := by
  obtain ⟨f₀, W, c, hWopen, hxW, hWp, hf₀W, hEq⟩ :=
    exists_localFactor_sectionFactor_eq d hproj hx
  let V : Set ↥d.U := Subtype.val ⁻¹' W
  have hVopen : IsOpen V := hWopen.preimage continuous_subtypeVal
  have hxV : x ∈ V := hxW
  have hVne : ∀ y ∈ V, y ≠ ⟨d.p, d.p_mem⟩ := by
    intro y hy hyeq
    have hmem : y.val ∈ W := hy
    rw [hyeq] at hmem
    exact hWp d.p hmem rfl
  let f : ↥d.U → ℂ := fun y => c * f₀ y.val
  have hfmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f V := by
    intro y hy
    have hf₀at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₀ y.val :=
      hf₀W.mdifferentiableOn.mdifferentiableAt (hWopen.mem_nhds (show y.val ∈ W from hy))
    have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : ↥d.U → X) y :=
      (contMDiff_subtypeVal (U := ⟨d.U, d.isOpen⟩) (n := 1)).mdifferentiableAt one_ne_zero
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ↥d.U => f₀ z.val) y :=
      hf₀at.comp y hval
    exact ((mdifferentiableAt_const (c := c)).mul hcomp).mdifferentiableWithinAt
  refine ⟨f, V, hVopen, hxV, hfmd, hVne, ?_⟩
  filter_upwards [hVopen.mem_nhds hxV] with y hy
  have hyne : y ≠ ⟨d.p, d.p_mem⟩ := hVne y hy
  exact hEq y hy hyne

private lemma sectionFactor_eq_const_mul_on_coordBall {s : C(↥d.punctured, d.factorCover)}
    {r : ℝ} {c₀ : ℂ} {fp : X → ℂ} (hfpp : fp d.p = 0)
    (hEq : ∀ z ∈ puncturedIncl (⟨d.U, d.isOpen⟩ : Opens X) ⟨d.p, d.p_mem⟩ ⁻¹'
        (coordBall d.e d.c r \ {d.p}),
      LocalFactorSpace.value (s z) =
        c₀ * fp (puncturedIncl (⟨d.U, d.isOpen⟩ : Opens X) ⟨d.p, d.p_mem⟩ z)) :
    ∀ y : ↥d.U, y.val ∈ coordBall d.e d.c r → d.sectionFactor s y = c₀ * fp y.val := by
  intro y hyW
  by_cases hyp : y = ⟨d.p, d.p_mem⟩
  · subst hyp
    rw [sectionFactor_p, hfpp, mul_zero]
  · rw [sectionFactor_of_ne d s hyp]
    have hyvalne : y.val ≠ d.p := fun h => hyp (Subtype.ext h)
    have hmem : (⟨y, hyp⟩ : ↥d.punctured) ∈
        puncturedIncl (⟨d.U, d.isOpen⟩ : Opens X) ⟨d.p, d.p_mem⟩ ⁻¹'
          (coordBall d.e d.c r \ {d.p}) := ⟨hyW, hyvalne⟩
    have h := hEq ⟨y, hyp⟩ hmem
    simpa only [Function.comp_apply, puncturedIncl, Subtype.coe_mk] using h

/-- **Matching the pole factor.** On a coordinate ball around the pole, the section factor is a
unit multiple of a local holomorphic factor that extends across the pole with a simple zero. -/
private lemma sectionFactor_eq_pole_factor_near {s : C(↥d.punctured, d.factorCover)}
    (hproj : LocalFactorSpace.proj ∘ s = id) :
    ∃ (r : ℝ) (c₀ : ℂ) (fp gp : X → ℂ),
      0 < r ∧ r ≤ d.R ∧ Metric.closedBall d.c r ⊆ d.e.target ∧ ‖c₀‖ = 1 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) fp (coordBall d.e d.c r) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) gp (coordBall d.e d.c r) ∧
      gp d.p ≠ 0 ∧ fp d.p = 0 ∧
      EqOn fp (fun y => (d.e y - d.c) * gp y) (coordBall d.e d.c r) ∧
      ∀ y : ↥d.U, y.val ∈ coordBall d.e d.c r →
        d.sectionFactor s y = c₀ * fp y.val := by
  classical
  let Uo : Opens X := ⟨d.U, d.isOpen⟩
  let pU : Uo := ⟨d.p, d.p_mem⟩
  have hR : 0 < d.R := d.hρ.trans d.hρR
  obtain ⟨V, hVopen, hpV, hVsub, fp, gp, hfpmd, hgpmd, hgpne, hfpp, hfpeq, hfpnorm⟩ :=
    greenFunction_exists_holomorphic_factor_at_pole d.isOpen d.isPreconnected d.he d.hρ d.hρR
      d.hball d.hcoord d.isCompact_closure d.localBarrier d.frontier_nonempty
  obtain ⟨r, hr, hrR, hballr, hcoordV⟩ :=
    exists_coordBall_subset_of_open hR d.hball hVopen hpV
  let W : Set X := coordBall d.e d.c r
  let Wm : Set X := W \ {d.p}
  have hWopen : IsOpen W := isOpen_coordBall hballr
  have hWmopen : IsOpen Wm := hWopen.sdiff isClosed_singleton
  have hWmU : Wm ⊆ d.U := fun y hy => hVsub (hcoordV hy.1)
  have hWmp : ∀ y ∈ Wm, y ≠ d.p := fun y hy => hy.2
  have hWmpre : IsPreconnected Wm := by
    have hpath : IsPathConnected (coordBall d.e d.c r \ {d.e.symm d.c}) :=
      isPathConnected_coordBall_sdiff_singleton (e := d.e) (c := d.c) (r := r) hr hballr
    simpa only [Wm, W, BorderedDiscData.p] using hpath.isConnected.isPreconnected
  have hfpmdW : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) fp W :=
    hfpmd.mono (fun y hy => hcoordV hy)
  have hgpmdW : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) gp W :=
    hgpmd.mono (fun y hy => hcoordV hy)
  have hfpeqW : EqOn fp (fun y => (d.e y - d.c) * gp y) W := fun y hy => hfpeq (hcoordV hy)
  have hfPm : IsLocalFactor d.greenModulus fp Wm := by
    refine ⟨hWmopen, hfpmdW.mono (fun y hy => hy.1), fun y hy => ?_⟩
    have h := hfpnorm (show y ∈ V \ {d.p} from ⟨hcoordV hy.1, hy.2⟩)
    simpa only [BorderedDiscData.greenModulus, BorderedDiscData.green] using h
  have hfB : IsLocalFactor (puncturedPullback Uo pU d.greenModulus)
      (fp ∘ puncturedIncl Uo pU) (puncturedIncl Uo pU ⁻¹' Wm) :=
    hfPm.comp_puncturedIncl Uo pU
  have hWBpre : IsPreconnected (puncturedIncl Uo pU ⁻¹' Wm) :=
    isPreconnected_preimage_puncturedIncl Uo pU hWmpre hWmU hWmp
  have hcover : IsCoveringMap (LocalFactorSpace.proj (X := ↥d.punctured)
      (ρ := puncturedPullback Uo pU d.greenModulus)) := isCoveringMap_factorCover d
  have hρB : ∀ z, 0 < puncturedPullback Uo pU d.greenModulus z := fun _ => Real.exp_pos _
  have hWmne : Wm.Nonempty := by
    have hpath : IsPathConnected (coordBall d.e d.c r \ {d.e.symm d.c}) :=
      isPathConnected_coordBall_sdiff_singleton (e := d.e) (c := d.c) (r := r) hr hballr
    simpa only [Wm, W, BorderedDiscData.p] using hpath.isConnected.nonempty
  obtain ⟨y₀, hy₀⟩ := hWmne
  let z₀ : ↥d.punctured :=
    ⟨⟨y₀, hWmU hy₀⟩, fun h => hWmp y₀ hy₀ (congrArg Subtype.val h)⟩
  have hz₀ : z₀ ∈ puncturedIncl Uo pU ⁻¹' Wm := hy₀
  obtain ⟨c₀, hc₀, hEq⟩ := eqOn_const_mul_of_section hρB hcover hproj hfB hWBpre hz₀
  refine ⟨r, c₀, fp, gp, hr, hrR, hballr, hc₀, hfpmdW, hgpmdW, hgpne, hfpp, hfpeqW, ?_⟩
  refine sectionFactor_eq_const_mul_on_coordBall d hfpp ?_
  simpa only [Uo, pU, W, Wm, Function.comp_apply] using hEq

/-- The section factor is holomorphic on the entire domain `U`. -/
private lemma sectionFactor_mdifferentiable {s : C(↥d.punctured, d.factorCover)}
    (hproj : LocalFactorSpace.proj ∘ s = id) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (d.sectionFactor s) := by
  intro x
  by_cases hx : x = ⟨d.p, d.p_mem⟩
  · subst hx
    obtain ⟨r, c₀, fp, _, hr, _, hballr, _, hfpmd, _, _, _, _, hEq⟩ :=
      sectionFactor_eq_pole_factor_near d hproj
    let h : ↥d.U → ℂ := fun y => c₀ * fp y.val
    have hpW : (⟨d.p, d.p_mem⟩ : ↥d.U).val ∈ coordBall d.e d.c r :=
      ⟨d.c, Metric.mem_ball_self hr, rfl⟩
    have hfp_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) fp (⟨d.p, d.p_mem⟩ : ↥d.U).val :=
      hfpmd.mdifferentiableAt ((isOpen_coordBall hballr).mem_nhds hpW)
    have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : ↥d.U → X) ⟨d.p, d.p_mem⟩ :=
      (contMDiff_subtypeVal (U := ⟨d.U, d.isOpen⟩) (n := 1)).mdifferentiableAt one_ne_zero
    have hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h ⟨d.p, d.p_mem⟩ :=
      (mdifferentiableAt_const (c := c₀)).mul (hfp_at.comp _ hval)
    refine hh.congr_of_eventuallyEq ?_
    have hmem : (⟨d.p, d.p_mem⟩ : ↥d.U) ∈ Subtype.val ⁻¹' coordBall d.e d.c r := hpW
    filter_upwards [((isOpen_coordBall hballr).preimage continuous_subtypeVal).mem_nhds hmem]
      with y hy
    exact hEq y hy
  · obtain ⟨f, V, hVopen, hxV, hfmd, _, hev⟩ :=
      sectionFactor_eventuallyEq_localFactor d hproj hx
    exact (hfmd.mdifferentiableAt (hVopen.mem_nhds hxV)).congr_of_eventuallyEq hev

/-- The extension of the section factor to all of `X`, by zero outside `U`. -/
private noncomputable def extendSectionFactor (d : BorderedDiscData X)
    (s : C(↥d.punctured, d.factorCover)) : X → ℂ := by
  classical
  exact fun x => if hx : x ∈ d.U then d.sectionFactor s ⟨x, hx⟩ else 0

private lemma extendSectionFactor_of_mem (d : BorderedDiscData X)
    (s : C(↥d.punctured, d.factorCover)) {x : X} (hx : x ∈ d.U) :
    d.extendSectionFactor s x = d.sectionFactor s ⟨x, hx⟩ := by
  simp [extendSectionFactor, hx]

private lemma extendSectionFactor_eq_pole_on_coordBall {s : C(↥d.punctured, d.factorCover)}
    {r : ℝ} {c₀ : ℂ} {fp : X → ℂ} (hrR : r ≤ d.R)
    (hEq : ∀ y : ↥d.U, y.val ∈ coordBall d.e d.c r → d.sectionFactor s y = c₀ * fp y.val) :
    ∀ z ∈ coordBall d.e d.c r, d.extendSectionFactor s z = c₀ * fp z := by
  have hU : coordBall d.e d.c r ⊆ d.U := by
    rintro y ⟨z, hz, rfl⟩
    exact d.hcoord ⟨z, Metric.closedBall_subset_closedBall hrR
      (Metric.ball_subset_closedBall hz), rfl⟩
  intro z hz
  rw [show d.extendSectionFactor s z = d.sectionFactor s ⟨z, hU hz⟩ from by
    simp [extendSectionFactor, hU hz]]
  exact hEq ⟨z, hU hz⟩ hz

private lemma eventuallyEq_extendSectionFactor_chart {s : C(↥d.punctured, d.factorCover)}
    {r : ℝ} {c₀ : ℂ} {fp gp : X → ℂ} (hr : 0 < r)
    (hballr : Metric.closedBall d.c r ⊆ d.e.target)
    (hfpeq : EqOn fp (fun y => (d.e y - d.c) * gp y) (coordBall d.e d.c r))
    (hfXeq : ∀ z ∈ coordBall d.e d.c r, d.extendSectionFactor s z = c₀ * fp z) :
    (fun z => d.extendSectionFactor s (d.e.symm z) - d.extendSectionFactor s d.p) =ᶠ[𝓝 (d.e d.p)]
      fun z => c₀ * (gp ∘ d.e.symm) z * (z - d.e d.p) := by
  have hc_eq : d.e d.p = d.c := by
    change d.e (d.e.symm d.c) = d.c
    exact d.e.right_inv (hballr (Metric.mem_closedBall_self hr.le))
  filter_upwards [Metric.ball_mem_nhds (d.e d.p) hr] with z hz
  rw [hc_eq] at hz
  have hzT : z ∈ d.e.target := hballr (Metric.ball_subset_closedBall hz)
  have hsymmW : d.e.symm z ∈ coordBall d.e d.c r := ⟨z, hz, rfl⟩
  have hfpz : fp (d.e.symm z) = (z - d.c) * gp (d.e.symm z) := by
    have h := hfpeq hsymmW
    simpa [d.e.right_inv hzT] using h
  rw [hfXeq _ hsymmW, show d.extendSectionFactor s d.p = 0 from by
    rw [show d.extendSectionFactor s d.p = d.sectionFactor s ⟨d.p, d.p_mem⟩ from by
      simp [extendSectionFactor, d.p_mem]]
    exact sectionFactor_p d s]
  rw [hfpz, hc_eq]
  simp only [Function.comp_apply]
  ring

private lemma analyticOrder_extendSectionFactor {s : C(↥d.punctured, d.factorCover)}
    {r : ℝ} {c₀ : ℂ} {fp gp : X → ℂ} (hr : 0 < r)
    (hballr : Metric.closedBall d.c r ⊆ d.e.target) (hc₀ : ‖c₀‖ = 1)
    (hgpmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) gp (coordBall d.e d.c r))
    (hgpne : gp d.p ≠ 0)
    (hfpeq : EqOn fp (fun y => (d.e y - d.c) * gp y) (coordBall d.e d.c r))
    (hfXeq : ∀ z ∈ coordBall d.e d.c r, d.extendSectionFactor s z = c₀ * fp z) :
    analyticOrderAt (fun z => d.extendSectionFactor s (d.e.symm z) -
      d.extendSectionFactor s d.p) (d.e d.p) = 1 := by
  have hWopen : IsOpen (coordBall d.e d.c r) := isOpen_coordBall hballr
  have hpW : d.p ∈ coordBall d.e d.c r := ⟨d.c, Metric.mem_ball_self hr, rfl⟩
  have hp_src : d.p ∈ d.e.source :=
    d.e.map_target (hballr (Metric.mem_closedBall_self hr.le))
  have hE := eventuallyEq_extendSectionFactor_chart d hr hballr hfpeq hfXeq
  have hgpmd_ev : ∀ᶠ y in 𝓝 d.p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) gp y := by
    filter_upwards [hWopen.mem_nhds hpW] with y hy
    exact hgpmd.mdifferentiableAt (hWopen.mem_nhds hy)
  have hGp_an : AnalyticAt ℂ (gp ∘ d.e.symm) (d.e d.p) :=
    TauCeti.analyticAt_comp_symm d.he hp_src hgpmd_ev
  have hc₀_ne : c₀ ≠ 0 := by
    intro h
    have := hc₀
    rw [h, norm_zero] at this
    norm_num at this
  have ha : AnalyticAt ℂ (fun z => c₀ * (gp ∘ d.e.symm) z) (d.e d.p) :=
    analyticAt_const.mul hGp_an
  have hac : (fun z => c₀ * (gp ∘ d.e.symm) z) (d.e d.p) ≠ 0 := by
    have hsymm : d.e.symm (d.e d.p) = d.p := d.e.left_inv hp_src
    have hval : (gp ∘ d.e.symm) (d.e d.p) = gp d.p := by
      simp only [Function.comp_apply, hsymm]
    change c₀ * (gp ∘ d.e.symm) (d.e d.p) ≠ 0
    rw [hval]
    exact mul_ne_zero hc₀_ne hgpne
  rw [analyticOrderAt_congr hE]
  rw [ha.analyticOrderAt_fun_mul_of_ne_zero hac (fun z => z - d.e d.p)]
  exact analyticOrderAt_id_sub_const_self

private lemma extendSectionFactor_localMultiplicity {s : C(↥d.punctured, d.factorCover)}
    (hproj : LocalFactorSpace.proj ∘ s = id) :
    (∀ᶠ y in 𝓝 d.p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (d.extendSectionFactor s) y) ∧
      localMultiplicity (d.extendSectionFactor s) d.p = 1 := by
  classical
  obtain ⟨r, c₀, fp, gp, hr, hrR, hballr, hc₀, hfpmd, hgpmd, hgpne, _, hfpeq, hEq⟩ :=
    sectionFactor_eq_pole_factor_near d hproj
  have hWopen : IsOpen (coordBall d.e d.c r) := isOpen_coordBall hballr
  have hpW : d.p ∈ coordBall d.e d.c r := ⟨d.c, Metric.mem_ball_self hr, rfl⟩
  have hp_src : d.p ∈ d.e.source :=
    d.e.map_target (hballr (Metric.mem_closedBall_self hr.le))
  have hfXeq : ∀ z ∈ coordBall d.e d.c r, d.extendSectionFactor s z = c₀ * fp z :=
    d.extendSectionFactor_eq_pole_on_coordBall hrR hEq
  have hfX_md_ev : ∀ᶠ y in 𝓝 d.p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (d.extendSectionFactor s) y := by
    filter_upwards [hWopen.mem_nhds hpW] with y hy
    have hprod : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => c₀ * fp z) y :=
      (mdifferentiableAt_const (c := c₀)).mul
        (hfpmd.mdifferentiableAt (hWopen.mem_nhds hy))
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [hWopen.mem_nhds hy] with z hz
    exact hfXeq z hz
  have horder := d.analyticOrder_extendSectionFactor hr hballr hc₀ hgpmd hgpne hfpeq hfXeq
  refine ⟨hfX_md_ev, ?_⟩
  rw [localMultiplicity_eq_analyticOrderNatAt_comp_symm_sub d.he hp_src hfX_md_ev]
  simp only [analyticOrderNatAt, horder, ENat.toNat_one]

/-- **Simple zero at the pole.** The section factor has local multiplicity one at the pole. -/
private lemma sectionFactor_localMultiplicity {s : C(↥d.punctured, d.factorCover)}
    (hproj : LocalFactorSpace.proj ∘ s = id) :
    localMultiplicity (d.sectionFactor s) ⟨d.p, d.p_mem⟩ = 1 := by
  obtain ⟨hfX_md_ev, hfX_mult⟩ := d.extendSectionFactor_localMultiplicity hproj
  have hfU_eq : d.sectionFactor s = d.extendSectionFactor s ∘ (Subtype.val : ↥d.U → X) := by
    funext y
    simp [extendSectionFactor, y.property]
  have hval_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : ↥d.U → X) :=
    (contMDiff_subtypeVal (U := ⟨d.U, d.isOpen⟩) (n := 1)).mdifferentiable one_ne_zero
  have hcomp : localMultiplicity (d.sectionFactor s) ⟨d.p, d.p_mem⟩ =
      localMultiplicity (d.extendSectionFactor s) d.p *
        localMultiplicity (Subtype.val : ↥d.U → X) ⟨d.p, d.p_mem⟩ := by
    rw [hfU_eq]
    exact localMultiplicity_comp_of_eventually_mdifferentiableAt
      (f := (Subtype.val : ↥d.U → X)) (g := d.extendSectionFactor s) (x := ⟨d.p, d.p_mem⟩)
      (by simpa using hfX_md_ev) (.of_forall fun y => hval_md y)
  have hval_one : localMultiplicity (Subtype.val : ↥d.U → X) ⟨d.p, d.p_mem⟩ = 1 := by
    refine (localMultiplicity_eq_one_iff (f := (Subtype.val : ↥d.U → X))
      (x := ⟨d.p, d.p_mem⟩) (.of_forall fun y => hval_md y)).2
      ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => Subtype.ext h⟩
  rw [hcomp, hfX_mult, hval_one, mul_one]

theorem green_harmonicOnNhd : HarmonicOnNhd d.green (d.U \ {d.p}) :=
  greenFunction_harmonicOnNhd d.isOpen d.isPreconnected d.he d.hρ d.hρR d.hball d.hcoord
    d.isCompact_closure d.localBarrier d.frontier_nonempty

theorem green_continuousOn : ContinuousOn d.green (closure d.U \ {d.p}) :=
  greenFunction_continuousOn d.isOpen d.isPreconnected d.he d.hρ d.hρR d.hball d.hcoord
    d.isCompact_closure d.localBarrier d.frontier_nonempty

theorem green_eq_zero_of_mem_frontier {x : X} (hx : x ∈ frontier d.U) : d.green x = 0 :=
  greenFunction_eq_zero_of_mem_frontier d.isOpen d.isPreconnected d.he d.hρ d.hρR d.hball
    d.hcoord d.isCompact_closure d.localBarrier d.frontier_nonempty hx

theorem green_pos {x : X} (hx : x ∈ d.U) (hxne : x ≠ d.p) : 0 < d.green x :=
  greenFunction_pos d.isOpen d.isPreconnected d.he d.hρ d.hρR d.hball d.hcoord
    d.isCompact_closure d.localBarrier d.frontier_nonempty hx (by simpa [p] using hxne)

theorem green_nonneg {x : X} (hx : x ∈ d.U) : 0 ≤ d.green x :=
  greenFunction_nonneg d.isOpen d.isPreconnected d.he d.hρ d.hρR d.hball d.hcoord
    d.isCompact_closure d.localBarrier d.frontier_nonempty hx

theorem green_tendsto_atTop : Tendsto d.green (𝓝[≠] d.p) atTop := by
  simpa only [p, BorderedDiscData.green] using
    (greenFunction_tendsto_atTop d.isOpen d.isPreconnected d.he d.hρ d.hρR d.hball d.hcoord
      d.isCompact_closure d.localBarrier d.frontier_nonempty)

theorem green_log_bounded :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] d.p)
      (fun x => |d.green x + (2 * Real.pi)⁻¹ * Real.log ‖d.e x - d.c‖|) := by
  simpa only [p, BorderedDiscData.green] using
    (greenFunction_log_bounded d.isOpen d.isPreconnected d.he d.hρ d.hρR d.hball d.hcoord
      d.isCompact_closure d.localBarrier d.frontier_nonempty)

/-! ### The global holomorphic factor -/

/-- **A global holomorphic factor of `exp (-2π G)`.** On a bordered-disc domain `d`, the
Green function `exp (-2π G)` has a global holomorphic factor `f` on `U` with a simple zero at the
pole `d.p` and modulus `exp (-2π G)` on the punctured domain. -/
public theorem greenFunction_exists_global_holomorphic_factor (d : BorderedDiscData X) :
    ∃ f : ↥d.U → ℂ,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
      f ⟨d.p, d.p_mem⟩ = 0 ∧
      (∀ x : ↥d.U, f x = 0 ↔ x = ⟨d.p, d.p_mem⟩) ∧
      (∀ x : ↥d.U, x ≠ ⟨d.p, d.p_mem⟩ → ‖f x‖ = d.greenModulus x.val) ∧
      localMultiplicity f ⟨d.p, d.p_mem⟩ = 1 := by
  obtain ⟨s, hproj⟩ := greenFunction_exists_section_punctured d.isOpen d.isPreconnected
    d.isSimplyConnected d.he d.hρ d.hρR d.hball d.hcoord d.isCompact_closure d.localBarrier
    d.frontier_nonempty
  refine ⟨d.sectionFactor s, sectionFactor_mdifferentiable d hproj, sectionFactor_p d s, ?_,
    ?_, sectionFactor_localMultiplicity d hproj⟩
  · intro x
    constructor
    · intro hzero
      by_contra hx
      exact d.sectionFactor_ne_zero s hproj hx hzero
    · rintro rfl
      exact sectionFactor_p d s
  · intro x hx
    exact d.sectionFactor_norm s hproj hx

end BorderedDiscData

end TauCeti.RiemannSurface

end

end
