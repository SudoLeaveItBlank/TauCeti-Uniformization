/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenConjugate
public import TauCeti.Analysis.Complex.RiemannSurface.LocalFactor
public import TauCeti.Topology.Covering.Punctured
public import TauCeti.Geometry.Manifold.Connected
public import TauCeti.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Local factors on the punctured Green domain

This file prepares the globalization of the Green-function local holomorphic factors. It
transports the local factors of modulus `exp (-2π G)` to the punctured open set `U \ {p}` and
proves that every point there has a preconnected neighbourhood carrying such a factor. The
covering space of these factors and its trivial monodromy are then used to build the global
factor.

## Main declarations

* `TauCeti.RiemannSurface.puncturedOpens`: the complement of a point in an open subset.
* `TauCeti.RiemannSurface.puncturedIncl` and `puncturedPullback`: its inclusion into the ambient
  surface and the pulled-back modulus.
* `TauCeti.RiemannSurface.exists_localFactor_on_punctured`: preconnected local factors exist
  around every point of the punctured open set when they exist on the ambient surface.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A coordinate ball is preconnected. -/
private lemma isPreconnected_coordBall {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (hball : Metric.closedBall c r ⊆ e.target) : IsPreconnected (coordBall e c r) := by
  have hcont : ContinuousOn e.symm (Metric.ball c r) :=
    e.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans hball)
  simpa [coordBall] using (convex_ball c r).isPreconnected.image e.symm hcont

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A coordinate ball is path connected. -/
public lemma isPathConnected_coordBall {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall c r ⊆ e.target) :
    IsPathConnected (coordBall e c r) := by
  have hcont : ContinuousOn e.symm (Metric.ball c r) :=
    e.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans hball)
  have hpath : IsPathConnected (Metric.ball c r) :=
    (convex_ball c r).isPathConnected ⟨c, Metric.mem_ball_self hr⟩
  simpa [coordBall] using hpath.image' hcont

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- The punctured coordinate ball is path connected. -/
public lemma isPathConnected_coordBall_sdiff_singleton {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ e.target) :
    IsPathConnected (coordBall e c r \ {e.symm c}) := by
  have hsub : Metric.ball c r \ {c} ⊆ e.target := fun x hx =>
    hball (Metric.ball_subset_closedBall hx.1)
  have hcont : ContinuousOn e.symm (Metric.ball c r \ {c}) :=
    e.continuousOn_symm.mono hsub
  have hpath : IsPathConnected (Metric.ball c r \ {c}) :=
    TauCeti.isPathConnected_ball_sdiff_singleton (by rw [Complex.rank_real_complex]; norm_num) c hr
  have himage := hpath.image' hcont
  have hset : e.symm '' (Metric.ball c r \ {c}) = coordBall e c r \ {e.symm c} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      rintro h
      have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
      have hcT : c ∈ e.target := hball (Metric.mem_closedBall_self hr.le)
      have : z = c := e.symm.injOn hzT hcT h
      exact hzc this
    · rintro ⟨⟨z, hz, rfl⟩, hzp⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rintro rfl
      exact hzp rfl
  simpa [hset] using himage

/-! ### The punctured open set -/

/-- The complement of a point in an open subset of `X`. -/
@[expose] public def puncturedOpens (Uo : Opens X) (pU : Uo) : Opens Uo :=
  ⟨({pU}ᶜ : Set Uo), isClosed_singleton.isOpen_compl⟩

/-- The inclusion of the punctured open set into `X`. -/
@[expose] public def puncturedIncl (Uo : Opens X) (pU : Uo) : ↥(puncturedOpens Uo pU) → X :=
  (Subtype.val : ↥Uo → X) ∘ (Subtype.val : ↥(puncturedOpens Uo pU) → ↥Uo)

/-- The pullback of a modulus on `X` to the punctured open set. -/
@[expose] public def puncturedPullback (Uo : Opens X) (pU : Uo) (ρ : X → ℝ) :
    ↥(puncturedOpens Uo pU) → ℝ :=
  fun z => ρ (puncturedIncl Uo pU z)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The punctured inclusion is injective. -/
public lemma puncturedIncl_injective (Uo : Opens X) (pU : Uo) :
    Function.Injective (puncturedIncl Uo pU) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact h

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The punctured inclusion is continuous. -/
public lemma puncturedIncl_continuous (Uo : Opens X) (pU : Uo) :
    Continuous (puncturedIncl Uo pU) := by
  have h1 : Continuous (Subtype.val : ↥(puncturedOpens Uo pU) → ↥Uo) := continuous_subtypeVal
  have h2 : Continuous (Subtype.val : ↥Uo → X) := continuous_subtypeVal
  exact h2.comp h1

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The punctured inclusion is an open map. -/
public lemma puncturedIncl_openMap (Uo : Opens X) (pU : Uo) :
    IsOpenMap (puncturedIncl Uo pU) := by
  have h1 : IsOpenMap (Subtype.val : ↥(puncturedOpens Uo pU) → ↥Uo) :=
    (show IsOpen (puncturedOpens Uo pU : Set ↥Uo) from
      (puncturedOpens Uo pU).isOpen).isOpenMap_subtypeVal
  have h2 : IsOpenMap (Subtype.val : ↥Uo → X) :=
    (show IsOpen (Uo : Set X) from Uo.isOpen).isOpenMap_subtypeVal
  exact h2.comp h1

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The preimage of a preconnected subset of `U` under the punctured inclusion is
preconnected. -/
public lemma isPreconnected_preimage_puncturedIncl (Uo : Opens X) (pU : Uo) {W : Set X}
    (hWpre : IsPreconnected W) (hWU : W ⊆ Uo) (hWp : ∀ y ∈ W, y ≠ pU.val) :
    IsPreconnected (puncturedIncl Uo pU ⁻¹' W) := by
  refine IsPreconnected.preimage_of_isOpenMap hWpre (puncturedIncl_injective Uo pU)
    (puncturedIncl_openMap Uo pU) ?_
  intro y hy
  refine ⟨⟨⟨y, hWU hy⟩, ?_⟩, rfl⟩
  change (⟨y, hWU hy⟩ : Uo) ≠ pU
  intro h
  exact hWp y hy (congrArg Subtype.val h)

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] in
/-- The punctured inclusion avoids the deleted point. -/
public lemma puncturedIncl_ne (Uo : Opens X) (pU : Uo) (z : ↥(puncturedOpens Uo pU)) :
    puncturedIncl Uo pU z ≠ pU.val := by
  have hzval : z.val ≠ pU := fun h => z.property h
  intro h
  apply hzval
  apply Subtype.ext
  simpa [puncturedIncl, Function.comp] using h

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- The punctured inclusion is holomorphic. -/
public lemma puncturedIncl_contMDiff (Uo : Opens X) (pU : Uo) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (puncturedIncl Uo pU) := by
  have h1 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (Subtype.val : ↥(puncturedOpens Uo pU) → ↥Uo) :=
    contMDiff_subtypeVal
  have h2 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (Subtype.val : ↥Uo → X) := contMDiff_subtypeVal
  exact h2.comp h1

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Every point of the punctured open set has a preconnected neighbourhood carrying a local
factor, obtained by pulling back a local factor on `X`. -/
public lemma exists_localFactor_on_punctured
    (Uo : Opens X) (pU : Uo) {ρ : X → ℝ}
    (hloc : ∀ y : X, y ∈ Uo → y ≠ pU.val →
      ∃ f V, IsOpen V ∧ y ∈ V ∧ IsPreconnected V ∧ V ⊆ Uo ∧
        (∀ x ∈ V, x ≠ pU.val) ∧ IsLocalFactor ρ f V) :
    ∀ z : ↥(puncturedOpens Uo pU),
      ∃ f V, IsOpen V ∧ z ∈ V ∧ IsPreconnected V ∧
        IsLocalFactor (puncturedPullback Uo pU ρ) f V := by
  intro z
  set incl := puncturedIncl Uo pU
  have hincl_cont : Continuous incl := puncturedIncl_continuous Uo pU
  have hincl_inj : Function.Injective incl := puncturedIncl_injective Uo pU
  have hincl_open : IsOpenMap incl := puncturedIncl_openMap Uo pU
  have hincl_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) incl Set.univ :=
    (puncturedIncl_contMDiff Uo pU).mdifferentiable one_ne_zero |>.mdifferentiableOn
  have hyU : incl z ∈ Uo := z.val.property
  have hyne : incl z ≠ pU.val := by
    simpa [incl] using puncturedIncl_ne Uo pU z
  obtain ⟨f₀, V₀, hV₀open, hyV₀, hV₀pre, hV₀U, hV₀ne, hf₀⟩ := hloc (incl z) hyU hyne
  let V : Set ↥(puncturedOpens Uo pU) := incl ⁻¹' V₀
  have hVopen : IsOpen V := hV₀open.preimage hincl_cont
  have hzV : z ∈ V := hyV₀
  have hVpre : IsPreconnected V := by
    refine IsPreconnected.preimage_of_isOpenMap hV₀pre hincl_inj hincl_open ?_
    intro y hy
    refine ⟨⟨⟨y, hV₀U hy⟩, ?_⟩, rfl⟩
    change (⟨y, hV₀U hy⟩ : Uo) ≠ pU
    intro h
    exact hV₀ne y hy (congrArg Subtype.val h)
  refine ⟨f₀ ∘ incl, V, hVopen, hzV, hVpre, ?_⟩
  exact hf₀.comp hVopen (hincl_md.mono (subset_univ _)) (fun y hy => hy)

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- Pulling back a local factor on `X` along the punctured inclusion gives a local factor of the
pulled-back modulus. -/
public lemma IsLocalFactor.comp_puncturedIncl (Uo : Opens X) (pU : Uo) {ρ : X → ℝ} {f : X → ℂ}
    {W : Set X} (hf : IsLocalFactor ρ f W) :
    IsLocalFactor (puncturedPullback Uo pU ρ) (f ∘ puncturedIncl Uo pU)
      (puncturedIncl Uo pU ⁻¹' W) := by
  refine ⟨hf.isOpen.preimage (puncturedIncl_continuous Uo pU), ?_, fun z hz => ?_⟩
  · have hincl : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (puncturedIncl Uo pU) Set.univ :=
      (puncturedIncl_contMDiff Uo pU).mdifferentiable one_ne_zero |>.mdifferentiableOn
    exact hf.mdifferentiableOn.comp (hincl.mono (subset_univ _)) (fun z hz => hz)
  · exact hf.norm_eq _ hz

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
/-- A continuous section of the local-factor covering is locally the graph of a local factor. -/
public lemma section_eventually_eq_localFactor {ρ : X → ℝ} (hρ : ∀ x, 0 < ρ x)
    (hloc : ∀ x : X, ∃ f V, IsOpen V ∧ x ∈ V ∧ IsPreconnected V ∧ IsLocalFactor ρ f V)
    {s : C(X, LocalFactorSpace ρ)}
    (hproj : LocalFactorSpace.proj ∘ s = id) (x : X) :
    ∃ f V, IsOpen V ∧ x ∈ V ∧ IsLocalFactor ρ f V ∧
      ∀ᶠ y in 𝓝 x, LocalFactorSpace.value (s y) = f y := by
  classical
  obtain ⟨f, V, hVopen, hxV, -, hf⟩ := hloc x
  have hproj_x : LocalFactorSpace.proj (s x) = x := congrFun hproj x
  have hproj_x' : (s x).val.fst = x := hproj_x
  have hsx_norm : ‖LocalFactorSpace.value (s x)‖ = ρ x := by
    have h := (s x).property
    simpa [LocalFactorSpace.value, hproj_x'] using h
  let c : ℂ := LocalFactorSpace.value (s x) / f x
  have hc : ‖c‖ = 1 := by
    change ‖LocalFactorSpace.value (s x) / f x‖ = 1
    rw [norm_div, hsx_norm, hf.norm_eq x hxV, div_self (hρ x).ne']
  let f' : X → ℂ := fun y => c * f y
  have hf' : IsLocalFactor ρ f' V := hf.const_mul hc
  refine ⟨f', V, hVopen, hxV, hf', ?_⟩
  let G : Set (LocalFactorSpace ρ) := hf'.graph '' Set.univ
  have hGopen : IsOpen G := LocalFactorSpace.isOpen_image_graph hf'
  have hmemG : s x ∈ G := by
    refine ⟨⟨x, hxV⟩, mem_univ _, ?_⟩
    apply LocalFactorSpace.ext
    · change x = LocalFactorSpace.proj (s x)
      exact hproj_x.symm
    · change c * f x = LocalFactorSpace.value (s x)
      dsimp only [c]
      have hfx : f x ≠ 0 := hf.nonzero hρ hxV
      field_simp [hfx]
  have hTe : {y | s y ∈ G} ∈ 𝓝 x :=
    s.continuous.continuousAt.preimage_mem_nhds (hGopen.mem_nhds hmemG)
  filter_upwards [hTe] with y hmem
  rcases hmem with ⟨z, -, hzy⟩
  have hproj_y : (s y).val.fst = y := congrFun hproj y
  have hzv : z.val = y := by
    have h := congrArg LocalFactorSpace.proj hzy
    simpa [LocalFactorSpace.proj, IsLocalFactor.graph, hproj_y] using h
  have hval := congrArg LocalFactorSpace.value hzy
  change LocalFactorSpace.value (s y) = c * f y
  rw [← hval]
  simp only [f', LocalFactorSpace.value, IsLocalFactor.graph]
  rw [hzv]

/-- **The local-factor covering over a punctured open set.** If local holomorphic factors of a
positive modulus `ρ` exist near every point of `Uo \ {pU}`, then their covering space over
`Uo \ {pU}` is a covering map. -/
public theorem isCoveringMap_localFactorSpace_punctured (Uo : Opens X) (pU : Uo) {ρ : X → ℝ}
    (hρ : ∀ x, 0 < ρ x)
    (hloc : ∀ y : X, y ∈ Uo → y ≠ pU.val →
      ∃ f V, IsOpen V ∧ y ∈ V ∧ IsPreconnected V ∧ V ⊆ Uo ∧
        (∀ x ∈ V, x ≠ pU.val) ∧ IsLocalFactor ρ f V) :
    IsCoveringMap (LocalFactorSpace.proj (X := ↥(puncturedOpens Uo pU))
      (ρ := puncturedPullback Uo pU ρ)) := by
  have hρA : ∀ z, 0 < puncturedPullback Uo pU ρ z := fun z => hρ _
  have hlocA : ∀ z : ↥(puncturedOpens Uo pU),
      ∃ f V, z ∈ V ∧ IsPreconnected V ∧
        IsLocalFactor (puncturedPullback Uo pU ρ) f V := by
    intro z
    obtain ⟨f, V, -, hzV, hVpre, hf⟩ := exists_localFactor_on_punctured Uo pU hloc z
    exact ⟨f, V, hzV, hVpre, hf⟩
  exact LocalFactorSpace.isCoveringMap_proj hρA hlocA

/-- **The local-factor covering of the punctured Green domain.** The local holomorphic factors of
`exp (-2π G)` over `U \ {p}` form a covering space, where `p = e.symm c` is the pole of the Green
function. -/
public theorem greenFunction_isCoveringMap_punctured
    {U : Set X} (hU : IsOpen U) (hUpre : IsPreconnected U)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    let Uo : Opens X := ⟨U, hU⟩
    let pU : Uo := ⟨e.symm c,
      hcoord ⟨c, Metric.mem_closedBall_self (hρ.trans hρR).le, rfl⟩⟩
    IsCoveringMap (LocalFactorSpace.proj (X := ↥(puncturedOpens Uo pU))
      (ρ := puncturedPullback Uo pU (fun x => Real.exp (-(2 * Real.pi *
        greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x))))) := by
  classical
  intro Uo pU
  set G : X → ℝ := greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne with hG
  let ρU : X → ℝ := fun x => Real.exp (-(2 * Real.pi * G x))
  have hρU : ∀ x, 0 < ρU x := fun _ => Real.exp_pos _
  have hlocX : ∀ y : X, y ∈ Uo → y ≠ pU.val →
      ∃ f V, IsOpen V ∧ y ∈ V ∧ IsPreconnected V ∧ V ⊆ Uo ∧
        (∀ x ∈ V, x ≠ pU.val) ∧ IsLocalFactor ρU f V := by
    intro y hyU hyne
    have hyne' : y ≠ e.symm c := by simpa [pU] using hyne
    obtain ⟨V₀, hV₀open, hyV₀, hV₀sub, f₀, hf₀md, hf₀norm⟩ :=
      greenFunction_exists_local_holomorphic_factor hU hUpre he hρ hρR hball hcoord hKcomp
        hfront hne hyU hyne'
    have hV₀U : V₀ ⊆ U := fun x hx => (hV₀sub hx).1
    have hV₀ne : ∀ x ∈ V₀, x ≠ pU.val := fun x hx => by
      simpa [pU] using (hV₀sub hx).2
    have hf₀ : IsLocalFactor ρU f₀ V₀ := by
      refine ⟨hV₀open, hf₀md, ?_⟩
      intro x hx
      have h := hf₀norm hx
      simpa [ρU, hG] using h
    obtain ⟨V, hVopen, hyV, hVpre, hVsub⟩ := hf₀.exists_preconnected_subset hyV₀
    refine ⟨f₀, V, hVopen, hyV, hVpre, fun x hx => hV₀U (hVsub hx),
      fun x hx => hV₀ne x (hVsub hx), hf₀.mono hVopen hVsub⟩
  have hcover := isCoveringMap_localFactorSpace_punctured Uo pU hρU hlocX
  simpa [ρU, hG] using hcover

end TauCeti.RiemannSurface

end

end
