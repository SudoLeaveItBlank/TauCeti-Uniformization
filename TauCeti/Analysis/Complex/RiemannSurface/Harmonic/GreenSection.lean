/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenFactor
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A section of the local-factor covering over the punctured Green domain

The local holomorphic factors of `exp (-2π G)` over `U \ {p}` form a covering space. On a small
punctured coordinate ball `B \ {p}` around the pole `p`, the local factor at `p` gives a global
section of this cover, so every loop in `B \ {p}` has trivial monodromy. Since `U` is simply
connected, Seifert--van Kampen for `U = (U \ {p}) ∪ B` then shows that the monodromy is trivial on
all of `U \ {p}`; the covering has a continuous section.

## Main declaration

* `TauCeti.RiemannSurface.greenFunction_exists_section_punctured`: existence of a continuous
  section of the punctured local-factor covering of the Green function.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
private lemma exists_radius_subset {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {R : ℝ}
    {Vp U : Set X} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hVpopen : IsOpen Vp) (hpVp : e.symm c ∈ Vp)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ Metric.closedBall c r ⊆ e.target ∧
      coordBall e c r ⊆ Vp ∧ coordBall e c r ⊆ U := by
  have hcR : c ∈ Metric.closedBall c R := Metric.mem_closedBall_self hR.le
  have hp_src : e.symm c ∈ e.source := e.map_target (hball hcR)
  have hc_image : c ∈ e '' (Vp ∩ e.source) :=
    ⟨e.symm c, ⟨hpVp, hp_src⟩, e.right_inv (hball hcR)⟩
  have hImageOpen : IsOpen (e '' (Vp ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hVpopen.inter e.open_source) inter_subset_right
  obtain ⟨r₀, hr₀, hr₀sub⟩ := Metric.isOpen_iff.1 hImageOpen c hc_image
  let r : ℝ := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (by linarith)
  have hrR : r ≤ R := (min_le_right _ _).trans (by linarith)
  have hballr : Metric.closedBall c r ⊆ e.target :=
    (Metric.closedBall_subset_closedBall hrR).trans hball
  refine ⟨r, hr, hrR, hballr, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    rcases hr₀sub (Metric.ball_subset_ball (min_le_left _ _) hz) with ⟨y₀, hy₀, hyz⟩
    have : e.symm z = y₀ := by rw [← hyz, e.left_inv hy₀.2]
    rw [this]
    exact hy₀.1
  · rintro y ⟨z, hz, rfl⟩
    exact hcoord ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball hrR hz), rfl⟩

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X] in
private lemma puncture_point_mem {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {R r : ℝ}
    {U : Set X} (hr : 0 < r) (hrR : r ≤ R)
    (hballr : Metric.closedBall c r ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U) :
    (c + (r / 2 : ℂ)) ∈ Metric.ball c r ∧
      e.symm (c + (r / 2 : ℂ)) ∈ U ∧ e.symm (c + (r / 2 : ℂ)) ≠ e.symm c := by
  let z₀ : ℂ := c + (r / 2 : ℂ)
  have hz₀ball : z₀ ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z₀ - c = (r / 2 : ℂ) := by
      simp [z₀]
    rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    norm_num
    linarith
  refine ⟨hz₀ball, hcoord ⟨z₀, Metric.ball_subset_closedBall
    (Metric.ball_subset_ball hrR hz₀ball), rfl⟩, ?_⟩
  intro h
  have hz₀T : z₀ ∈ e.target := hballr (Metric.ball_subset_closedBall hz₀ball)
  have hcT : c ∈ e.target := hballr (Metric.mem_closedBall_self hr.le)
  have hz₀c : z₀ = c := e.symm.injOn hz₀T hcT h
  have : (r / 2 : ℂ) = 0 := by
    have := congrArg (fun z : ℂ => z - c) hz₀c
    simpa [z₀] using this
  have : (r / 2 : ℝ) = 0 := by exact_mod_cast this
  linarith

/-- **Section of the punctured Green local-factor covering.** Under the Green-function
hypotheses, the covering space of local holomorphic factors of `exp (-2π G)` over `U \ {p}` has a
continuous section. -/
public theorem greenFunction_exists_section_punctured
    {U : Set X} (hU : IsOpen U) (hUpre : IsPreconnected U) (hUsc : IsSimplyConnected U)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    let Uo : Opens X := ⟨U, hU⟩
    let pU : Uo := ⟨e.symm c, hcoord ⟨c, Metric.mem_closedBall_self (hρ.trans hρR).le, rfl⟩⟩
    let ρU : X → ℝ := fun x =>
      Real.exp (-(2 * Real.pi * greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x))
    let Ao : Opens Uo := puncturedOpens Uo pU
    let E := LocalFactorSpace (X := ↥Ao) (puncturedPullback Uo pU ρU)
    ∃ s : C(({pU}ᶜ : Set Uo), E),
      LocalFactorSpace.proj (X := ↥Ao) (ρ := puncturedPullback Uo pU ρU) ∘ s = id := by
  classical
  dsimp only
  let Uo : Opens X := ⟨U, hU⟩
  let pU : Uo := ⟨e.symm c, hcoord ⟨c, Metric.mem_closedBall_self (hρ.trans hρR).le, rfl⟩⟩
  let ρU : X → ℝ := fun x =>
    Real.exp (-(2 * Real.pi * greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x))
  let Ao : Opens Uo := puncturedOpens Uo pU
  set p : X := e.symm c with hpdef
  set G : X → ℝ := greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne with hGdef
  have hRpos : 0 < R := hρ.trans hρR
  have hGρ : ρU = fun x => Real.exp (-(2 * Real.pi * G x)) := by
    funext x; simp [ρU, hGdef]
  have hρU : ∀ x, 0 < ρU x := fun x => by rw [hGρ]; exact Real.exp_pos _
  have hρA : ∀ z : ↥Ao, 0 < puncturedPullback Uo pU ρU z := fun z => hρU _
  have hp : IsCoveringMap (LocalFactorSpace.proj (X := ↥Ao) (ρ := puncturedPullback Uo pU ρU)) := by
    simpa [Ao, ρU, hGdef] using
      (greenFunction_isCoveringMap_punctured (U := U) hU hUpre he hρ hρR hball hcoord hKcomp
        hfront hne)
  obtain ⟨Vp, hVpopen, hpVp, _, fp, _, hfpMD, _, _, _, _, hfpNorm⟩ :=
    greenFunction_exists_holomorphic_factor_at_pole hU hUpre he hρ hρR hball hcoord hKcomp
      hfront hne
  have hfpNorm' : ∀ y ∈ Vp \ {p}, ‖fp y‖ = ρU y := fun y hy =>
    (by simpa [hGρ, hpdef] using hfpNorm hy)
  obtain ⟨r, hr, hrR, hballr, hcoordBallVp, hcoordBallU⟩ :=
    exists_radius_subset hRpos hball hVpopen hpVp hcoord
  let B : Set Uo := (Subtype.val : Uo → X) ⁻¹' coordBall e c r
  have hBopen : IsOpen B := (isOpen_coordBall hballr).preimage continuous_subtypeVal
  have hpB : pU ∈ B := by
    change p ∈ coordBall e c r
    rw [hpdef]
    exact ⟨c, Metric.mem_ball_self hr, rfl⟩
  have hcoordPath : IsPathConnected (coordBall e c r) := isPathConnected_coordBall hr hballr
  have hBpath : IsPathConnected B := by
    have hpre : IsPathConnected ((Subtype.val : ↥Uo → X) ⁻¹' coordBall e c r) := by
      change IsPathConnected ((Subtype.val : ↥U → X) ⁻¹' coordBall e c r)
      exact hcoordPath.preimage_coe hcoordBallU
    simpa [B] using hpre
  have hAopen : IsOpen ({pU}ᶜ : Set Uo) := isClosed_singleton.isOpen_compl
  have : SimplyConnectedSpace Uo := by
    change SimplyConnectedSpace ↥U
    exact hUsc.simplyConnectedSpace
  have : ConnectedSpace Uo := inferInstance
  have hApath : IsPathConnected ({pU}ᶜ : Set Uo) :=
    TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (s := {pU}) (finite_singleton pU)
  have hcoordPunctPath : IsPathConnected (coordBall e c r \ {p}) := by
    have h := isPathConnected_coordBall_sdiff_singleton hr hballr
    simpa [hpdef] using h
  have hABpath : IsPathConnected (({pU}ᶜ : Set Uo) ∩ B) := by
    have hpre : IsPathConnected ((Subtype.val : Uo → X) ⁻¹' (coordBall e c r \ {p})) :=
      hcoordPunctPath.preimage_coe (fun x hx => hcoordBallU hx.1)
    have hset : (({pU}ᶜ : Set Uo) ∩ B) =
        (Subtype.val : Uo → X) ⁻¹' (coordBall e c r \ {p}) := by
      ext x
      constructor
      · rintro ⟨hxne, hxB⟩
        have hxne' : x ≠ pU := by simpa using hxne
        refine ⟨hxB, ?_⟩
        intro hxp
        exact hxne' (Subtype.ext (by simpa [pU, hpdef] using hxp))
      · rintro ⟨hxB, hxne⟩
        refine ⟨?_, hxB⟩
        have hxne' : x ≠ pU := by
          intro h
          apply hxne
          have := congrArg Subtype.val h
          simpa [pU, hpdef] using this
        simpa using hxne'
    rw [hset]
    exact hpre
  let z₀ : ℂ := c + (r / 2 : ℂ)
  have hz₀ := puncture_point_mem (e := e) (c := c) (R := R) (r := r) (U := U)
    hr hrR hballr hcoord
  have hz₀ball : z₀ ∈ Metric.ball c r := by simpa [z₀] using hz₀.1
  have hx₀U : e.symm z₀ ∈ U := by simpa [z₀] using hz₀.2.1
  have hx₀p : e.symm z₀ ≠ p := by simpa [hpdef, z₀] using hz₀.2.2
  let x₀U : Uo := ⟨e.symm z₀, hx₀U⟩
  have hx₀A : x₀U ∈ ({pU}ᶜ : Set Uo) := by
    change x₀U ≠ pU
    intro h
    apply hx₀p
    have := congrArg Subtype.val h
    simpa [x₀U, pU, hpdef] using this
  have hx₀B : x₀U ∈ B := by
    change e.symm z₀ ∈ coordBall e c r
    exact ⟨z₀, hz₀ball, rfl⟩
  let VB : Set ↥Ao := {z | (z.val : X) ∈ coordBall e c r}
  have hVBopen : IsOpen VB := (isOpen_coordBall hballr).preimage (puncturedIncl_continuous Uo pU)
  have hfpOnVp : IsLocalFactor ρU fp (Vp \ {p}) := by
    refine ⟨hVpopen.sdiff isClosed_singleton, ?_, fun y hy => hfpNorm' y hy⟩
    exact hfpMD.mono (fun y hy => hy.1)
  have hVBmap : MapsTo (puncturedIncl Uo pU) VB (Vp \ {p}) := fun z hz =>
    ⟨hcoordBallVp hz, by simpa [hpdef, pU] using puncturedIncl_ne Uo pU z⟩
  have hfpA : IsLocalFactor (puncturedPullback Uo pU ρU)
      (fun z : ↥Ao => fp (puncturedIncl Uo pU z)) VB := by
    have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (puncturedIncl Uo pU) VB :=
      (puncturedIncl_contMDiff Uo pU).mdifferentiable one_ne_zero |>.mdifferentiableOn
    exact hfpOnVp.comp hVBopen hmd hVBmap
  let Y : Type _ := ↥(({pU}ᶜ : Set Uo) ∩ B)
  let y₀ : Y := ⟨x₀U, mem_inter hx₀A hx₀B⟩
  let g : C(Y, ↥Ao) := ContinuousMap.inclusion inter_subset_left
  let x₀Ao : ↥Ao := g y₀
  have hVBx₀ : x₀Ao ∈ VB := by
    change (x₀U : X) ∈ coordBall e c r
    exact hx₀B
  have hfpA₀_ne : fp (puncturedIncl Uo pU x₀Ao) ≠ 0 := hfpA.nonzero hρA hVBx₀
  have hg_y₀ : g y₀ = x₀Ao := rfl
  have htriv_point : ∀ (γ : FundamentalGroup ↥(({pU}ᶜ : Set Uo) ∩ B) y₀)
      (ef : LocalFactorSpace.proj (X := ↥Ao) (ρ := puncturedPullback Uo pU ρU) ⁻¹' {x₀Ao}),
      hp.monodromyPerm x₀Ao (FundamentalGroup.map g y₀ γ) ef = ef := by
    intro γ ef
    have hproj_e : LocalFactorSpace.proj (X := ↥Ao) (ρ := puncturedPullback Uo pU ρU) ef.val
        = x₀Ao := by
      exact Set.mem_singleton_iff.mp ef.property
    have hproj_e' : (ef.val).val.fst = x₀Ao := hproj_e
    have he_norm : ‖LocalFactorSpace.value ef.val‖ = puncturedPullback Uo pU ρU x₀Ao := by
      have h := ef.val.property
      rw [hproj_e'] at h
      simpa [LocalFactorSpace.value, LocalFactorSpace.proj] using h
    let c₀ : ℂ := LocalFactorSpace.value ef.val / fp (puncturedIncl Uo pU x₀Ao)
    have hc₀ : ‖c₀‖ = 1 := by
      change ‖LocalFactorSpace.value ef.val / fp (puncturedIncl Uo pU x₀Ao)‖ = 1
      rw [norm_div, he_norm, hfpA.norm_eq x₀Ao hVBx₀, div_self (hρA x₀Ao).ne']
    let fpAc : ↥Ao → ℂ := fun z => c₀ * fp (puncturedIncl Uo pU z)
    have hfpAc : IsLocalFactor (puncturedPullback Uo pU ρU) fpAc VB := hfpA.const_mul hc₀
    have hVBmapY : ∀ w : Y, g w ∈ VB := by
      intro w
      change (w.val : X) ∈ coordBall e c r
      exact w.property.2
    let sY : Y → LocalFactorSpace (X := ↥Ao) (ρ := puncturedPullback Uo pU ρU) :=
      fun w => hfpAc.graph ⟨g w, hVBmapY w⟩
    have hsY_cont : Continuous sY := by
      have hgraph : Continuous (hfpAc.graph : VB → LocalFactorSpace (X := ↥Ao)
          (ρ := puncturedPullback Uo pU ρU)) := LocalFactorSpace.continuous_graph hρA hfpAc
      have hmap : Continuous (fun w : Y => (⟨g w, hVBmapY w⟩ : VB)) := by
        exact Continuous.subtype_mk g.continuous hVBmapY
      exact hgraph.comp hmap
    have hps : ∀ w : Y, sY w ∈ LocalFactorSpace.proj (X := ↥Ao)
        (ρ := puncturedPullback Uo pU ρU) ⁻¹' {g w} := by
      intro w
      change LocalFactorSpace.proj (X := ↥Ao) (ρ := puncturedPullback Uo pU ρU) (sY w) = g w
      simp [sY]
    have hsY_y₀ : sY y₀ = ef.val := by
      apply LocalFactorSpace.ext
      · rw [hps y₀, hg_y₀, hproj_e]
      · simp only [sY, LocalFactorSpace.value, IsLocalFactor.graph, fpAc]
        have hw : g y₀ = x₀Ao := hg_y₀
        rw [hw]
        change c₀ * fp (puncturedIncl Uo pU x₀Ao) = LocalFactorSpace.value ef.val
        dsimp only [c₀]
        field_simp [hfpA₀_ne]
    have hlift := hp.monodromy_map_of_lift hsY_cont hps γ.toPath
    have hpath : (FundamentalGroup.map g y₀ γ).toPath = γ.toPath.map g := rfl
    have hlift' : hp.monodromy (γ.toPath.map g) ⟨sY y₀, hps y₀⟩ = ⟨sY y₀, hps y₀⟩ := by
      simpa using hlift
    have hfix : hp.monodromy (FundamentalGroup.map g y₀ γ).toPath ef = ef := by
      have h₁ : (⟨sY y₀, hps y₀⟩ : LocalFactorSpace.proj (X := ↥Ao)
          (ρ := puncturedPullback Uo pU ρU) ⁻¹' {g y₀}) = ef := by
        apply Subtype.ext
        exact hsY_y₀
      rw [hpath]
      have h₂ := hlift'
      rw [h₁] at h₂
      exact h₂
    simpa [IsCoveringMap.coe_monodromyPerm, hg_y₀] using hfix
  have htriv_perm : ∀ γ : FundamentalGroup ↥(({pU}ᶜ : Set Uo) ∩ B) y₀,
      hp.monodromyPerm x₀Ao (FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_left) y₀ γ) = 1 :=
    fun γ => Equiv.ext fun ef => htriv_point γ ef
  have : LocallyPathConnectedSpace Uo := ChartedSpace.locallyPathConnectedSpace (H := ℂ) (M := Uo)
  let e₀ : LocalFactorSpace.proj (X := ↥Ao) (ρ := puncturedPullback Uo pU ρU) ⁻¹'
      {⟨x₀U, hx₀A⟩} := ⟨hfpA.graph ⟨x₀Ao, hVBx₀⟩, by
    change LocalFactorSpace.proj (X := ↥Ao) (ρ := puncturedPullback Uo pU ρU)
      (hfpA.graph ⟨x₀Ao, hVBx₀⟩) = ⟨x₀U, hx₀A⟩
    exact Subtype.ext rfl⟩
  obtain ⟨s, _, hproj⟩ := IsCoveringMap.exists_section_of_punctured_neighbourhood
    (U := Uo) (p := pU) (x₀ := x₀U) (B := B) hAopen hBopen hpB hx₀A hx₀B
    hApath hBpath hABpath hp e₀ (fun γ => htriv_perm γ)
  exact ⟨s, hproj⟩

end TauCeti.RiemannSurface

end

end
