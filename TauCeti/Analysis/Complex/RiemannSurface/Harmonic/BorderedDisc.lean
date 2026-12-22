/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenGlobal
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Geometry.Manifold.Opens
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Complex.Analytic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The bordered-disc embedding theorem (C1)

The Green function of a bordered-disc domain `d` has a global holomorphic factor `f` with a simple
zero at the pole (`BorderedDiscData.greenFunction_exists_global_holomorphic_factor`). This file
turns that factor into a biholomorphism from the domain onto the open unit disc.

The proof has two halves. First, `f` is a proper map to the disc: the frontier is mapped towards
the unit circle since `G = 0` there, and the pole is the unique preimage of `0` since
`G → +∞` there. Compactness of `G`-sublevel sets then gives properness. Second, the proper map has
degree one: the fibre over `0` is the single simple zero at the pole, and the degree is the fibre
sum over any point. Hence every fibre is a singleton, so `f` is bijective; the open mapping theorem
and the holomorphic inverse theorem then turn it into a biholomorphism.

## Main declarations

* `TauCeti.RiemannSurface.unitDiscOpens`: the open unit disc as a bundled open subset of `ℂ`.
* `TauCeti.RiemannSurface.BorderedDiscData.greenFactor`: the chosen global holomorphic factor of the
  Green modulus on a bordered-disc domain.
* `TauCeti.RiemannSurface.BorderedDiscData.greenFactorMap`: the factor as a map to the unit disc.
* `TauCeti.RiemannSurface.BorderedDiscData.greenFactorMap_isProperMap`: properness of the map.
* `TauCeti.RiemannSurface.exists_borderedDisc_embedding`: the bordered-disc embedding theorem.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.RiemannSurface

/-- The open unit disc as a bundled open subset of `ℂ`. -/
@[expose] def unitDiscOpens : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩

/-- The centre of the unit disc. -/
@[expose] def unitDiscZero : ↥unitDiscOpens :=
  ⟨0, by simp [unitDiscOpens, Metric.mem_ball]⟩

namespace BorderedDiscData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  (d : BorderedDiscData X)

/-- The global holomorphic factor of the Green modulus of a bordered-disc domain. -/
@[expose] noncomputable def greenFactor (d : BorderedDiscData X) : ↥d.U → ℂ :=
  Classical.choose (greenFunction_exists_global_holomorphic_factor d)

theorem greenFactor_spec (d : BorderedDiscData X) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) d.greenFactor ∧
      d.greenFactor ⟨d.p, d.p_mem⟩ = 0 ∧
      (∀ x : ↥d.U, d.greenFactor x = 0 ↔ x = ⟨d.p, d.p_mem⟩) ∧
      (∀ x : ↥d.U, x ≠ ⟨d.p, d.p_mem⟩ → ‖d.greenFactor x‖ = d.greenModulus x.val) ∧
      localMultiplicity d.greenFactor ⟨d.p, d.p_mem⟩ = 1 :=
  Classical.choose_spec (greenFunction_exists_global_holomorphic_factor d)

theorem greenFactor_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) d.greenFactor :=
  d.greenFactor_spec.1

@[simp]
theorem greenFactor_p : d.greenFactor ⟨d.p, d.p_mem⟩ = 0 :=
  d.greenFactor_spec.2.1

theorem greenFactor_eq_zero_iff (x : ↥d.U) :
    d.greenFactor x = 0 ↔ x = ⟨d.p, d.p_mem⟩ :=
  d.greenFactor_spec.2.2.1 x

theorem greenFactor_norm {x : ↥d.U} (hx : x ≠ ⟨d.p, d.p_mem⟩) :
    ‖d.greenFactor x‖ = d.greenModulus x.val :=
  d.greenFactor_spec.2.2.2.1 x hx

theorem greenFactor_localMultiplicity :
    localMultiplicity d.greenFactor ⟨d.p, d.p_mem⟩ = 1 :=
  d.greenFactor_spec.2.2.2.2

theorem greenFactor_norm_lt_one (x : ↥d.U) : ‖d.greenFactor x‖ < 1 := by
  by_cases hx : x = ⟨d.p, d.p_mem⟩
  · rw [hx, greenFactor_p]
    norm_num
  · rw [d.greenFactor_norm hx]
    rw [show d.greenModulus x.val = Real.exp (-(2 * Real.pi * d.green x.val)) from rfl,
      Real.exp_lt_one_iff]
    have hxne : x.val ≠ d.p := fun h => hx (Subtype.ext h)
    have hpos : 0 < d.green x.val := d.green_pos x.property hxne
    nlinarith [Real.pi_pos]

theorem greenFactor_mem_unitDisc (x : ↥d.U) : d.greenFactor x ∈ unitDiscOpens := by
  simpa [unitDiscOpens, Metric.mem_ball, dist_zero_right] using d.greenFactor_norm_lt_one x

/-- The Green factor regarded as a map to the open unit disc. -/
@[expose] def greenFactorMap (d : BorderedDiscData X) : ↥d.U → ↥unitDiscOpens :=
  fun x => ⟨d.greenFactor x, d.greenFactor_mem_unitDisc x⟩

@[simp]
theorem coe_greenFactorMap (x : ↥d.U) :
    ((d.greenFactorMap x : ↥unitDiscOpens) : ℂ) = d.greenFactor x :=
  (rfl)

theorem greenFactorMap_continuous : Continuous d.greenFactorMap :=
  d.greenFactor_mdifferentiable.continuous.subtype_mk
    (fun x => d.greenFactor_mem_unitDisc x)

theorem greenFactorMap_mdifferentiable :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) d.greenFactorMap := by
  have hcont : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (Subtype.val ∘ d.greenFactorMap) := by
    have hfun : (Subtype.val ∘ d.greenFactorMap : ↥d.U → ℂ) = d.greenFactor := by
      funext x
      exact d.coe_greenFactorMap x
    rw [hfun]
    exact MDifferentiable.contMDiff (n := 1) d.greenFactor_mdifferentiable
  have hmd := (TauCeti.ContMDiff.subtypeVal_comp_iff (U := unitDiscOpens)
    d.greenFactorMap).mp hcont
  exact hmd.mdifferentiable one_ne_zero

/-! ### Properness -/

/-- **Compactness of Green sublevel sets.** For any `c > 0`, the set of points of `U` where
`G ≥ c` is contained in a compact subset of `U`. -/
private lemma exists_compact_greenSublevel {c : ℝ} (hc : 0 < c) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ d.U ∧
      ∀ x : X, x ∈ d.U → x ≠ d.p → c ≤ d.green x → x ∈ K := by
  classical
  let A : Set X := {x | x ∈ d.U ∧ x ≠ d.p ∧ c ≤ d.green x}
  have hAU : A ⊆ d.U := fun x hx => hx.1
  have hAclU : A ⊆ closure d.U := fun x hx => subset_closure hx.1
  have hnotfront : ∀ y ∈ closure A, y ∉ frontier d.U := by
    intro y hyA hyfront
    have hp_not_front : d.p ∉ frontier d.U := by
      rw [d.isOpen.frontier_eq]
      exact fun h => h.2 d.p_mem
    have hyne : y ≠ d.p := fun h => hp_not_front (h ▸ hyfront)
    have hycl : y ∈ closure d.U := closure_mono hAU hyA
    have hyS : y ∈ closure d.U \ {d.p} := ⟨hycl, hyne⟩
    have hAS : A ⊆ closure d.U \ {d.p} := fun x hx => ⟨hAclU hx, hx.2.1⟩
    have hneA : (𝓝[A] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hyA
    have htend : Tendsto d.green (𝓝[A] y) (𝓝 0) := by
      have h1 : Tendsto d.green (𝓝[closure d.U \ {d.p}] y) (𝓝 (d.green y)) :=
        (d.green_continuousOn.continuousWithinAt hyS).tendsto
      have h2 : Tendsto d.green (𝓝[A] y) (𝓝 (d.green y)) :=
        h1.mono_left (nhdsWithin_mono y hAS)
      simpa [d.green_eq_zero_of_mem_frontier hyfront] using h2
    have hge : ∀ᶠ x in 𝓝[A] y, c ≤ d.green x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hx.2.2
    exact (not_le.mpr hc) (ge_of_tendsto htend hge)
  have hclU : closure A ⊆ closure d.U := closure_mono hAU
  have hsubU : closure A ⊆ d.U := by
    intro y hy
    by_contra hyU
    have hyfront : y ∈ frontier d.U := by
      rw [d.isOpen.frontier_eq]
      exact ⟨hclU hy, hyU⟩
    exact hnotfront y hy hyfront
  refine ⟨closure A, d.isCompact_closure.of_isClosed_subset isClosed_closure hclU, hsubU, ?_⟩
  intro x hxU hxne hcG
  exact subset_closure ⟨hxU, hxne, hcG⟩

omit [T2Space X] in
/-- The preimage of a compact subset of `U` under the subtype inclusion is compact. -/
private lemma isCompact_preimage_subtype_val_of_subset {K : Set X} (hK : IsCompact K)
    (hKU : K ⊆ d.U) : IsCompact (Subtype.val ⁻¹' K : Set ↥d.U) := by
  let g : K → ↥d.U := fun y => ⟨y.val, hKU y.property⟩
  have hsurj : g '' Set.univ =
      (Subtype.val ⁻¹' K : Set ↥d.U) := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, Set.mem_univ _, rfl⟩
  rw [← hsurj]
  have hg : Continuous g := continuous_subtypeVal.subtype_mk (fun y : K => hKU y.property)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isCompact_univ.image hg

private lemma isCompact_preimage_greenFactorMap_of_subset_zero {K : Set ↥unitDiscOpens}
    (hK : IsCompact K) (hKsub : K ⊆ {unitDiscZero}) :
    IsCompact (d.greenFactorMap ⁻¹' K) := by
  have hFsub : d.greenFactorMap ⁻¹' K ⊆ {⟨d.p, d.p_mem⟩} := by
    intro x hx
    have hx0 : d.greenFactorMap x = unitDiscZero := hKsub hx
    have hfx : d.greenFactor x = 0 := by
      have := congrArg (fun w : ↥unitDiscOpens => (w : ℂ)) hx0
      simpa [unitDiscZero] using this
    exact (d.greenFactor_eq_zero_iff x).mp hfx
  have hFclosed : IsClosed (d.greenFactorMap ⁻¹' K) :=
    hK.isClosed.preimage d.greenFactorMap_continuous
  exact isCompact_singleton.of_isClosed_subset hFclosed hFsub

private lemma isCompact_preimage_greenFactorMap_of_bounded {K : Set ↥unitDiscOpens}
    (hK : IsCompact K) {r : ℝ} (hrpos : 0 < r) (hr_lt : r < 1)
    (hbound : ∀ w ∈ K, ‖(w : ℂ)‖ ≤ r) :
    IsCompact (d.greenFactorMap ⁻¹' K) := by
  let c : ℝ := -(Real.log r) / (2 * Real.pi)
  have hc : 0 < c := by
    have hlog : Real.log r < 0 := Real.log_neg hrpos hr_lt
    have hpi : 0 < 2 * Real.pi := by positivity
    exact div_pos (by linarith) hpi
  obtain ⟨K₀, hK₀compact, hK₀U, hK₀sub⟩ := d.exists_compact_greenSublevel hc
  let KX : Set X := insert d.p K₀
  have hKXcompact : IsCompact KX := isCompact_singleton.union hK₀compact
  have hKXU : KX ⊆ d.U := Set.insert_subset d.p_mem hK₀U
  have hKUcompact : IsCompact (Subtype.val ⁻¹' KX : Set ↥d.U) :=
    d.isCompact_preimage_subtype_val_of_subset hKXcompact hKXU
  have hFsub : d.greenFactorMap ⁻¹' K ⊆ Subtype.val ⁻¹' KX := by
    intro x hxK
    by_cases hxp : x = ⟨d.p, d.p_mem⟩
    · rw [hxp]
      exact Set.mem_insert _ _
    · have hle_r : Real.exp (-(2 * Real.pi * d.green x.val)) ≤ r := by
        have hnorm : ‖(d.greenFactorMap x : ℂ)‖ ≤ r := by
          simpa using hbound _ hxK
        simpa [d.greenFactor_norm hxp] using hnorm
      have hlog := Real.log_le_log (Real.exp_pos _) hle_r
      rw [Real.log_exp] at hlog
      have hcG : c ≤ d.green x.val := by
        rw [show c = -(Real.log r) / (2 * Real.pi) from rfl, div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hxne : x.val ≠ d.p := fun h => hxp (Subtype.ext h)
      exact Set.mem_insert_iff.mpr (Or.inr (hK₀sub x.val x.property hxne hcG))
  have hFclosed : IsClosed (d.greenFactorMap ⁻¹' K) :=
    hK.isClosed.preimage d.greenFactorMap_continuous
  exact hKUcompact.of_isClosed_subset hFclosed hFsub

/-- **Properness of the Green factor map.** The Green factor map `U → 𝔻` is proper: away from the
pole, `G` stays bounded below on the preimage of a compact subset of the disc. -/
theorem greenFactorMap_isProperMap : IsProperMap d.greenFactorMap := by
  classical
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨d.greenFactorMap_continuous, fun K hK => ?_⟩
  by_cases hKne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne, Set.preimage_empty]
    exact isCompact_empty
  have hnorm_cont : ContinuousOn (fun w : ↥unitDiscOpens => ‖(w : ℂ)‖) K :=
    (continuous_subtypeVal.norm).continuousOn
  obtain ⟨w₀, _, hw₀max⟩ := hK.exists_isMaxOn hKne hnorm_cont
  have hr_lt : ‖(w₀ : ℂ)‖ < 1 := by
    simpa [unitDiscOpens, Metric.mem_ball, dist_zero_right] using w₀.property
  rcases eq_or_lt_of_le (norm_nonneg (w₀ : ℂ)) with hr0 | hrpos
  · have hKsub : K ⊆ {unitDiscZero} := by
      intro w hw
      have hnorm : ‖(w : ℂ)‖ ≤ 0 := by simpa [← hr0] using hw₀max hw
      exact Subtype.ext (norm_le_zero_iff.mp hnorm)
    exact d.isCompact_preimage_greenFactorMap_of_subset_zero hK hKsub
  · exact d.isCompact_preimage_greenFactorMap_of_bounded hK hrpos hr_lt (fun w hw => hw₀max hw)

/-! ### Bijectivity -/

omit [T2Space X] in
/-- There is a point of the domain different from the pole. -/
private lemma exists_ne_pole : ∃ x : ↥d.U, x ≠ ⟨d.p, d.p_mem⟩ := by
  classical
  have hR : 0 < d.R := d.hρ.trans d.hρR
  let z : ℂ := d.c + (d.R / 2 : ℂ)
  have hzball : z ∈ Metric.ball d.c d.R := by
    rw [Metric.mem_ball, dist_eq_norm, show z - d.c = (d.R / 2 : ℂ) by simp [z]]
    have hnorm : ‖(d.R / 2 : ℂ)‖ = d.R / 2 := by
      rw [show (d.R / 2 : ℂ) = (d.R : ℂ) / 2 by ring, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR]
      norm_num
    rw [hnorm]
    linarith
  have hzT : z ∈ d.e.target := d.hball (Metric.ball_subset_closedBall hzball)
  have hzU : d.e.symm z ∈ d.U :=
    d.hcoord ⟨z, Metric.ball_subset_closedBall hzball, rfl⟩
  have hzp : d.e.symm z ≠ d.p := by
    intro h
    have hcT : d.c ∈ d.e.target := d.hball (Metric.mem_closedBall_self hR.le)
    have hzc : z = d.c := d.e.symm.injOn hzT hcT h
    have hsub : (d.R / 2 : ℂ) = 0 := by
      have := congrArg (fun w : ℂ => w - d.c) hzc
      simpa [z] using this
    have hR2 : d.R / 2 = 0 := by exact_mod_cast hsub
    linarith
  refine ⟨⟨d.e.symm z, hzU⟩, ?_⟩
  intro h
  exact hzp (congrArg Subtype.val h)

@[simp]
theorem greenFactorMap_p : d.greenFactorMap ⟨d.p, d.p_mem⟩ = unitDiscZero := by
  apply Subtype.ext
  simp [unitDiscZero]

theorem greenFactorMap_preimage_zero :
    d.greenFactorMap ⁻¹' {unitDiscZero} = {⟨d.p, d.p_mem⟩} := by
  ext x
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hfx : d.greenFactor x = 0 := by
      have := congrArg (fun w : ↥unitDiscOpens => (w : ℂ)) hx
      simpa [unitDiscZero] using this
    exact (d.greenFactor_eq_zero_iff x).mp hfx
  · rintro rfl
    exact d.greenFactorMap_p

theorem greenFactorMap_localMultiplicity :
    localMultiplicity d.greenFactorMap ⟨d.p, d.p_mem⟩ = 1 := by
  have hval_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : ↥unitDiscOpens → ℂ) :=
    (contMDiff_subtypeVal (U := unitDiscOpens) (n := 1)).mdifferentiable one_ne_zero
  have hfun : (Subtype.val ∘ d.greenFactorMap : ↥d.U → ℂ) = d.greenFactor := by
    funext x
    exact d.coe_greenFactorMap x
  have hcomp : localMultiplicity (Subtype.val ∘ d.greenFactorMap) ⟨d.p, d.p_mem⟩ =
      localMultiplicity (Subtype.val : ↥unitDiscOpens → ℂ)
          (d.greenFactorMap ⟨d.p, d.p_mem⟩) *
        localMultiplicity d.greenFactorMap ⟨d.p, d.p_mem⟩ :=
    localMultiplicity_comp_of_eventually_mdifferentiableAt
      (f := d.greenFactorMap) (g := (Subtype.val : ↥unitDiscOpens → ℂ))
      (x := ⟨d.p, d.p_mem⟩) (.of_forall fun y => hval_md y)
      (.of_forall fun y => d.greenFactorMap_mdifferentiable y)
  have hval_one : localMultiplicity (Subtype.val : ↥unitDiscOpens → ℂ)
      (d.greenFactorMap ⟨d.p, d.p_mem⟩) = 1 := by
    rw [d.greenFactorMap_p]
    refine (localMultiplicity_eq_one_iff (f := (Subtype.val : ↥unitDiscOpens → ℂ))
      (x := unitDiscZero) (.of_forall fun y => hval_md y)).2
      ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => Subtype.ext h⟩
  rw [hfun, d.greenFactor_localMultiplicity, hval_one, one_mul] at hcomp
  simpa using hcomp.symm

private lemma localMultiplicity_pos_of_not_eventuallyConst {B Y : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) 1 B]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {g : B → Y}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {x : B} (hne : ¬ EventuallyConst g (𝓝 x)) :
    0 < localMultiplicity g x :=
  (localMultiplicity_pos_iff (.of_forall fun y => hg y)).2 hne

private lemma eq_of_fiberMultiplicitySum_eq_one {B Y : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) 1 B]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {g : B → Y} {w : Y}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hne : ∀ x, ¬ EventuallyConst g (𝓝 x))
    (hfin : (g ⁻¹' {w}).Finite) (hsum : fiberMultiplicitySum g w = 1)
    {x x' : B} (hx : g x = w) (hx' : g x' = w) : x = x' := by
  classical
  let s := hfin.toFinset
  have hsum' : ∑ y ∈ s, localMultiplicity g y = 1 := by
    rw [← hsum, fiberMultiplicitySum_eq_sum hfin]
  have hcard_le : s.card ≤ 1 := by
    calc s.card = ∑ _y ∈ s, (1 : ℕ) := Finset.card_eq_sum_ones s
      _ ≤ ∑ y ∈ s, localMultiplicity g y := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hpos := localMultiplicity_pos_of_not_eventuallyConst hg (hne y)
        omega
      _ = 1 := hsum'
  have hxmem : x ∈ s := by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    exact hx
  have hx'mem : x' ∈ s := by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    exact hx'
  exact Finset.card_le_one.mp hcard_le x hxmem x' hx'mem

private lemma exists_of_fiberMultiplicitySum_eq_one {B Y : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {g : B → Y} {w : Y}
    (hsum : fiberMultiplicitySum g w = 1) : ∃ x, g x = w := by
  by_contra h
  have hemp : g ⁻¹' {w} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hx => h ⟨x, hx⟩
  have hzero : fiberMultiplicitySum g w = 0 := by
    simp [fiberMultiplicitySum_def, hemp]
  omega

theorem greenFactorMap_not_eventuallyConst (x : ↥d.U) :
    ¬ EventuallyConst d.greenFactorMap (𝓝 x) := by
  have hpre : PreconnectedSpace ↥d.U :=
    (isPreconnected_iff_preconnectedSpace (s := d.U)).mp d.isPreconnected
  obtain ⟨x₀, hx₀⟩ := d.exists_ne_pole
  have hne : d.greenFactorMap x₀ ≠ d.greenFactorMap ⟨d.p, d.p_mem⟩ := by
    intro h
    have hfx : d.greenFactor x₀ = 0 := by
      have hval : ((d.greenFactorMap x₀ : ↥unitDiscOpens) : ℂ) = 0 := by
        rw [h]
        simp [unitDiscZero]
      simpa using hval
    exact hx₀ ((d.greenFactor_eq_zero_iff x₀).mp hfx)
  exact not_eventuallyConst_of_ne d.greenFactorMap_mdifferentiable hne x

theorem greenFactorMap_isOpenMap : IsOpenMap d.greenFactorMap :=
  isOpenMap_of_forall_not_eventuallyConst d.greenFactorMap_mdifferentiable
    (fun x => d.greenFactorMap_not_eventuallyConst x)

theorem greenFactorMap_bijective : Function.Bijective d.greenFactorMap := by
  classical
  have hDiscPre : PreconnectedSpace ↥unitDiscOpens :=
    (isPreconnected_iff_preconnectedSpace (s := (unitDiscOpens : Set ℂ))).mp
      (by simpa [unitDiscOpens] using Metric.isPreconnected_ball (x := (0 : ℂ)) (r := 1))
  have hproper := d.greenFactorMap_isProperMap
  have hmd := d.greenFactorMap_mdifferentiable
  have hne : ∀ x, ¬ EventuallyConst d.greenFactorMap (𝓝 x) :=
    fun x => d.greenFactorMap_not_eventuallyConst x
  have hfin_all : ∀ w : ↥unitDiscOpens, (d.greenFactorMap ⁻¹' {w}).Finite :=
    fun w => finite_preimage_singleton_of_isProperMap hmd hproper hne w
  have hsum_all : ∀ w : ↥unitDiscOpens,
      fiberMultiplicitySum d.greenFactorMap w = degree d.greenFactorMap :=
    fun w => fiberMultiplicitySum_eq_degree_of_isProperMap hmd hproper hne w
  have hfiber0 : fiberMultiplicitySum d.greenFactorMap unitDiscZero = 1 := by
    rw [fiberMultiplicitySum_def, d.greenFactorMap_preimage_zero, finsum_mem_singleton]
    exact d.greenFactorMap_localMultiplicity
  have hdegree : degree d.greenFactorMap = 1 := by
    have h := hsum_all unitDiscZero
    rw [hfiber0] at h
    exact h.symm
  have hsum_one : ∀ w : ↥unitDiscOpens, fiberMultiplicitySum d.greenFactorMap w = 1 := by
    intro w
    rw [hsum_all w, hdegree]
  refine ⟨?_, ?_⟩
  · intro x x' hxx
    have hsum : fiberMultiplicitySum d.greenFactorMap (d.greenFactorMap x) = 1 := hsum_one _
    exact eq_of_fiberMultiplicitySum_eq_one hmd hne (hfin_all _) hsum rfl hxx.symm
  · intro w
    exact exists_of_fiberMultiplicitySum_eq_one (hsum_one w)

/-- Every point of the open unit disc has exactly one preimage under the Green factor: the factor
is a bijection onto the disc. -/
theorem greenFactor_existsUnique {w : ℂ} (hw : ‖w‖ < 1) :
    ∃! x : ↥d.U, d.greenFactor x = w := by
  have hwmem : w ∈ (unitDiscOpens : Set ℂ) := by
    simpa [unitDiscOpens, Metric.mem_ball, dist_zero_right] using hw
  let wU : ↥unitDiscOpens := ⟨w, hwmem⟩
  obtain ⟨x, hx⟩ := d.greenFactorMap_bijective.2 wU
  have hxval : ((d.greenFactorMap x : ↥unitDiscOpens) : ℂ) = w := by
    have := congrArg (fun y : ↥unitDiscOpens => (y : ℂ)) hx
    simpa [wU] using this
  refine ⟨x, by simpa using hxval, fun x' hx' => ?_⟩
  apply d.greenFactorMap_bijective.1
  apply Subtype.ext
  have hx'val : ((d.greenFactorMap x' : ↥unitDiscOpens) : ℂ) = w := by simpa using hx'
  rw [show d.greenFactorMap x = wU from Subtype.ext (by simpa [wU] using hxval),
    show d.greenFactorMap x' = wU from Subtype.ext (by simpa [wU] using hx'val)]

end BorderedDiscData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]

/-- **Bordered-disc embedding theorem (C1).** Let `d` be a bordered-disc domain in a Riemann
surface: a relatively compact simply connected open set with compact closure, nonempty frontier
and a local barrier at every frontier point, together with a chosen chart at an interior pole.
Then the Green factor is a biholomorphism from the domain onto the open unit disc, sending the
pole to `0`, with modulus `exp (-2π G)` away from the pole and a simple zero there. -/
public theorem exists_borderedDisc_embedding (d : BorderedDiscData X) :
    ∃ F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥d.U ↥unitDiscOpens ω,
      (F : ↥d.U → ↥unitDiscOpens) = d.greenFactorMap ∧
      F ⟨d.p, d.p_mem⟩ = unitDiscZero ∧
      (∀ x : ↥d.U, x ≠ ⟨d.p, d.p_mem⟩ →
        ‖((F x : ↥unitDiscOpens) : ℂ)‖ = d.greenModulus x.val) ∧
      (∀ x : ↥d.U, F x = unitDiscZero ↔ x = ⟨d.p, d.p_mem⟩) ∧
      localMultiplicity (fun x : ↥d.U => ((F x : ↥unitDiscOpens) : ℂ)) ⟨d.p, d.p_mem⟩ = 1 := by
  classical
  have hhomeo : IsHomeomorph d.greenFactorMap :=
    IsHomeomorph.mk d.greenFactorMap_continuous d.greenFactorMap_isOpenMap
      d.greenFactorMap_bijective
  let hhomeoEq := IsHomeomorph.homeomorph d.greenFactorMap hhomeo
  have hinv_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hhomeoEq.symm :=
    IsHomeomorph.mdifferentiable_symm hhomeo d.greenFactorMap_mdifferentiable
  let e : ↥d.U ≃ ↥unitDiscOpens := hhomeoEq.toEquiv
  have heq : (e : ↥d.U → ↥unitDiscOpens) = d.greenFactorMap := rfl
  let F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) ↥d.U ↥unitDiscOpens ω :=
    Diffeomorph.mk e (MDifferentiable.contMDiff d.greenFactorMap_mdifferentiable)
      (MDifferentiable.contMDiff hinv_md)
  have hF : (F : ↥d.U → ↥unitDiscOpens) = d.greenFactorMap := heq
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact d.greenFactorMap_p
  · intro x hx
    rw [hF]
    exact d.greenFactor_norm hx
  · intro x
    rw [hF]
    constructor
    · intro hx
      have hfx : d.greenFactor x = 0 := by
        have hval : ((d.greenFactorMap x : ↥unitDiscOpens) : ℂ) = 0 := by
          rw [hx]
          simp [unitDiscZero]
        simpa using hval
      exact (d.greenFactor_eq_zero_iff x).mp hfx
    · rintro rfl
      exact d.greenFactorMap_p
  · rw [hF]
    have hfun : (fun x : ↥d.U => ((d.greenFactorMap x : ↥unitDiscOpens) : ℂ)) =
        d.greenFactor := by
      funext x
      exact d.coe_greenFactorMap x
    rw [hfun]
    exact d.greenFactor_localMultiplicity

end TauCeti.RiemannSurface

end

end
