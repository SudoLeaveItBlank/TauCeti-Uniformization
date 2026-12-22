/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.RayChartAtlas
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

/-!
# Tame proper rays

A *tame proper ray* in a topological space `Z` is a continuous injective ray `ρ` parameterized by
`t ∈ [0,1)` starting at `p = ρ 0`, locally flat at every interior parameter `t ∈ (0,1)`, and
escaping every compact set as `t → 1` from below. The parameter `t = 1` is deliberately outside
the domain: it is the point at infinity of the one-point compactification. (An earlier version
used `ρ : ℝ → Z` and asked for escape as `t → 1⁻`; that is inconsistent with continuity at
`t = 1`, since the image of `[1/2,1]` would be compact.)

The path `Path (p : OnePoint Z) ∞` sends `t < 1` to `ρ t` and `t = 1` to `∞`. The basepoint
`p` may lie on the boundary of `Z`; the boundary/half-space structure is recorded separately in
`TameBoundaryRay` (`TameBoundaryRay.lean`). The local-to-global half-strip gluing of the local
slice charts into a `RayProductNeighborhood` / `ClosedSlitCover` is still an explicit geometric
gap; this file only provides the consistent ray interface and the path.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

/-- A *tame proper ray* in a topological space `Z` based at `p`.

The domain is `↥(Ico 0 1)`, so `t = 1` is not a point of the ray and may be sent to `∞`. -/
structure TameProperRay (Z : Type*) [TopologicalSpace Z] (p : Z) where
  /-- The finite part of the ray, parameterized by `t ∈ [0,1)`. -/
  rho : ↥(Ico (0 : ℝ) 1) → Z
  /-- The ray starts at `p`. -/
  rho_zero : rho ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ = p
  /-- The ray is continuous. -/
  continuous_rho : Continuous rho
  /-- The ray is injective. -/
  injective_rho : Function.Injective rho
  /-- Local slice charts at interior parameters `t ∈ (0,1)`. -/
  interior_flat : ∀ t : ↥(Ioo (0 : ℝ) 1),
    ∃ φ : OpenPartialHomeomorph Z (ℝ × ℝ),
      rho ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈ φ.source ∧
        IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (range rho)
  /-- The ray escapes every compact set as `t → 1` from below. -/
  escapes : ∀ K : Set Z, IsCompact K → ∃ R : ℝ, R < 1 ∧
    ∀ t : ↥(Ico (0 : ℝ) 1), R < (t : ℝ) → rho t ∉ K

namespace TameProperRay

variable {Z : Type*} [TopologicalSpace Z] {p : Z}

lemma injective (R : TameProperRay Z p) : Function.Injective R.rho := R.injective_rho

/-- The value of the ray at a parameter `t : I` with `t < 1`. -/
noncomputable def rhoAt (R : TameProperRay Z p) (t : I) (ht : (t : ℝ) < 1) : Z :=
  R.rho ⟨(t : ℝ), ⟨t.property.1, ht⟩⟩

/-- The one-point compactified path of a tame proper ray. -/
def path (R : TameProperRay Z p) : Path (p : OnePoint Z) ∞ where
  toFun t := if ht : (t : ℝ) < 1 then ((R.rhoAt t ht : Z) : OnePoint Z) else ∞
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · -- interior parameter: use continuity of `rho` on the open set `{u | u < 1}`
      let U : Set I := {u : I | (u : ℝ) < 1}
      have hUopen : IsOpen U := isOpen_Iio.preimage continuous_subtypeVal
      have hUmem : U ∈ 𝓝 t := hUopen.mem_nhds ht
      have hcontU : Continuous (fun u : ↥U =>
          ((R.rho ⟨(u.val : ℝ), ⟨u.val.property.1, u.property⟩⟩ : Z) : OnePoint Z)) :=
        OnePoint.isOpenEmbedding_coe.continuous.comp
          (R.continuous_rho.comp
            (Continuous.subtype_mk
              (continuous_subtypeVal.comp (continuous_subtypeVal : Continuous fun u : U => (u : I)))
              (fun u : ↥U => ⟨(u : I).property.1, u.property⟩)))
      have hcontOn : ContinuousOn (fun u : I => if hu : (u : ℝ) < 1 then
          ((R.rho ⟨(u : ℝ), ⟨u.property.1, hu⟩⟩ : Z) : OnePoint Z) else ∞) U := by
        rw [continuousOn_iff_continuous_domRestrict]
        convert hcontU using 1
        funext u
        have hu : (u.val : ℝ) < 1 := u.property
        simp only [Set.domRestrict]
        simp [hu]
      exact hcontOn.continuousAt hUmem
    · -- endpoint `t = 1`: escape to `∞`
      have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt ht)
      have hval : (if ht' : (t : ℝ) < 1 then
          ((R.rho ⟨(t : ℝ), ⟨t.property.1, ht'⟩⟩ : Z) : OnePoint Z) else ∞) = ∞ := by
        simp [ht]
      rw [ContinuousAt]
      change Tendsto (fun u : I => if hu : (u : ℝ) < 1 then
        ((R.rho ⟨(u : ℝ), ⟨u.property.1, hu⟩⟩ : Z) : OnePoint Z) else ∞)
        (𝓝 t) (𝓝 (if ht' : (t : ℝ) < 1 then
          ((R.rho ⟨(t : ℝ), ⟨t.property.1, ht'⟩⟩ : Z) : OnePoint Z) else ∞))
      rw [hval]
      change Filter.map (fun u : I => if hu : (u : ℝ) < 1 then
        ((R.rho ⟨(u : ℝ), ⟨u.property.1, hu⟩⟩ : Z) : OnePoint Z) else ∞) (𝓝 t) ≤
        𝓝 (∞ : OnePoint Z)
      rw [OnePoint.le_nhds_infty]
      intro s _hs_closed hs_compact
      obtain ⟨R0, hR0, hR0'⟩ := R.escapes s hs_compact
      have hmem : {u : I | R0 < (u : ℝ)} ∈ 𝓝 t := by
        have h1 : (t : ℝ) ∈ Ioi R0 := by simpa [ht1] using hR0
        exact (isOpen_Ioi.preimage continuous_subtypeVal).mem_nhds h1
      change (fun u : I => if hu : (u : ℝ) < 1 then
        ((R.rho ⟨(u : ℝ), ⟨u.property.1, hu⟩⟩ : Z) : OnePoint Z) else ∞) ⁻¹'
        ((↑) '' sᶜ ∪ {∞}) ∈ 𝓝 t
      apply Filter.mem_of_superset hmem
      intro u hu
      by_cases hu1 : (u : ℝ) < 1
      · left
        refine ⟨R.rho ⟨(u : ℝ), ⟨u.property.1, hu1⟩⟩, hR0' ⟨(u : ℝ), ⟨u.property.1, hu1⟩⟩ hu, ?_⟩
        simp [hu1]
      · right
        simp [hu1]
  source' := by
    change (if ht : ((0 : I) : ℝ) < 1 then
      ((R.rho ⟨((0 : I) : ℝ), ⟨(0 : I).property.1, ht⟩⟩ : Z) : OnePoint Z) else ∞) = (p : OnePoint Z)
    rw [dite_eq_left (by norm_num : ((0 : I) : ℝ) < 1)]
    congr 1
    exact R.rho_zero
  target' := by
    change (if ht : ((1 : I) : ℝ) < 1 then
      ((R.rho ⟨((1 : I) : ℝ), ⟨(1 : I).property.1, ht⟩⟩ : Z) : OnePoint Z) else ∞) = ∞
    simp

lemma path_apply_of_lt (R : TameProperRay Z p) {t : I} (ht : (t : ℝ) < 1) :
    R.path t = ((R.rhoAt t ht : Z) : OnePoint Z) := by
  change (if (t : ℝ) < 1 then ((R.rhoAt t ht : Z) : OnePoint Z) else ∞) = _
  simp [ht]

lemma path_zero (R : TameProperRay Z p) : R.path 0 = (p : OnePoint Z) := by
  have h0 : ((0 : I) : ℝ) < 1 := by norm_num
  rw [R.path_apply_of_lt h0]
  change ((R.rho ⟨(0 : ℝ), (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨le_rfl, zero_lt_one⟩)⟩ : Z) :
    OnePoint Z) = (p : OnePoint Z)
  exact congrArg (fun z : Z => (z : OnePoint Z)) R.rho_zero

lemma path_one (R : TameProperRay Z p) : R.path 1 = ∞ := by
  change (if ht : ((1 : I) : ℝ) < 1 then
    ((R.rho ⟨((1 : I) : ℝ), ⟨(1 : I).property.1, ht⟩⟩ : Z) : OnePoint Z) else ∞) = ∞
  simp

/-- The finite part of the path is finite before the endpoint. -/
lemma rayFiniteBeforeEnd (R : TameProperRay Z p) : RayFiniteBeforeEnd R.path := by
  intro t ht hinf
  rw [R.path_apply_of_lt ht] at hinf
  exact OnePoint.coe_ne_infty _ hinf

lemma path_injective (R : TameProperRay Z p) : Function.Injective R.path := by
  intro s t hst
  by_cases hs : (s : ℝ) < 1
  · by_cases ht : (t : ℝ) < 1
    · rw [R.path_apply_of_lt hs, R.path_apply_of_lt ht] at hst
      have hrho : R.rho ⟨(s : ℝ), ⟨s.property.1, hs⟩⟩ =
          R.rho ⟨(t : ℝ), ⟨t.property.1, ht⟩⟩ := OnePoint.coe_eq_coe.mp hst
      have hval := congrArg Subtype.val (R.injective_rho hrho)
      exact Subtype.ext hval
    · have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt ht)
      have htI : t = (1 : I) := Subtype.ext ht1
      rw [R.path_apply_of_lt hs, htI, R.path_one] at hst
      exact absurd hst (OnePoint.coe_ne_infty _)
  · have hs1 : (s : ℝ) = 1 := le_antisymm s.property.2 (le_of_not_gt hs)
    have hsI : s = (1 : I) := Subtype.ext hs1
    have ht1 : (t : ℝ) = 1 := by
      by_contra htne
      have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 htne
      rw [hsI, R.path_one, R.path_apply_of_lt htlt] at hst
      exact OnePoint.coe_ne_infty _ hst.symm
    exact Subtype.ext (hs1.trans ht1.symm)

end TameProperRay

end

end TauCeti

end
