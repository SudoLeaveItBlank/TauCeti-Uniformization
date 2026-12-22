/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.TameBoundaryRay
public import TauCeti.Topology.Connected.SimpleProperRay

/-!
# Reduction of a simple proper ray to a tame proper ray

Given an injective path `γ : Path (p : OnePoint Z) ∞`, its finite part on `t ∈ [0,1)` is a
continuous injective map `ρ : ↥(Ico 0 1) → Z` which escapes every compact set as `t → 1`.

This file proves:
* `rhoOfInjectivePath`: the finite part of an injective one-point path;
* `continuous_rhoOfInjectivePath`, `injective_rhoOfInjectivePath`,
  `escapes_rhoOfInjectivePath`;
* `exists_tameProperRay_of_injective_path`: an injective path whose finite part has local slice
  charts (`hflat`) yields a `TameProperRay`.

The two genuine topological inputs for a branch ray are isolated as explicit hypotheses:
* `hflat` — local flatness of the finite part of the ray at interior parameters.  This is not
  derivable in a2 from `exists_injective_path_to_infty` (which produces only a continuous
  injective path, with no smooth/PL/local-flat control);
* a base half-strip chart at `p ∈ bd` (see `exists_tameBoundaryRay_of_injective_path_and_base`).
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type*} [TopologicalSpace Z] {p : Z}

/-- A point of an injective path from `p` to `∞` at a parameter `t < 1` is finite. -/
lemma path_ne_infty_of_lt (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ)
    (t : ↥(Ico (0 : ℝ) 1)) :
    γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ ≠ ∞ := by
  intro h
  have hI : (⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ : I) = 1 := by
    apply hγ
    rw [h, Path.target γ]
  have ht1 : (t : ℝ) = 1 := congrArg Subtype.val hI
  linarith [t.property.2]

/-- The finite part of an injective path `Path (p : OnePoint Z) ∞`, parameterized by `[0,1)`. -/
noncomputable def rhoOfInjectivePath (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ) :
    ↥(Ico (0 : ℝ) 1) → Z :=
  fun t => onePointToZ (γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩)
    (path_ne_infty_of_lt γ hγ t)

lemma rhoOfInjectivePath_zero (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ) :
    rhoOfInjectivePath γ hγ ⟨0, ⟨le_rfl, zero_lt_one⟩⟩ = p := by
  unfold rhoOfInjectivePath
  apply OnePoint.coe_eq_coe.mp
  rw [onePointToZ_coe]
  exact Path.source γ

lemma continuous_rhoOfInjectivePath (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ) :
    Continuous (rhoOfInjectivePath γ hγ) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
  have hcoe : ((↑) : Z → OnePoint Z) ∘ rhoOfInjectivePath γ hγ =
      fun t : ↥(Ico (0 : ℝ) 1) =>
        γ ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ := by
    funext t
    exact onePointToZ_coe _ _
  rw [hcoe]
  have hIco : Continuous fun t : ↥(Ico (0 : ℝ) 1) =>
      (⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ : I) :=
    Continuous.subtype_mk continuous_subtypeVal
      (fun t => ⟨t.property.1, le_of_lt t.property.2⟩)
  exact γ.continuous.comp hIco

lemma injective_rhoOfInjectivePath (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ) :
    Function.Injective (rhoOfInjectivePath γ hγ) := by
  intro s t hst
  have hcoe : γ (⟨(s : ℝ), ⟨s.property.1, le_of_lt s.property.2⟩⟩ : I) =
      γ (⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ : I) := by
    have h := congrArg (fun z : Z => (z : OnePoint Z)) hst
    simpa [rhoOfInjectivePath, onePointToZ_coe] using h
  have hI : (⟨(s : ℝ), ⟨s.property.1, le_of_lt s.property.2⟩⟩ : I) =
      ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩ := hγ hcoe
  have hval : (s : ℝ) = (t : ℝ) := by
    simpa using congrArg (fun u : I => (u : ℝ)) hI
  exact Subtype.ext hval

lemma escapes_rhoOfInjectivePath [T2Space Z] (γ : Path (p : OnePoint Z) ∞)
    (hγ : Function.Injective γ) :
    ∀ K : Set Z, IsCompact K → ∃ R : ℝ, R < 1 ∧
      ∀ t : ↥(Ico (0 : ℝ) 1), R < (t : ℝ) → rhoOfInjectivePath γ hγ t ∉ K := by
  intro K hK
  have hKclosed : IsClosed K := hK.isClosed
  have hγtend : Tendsto γ (𝓝 (1 : I)) (𝓝 (∞ : OnePoint Z)) := by
    have h := (γ.continuous.continuousAt (x := (1 : I))).tendsto
    rwa [Path.target γ] at h
  have hneigh : ((↑) '' Kᶜ ∪ {∞} : Set (OnePoint Z)) ∈ 𝓝 (∞ : OnePoint Z) :=
    (OnePoint.hasBasis_nhds_infty.mem_iff).2 ⟨K, ⟨hKclosed, hK⟩, subset_rfl⟩
  have hpre : γ ⁻¹' ((↑) '' Kᶜ ∪ {∞} : Set (OnePoint Z)) ∈ 𝓝 (1 : I) :=
    hγtend hneigh
  rw [mem_nhds_iff] at hpre
  obtain ⟨U, hUsub, hUopenI, h1U⟩ := hpre
  obtain ⟨V, hVopen, hUV⟩ := isOpen_induced_iff.mp hUopenI
  have h1V : (1 : ℝ) ∈ V := by
    have : (1 : I) ∈ Subtype.val ⁻¹' V := by
      rw [hUV]
      exact h1U
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds h1V)
  refine ⟨1 - ε / 2, by linarith, fun t ht => ?_⟩
  have hdist : dist (t : ℝ) 1 < ε := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [t.property.2])]
    linarith
  have htV : (t : ℝ) ∈ V := hball (by simpa [Metric.mem_ball] using hdist)
  let tI : I := ⟨(t : ℝ), ⟨t.property.1, le_of_lt t.property.2⟩⟩
  have htU : tI ∈ U := by
    have : tI ∈ Subtype.val ⁻¹' V := htV
    rwa [hUV] at this
  have hγt : γ tI ∈ ((↑) '' Kᶜ ∪ {∞} : Set (OnePoint Z)) := hUsub htU
  intro hmemK
  rcases hγt with hmem | hinf
  · obtain ⟨z, hzKc, hz⟩ := hmem
    have hzρ : z = rhoOfInjectivePath γ hγ t := by
      apply OnePoint.coe_eq_coe.mp
      rw [hz]
      exact (onePointToZ_coe _ _).symm
    exact hzKc (hzρ ▸ hmemK)
  · have : γ tI = ∞ := by simpa using hinf
    exact path_ne_infty_of_lt γ hγ t this

/-- **A tame proper ray from an injective proper ray with local flatness at interior points.**
The hypothesis `hflat` is the local slice-chart property at interior parameters; it is the exact
geometric input that `exists_injective_path_to_infty` does not provide. -/
theorem exists_tameProperRay_of_injective_path [T2Space Z]
    (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ)
    (hflat : ∀ t : ↥(Ioo (0 : ℝ) 1),
      ∃ φ : OpenPartialHomeomorph Z (ℝ × ℝ),
        rhoOfInjectivePath γ hγ
            ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈ φ.source ∧
          IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
            (range (rhoOfInjectivePath γ hγ))) :
    Nonempty (TameProperRay Z p) :=
  ⟨{ rho := rhoOfInjectivePath γ hγ
     rho_zero := rhoOfInjectivePath_zero γ hγ
     continuous_rho := continuous_rhoOfInjectivePath γ hγ
     injective_rho := injective_rhoOfInjectivePath γ hγ
     interior_flat := hflat
     escapes := escapes_rhoOfInjectivePath γ hγ }⟩

/-- **A boundary tame ray from an injective proper ray, interior flatness and a base half-strip.**
This factors `TameBoundaryRay` into the two geometric inputs that remain to be constructed from a
bicollar and a boundary loop:
* `hflat` — local slice charts along the interior of the ray;
* `hbase` — the half-plane base chart at `p ∈ bd`, with `bd` mapped to `{x = 0}` and the ray to
  `(t, 0)`.

The `boundary` condition says the ray meets `bd` only at its basepoint. -/
theorem exists_tameBoundaryRay_of_injective_path_and_base [T2Space Z] {bd : Set Z}
    (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ)
    (hflat : ∀ t : ↥(Ioo (0 : ℝ) 1),
      ∃ φ : OpenPartialHomeomorph Z (ℝ × ℝ),
        rhoOfInjectivePath γ hγ
            ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩ ∈ φ.source ∧
          IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
            (range (rhoOfInjectivePath γ hγ)))
    (hp : p ∈ bd)
    (hboundary : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 → rhoOfInjectivePath γ hγ t ∉ bd)
    (hbase : ∃ φ : OpenPartialHomeomorph Z HalfPlaneModel,
      p ∈ φ.source ∧
        (∀ z ∈ φ.source, z ∈ bd ↔ (φ z).val.1 = 0) ∧
        (∀ t : ↥(Ico (0 : ℝ) 1), rhoOfInjectivePath γ hγ t ∈ φ.source →
          (φ (rhoOfInjectivePath γ hγ t)).val.1 = (t : ℝ) ∧
            (φ (rhoOfInjectivePath γ hγ t)).val.2 = 0)) :
    Nonempty (TameBoundaryRay Z bd p) := by
  let R : TameProperRay Z p :=
    { rho := rhoOfInjectivePath γ hγ
      rho_zero := rhoOfInjectivePath_zero γ hγ
      continuous_rho := continuous_rhoOfInjectivePath γ hγ
      injective_rho := injective_rhoOfInjectivePath γ hγ
      interior_flat := hflat
      escapes := escapes_rhoOfInjectivePath γ hγ }
  exact ⟨{ ray := R,
            hp := hp,
            boundary := hboundary,
            base_halfstrip := hbase }⟩

/-- Every point of a noncompact preconnected locally compact σ-compact Hausdorff locally
path-connected space starts a simple proper ray. -/
theorem exists_simpleProperRay_of_noncompact_preconnected
    [T2Space Z] [WeaklyLocallyCompactSpace Z] [LocallyPathConnectedSpace Z]
    [SigmaCompactSpace Z] [PreconnectedSpace Z] [NoncompactSpace Z] (p : Z) :
    ∃ γ : Path (p : OnePoint Z) ∞, Function.Injective γ := by
  apply exists_injective_path_to_infty
  intro z hz
  rw [PreconnectedSpace.connectedComponent_eq_univ z] at hz
  exact (noncompact_univ Z) hz

end

end TauCeti

end
