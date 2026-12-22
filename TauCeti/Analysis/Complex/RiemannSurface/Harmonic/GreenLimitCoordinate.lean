/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenLimitHurwitz
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Coordinate from a non-parabolic bordered-disc exhaustion (C2)

Combining the non-parabolic normalized limit theorem, injectivity via Hurwitz's theorem, and the
open mapping theorem gives a `Diffeomorph` from the surface onto an open subset of `ℂ`.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

namespace BorderedDiscExhaustion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [SecondCountableTopology X] (E : BorderedDiscExhaustion X)

omit [T2Space X] [SecondCountableTopology X] in
private lemma exists_diffeomorph_of_injective {g : X → ℂ}
    (hgMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hginj : Function.Injective g)
    (hne : ∀ x : X, ¬ EventuallyConst g (𝓝 x)) :
    ∃ (U : Opens ℂ) (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω),
      ∀ x : X, ((F x : U) : ℂ) = g x := by
  classical
  have hgOpen : IsOpenMap g :=
    isOpenMap_of_forall_not_eventuallyConst hgMD hne
  let U : Opens ℂ := ⟨Set.range g, hgOpen.isOpen_range⟩
  let gU : X → U := fun x => ⟨g x, Set.mem_range_self x⟩
  have hgU_cont : Continuous gU := hgMD.continuous.subtype_mk fun x =>
    Set.mem_range_self x
  have hgU_inj : Function.Injective gU := by
    intro x y hxy
    exact hginj (congrArg Subtype.val hxy)
  have hgU_surj : Function.Surjective gU := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hgU_open : IsOpenMap gU := by
    intro V hV
    have himg : gU '' V = Subtype.val ⁻¹' (g '' V) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · intro hy
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨x, hx, Subtype.ext hxy⟩
    rw [himg]
    exact (hgOpen V hV).preimage continuous_subtypeVal
  have hhomeo : IsHomeomorph gU :=
    IsHomeomorph.mk hgU_cont hgU_open ⟨hgU_inj, hgU_surj⟩
  let hhomeoEq := IsHomeomorph.homeomorph gU hhomeo
  have hgU_comp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (Subtype.val ∘ gU) := by
    have hEq : (Subtype.val ∘ gU : X → ℂ) = g := by
      funext x
      rfl
    rw [hEq]
    exact MDifferentiable.contMDiff (n := 1) hgMD
  have hgU_contMD : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 gU :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff U gU).mp hgU_comp
  have hgU_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) gU :=
    hgU_contMD.mdifferentiable one_ne_zero
  have hinv_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hhomeoEq.symm :=
    IsHomeomorph.mdifferentiable_symm hhomeo hgU_md
  let e : X ≃ U := hhomeoEq.toEquiv
  let F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω :=
    Diffeomorph.mk e (MDifferentiable.contMDiff hgU_md) (MDifferentiable.contMDiff hinv_md)
  exact ⟨U, F, fun x => rfl⟩

/-- **C2 in the non-parabolic case.** If the conformal radii at the base point are bounded below,
there is a biholomorphism from the surface onto an open subset of `ℂ`. -/
theorem exists_nonparabolic_coordinate
    (hderiv : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ E.tailDerivative n) :
    ∃ (g : X → ℂ) (U : Opens ℂ) (F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω),
      (∀ x : X, ((F x : U) : ℂ) = g x) ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
        deriv (fun z => g (E.chart.symm z)) (E.chart E.basepoint) ≠ 0 ∧
        Function.Injective g := by
  classical
  obtain ⟨φ, g, hφ, hgMD, _, hderiv_ne, hconv⟩ :=
    E.exists_nonparabolic_limit_embedding hderiv
  have hginj : Function.Injective g :=
    E.injective_of_nonparabolic_limit hφ hconv hgMD hderiv_ne
  have hne : ∀ x : X, ¬ EventuallyConst g (𝓝 x) :=
    E.not_eventuallyConst_of_deriv_ne_zero hgMD hderiv_ne
  obtain ⟨U, F, hF⟩ := exists_diffeomorph_of_injective hgMD hginj hne
  exact ⟨g, U, F, hF, hgMD, hderiv_ne, hginj⟩

/-- Corollary in the exact target shape: a `Diffeomorph` onto an open subset of `ℂ`. -/
theorem exists_nonparabolic_diffeomorph
    (hderiv : ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ E.tailDerivative n) :
    ∃ U : Opens ℂ, Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X U ω) := by
  obtain ⟨g, U, F, _, _, _, _⟩ := E.exists_nonparabolic_coordinate hderiv
  exact ⟨U, ⟨F⟩⟩

omit [T2Space X] [SecondCountableTopology X] in
/-- A holomorphic bijection from the surface onto `ℂ` gives a `Diffeomorph` onto `⊤ : Opens ℂ`. -/
theorem exists_diffeomorph_onto_complex {g : X → ℂ}
    (hgMD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hginj : Function.Injective g)
    (hgsurj : Function.Surjective g)
    (hne : ∀ x : X, ¬ EventuallyConst g (𝓝 x)) :
    ∃ F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (⊤ : Opens ℂ) ω,
      ∀ x : X, ((F x : (⊤ : Opens ℂ)) : ℂ) = g x := by
  classical
  let gU : X → (⊤ : Opens ℂ) := fun x => ⟨g x, trivial⟩
  have hgU_cont : Continuous gU := hgMD.continuous.subtype_mk fun _ => trivial
  have hgU_bij : Function.Bijective gU := by
    refine ⟨fun x y hxy => hginj (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨z, -⟩
    obtain ⟨x, rfl⟩ := hgsurj z
    exact ⟨x, rfl⟩
  have hgOpen : IsOpenMap g :=
    isOpenMap_of_forall_not_eventuallyConst hgMD hne
  have hgU_open : IsOpenMap gU := by
    intro V hV
    have himg : gU '' V = Subtype.val ⁻¹' (g '' V) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · intro hy
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨x, hx, Subtype.ext hxy⟩
    rw [himg]
    exact (hgOpen V hV).preimage continuous_subtypeVal
  have hhomeo : IsHomeomorph gU :=
    IsHomeomorph.mk hgU_cont hgU_open hgU_bij
  let hhomeoEq := IsHomeomorph.homeomorph gU hhomeo
  have hgU_comp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (Subtype.val ∘ gU) := by
    have hEq : (Subtype.val ∘ gU : X → ℂ) = g := by
      funext x
      rfl
    rw [hEq]
    exact MDifferentiable.contMDiff (n := 1) hgMD
  have hgU_contMD : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 gU :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (⊤ : Opens ℂ) gU).mp hgU_comp
  have hgU_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) gU :=
    hgU_contMD.mdifferentiable one_ne_zero
  have hinv_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hhomeoEq.symm :=
    IsHomeomorph.mdifferentiable_symm hhomeo hgU_md
  let e : X ≃ (⊤ : Opens ℂ) := hhomeoEq.toEquiv
  let F : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (⊤ : Opens ℂ) ω :=
    Diffeomorph.mk e (MDifferentiable.contMDiff hgU_md) (MDifferentiable.contMDiff hinv_md)
  exact ⟨F, fun x => rfl⟩

end BorderedDiscExhaustion

end TauCeti.RiemannSurface

end

end
