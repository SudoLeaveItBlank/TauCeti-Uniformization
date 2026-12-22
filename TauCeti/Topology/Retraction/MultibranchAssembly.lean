/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.MultibranchCover
public import TauCeti.Topology.Retraction.CutPresentationAssembly
public import TauCeti.Analysis.Complex.RiemannSurface.UniformizationConditional

/-!
# Assembly from a stage-dependent multi-branch cover to an `A3Exhaustion`

`MultibranchCover.exists_multibranchCover_of_regular_sublevel` produces, for each regular
sublevel stage, a finite family of complementary components; the number of branches can depend on
the stage.  This file avoids changing the fixed-index interface of `UniformizationConditional`:

* at each stage, `retractionOfCutPresentation` turns the per-branch `CutPresentation` into a
  per-branch retraction to the filled hull;
* `exists_retraction_of_finite_closed_components_of_inter_eq` merges the finite stage family into a
  single retraction `ρ n : C(X, relCompactFilledHull X (K n))`;
* `exists_a3RetractionExhaustion_of_filledHull` and `InwardFlowData` give a stage-explicit
  `A3Exhaustion`;
* `localBarrier_of_regularFilledHull_stage` and `classification_of_A3Exhaustion` then give the
  final three-case classification.

The per-stage multi-branch cover and its per-branch `CutPresentation`s are explicit hypotheses of
the assembly theorem; the construction of those cut presentations is the remaining geometric gap.
-/

public section

open Set Topology
open scoped ContDiff Manifold unitInterval

namespace TauCeti

noncomputable section

/-- **Stage-dependent multibranch assembly.** For a regular filled-hull exhaustion of a simply
connected noncompact manifold, if every stage admits a finite closed cover by closed sets `Z`
compatible with the filled hull (the five cover conditions produced by
`exists_multibranchCover_of_regular_sublevel`) and every branch carries a `CutPresentation` with
respect to its frontier, then `X` admits an `A3Exhaustion` whose stages are the open filled hulls.
The index type of the stage cover is allowed to depend on the stage. -/
theorem exists_a3Exhaustion_of_regularFilledHull_with_multibranchCuts
    {E H : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold IM ∞ X]
    [T2Space X] [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [NoncompactSpace X]
    [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮IM, X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue IM 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    (hstage : ∀ n, ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set X),
      ((∀ i, IsClosed (Z i)) ∧
        (∀ x : X, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z i) ∧
        (∀ i j, i ≠ j → Z i ∩ Z j ⊆ relCompactFilledHull X (K n)) ∧
        (∀ i, frontier (range (Subtype.val : ↥(Z i) → X)) ⊆
          relCompactFilledHull X (K n)) ∧
        (∀ i, relCompactFilledHull X (K n) ∩
          range (Subtype.val : ↥(Z i) → X) ⊆
          frontier (range (Subtype.val : ↥(Z i) → X)))) ∧
        Nonempty (∀ i, CutPresentation ↥(Z i)
          ((Subtype.val : ↥(Z i) → X) ⁻¹' frontier (Z i)))) :
    ∃ E : A3Exhaustion X, ∀ n, E.stage n = interior (relCompactFilledHull X (K n)) := by
  classical
  have : LocallyPathConnectedSpace X := IM.locallyPathConnectedSpace_of_chartedSpace X
  have : LocallyConnectedSpace X := inferInstance
  have hKpre : ∀ n, IsPreconnected (K n) := fun n => (hK n).2.2.2.1.isPreconnected
  have hKne : ∀ n, (K n).Nonempty := fun n => ⟨p, interior_subset (hK n).2.2.1⟩
  have hp : ∀ n, p ∈ interior (K n) := fun n => (hK n).2.2.1
  have hLclosed : ∀ n, IsClosed (relCompactFilledHull X (K n)) := fun n => by
    apply isClosed_relCompactFilledHull
    rw [(hK n).2.1]
    exact isClosed_le (g n).contMDiff.continuous continuous_const
  -- Per-stage retractions to the filled hull.
  have hρ : ∀ n, ∃ ρ : C(X, relCompactFilledHull X (K n)),
      ∀ x : relCompactFilledHull X (K n), ρ x = x := by
    intro n
    obtain ⟨ι, hfin, Z, hprops, hcutne⟩ := hstage n
    obtain ⟨hZclosed, hcover, hinter, hfront_sub_L, hZL_sub_front⟩ := hprops
    let hcut : ∀ i, CutPresentation ↥(Z i)
        ((Subtype.val : ↥(Z i) → X) ⁻¹' frontier (Z i)) := Classical.choice hcutne
    let _ : Finite ι := hfin
    have hret : ∀ i, ∃ r : C(Z i, relCompactFilledHull X (K n)),
        ∀ x : Z i, (x : X) ∈ relCompactFilledHull X (K n) → (r x : X) = x := by
      intro i
      have hcut' : CutPresentation ↥(Z i)
          ((Subtype.val : ↥(Z i) → X) ⁻¹'
            frontier (range (Subtype.val : ↥(Z i) → X))) := by
        rw [Subtype.range_coe]
        exact hcut i
      let R := retractionOfCutPresentation (L := relCompactFilledHull X (K n))
        (ι := (Subtype.val : ↥(Z i) → X)) IsEmbedding.subtypeVal
        (hfront_sub_L i) (hZL_sub_front i) hcut'
      exact ⟨R.val, fun x hx => R.property x hx⟩
    choose r hr using hret
    exact exists_retraction_of_finite_closed_components_of_inter_eq
      (hLclosed n) Z hZclosed hcover hinter r (fun i x hx => hr i x hx)
  choose ρ hρfix using hρ
  -- Inward-flow data on the regular filled-hull stages.
  have hOneSideAll : ∀ n, ∀ q ∈ frontier (relCompactFilledHull X (K n)),
      ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        interior (relCompactFilledHull X (K n)) ∩ O ⊆ {x | g n x < 0} := by
    intro n q hq
    have hKpre' : IsPreconnected {x | g n x ≤ 0} := by
      rw [← (hK n).2.1]
      exact (hK n).2.2.2.1.isPreconnected
    have hKne' : (interior {x | g n x ≤ 0}).Nonempty := by
      rw [← (hK n).2.1]
      exact ⟨p, (hK n).2.2.1⟩
    have hq' : q ∈ frontier (relCompactFilledHull X {x | g n x ≤ 0}) := by
      simpa [(hK n).2.1] using hq
    have h := oneSided_of_isRegularValue (IM := IM) (g := g n) (g n).contMDiff
      (hK n).1 hKpre' hKne' q hq'
    simpa [(hK n).2.1] using h
  have hInward : ∀ n, InwardFlowData (relCompactFilledHull X (K n)) := by
    intro n
    have hIn := inwardFlowDataOfRegularFilledHullStage K L g
      (fun n => (hK n).2.1) (fun n => (hK n).1) hL hOneSideAll n
    simpa [hL n] using hIn
  -- Assemble the retraction exhaustion and pass to the open stages.
  obtain ⟨E₀, hE₀⟩ := exists_a3RetractionExhaustion_of_filledHull K hKpre hKne p hp ρ hρfix
  let E : A3Exhaustion X := E₀.toA3Exhaustion
    (fun n => by rw [hE₀ n]; exact hLpre n)
    (fun n hSC => by
      rw [hE₀ n] at hSC ⊢
      exact (hInward n).isSimplyConnected_interior hSC)
  refine ⟨E, fun n => ?_⟩
  change interior (E₀.stage n) = interior (relCompactFilledHull X (K n))
  rw [hE₀ n]

/-- **Bordered-disc exhaustion from a stage-dependent multibranch cover.** Specialization of
`exists_a3Exhaustion_of_regularFilledHull_with_multibranchCuts` to a `C^ω` Riemann surface,
with local barriers supplied by `localBarrier_of_regularFilledHull_stage`. -/
theorem nonempty_borderedDiscExhaustion_of_regularFilledHull_multibranch
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [NoncompactSpace X] [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    (hstage : ∀ n, ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set X),
      ((∀ i, IsClosed (Z i)) ∧
        (∀ x : X, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z i) ∧
        (∀ i j, i ≠ j → Z i ∩ Z j ⊆ relCompactFilledHull X (K n)) ∧
        (∀ i, frontier (range (Subtype.val : ↥(Z i) → X)) ⊆
          relCompactFilledHull X (K n)) ∧
        (∀ i, relCompactFilledHull X (K n) ∩
          range (Subtype.val : ↥(Z i) → X) ⊆
          frontier (range (Subtype.val : ↥(Z i) → X)))) ∧
        Nonempty (∀ i, CutPresentation ↥(Z i)
          ((Subtype.val : ↥(Z i) → X) ⁻¹' frontier (Z i)))) :
    Nonempty (TauCeti.RiemannSurface.BorderedDiscExhaustion X) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero (n := ∞) (m := ω) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) ω X)
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H := ℂ) (M := X)
  have : WeaklyLocallyCompactSpace X := inferInstance
  obtain ⟨E, hE⟩ := exists_a3Exhaustion_of_regularFilledHull_with_multibranchCuts
    (E := ℂ) (H := ℂ) (IM := 𝓘(ℝ, ℂ)) p K L g hK hL hLpre hstage
  have hbar : ∀ n, ∀ q ∈ frontier (E.stage n),
      ∃ b : X → ℝ, TauCeti.RiemannSurface.IsLocalBarrierAt (E.stage n) q b := by
    refine TauCeti.SurfaceUniformization.localBarrier_of_regularFilledHull_stage (E := E) g
      (fun n => (hK n).1) ?_ ?_ ?_
    · intro n
      rw [← (hK n).2.1]
      exact (hK n).2.2.2.1.isPreconnected
    · intro n
      rw [← (hK n).2.1]
      exact ⟨p, (hK n).2.2.1⟩
    · intro n
      rw [hE n, (hK n).2.1]
  exact TauCeti.nonempty_borderedDiscExhaustion_of_A3 E hbar

/-- **Three-case uniformization from a stage-dependent multibranch cover.** This is the final
classification obtained from a regular filled-hull exhaustion together with per-stage multibranch
closed covers and per-branch `CutPresentation`s; the index type of the cover may depend on the
stage. -/
theorem classification_of_regularFilledHull_exhaustion_multibranch
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [NoncompactSpace X] [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    (hstage : ∀ n, ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set X),
      ((∀ i, IsClosed (Z i)) ∧
        (∀ x : X, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z i) ∧
        (∀ i j, i ≠ j → Z i ∩ Z j ⊆ relCompactFilledHull X (K n)) ∧
        (∀ i, frontier (range (Subtype.val : ↥(Z i) → X)) ⊆
          relCompactFilledHull X (K n)) ∧
        (∀ i, relCompactFilledHull X (K n) ∩
          range (Subtype.val : ↥(Z i) → X) ⊆
          frontier (range (Subtype.val : ↥(Z i) → X)))) ∧
        Nonempty (∀ i, CutPresentation ↥(Z i)
          ((Subtype.val : ↥(Z i) → X) ⁻¹' frontier (Z i)))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) :=
  TauCeti.SurfaceUniformization.classification_of_exhaustion
    (nonempty_borderedDiscExhaustion_of_regularFilledHull_multibranch
      p K L g hK hL hLpre hstage)

end

end TauCeti

end
