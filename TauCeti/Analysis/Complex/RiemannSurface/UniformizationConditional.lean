/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.CutPresentationAssembly
public import TauCeti.Topology.Retraction.EdgeLimitContinuity
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.RegularExhaustion
public import TauCeti.Analysis.Complex.RiemannSurface.UniformizationClassification
public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.LocalBarrierAssembly

/-!
# Conditional uniformization from a regular filled-hull exhaustion with cut presentations

This file assembles the conditional final theorem for a noncompact simply connected Riemann
surface `X`: a regular filled-hull exhaustion, a compatible finite closed cover, and a
`CutPresentation` of every branch produce an `A3Exhaustion` whose stages are the open filled hulls
(`TauCeti.exists_a3Exhaustion_of_regularFilledHull_with_cutPresentations`), the analytic local
barriers at the frontiers of those stages are supplied automatically from regularity
(`localBarrier_of_regularFilledHull_stage`), and the classification layer turns the resulting
bordered-disc exhaustion into the three-case (equivalently, the noncompact two-case) uniformization
statement.

This is a **conditional** result. The intermediate theorems keep the geometric inputs explicit,
while the final theorems at the end of the file discharge the regular exhaustion (via
`exists_regularFilledHullExhaustion_complex`, from `TauCeti.exists_filledHull_open_exhaustion`) and
the finite closed cover (singleton cover `Z n () = (interior (L n))ᶜ`).

**Final residual assumptions.** In the final theorem
`classification_of_regularFilledHull_exhaustion_of_existsBranchCut` the only explicit data are:

* `p : X`, and the existence of a regular filled-hull exhaustion `(K, L, g, hK, hL)`: regular
  values `0` of `g n`, `K n = {x | g n x ≤ 0}`, `p ∈ interior (K n)`, connected stages `K n` and
  `interior (K n)`, and `L n = relCompactFilledHull X (K n)`;
* for every complement branch `↥((interior (L n))ᶜ)`, an `EdgeRayCutRaw` with four fields:
  `S : SimpleBoundaryLoop`, `γ` based at `S.P.gamma 0`, `hN : RayProductNeighborhood` (including
  `hfin`), and `hEdge : EdgeLimitMatch`.

Everything else is automatic: the singleton cover and its five compatibility conditions
(`singletonCover_compat`), interior preconnectedness `hLpre`, boundary connectedness of stage
frontiers (`isConnected_frontier_of_branchCut`), closedness of branch boundaries, ray injectivity
and the ray–boundary condition (`hray_injective`, `hray_bd`), the basepoint, normality of `SlitY`
(`normalSpace_slitY_of_normal`), and normality of `X` from `[T2Space X]` and
`[SecondCountableTopology X]`; `EdgeLimitMatch` derives `hEdgeMatch`
(`continuous_thetaSrc_of_edgeLimitMatch`). The remaining hard geometric inputs are the existence of
`SimpleBoundaryLoop` (or the weaker `BoundaryLoopSection` loop + continuous section interface in
`BoundaryLoopSection.lean`), the existence of `RayProductNeighborhood`, and the edge limits
`EdgeLimitMatch` (not implied by `RayProductNeighborhood` and a loop alone). If a stage frontier is
disconnected, a single `SimpleBoundaryLoop` for the whole complement branch cannot exist and a
multi-branch cover (using `boundaryComponentsData_relCompactFilledHull_nonempty`) is required.

The classification layer assumes `[ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
[SecondCountableTopology X] [SimplyConnectedSpace X]` (and `[NoncompactSpace X]` for the noncompact
branch); the `C¹` structure needed for local barriers is derived from `C^ω` by
`IsManifold.of_ne_zero`.

## Main results

* `localBarrier_of_regularFilledHull_stage`: local barriers at the frontier of the open stages
  `interior (relCompactFilledHull X {g n ≤ 0})`, from
  `TauCeti.RiemannSurface.isLocalBarrierAt_interior_relCompactFilledHull`.
* `nonempty_borderedDiscExhaustion_of_regularFilledHull_stage`: the conditional
  `BorderedDiscExhaustion`.
* `classification_of_regularFilledHull_exhaustion`: the conditional three-case classification.
* `noncompact_classification_of_regularFilledHull_exhaustion`: the conditional noncompact two-case
  classification (`X ≃ ℂ` or `X ≃ 𝔻`).
* `classification_of_regularFilledHull_exhaustion_of_rayCutData`: the same from the explicit
  geometric data `RayCutData` (`RayProductNeighborhood`, `BoundaryLoopWithBasepoint`,
  `hEdgeMatch`) instead of abstract `CutPresentation`s; slit-surface normality is derived from
  `[NormalSpace X]`.
* `classification_exclusive_of_regularFilledHull_exhaustion`: the exclusive three-case version.
* `classification_of_regularFilledHull_exhaustion_of_rayCutRaw`: the same from the raw per-branch
  data `RayCutRaw` (`SimpleBoundaryLoop` with basepoint `S.P.gamma 0`, `RayProductNeighborhood`,
  `hEdgeMatch`); branch-boundary closedness is derived from `isClosed_frontier`, slit-surface
  normality from `[NormalSpace X]`, and ray injectivity from `hN`.
* `classification_of_regularFilledHull_exhaustion_of_edgeLimitRaw`: the same from `EdgeRayCutRaw`
  (fields `S`, `γ` based at `S.P.gamma 0`, `hN`, `hEdge`), where `EdgeLimitMatch` replaces
  `hEdgeMatch` (`continuous_thetaSrc_of_edgeLimitMatch` derives it); `hγ`, `hbd` and normality are
  derived as above.
* `exists_regularFilledHullExhaustion_complex`: a regular filled-hull exhaustion for a complex
  manifold together with the singleton closed cover `singletonCover L` and its compatibility
  conditions (from `TauCeti.exists_filledHull_open_exhaustion`).
* `classification_of_regularFilledHull_exhaustion_of_branchCut`: the conditional three-case
  classification with the finite closed cover discharged (singleton cover of the complement
  branches), `hLpre` derived from `hK` and `hL`, and boundary connectedness of the stage frontiers
  derived from `hraw`; the remaining inputs are the regular exhaustion data and per-branch
  `EdgeRayCutRaw` for `↥((interior (L n))ᶜ)`.
* `classification_of_regularFilledHull_exhaustion_of_existsBranchCut`: the same from the mere
  existence of such a regular exhaustion and branch cut data; only `p` is given explicitly.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace TauCeti.SurfaceUniformization

/-! ## Local barriers on regular filled-hull stages -/

/-- **Local barriers at the frontier of the open regular filled-hull stages.** If `E` is an
`A3Exhaustion` with stages `interior (relCompactFilledHull X {g n ≤ 0})`, `0` is a regular value of
each `g n`, and the sublevels are preconnected with nonempty interior, then every frontier point of
every stage admits a local barrier. -/
theorem localBarrier_of_regularFilledHull_stage
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
    (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hreg : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0)
    (hKpre : ∀ n, IsPreconnected {x | g n x ≤ 0})
    (hKne : ∀ n, (interior {x | g n x ≤ 0}).Nonempty)
    (E : A3Exhaustion X)
    (hstage : ∀ n, E.stage n = interior (relCompactFilledHull X {x | g n x ≤ 0})) :
    ∀ n, ∀ q ∈ frontier (E.stage n),
      ∃ b : X → ℝ, TauCeti.RiemannSurface.IsLocalBarrierAt (E.stage n) q b := by
  intro n q hq
  rw [hstage n] at hq ⊢
  have : IsManifold 𝓘(ℂ) 1 X :=
    (inferInstance : IsManifold 𝓘(ℂ) ω X).of_ne_zero (n := 1) (by simp)
  have hrealInf : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero (n := ∞) (m := ω) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) ω X)
  have : LocallyConnectedSpace X := by
    have : LocallyPathConnectedSpace X := (𝓘(ℂ)).locallyPathConnectedSpace_of_chartedSpace X
    infer_instance
  have hg2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 (g n) := (g n).contMDiff.of_le (by simp)
  exact TauCeti.RiemannSurface.isLocalBarrierAt_interior_relCompactFilledHull hg2 (hreg n)
    (filledHullRegularity_of_isRegularValue (g n).contMDiff (hreg n) (hKpre n) (hKne n)) hq

/-! ## Conditional bordered-disc exhaustion -/

/-- **Conditional bordered-disc exhaustion from a regular filled-hull exhaustion with per-branch
cut presentations.** Given the explicit regular exhaustion data `p`, `K`, `L`, `g` with
regularity/connectedness hypotheses `hK`, filled-hull identification `hL` and interior
preconnectedness `hLpre`, a finite closed cover `Z n i` compatible with the filled hulls
(`hZclosed`, `hcover`, `hinter`, `hfront_sub_L`, `hZL_sub_front`), and a `CutPresentation` of
every branch with respect to its frontier, `X` admits a bordered-disc exhaustion. The local
barriers are supplied automatically from the regularity of `g`; the `C¹` structure needed for them
is derived from `[IsManifold 𝓘(ℂ) ω X]` (the separate `[IsManifold 𝓘(ℂ) 1 X]` hypothesis is only
the `C¹` instance required in the statement). -/
theorem nonempty_borderedDiscExhaustion_of_regularFilledHull_stage
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [NoncompactSpace X] [SimplyConnectedSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hcut : ∀ n i, CutPresentation ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    Nonempty (TauCeti.RiemannSurface.BorderedDiscExhaustion X) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H := ℂ) (M := X)
  have : WeaklyLocallyCompactSpace X := inferInstance
  have hrealInf : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero (n := ∞) (m := ω) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) ω X)
  obtain ⟨E, hE⟩ := TauCeti.exists_a3Exhaustion_of_regularFilledHull_with_cutPresentations
    (E := ℂ) (H := ℂ) (IM := 𝓘(ℝ, ℂ)) p K L g hK hL hLpre Z hZclosed hcover hinter
    hfront_sub_L hZL_sub_front hcut
  have hbar : ∀ n, ∀ q ∈ frontier (E.stage n),
      ∃ b : X → ℝ, TauCeti.RiemannSurface.IsLocalBarrierAt (E.stage n) q b := by
    refine localBarrier_of_regularFilledHull_stage (E := E) g (fun n => (hK n).1)
      (fun n => by rw [← (hK n).2.1]; exact (hK n).2.2.2.1.isPreconnected)
      (fun n => by rw [← (hK n).2.1]; exact ⟨p, (hK n).2.2.1⟩) ?_
    intro n
    rw [hE n, (hK n).2.1]
  exact TauCeti.nonempty_borderedDiscExhaustion_of_A3 E hbar

/-! ## Conditional classification theorems -/

/-- **Conditional three-case uniformization from a regular filled-hull exhaustion with cut
presentations.** This is the conditional final theorem: it assumes the regular exhaustion data
`p`, `K`, `L`, `g` and its hypotheses `hK`, `hL`, `hLpre`, the finite closed cover `Z n i` with
`hZclosed`, `hcover`, `hinter`, `hfront_sub_L`, `hZL_sub_front`, and a `CutPresentation` of every
branch with respect to its frontier (`RayProductNeighborhood`, `BoundaryLoopWithBasepoint`, and
`hEdgeMatch` feed into such presentations via
`TauCeti.cutPresentation_of_rayNeighborhood_of_edgeMatch`; normality of `SlitY c` is derived from
`[NormalSpace ↥(Z n i)]` by `TauCeti.normalSpace_slitY_of_normal`). Local barriers are supplied
automatically from regularity. The statement is **conditional** on all these inputs; none of them
is discharged here. -/
theorem classification_of_regularFilledHull_exhaustion
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hcut : ∀ n i, CutPresentation ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  have : IsManifold 𝓘(ℂ) 1 X := (inferInstance : IsManifold 𝓘(ℂ) ω X).of_ne_zero (n := 1) (by simp)
  exact classification_of_exhaustion (X := X)
    (nonempty_borderedDiscExhaustion_of_regularFilledHull_stage
      p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front hcut)

/-- **Conditional noncompact two-case classification.** Under the hypotheses of
`classification_of_regularFilledHull_exhaustion` and `[NoncompactSpace X]`, `X` is
`C^ω`-diffeomorphic to `ℂ` or to the open unit disc. -/
theorem noncompact_classification_of_regularFilledHull_exhaustion
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hcut : ∀ n i, CutPresentation ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) := by
  have : IsManifold 𝓘(ℂ) 1 X := (inferInstance : IsManifold 𝓘(ℂ) ω X).of_ne_zero (n := 1) (by simp)
  exact noncompact_classification (X := X)
    (nonempty_borderedDiscExhaustion_of_regularFilledHull_stage
      p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front hcut)

/-- **Conditional exclusive three-case classification.** Exactly one of the three models occurs
under the hypotheses of `classification_of_regularFilledHull_exhaustion`. -/
theorem classification_exclusive_of_regularFilledHull_exhaustion
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hcut : ∀ n i, CutPresentation ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    (Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∧
      ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∧
      ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω)) ∨
    (¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∧
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∧
      ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω)) ∨
    (¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∧
      ¬ Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∧
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω)) := by
  have : IsManifold 𝓘(ℂ) 1 X := (inferInstance : IsManifold 𝓘(ℂ) ω X).of_ne_zero (n := 1) (by simp)
  exact classification_exclusive (X := X)
    (nonempty_borderedDiscExhaustion_of_regularFilledHull_stage
      p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front hcut)

/-! ## The same conditional classification from explicit ray-cut data -/

/-- **Conditional three-case uniformization from explicit per-branch ray-cut data.** This is
`classification_of_regularFilledHull_exhaustion` with the per-branch `CutPresentation` assumption
replaced by `RayCutData`: for every branch `Z n i`, a simple proper ray `γ` with a product
neighbourhood `RayProductNeighborhood`, a boundary loop `BoundaryLoopWithBasepoint`, and the
source-level continuity `hEdgeMatch` of the boundary coordinate. All of these are explicit; the
local barriers are supplied from regularity. Closedness of the branch boundary
`Subtype.val⁻¹' frontier (Z n i)` is derived from `isClosed_frontier`, and normality of the slit
surface is derived from the normal branch `↥(Z n i)` (`CutSlitNormality`), where normality of `X`
follows from `[T2Space X]` and `[SecondCountableTopology X]`. -/
theorem classification_of_regularFilledHull_exhaustion_of_rayCutData
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hdata : ∀ n i, RayCutData ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H := ℂ) (M := X)
  have : WeaklyLocallyCompactSpace X := inferInstance
  have : NormalSpace X := NormalSpace.of_regularSpace_secondCountableTopology
  exact classification_of_regularFilledHull_exhaustion
    p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front
    (fun n i => by
      have : NormalSpace ↥(Z n i) := (hZclosed n i).isClosedEmbedding_subtypeVal.normalSpace
      exact (hdata n i).toCutPresentation
        (isClosed_frontier.preimage continuous_subtypeVal))

/-- **Conditional three-case uniformization from the raw geometric branch data `RayCutRaw`.**
This is `classification_of_regularFilledHull_exhaustion` with the per-branch `CutPresentation`
assumption replaced by the raw geometric data: for every branch `Z n i`, a simple proper ray `γ`
based at `S.P.gamma 0` for a `SimpleBoundaryLoop` `S`, a product neighbourhood
`RayProductNeighborhood`, and the source-level continuity `hEdgeMatch` of the boundary coordinate.
The basepoint is `S.P.gamma 0` (no separate field), injectivity of `γ` follows from `hN`
(`RayProductNeighborhood.hray_injective`), closedness of the branch boundary is derived from
`isClosed_frontier`, and normality of the slit surface is derived from the normal branch
`↥(Z n i)` (`CutSlitNormality`). All geometric inputs, together with the regular exhaustion data
and cover compatibility, remain explicit hypotheses; the local barriers are supplied automatically
from regularity. -/
theorem classification_of_regularFilledHull_exhaustion_of_rayCutRaw
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hraw : ∀ n i, RayCutRaw ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) :=
  classification_of_regularFilledHull_exhaustion_of_rayCutData
    p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front
    (fun n i => (hraw n i).toRayCutData)

/-- **Conditional three-case uniformization from raw branch data with bare edge limits.**
This is `classification_of_regularFilledHull_exhaustion` with the per-branch assumptions given by
`TauCeti.EdgeRayCutRaw`: a `SimpleBoundaryLoop` `S`, a simple proper ray `γ` based at `S.P.gamma 0`,
a product neighbourhood `RayProductNeighborhood`, and the raw edge limits `EdgeLimitMatch` at the
basepoint (`0` on the `Np` edge, `1` on the `Nm` edge). The source-level continuity `hEdgeMatch`
is no longer an independent hypothesis: it is derived by
`TauCeti.continuous_thetaSrc_of_edgeLimitMatch`; injectivity of `γ` follows from `hN`
(`RayProductNeighborhood.hray_injective`), closedness of the branch boundary is derived from
`isClosed_frontier`, and normality of the slit surface from the normal branch `↥(Z n i)`
(`CutSlitNormality`). The remaining inputs (regular exhaustion data, cover compatibility) are the
same explicit hypotheses as before. -/
theorem classification_of_regularFilledHull_exhaustion_of_edgeLimitRaw
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))))
    {ι : Type*} [Finite ι] (Z : ℕ → ι → Set X)
    (hZclosed : ∀ n i, IsClosed (Z n i))
    (hcover : ∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ Z n i)
    (hinter : ∀ n i j, i ≠ j → Z n i ∩ Z n j ⊆ relCompactFilledHull X (K n))
    (hfront_sub_L : ∀ n i, frontier (range (Subtype.val : ↥(Z n i) → X)) ⊆
      relCompactFilledHull X (K n))
    (hZL_sub_front : ∀ n i, relCompactFilledHull X (K n) ∩
      range (Subtype.val : ↥(Z n i) → X) ⊆ frontier (range (Subtype.val : ↥(Z n i) → X)))
    (hraw : ∀ n i, EdgeRayCutRaw ↥(Z n i)
      ((Subtype.val : ↥(Z n i) → X) ⁻¹' frontier (Z n i))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) :=
  classification_of_regularFilledHull_exhaustion_of_rayCutData
    p K L g hK hL hLpre Z hZclosed hcover hinter hfront_sub_L hZL_sub_front
    (fun n i => (hraw n i).toRayCutData
      (isClosed_frontier.preimage continuous_subtypeVal))

/-! ## Discharging the regular exhaustion and the finite cover -/

/-- **Regular filled-hull exhaustion for a complex manifold, with the singleton cover.**
For a complex `C^ω` manifold `X` which is second countable, simply connected and noncompact
(hence real `C^∞` by `IsManifold.restrictScalars_of_ne_zero`, locally compact, sigma-compact and
preconnected), `p` admits a regular filled-hull exhaustion `K`, `L`, `g` together with the
singleton closed cover `TauCeti.singletonCover L` and all its compatibility conditions. -/
theorem exists_regularFilledHullExhaustion_complex
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X) :
    ∃ (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯),
      (∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = relCompactFilledHull X (K n)) ∧
      (∀ n, IsPreconnected (interior (L n))) ∧
      (∀ n, IsConnected (L n) ∧ p ∈ interior (L n) ∧ frontier (L n) ⊆ K n) ∧
      (∀ n i, IsClosed (TauCeti.singletonCover L n i)) ∧
      (∀ n x, x ∈ relCompactFilledHull X (K n) ∨ ∃ i, x ∈ TauCeti.singletonCover L n i) ∧
      (∀ n i j, i ≠ j → TauCeti.singletonCover L n i ∩ TauCeti.singletonCover L n j ⊆
        relCompactFilledHull X (K n)) ∧
      (∀ n i, frontier (range (Subtype.val : ↥(TauCeti.singletonCover L n i) → X)) ⊆
        relCompactFilledHull X (K n)) ∧
      (∀ n i, relCompactFilledHull X (K n) ∩
        range (Subtype.val : ↥(TauCeti.singletonCover L n i) → X) ⊆
        frontier (range (Subtype.val : ↥(TauCeti.singletonCover L n i) → X))) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H := ℂ) (M := X)
  have : SigmaCompactSpace X := inferInstance
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero (n := ∞) (m := ω) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) ω X)
  have : PreconnectedSpace X := inferInstance
  exact TauCeti.exists_regularFilledHullExhaustion_with_singletonCover (X := X) p

/-- **Boundary connectedness of stage frontiers from branch cut data.** For a regular filled-hull
exhaustion and per-branch `EdgeRayCutRaw` on the complement branches, every stage frontier
`frontier (L n)` is connected: the simple boundary loop of `hraw n` maps surjectively onto the
branch boundary, whose image in `X` is `frontier ((interior (L n))ᶜ) = frontier (L n)`. -/
theorem isConnected_frontier_of_branchCut
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hraw : ∀ n, EdgeRayCutRaw ↥((interior (L n))ᶜ)
      ((Subtype.val : ↥((interior (L n))ᶜ) → X) ⁻¹' frontier ((interior (L n))ᶜ))) :
    ∀ n, IsConnected (frontier (L n)) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero (n := ∞) (m := ω) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) ω X)
  have : LocallyConnectedSpace X := by
    have : LocallyPathConnectedSpace X := (𝓘(ℂ)).locallyPathConnectedSpace_of_chartedSpace X
    infer_instance
  have hfront_eq : ∀ n, frontier ((interior (L n))ᶜ) = frontier (L n) := by
    intro n
    have hKpre : IsPreconnected {x | g n x ≤ 0} := by
      rw [← (hK n).2.1]
      exact (hK n).2.2.2.1.isPreconnected
    have hKne : (interior {x | g n x ≤ 0}).Nonempty := by
      rw [← (hK n).2.1]
      exact ⟨p, (hK n).2.2.1⟩
    have hFr : FilledHullRegularity (X := X) {x | g n x ≤ 0} :=
      TauCeti.filledHullRegularity_of_isRegularValue (g n).contMDiff (hK n).1 hKpre hKne
    have hreg : closure (interior (L n)) = L n := by
      rw [hL n, (hK n).2.1]
      exact TauCeti.closure_interior_relCompactFilledHull hFr
    exact TauCeti.frontier_compl_interior_eq_frontier ((L.isCompact n).isClosed) hreg
  intro n
  -- Boundary connectedness of each stage frontier, derived from the simple boundary loop in `hraw`.
  let Zc : Set X := (interior (L n))ᶜ
  let bd : Set ↥Zc := (Subtype.val : ↥Zc → X) ⁻¹' frontier Zc
  let gI : I → X := fun t => ((hraw n).S.P.gamma t : X)
  have hg_cont : Continuous gI :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp (hraw n).S.P.gamma.continuous)
  have hg_range : range gI = frontier (L n) := by
    have hbd_range : range (fun b : ↥bd => ((b : ↥Zc) : X)) = frontier Zc := by
      have hZc_closed : IsClosed Zc := isOpen_interior.isClosed_compl
      have hsub : frontier Zc ⊆ Zc := by
        calc frontier Zc ⊆ closure Zc := frontier_subset_closure
          _ = Zc := hZc_closed.closure_eq
      ext x
      constructor
      · rintro ⟨b, rfl⟩
        exact b.property
      · intro hx
        exact ⟨⟨⟨x, hsub hx⟩, hx⟩, rfl⟩
    have h1 : range gI = range (fun b : ↥bd => ((b : ↥Zc) : X)) := by
      rw [show gI = (fun b : ↥bd => ((b : ↥Zc) : X)) ∘ (hraw n).S.P.gamma from rfl]
      rw [Set.range_comp, Set.range_eq_univ.mpr (hraw n).S.P.surjective, Set.image_univ]
    rw [h1, hbd_range, hfront_eq n]
  exact hg_range ▸ isConnected_range hg_cont

/-- **Conditional uniformization from a regular filled-hull exhaustion and branch cut data for the
singleton complement branches.** This is `classification_of_regularFilledHull_exhaustion` with the
finite closed cover discharged: the cover is the singleton cover
`Z n () = (interior (L n))ᶜ`, and all five compatibility conditions are proved from regularity of
`g` and the filled-hull identification `hL` (`TauCeti.singletonCover_compat`); the interior
preconnectedness `hLpre` is also derived from `hK` and `hL`
(`TauCeti.isPreconnected_interior_relCompactFilledHull_of_isRegularValue`). The only remaining
geometric input is `hraw : ∀ n, EdgeRayCutRaw ↥((interior (L n))ᶜ) ...`: the per-branch cut data for
the complement branches (fields `S : SimpleBoundaryLoop`, `γ` based at `S.P.gamma 0`, `hN :
RayProductNeighborhood`, and `EdgeLimitMatch`; injectivity of `γ`, closedness of the branch
boundary and normality are derived).

Boundary connectedness of each stage frontier is *derived*, not assumed: it is proved as
`TauCeti.SurfaceUniformization.isConnected_frontier_of_branchCut` from `hraw` (the simple boundary
loop of the complement branch maps surjectively onto the branch boundary, whose image in `X` is
`frontier ((interior (L n))ᶜ) = frontier (L n)`). Consequently, if a stage frontier were
disconnected, no such `EdgeRayCutRaw` (with a single `SimpleBoundaryLoop`) could exist, and a
multi-branch cover (or a finite family of boundary loops) would be required instead. -/
theorem classification_of_regularFilledHull_exhaustion_of_branchCut
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X) (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
    (hK : ∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
      p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n)))
    (hL : ∀ n, L n = relCompactFilledHull X (K n))
    (hraw : ∀ n, EdgeRayCutRaw ↥((interior (L n))ᶜ)
      ((Subtype.val : ↥((interior (L n))ᶜ) → X) ⁻¹' frontier ((interior (L n))ᶜ))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero (n := ∞) (m := ω) (by simp)
      (inferInstance : IsManifold 𝓘(ℂ) ω X)
  have : LocallyConnectedSpace X := by
    have : LocallyPathConnectedSpace X := (𝓘(ℂ)).locallyPathConnectedSpace_of_chartedSpace X
    infer_instance
  have hLpre : ∀ n, IsPreconnected (interior (relCompactFilledHull X (K n))) := by
    intro n
    have hKset : K n = {x | g n x ≤ 0} := (hK n).2.1
    have hKpre : IsPreconnected {x | g n x ≤ 0} := by
      rw [← hKset]
      exact (hK n).2.2.2.1.isPreconnected
    have hKne : (interior {x | g n x ≤ 0}).Nonempty := by
      rw [← hKset]
      exact ⟨p, (hK n).2.2.1⟩
    rw [hKset]
    exact TauCeti.isPreconnected_interior_relCompactFilledHull_of_isRegularValue (g n).contMDiff
      (hK n).1 hKpre hKne
  obtain ⟨hZclosed, hcover, hinter, hfront_sub_L, hZL_sub_front⟩ :=
    TauCeti.singletonCover_compat p g hK hL
  exact classification_of_regularFilledHull_exhaustion_of_edgeLimitRaw
    p K L g hK hL hLpre (TauCeti.singletonCover L)
    hZclosed hcover hinter hfront_sub_L hZL_sub_front
    (fun n i => by simpa only [TauCeti.singletonCover] using hraw n)

/-- **Conditional uniformization from the existence of a regular filled-hull exhaustion and branch
cut data for its singleton complement branches.** Only `p` is given: the hypothesis `h` supplies
some regular filled-hull exhaustion `(K, L, g, hK, hL)` together with an `EdgeRayCutRaw` for every
complement branch `↥((interior (L n))ᶜ)` (fields `S`, `γ` based at `S.P.gamma 0`, `hN`, `hEdge`).
Boundary connectedness of the stage frontiers is derived from `hraw`, `hLpre` is derived from `hK`
and `hL`, and the singleton cover compatibility from `TauCeti.singletonCover_compat`. -/
theorem classification_of_regularFilledHull_exhaustion_of_existsBranchCut
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [SimplyConnectedSpace X] [NoncompactSpace X]
    (p : X)
    (h : ∃ (K L : CompactExhaustion X) (g : ℕ → C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯)
      (_hraw : ∀ n, EdgeRayCutRaw ↥((interior (L n))ᶜ)
        ((Subtype.val : ↥((interior (L n))ᶜ) → X) ⁻¹' frontier ((interior (L n))ᶜ))),
      (∀ n, IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = relCompactFilledHull X (K n))) :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  obtain ⟨K, L, g, hraw, hK, hL⟩ := h
  exact classification_of_regularFilledHull_exhaustion_of_branchCut
    p K L g hK hL hraw

end TauCeti.SurfaceUniformization

end

end
