# Uniformization classification: full three-case target

> **Status (2026-12-22, `uniformization/a3-arc` HEAD `2d9849bbb8`):**
> **The unconditional three-case classification is proved.**
> `TauCeti.SurfaceUniformization.classification` in
> `TauCeti/Topology/Retraction/FinalAssembly.lean` takes only the standard hypotheses
> (`[TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
> [SecondCountableTopology X] [NoncompactSpace X] [SimplyConnectedSpace X]`) and returns
> the three-case disjunction; no `hbank`, `hcont`, `NormalSpace`, `harc`, or other
> geometric hypothesis remains. `lake build TauCeti.Topology.Retraction.FinalAssembly`
> completes (17884 jobs); `#print axioms` reports only `propext`, `Classical.choice`,
> `Quot.sound`. The compact case is proved separately and unconditionally by
> `CompactUniformization.compact_diffeomorphism_onePoint`.
>
> The direct-cut pipeline replacing the old `RayProductNeighborhood` route is:
> - multibranch cover and stage-dependent assembly:
>   `exists_multibranchCover_of_regular_sublevel` (`2f1d472f77`),
>   `classification_of_regularFilledHull_exhaustion_multibranch` (`77990947f7`);
> - local flatness of embedded arcs/rays in surfaces via planar Schoenflies:
>   `ArcTameness.lean` (`600c815bd6`);
> - collar-normal proper ray and concrete `TameBoundaryRay` on every branch:
>   `BranchTameRay.lean` (`b2959ec397`), `BranchTameInstantiate.lean` (`1215bcc4a9`);
> - plane-slit lift and global true cut space:
>   `PlaneSlit*.lean`, `exists_cutGluing_of_tameBoundaryRay_apply` (`b39896904f`);
> - cut-boundary coordinate and edge limits:
>   `CutPresentationFromTameRay.lean` (`c2159fede8`), `CutFinalize.lean`
>   (`ff320e2309`/`848e94d422`);
> - Hausdorffness/normality of the cut space:
>   `CutNormality.lean` (`ed07a8d1b9`/`6ee3ada7bd`);
> - global bank label and overlap-flip cocycle:
>   `GlobalBankLabel*.lean` (`1a30b4eb22`/`4c5a603686`);
> - σ-based cut presentation and final assembly:
>   `SigmaCutPresentation.lean` (`54ccaa050a`), `FinalAssembly.lean` (`2d9849bbb8`).
>
> Automated progress table: **99%** (only the optional L6 boundary-connectedness
> strengthening remains partial; see `docs/proof-progress.md`).

## Target

**Natural language.** Let `X` be a connected, simply connected, Hausdorff,
second-countable one-dimensional complex analytic manifold (a simply connected
Riemann surface). Then `X` is biholomorphic to exactly one of:

1. the unit disc `𝔻` (hyperbolic case);
2. the complex plane `ℂ` (parabolic case);
3. the Riemann sphere `OnePoint ℂ` (compact/elliptic case).

The three models are pairwise non-biholomorphic: the sphere is compact while
`ℂ` and `𝔻` are not; a biholomorphism `ℂ ≃ 𝔻` would give a nonconstant bounded
holomorphic function on `ℂ`, contradicting Liouville.

**Lean shape.**

```lean
theorem SurfaceUniformization.classification
    (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [T2Space X] [SecondCountableTopology X]
    [SimplyConnectedSpace X] :
    (Nonempty (Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) X unitDisc ω)) ∨
    (Nonempty (Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) X ℂ ω)) ∨
    (Nonempty (Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) X (OnePoint ℂ) ω))
```

## What is proved (committed on `uniformization/a3-arc`)

### Compact case (unconditional)

`CompactUniformization.compact_diffeomorphism_onePoint` proves
`X ≃ₘ^ω OnePoint ℂ` for compact simply connected Riemann surfaces, via the analytic
genus / de Rham dimension route (Route A) plus `Diffeomorph.ofAnalytic` and
`Shrink`/universe lifting.

### Noncompact analysis and classification (conditional on an exhaustion)

- On `uniformization/b1-harmonic`: C1/C2 analysis, parabolic/hyperbolic cases and
  `SurfaceUniformization.noncompactCoordinate`, which gives from a
  `BorderedDiscExhaustion X` an open `U ⊆ ℂ` with `X ≃ₘ^ω U`.
- On `uniformization/a3-arc`:
  - `NoncompactClassification.noncompact_classification`:
    `BorderedDiscExhaustion X → X ≃ₘ^ω ℂ ∨ X ≃ₘ^ω 𝔻`;
  - `UniformizationClassification.classification_of_exhaustion`,
    `classification_of_A3Exhaustion`, pairwise non-biholomorphy and
    `classification_exclusive`.

### A3 / filled-hull / local-barrier / inward-flow pipeline

- `A3Exhaustion`, `A3RetractionExhaustion`, `toA3Exhaustion`,
  `FilledHullExhaustion`, `L5Assembly`, `L5InwardFlowAssembly`;
- `InwardFlowData` on regular filled-hull stages:
  `inwardFlowDataOfRegularFilledHullStage` / `exists_filledHull_open_exhaustion_with_inwardFlow`;
- local barrier chain: `filledHullRegularity_of_isRegularValue`,
  `isLocalBarrierAt_interior_relCompactFilledHull`,
  `localBarrier_of_regularFilledHull_stage`;
- regular exhaustion + singleton cover:
  `RegularExhaustion.exists_regularFilledHullExhaustion_with_singletonCover`,
  `exists_regularFilledHullExhaustion_complex`,
  `classification_of_regularFilledHull_exhaustion_of_branchCut`,
  `classification_of_regularFilledHull_exhaustion_of_existsBranchCut`.

### Cut construction (`CutSlitCore`, `CutSlitGluing`, `GeneralCutSpace`, `EdgeLimitContinuity`, `CutPresentationAssembly`, `CutSlitNormality`)

- Given a `RayProductNeighborhood` + `BoundaryLoopWithBasepoint` + `EdgeLimitMatch`, the
  slit surface, quotient, boundary coordinate and `CutOpenData` are constructed and the
  per-branch retraction is obtained (`cutPresentation_of_rayNeighborhood_of_edgeLimit`).
- `EdgeLimitMatch → hEdgeMatch` is proved in `EdgeLimitContinuity.lean`;
  `NormalSpace (SlitY c)` is derived from `[NormalSpace Z]` in `CutSlitNormality.lean`.
- `CutPresentationAssembly` turns per-branch cut data into a stage-tagged
  `A3Exhaustion`; `UniformizationConditional` assembles the conditional three-case and
  noncompact classifications.
- `isConnected_frontier_of_branchCut` derives `IsConnected (frontier (L n))` from the
  singleton branch cut data; `_hfront_conn` is therefore not an assumption.

### Current conditional final theorem

`TauCeti.classification_of_regularFilledHull_exhaustion_of_slitSurfaceInputs`
(`TauCeti/Geometry/Manifold/Boundary/SlitSurfaceFinal.lean`, commit `ec5bdc50cc`)
requires only the regular-exhaustion data (`K L g`) plus, for each branch `Z n i`,
a `SlitSurfaceInputs ↥(Z n i) ((Subtype.val) ⁻¹' frontier (Z n i))`:

- a basepoint `p ∈ bd` and a `BoundaryLoopSection Z bd p` (the boundary loop);
- a cut gluing `G : CutGluing Z Y` with `NormalSpace Y`;
- a boundary edge coordinate `theta : C(G.B, I)` and the three compatibilities
  `image_boundary`, `compatible_boundary`, `factorsThrough_q`.

No `RayProductNeighborhood`, `EdgeLimitMatch`, or tame ray appears in this interface.
`slitSurfaceInputs_cutPresentation_nonempty` converts each package to a
`CutPresentation`, and the existing conditional final theorem closes the
classification. Equivalently, `BranchSlitCertificate` names the same fields for one
branch. Everything else is automatic: regular exhaustion and finite cover
compatibility, `hLpre`, `hbd`, `NormalSpace`, `InwardFlowData`, local barriers,
frontier compactness, and (when a `BoundaryLoopSection` is supplied) the boundary
loop itself.

The compact-1-manifold circle classification is also proved, so the old
`SimpleBoundaryLoop`/`BoundaryLoopSection` gap is closed:

- `CycleDecomposition.toCircle_bijective` and
  `homeomorph_addCircle_of_cycleDecomposition` (`b7d1dc847a`);
- `exists_homeomorph_addCircle_of_compactConnected_oneManifold` (`b7d1dc847a`);
- `nonempty_boundaryLoopSection_of_frontier` (`8546d92132`) and
  `nonempty_boundaryLoopSection_of_branchFrontier` (`5563f57694`).

## Remaining geometric input for the unconditional theorem (open)

The final interface needs `SlitSurfaceInputs` on each branch, i.e. a local half-strip
around a proper ray plus the base half-strip and edge limits. The available pieces:

- **tame ray interface**: the original `TameProperRay` shape (`rho : ℝ → Z` with escape at
  `t → 1⁻`) was found **unsatisfiable** and repaired in `bf6dec27e3`: now
  `rho : ↥(Ico 0 1) → Z`, `Continuous`, `Injective`, interior local flatness, and escape
  `∃ R < 1, ∀ t ∈ Ico 0 1, R < t → rho t ∉ K`; `path : Path (p : OnePoint Z) ∞` and
  `rayFiniteBeforeEnd`/`path_injective` are re-proved. The old `toRayChartAtlas` is removed.
  A base half-strip must target a half-plane model `{q : ℝ×ℝ // 0 ≤ q.1}` (an open subset
  of `ℝ×ℝ` cannot be homeomorphic to a boundary-point neighbourhood in `Z`);
  `TameBoundaryRay` + a right-half-plane nonempty model are in progress. a2 has no theorem
  producing such a ray from a continuous proper ray or a regular exhaustion (Morse
  negative-gradient trajectories converge to critical points; `LocallyFlat/Smooth|PL`
  need an already smooth/PL embedding).
- **L1 global gluing**: `RayChartAtlas → ClosedSlitCover/RayProductNeighborhood`
  (glue the local half-strip charts into a closed product neighbourhood or directly
  build the `ClosedSlitCover` fields with closedness/coverage/disjoint seams).
- **L2 base half-strip**: at `p ∈ bd`, a half-space chart with ray `[0,∞)×{0}` and
  `bd = {0}×ℝ` on the chart; a minimal optional field
  `base_halfstrip` on `TameProperRay` is proposed.
- **edge limits**: `EdgeThetaLimitsAt` (continuity of `theta` at the basepoint banks);
  alternatively upgrade the circle boundary section to a `SimpleBoundaryLoop` and reuse
  the existing `GeneralCutSpace`/`EdgeRayCutRaw` theta construction.

The cheapest route is
`TameProperRay → RayChartAtlas → (L1/L2) → ClosedSlitCover → G/theta → SlitSurfaceInputs`
(Route A can reuse `RayProductNeighborhood + SimpleBoundaryLoop + EdgeLimitMatch`).
Closed-set duplication without local half-strip data does not bypass L1/L2: it still
needs local two-sidedness, closedness/coverage of the seam, and edge/theta
compatibility. An alternative multi-branch complement cover is drafted in
`drafts/l5/MultibranchCoverDraft.lean`; the final `SlitSurfaceInputs` interface does not
require it directly, but a branch `BoundaryLoopSection` comes from the branch frontier
adapter when `frontier` is compact, connected and nonempty.

See `drafts/l5/circle-to-general-branch.md` §5 and `drafts/l5/tame-ray-audit.md` for
the exact missing signatures and the full theorem chain.

See also `docs/proof-progress.md` (automated evidence table) and
`docs/proof-tree-live.html` (live dependency diagram).
