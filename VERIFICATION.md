# Verified Uniformization Snapshot

This repository is a public priority/reservation snapshot of the verified
**unconditional three-case uniformization** result for Tau Ceti.

- **Source:** `TauCetiProject/TauCeti`, branch `uniformization/a3-arc`
- **Verified math commit:** `2d9849bbb8` (`feat: unconditional three-case uniformization from the overlap-flip cocycle`)
- **Snapshot date:** 2026-12-22
- **Scope:** the complete TauCeti dependency closure of `TauCeti.Topology.Retraction.FinalAssembly` at the verified commit (3216 modules, about 52 MB), plus project configuration, scripts, and the working classification/progress notes. The rest of the upstream TauCeti library and the upstream git history are not included.
- **Status:** unconditional theorem proved; no `sorry`, no new axioms.

## Final theorem

`TauCeti.SurfaceUniformization.classification` in
`TauCeti/Topology/Retraction/FinalAssembly.lean`:

```lean
theorem SurfaceUniformization.classification
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [SecondCountableTopology X] [NoncompactSpace X] [SimplyConnectedSpace X] :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Complex.UnitDisc ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω)
```

No `hbank`, `hcont`, `NormalSpace`, `harc`, or other geometric hypothesis
remains. The compact case is proved separately by
`CompactUniformization.compact_diffeomorphism_onePoint`.

## Verification evidence

```text
lake build TauCeti.Topology.Retraction.FinalAssembly
Build completed successfully (17884 jobs).

#print axioms TauCeti.SurfaceUniformization.classification
'TauCeti.SurfaceUniformization.classification' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

The proof modules contain no `sorry`, `admit`, or new `axiom`.

## Direct-cut proof pipeline

The old `RayProductNeighborhood`/tube route was abandoned; the verified proof
uses the following direct-cut modules and commits:

- `2f1d472f77`, `77990947f7`: multibranch cover and stage-dependent assembly;
- `600c815bd6`: local flatness of arcs/rays in surfaces (planar Schoenflies);
- `b2959ec397`, `1215bcc4a9`: collar-normal proper ray and concrete
  `TameBoundaryRay` on every branch;
- `b39896904f`: global true `CutGluing` from a `TameBoundaryRay`;
- `c2159fede8`, `ff320e2309`, `848e94d422`: cut boundary coordinate, base edge
  limits, and `hcont` removal;
- `ed07a8d1b9`, `6ee3ada7bd`: Hausdorffness and normality of the tame cut space;
- `1a30b4eb22`, `4c5a603686`: overlap-flip cocycle and unconditional global bank label;
- `54ccaa050a`: σ-based cut presentation;
- `2d9849bbb8`: unconditional final assembly.

A geometry lint follow-up commit `d50bfd50a5` exists in the working branch; it
does not change the mathematical statement or proof.

## Build note

This snapshot keeps `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain`
from the verified commit. `lake build TauCeti.Topology.Retraction.FinalAssembly`
reconstructs the theorem from this tree against the pinned Mathlib revision.

## Note

This is a snapshot repository for priority/reservation, not an upstream pull
request. `docs/classification.md`, `docs/proof-progress.md`, and
`docs/reflection-and-commitments.md` are copied from the working documentation
for context.

## Credits

See [CONTRIBUTORS.md](CONTRIBUTORS.md): SudoLeaveItBlank (direction/review) and DeepSeek (AI coding agent: proof development, direct-cut construction, verification, documentation).

