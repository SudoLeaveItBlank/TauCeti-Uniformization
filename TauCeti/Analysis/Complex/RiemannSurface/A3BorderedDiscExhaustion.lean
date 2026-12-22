/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.BorderedDiscExhaustion
public import TauCeti.Topology.Retraction.Exhaustion

/-!
# From topological A3 exhaustions to bordered-disc exhaustions

A topological `A3Exhaustion` and a `BorderedDiscExhaustion` have the same geometric fields: open,
preconnected and simply connected stages with compact closure, nonempty frontier, nested closures,
a covering family and a base point in the first stage. They differ in one analytic condition:
every frontier point of a stage must admit a local barrier (`IsLocalBarrierAt`).

This file records the corresponding conditional assembly: an `A3Exhaustion` whose every frontier
point admits a local barrier is a `BorderedDiscExhaustion`. The local-barrier hypothesis is kept
explicit; it is the object of the separate analytic regular-boundary bridge.

## Main results

* `TauCeti.A3Exhaustion.toBorderedDiscExhaustion`: an `A3Exhaustion` with local barriers at every
  frontier point is a `BorderedDiscExhaustion`.
* `TauCeti.nonempty_borderedDiscExhaustion_of_A3`: the resulting existence statement.
-/

public section

noncomputable section

open scoped ContDiff Manifold
open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **A3 to bordered-disc exhaustion.** A topological `A3Exhaustion` is a `BorderedDiscExhaustion`
as soon as every frontier point of every stage admits a local barrier. All geometric fields are
shared definitionally; only the local-barrier field is supplied by the explicit hypothesis
`hbar`. -/
def A3Exhaustion.toBorderedDiscExhaustion (E : A3Exhaustion X)
    (hbar : ∀ n, ∀ q ∈ frontier (E.stage n),
      ∃ b : X → ℝ, TauCeti.RiemannSurface.IsLocalBarrierAt (E.stage n) q b) :
    TauCeti.RiemannSurface.BorderedDiscExhaustion X where
  U := E.stage
  isBordered := fun n =>
    { isOpen := E.isOpen n
      isPreconnected := E.isPreconnected n
      isSimplyConnected := E.isSimplyConnected n
      isCompact_closure := E.isCompact_closure n
      frontier_nonempty := E.frontier_nonempty n
      localBarrier := hbar n }
  nested := E.nested
  covering := E.covering
  basepoint := E.basepoint
  basepoint_mem := E.basepoint_mem

/-- **Conditional bordered-disc exhaustion.** An `A3Exhaustion` with local barriers at every
frontier point yields a nonempty `BorderedDiscExhaustion`. The local-barrier hypothesis is not
discharged here; it remains an explicit assumption. -/
theorem nonempty_borderedDiscExhaustion_of_A3 (E : A3Exhaustion X)
    (hbar : ∀ n, ∀ q ∈ frontier (E.stage n),
      ∃ b : X → ℝ, TauCeti.RiemannSurface.IsLocalBarrierAt (E.stage n) q b) :
    Nonempty (TauCeti.RiemannSurface.BorderedDiscExhaustion X) :=
  ⟨E.toBorderedDiscExhaustion hbar⟩

end TauCeti

end

end
