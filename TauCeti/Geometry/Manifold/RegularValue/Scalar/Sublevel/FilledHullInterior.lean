/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningChart
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.FilledHullExhaustion
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Topology.FilledHullInterior
public import TauCeti.Topology.Retraction.FilledHullExhaustion

/-!
# The regular-domain interface for smooth regular sublevels (L4)

This file discharges the explicit `TauCeti.FilledHullRegularity` interface of
`TauCeti/Topology/FilledHullInterior.lean` for a smooth regular sublevel `K = {g ≤ 0}`:

* `TauCeti.filledHullRegularity_of_isRegularValue`: if `g` is `C^∞`, `0` is a regular value of
  `g`, `K = {g ≤ 0}` is preconnected and has nonempty interior, then `K` satisfies
  `FilledHullRegularity`. The three set identities come from
  `IsRegularValue.interior_setOfPred_le`, `IsRegularValue.closure_setOfPred_lt` and
  `IsRegularValue.frontier_setOfPred_le`; the local half-space property at a frontier point is
  obtained from the submersion normal form `IsRegularPoint.exists_partialDiffeomorph_normalForm`
  by pulling back a small ball intersected with an open half-space in the model space.
* `TauCeti.isPreconnected_interior_relCompactFilledHull_of_isRegularValue`: consequently the
  interior of the relatively compact filled hull of `{g ≤ 0}` is preconnected.

In particular the first open-stage bridge `hIntPreconnected` of the A3 exhaustion is discharged
for the stages of the connected regular exhaustion of `#56941`, leaving only the simple-connectivity
bridge `hIntSimplyConnected` explicit.

## Main results

* `TauCeti.filledHullRegularity_of_isRegularValue`.
* `TauCeti.isPreconnected_interior_relCompactFilledHull_of_isRegularValue`.
* `TauCeti.exists_filledHull_open_exhaustion`: the L4 manifold exhaustion with preconnected
  interiors of the filled hulls.
* `TauCeti.nonempty_a3Exhaustion_of_regular_sublevel_filledHull`: the A3 assembly in which the
  preconnectedness bridge `hIntPreconnected` is discharged from regularity, leaving only
  `hIntSimplyConnected` explicit.
* `TauCeti.nonempty_a3Exhaustion_of_regular_sublevel_filledHull_of_homotopy`: the same assembly
  with the second bridge reduced to the geometric homotopy-equivalence interface
  `interior (L n) ≃ₕ L n`, which implies simple connectivity of the interior by
  `isSimplyConnected_interior_of_homotopyEquiv`.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **L4: regular sublevels satisfy `FilledHullRegularity`.** If `g : M → ℝ` is `C^∞`, `0` is a
regular value of `g`, and `K = {g ≤ 0}` is preconnected with nonempty interior, then `K` has
preconnected interior, is regular closed, and is locally a half-space at every frontier point. -/
theorem filledHullRegularity_of_isRegularValue [FiniteDimensional ℝ E] {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hreg : IsRegularValue I 𝓘(ℝ) g 0)
    (hKpre : IsPreconnected {x : M | g x ≤ 0})
    (hKne : (interior {x : M | g x ≤ 0}).Nonempty) :
    FilledHullRegularity (X := M) {x : M | g x ≤ 0} := by
  have hcont : Continuous g := hg.continuous
  have hclosed : IsClosed {x : M | g x ≤ 0} := isClosed_le hcont continuous_const
  have hle : (1 : ℕ∞ω) ≤ ∞ := by
    change ((1 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have hg1 : ContMDiff I 𝓘(ℝ) 1 g := hg.of_le hle
  refine ⟨?_, hKne, ?_, ?_⟩
  · exact hreg.isPreconnected_interior_setOfPred_le hg1 hKpre
  · calc closure (interior {x : M | g x ≤ 0})
        = closure {x : M | g x < 0} := by rw [hreg.interior_setOfPred_le hcont]
      _ = {x : M | g x ≤ 0} :=
        hreg.closure_setOfPred_lt hclosed fun _ _ => BoundarylessManifold.isInteriorPoint
  · intro x hx
    have hgx : g x = 0 := by
      have hx' := hx
      rw [hreg.frontier_setOfPred_le hcont] at hx'
      simpa using hx'
    have hregx : IsRegularPoint I 𝓘(ℝ) g x := hreg.isRegularPoint hgx
    obtain ⟨e, hxe, -, hex0, ℓ, _, hform⟩ :=
      hregx.exists_partialDiffeomorph_normalForm (n := ∞) hle isOpen_univ hg.contMDiffOn
        (mem_univ x)
    have h0T : (0 : E) ∈ e.target := by
      rw [← hex0]
      exact e.map_source hxe
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target 0 h0T
    let W : Set E := Metric.ball (0 : E) r ∩ {z : E | 0 < ℓ z}
    have hWsubT : W ⊆ e.target := fun z hz => hball hz.1
    have hℓlin : IsLinearMap ℝ (fun z : E => ℓ z) :=
      ⟨fun x y => ℓ.map_add x y, fun c x => ℓ.map_smul c x⟩
    have hWpre : IsPreconnected W :=
      ((convex_ball (0 : E) r).inter (convex_halfSpace_gt hℓlin 0)).isPreconnected
    let U : Set M := e.source ∩ (e : M → E) ⁻¹' Metric.ball (0 : E) r
    have hUopen : IsOpen U :=
      e.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hxU : x ∈ U := ⟨hxe, by
      change (e : M → E) x ∈ Metric.ball (0 : E) r
      have hxe0 : (e : M → E) x = 0 := hex0
      rw [hxe0]
      exact Metric.mem_ball_self hr⟩
    have hEq : U ∩ {x : M | g x ≤ 0}ᶜ = e.symm '' W := by
      ext y
      constructor
      · rintro ⟨⟨hysrc, hyball⟩, hyKc⟩
        refine ⟨e y, ⟨hyball, ?_⟩, e.left_inv hysrc⟩
        have hmemT : e y ∈ e.target := e.map_source hysrc
        have hform_y : g y = ℓ (e y) := by
          have h := hform (e y) hmemT
          simpa [e.left_inv hysrc, hgx] using h
        have hgy : 0 < g y := not_le.mp hyKc
        change 0 < ℓ (e y)
        rw [← hform_y]
        exact hgy
      · rintro ⟨z, ⟨hzball, hzℓ⟩, rfl⟩
        have hzT : z ∈ e.target := hball hzball
        refine ⟨⟨e.map_target hzT, ?_⟩, ?_⟩
        · change (e : M → E) (e.symm z) ∈ Metric.ball (0 : E) r
          have hright : (e : M → E) (e.symm z) = z := e.right_inv hzT
          rw [hright]
          exact hzball
        have hform_z := hform z hzT
        rw [hgx, add_zero] at hform_z
        intro hle
        change g (e.symm z) ≤ 0 at hle
        have hle' : ℓ z ≤ 0 := hform_z ▸ hle
        exact (not_lt_of_ge hle') hzℓ
    have hpre : IsPreconnected (e.symm '' W) :=
      hWpre.image e.symm (e.symm.contMDiffOn.continuousOn.mono hWsubT)
    refine ⟨U, hUopen, hxU, ?_⟩
    rw [hEq]
    exact hpre

/-- **L4: preconnected interior of the filled hull of a regular sublevel.** If `g` is `C^∞`,
`0` is a regular value, `{g ≤ 0}` is preconnected with nonempty interior, then the interior of
`relCompactFilledHull M {g ≤ 0}` is preconnected. -/
theorem isPreconnected_interior_relCompactFilledHull_of_isRegularValue [FiniteDimensional ℝ E]
    [T2Space M] [PreconnectedSpace M] [NoncompactSpace M] {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hreg : IsRegularValue I 𝓘(ℝ) g 0)
    (hKpre : IsPreconnected {x : M | g x ≤ 0})
    (hKne : (interior {x : M | g x ≤ 0}).Nonempty) :
    IsPreconnected (interior (relCompactFilledHull M {x : M | g x ≤ 0})) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have hX : ∀ x : M, ¬IsCompact (connectedComponent x) := by
    intro x hx
    rw [PreconnectedSpace.connectedComponent_eq_univ x] at hx
    exact (noncompact_univ M) hx
  exact isPreconnected_interior_relCompactFilledHull (X := M) (hX := hX)
    (hK := filledHullRegularity_of_isRegularValue hg hreg hKpre hKne)

/-- **L4 manifold exhaustion with preconnected filled-hull interiors.** On a noncompact,
preconnected, finite-dimensional Hausdorff sigma-compact smooth manifold without boundary, the
filled hulls of the connected regular exhaustion have preconnected interiors; all the fields of
`TauCeti.exists_filledHull_compactExhaustion` are retained. -/
theorem exists_filledHull_open_exhaustion [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [PreconnectedSpace M] [NoncompactSpace M] (p : M) :
    ∃ (K L : CompactExhaustion M) (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
      (∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = relCompactFilledHull M (K n)) ∧
      (∀ n, IsPreconnected (interior (L n))) ∧
      (∀ n, IsConnected (L n) ∧ p ∈ interior (L n) ∧ frontier (L n) ⊆ K n) ∧
      (∀ n, ∀ x, x ∉ L n → ¬IsCompact (closure (connectedComponentIn (L n)ᶜ x))) := by
  obtain ⟨K, L, g, hK, hL, hLconn, hnoncomp⟩ :=
    exists_filledHull_compactExhaustion (I := I) p
  refine ⟨K, L, g, hK, hL, ?_, hLconn, hnoncomp⟩
  intro n
  have hKset : K n = {x : M | g n x ≤ 0} := (hK n).2.1
  have hKpre' : IsPreconnected {x : M | g n x ≤ 0} := by
    rw [← hKset]
    exact (hK n).2.2.2.1.isPreconnected
  have hKne' : (interior {x : M | g n x ≤ 0}).Nonempty := by
    rw [← hKset]
    exact ⟨p, (hK n).2.2.1⟩
  rw [hL n, hKset]
  exact isPreconnected_interior_relCompactFilledHull_of_isRegularValue (g := g n) (g n).contMDiff
    (hK n).1 hKpre' hKne'

/-- **A3 assembly with preconnectedness discharged by regularity.** For a compact exhaustion `K`
whose stages are regular sublevels `K n = {g n ≤ 0}` (with `0` regular, `K n` preconnected with
nonempty interior and base point `p` in every interior), together with retractions `r n` onto the
filled hulls `relCompactFilledHull M (K n)` fixing them and the remaining simple-connectivity
bridge `hIntSimplyConnected`, the manifold admits an `A3Exhaustion`. The preconnectedness bridge
`hIntPreconnected` is proved from regularity via
`isPreconnected_interior_relCompactFilledHull_of_isRegularValue`. -/
theorem nonempty_a3Exhaustion_of_regular_sublevel_filledHull [FiniteDimensional ℝ E]
    [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
    [SimplyConnectedSpace M] (K : CompactExhaustion M)
    (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0)
    (hK : ∀ n, K n = {x : M | g n x ≤ 0})
    (hKpre : ∀ n, IsPreconnected (K n)) (hKne : ∀ n, (K n).Nonempty)
    (p : M) (hp : ∀ n, p ∈ interior (K n))
    (r : ∀ n, C(M, relCompactFilledHull M (K n)))
    (hr : ∀ n (x : relCompactFilledHull M (K n)), r n x = x)
    (hIntSimplyConnected : ∀ n, IsSimplyConnected (relCompactFilledHull M (K n)) →
      IsSimplyConnected (interior (relCompactFilledHull M (K n)))) :
    Nonempty (A3Exhaustion M) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hIntPre : ∀ n, IsPreconnected (interior (relCompactFilledHull M (K n))) := by
    intro n
    rw [hK n]
    have hKpre' : IsPreconnected {x : M | g n x ≤ 0} := by
      rw [← hK n]
      exact hKpre n
    have hKne' : (interior {x : M | g n x ≤ 0}).Nonempty := by
      rw [← hK n]
      exact ⟨p, hp n⟩
    exact isPreconnected_interior_relCompactFilledHull_of_isRegularValue (g := g n) (g n).contMDiff
      (hreg n) hKpre' hKne'
  exact nonempty_a3Exhaustion_of_filledHull K hKpre hKne p hp r hr hIntPre hIntSimplyConnected

/-- **A3 assembly with the simple-connectivity bridge as a homotopy equivalence.** As in
`nonempty_a3Exhaustion_of_regular_sublevel_filledHull`, the preconnectedness bridge is discharged
from regularity; the remaining bridge is supplied as a homotopy equivalence
`interior (relCompactFilledHull M (K n)) ≃ₕ relCompactFilledHull M (K n)`, which transfers simple
connectivity to the interior by `isSimplyConnected_interior_of_homotopyEquiv`. -/
theorem nonempty_a3Exhaustion_of_regular_sublevel_filledHull_of_homotopy
    [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]
    [SimplyConnectedSpace M] (K : CompactExhaustion M)
    (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hreg : ∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0)
    (hK : ∀ n, K n = {x : M | g n x ≤ 0})
    (hKpre : ∀ n, IsPreconnected (K n)) (hKne : ∀ n, (K n).Nonempty)
    (p : M) (hp : ∀ n, p ∈ interior (K n))
    (r : ∀ n, C(M, relCompactFilledHull M (K n)))
    (hr : ∀ n (x : relCompactFilledHull M (K n)), r n x = x)
    (hIntEquiv : ∀ n, Nonempty (ContinuousMap.HomotopyEquiv
      (↥(interior (relCompactFilledHull M (K n)))) (↥(relCompactFilledHull M (K n))))) :
    Nonempty (A3Exhaustion M) := by
  refine nonempty_a3Exhaustion_of_regular_sublevel_filledHull K g hreg hK hKpre hKne p hp r hr ?_
  intro n hSC
  exact isSimplyConnected_interior_of_homotopyEquiv (hIntEquiv n) hSC

end TauCeti
