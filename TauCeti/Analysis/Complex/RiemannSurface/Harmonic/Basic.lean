/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Analysis.Complex.Harmonic.Pullback
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Harmonic functions on Riemann surfaces

Let `X` be a Riemann surface, a complex manifold modelled on `ℂ`, and let `f : X → F` be a
function with values in a real normed space `F`. Reading `f` in the preferred chart at `x` gives
the function `f ∘ (chartAt ℂ x).symm` of one complex variable. This file defines `f` to be
*harmonic at `x`* (`TauCeti.RiemannSurface.HarmonicAt`) when this representative is harmonic at
`chartAt ℂ x x` in the sense of Mathlib's `InnerProductSpace.HarmonicAt`, and *harmonic on a
neighbourhood of a set `U`* (`TauCeti.RiemannSurface.HarmonicOnNhd`) when it is harmonic at every
point of `U`.

Since the transition maps between charts of the holomorphic maximal atlas are holomorphic,
harmonicity may be checked in any chart of the maximal atlas at `x`
(`TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`): the coordinate-change law is the
planar pullback theorem `InnerProductSpace.HarmonicAt.comp_analyticAt`. Consequently, harmonicity
is preserved by pullback along a holomorphic map of Riemann surfaces
(`TauCeti.RiemannSurface.HarmonicAt.comp`), is an open property, depends only on the germ of the
function, and obeys the same elementary closure properties as its planar counterpart.

## Main declarations

* `TauCeti.RiemannSurface.HarmonicAt`: a function on a Riemann surface is harmonic at `x`.
* `TauCeti.RiemannSurface.HarmonicOnNhd`: it is harmonic at every point of a set.
* `TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas` and
  `TauCeti.RiemannSurface.harmonicOnNhd_iff_of_mem_maximalAtlas`: chart independence.
* `TauCeti.RiemannSurface.HarmonicAt.comp`: pullback along a holomorphic map of Riemann surfaces.
* `TauCeti.RiemannSurface.HarmonicAt.eventually` and
  `TauCeti.RiemannSurface.isOpen_setOfPred_harmonicAt`: harmonicity is an open property.
* `TauCeti.RiemannSurface.harmonicAt_congr_nhds` and
  `TauCeti.RiemannSurface.HarmonicAt.congr_of_eventuallyEq`: germ invariance.
* `TauCeti.RiemannSurface.harmonicAt_const`, `HarmonicAt.add`, `HarmonicAt.neg`,
  `HarmonicAt.const_smul` and their `HarmonicOnNhd` forms: closure properties.
* `TauCeti.RiemannSurface.harmonicAt_iff_harmonicAt` and
  `TauCeti.RiemannSurface.harmonicOnNhd_iff_harmonicOnNhd`: on the model space `ℂ`, harmonicity
  in the sense of Riemann surfaces is Mathlib's `InnerProductSpace.HarmonicAt` /
  `InnerProductSpace.HarmonicOnNhd`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §1 (charts and local behaviour).
* L. V. Ahlfors, *Complex Analysis*, third edition, Chapter 4, Section 6.1 (conformal invariance
  of harmonicity).
-/

public noncomputable section

open Filter Function IsManifold Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : X → F} {x : X} {U V : Set X} {c : ℝ}

/-! ### Definitions -/

/-- A function `f : X → F` on a Riemann surface `X` is **harmonic at `x`** if its representative
`f ∘ (chartAt ℂ x).symm` in the preferred chart at `x` is harmonic at `chartAt ℂ x x`. Any chart of
the holomorphic maximal atlas at `x` gives the same notion
(`TauCeti.RiemannSurface.harmonicAt_iff_of_mem_maximalAtlas`). -/
def HarmonicAt (f : X → F) (x : X) : Prop :=
  InnerProductSpace.HarmonicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

/-- The defining property of `TauCeti.RiemannSurface.HarmonicAt` in the preferred chart. -/
theorem harmonicAt_def (f : X → F) (x : X) :
    HarmonicAt f x ↔
      InnerProductSpace.HarmonicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
  Iff.rfl

/-- A function `f : X → F` on a Riemann surface is **harmonic on a neighbourhood of a set `U`** if
it is harmonic at every point of `U`. -/
def HarmonicOnNhd (f : X → F) (U : Set X) : Prop :=
  ∀ x ∈ U, HarmonicAt f x

/-- The defining property of `TauCeti.RiemannSurface.HarmonicOnNhd`. -/
theorem harmonicOnNhd_def (f : X → F) (U : Set X) :
    HarmonicOnNhd f U ↔ ∀ x ∈ U, HarmonicAt f x :=
  Iff.rfl

/-- On the model space `ℂ`, harmonicity in the sense of Riemann surfaces is Mathlib's
`InnerProductSpace.HarmonicAt`. -/
@[simp]
theorem harmonicAt_iff_harmonicAt {f : ℂ → F} {z : ℂ} :
    HarmonicAt f z ↔ InnerProductSpace.HarmonicAt f z :=
  Iff.rfl

/-- On the model space `ℂ`, being harmonic near a set in the sense of Riemann surfaces is Mathlib's
`InnerProductSpace.HarmonicOnNhd`. -/
@[simp]
theorem harmonicOnNhd_iff_harmonicOnNhd {f : ℂ → F} {U : Set ℂ} :
    HarmonicOnNhd f U ↔ InnerProductSpace.HarmonicOnNhd f U :=
  Iff.rfl

/-! ### Germ invariance -/

/-- Being harmonic at `x` depends only on the germ of the function at `x`. -/
theorem harmonicAt_congr_nhds (h : f =ᶠ[𝓝 x] g) :
    HarmonicAt f x ↔ HarmonicAt g x :=
  InnerProductSpace.harmonicAt_congr_nhds
    (h.comp_tendsto ((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)))

/-- Being harmonic at `x` depends only on the germ of the function at `x`. -/
theorem HarmonicAt.congr_of_eventuallyEq (hf : HarmonicAt f x) (h : g =ᶠ[𝓝 x] f) :
    HarmonicAt g x :=
  (harmonicAt_congr_nhds h).2 hf

/-! ### Chart independence -/

section IsManifold

variable [IsManifold 𝓘(ℂ) 1 X] {e : OpenPartialHomeomorph X ℂ}

/-- **Chart independence of harmonicity.** A function is harmonic at `x` exactly when its
representative in some (equivalently, any) chart of the holomorphic maximal atlas at `x` is
harmonic at the coordinate of `x`. -/
theorem harmonicAt_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx : x ∈ e.source) :
    HarmonicAt f x ↔ InnerProductSpace.HarmonicAt (f ∘ e.symm) (e x) := by
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  have hc : chartAt ℂ x ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas x
  constructor
  · intro hf
    rw [harmonicAt_def] at hf
    have hf' : InnerProductSpace.HarmonicAt (f ∘ (chartAt ℂ x).symm)
        ((chartAt ℂ x ∘ e.symm) (e x)) := by
      simpa only [Function.comp_apply, e.left_inv hx] using hf
    have h := InnerProductSpace.HarmonicAt.comp_analyticAt hf'
      (analyticAt_symm_trans he hc hx hcx)
    exact (InnerProductSpace.harmonicAt_congr_nhds
      (comp_symm_eventuallyEq_comp_chartAt_symm_comp f hx)).2 h
  · intro hf
    have hf' : InnerProductSpace.HarmonicAt (f ∘ e.symm)
        ((e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
      simpa only [Function.comp_apply, (chartAt ℂ x).left_inv hcx] using hf
    have h := InnerProductSpace.HarmonicAt.comp_analyticAt hf'
      (analyticAt_symm_trans hc he hcx hx)
    have hEq : ((f ∘ e.symm) ∘ (e ∘ (chartAt ℂ x).symm)) =ᶠ[𝓝 (chartAt ℂ x x)]
        f ∘ (chartAt ℂ x).symm := by
      filter_upwards [((chartAt ℂ x).tendsto_symm hcx).eventually (e.open_source.mem_nhds hx)]
        with z hz
      simp only [Function.comp_apply]
      rw [e.left_inv hz]
    exact (InnerProductSpace.harmonicAt_congr_nhds hEq).1 h

/-- **Harmonicity in chart coordinates.** A function is harmonic at the point `e.symm z` with
coordinate `z ∈ e.target` exactly when its representative in the chart `e` of the maximal atlas is
harmonic at `z`. -/
theorem harmonicAt_symm_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {z : ℂ} (hz : z ∈ e.target) :
    HarmonicAt f (e.symm z) ↔ InnerProductSpace.HarmonicAt (f ∘ e.symm) z := by
  rw [harmonicAt_iff_of_mem_maximalAtlas he (e.map_target hz), e.right_inv hz]

/-- **Chart independence of harmonicity on a set.** On a subset of the source of a chart of the
maximal atlas, a function is harmonic at every point of the set exactly when its representative in
that chart is harmonic at every point of the image set. -/
theorem harmonicOnNhd_iff_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hU : U ⊆ e.source) :
    HarmonicOnNhd f U ↔ InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) (e '' U) := by
  constructor
  · rintro hf y ⟨x, hxU, rfl⟩
    exact (harmonicAt_iff_of_mem_maximalAtlas he (hU hxU)).1 (hf x hxU)
  · intro hf x hxU
    exact (harmonicAt_iff_of_mem_maximalAtlas he (hU hxU)).2 (hf (e x) ⟨x, hxU, rfl⟩)

/-- **Chart independence of harmonicity on a chart domain.** A function is harmonic at every point
of the source of a chart of the maximal atlas exactly when its representative in that chart is
harmonic at every point of the chart target. -/
theorem harmonicOnNhd_iff_of_mem_maximalAtlas_source (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) :
    HarmonicOnNhd f e.source ↔ InnerProductSpace.HarmonicOnNhd (f ∘ e.symm) e.target := by
  simpa only [e.image_source_eq_target] using
    (harmonicOnNhd_iff_of_mem_maximalAtlas (f := f) he subset_rfl)

/-! ### Openness -/

/-- Harmonicity is an open property. -/
theorem HarmonicAt.eventually (hf : HarmonicAt f x) : ∀ᶠ y in 𝓝 x, HarmonicAt f y := by
  rw [harmonicAt_def] at hf
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  filter_upwards [((chartAt ℂ x).continuousAt hcx).tendsto.eventually hf.eventually,
    (chartAt ℂ x).open_source.mem_nhds hcx] with y hy hys
  exact (harmonicAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hys).2 hy

/-- The set of points where a function on a Riemann surface is harmonic is open. -/
theorem isOpen_setOfPred_harmonicAt (f : X → F) : IsOpen {x : X | HarmonicAt f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx => hx.eventually

end IsManifold

/-! ### Constants and linear operations -/

/-- Constant functions on a Riemann surface are harmonic. -/
@[simp]
theorem harmonicAt_const (c : F) : HarmonicAt (fun _ : X => c) x := by
  rw [harmonicAt_def]
  have h : (fun _ : X => c) ∘ (chartAt ℂ x).symm = fun _ : ℂ => c := rfl
  rw [h]
  exact InnerProductSpace.harmonicAt_const (x := chartAt ℂ x x) c

/-- Constant functions on a Riemann surface are harmonic on every set. -/
@[simp]
theorem harmonicOnNhd_const (c : F) : HarmonicOnNhd (fun _ : X => c) U :=
  fun x _ => harmonicAt_const (x := x) c

/-- Harmonicity is monotone in the set. -/
@[gcongr]
theorem HarmonicOnNhd.mono (hf : HarmonicOnNhd f U) (hUV : V ⊆ U) : HarmonicOnNhd f V :=
  fun x hx => hf x (hUV hx)

/-- The sum of two functions harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.add (hf : HarmonicAt f x) (hg : HarmonicAt g x) : HarmonicAt (f + g) x := by
  rw [harmonicAt_def] at hf hg ⊢
  have h : (f + g) ∘ (chartAt ℂ x).symm =
      (f ∘ (chartAt ℂ x).symm) + (g ∘ (chartAt ℂ x).symm) := rfl
  rw [h]
  exact InnerProductSpace.HarmonicAt.add hf hg

/-- The sum of two functions harmonic near `U` is harmonic near `U`. -/
theorem HarmonicOnNhd.add (hf : HarmonicOnNhd f U) (hg : HarmonicOnNhd g U) :
    HarmonicOnNhd (f + g) U :=
  fun x hx => (hf x hx).add (hg x hx)

/-- The negative of a function harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.neg (hf : HarmonicAt f x) : HarmonicAt (-f) x := by
  rw [harmonicAt_def] at hf ⊢
  have h : (-f) ∘ (chartAt ℂ x).symm = -(f ∘ (chartAt ℂ x).symm) := rfl
  rw [h]
  exact InnerProductSpace.HarmonicAt.neg hf

/-- The negative of a function harmonic near `U` is harmonic near `U`. -/
theorem HarmonicOnNhd.neg (hf : HarmonicOnNhd f U) : HarmonicOnNhd (-f) U :=
  fun x hx => (hf x hx).neg

/-- A scalar multiple of a function harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.const_smul (hf : HarmonicAt f x) : HarmonicAt (c • f) x := by
  rw [harmonicAt_def] at hf ⊢
  have h : (c • f) ∘ (chartAt ℂ x).symm = c • (f ∘ (chartAt ℂ x).symm) := rfl
  rw [h]
  exact InnerProductSpace.HarmonicAt.const_smul (c := c) hf

/-- A scalar multiple of a function harmonic near `U` is harmonic near `U`. -/
theorem HarmonicOnNhd.const_smul (hf : HarmonicOnNhd f U) : HarmonicOnNhd (c • f) U :=
  fun x hx => (hf x hx).const_smul

/-- The difference of two functions harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.sub (hf : HarmonicAt f x) (hg : HarmonicAt g x) : HarmonicAt (f - g) x := by
  have h : f - g = f + -g := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  rw [h]
  exact hf.add hg.neg

/-- The difference of two functions harmonic near `U` is harmonic near `U`. -/
theorem HarmonicOnNhd.sub (hf : HarmonicOnNhd f U) (hg : HarmonicOnNhd g U) :
    HarmonicOnNhd (f - g) U :=
  fun x hx => (hf x hx).sub (hg x hx)

/-! ### Pullback along a holomorphic map -/

section Comp

variable [IsManifold 𝓘(ℂ) 1 X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  {u : Y → F} {φ : X → Y} {W : Set Y}

/-- **Pullback of a harmonic function along a holomorphic map.** If `u` is harmonic at `φ x` on a
Riemann surface `Y` and the map `φ : X → Y` is holomorphic near `x`, then `u ∘ φ` is harmonic at
`x`. -/
theorem HarmonicAt.comp (hu : HarmonicAt u (φ x))
    (hφ : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) :
    HarmonicAt (u ∘ φ) x := by
  have hcx : x ∈ (chartAt ℂ x).source := mem_chart_source ℂ x
  rw [harmonicAt_def] at hu
  have hu' : InnerProductSpace.HarmonicAt (u ∘ (chartAt ℂ (φ x)).symm)
      ((fun z => chartAt ℂ (φ x) (φ ((chartAt ℂ x).symm z))) (chartAt ℂ x x)) := by
    simpa only [(chartAt ℂ x).left_inv hcx] using hu
  have h := InnerProductSpace.HarmonicAt.comp_analyticAt hu'
    (analyticAt_chartAt_comp_comp_chartAt_symm hφ)
  exact (InnerProductSpace.harmonicAt_congr_nhds
    (comp_comp_chartAt_symm_eventuallyEq (H := ℂ) (H' := ℂ) u
      hφ.self_of_nhds.continuousAt)).2 h

/-- **Pullback of a harmonic function on a set along a holomorphic map.** If `u` is harmonic near
`W`, `φ` is holomorphic near every point of `U`, and `φ` maps `U` into `W`, then `u ∘ φ` is
harmonic near `U`. -/
theorem HarmonicOnNhd.comp (hu : HarmonicOnNhd u W)
    (hφ : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hUW : MapsTo φ U W) :
    HarmonicOnNhd (u ∘ φ) U :=
  fun x hx => (hu (φ x) (hUW hx)).comp (hφ x hx)

end Comp

end TauCeti.RiemannSurface
