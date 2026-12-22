/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.AngleSlit
public import TauCeti.Topology.Retraction.BoundaryLoopSection

/-!
# Constructing `BoundaryLoopSection` from a circle parametrization

A homeomorphism `e : ↥bd ≃ₜ AddCircle (2 * Real.pi)` sending `p` to `0` gives a
`BoundaryLoopSection X bd p` by using `slitCircleMap` for the loop and `AddCircle.equivIoc`
(continuous away from `0`) for the section. No injectivity of the loop is required.

The remaining general-branch boundary task is the classical compact-connected-1-manifold
classification (`↥bd ≃ₜ AddCircle (2 * Real.pi)`), or an equivalent loop-with-section
construction from `Boundary/OneDimensional.lean`.
-/

public section

noncomputable section


/-!
# Constructing `BoundaryLoopSection` from a circle parametrization

`BoundaryLoopSection X bd p` needs a loop `gamma : I → bd` with `gamma 0 = gamma 1 = p`
and a **continuous right inverse** `theta : bd \ {p} → I`.  It does **not** need `gamma` to
be injective on `[0,1)`.

This file proves the clean sufficient condition: a homeomorphism
`e : ↥bd ≃ₜ AddCircle (2π)` sending `p` to `0` gives a `BoundaryLoopSection` by using
`slitCircleMap` for the loop and `AddCircle.equivIoc` (continuous away from `0`) for the
section.  Consequently the only remaining general-branch boundary task is the classical
compact-connected-1-manifold classification (`↥bd ≃ₜ AddCircle (2π)`), or an equivalent
loop-with-section construction from `Boundary/OneDimensional`.
-/

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

/-- A homeomorphism from the boundary onto `AddCircle (2π)` sending the basepoint to `0`
gives a `BoundaryLoopSection` (no simple-loop/injectivity hypothesis). -/
theorem boundaryLoopSectionOfAddCircleHomeomorph {X : Type*} [TopologicalSpace X]
    {bd : Set X} {p : X} (hp : p ∈ bd)
    (e : ↥bd ≃ₜ AddCircle (2 * Real.pi)) (he0 : e ⟨p, hp⟩ = 0) :
    Nonempty (BoundaryLoopSection X bd p) := by
  classical
  have hpi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let pt : bd := ⟨p, hp⟩
  let gamma : C(I, bd) :=
    { toFun := fun t => e.symm (slitCircleMap t)
      continuous_toFun := e.symm.continuous.comp slitCircleMap.continuous }
  let dom := {b : bd | b ≠ pt}
  let u : dom → ℝ := fun b =>
    (AddCircle.equivIoc (2 * Real.pi) 0 (e b.val)).val / (2 * Real.pi)
  have hu_mem : ∀ b : dom, u b ∈ Icc (0 : ℝ) 1 := by
    intro b
    have hmem := (AddCircle.equivIoc (2 * Real.pi) 0 (e b.val)).property
    have hpos : 0 < (AddCircle.equivIoc (2 * Real.pi) 0 (e b.val)).val := hmem.1
    have hle : (AddCircle.equivIoc (2 * Real.pi) 0 (e b.val)).val ≤ 2 * Real.pi := by
      simpa using hmem.2
    constructor
    · exact div_nonneg hpos.le (by positivity)
    · exact (div_le_one (by positivity)).mpr hle
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro b
    have hbne : e b.val ≠ (0 : AddCircle (2 * Real.pi)) := by
      intro h
      have hb : b.val = pt := by
        apply e.injective
        simpa [pt] using h.trans he0.symm
      exact b.property hb
    have he_cont : ContinuousAt (fun b : dom => e b.val) b :=
      e.continuous.continuousAt.comp continuous_subtypeVal.continuousAt
    have hcomp0 : ContinuousAt (fun b : dom =>
        AddCircle.equivIoc (2 * Real.pi) 0 (e b.val)) b :=
      ContinuousAt.comp
        (AddCircle.continuousAt_equivIoc (p := 2 * Real.pi) (a := 0) hbne) he_cont
    have hcomp : ContinuousAt (fun b : dom =>
        (AddCircle.equivIoc (2 * Real.pi) 0 (e b.val)).val) b :=
      ContinuousAt.comp continuous_subtypeVal.continuousAt hcomp0
    exact hcomp.div_const (2 * Real.pi)
  let theta : C(dom, I) :=
    ⟨fun b => ⟨u b, hu_mem b⟩, hu_cont.subtype_mk hu_mem⟩
  refine ⟨{
    hp := hp
    gamma := gamma
    gamma_zero := ?_
    gamma_one := ?_
    theta := theta
    theta_spec := ?_ }⟩
  · change (e.symm (slitCircleMap 0) : X) = p
    rw [slitCircleMap_zero]
    have h : e.symm 0 = pt := by
      rw [← he0]
      exact e.symm_apply_apply ⟨p, hp⟩
    simpa [pt] using congrArg Subtype.val h
  · change (e.symm (slitCircleMap 1) : X) = p
    rw [slitCircleMap_one]
    have h : e.symm 0 = pt := by
      rw [← he0]
      exact e.symm_apply_apply ⟨p, hp⟩
    simpa [pt] using congrArg Subtype.val h
  · intro b
    apply Subtype.ext
    dsimp only [gamma]
    change ((e.symm (slitCircleMap (theta b)) : ↥bd) : X) = (b.val : X)
    have hval : ((theta b : I) : ℝ) = u b := rfl
    have hx : (2 * Real.pi * ((theta b : I) : ℝ)) =
        ((AddCircle.equivIoc (2 * Real.pi) 0 (e b.val)).val) := by
      rw [hval]
      dsimp [u]
      field_simp [Real.pi_ne_zero]
    have hslit : slitCircleMap (theta b) = e b.val := by
      change (((2 * Real.pi * ((theta b : I) : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) = e b.val
      rw [hx]
      exact AddCircle.coe_equivIoc (p := 2 * Real.pi) (a := 0)
    rw [hslit]
    exact congrArg Subtype.val (e.symm_apply_apply b.val)

end

end TauCeti

end

end
