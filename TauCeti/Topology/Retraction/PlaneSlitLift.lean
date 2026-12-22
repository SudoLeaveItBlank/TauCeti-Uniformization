/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.PlaneSlitOverlap

/-!
# Global cut gluing from a tame boundary ray
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti
noncomputable section

variable {Z : Type} [TopologicalSpace Z] {bd : Set Z} {p : Z}

/-! ### The overlap homeomorphisms of the cut cover -/

/-- The overlap homeomorphism between the local cut models indexed by `i` and `j`. -/
@[expose] noncomputable def cutOverlapHomeo [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ i j : CutIndex, CutOv R hbd i j ≃ₜ CutOv R hbd j i
  | none, none => Homeomorph.refl _
  | none, some none => overlapTailBase R hbd
  | some none, none => (overlapTailBase R hbd).symm
  | none, some (some t) => overlapTailInt R hbd t
  | some (some t), none => (overlapTailInt R hbd t).symm
  | some none, some none => Homeomorph.refl _
  | some none, some (some t) => overlapBaseInt R hbd t
  | some (some t), some none => (overlapBaseInt R hbd t).symm
  | some (some t), some (some s) => overlapIntInt R hbd t s

lemma q_comm_of_symm [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {i j : CutIndex}
    (h : CutOv R hbd i j ≃ₜ CutOv R hbd j i)
    (hcomm : ∀ y : CutOv R hbd i j,
      (((cutGluing R hbd j).q (h y).val : Z)) =
        (((cutGluing R hbd i).q y.val : Z)))
    (y' : CutOv R hbd j i) :
    (((cutGluing R hbd i).q (h.symm y').val : Z)) =
      (((cutGluing R hbd j).q y'.val : Z)) := by
  have h1 := hcomm (h.symm y')
  have h2 : h (h.symm y') = y' := h.apply_symm_apply y'
  rw [h2] at h1
  exact h1.symm

theorem cutOverlapHomeo_q_comm [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∀ (i j : CutIndex) (y : CutOv R hbd i j),
      (((cutGluing R hbd j).q ((cutOverlapHomeo R hbd i j) y).val : Z)) =
        (((cutGluing R hbd i).q y.val : Z)) := by
  intro i j y
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some j' =>
          cases j' with
          | none => exact overlapTailBase_q_comm R hbd y
          | some t => exact overlapTailInt_q_comm R hbd t y
  | some i' =>
      cases i' with
      | none =>
          cases j with
          | none =>
              exact q_comm_of_symm R hbd (overlapTailBase R hbd)
                (fun y => overlapTailBase_q_comm R hbd y) y
          | some j' =>
              cases j' with
              | none => rfl
              | some t => exact overlapBaseInt_q_comm R hbd t y
      | some t =>
          cases j with
          | none =>
              exact q_comm_of_symm R hbd (overlapTailInt R hbd t)
                (fun y => overlapTailInt_q_comm R hbd t y) y
          | some j' =>
              cases j' with
              | none =>
                  exact q_comm_of_symm R hbd (overlapBaseInt R hbd t)
                    (fun y => overlapBaseInt_q_comm R hbd t y) y
              | some s => exact overlapIntInt_q_comm R hbd t s y

/-! ### The global cut gluing -/

/-- **Global cut gluing from a tame boundary ray.**  This discharges the overlap hypotheses
`hq`/`hq_comm` of `exists_cutGluing_of_tameBoundaryRay` using the plane slit lift and the
base/interior transition built in the auxiliary modules. -/
theorem exists_cutGluing_of_tameBoundaryRay_apply [T2Space Z] [WeaklyLocallyCompactSpace Z]
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y'), Nonempty (CutGluing Z Y') :=
  exists_cutGluing_of_tameBoundaryRay R hbd (cutOverlapHomeo R hbd)
    (cutOverlapHomeo_q_comm R hbd)

end
end TauCeti
