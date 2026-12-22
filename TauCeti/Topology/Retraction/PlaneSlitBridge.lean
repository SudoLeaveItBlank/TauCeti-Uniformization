/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.PlaneSlitModel

/-!
# Bridge homeomorphisms for the global cut gluing

* Identification of the base slit model over the region `{x > 0}` with the plane slit model.
* Chart transition homeomorphisms and the induced lifts between plane slit models.
* The canonical overlap homeomorphisms (including the tail overlaps) and their compatibility
  with the folding maps.
-/

public section

open Set Topology Filter

namespace TauCeti
noncomputable section

/-! ### Elementary subtype homeomorphisms -/

/-- Flattening of a nested subtype. -/
@[expose] def subtypeSubtypeHomeo {α : Type*} [TopologicalSpace α] (p q : α → Prop) :
    {x : {a : α // p a} // q x.val} ≃ₜ {a : α // p a ∧ q a} where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun a := ⟨⟨a.val, a.property.1⟩, a.property.2⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv a := Subtype.ext rfl
  continuous_toFun := by
    have hf : Continuous (fun x : {x : {a : α // p a} // q x.val} => x.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact hf.subtype_mk (fun x => ⟨x.val.property, x.property⟩)
  continuous_invFun := by
    have h1 : Continuous
        (fun a : {a : α // p a ∧ q a} => (⟨a.val, a.property.1⟩ : {a : α // p a})) :=
      Continuous.subtype_mk continuous_subtypeVal (fun a => a.property.1)
    exact h1.subtype_mk (fun a => a.property.2)

/-- Commutativity of two subtype predicates. -/
@[expose] def subtypeInterComm {α : Type*} [TopologicalSpace α] (s t : Set α) :
    {z : ↥s // (z : α) ∈ t} ≃ₜ {y : ↥t // (y : α) ∈ s} where
  toFun z := ⟨⟨z.val.val, z.property⟩, z.val.property⟩
  invFun y := ⟨⟨y.val.val, y.property⟩, y.val.property⟩
  left_inv z := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := by
    have h1 : Continuous (fun z : {z : ↥s // (z : α) ∈ t} => (⟨z.val.val, z.property⟩ : ↥t)) :=
      Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) (fun z => z.property)
    exact Continuous.subtype_mk h1 (fun z => z.val.property)
  continuous_invFun := by
    have h1 : Continuous (fun y : {y : ↥t // (y : α) ∈ s} => (⟨y.val.val, y.property⟩ : ↥s)) :=
      Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) (fun y => y.property)
    exact Continuous.subtype_mk h1 (fun y => y.val.property)

/-- **A cut gluing is a homeomorphism over an open set on which its folding map is injective.** -/
@[expose] noncomputable def CutGluing.homeomorphOfInjOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (G : CutGluing X Y) {A : Set X} (hA : IsOpen A)
    (hinj : Set.InjOn (G.q : Y → X) (G.q ⁻¹' A)) : ↥(G.q ⁻¹' A) ≃ₜ ↥A := by
  classical
  let q' : ↥(G.q ⁻¹' A) → ↥A := (G.q : C(Y, X)).restrictPreimage A
  have hq' : IsQuotientMap q' := G.isQuotientMap_q.restrictPreimage_isOpen hA
  have hinj' : Function.Injective q' := by
    intro a b hab
    apply Subtype.ext
    exact hinj a.property b.property (congrArg Subtype.val hab)
  have hsurj' : Function.Surjective q' := by
    intro a
    obtain ⟨y, hy⟩ := G.isQuotientMap_q.surjective a.val
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    change (G.q : Y → X) y ∈ A
    rw [hy]; exact a.property
  let e : ↥(G.q ⁻¹' A) ≃ ↥A := Equiv.ofBijective q' ⟨hinj', hsurj'⟩
  have hopen : IsOpenMap q' := by
    intro O hO
    have hpre : q' ⁻¹' (q' '' O) = O := by
      ext y
      constructor
      · rintro ⟨y0, hy0, hq⟩
        have hyeq : y = y0 := hinj' hq.symm
        rwa [hyeq]
      · intro hy; exact ⟨y, hy, rfl⟩
    have hOpre : IsOpen (q' ⁻¹' (q' '' O)) := by rw [hpre]; exact hO
    exact (hq'.isCoinducing.isOpen_preimage).mp hOpre
  refine
    { toEquiv := e
      continuous_toFun := hq'.continuous
      continuous_invFun := ?_ }
  rw [continuous_def]
  intro U hU
  have hpre : (e.symm : ↥A → ↥(G.q ⁻¹' A)) ⁻¹' U = q' '' U := by
    ext a
    constructor
    · intro ha
      refine ⟨e.symm a, ha, ?_⟩
      exact e.apply_symm_apply a
    · rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ U
      rw [e.symm_apply_apply]
      exact hx
  change IsOpen (e.symm ⁻¹' U)
  rw [hpre]
  exact hopen U hU

@[simp] lemma CutGluing.homeomorphOfInjOn_apply_val {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (G : CutGluing X Y) {A : Set X} (hA : IsOpen A)
    (hinj : Set.InjOn (G.q : Y → X) (G.q ⁻¹' A)) (y : ↥(G.q ⁻¹' A)) :
    (((CutGluing.homeomorphOfInjOn G hA hinj) y).val : X) = (G.q y.val : X) := rfl

/-! ### Chart transitions -/

lemma OpenPartialHomeomorph.symm_mem_source_iff {Z Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace Y] (φ : OpenPartialHomeomorph Z Y) {y : Y} (hy : y ∈ φ.target) {s : Set Z} :
    φ.symm y ∈ s ↔ y ∈ φ '' (φ.source ∩ s) := by
  constructor
  · intro h
    exact ⟨φ.symm y, ⟨φ.map_target hy, h⟩, φ.right_inv hy⟩
  · rintro ⟨z, ⟨hzsrc, hzs⟩, hzy⟩
    have hsymm : φ.symm y = z := by
      rw [← hzy, φ.left_inv hzsrc]
    rw [hsymm]
    exact hzs

/-- The transition homeomorphism between the images of `W` under two charts. -/
@[expose] noncomputable def chartTransition {Z X Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph Z X) (ψ : OpenPartialHomeomorph Z Y) (W : Set Z)
    (hW : W ⊆ φ.source ∩ ψ.source) :
    ↥(φ '' W) ≃ₜ ↥(ψ '' W) := by
  classical
  have hWφ : W ⊆ φ.source := fun z hz => (hW hz).1
  have hWψ : W ⊆ ψ.source := fun z hz => (hW hz).2
  have hmem_φ : ∀ p : ↥(φ '' W), p.val ∈ φ.target := by
    intro p
    rcases p.property with ⟨z, hzW, hzφ⟩
    rw [← hzφ]
    exact φ.map_source (hWφ hzW)
  have hmem_ψ : ∀ q : ↥(ψ '' W), q.val ∈ ψ.target := by
    intro q
    rcases q.property with ⟨z, hzW, hzψ⟩
    rw [← hzψ]
    exact ψ.map_source (hWψ hzW)
  have hsymm_φ_mem : ∀ p : ↥(φ '' W), φ.symm p.val ∈ W := by
    intro p
    rcases p.property with ⟨z, hzW, hzφ⟩
    have : φ.symm p.val = z := by
      rw [← hzφ, φ.left_inv (hWφ hzW)]
    rw [this]; exact hzW
  have hsymm_ψ_mem : ∀ q : ↥(ψ '' W), ψ.symm q.val ∈ W := by
    intro q
    rcases q.property with ⟨z, hzW, hzψ⟩
    have : ψ.symm q.val = z := by
      rw [← hzψ, ψ.left_inv (hWψ hzW)]
    rw [this]; exact hzW
  have hcontφ : Continuous (fun p : ↥(φ '' W) => φ.symm p.val) := by
    have h := φ.continuousOn_symm.comp_continuous
      (continuous_subtypeVal (p := fun x : X => x ∈ φ '' W)) (fun p => hmem_φ p)
    exact h
  have hcontψ : Continuous (fun p : ↥(φ '' W) => ψ (φ.symm p.val)) := by
    have h : ContinuousOn ψ ψ.source := ψ.continuousOn_toFun
    exact h.comp_continuous hcontφ (fun p => hWψ (hsymm_φ_mem p))
  have hcontψ' : Continuous (fun q : ↥(ψ '' W) => ψ.symm q.val) := by
    have h := ψ.continuousOn_symm.comp_continuous
      (continuous_subtypeVal (p := fun x : Y => x ∈ ψ '' W)) (fun q => hmem_ψ q)
    exact h
  have hcontφ' : Continuous (fun q : ↥(ψ '' W) => φ (ψ.symm q.val)) := by
    have h : ContinuousOn φ φ.source := φ.continuousOn_toFun
    exact h.comp_continuous hcontψ' (fun q => hWφ (hsymm_ψ_mem q))
  refine
    { toFun := fun p => ⟨ψ (φ.symm p.val), ⟨φ.symm p.val, hsymm_φ_mem p, rfl⟩⟩
      invFun := fun q => ⟨φ (ψ.symm q.val), ⟨ψ.symm q.val, hsymm_ψ_mem q, rfl⟩⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := hcontψ.subtype_mk (fun p => ⟨φ.symm p.val, hsymm_φ_mem p, rfl⟩)
      continuous_invFun := hcontφ'.subtype_mk (fun q => ⟨ψ.symm q.val, hsymm_ψ_mem q, rfl⟩) }
  · intro p
    apply Subtype.ext
    dsimp only
    have h1 : φ.symm p.val ∈ ψ.source := hWψ (hsymm_φ_mem p)
    have h2 : ψ.symm (ψ (φ.symm p.val)) = φ.symm p.val := ψ.left_inv h1
    rw [h2]
    exact φ.right_inv (hmem_φ p)
  · intro q
    apply Subtype.ext
    dsimp only
    have h1 : ψ.symm q.val ∈ φ.source := hWφ (hsymm_ψ_mem q)
    have h2 : φ.symm (φ (ψ.symm q.val)) = ψ.symm q.val := φ.left_inv h1
    rw [h2]
    exact ψ.right_inv (hmem_ψ q)



@[simp] lemma subtypeSubtypeHomeo_apply_val {α : Type*} [TopologicalSpace α] (p q : α → Prop)
    (x : {x : {a : α // p a} // q x.val}) :
    (subtypeSubtypeHomeo p q x).val = x.val.val := rfl

@[simp] lemma subtypeInterComm_apply_val {α : Type*} [TopologicalSpace α] (s t : Set α)
    (z : {z : ↥s // (z : α) ∈ t}) :
    (subtypeInterComm s t z).val.val = z.val.val := rfl

@[simp] lemma chartTransition_apply_val {Z X Y : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph Z X) (ψ : OpenPartialHomeomorph Z Y) (W : Set Z)
    (hW : W ⊆ φ.source ∩ ψ.source) (p : ↥(φ '' W)) :
    (chartTransition φ ψ W hW p).val = ψ (φ.symm p.val) := rfl

end
end TauCeti
