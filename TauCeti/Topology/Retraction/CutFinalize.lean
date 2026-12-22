/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.Topology.Retraction.CutFinalizeBase

/-!
# Closing the boundary-coordinate inputs of the tame-ray cut presentation

This file continues `CutFinalizeBase`: it builds the cut-boundary coordinate with prescribed bank
values, proves its continuity using the base-chart edge limits, and assembles a `CutPresentation`
without the base-continuity hypothesis.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type} [TopologicalSpace Z] {bd : Set Z} {p : Z}

local notation "HP" => HalfPlaneModel
section TameThetaSrcGen

variable [T2Space Z] [WeaklyLocallyCompactSpace Z]

/-! ### The cut-boundary coordinate with prescribed bank values -/

/-- The candidate cut-boundary coordinate on the source of the cut boundary, with arbitrary
values `v0` (upper bank) and `v1` (lower bank) on the ray and at the basepoint. -/
noncomputable def tameThetaSrcGen (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd) : I := by
  classical
  let z : Z := tameGlueQ R hbd a.val
  by_cases hzbd : z ∈ bd
  · by_cases hzp : z = p
    · exact if tameSide R hbd a.val.1 a.val.2 then v0 else v1
    · exact D.theta ⟨⟨z, hzbd⟩, by intro h; exact hzp (congrArg Subtype.val h)⟩
  · exact if tameSide R hbd a.val.1 a.val.2 then v0 else v1

lemma tameThetaSrcGen_eq_of_not_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hz : tameGlueQ R hbd a.val ∉ bd) :
    tameThetaSrcGen R hbd D v0 v1 a =
      if tameSide R hbd a.val.1 a.val.2 then v0 else v1 := by
  unfold tameThetaSrcGen
  rw [dite_eq_right hz]

lemma tameThetaSrcGen_eq_of_mem_bd_of_ne (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hzbd : tameGlueQ R hbd a.val ∈ bd) (hzp : tameGlueQ R hbd a.val ≠ p) :
    tameThetaSrcGen R hbd D v0 v1 a =
      D.theta ⟨⟨tameGlueQ R hbd a.val, hzbd⟩,
        by intro h; exact hzp (congrArg Subtype.val h)⟩ := by
  unfold tameThetaSrcGen
  rw [dite_eq_left hzbd, dite_eq_right hzp]

lemma tameThetaSrcGen_eq_of_eq_p (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hzp : tameGlueQ R hbd a.val = p) :
    tameThetaSrcGen R hbd D v0 v1 a =
      if tameSide R hbd a.val.1 a.val.2 then v0 else v1 := by
  unfold tameThetaSrcGen
  have hzbd : tameGlueQ R hbd a.val ∈ bd := by rw [hzp]; exact D.hp
  rw [dite_eq_left hzbd, dite_eq_left hzp]

lemma tameThetaSrcGen_eq_of_glueQ_eq (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) {a b : TameBsrc R hbd}
    (hz : tameGlueQ R hbd a.val = tameGlueQ R hbd b.val)
    (hside : tameGlueQ R hbd a.val ∈ range R.ray.rho →
      (if tameSide R hbd a.val.1 a.val.2 then v0 else v1) =
        (if tameSide R hbd b.val.1 b.val.2 then v0 else v1)) :
    tameThetaSrcGen R hbd D v0 v1 a = tameThetaSrcGen R hbd D v0 v1 b := by
  classical
  by_cases hzbd : tameGlueQ R hbd a.val ∈ bd
  · by_cases hzp : tameGlueQ R hbd a.val = p
    · have hzp' : tameGlueQ R hbd b.val = p := by rw [← hz]; exact hzp
      rw [tameThetaSrcGen_eq_of_eq_p R hbd D v0 v1 a hzp,
        tameThetaSrcGen_eq_of_eq_p R hbd D v0 v1 b hzp']
      exact hside (by rw [hzp]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩)
    · have hzbd' : tameGlueQ R hbd b.val ∈ bd := by rw [← hz]; exact hzbd
      have hzp' : tameGlueQ R hbd b.val ≠ p := by
        intro h; apply hzp; rw [hz]; exact h
      rw [tameThetaSrcGen_eq_of_mem_bd_of_ne R hbd D v0 v1 a hzbd hzp,
        tameThetaSrcGen_eq_of_mem_bd_of_ne R hbd D v0 v1 b hzbd' hzp']
      simp only [hz]
  · have hray : tameGlueQ R hbd a.val ∈ range R.ray.rho := by
      rcases tameBsrc_glueQ_mem R hbd a with hr | hb
      · exact hr
      · exact absurd hb hzbd
    have hzbd' : tameGlueQ R hbd b.val ∉ bd := by
      intro h; apply hzbd; rw [hz]; exact h
    rw [tameThetaSrcGen_eq_of_not_mem_bd R hbd D v0 v1 a hzbd,
      tameThetaSrcGen_eq_of_not_mem_bd R hbd D v0 v1 b hzbd']
    exact hside hray

lemma tameThetaSrcGen_rel (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    {a b : TameBsrc R hbd} (hrel : tameGlueRel R hbd a.val b.val) :
    tameThetaSrcGen R hbd D v0 v1 a = tameThetaSrcGen R hbd D v0 v1 b := by
  rcases hrel with ⟨i, j, y, haeq, hbeq⟩
  have hq : tameGlueQ R hbd a.val = tameGlueQ R hbd b.val := by
    rw [haeq, hbeq]
    simpa [tameGlueQ] using (tameOverlapHomeo_q_comm R hbd i j y).symm
  apply tameThetaSrcGen_eq_of_glueQ_eq R hbd D v0 v1
  · exact hq
  · intro hray
    have hray' : ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho := by
      rw [tameGlueQ, haeq] at hray
      simpa using hray
    have hside := hbank i j y hray'
    rw [haeq, hbeq]
    simp only [hside]

lemma tameThetaSrcGen_eq_of_eqvGen (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    {a0 b0 : TameCutSource R hbd}
    (h : Relation.EqvGen (tameGlueRel R hbd) a0 b0) :
    ∀ (ha : a0 ∈ TameBsrcSet R hbd) (hb : b0 ∈ TameBsrcSet R hbd),
      tameThetaSrcGen R hbd D v0 v1 ⟨a0, ha⟩ = tameThetaSrcGen R hbd D v0 v1 ⟨b0, hb⟩ := by
  induction h with
  | rel a b hrel =>
      intro ha hb
      exact tameThetaSrcGen_rel R hbd D v0 v1 hbank hrel
  | refl a => intro _ha _hb; rfl
  | symm a b _h ih =>
      intro ha hb
      exact (ih hb ha).symm
  | trans a b c h₁ _h₂ ih₁ ih₂ =>
      intro ha hc
      have hb : b ∈ TameBsrcSet R hbd := (tameBsrc_eqvGen_iff R hbd h₁).mp ha
      exact (ih₁ ha hb).trans (ih₂ hb hc)

lemma tameThetaSrcGen_factorsThrough (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val) :
    Function.FactorsThrough (tameThetaSrcGen R hbd D v0 v1) (tameBsrcToB R hbd) := by
  intro a b hq
  have hval : tameCutMk R hbd a.val = tameCutMk R hbd b.val := congrArg Subtype.val hq
  have hEqv : Relation.EqvGen (tameGlueRel R hbd) a.val b.val := Quotient.exact hval
  exact tameThetaSrcGen_eq_of_eqvGen R hbd D v0 v1 hbank hEqv a.property b.property
lemma tameGammaThetaSrcGen_of_mem_bd_of_ne (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hzbd : tameGlueQ R hbd a.val ∈ bd) (hzp : tameGlueQ R hbd a.val ≠ p) :
    (D.gamma (tameThetaSrcGen R hbd D v0 v1 a) : Z) = tameGlueQ R hbd a.val := by
  rw [tameThetaSrcGen_eq_of_mem_bd_of_ne R hbd D v0 v1 a hzbd hzp]
  exact congrArg Subtype.val (D.theta_spec _)

lemma tameGammaThetaSrcGen_of_mem_range_ray (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hray : tameGlueQ R hbd a.val ∈ range R.ray.rho)
    (gv0 : (D.gamma v0 : Z) = p) (gv1 : (D.gamma v1 : Z) = p) :
    (D.gamma (tameThetaSrcGen R hbd D v0 v1 a) : Z) = p := by
  by_cases hzbd : tameGlueQ R hbd a.val ∈ bd
  · have hzp : tameGlueQ R hbd a.val = p := by
      rcases hray with ⟨t, ht⟩
      rw [← ht] at hzbd
      by_cases ht0 : (t : ℝ) = 0
      · have htI : t = (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) := Subtype.ext ht0
        rw [htI, R.ray.rho_zero] at ht
        exact ht.symm
      · exact absurd hzbd (R.boundary t ht0)
    rw [tameThetaSrcGen_eq_of_eq_p R hbd D v0 v1 a hzp]
    by_cases hs : tameSide R hbd a.val.1 a.val.2
    · simp [hs, gv0]
    · simp [hs, gv1]
  · rw [tameThetaSrcGen_eq_of_not_mem_bd R hbd D v0 v1 a hzbd]
    by_cases hs : tameSide R hbd a.val.1 a.val.2
    · simp [hs, gv0]
    · simp [hs, gv1]

lemma tameGammaThetaSrcGen_of_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hzbd : tameGlueQ R hbd a.val ∈ bd)
    (gv0 : (D.gamma v0 : Z) = p) (gv1 : (D.gamma v1 : Z) = p) :
    (D.gamma (tameThetaSrcGen R hbd D v0 v1 a) : Z) = tameGlueQ R hbd a.val := by
  by_cases hzp : tameGlueQ R hbd a.val = p
  · rw [tameThetaSrcGen_eq_of_eq_p R hbd D v0 v1 a hzp]
    by_cases hs : tameSide R hbd a.val.1 a.val.2
    · simp [hs, gv0, hzp]
    · simp [hs, gv1, hzp]
  · exact tameGammaThetaSrcGen_of_mem_bd_of_ne R hbd D v0 v1 a hzbd hzp

/-- The descended cut-boundary coordinate with prescribed bank values. -/
@[expose] noncomputable def tameThetaGen (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrcGen R hbd D v0 v1)) :
    C((tameCutGluing R hbd).B, I) :=
  (isQuotientMap_tameBsrcToBMap R hbd).lift
    ⟨tameThetaSrcGen R hbd D v0 v1, hcont⟩
    (tameThetaSrcGen_factorsThrough R hbd D v0 v1 hbank)

lemma tameThetaGen_comp (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrcGen R hbd D v0 v1)) :
    (tameThetaGen R hbd D v0 v1 hbank hcont).comp (tameBsrcToBMap R hbd) =
      ⟨tameThetaSrcGen R hbd D v0 v1, hcont⟩ := by
  unfold tameThetaGen
  exact (isQuotientMap_tameBsrcToBMap R hbd).lift_comp _ _

lemma tameThetaGen_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrcGen R hbd D v0 v1)) (a : TameBsrc R hbd) :
    tameThetaGen R hbd D v0 v1 hbank hcont (tameBsrcToBMap R hbd a) =
      tameThetaSrcGen R hbd D v0 v1 a := by
  have h := congrArg (fun f : C(TameBsrc R hbd, I) => f a)
    (tameThetaGen_comp R hbd D v0 v1 hbank hcont)
  simpa using h

lemma tameGammaThetaGen_of_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrcGen R hbd D v0 v1))
    (gv0 : (D.gamma v0 : Z) = p) (gv1 : (D.gamma v1 : Z) = p)
    (b : (tameCutGluing R hbd).B)
    (hb : (tameCutGluing R hbd).q b ∈ bd) :
    (D.gamma (tameThetaGen R hbd D v0 v1 hbank hcont b) : Z) =
      (tameCutGluing R hbd).q b := by
  obtain ⟨a, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b
  rw [tameThetaGen_apply R hbd D v0 v1 hbank hcont a]
  change (D.gamma (tameThetaSrcGen R hbd D v0 v1 a) : Z) = tameGlueQ R hbd a.val
  exact tameGammaThetaSrcGen_of_mem_bd R hbd D v0 v1 a hb gv0 gv1

lemma tameThetaGen_factorsThrough_q (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    (hcont : Continuous (tameThetaSrcGen R hbd D v0 v1))
    (gv0 : (D.gamma v0 : Z) = p) (gv1 : (D.gamma v1 : Z) = p) :
    Function.FactorsThrough
      (fun b : (tameCutGluing R hbd).B =>
        D.gamma (tameThetaGen R hbd D v0 v1 hbank hcont b))
      (fun b : (tameCutGluing R hbd).B => (tameCutGluing R hbd).q b) := by
  intro b1 b2 hq
  obtain ⟨a1, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b1
  obtain ⟨a2, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b2
  dsimp only
  rw [tameThetaGen_apply R hbd D v0 v1 hbank hcont a1,
    tameThetaGen_apply R hbd D v0 v1 hbank hcont a2]
  apply Subtype.ext
  have hz : tameGlueQ R hbd a1.val = tameGlueQ R hbd a2.val := hq
  by_cases hzbd : tameGlueQ R hbd a1.val ∈ bd
  · by_cases hzp : tameGlueQ R hbd a1.val = p
    · have hzp2 : tameGlueQ R hbd a2.val = p := by rw [← hz]; exact hzp
      have hray1 : tameGlueQ R hbd a1.val ∈ range R.ray.rho := by
        rw [hzp]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
      have hray2 : tameGlueQ R hbd a2.val ∈ range R.ray.rho := by
        rw [hzp2]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
      rw [tameGammaThetaSrcGen_of_mem_range_ray R hbd D v0 v1 a1 hray1 gv0 gv1,
        tameGammaThetaSrcGen_of_mem_range_ray R hbd D v0 v1 a2 hray2 gv0 gv1]
    · have hzbd2 : tameGlueQ R hbd a2.val ∈ bd := by rw [← hz]; exact hzbd
      have hzp2 : tameGlueQ R hbd a2.val ≠ p := by
        intro h; apply hzp; rw [hz]; exact h
      rw [tameGammaThetaSrcGen_of_mem_bd_of_ne R hbd D v0 v1 a1 hzbd hzp,
        tameGammaThetaSrcGen_of_mem_bd_of_ne R hbd D v0 v1 a2 hzbd2 hzp2, hz]
  · have hzbd2 : tameGlueQ R hbd a2.val ∉ bd := by
      intro h; apply hzbd; rw [hz]; exact h
    have hray1 : tameGlueQ R hbd a1.val ∈ range R.ray.rho := by
      rcases tameBsrc_glueQ_mem R hbd a1 with hr | hb
      · exact hr
      · exact absurd hb hzbd
    have hray2 : tameGlueQ R hbd a2.val ∈ range R.ray.rho := by
      rcases tameBsrc_glueQ_mem R hbd a2 with hr | hb
      · exact hr
      · exact absurd hb hzbd2
    rw [tameGammaThetaSrcGen_of_mem_range_ray R hbd D v0 v1 a1 hray1 gv0 gv1,
      tameGammaThetaSrcGen_of_mem_range_ray R hbd D v0 v1 a2 hray2 gv0 gv1]

/-! ### Continuity of the cut-boundary coordinate -/

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma continuous_tameSide_cutY (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    Continuous (fun y : cutY R hbd i => tameSide R hbd i y) := by
  cases i with
  | none =>
      have h : (fun y : cutY R hbd none => tameSide R hbd none y) = fun _ => true := by
        funext y; rfl
      rw [h]
      exact continuous_const
  | some j =>
      cases j with
      | none =>
          let f : (↥Qup ⊕ ↥Qdown) → Bool := Sum.elim (fun _ => true) (fun _ => false)
          have hf : Continuous f :=
            continuous_sumElim.mpr ⟨continuous_const, continuous_const⟩
          have h : (fun y : cutY R hbd (some none) => tameSide R hbd (some none) y) =
              f ∘ (fun y : cutY R hbd (some none) => (y.val : ↥Qup ⊕ ↥Qdown)) := by
            funext y
            rcases y with ⟨s, hs⟩
            cases s <;> rfl
          rw [h]
          exact hf.comp continuous_subtypeVal
      | some t =>
          let f : (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → Bool :=
            Sum.elim (fun _ => true) (fun _ => false)
          have hf : Continuous f :=
            continuous_sumElim.mpr ⟨continuous_const, continuous_const⟩
          have h : (fun y : cutY R hbd (some (some t)) =>
                tameSide R hbd (some (some t)) y) =
              f ∘ (fun y : cutY R hbd (some (some t)) =>
                (y.val : ↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane)) := by
            funext y
            rcases y with ⟨s, hs⟩
            cases s <;> rfl
          rw [h]
          exact hf.comp continuous_subtypeVal

/-- The local bank side, as a continuous `Bool`-valued function on the source of the cut
boundary. -/
def tameSideSrc (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameCutSource R hbd) : Bool :=
  tameSide R hbd a.1 a.2

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma continuous_tameSideSrc (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (tameSideSrc R hbd) :=
  continuous_sigma (fun i => by
    simpa [tameSideSrc] using continuous_tameSide_cutY R hbd i)

/-- The bank-dependent values `v0`/`v1` as a continuous function on the source of the cut
boundary. -/
noncomputable def tameSideVal (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (v0 v1 : I) (a : TameBsrc R hbd) : I :=
  if tameSide R hbd a.val.1 a.val.2 then v0 else v1

lemma continuous_tameSideVal (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (v0 v1 : I) :
    Continuous (tameSideVal R hbd v0 v1) := by
  have hb : Continuous (fun a : TameBsrc R hbd => tameSideSrc R hbd a.val) :=
    (continuous_tameSideSrc R hbd).comp
      (continuous_subtypeVal : Continuous (Subtype.val : TameBsrc R hbd → TameCutSource R hbd))
  have hmap : Continuous (fun b : Bool => if b then v0 else v1) :=
    continuous_of_discreteTopology
  have hcomp := hmap.comp hb
  exact hcomp.congr (fun a => rfl)

/-- The second coordinate of the base chart, extended by zero off the base chart component. -/
def tameBaseYOn (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    (i : CutIndex) → cutY R hbd i → ℝ
  | none => fun _ => 0
  | some none => fun y => (baseLocalCutGluing.q y.val).val.2
  | some (some _) => fun _ => 0

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma continuous_tameBaseYOn (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (i : CutIndex) :
    Continuous (tameBaseYOn R hbd i) := by
  cases i with
  | none => exact continuous_const
  | some j =>
      cases j with
      | none =>
          exact (continuous_snd.comp continuous_subtypeVal).comp
            (baseLocalCutGluing.q.continuous.comp continuous_subtypeVal)
      | some t => exact continuous_const

/-- The base-chart second coordinate on the whole source of the cut boundary. -/
def tameBaseY (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (a : TameCutSource R hbd) : ℝ :=
  tameBaseYOn R hbd a.1 a.2

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma continuous_tameBaseY (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (tameBaseY R hbd) :=
  continuous_sigma (fun i => continuous_tameBaseYOn R hbd i)

lemma continuous_tameGlueQ (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (tameGlueQ R hbd) :=
  continuous_sigma (fun i =>
    continuous_subtypeVal.comp (tameLocalCutGluing R hbd i).q.continuous)

lemma continuous_tameGlueQ_subtype (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (fun a : TameBsrc R hbd => tameGlueQ R hbd a.val) :=
  (continuous_tameGlueQ R hbd).comp continuous_subtypeVal

lemma continuous_tameBaseY_subtype (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (fun a : TameBsrc R hbd => tameBaseY R hbd a.val) :=
  (continuous_tameBaseY R hbd).comp continuous_subtypeVal

lemma continuous_tameSide_subtype (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (fun a : TameBsrc R hbd => tameSide R hbd a.val.1 a.val.2) := by
  have := (continuous_tameSideSrc R hbd).comp
    (continuous_subtypeVal (p := fun a : TameCutSource R hbd => a ∈ TameBsrcSet R hbd))
  exact this.congr (fun a => rfl)
lemma tameThetaSrcGen_continuousAt_of_not_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hz : tameGlueQ R hbd a.val ∉ bd) :
    ContinuousAt (tameThetaSrcGen R hbd D v0 v1) a := by
  have hU : IsOpen {x : TameBsrc R hbd | tameGlueQ R hbd x.val ∉ bd} :=
    hbd.isOpen_compl.preimage (continuous_tameGlueQ_subtype R hbd)
  have hEq : Set.EqOn (tameThetaSrcGen R hbd D v0 v1)
      (tameSideVal R hbd v0 v1) {x : TameBsrc R hbd | tameGlueQ R hbd x.val ∉ bd} := by
    intro x hx
    exact tameThetaSrcGen_eq_of_not_mem_bd R hbd D v0 v1 x hx
  have hcontU : ContinuousOn (tameThetaSrcGen R hbd D v0 v1)
      {x : TameBsrc R hbd | tameGlueQ R hbd x.val ∉ bd} :=
    (continuous_tameSideVal R hbd v0 v1).continuousOn.congr hEq
  exact hcontU.continuousAt (hU.mem_nhds hz)

/-- Away from the basepoint, over the original boundary the coordinate is the boundary section. -/
lemma tameThetaSrcGen_continuousAt_of_mem_bd_of_ne (R : TameBoundaryRay Z bd p)
    (hbd : IsClosed bd) (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hzbd : tameGlueQ R hbd a.val ∈ bd) (hzp : tameGlueQ R hbd a.val ≠ p) :
    ContinuousAt (tameThetaSrcGen R hbd D v0 v1) a := by
  let z : Z := tameGlueQ R hbd a.val
  have hznotrange : z ∉ range R.ray.rho := by
    intro hmem
    rcases hmem with ⟨t, ht⟩
    have hzbd' : R.ray.rho t ∈ bd := ht ▸ hzbd
    by_cases ht0 : (t : ℝ) = 0
    · have htI : t = (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) := Subtype.ext ht0
      rw [htI, R.ray.rho_zero] at ht
      exact hzp ht.symm
    · exact R.boundary t ht0 hzbd'
  let O : Set Z := (range R.ray.rho)ᶜ ∩ {p}ᶜ
  have hO : IsOpen O := (isClosed_range_ray R).isOpen_compl.inter isOpen_compl_singleton
  have haO : z ∈ O := ⟨hznotrange, hzp⟩
  let U : Set (TameBsrc R hbd) := {x | tameGlueQ R hbd x.val ∈ O}
  have hU : IsOpen U := hO.preimage (continuous_tameGlueQ_subtype R hbd)
  have haU : a ∈ U := haO
  have hObd : ∀ x : ↥U, tameGlueQ R hbd (x : TameBsrc R hbd) ∈ bd := by
    intro x
    rcases tameBsrc_glueQ_mem R hbd (x : TameBsrc R hbd) with hr | hb
    · exact absurd hr x.property.1
    · exact hb
  have hOne : ∀ x : ↥U, (⟨tameGlueQ R hbd (x : TameBsrc R hbd), hObd x⟩ : bd) ≠ ⟨p, D.hp⟩ := by
    intro x hx
    exact x.property.2 (congrArg Subtype.val hx)
  let φ : ↥U → {b : bd // b ≠ ⟨p, D.hp⟩} := fun x =>
    ⟨⟨tameGlueQ R hbd (x : TameBsrc R hbd), hObd x⟩, hOne x⟩
  have hφ : Continuous φ := by
    have hq : Continuous (fun x : ↥U => tameGlueQ R hbd (x : TameBsrc R hbd)) :=
      (continuous_tameGlueQ_subtype R hbd).comp continuous_subtypeVal
    have hbdmap : Continuous (fun x : ↥U =>
        (⟨tameGlueQ R hbd (x : TameBsrc R hbd), hObd x⟩ : bd)) :=
      Continuous.subtype_mk hq hObd
    exact Continuous.subtype_mk hbdmap hOne
  have hEq : (fun x : ↥U => tameThetaSrcGen R hbd D v0 v1 (x : TameBsrc R hbd)) =
      (fun x : ↥U => D.theta (φ x)) := by
    funext x
    rw [tameThetaSrcGen_eq_of_mem_bd_of_ne R hbd D v0 v1 (x : TameBsrc R hbd) (hObd x) x.property.2]
  have hcomp : Continuous (fun x : ↥U => tameThetaSrcGen R hbd D v0 v1 (x : TameBsrc R hbd)) :=
    (D.theta.continuous.comp hφ).congr (fun x => (congrFun hEq x).symm)
  have hcontU : ContinuousOn (tameThetaSrcGen R hbd D v0 v1) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcomp
  exact hcontU.continuousAt (hU.mem_nhds haU)

lemma tameBaseIndex_of_glueQ_eq_p (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameBsrc R hbd) (hzp : tameGlueQ R hbd a.val = p) : a.val.1 = some none := by
  rcases a with ⟨⟨i, y⟩, hB⟩
  cases i with
  | none =>
      have hy : (y.val : Z) = p := by
        have hq : ((tameLocalCutGluing R hbd none).q y : Z) = (y.val : Z) := by
          rw [tameLocalCutGluing_q_eq R hbd none]
          exact cutGluing_none_q_apply R hbd y
        exact hq.symm.trans hzp
      have hp_range : p ∈ range R.ray.rho := ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
      have hmem : (y.val : Z) ∈ range R.ray.rho := by
        rw [hy]; exact hp_range
      exact (y.property hmem).elim
  | some j =>
      cases j with
      | none => rfl
      | some t =>
          have hzsrc : (interiorChart R hbd t).symm (planeSlitMap y.val) ∈
              (interiorChart R hbd t).source :=
            (interiorChart R hbd t).map_target y.property
          have hzp1 : ((interiorLocalCut R hbd t).q y : Z) = p := hzp
          have hq := interiorLocalCut_q_apply R hbd t y
          have hzp2 : ((interiorLocalCut R hbd t).q y : Z) =
              (interiorChart R hbd t).symm (planeSlitMap y.val) := hq
          have hzp' : (interiorChart R hbd t).symm (planeSlitMap y.val) = p :=
            hzp2.symm.trans hzp1
          exact absurd R.hp (by
            rw [← hzp']
            exact interiorChart_avoid_bd R hbd t hzsrc)

lemma tameBaseY_eq_zero_of_glueQ_eq_p (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameBsrc R hbd) (hzp : tameGlueQ R hbd a.val = p) :
    tameBaseY R hbd a.val = 0 := by
  have hi := tameBaseIndex_of_glueQ_eq_p R hbd a hzp
  rcases a with ⟨⟨i, y⟩, hB⟩
  simp only at hi
  subst hi
  have hchart : (goodBaseChart R) ((goodBaseChart R).symm (baseLocalCutGluing.q y.val)) =
      (goodBaseChart R) p := by
    have hglue : tameGlueQ R hbd ⟨some none, y⟩ = (goodBaseChart R).symm (baseLocalCutGluing.q y.val) := by
      rfl
    rw [← hglue, hzp]
  rw [(goodBaseChart R).right_inv y.property, tameBaseChart_p_zero R] at hchart
  have hq : baseLocalCutGluing.q y.val = (⟨(0, 0), by simp⟩ : HP) := hchart
  simp only [tameBaseY, tameBaseYOn]
  rw [hq]


/-- Profile of the upper-bank value along the base-chart boundary coordinate. -/
noncomputable def tameEdgeUpProfile (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p)
    (y : ℝ) : I :=
  if h0 : y ≤ 0 then tameBaseEdgeUp R D
  else if h1 : y < tameBaseEdgeEps R then
    D.theta (tameBaseBdPoint R D.hp y (ne_of_gt (lt_of_not_ge h0))
      (by rw [abs_of_pos (lt_of_not_ge h0)]; exact h1))
  else tameBaseEdgeUp R D

/-- Profile of the lower-bank value along the negated base-chart boundary coordinate. -/
noncomputable def tameEdgeDownProfile (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p)
    (t : ℝ) : I :=
  if h0 : t ≤ 0 then tameBaseEdgeDown R D
  else if h1 : t < tameBaseEdgeEps R then
    D.theta (tameBaseBdPoint R D.hp (-t) (by linarith [lt_of_not_ge h0])
      (by rw [abs_neg, abs_of_pos (lt_of_not_ge h0)]; exact h1))
  else tameBaseEdgeDown R D

lemma tameEdgeUpProfile_zero (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    tameEdgeUpProfile R D 0 = tameBaseEdgeUp R D := by
  simp [tameEdgeUpProfile]

lemma tameEdgeDownProfile_zero (R : TameBoundaryRay Z bd p) (D : BoundaryLoopSection Z bd p) :
    tameEdgeDownProfile R D 0 = tameBaseEdgeDown R D := by
  simp [tameEdgeDownProfile]

lemma tameEdgeUpProfile_tendsto_gt_zero (R : TameBoundaryRay Z bd p)
    (D : BoundaryLoopSection Z bd p) :
    Tendsto (tameEdgeUpProfile R D) (𝓝[>] (0 : ℝ)) (𝓝 (tameBaseEdgeUp R D)) := by
  have hEq : (tameEdgeUpProfile R D) =ᶠ[𝓝[>] (0 : ℝ)] tameBaseEdgeUpFun R D := by
    filter_upwards [Ioo_mem_nhdsGT (tameBaseEdgeEps_pos R)] with y hy
    have hle : ¬ y ≤ 0 := not_le.mpr hy.1
    simp [tameEdgeUpProfile, hle, hy.2, tameBaseEdgeUpFun_of_mem R D hy]
  exact Filter.Tendsto.congr' hEq.symm (tameBaseEdgeUp_tendsto R D)

lemma continuousAt_tameEdgeUpProfile_zero (R : TameBoundaryRay Z bd p)
    (D : BoundaryLoopSection Z bd p) :
    ContinuousAt (tameEdgeUpProfile R D) 0 := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · have hconst : ContinuousWithinAt (fun _ : ℝ => tameBaseEdgeUp R D) (Iic (0 : ℝ)) 0 :=
      continuousWithinAt_const
    refine hconst.congr ?_ ?_
    · intro y hy
      have hy' : y ≤ 0 := hy
      simp only [tameEdgeUpProfile]
      exact dite_eq_left hy'
    · simp only [tameEdgeUpProfile]
      exact dite_eq_left (le_refl (0 : ℝ))
  · have hgt := tameEdgeUpProfile_tendsto_gt_zero R D
    have hIci : Tendsto (tameEdgeUpProfile R D) (𝓝[Ici (0 : ℝ)] 0)
        (𝓝 (tameBaseEdgeUp R D)) := by
      have hIci_eq : Ici (0 : ℝ) = Ioi (0 : ℝ) ∪ {0} := by
        ext x; simp [le_iff_lt_or_eq]
      rw [hIci_eq, nhdsWithin_union]
      refine Filter.Tendsto.sup hgt ?_
      have hEq : (tameEdgeUpProfile R D) =ᶠ[𝓝[{0}] (0 : ℝ)]
          (fun _ => tameBaseEdgeUp R D) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hy0 : y = 0 := Set.mem_singleton_iff.mp hy
        simp [tameEdgeUpProfile, hy0]
      exact Filter.Tendsto.congr' hEq.symm tendsto_const_nhds
    have h0 : tameEdgeUpProfile R D 0 = tameBaseEdgeUp R D := by
      simp [tameEdgeUpProfile]
    change Tendsto (tameEdgeUpProfile R D) (𝓝[Ici (0 : ℝ)] 0)
      (𝓝 (tameEdgeUpProfile R D 0))
    rw [h0]
    exact hIci

lemma tameEdgeDownProfile_tendsto_gt_zero (R : TameBoundaryRay Z bd p)
    (D : BoundaryLoopSection Z bd p) :
    Tendsto (tameEdgeDownProfile R D) (𝓝[>] (0 : ℝ)) (𝓝 (tameBaseEdgeDown R D)) := by
  have hEq : (tameEdgeDownProfile R D) =ᶠ[𝓝[>] (0 : ℝ)] tameBaseEdgeDownFun R D := by
    filter_upwards [Ioo_mem_nhdsGT (tameBaseEdgeEps_pos R)] with t ht
    have hle : ¬ t ≤ 0 := not_le.mpr ht.1
    simp [tameEdgeDownProfile, hle, ht.2, tameBaseEdgeDownFun_of_mem R D ht]
  exact Filter.Tendsto.congr' hEq.symm (tameBaseEdgeDown_tendsto R D)

lemma continuousAt_tameEdgeDownProfile_zero (R : TameBoundaryRay Z bd p)
    (D : BoundaryLoopSection Z bd p) :
    ContinuousAt (tameEdgeDownProfile R D) 0 := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · have hconst : ContinuousWithinAt (fun _ : ℝ => tameBaseEdgeDown R D) (Iic (0 : ℝ)) 0 :=
      continuousWithinAt_const
    refine hconst.congr ?_ ?_
    · intro t ht
      have ht' : t ≤ 0 := ht
      simp only [tameEdgeDownProfile]
      exact dite_eq_left ht'
    · simp only [tameEdgeDownProfile]
      exact dite_eq_left (le_refl (0 : ℝ))
  · have hgt := tameEdgeDownProfile_tendsto_gt_zero R D
    have hIci : Tendsto (tameEdgeDownProfile R D) (𝓝[Ici (0 : ℝ)] 0)
        (𝓝 (tameBaseEdgeDown R D)) := by
      have hIci_eq : Ici (0 : ℝ) = Ioi (0 : ℝ) ∪ {0} := by
        ext x; simp [le_iff_lt_or_eq]
      rw [hIci_eq, nhdsWithin_union]
      refine Filter.Tendsto.sup hgt ?_
      have hEq : (tameEdgeDownProfile R D) =ᶠ[𝓝[{0}] (0 : ℝ)]
          (fun _ => tameBaseEdgeDown R D) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t = 0 := Set.mem_singleton_iff.mp ht
        simp [tameEdgeDownProfile, ht0]
      exact Filter.Tendsto.congr' hEq.symm tendsto_const_nhds
    have h0 : tameEdgeDownProfile R D 0 = tameBaseEdgeDown R D := by
      simp [tameEdgeDownProfile]
    change Tendsto (tameEdgeDownProfile R D) (𝓝[Ici (0 : ℝ)] 0)
      (𝓝 (tameEdgeDownProfile R D 0))
    rw [h0]
    exact hIci

/-- When the base-chart second coordinate vanishes, the cut-boundary coordinate is the bank
value. -/
lemma tameThetaSrcGen_eq_bankValue_of_baseY_zero (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hne : a.val.1 ≠ none) (hy0 : tameBaseY R hbd a.val = 0) :
    tameThetaSrcGen R hbd D v0 v1 a =
      if tameSide R hbd a.val.1 a.val.2 then v0 else v1 := by
  rcases a with ⟨⟨i, y⟩, hB⟩
  cases i with
  | none => exact absurd rfl hne
  | some j =>
      cases j with
      | none =>
          have hyq : (baseLocalCutGluing.q y.val).val.2 = 0 := by
            simpa [tameBaseY, tameBaseYOn] using hy0
          have hglue : tameGlueQ R hbd ⟨some none, y⟩ =
              (goodBaseChart R).symm (baseLocalCutGluing.q y.val) := rfl
          have hzsrc : tameGlueQ R hbd ⟨some none, y⟩ ∈ (goodBaseChart R).source := by
            rw [hglue]
            exact (goodBaseChart R).map_target y.property
          by_cases hzbd : tameGlueQ R hbd ⟨some none, y⟩ ∈ bd
          · have hqx : (baseLocalCutGluing.q y.val).val.1 = 0 := by
              have h := (goodBaseChart_mem_bd_iff R hzsrc).mp hzbd
              rw [hglue, (goodBaseChart R).right_inv y.property] at h
              exact h
            have hq0 : baseLocalCutGluing.q y.val = (⟨(0, 0), by simp⟩ : HP) := by
              apply Subtype.ext
              apply Prod.ext
              · simpa using hqx
              · simpa using hyq
            have hchart1 : (goodBaseChart R) (tameGlueQ R hbd ⟨some none, y⟩) =
                baseLocalCutGluing.q y.val := by
              rw [hglue]
              exact (goodBaseChart R).right_inv y.property
            have hzp : tameGlueQ R hbd ⟨some none, y⟩ = p := by
              have hchart : (goodBaseChart R) (tameGlueQ R hbd ⟨some none, y⟩) =
                  (goodBaseChart R) p := by
                rw [hchart1, hq0, tameBaseChart_p_zero R]
              exact (goodBaseChart R).injOn hzsrc (goodBaseChart_p_mem R) hchart
            rw [tameThetaSrcGen_eq_of_eq_p R hbd D v0 v1 (⟨⟨some none, y⟩, hB⟩ : TameBsrc R hbd) hzp]
          · rw [tameThetaSrcGen_eq_of_not_mem_bd R hbd D v0 v1 (⟨⟨some none, y⟩, hB⟩ : TameBsrc R hbd) hzbd]
      | some t =>
          have hzsrc : (interiorChart R hbd t).symm (planeSlitMap y.val) ∈
              (interiorChart R hbd t).source :=
            (interiorChart R hbd t).map_target y.property
          have hz : tameGlueQ R hbd ⟨some (some t), y⟩ =
              (interiorChart R hbd t).symm (planeSlitMap y.val) := rfl
          have hzbd : tameGlueQ R hbd ⟨some (some t), y⟩ ∉ bd := by
            rw [hz]
            exact interiorChart_avoid_bd R hbd t hzsrc
          rw [tameThetaSrcGen_eq_of_not_mem_bd R hbd D v0 v1 (⟨⟨some (some t), y⟩, hB⟩ : TameBsrc R hbd) hzbd]

lemma tameThetaSrcGen_eq_baseBdPoint_of_baseY_ne_zero (R : TameBoundaryRay Z bd p)
    (hbd : IsClosed bd) (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hbase : a.val.1 = some none) (hynz : tameBaseY R hbd a.val ≠ 0)
    (hyε : |tameBaseY R hbd a.val| < tameBaseEdgeEps R) :
    tameThetaSrcGen R hbd D v0 v1 a =
      D.theta (tameBaseBdPoint R D.hp (tameBaseY R hbd a.val) hynz hyε) := by
  rcases a with ⟨⟨i, y⟩, hB⟩
  cases i with
  | none => exact absurd hbase (by simp)
  | some j =>
      cases j with
      | none =>
          let q0 : HP := baseLocalCutGluing.q y.val
          have hyval : tameBaseY R hbd (⟨⟨some none, y⟩, hB⟩ : TameBsrc R hbd) = q0.val.2 := rfl
          have hynz' : q0.val.2 ≠ 0 := by rwa [hyval] at hynz
          have hglue : tameGlueQ R hbd ⟨some none, y⟩ =
              (goodBaseChart R).symm q0 := rfl
          have hzsrc : tameGlueQ R hbd ⟨some none, y⟩ ∈ (goodBaseChart R).source := by
            rw [hglue]
            exact (goodBaseChart R).map_target y.property
          have hchartz : (goodBaseChart R) (tameGlueQ R hbd ⟨some none, y⟩) = q0 := by
            rw [hglue]
            exact (goodBaseChart R).right_inv y.property
          have hznotrange : tameGlueQ R hbd ⟨some none, y⟩ ∉ range R.ray.rho := by
            intro hmem
            rw [goodBaseChart_mem_ray_iff R hzsrc] at hmem
            rw [hchartz] at hmem
            exact hynz' hmem
          have hzbd : tameGlueQ R hbd ⟨some none, y⟩ ∈ bd := by
            rcases tameBsrc_glueQ_mem R hbd (⟨⟨some none, y⟩, hB⟩ : TameBsrc R hbd) with hr | hb
            · exact absurd hr hznotrange
            · exact hb
          have hzp : tameGlueQ R hbd ⟨some none, y⟩ ≠ p := by
            intro hzpeq
            have hchart : (goodBaseChart R) (tameGlueQ R hbd ⟨some none, y⟩) =
                (goodBaseChart R) p := by rw [hzpeq]
            rw [hchartz, tameBaseChart_p_zero R] at hchart
            have hzero : q0.val.2 = 0 := by rw [hchart]
            exact hynz' hzero
          have hq0x : q0.val.1 = 0 := by
            have h := (goodBaseChart_mem_bd_iff R hzsrc).mp hzbd
            rwa [hchartz] at h
          have hz_eq : tameGlueQ R hbd ⟨some none, y⟩ = tameBaseBdZ R (tameBaseY R hbd (⟨⟨some none, y⟩, hB⟩ : TameBsrc R hbd)) := by
            rw [hyval, tameBaseBdZ]
            have hqeq : (⟨(0, q0.val.2), by simp⟩ : HP) = q0 := by
              apply Subtype.ext
              apply Prod.ext
              · symm; exact hq0x
              · rfl
            rw [hqeq, ← hglue]
          have hpt : (⟨⟨tameGlueQ R hbd ⟨some none, y⟩, hzbd⟩,
              fun h => hzp (congrArg Subtype.val h)⟩ : {b : bd // b ≠ ⟨p, D.hp⟩}) =
              tameBaseBdPoint R D.hp (tameBaseY R hbd (⟨⟨some none, y⟩, hB⟩ : TameBsrc R hbd))
                hynz hyε := by
            apply Subtype.ext
            apply Subtype.ext
            simpa [tameBaseBdPoint] using hz_eq
          rw [tameThetaSrcGen_eq_of_mem_bd_of_ne R hbd D v0 v1 (⟨⟨some none, y⟩, hB⟩ : TameBsrc R hbd)
            hzbd hzp]
          exact congrArg D.theta hpt
      | some t => exact absurd hbase (by simp)

lemma tameBaseIndex_of_baseY_ne_zero (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameBsrc R hbd) (hne : a.val.1 ≠ none) (hynz : tameBaseY R hbd a.val ≠ 0) :
    a.val.1 = some none := by
  rcases h : a.val.1 with _ | j
  · exact absurd h hne
  · rcases j with _ | t
    · rfl
    · exfalso
      have hz : tameBaseY R hbd a.val = 0 := by
        rcases a with ⟨⟨i, y⟩, hB⟩
        simp only at h
        subst h
        simp [tameBaseY, tameBaseYOn]
      exact hynz hz

lemma tameThetaSrcGen_eq_upProfile_of_side (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hne : a.val.1 ≠ none) (hs : tameSide R hbd a.val.1 a.val.2 = true)
    (hy0 : 0 ≤ tameBaseY R hbd a.val) (hyε : tameBaseY R hbd a.val < tameBaseEdgeEps R)
    (hv0 : v0 = tameBaseEdgeUp R D) :
    tameThetaSrcGen R hbd D v0 v1 a = tameEdgeUpProfile R D (tameBaseY R hbd a.val) := by
  by_cases hyzero : tameBaseY R hbd a.val = 0
  · rw [tameThetaSrcGen_eq_bankValue_of_baseY_zero R hbd D v0 v1 a hne hyzero, hs]
    rw [hyzero, tameEdgeUpProfile_zero, ← hv0]
    simp
  · have hypos : 0 < tameBaseY R hbd a.val := lt_of_le_of_ne hy0 (Ne.symm hyzero)
    have hbase := tameBaseIndex_of_baseY_ne_zero R hbd a hne hyzero
    have hyεabs : |tameBaseY R hbd a.val| < tameBaseEdgeEps R := by
      rwa [abs_of_pos hypos]
    rw [tameThetaSrcGen_eq_baseBdPoint_of_baseY_ne_zero R hbd D v0 v1 a hbase hyzero hyεabs]
    have hle : ¬ tameBaseY R hbd a.val ≤ 0 := not_le.mpr hypos
    simp only [tameEdgeUpProfile, hle, hyε, dite_false, dite_true]

lemma tameThetaSrcGen_eq_downProfile_of_side (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I) (a : TameBsrc R hbd)
    (hne : a.val.1 ≠ none) (hs : tameSide R hbd a.val.1 a.val.2 = false)
    (hy0 : tameBaseY R hbd a.val ≤ 0) (hyε : -tameBaseEdgeEps R < tameBaseY R hbd a.val)
    (hv1 : v1 = tameBaseEdgeDown R D) :
    tameThetaSrcGen R hbd D v0 v1 a = tameEdgeDownProfile R D (-tameBaseY R hbd a.val) := by
  by_cases hyzero : tameBaseY R hbd a.val = 0
  · rw [tameThetaSrcGen_eq_bankValue_of_baseY_zero R hbd D v0 v1 a hne hyzero, hs]
    rw [hyzero, neg_zero, tameEdgeDownProfile_zero, ← hv1]
    simp
  · have hyneg : tameBaseY R hbd a.val < 0 := lt_of_le_of_ne hy0 hyzero
    have hbase := tameBaseIndex_of_baseY_ne_zero R hbd a hne hyzero
    have hyεabs : |tameBaseY R hbd a.val| < tameBaseEdgeEps R := by
      rw [abs_of_neg hyneg]; linarith
    rw [tameThetaSrcGen_eq_baseBdPoint_of_baseY_ne_zero R hbd D v0 v1 a hbase hyzero hyεabs]
    have htpos : 0 < -tameBaseY R hbd a.val := by linarith
    have htε : -tameBaseY R hbd a.val < tameBaseEdgeEps R := by linarith
    simp only [tameEdgeDownProfile, not_le.mpr htpos, htε, dite_false, dite_true, neg_neg]

lemma tameBaseY_nonneg_of_side_true (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameBsrc R hbd) (hne : a.val.1 ≠ none)
    (hs : tameSide R hbd a.val.1 a.val.2 = true) :
    0 ≤ tameBaseY R hbd a.val := by
  rcases a with ⟨⟨i, y⟩, hB⟩
  cases i with
  | none => exact absurd rfl hne
  | some j =>
      cases j with
      | none =>
          rcases y with ⟨s, hy⟩
          cases s with
          | inl q =>
              have hq : 0 ≤ q.val.val.2 := by simpa [Qup] using q.property
              simpa [tameBaseY, tameBaseYOn, baseLocalCutGluing] using hq
          | inr q =>
              simp [tameSide] at hs
      | some t =>
          simp [tameBaseY, tameBaseYOn]

lemma tameBaseY_nonpos_of_side_false (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameBsrc R hbd) (hne : a.val.1 ≠ none)
    (hs : tameSide R hbd a.val.1 a.val.2 = false) :
    tameBaseY R hbd a.val ≤ 0 := by
  rcases a with ⟨⟨i, y⟩, hB⟩
  cases i with
  | none => exact absurd rfl hne
  | some j =>
      cases j with
      | none =>
          rcases y with ⟨s, hy⟩
          cases s with
          | inl q => simp [tameSide] at hs
          | inr q =>
              have hq : q.val.val.2 ≤ 0 := by simpa [Qdown] using q.property
              simpa [tameBaseY, tameBaseYOn, baseLocalCutGluing] using hq
      | some t =>
          simp [tameBaseY, tameBaseYOn]

lemma isOpen_tameIndex_ne_none (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsOpen {a : TameBsrc R hbd | a.val.1 ≠ none} := by
  have hO : IsOpen {a : TameCutSource R hbd | a.1 ≠ none} := by
    rw [isOpen_sigma_iff]
    intro i
    by_cases hi : i = none
    · subst hi
      have hpre : Sigma.mk none ⁻¹' {a : TameCutSource R hbd | a.1 ≠ none} =
          (∅ : Set (cutY R hbd none)) := by
        ext y; simp
      rw [hpre]; exact isOpen_empty
    · have hpre : Sigma.mk i ⁻¹' {a : TameCutSource R hbd | a.1 ≠ none} =
          (univ : Set (cutY R hbd i)) := by
        ext y; simp [hi]
      rw [hpre]; exact isOpen_univ
  exact hO.preimage (continuous_subtypeVal (p := fun a : TameCutSource R hbd => a ∈ TameBsrcSet R hbd))

lemma isOpen_tameSide_true (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsOpen {a : TameBsrc R hbd | tameSide R hbd a.val.1 a.val.2 = true} :=
  (isOpen_discrete ({true} : Set Bool)).preimage (continuous_tameSide_subtype R hbd)

lemma isOpen_tameSide_false (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsOpen {a : TameBsrc R hbd | tameSide R hbd a.val.1 a.val.2 = false} :=
  (isOpen_discrete ({false} : Set Bool)).preimage (continuous_tameSide_subtype R hbd)

lemma tameThetaSrcGen_continuousAt_of_glueQ_eq_p (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hv0 : v0 = tameBaseEdgeUp R D) (hv1 : v1 = tameBaseEdgeDown R D)
    (a : TameBsrc R hbd) (hzp : tameGlueQ R hbd a.val = p) :
    ContinuousAt (tameThetaSrcGen R hbd D v0 v1) a := by
  have hbase : a.val.1 = some none := tameBaseIndex_of_glueQ_eq_p R hbd a hzp
  have hne : a.val.1 ≠ none := by rw [hbase]; simp
  have hyzero : tameBaseY R hbd a.val = 0 := tameBaseY_eq_zero_of_glueQ_eq_p R hbd a hzp
  have hycont : ContinuousAt (fun x : TameBsrc R hbd => tameBaseY R hbd x.val) a :=
    (continuous_tameBaseY_subtype R hbd).continuousAt
  have h1 : ∀ᶠ x in 𝓝 a, x.val.1 ≠ none :=
    (isOpen_tameIndex_ne_none R hbd).mem_nhds hne
  by_cases hs : tameSide R hbd a.val.1 a.val.2 = true
  · have h2 : ∀ᶠ x in 𝓝 a, tameSide R hbd x.val.1 x.val.2 = true :=
      (isOpen_tameSide_true R hbd).mem_nhds hs
    have h3 : ∀ᶠ x in 𝓝 a, tameBaseY R hbd x.val < tameBaseEdgeEps R :=
      (isOpen_lt (continuous_tameBaseY_subtype R hbd) continuous_const).mem_nhds (by
        change tameBaseY R hbd a.val < tameBaseEdgeEps R
        rw [hyzero]
        exact tameBaseEdgeEps_pos R)
    have hEq : (fun x : TameBsrc R hbd => tameThetaSrcGen R hbd D v0 v1 x) =ᶠ[𝓝 a]
        (fun x : TameBsrc R hbd => tameEdgeUpProfile R D (tameBaseY R hbd x.val)) := by
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      exact tameThetaSrcGen_eq_upProfile_of_side R hbd D v0 v1 x hx1 hx2
        (tameBaseY_nonneg_of_side_true R hbd x hx1 hx2) hx3 hv0
    have hprof : ContinuousAt (tameEdgeUpProfile R D)
        ((fun x : TameBsrc R hbd => tameBaseY R hbd x.val) a) := by
      simp only [hyzero]
      exact continuousAt_tameEdgeUpProfile_zero R D
    have hcomp : ContinuousAt
        (fun x : TameBsrc R hbd => tameEdgeUpProfile R D (tameBaseY R hbd x.val)) a :=
      hprof.comp (f := fun x : TameBsrc R hbd => tameBaseY R hbd x.val) hycont
    exact hcomp.congr hEq.symm
  · have hsf : tameSide R hbd a.val.1 a.val.2 = false := by
      cases h : tameSide R hbd a.val.1 a.val.2 with
      | false => rfl
      | true => exact absurd h hs
    have h2 : ∀ᶠ x in 𝓝 a, tameSide R hbd x.val.1 x.val.2 = false :=
      (isOpen_tameSide_false R hbd).mem_nhds hsf
    have h3 : ∀ᶠ x in 𝓝 a, -tameBaseEdgeEps R < tameBaseY R hbd x.val :=
      (isOpen_lt continuous_const (continuous_tameBaseY_subtype R hbd)).mem_nhds (by
        change -tameBaseEdgeEps R < tameBaseY R hbd a.val
        rw [hyzero]
        simpa using tameBaseEdgeEps_pos R)
    have hEq : (fun x : TameBsrc R hbd => tameThetaSrcGen R hbd D v0 v1 x) =ᶠ[𝓝 a]
        (fun x : TameBsrc R hbd => tameEdgeDownProfile R D (-tameBaseY R hbd x.val)) := by
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      exact tameThetaSrcGen_eq_downProfile_of_side R hbd D v0 v1 x hx1 hx2
        (tameBaseY_nonpos_of_side_false R hbd x hx1 hx2) hx3 hv1
    have hprof : ContinuousAt (tameEdgeDownProfile R D)
        ((fun x : TameBsrc R hbd => -tameBaseY R hbd x.val) a) := by
      simp only [hyzero, neg_zero]
      exact continuousAt_tameEdgeDownProfile_zero R D
    have hneg : ContinuousAt (fun x : TameBsrc R hbd => -tameBaseY R hbd x.val) a :=
      ContinuousAt.neg hycont
    have hcomp : ContinuousAt
        (fun x : TameBsrc R hbd => tameEdgeDownProfile R D (-tameBaseY R hbd x.val)) a :=
      hprof.comp (f := fun x : TameBsrc R hbd => -tameBaseY R hbd x.val) hneg
    exact hcomp.congr hEq.symm

/-- **Continuity of the cut-boundary coordinate for arbitrary bank values matching the base-chart
edge limits.** -/
lemma tameThetaSrcGen_continuous (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (v0 v1 : I)
    (hv0 : v0 = tameBaseEdgeUp R D) (hv1 : v1 = tameBaseEdgeDown R D) :
    Continuous (tameThetaSrcGen R hbd D v0 v1) := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases hzbd : tameGlueQ R hbd a.val ∈ bd
  · by_cases hzp : tameGlueQ R hbd a.val = p
    · exact tameThetaSrcGen_continuousAt_of_glueQ_eq_p R hbd D v0 v1 hv0 hv1 a hzp
    · exact tameThetaSrcGen_continuousAt_of_mem_bd_of_ne R hbd D v0 v1 a hzbd hzp
  · exact tameThetaSrcGen_continuousAt_of_not_mem_bd R hbd D v0 v1 a hzbd

/-- The cut-boundary coordinate with the bank values prescribed by the base-chart edge limits. -/
noncomputable def tameThetaSrcLim (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) : TameBsrc R hbd → I :=
  tameThetaSrcGen R hbd D (tameBaseEdgeUp R D) (tameBaseEdgeDown R D)

lemma continuous_tameThetaSrcLim (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) : Continuous (tameThetaSrcLim R hbd D) :=
  tameThetaSrcGen_continuous R hbd D (tameBaseEdgeUp R D) (tameBaseEdgeDown R D) rfl rfl

noncomputable def tameBoundaryCoordinateDataLim (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val) :
    BoundaryCoordinateData (tameCutGluing R hbd) I where
  boundary := bd
  gamma := D.gamma
  theta := tameThetaGen R hbd D (tameBaseEdgeUp R D) (tameBaseEdgeDown R D) hbank
    (continuous_tameThetaSrcLim R hbd D)
  image_boundary := tameTheta_image_boundary R hbd
  compatible_boundary := fun b hb =>
    tameGammaThetaGen_of_mem_bd R hbd D (tameBaseEdgeUp R D) (tameBaseEdgeDown R D) hbank
      (continuous_tameThetaSrcLim R hbd D) (tameGamma_baseEdgeUp_eq R D)
      (tameGamma_baseEdgeDown_eq R D) b hb
  factorsThrough_q := tameThetaGen_factorsThrough_q R hbd D (tameBaseEdgeUp R D)
    (tameBaseEdgeDown R D) hbank (continuous_tameThetaSrcLim R hbd D)
    (tameGamma_baseEdgeUp_eq R D) (tameGamma_baseEdgeDown_eq R D)

noncomputable def tameCutOpenDataLim (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val) :
    CutOpenData Z (TameCutSpace R hbd) I :=
  (tameCutGluing R hbd).toCutOpenData (tameBoundaryCoordinateDataLim R hbd D hbank)

/-- **A cut presentation from a tame boundary ray with the base-continuity hypothesis removed.**
The remaining inputs are the bank-side coherence across the overlap homeomorphisms and normality
of the constructed cut space. -/
theorem exists_cutPresentation_of_tameBoundaryRay_of_bank (R : TameBoundaryRay Z bd p)
    (hbd : IsClosed bd) (D : BoundaryLoopSection Z bd p)
    (hbank : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          tameSide R hbd j (tameOverlapHomeo R hbd i j y).val = tameSide R hbd i y.val)
    [NormalSpace (TameCutSpace R hbd)] :
    Nonempty (CutPresentation Z bd) :=
  ⟨{ Y := TameCutSpace R hbd
     topology := inferInstance
     normal := inferInstance
     tietze := inferInstance
     cut := tameCutOpenDataLim R hbd D hbank
     boundary_eq := rfl }⟩
/-!
## Remaining input: a global bank labelling

`exists_cutPresentation_of_tameBoundaryRay_of_bank` still assumes `hbank`.  This hypothesis is
not a consequence of `TameBoundaryRay`: for each `t`, `interiorSliceChart R t` is an arbitrary
witness of `R.ray.interior_flat t` chosen by `Classical.choose`, and the slice-chart property is
invariant under reflecting the second coordinate.  Thus a chart can be reflected relative to the
base chart, in which case the local `tameSide` labels are swapped on the overlap, while the
overlap homeomorphism maps the two banks according to the actual transition.

A sufficient (and essentially equivalent) replacement is a global bank label on the source of
the cut boundary over the ray: a function `σ` assigning to every local bank point over the ray a
`Bool`, which is locally constant on every chart piece, agrees with `tameSide` on the base chart
near `p`, and is constant on the gluing relation.  With such a `σ`, replacing `tameSide` by `σ`
in `tameThetaSrcGen` makes the descent automatic.  Existence of `σ` is the orientation/global
side input for the ray; it is not needed for the construction of `tameCutGluing` itself.  The
base-chart edge limits and the continuity argument in this file are independent of `σ`.
-/

end TameThetaSrcGen
end
end TauCeti
