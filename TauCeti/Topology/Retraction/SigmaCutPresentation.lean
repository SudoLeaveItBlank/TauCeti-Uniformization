/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.Topology.Retraction.CutFinalize
public import TauCeti.Topology.Retraction.GlobalBankLabel

/-!
# Cut presentations from a global bank label

`CutFinalize` constructs the cut-boundary coordinate with prescribed bank values using the local
bank side `tameSide`.  The descent of that coordinate through the gluing relation requires the
local sides to be compatible across overlaps, which is not a consequence of `TameBoundaryRay`.

This file replaces `tameSide` by a global bank label `sig : (i : CutIndex) → cutY R hbd i → Bool`
with three properties: local constancy along the ray, agreement with `tameSide` on the base chart
near the basepoint, and invariance under the overlap homeomorphisms.  These are exactly the
properties produced by `TauCeti.exists_global_bank_label_of_solvable`.  The base-chart edge limits
and the continuity argument are reused from `CutFinalize`; no bank-coherence hypothesis appears.
The final corollaries consume the global bank-label theorems of `GlobalBankLabel` directly, so
`Solvable R hbd 1` (or `BankFlipLocal` and `BankFlipCocycle`) yields a cut presentation.
-/

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type} [TopologicalSpace Z] {bd : Set Z} {p : Z}

section TameThetaSrcGenSig

variable [T2Space Z] [WeaklyLocallyCompactSpace Z]

/-! ### The cut-boundary coordinate with bank choices from a global label -/

/-- The candidate cut-boundary coordinate on the source of the cut boundary, with bank choices
given by a global bank label `sig`.  On the original boundary away from the basepoint it is the
boundary section, and on the ray (including the basepoint) it is the prescribed bank value. -/
noncomputable def tameThetaSrcGenSig (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p)
    (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I) (a : TameBsrc R hbd) : I := by
  classical
  let z : Z := tameGlueQ R hbd a.val
  by_cases hzbd : z ∈ bd
  · by_cases hzp : z = p
    · exact if sig a.val.1 a.val.2 then v0 else v1
    · exact D.theta ⟨⟨z, hzbd⟩, by intro h; exact hzp (congrArg Subtype.val h)⟩
  · exact if sig a.val.1 a.val.2 then v0 else v1

lemma tameThetaSrcGenSig_eq_of_not_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (a : TameBsrc R hbd) (hz : tameGlueQ R hbd a.val ∉ bd) :
    tameThetaSrcGenSig R hbd D sig v0 v1 a =
      if sig a.val.1 a.val.2 then v0 else v1 := by
  unfold tameThetaSrcGenSig
  rw [dite_eq_right hz]

lemma tameThetaSrcGenSig_eq_of_mem_bd_of_ne (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (a : TameBsrc R hbd) (hzbd : tameGlueQ R hbd a.val ∈ bd)
    (hzp : tameGlueQ R hbd a.val ≠ p) :
    tameThetaSrcGenSig R hbd D sig v0 v1 a =
      D.theta ⟨⟨tameGlueQ R hbd a.val, hzbd⟩,
        by intro h; exact hzp (congrArg Subtype.val h)⟩ := by
  unfold tameThetaSrcGenSig
  rw [dite_eq_left hzbd, dite_eq_right hzp]

lemma tameThetaSrcGenSig_eq_of_eq_p (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (a : TameBsrc R hbd) (hzp : tameGlueQ R hbd a.val = p) :
    tameThetaSrcGenSig R hbd D sig v0 v1 a =
      if sig a.val.1 a.val.2 then v0 else v1 := by
  unfold tameThetaSrcGenSig
  have hzbd : tameGlueQ R hbd a.val ∈ bd := by rw [hzp]; exact D.hp
  rw [dite_eq_left hzbd, dite_eq_left hzp]

lemma tameThetaSrcGenSig_eq_of_glueQ_eq (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    {a b : TameBsrc R hbd}
    (hz : tameGlueQ R hbd a.val = tameGlueQ R hbd b.val)
    (hside : tameGlueQ R hbd a.val ∈ range R.ray.rho →
      (if sig a.val.1 a.val.2 then v0 else v1) =
        (if sig b.val.1 b.val.2 then v0 else v1)) :
    tameThetaSrcGenSig R hbd D sig v0 v1 a = tameThetaSrcGenSig R hbd D sig v0 v1 b := by
  classical
  by_cases hzbd : tameGlueQ R hbd a.val ∈ bd
  · by_cases hzp : tameGlueQ R hbd a.val = p
    · have hzp' : tameGlueQ R hbd b.val = p := by rw [← hz]; exact hzp
      rw [tameThetaSrcGenSig_eq_of_eq_p R hbd D sig v0 v1 a hzp,
        tameThetaSrcGenSig_eq_of_eq_p R hbd D sig v0 v1 b hzp']
      exact hside (by rw [hzp]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩)
    · have hzbd' : tameGlueQ R hbd b.val ∈ bd := by rw [← hz]; exact hzbd
      have hzp' : tameGlueQ R hbd b.val ≠ p := by
        intro h; apply hzp; rw [hz]; exact h
      rw [tameThetaSrcGenSig_eq_of_mem_bd_of_ne R hbd D sig v0 v1 a hzbd hzp,
        tameThetaSrcGenSig_eq_of_mem_bd_of_ne R hbd D sig v0 v1 b hzbd' hzp']
      simp only [hz]
  · have hray : tameGlueQ R hbd a.val ∈ range R.ray.rho := by
      rcases tameBsrc_glueQ_mem R hbd a with hr | hb
      · exact hr
      · exact absurd hb hzbd
    have hzbd' : tameGlueQ R hbd b.val ∉ bd := by
      intro h; apply hzbd; rw [hz]; exact h
    rw [tameThetaSrcGenSig_eq_of_not_mem_bd R hbd D sig v0 v1 a hzbd,
      tameThetaSrcGenSig_eq_of_not_mem_bd R hbd D sig v0 v1 b hzbd']
    exact hside hray

/-! ### Descent through the gluing relation -/

lemma tameThetaSrcGenSig_rel (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val)
    {a b : TameBsrc R hbd} (hrel : tameGlueRel R hbd a.val b.val) :
    tameThetaSrcGenSig R hbd D sig v0 v1 a = tameThetaSrcGenSig R hbd D sig v0 v1 b := by
  rcases hrel with ⟨i, j, y, haeq, hbeq⟩
  have hq : tameGlueQ R hbd a.val = tameGlueQ R hbd b.val := by
    rw [haeq, hbeq]
    simpa [tameGlueQ] using (tameOverlapHomeo_q_comm R hbd i j y).symm
  apply tameThetaSrcGenSig_eq_of_glueQ_eq R hbd D sig v0 v1
  · exact hq
  · intro hray
    have hray' : ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho := by
      rw [tameGlueQ, haeq] at hray
      simpa using hray
    have hside := hov i j y hray'
    rw [haeq, hbeq]
    simp only [hside]

lemma tameThetaSrcGenSig_eq_of_eqvGen (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val)
    {a0 b0 : TameCutSource R hbd}
    (h : Relation.EqvGen (tameGlueRel R hbd) a0 b0) :
    ∀ (ha : a0 ∈ TameBsrcSet R hbd) (hb : b0 ∈ TameBsrcSet R hbd),
      tameThetaSrcGenSig R hbd D sig v0 v1 ⟨a0, ha⟩ =
        tameThetaSrcGenSig R hbd D sig v0 v1 ⟨b0, hb⟩ := by
  induction h with
  | rel a b hrel =>
      intro ha hb
      exact tameThetaSrcGenSig_rel R hbd D sig v0 v1 hov hrel
  | refl a => intro _ha _hb; rfl
  | symm a b _h ih =>
      intro ha hb
      exact (ih hb ha).symm
  | trans a b c h₁ _h₂ ih₁ ih₂ =>
      intro ha hc
      have hb : b ∈ TameBsrcSet R hbd := (tameBsrc_eqvGen_iff R hbd h₁).mp ha
      exact (ih₁ ha hb).trans (ih₂ hb hc)

lemma tameThetaSrcGenSig_factorsThrough (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val) :
    Function.FactorsThrough (tameThetaSrcGenSig R hbd D sig v0 v1) (tameBsrcToB R hbd) := by
  intro a b hq
  have hval : tameCutMk R hbd a.val = tameCutMk R hbd b.val := congrArg Subtype.val hq
  have hEqv : Relation.EqvGen (tameGlueRel R hbd) a.val b.val := Quotient.exact hval
  exact tameThetaSrcGenSig_eq_of_eqvGen R hbd D sig v0 v1 hov hEqv a.property b.property

/-- The descended cut-boundary coordinate with bank choices from a global bank label. -/
@[expose] noncomputable def tameThetaGenSig (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val)
    (hcont : Continuous (tameThetaSrcGenSig R hbd D sig v0 v1)) :
    C((tameCutGluing R hbd).B, I) :=
  (isQuotientMap_tameBsrcToBMap R hbd).lift
    ⟨tameThetaSrcGenSig R hbd D sig v0 v1, hcont⟩
    (tameThetaSrcGenSig_factorsThrough R hbd D sig v0 v1 hov)

lemma tameThetaGenSig_comp (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val)
    (hcont : Continuous (tameThetaSrcGenSig R hbd D sig v0 v1)) :
    (tameThetaGenSig R hbd D sig v0 v1 hov hcont).comp (tameBsrcToBMap R hbd) =
      ⟨tameThetaSrcGenSig R hbd D sig v0 v1, hcont⟩ := by
  unfold tameThetaGenSig
  exact (isQuotientMap_tameBsrcToBMap R hbd).lift_comp _ _

lemma tameThetaGenSig_apply (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val)
    (hcont : Continuous (tameThetaSrcGenSig R hbd D sig v0 v1)) (a : TameBsrc R hbd) :
    tameThetaGenSig R hbd D sig v0 v1 hov hcont (tameBsrcToBMap R hbd a) =
      tameThetaSrcGenSig R hbd D sig v0 v1 a := by
  have h := congrArg (fun f : C(TameBsrc R hbd, I) => f a)
    (tameThetaGenSig_comp R hbd D sig v0 v1 hov hcont)
  simpa using h

lemma tameGammaThetaSrcGenSig_of_mem_bd_of_ne (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (a : TameBsrc R hbd) (hzbd : tameGlueQ R hbd a.val ∈ bd)
    (hzp : tameGlueQ R hbd a.val ≠ p) :
    (D.gamma (tameThetaSrcGenSig R hbd D sig v0 v1 a) : Z) = tameGlueQ R hbd a.val := by
  rw [tameThetaSrcGenSig_eq_of_mem_bd_of_ne R hbd D sig v0 v1 a hzbd hzp]
  exact congrArg Subtype.val (D.theta_spec _)

lemma tameGammaThetaSrcGenSig_of_mem_range_ray (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (a : TameBsrc R hbd)
    (hray : tameGlueQ R hbd a.val ∈ range R.ray.rho)
    (gv0 : (D.gamma v0 : Z) = p) (gv1 : (D.gamma v1 : Z) = p) :
    (D.gamma (tameThetaSrcGenSig R hbd D sig v0 v1 a) : Z) = p := by
  by_cases hzbd : tameGlueQ R hbd a.val ∈ bd
  · have hzp : tameGlueQ R hbd a.val = p := by
      rcases hray with ⟨t, ht⟩
      rw [← ht] at hzbd
      by_cases ht0 : (t : ℝ) = 0
      · have htI : t = (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) := Subtype.ext ht0
        rw [htI, R.ray.rho_zero] at ht
        exact ht.symm
      · exact absurd hzbd (R.boundary t ht0)
    rw [tameThetaSrcGenSig_eq_of_eq_p R hbd D sig v0 v1 a hzp]
    by_cases hs : sig a.val.1 a.val.2
    · simp [hs, gv0]
    · simp [hs, gv1]
  · rw [tameThetaSrcGenSig_eq_of_not_mem_bd R hbd D sig v0 v1 a hzbd]
    by_cases hs : sig a.val.1 a.val.2
    · simp [hs, gv0]
    · simp [hs, gv1]

lemma tameGammaThetaSrcGenSig_of_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (a : TameBsrc R hbd)
    (hzbd : tameGlueQ R hbd a.val ∈ bd)
    (gv0 : (D.gamma v0 : Z) = p) (gv1 : (D.gamma v1 : Z) = p) :
    (D.gamma (tameThetaSrcGenSig R hbd D sig v0 v1 a) : Z) = tameGlueQ R hbd a.val := by
  by_cases hzp : tameGlueQ R hbd a.val = p
  · rw [tameThetaSrcGenSig_eq_of_eq_p R hbd D sig v0 v1 a hzp]
    by_cases hs : sig a.val.1 a.val.2
    · simp [hs, gv0, hzp]
    · simp [hs, gv1, hzp]
  · exact tameGammaThetaSrcGenSig_of_mem_bd_of_ne R hbd D sig v0 v1 a hzbd hzp

lemma tameGammaThetaGenSig_of_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val)
    (hcont : Continuous (tameThetaSrcGenSig R hbd D sig v0 v1))
    (gv0 : (D.gamma v0 : Z) = p) (gv1 : (D.gamma v1 : Z) = p)
    (b : (tameCutGluing R hbd).B)
    (hb : (tameCutGluing R hbd).q b ∈ bd) :
    (D.gamma (tameThetaGenSig R hbd D sig v0 v1 hov hcont b) : Z) =
      (tameCutGluing R hbd).q b := by
  obtain ⟨a, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b
  rw [tameThetaGenSig_apply R hbd D sig v0 v1 hov hcont a]
  change (D.gamma (tameThetaSrcGenSig R hbd D sig v0 v1 a) : Z) = tameGlueQ R hbd a.val
  exact tameGammaThetaSrcGenSig_of_mem_bd R hbd D sig v0 v1 a hb gv0 gv1

lemma tameThetaGenSig_factorsThrough_q (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val)
    (hcont : Continuous (tameThetaSrcGenSig R hbd D sig v0 v1))
    (gv0 : (D.gamma v0 : Z) = p) (gv1 : (D.gamma v1 : Z) = p) :
    Function.FactorsThrough
      (fun b : (tameCutGluing R hbd).B =>
        D.gamma (tameThetaGenSig R hbd D sig v0 v1 hov hcont b))
      (fun b : (tameCutGluing R hbd).B => (tameCutGluing R hbd).q b) := by
  intro b1 b2 hq
  obtain ⟨a1, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b1
  obtain ⟨a2, rfl⟩ := (isQuotientMap_tameBsrcToBMap R hbd).surjective b2
  dsimp only
  rw [tameThetaGenSig_apply R hbd D sig v0 v1 hov hcont a1,
    tameThetaGenSig_apply R hbd D sig v0 v1 hov hcont a2]
  apply Subtype.ext
  have hz : tameGlueQ R hbd a1.val = tameGlueQ R hbd a2.val := hq
  by_cases hzbd : tameGlueQ R hbd a1.val ∈ bd
  · by_cases hzp : tameGlueQ R hbd a1.val = p
    · have hzp2 : tameGlueQ R hbd a2.val = p := by rw [← hz]; exact hzp
      have hray1 : tameGlueQ R hbd a1.val ∈ range R.ray.rho := by
        rw [hzp]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
      have hray2 : tameGlueQ R hbd a2.val ∈ range R.ray.rho := by
        rw [hzp2]; exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
      rw [tameGammaThetaSrcGenSig_of_mem_range_ray R hbd D sig v0 v1 a1 hray1 gv0 gv1,
        tameGammaThetaSrcGenSig_of_mem_range_ray R hbd D sig v0 v1 a2 hray2 gv0 gv1]
    · have hzbd2 : tameGlueQ R hbd a2.val ∈ bd := by rw [← hz]; exact hzbd
      have hzp2 : tameGlueQ R hbd a2.val ≠ p := by
        intro h; apply hzp; rw [hz]; exact h
      rw [tameGammaThetaSrcGenSig_of_mem_bd_of_ne R hbd D sig v0 v1 a1 hzbd hzp,
        tameGammaThetaSrcGenSig_of_mem_bd_of_ne R hbd D sig v0 v1 a2 hzbd2 hzp2, hz]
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
    rw [tameGammaThetaSrcGenSig_of_mem_range_ray R hbd D sig v0 v1 a1 hray1 gv0 gv1,
      tameGammaThetaSrcGenSig_of_mem_range_ray R hbd D sig v0 v1 a2 hray2 gv0 gv1]

/-! ### Continuity of the cut-boundary coordinate from a global bank label -/

/-- The second base-chart coordinate on a local cut space, extended by zero off the base chart. -/
noncomputable def tameBaseCoordOn (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    (i : CutIndex) → cutY R hbd i → ℝ
  | none => fun _ => 0
  | some none => fun y => (baseLocalCutGluing.q y.val).val.2
  | some (some _) => fun _ => 0

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma continuous_tameBaseCoordOn (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) : Continuous (tameBaseCoordOn R hbd i) := by
  cases i with
  | none => exact continuous_const
  | some j =>
      cases j with
      | none =>
          exact (continuous_snd.comp continuous_subtypeVal).comp
            (baseLocalCutGluing.q.continuous.comp continuous_subtypeVal)
      | some t => exact continuous_const

/-- The base-chart second coordinate on the whole source of the cut boundary. -/
def tameBaseCoord (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (a : TameCutSource R hbd) : ℝ :=
  tameBaseCoordOn R hbd a.1 a.2

omit [T2Space Z] [WeaklyLocallyCompactSpace Z] in
lemma continuous_tameBaseCoord (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (tameBaseCoord R hbd) :=
  continuous_sigma (fun i => continuous_tameBaseCoordOn R hbd i)

lemma continuous_tameBaseCoord_subtype (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Continuous (fun a : TameBsrc R hbd => tameBaseCoord R hbd a.val) :=
  (continuous_tameBaseCoord R hbd).comp continuous_subtypeVal

lemma tameBaseCoord_eq_zero_of_glueQ_eq_p (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (y : cutY R hbd (some none)) (hzp : tameGlueQ R hbd ⟨some none, y⟩ = p) :
    tameBaseCoord R hbd ⟨some none, y⟩ = 0 := by
  have hq : tameGlueQ R hbd ⟨some none, y⟩ =
      (goodBaseChart R).symm (baseLocalCutGluing.q y.val) := rfl
  have hchart : (goodBaseChart R) (tameGlueQ R hbd ⟨some none, y⟩) =
      baseLocalCutGluing.q y.val := by
    rw [hq]
    exact (goodBaseChart R).right_inv y.property
  have hp : (goodBaseChart R) (tameGlueQ R hbd ⟨some none, y⟩) =
      (⟨(0, 0), by simp⟩ : HalfPlaneModel) := by
    rw [hzp, tameBaseChart_p_zero R]
  rw [hp] at hchart
  have h := congrArg (fun q : HalfPlaneModel => q.val.2) hchart
  simpa [tameBaseCoord, tameBaseCoordOn] using h.symm

lemma isOpen_tameIndex_eq_some_none (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    IsOpen {x : TameBsrc R hbd | x.val.1 = some none} := by
  have hO : IsOpen {a : TameCutSource R hbd | a.1 = some none} := by
    rw [isOpen_sigma_iff]
    intro i
    by_cases hi : i = some none
    · subst hi
      have hpre : Sigma.mk (some none) ⁻¹' {a : TameCutSource R hbd | a.1 = some none} =
          (univ : Set (cutY R hbd (some none))) := by
        ext y; simp
      rw [hpre]; exact isOpen_univ
    · have hpre : Sigma.mk i ⁻¹' {a : TameCutSource R hbd | a.1 = some none} =
          (∅ : Set (cutY R hbd i)) := by
        ext y; simp [hi]
      rw [hpre]; exact isOpen_empty
  exact hO.preimage (continuous_subtypeVal (p := fun a : TameCutSource R hbd => a ∈ TameBsrcSet R hbd))

lemma tameGlueQ_not_mem_range_ray_of_mem_bd_of_ne (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {a : TameBsrc R hbd} (hzbd : tameGlueQ R hbd a.val ∈ bd)
    (hzp : tameGlueQ R hbd a.val ≠ p) :
    tameGlueQ R hbd a.val ∉ range R.ray.rho := by
  intro hmem
  rcases hmem with ⟨t, ht⟩
  have hzbd' : R.ray.rho t ∈ bd := ht ▸ hzbd
  by_cases ht0 : (t : ℝ) = 0
  · have htI : t = (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) := Subtype.ext ht0
    rw [htI, R.ray.rho_zero] at ht
    exact hzp ht.symm
  · exact R.boundary t ht0 hzbd'

lemma tameThetaSrcGenSig_continuousAt_of_not_mem_bd (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hloc : ∀ (i : CutIndex) (y : cutY R hbd i),
      ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
    (a : TameBsrc R hbd) (hz : tameGlueQ R hbd a.val ∉ bd) :
    ContinuousAt (tameThetaSrcGenSig R hbd D sig v0 v1) a := by
  obtain ⟨⟨i, y⟩, hB⟩ := a
  have hq : ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho := by
    rcases tameBsrc_glueQ_mem R hbd (⟨⟨i, y⟩, hB⟩ : TameBsrc R hbd) with hr | hb
    · exact hr
    · exact absurd hb hz
  rcases hloc i y hq with ⟨U, hU, hlocU⟩
  obtain ⟨U0, hU0sub, hU0open, hyU0⟩ := mem_nhds_iff.mp hU
  let V : Set (TameCutSource R hbd) := Sigma.mk i '' U0
  have hV : IsOpen V := by
    rw [isOpen_sigma_iff]
    intro k
    by_cases hk : k = i
    · rw [hk]
      have hpre : Sigma.mk i ⁻¹' (Sigma.mk i '' U0) = U0 := by
        ext y'; simp
      rw [hpre]; exact hU0open
    · have hpre : Sigma.mk k ⁻¹' (Sigma.mk i '' U0) = ∅ := by
        ext y'
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x _ hx
        exact hk (congrArg Sigma.fst hx).symm
      rw [hpre]; exact isOpen_empty
  let W : Set (TameBsrc R hbd) :=
    {x | x.val ∈ V ∧ tameGlueQ R hbd x.val ∉ bd}
  have hW : IsOpen W := by
    have hV' : IsOpen (V ∩ {s : TameCutSource R hbd | tameGlueQ R hbd s ∉ bd}) :=
      hV.inter (hbd.isOpen_compl.preimage (continuous_tameGlueQ R hbd))
    exact hV'.preimage continuous_subtypeVal
  have haW : (⟨⟨i, y⟩, hB⟩ : TameBsrc R hbd) ∈ W := by
    refine ⟨?_, hz⟩
    exact ⟨y, hyU0, rfl⟩
  have hconst : ∀ x ∈ W, tameThetaSrcGenSig R hbd D sig v0 v1 x =
      tameThetaSrcGenSig R hbd D sig v0 v1 (⟨⟨i, y⟩, hB⟩ : TameBsrc R hbd) := by
    intro x hx
    obtain ⟨⟨k, z⟩, hBx⟩ := x
    obtain ⟨hxV, hxbd⟩ := hx
    rcases hxV with ⟨y', hy'U0, hkz⟩
    cases hkz
    have hxq' : ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho := by
      have hmem : tameGlueQ R hbd (⟨⟨i, y'⟩, hBx⟩ : TameBsrc R hbd).val ∈ range R.ray.rho := by
        rcases tameBsrc_glueQ_mem R hbd (⟨⟨i, y'⟩, hBx⟩ : TameBsrc R hbd) with hr | hb
        · exact hr
        · exact absurd hb hxbd
      simpa [tameGlueQ] using hmem
    have hsig : sig i y' = sig i y := hlocU y' (hU0sub hy'U0) hxq'
    rw [tameThetaSrcGenSig_eq_of_not_mem_bd R hbd D sig v0 v1 (⟨⟨i, y'⟩, hBx⟩ : TameBsrc R hbd) hxbd,
      tameThetaSrcGenSig_eq_of_not_mem_bd R hbd D sig v0 v1 (⟨⟨i, y⟩, hB⟩ : TameBsrc R hbd) hz]
    rw [hsig]
  have hev : Filter.EventuallyEq (𝓝 (⟨⟨i, y⟩, hB⟩ : TameBsrc R hbd))
      (fun _ : TameBsrc R hbd =>
        tameThetaSrcGenSig R hbd D sig v0 v1 (⟨⟨i, y⟩, hB⟩ : TameBsrc R hbd))
      (tameThetaSrcGenSig R hbd D sig v0 v1) := by
    filter_upwards [hW.mem_nhds haW] with x hx
    exact (hconst x hx).symm
  exact continuousAt_const.congr hev

lemma tameThetaSrcGen_eventuallyEq_tameThetaSrcGenSig_of_mem_bd_of_ne
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (a : TameBsrc R hbd) (hzbd : tameGlueQ R hbd a.val ∈ bd)
    (hzp : tameGlueQ R hbd a.val ≠ p) :
    tameThetaSrcGen R hbd D v0 v1 =ᶠ[𝓝 a] tameThetaSrcGenSig R hbd D sig v0 v1 := by
  have hnotray := tameGlueQ_not_mem_range_ray_of_mem_bd_of_ne R hbd hzbd hzp
  let O : Set Z := (range R.ray.rho)ᶜ ∩ {p}ᶜ
  have hO : IsOpen O := (isClosed_range_ray R).isOpen_compl.inter isOpen_compl_singleton
  have haO : tameGlueQ R hbd a.val ∈ O := ⟨hnotray, hzp⟩
  have hU : IsOpen {x : TameBsrc R hbd | tameGlueQ R hbd x.val ∈ O} :=
    hO.preimage (continuous_tameGlueQ_subtype R hbd)
  have haU : a ∈ {x : TameBsrc R hbd | tameGlueQ R hbd x.val ∈ O} := haO
  filter_upwards [hU.mem_nhds haU] with x hx
  have hxbd : tameGlueQ R hbd x.val ∈ bd := by
    rcases tameBsrc_glueQ_mem R hbd x with hr | hb
    · exact absurd hr hx.1
    · exact hb
  have hxp : tameGlueQ R hbd x.val ≠ p := hx.2
  rw [tameThetaSrcGen_eq_of_mem_bd_of_ne R hbd D v0 v1 x hxbd hxp,
    tameThetaSrcGenSig_eq_of_mem_bd_of_ne R hbd D sig v0 v1 x hxbd hxp]

lemma tameThetaSrcGen_eventuallyEq_tameThetaSrcGenSig_of_eq_p
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hbase : ∀ y : cutY R hbd (some none),
      ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
      |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
        sig (some none) y = tameSide R hbd (some none) y)
    (a : TameBsrc R hbd) (hzp : tameGlueQ R hbd a.val = p) :
    tameThetaSrcGen R hbd D v0 v1 =ᶠ[𝓝 a] tameThetaSrcGenSig R hbd D sig v0 v1 := by
  have hbaseIdx : a.val.1 = some none := tameBaseIndex_of_glueQ_eq_p R hbd a hzp
  let S : Set (TameBsrc R hbd) :=
    {x | x.val.1 = some none ∧ |tameBaseCoord R hbd x.val| < tameBaseEdgeEps R}
  have hcompOpen : IsOpen {x : TameBsrc R hbd | x.val.1 = some none} :=
    isOpen_tameIndex_eq_some_none R hbd
  have hcoordOpen : IsOpen {x : TameBsrc R hbd | |tameBaseCoord R hbd x.val| < tameBaseEdgeEps R} :=
    isOpen_lt (continuous_abs.comp (continuous_tameBaseCoord_subtype R hbd)) continuous_const
  have hS : IsOpen S := hcompOpen.inter hcoordOpen
  have haS : a ∈ S := by
    refine ⟨hbaseIdx, ?_⟩
    have hcoord0 : tameBaseCoord R hbd a.val = 0 := by
      obtain ⟨⟨i, y⟩, hB⟩ := a
      simp only at hbaseIdx hzp
      cases i with
      | none => exact absurd hbaseIdx (by simp)
      | some j =>
        cases j with
        | none => exact tameBaseCoord_eq_zero_of_glueQ_eq_p R hbd y hzp
        | some t => exact absurd hbaseIdx (by simp)
    rw [hcoord0]
    simpa using tameBaseEdgeEps_pos R
  filter_upwards [hS.mem_nhds haS] with x hx
  obtain ⟨⟨i, y⟩, hB⟩ := x
  obtain ⟨hi, hε⟩ := hx
  cases i with
  | none => exact absurd hi (by simp)
  | some j =>
    cases j with
    | none =>
      have hε' : |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R := by
        simpa [tameBaseCoord, tameBaseCoordOn] using hε
      let x' : TameBsrc R hbd := ⟨⟨some none, y⟩, hB⟩
      change tameThetaSrcGen R hbd D v0 v1 x' = tameThetaSrcGenSig R hbd D sig v0 v1 x'
      by_cases hzbd : tameGlueQ R hbd x'.val ∈ bd
      · by_cases hzpeq : tameGlueQ R hbd x'.val = p
        · have hqray : ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho := by
            have hqeq : ((tameLocalCutGluing R hbd (some none)).q y : Z) = p := hzpeq
            rw [hqeq]
            exact ⟨⟨0, ⟨le_rfl, zero_lt_one⟩⟩, R.ray.rho_zero⟩
          have hs : sig (some none) y = tameSide R hbd (some none) y := hbase y hqray hε'
          rw [tameThetaSrcGen_eq_of_eq_p R hbd D v0 v1 x' hzpeq,
            tameThetaSrcGenSig_eq_of_eq_p R hbd D sig v0 v1 x' hzpeq]
          simp only [x']
          rw [hs]
        · rw [tameThetaSrcGen_eq_of_mem_bd_of_ne R hbd D v0 v1 x' hzbd hzpeq,
            tameThetaSrcGenSig_eq_of_mem_bd_of_ne R hbd D sig v0 v1 x' hzbd hzpeq]
      · have hqray : ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho := by
          have hmem : tameGlueQ R hbd x'.val ∈ range R.ray.rho := by
            rcases tameBsrc_glueQ_mem R hbd x' with hr | hb
            · exact hr
            · exact absurd hb hzbd
          simpa [x', tameGlueQ] using hmem
        have hs : sig (some none) y = tameSide R hbd (some none) y := hbase y hqray hε'
        rw [tameThetaSrcGen_eq_of_not_mem_bd R hbd D v0 v1 x' hzbd,
          tameThetaSrcGenSig_eq_of_not_mem_bd R hbd D sig v0 v1 x' hzbd]
        simp only [x']
        rw [hs]
    | some t => exact absurd hi (by simp)

/-- **Continuity of the cut-boundary coordinate from a global bank label.**  The local constancy
along the ray and the agreement with the base-chart bank side near the basepoint are exactly the
first two properties of a global bank label. -/
lemma tameThetaSrcGenSig_continuous (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) (v0 v1 : I)
    (hloc : ∀ (i : CutIndex) (y : cutY R hbd i),
      ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
    (hbase : ∀ y : cutY R hbd (some none),
      ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
      |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
        sig (some none) y = tameSide R hbd (some none) y)
    (hv0 : v0 = tameBaseEdgeUp R D) (hv1 : v1 = tameBaseEdgeDown R D) :
    Continuous (tameThetaSrcGenSig R hbd D sig v0 v1) := by
  have hold : Continuous (tameThetaSrcGen R hbd D v0 v1) :=
    tameThetaSrcGen_continuous R hbd D v0 v1 hv0 hv1
  rw [continuous_iff_continuousAt]
  intro a
  by_cases hzbd : tameGlueQ R hbd a.val ∈ bd
  · by_cases hzp : tameGlueQ R hbd a.val = p
    · exact hold.continuousAt.congr
        (tameThetaSrcGen_eventuallyEq_tameThetaSrcGenSig_of_eq_p R hbd D sig v0 v1 hbase a hzp)
    · exact hold.continuousAt.congr
        (tameThetaSrcGen_eventuallyEq_tameThetaSrcGenSig_of_mem_bd_of_ne R hbd D sig v0 v1 a hzbd hzp)
  · exact tameThetaSrcGenSig_continuousAt_of_not_mem_bd R hbd D sig v0 v1 hloc a hzbd

/-! ### Assembling the boundary-coordinate and cut-open data -/

/-- The cut-boundary coordinate with the bank values prescribed by the base-chart edge limits,
using the global bank label `sig`. -/
noncomputable def tameThetaSrcLimSig (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool) :
    TameBsrc R hbd → I :=
  tameThetaSrcGenSig R hbd D sig (tameBaseEdgeUp R D) (tameBaseEdgeDown R D)

lemma continuous_tameThetaSrcLimSig (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool)
    (hloc : ∀ (i : CutIndex) (y : cutY R hbd i),
      ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
    (hbase : ∀ y : cutY R hbd (some none),
      ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
      |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
        sig (some none) y = tameSide R hbd (some none) y) :
    Continuous (tameThetaSrcLimSig R hbd D sig) :=
  tameThetaSrcGenSig_continuous R hbd D sig (tameBaseEdgeUp R D) (tameBaseEdgeDown R D)
    hloc hbase rfl rfl

noncomputable def tameBoundaryCoordinateDataLimSig (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool)
    (hloc : ∀ (i : CutIndex) (y : cutY R hbd i),
      ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
    (hbase : ∀ y : cutY R hbd (some none),
      ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
      |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
        sig (some none) y = tameSide R hbd (some none) y)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val) :
    BoundaryCoordinateData (tameCutGluing R hbd) I where
  boundary := bd
  gamma := D.gamma
  theta := tameThetaGenSig R hbd D sig (tameBaseEdgeUp R D) (tameBaseEdgeDown R D) hov
    (continuous_tameThetaSrcLimSig R hbd D sig hloc hbase)
  image_boundary := tameTheta_image_boundary R hbd
  compatible_boundary := fun b hb =>
    tameGammaThetaGenSig_of_mem_bd R hbd D sig (tameBaseEdgeUp R D) (tameBaseEdgeDown R D) hov
      (continuous_tameThetaSrcLimSig R hbd D sig hloc hbase)
      (tameGamma_baseEdgeUp_eq R D) (tameGamma_baseEdgeDown_eq R D) b hb
  factorsThrough_q := tameThetaGenSig_factorsThrough_q R hbd D sig
    (tameBaseEdgeUp R D) (tameBaseEdgeDown R D) hov
    (continuous_tameThetaSrcLimSig R hbd D sig hloc hbase)
    (tameGamma_baseEdgeUp_eq R D) (tameGamma_baseEdgeDown_eq R D)

noncomputable def tameCutOpenDataLimSig (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (D : BoundaryLoopSection Z bd p) (sig : (i : CutIndex) → cutY R hbd i → Bool)
    (hloc : ∀ (i : CutIndex) (y : cutY R hbd i),
      ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
    (hbase : ∀ y : cutY R hbd (some none),
      ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
      |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
        sig (some none) y = tameSide R hbd (some none) y)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val) :
    CutOpenData Z (TameCutSpace R hbd) I :=
  (tameCutGluing R hbd).toCutOpenData
    (tameBoundaryCoordinateDataLimSig R hbd D sig hloc hbase hov)

/-- **A cut presentation from a tame boundary ray and a global bank label.**  Compared with
`exists_cutPresentation_of_tameBoundaryRay_of_bank`, the bank-coherence hypothesis `hbank` is
replaced by a global bank label `sig` (with its local constancy, base-chart agreement, and
overlap invariance).  Normality of the constructed cut space is kept as an explicit type class. -/
theorem exists_cutPresentation_of_tameBoundaryRay_of_globalBankLabel
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (D : BoundaryLoopSection Z bd p)
    (sig : (i : CutIndex) → cutY R hbd i → Bool)
    (hloc : ∀ (i : CutIndex) (y : cutY R hbd i),
      ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
    (hbase : ∀ y : cutY R hbd (some none),
      ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
      |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
        sig (some none) y = tameSide R hbd (some none) y)
    (hov : ∀ (i j : CutIndex)
      (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
        ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
          sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val)
    [NormalSpace (TameCutSpace R hbd)] :
    Nonempty (CutPresentation Z bd) :=
  ⟨{ Y := TameCutSpace R hbd
     topology := inferInstance
     normal := inferInstance
     tietze := inferInstance
     cut := tameCutOpenDataLimSig R hbd D sig hloc hbase hov
     boundary_eq := rfl }⟩

/-- **A cut presentation from a tame boundary ray and an existentially quantified global bank
label.**  The hypothesis `hsig` is the conclusion of
`TauCeti.exists_global_bank_label_of_solvable`; in particular, a ray satisfying
`Solvable R hbd 1` admits a cut presentation. -/
theorem exists_cutPresentation_of_tameBoundaryRay_of_exists_globalBankLabel
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (D : BoundaryLoopSection Z bd p)
    (hsig : ∃ sig : (i : CutIndex) → cutY R hbd i → Bool,
      (∀ (i : CutIndex) (y : cutY R hbd i),
        ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
          ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
            ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
      ∧ (∀ y : cutY R hbd (some none),
          ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
          |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
            sig (some none) y = tameSide R hbd (some none) y)
      ∧ (∀ (i j : CutIndex)
          (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j),
          ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
            sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val))
    [NormalSpace (TameCutSpace R hbd)] :
    Nonempty (CutPresentation Z bd) := by
  rcases hsig with ⟨sig, hloc, hbase, hov⟩
  exact exists_cutPresentation_of_tameBoundaryRay_of_globalBankLabel R hbd D sig hloc hbase hov

/-- **A cut presentation from a tame boundary ray satisfying `Solvable R hbd 1`.**  The global
bank label is produced by `TauCeti.exists_global_bank_label_of_solvable`. -/
theorem exists_cutPresentation_of_tameBoundaryRay_of_solvable
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (D : BoundaryLoopSection Z bd p)
    [NormalSpace (TameCutSpace R hbd)]
    (h : Solvable R hbd 1) : Nonempty (CutPresentation Z bd) :=
  exists_cutPresentation_of_tameBoundaryRay_of_exists_globalBankLabel R hbd D
    (exists_global_bank_label_of_solvable R hbd h)

/-- **A cut presentation from a tame boundary ray with a locally constant overlap flip satisfying
the cocycle identity.**  The global bank label is produced by
`TauCeti.exists_global_bank_label_of_flip`. -/
theorem exists_cutPresentation_of_tameBoundaryRay_of_flip
    (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) (D : BoundaryLoopSection Z bd p)
    [NormalSpace (TameCutSpace R hbd)]
    (hloc : BankFlipLocal R hbd) (hcoc : BankFlipCocycle R hbd) :
    Nonempty (CutPresentation Z bd) :=
  exists_cutPresentation_of_tameBoundaryRay_of_exists_globalBankLabel R hbd D
    (exists_global_bank_label_of_flip R hbd hloc hcoc)

end TameThetaSrcGenSig

end
end TauCeti

end
