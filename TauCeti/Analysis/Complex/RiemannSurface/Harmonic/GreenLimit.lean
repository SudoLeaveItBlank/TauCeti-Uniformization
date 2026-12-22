/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.GreenFunction

import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Convergence

/-!
# The limiting Green function

This file constructs the monotone limit of the normalized approximate Green solutions and proves
its basic upper and lower bounds, monotonicity, and harmonicity away from the pole.
-/

public section

noncomputable section

open Filter IsManifold Metric Set Topology
open InnerProductSpace
open MeasureTheory

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
/-! ### The limiting Green function -/

private noncomputable def greenSeqRadius (ρ : ℝ) (n : ℕ) : ℝ :=
  ρ / ((n : ℝ) + 2)

private lemma greenSeqRadius_pos {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    0 < greenSeqRadius ρ n := by
  dsimp only [greenSeqRadius]
  positivity

private lemma greenSeqRadius_lt_rho {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    greenSeqRadius ρ n < ρ := by
  dsimp only [greenSeqRadius]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  nlinarith

private lemma greenSeqRadius_lt_R {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (n : ℕ) :
    greenSeqRadius ρ n < R :=
  (greenSeqRadius_lt_rho hρ n).trans hρR

private lemma greenSeqRadius_succ_lt {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    greenSeqRadius ρ (n + 1) < greenSeqRadius ρ n := by
  dsimp only [greenSeqRadius]
  have hden1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 := by positivity
  have hden2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hcast : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by
    push_cast
    ring
  rw [hcast]
  nlinarith [hρ]

private lemma greenSeqRadius_anti {ρ : ℝ} (hρ : 0 < ρ) {m n : ℕ} (hmn : m ≤ n) :
    greenSeqRadius ρ n ≤ greenSeqRadius ρ m := by
  dsimp only [greenSeqRadius]
  apply div_le_div_of_nonneg_left hρ.le (by positivity)
  exact_mod_cast Nat.add_le_add_right hmn 2

private lemma greenSeqRadius_lt_of_lt {ρ : ℝ} (hρ : 0 < ρ) {m n : ℕ} (hmn : m < n) :
    greenSeqRadius ρ n < greenSeqRadius ρ m := by
  dsimp only [greenSeqRadius]
  have hdenm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hdenn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [div_lt_div_iff₀ hdenn hdenm]
  have hcast : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
  nlinarith [hρ, hcast]

private noncomputable def greenApprox [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) (n : ℕ) : X → ℝ :=
  Classical.choose (exists_greenAnnulus_solution_normalized hU hUpre he
    (greenSeqRadius_pos hρ n) (greenSeqRadius_lt_R hρ hρR n) hball hcoord hKcomp hfront)

private lemma greenApprox_spec [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) (n : ℕ) :
    ContinuousOn (greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n)
        (closure (U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n))) ∧
      HarmonicOnNhd (greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n)
        (U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)) ∧
      EqOn (greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n)
        (fun _ => greenAnnulusValue (greenSeqRadius ρ n) R)
        (e.symm '' Metric.sphere c (greenSeqRadius ρ n)) ∧
      EqOn (greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n) 0 (frontier U) :=
  Classical.choose_spec (exists_greenAnnulus_solution_normalized hU hUpre he
    (greenSeqRadius_pos hρ n) (greenSeqRadius_lt_R hρ hρR n) hball hcoord hKcomp hfront)

private lemma greenApprox_nonneg [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) (n : ℕ) :
    ∀ x ∈ closure (U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)),
      0 ≤ greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n x := by
  obtain ⟨hcont, hharm, hinner, houter⟩ :=
    greenApprox_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront n
  exact greenAnnulus_solution_nonneg_normalized hU hUpre (greenSeqRadius_pos hρ n)
    (greenSeqRadius_lt_R hρ hρR n) hball hcoord hKcomp hcont hharm hinner houter

private lemma greenApprox_le_majorant [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord_open : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) {φ : X → ℝ}
    (hφcl : ContinuousOn φ (closure U \ {e.symm c}))
    (hφsub : SubharmonicOn (-φ) (U \ {e.symm c}))
    (hφfront : ∀ x ∈ frontier U, φ x = 0)
    (hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x) (n : ℕ) :
    ∀ x ∈ closure (U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)),
      greenApprox hU hUpre he hρ hρR hball hcoord_open hKcomp hfront n x ≤ φ x := by
  obtain ⟨hcont, hharm, hinner, houter⟩ :=
    greenApprox_spec hU hUpre he hρ hρR hball hcoord_open hKcomp hfront n
  exact greenAnnulus_solution_le_majorant hU hUpre hρR hball hcoord_open hKcomp hφcl hφsub
    hφfront hφinner (greenSeqRadius_pos hρ n) (greenSeqRadius_lt_rho hρ n)
    hcont hharm hinner houter

/-- The pointwise supremum of the normalized approximate Green solutions on the excised
domains. -/
noncomputable def greenLimit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) : X → ℝ := by
  classical
  exact fun x => ⨆ n, if x ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)
    then greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n x else 0

private noncomputable def greenWeight [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) (n : ℕ) (x : X) : ℝ := by
  classical
  exact if x ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)
    then greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n x else 0

private lemma greenWeight_of_mem [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) {n : ℕ} {x : X}
    (hx : x ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)) :
    greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront n x =
      greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n x := by
  classical
  simp only [greenWeight, hx, ↓reduceIte]

private lemma greenWeight_of_not_mem [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) {n : ℕ} {x : X}
    (hx : x ∉ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)) :
    greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront n x = 0 := by
  classical
  simp only [greenWeight, hx, ↓reduceIte]

private lemma greenWeight_le_φ [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    {φ : X → ℝ}
    (hφcl : ContinuousOn φ (closure U \ {e.symm c}))
    (hφsub : SubharmonicOn (-φ) (U \ {e.symm c}))
    (hφfront : ∀ x ∈ frontier U, φ x = 0)
    (hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x)
    (hφnonneg : ∀ x ∈ U, 0 ≤ φ x) (hφzero : ∀ x ∉ U, φ x = 0) (n : ℕ) (x : X) :
    greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront n x ≤ φ x := by
  classical
  by_cases hx : x ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)
  · rw [greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hx]
    exact greenApprox_le_majorant hU hUpre he hρ hρR hball hcoord hKcomp hfront hφcl hφsub
      hφfront hφinner n x (subset_closure hx)
  · rw [greenWeight_of_not_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hx]
    by_cases hxU : x ∈ U
    · exact hφnonneg x hxU
    · rw [hφzero x hxU]

omit [ChartedSpace ℂ X] in
private lemma greenExcised_anti {U : Set X} {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) {m n : ℕ} (hmn : m ≤ n) :
    U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ m) ⊆
      U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rintro ⟨z, hz, rfl⟩
  apply hx.2
  exact ⟨z, Metric.closedBall_subset_closedBall (greenSeqRadius_anti hρ hmn) hz, rfl⟩

private lemma greenWeight_mono_of_le [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b) {m k : ℕ} (hmk : m ≤ k)
    {y : X} (hy : y ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ k)) :
    greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront m y ≤
      greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront k y := by
  classical
  by_cases hym : y ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ m)
  · rw [greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hym,
      greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hy]
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact le_rfl
    · obtain ⟨hmcont, hmharm, hminner, hmouter⟩ :=
        greenApprox_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront m
      obtain ⟨hkcont, hkharm, hkinner, hkouter⟩ :=
        greenApprox_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront k
      exact greenAnnulus_solution_monotone_normalized hU hUpre he
        (greenSeqRadius_pos hρ k) (greenSeqRadius_lt_of_lt hρ hlt)
        (greenSeqRadius_lt_R hρ hρR m) hball hcoord hKcomp
        hmcont hmharm hminner hmouter hkcont hkharm hkinner hkouter y hym
  · rw [greenWeight_of_not_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hym,
      greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hy]
    exact greenApprox_nonneg hU hUpre he hρ hρR hball hcoord hKcomp hfront k y
      (subset_closure hy)

private lemma greenLimit_eq_shift [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    {φ : X → ℝ}
    (hφcl : ContinuousOn φ (closure U \ {e.symm c}))
    (hφsub : SubharmonicOn (-φ) (U \ {e.symm c}))
    (hφfront : ∀ x ∈ frontier U, φ x = 0)
    (hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x)
    (hφnonneg : ∀ x ∈ U, 0 ≤ φ x) (hφzero : ∀ x ∉ U, φ x = 0) {k : ℕ} {y : X}
    (hy : y ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ k)) :
    greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront y =
      ⨆ n, greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k) y := by
  classical
  have hbddF : BddAbove (range fun n =>
      greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k) y) := by
    refine ⟨φ y, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hyA : y ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ (n + k)) :=
      greenExcised_anti hρ (Nat.le_add_left k n) hy
    exact greenApprox_le_majorant hU hUpre he hρ hρR hball hcoord hKcomp hfront hφcl hφsub
      hφfront hφinner (n + k) y (subset_closure hyA)
  have hGL : greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront y =
      ⨆ m, greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront m y := by
    simp only [greenLimit, greenWeight]
  rw [hGL]
  apply le_antisymm
  · refine ciSup_le fun m => ?_
    by_cases hmk : m ≤ k
    · have hle := greenWeight_mono_of_le hU hUpre he hρ hρR hball hcoord hKcomp hfront hmk hy
      calc
        greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront m y ≤
            greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront k y := hle
        _ = greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront k y :=
          greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hy
        _ = greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront (0 + k) y := by
          rw [zero_add]
        _ ≤ ⨆ n, greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k) y :=
          le_ciSup hbddF 0
    · have hlt : k < m := lt_of_not_ge hmk
      have hyA : y ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ m) :=
        greenExcised_anti hρ (le_of_lt hlt) hy
      calc
        greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront m y =
            greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront m y :=
          greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hyA
        _ = greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront ((m - k) + k) y := by
          rw [Nat.sub_add_cancel (le_of_lt hlt)]
        _ ≤ ⨆ n, greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k) y :=
          le_ciSup hbddF (m - k)
  · refine ciSup_le fun n => ?_
    have hyA : y ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ (n + k)) :=
      greenExcised_anti hρ (Nat.le_add_left k n) hy
    have hval : greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k) y =
        greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k) y :=
      (greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hyA).symm
    rw [hval]
    have hbddW : BddAbove (range fun m =>
        greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront m y) := by
      refine ⟨φ y, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact greenWeight_le_φ hU hUpre he hρ hρR hball hcoord hKcomp hfront hφcl hφsub
        hφfront hφinner hφnonneg hφzero m y
    exact le_ciSup hbddW (n + k)

omit [ChartedSpace ℂ X] in
private lemma exists_greenExcised_mem {U : Set X}
    {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : coordBall e c R ⊆ U) {x : X} (hxV : x ∈ U \ {e.symm c}) :
    ∃ k : ℕ, x ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ k) := by
  classical
  by_cases hxball : x ∈ coordBall e c R
  · rcases hxball with ⟨z, hz, rfl⟩
    have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
    have hxC : e.symm z ≠ e.symm c := by simpa using hxV.2
    have hzc : z ≠ c := by
      intro h
      apply hxC
      rw [h]
    have hdpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    obtain ⟨N, hN⟩ := exists_nat_gt (ρ / ‖z - c‖)
    have hkN : greenSeqRadius ρ N < ‖z - c‖ := by
      dsimp only [greenSeqRadius]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      have hNd : ρ < (N : ℝ) * ‖z - c‖ := by
        have := (div_lt_iff₀ hdpos).mp hN
        simpa only [mul_comm] using this
      nlinarith [hNd, hdpos, hρ]
    refine ⟨N, ?_⟩
    have hxU : e.symm z ∈ U := hcoord ⟨z, hz, rfl⟩
    refine ⟨hxU, ?_⟩
    rintro ⟨w, hw, hwe⟩
    have hwT : w ∈ e.target := hball (Metric.closedBall_subset_closedBall
      (greenSeqRadius_lt_R hρ hρR N).le hw)
    have hwz : w = z := by
      have := congrArg e hwe
      simpa only [e.right_inv hwT, e.right_inv hzT] using this
    have hnorm_le : ‖w - c‖ ≤ greenSeqRadius ρ N := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
    rw [hwz] at hnorm_le
    linarith
  · refine ⟨0, ⟨hxV.1, ?_⟩⟩
    rintro ⟨w, hw, hwe⟩
    apply hxball
    have hwR : w ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle : ‖w - c‖ ≤ greenSeqRadius ρ 0 := by
        simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
      have hlt : greenSeqRadius ρ 0 < R := greenSeqRadius_lt_R hρ hρR 0
      linarith
    exact ⟨w, hwR, hwe⟩

private theorem greenLimit_harmonic [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    {φ : X → ℝ}
    (hφcl : ContinuousOn φ (closure U \ {e.symm c}))
    (hφsub : SubharmonicOn (-φ) (U \ {e.symm c}))
    (hφfront : ∀ x ∈ frontier U, φ x = 0)
    (hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x)
    (hφnonneg : ∀ x ∈ U, 0 ≤ φ x) (hφzero : ∀ x ∉ U, φ x = 0) :
    HarmonicOnNhd (greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront)
      (U \ {e.symm c}) := by
  classical
  rw [harmonicOnNhd_def]
  intro x hxV
  obtain ⟨k, hxk⟩ := exists_greenExcised_mem hρ hρR hball hcoord hxV
  let A : Set X := U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ k)
  have hAopen : IsOpen A := hU.sdiff
    (((isCompact_closedBall c (greenSeqRadius ρ k)).image_of_continuousOn
      (e.symm.continuousOn.mono ((Metric.closedBall_subset_closedBall
        (greenSeqRadius_lt_R hρ hρR k).le).trans hball))).isClosed)
  have hApre : IsPreconnected A :=
    isPreconnected_sdiff_coordBall_closedBall hUpre (greenSeqRadius_pos hρ k)
      (greenSeqRadius_lt_R hρ hρR k) hball hcoord
  let F : ℕ → X → ℝ := fun n =>
    greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k)
  have hF : ∀ n, HarmonicOnNhd (F n) A := by
    intro n
    exact (greenApprox_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k)).2.1.mono
      (greenExcised_anti hρ (Nat.le_add_left k n))
  have hFmono : ∀ y ∈ A, Monotone fun n => F n y := by
    intro y hy n m hnm
    change F n y ≤ F m y
    have hyn : y ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ (n + k)) :=
      greenExcised_anti hρ (Nat.le_add_left k n) hy
    have hym : y ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ (m + k)) :=
      greenExcised_anti hρ (Nat.le_add_left k m) hy
    have h1 : F n y = greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront (n + k) y :=
      (greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hyn).symm
    have h2 : F m y = greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront (m + k) y :=
      (greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hym).symm
    rw [h1, h2]
    exact greenWeight_mono_of_le hU hUpre he hρ hρR hball hcoord hKcomp hfront
      (by omega : n + k ≤ m + k) hym
  have hbdd : BddAbove (range fun n => F n x) := by
    refine ⟨φ x, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hxA : x ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ (n + k)) :=
      greenExcised_anti hρ (Nat.le_add_left k n) hxk
    exact greenApprox_le_majorant hU hUpre he hρ hρR hball hcoord hKcomp hfront hφcl hφsub
      hφfront hφinner (n + k) x (subset_closure hxA)
  have hsup : HarmonicOnNhd (fun y => ⨆ n, F n y) A :=
    harmonicOnNhd_iSup_of_monotone hAopen hApre hF hFmono hxk hbdd
  have hEq : EqOn (greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront)
      (fun y => ⨆ n, F n y) A := by
    intro y hy
    exact greenLimit_eq_shift hU hUpre he hρ hρR hball hcoord hKcomp hfront hφcl hφsub
      hφfront hφinner hφnonneg hφzero hy
  have hharmA : HarmonicOnNhd (greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront) A :=
    harmonicOnNhd_congr_apply hAopen hEq.symm hsup
  exact ((harmonicOnNhd_def _ _).1 hharmA) x hxk

private lemma greenLimit_ge_coordKernel [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    {φ : X → ℝ}
    (hφcl : ContinuousOn φ (closure U \ {e.symm c}))
    (hφsub : SubharmonicOn (-φ) (U \ {e.symm c}))
    (hφfront : ∀ x ∈ frontier U, φ x = 0)
    (hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x)
    (hφnonneg : ∀ x ∈ U, 0 ≤ φ x) (hφzero : ∀ x ∉ U, φ x = 0) :
    ∀ x ∈ coordBall e c R, x ≠ e.symm c →
      greenKernelCoord e c R c x ≤
        greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront x := by
  classical
  intro x hxball hxne
  obtain ⟨z, hz, rfl⟩ := hxball
  have hzT : z ∈ e.target := hball (Metric.ball_subset_closedBall hz)
  have hxC : e.symm z ≠ e.symm c := hxne
  have hzc : z ≠ c := by
    intro h
    apply hxC
    rw [h]
  have hdpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
  obtain ⟨N, hN⟩ := exists_nat_gt (ρ / ‖z - c‖)
  have hkN : greenSeqRadius ρ N < ‖z - c‖ := by
    dsimp only [greenSeqRadius]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
    have hNd : ρ < (N : ℝ) * ‖z - c‖ := by
      have := (div_lt_iff₀ hdpos).mp hN
      simpa only [mul_comm] using this
    nlinarith [hNd, hdpos, hρ]
  let k : ℕ := N
  have hxU : e.symm z ∈ U := hcoord ⟨z, hz, rfl⟩
  have hxnotK : e.symm z ∉ e.symm '' Metric.closedBall c (greenSeqRadius ρ k) := by
    rintro ⟨w, hw, hwe⟩
    have hwT : w ∈ e.target := hball (Metric.closedBall_subset_closedBall
      (greenSeqRadius_lt_R hρ hρR k).le hw)
    have hwz : w = z := by
      have := congrArg e hwe
      simpa only [e.right_inv hwT, e.right_inv hzT] using this
    have hnorm_le : ‖w - c‖ ≤ greenSeqRadius ρ k := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
    rw [hwz] at hnorm_le
    linarith
  have hxAk : e.symm z ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ k) :=
    ⟨hxU, hxnotK⟩
  obtain ⟨hkcont, hkharm, hkinner, hkouter⟩ :=
    greenApprox_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront k
  have hle := greenKernelCoord_center_le_of_greenAnnulus hU hUpre he
    (greenSeqRadius_pos hρ k) (greenSeqRadius_lt_R hρ hρR k) hball hcoord hKcomp
    hkcont hkharm hkinner hkouter (e.symm z) ⟨⟨z, hz, rfl⟩, hxnotK⟩
  have hweight : greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront k (e.symm z) =
      greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront k (e.symm z) :=
    greenWeight_of_mem hU hUpre he hρ hρR hball hcoord hKcomp hfront hxAk
  have hbdd : BddAbove (range fun m =>
      greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront m (e.symm z)) := by
    refine ⟨φ (e.symm z), ?_⟩
    rintro _ ⟨m, rfl⟩
    exact greenWeight_le_φ hU hUpre he hρ hρR hball hcoord hKcomp hfront hφcl hφsub
      hφfront hφinner hφnonneg hφzero m (e.symm z)
  have hGL : greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront (e.symm z) =
      ⨆ m, greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront m (e.symm z) := by
    simp only [greenLimit, greenWeight]
  calc
    greenKernelCoord e c R c (e.symm z) ≤
        greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront k (e.symm z) := hle
    _ = greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront k (e.symm z) :=
      hweight.symm
    _ ≤ ⨆ m, greenWeight hU hUpre he hρ hρR hball hcoord hKcomp hfront m (e.symm z) :=
      le_ciSup hbdd k
    _ = greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront (e.symm z) := hGL.symm

/-- **Existence of the Green function.** The monotone limit of the normalized approximate Green
solutions is harmonic on `U \ {e.symm c}`, continuous on `closure U \ {e.symm c}`, vanishes on
`frontier U`, is nonnegative, dominates the coordinate Green kernel, blows up at the pole, and has
a bounded log-corrected singularity there. -/
private lemma greenLimit_nonneg [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    {φ : X → ℝ}
    (hφcl : ContinuousOn φ (closure U \ {e.symm c}))
    (hφsub : SubharmonicOn (-φ) (U \ {e.symm c}))
    (hφfront : ∀ x ∈ frontier U, φ x = 0)
    (hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x)
    (hφnonneg : ∀ x ∈ U, 0 ≤ φ x) :
    ∀ x ∈ U, 0 ≤ greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront x := by
  classical
  intro x hxU
  have hterm : ∀ n, 0 ≤ (if x ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)
      then greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n x else 0) := by
    intro n
    split_ifs with hx
    · exact greenApprox_nonneg hU hUpre he hρ hρR hball hcoord hKcomp hfront n x
        (subset_closure hx)
    · exact le_rfl
  have hbdd : BddAbove (range fun n =>
      if x ∈ U \ e.symm '' Metric.closedBall c (greenSeqRadius ρ n)
      then greenApprox hU hUpre he hρ hρR hball hcoord hKcomp hfront n x else 0) := by
    refine ⟨φ x, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs with hx
    · exact greenApprox_le_majorant hU hUpre he hρ hρR hball hcoord hKcomp hfront
        hφcl hφsub hφfront hφinner n x (subset_closure hx)
    · exact hφnonneg x hxU
  exact le_trans (hterm 0) (le_ciSup hbdd 0)

private lemma greenLimit_le_φ [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target) (hcoord : coordBall e c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    {φ : X → ℝ}
    (hφcl : ContinuousOn φ (closure U \ {e.symm c}))
    (hφsub : SubharmonicOn (-φ) (U \ {e.symm c}))
    (hφfront : ∀ x ∈ frontier U, φ x = 0)
    (hφinner : ∀ s, 0 < s → s < ρ → ∀ x ∈ e.symm '' Metric.sphere c s,
      greenAnnulusValue s R ≤ φ x)
    (hφnonneg : ∀ x ∈ U, 0 ≤ φ x) :
    ∀ x ∈ U, greenLimit hU hUpre he hρ hρR hball hcoord hKcomp hfront x ≤ φ x := by
  classical
  intro x hxU
  refine ciSup_le fun n => ?_
  split_ifs with hx
  · exact greenApprox_le_majorant hU hUpre he hρ hρR hball hcoord hKcomp hfront
      hφcl hφsub hφfront hφinner n x (subset_closure hx)
  · exact hφnonneg x hxU


theorem exists_greenFunction [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    ∃ G : X → ℝ,
      HarmonicOnNhd G (U \ {e.symm c}) ∧
      ContinuousOn G (closure U \ {e.symm c}) ∧
      EqOn G 0 (frontier U) ∧
      (∀ x ∈ U, 0 ≤ G x) ∧
      (∀ x ∈ U, x ≠ e.symm c → 0 < G x) ∧
      (∀ x ∈ coordBall e c R, x ≠ e.symm c → greenKernelCoord e c R c x ≤ G x) ∧
      Tendsto G (𝓝[≠] (e.symm c)) atTop ∧
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
        (fun x => |G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|) := by
  classical
  have hRpos : 0 < R := hρ.trans hρR
  have hcoord_open : coordBall e c R ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcoord ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  obtain ⟨v, M, φ, _, hφcl, hφfront, hφnonneg, hφzero, hφsub, _, hφinner,
    hφpole, _⟩ := exists_greenMajorant hU hUpre he hρ hρR hball hcoord hKcomp hfront hne
  let G : X → ℝ := greenLimit hU hUpre he hρ hρR hball hcoord_open hKcomp hfront
  have hGharm : HarmonicOnNhd G (U \ {e.symm c}) :=
    greenLimit_harmonic hU hUpre he hρ hρR hball hcoord_open hKcomp hfront hφcl hφsub
      hφfront hφinner hφnonneg hφzero
  have hGnonneg : ∀ x ∈ U, 0 ≤ G x :=
    greenLimit_nonneg hU hUpre he hρ hρR hball hcoord_open hKcomp hfront hφcl hφsub
      hφfront hφinner hφnonneg
  have hGpos : ∀ x ∈ U, x ≠ e.symm c → 0 < G x := by
    intro x hxU hxne
    obtain ⟨k, hxk⟩ := exists_greenExcised_mem hρ hρR hball hcoord_open ⟨hxU, hxne⟩
    obtain ⟨hkcont, hkharm, hkinner, hkouter⟩ :=
      greenApprox_spec hU hUpre he hρ hρR hball hcoord_open hKcomp hfront k
    have hpos := greenAnnulus_solution_pos_normalized hU hUpre
      (greenSeqRadius_pos hρ k) (greenSeqRadius_lt_R hρ hρR k) hball hcoord_open hKcomp
      hkcont hkharm hkinner hkouter x hxk
    have hweight : greenWeight hU hUpre he hρ hρR hball hcoord_open hKcomp hfront k x =
        greenApprox hU hUpre he hρ hρR hball hcoord_open hKcomp hfront k x :=
      greenWeight_of_mem hU hUpre he hρ hρR hball hcoord_open hKcomp hfront hxk
    have hbdd : BddAbove (range fun m =>
        greenWeight hU hUpre he hρ hρR hball hcoord_open hKcomp hfront m x) := by
      refine ⟨φ x, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact greenWeight_le_φ hU hUpre he hρ hρR hball hcoord_open hKcomp hfront hφcl hφsub
        hφfront hφinner hφnonneg hφzero m x
    have hGL : G x = ⨆ m, greenWeight hU hUpre he hρ hρR hball hcoord_open hKcomp hfront m x := by
      simp only [G, greenLimit, greenWeight]
    rw [hGL]
    calc
      0 < greenApprox hU hUpre he hρ hρR hball hcoord_open hKcomp hfront k x := hpos
      _ = greenWeight hU hUpre he hρ hρR hball hcoord_open hKcomp hfront k x := hweight.symm
      _ ≤ ⨆ m, greenWeight hU hUpre he hρ hρR hball hcoord_open hKcomp hfront m x :=
        le_ciSup hbdd k
  have hGle : ∀ x ∈ U, G x ≤ φ x :=
    greenLimit_le_φ hU hUpre he hρ hρR hball hcoord_open hKcomp hfront hφcl hφsub
      hφfront hφinner hφnonneg
  have hGzero_out : ∀ x ∉ U, G x = 0 := by
    intro x hxU
    have hGL : G x = ⨆ n, greenWeight hU hUpre he hρ hρR hball hcoord_open hKcomp hfront n x := by
      simp only [G, greenLimit, greenWeight]
    rw [hGL]
    have hw0 : ∀ n, greenWeight hU hUpre he hρ hρR hball hcoord_open hKcomp hfront n x = 0 :=
      fun n => greenWeight_of_not_mem hU hUpre he hρ hρR hball hcoord_open hKcomp hfront
        (fun hx => hxU hx.1)
    simp only [hw0]
    exact ciSup_const
  have hGge : ∀ x ∈ coordBall e c R, x ≠ e.symm c → greenKernelCoord e c R c x ≤ G x :=
    greenLimit_ge_coordKernel hU hUpre he hρ hρR hball hcoord_open hKcomp hfront hφcl hφsub
      hφfront hφinner hφnonneg hφzero
  have hGfront : EqOn G 0 (frontier U) := by
    intro x hx
    have hxU : x ∉ U := by
      have := hx.2
      rwa [hU.interior_eq] at this
    exact hGzero_out x hxU
  have hGcl : ContinuousOn G (closure U \ {e.symm c}) := by
    intro x hxcl
    by_cases hxU : x ∈ U
    · have hcontV : ContinuousOn G (U \ {e.symm c}) := hGharm.subharmonicOn.continuousOn
      have hVopen : IsOpen (U \ {e.symm c}) := hU.sdiff isClosed_singleton
      exact (hcontV.continuousAt (hVopen.mem_nhds ⟨hxU, hxcl.2⟩)).continuousWithinAt
    · have hxfront : x ∈ frontier U := by
        refine ⟨hxcl.1, ?_⟩
        rw [hU.interior_eq]
        exact hxU
      have hφx : φ x = 0 := hφfront x hxfront
      have hφT : Tendsto φ (𝓝[closure U \ {e.symm c}] x) (𝓝 0) := by
        have h' : Tendsto φ (𝓝[closure U \ {e.symm c}] x) (𝓝 (φ x)) := hφcl x hxcl
        simpa only [hφx] using h'
      have hGx : G x = 0 := hGzero_out x hxU
      rw [ContinuousWithinAt, hGx, Metric.tendsto_nhds]
      intro ε hε
      have hφev := Metric.tendsto_nhds.mp hφT ε hε
      filter_upwards [hφev] with y hy
      have hb : |G y| ≤ |φ y| := by
        by_cases hyU : y ∈ U
        · rw [abs_of_nonneg (hGnonneg y hyU), abs_of_nonneg (hφnonneg y hyU)]
          exact hGle y hyU
        · simp only [hGzero_out y hyU, hφzero y hyU, abs_zero, le_refl]
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hb (by simpa only [Real.dist_eq, sub_zero] using hy)
  have hblow : Tendsto G (𝓝[≠] (e.symm c)) atTop := by
    have hpD : e.symm c ∈ coordBall e c R := ⟨c, Metric.mem_ball_self hRpos, rfl⟩
    have hnear : ∀ᶠ x in 𝓝[≠] (e.symm c), x ∈ coordBall e c R :=
      (nhdsWithin_le_nhds : 𝓝[≠] (e.symm c) ≤ 𝓝 (e.symm c))
        ((isOpen_coordBall hball).mem_nhds hpD)
    have hGe : ∀ᶠ x in 𝓝[≠] (e.symm c), greenKernelCoord e c R c x ≤ G x := by
      filter_upwards [hnear, self_mem_nhdsWithin] with x hxball hxne
      exact hGge x hxball hxne
    exact tendsto_atTop_mono' _ hGe
      (tendsto_greenKernelCoord_atTop (a := c) he hRpos hball
        (by simpa only [sub_self, norm_zero] using hRpos))
  have hlogb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
      (fun x => |G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|) := by
    obtain ⟨h, hhharm, hheq⟩ := greenKernelCoord_exists_harmonicOnNhd_add_log
      (a := c) he hRpos hball (by simpa only [sub_self, norm_zero] using (hρ.trans hρR))
    have hpD : e.symm c ∈ coordBall e c R := ⟨c, Metric.mem_ball_self hRpos, rfl⟩
    have hhcont : ContinuousAt h (e.symm c) :=
      (hhharm.subharmonicOn.continuousOn).continuousAt
        ((isOpen_coordBall hball).mem_nhds hpD)
    have hh_ev : ∀ᶠ x in 𝓝 (e.symm c), |h x| ≤ |h (e.symm c)| + 1 := by
      have hdist := Metric.tendsto_nhds.mp hhcont.tendsto 1 one_pos
      filter_upwards [hdist] with x hx
      rw [Real.dist_eq] at hx
      have hx' := abs_lt.mp hx
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [le_abs_self (h (e.symm c)),
        neg_abs_le (h (e.symm c))]
    have hh_ev' : ∀ᶠ x in 𝓝[≠] (e.symm c), |h x| ≤ |h (e.symm c)| + 1 :=
      nhdsWithin_le_nhds hh_ev
    have hρball : Metric.closedBall c ρ ⊆ e.target :=
      (Metric.closedBall_subset_closedBall hρR.le).trans hball
    have hpDρ : e.symm c ∈ coordBall e c ρ := ⟨c, Metric.mem_ball_self hρ, rfl⟩
    have hρ_ev : ∀ᶠ x in 𝓝[≠] (e.symm c), x ∈ coordBall e c ρ :=
      (nhdsWithin_le_nhds : 𝓝[≠] (e.symm c) ≤ 𝓝 (e.symm c))
        ((isOpen_coordBall hρball).mem_nhds hpDρ)
    refine isBoundedUnder_of_eventually_le
      (a := max |M + (2 * Real.pi)⁻¹ * Real.log ρ| (|h (e.symm c)| + 1)) ?_
    filter_upwards [hρ_ev, hh_ev', self_mem_nhdsWithin] with x hxballρ hhx hxne
    have hxballR : x ∈ coordBall e c R := by
      rcases hxballρ with ⟨z, hz, rfl⟩
      exact ⟨z, Metric.ball_subset_ball hρR.le hz, rfl⟩
    have hxU : x ∈ U := hcoord_open hxballR
    have hxne' : x ≠ e.symm c := by simpa using hxne
    have hupper : G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖ ≤
        M + (2 * Real.pi)⁻¹ * Real.log ρ := by
      have h1 := hGle x hxU
      have h2 := hφpole x hxballρ hxne'
      linarith
    have hlower0 : h x ≤ G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖ := by
      have hmem : x ∈ coordBall e c R \ {e.symm c} := ⟨hxballR, by simpa using hxne'⟩
      rw [hheq hmem]
      have h1 := hGge x hxballR hxne'
      linarith
    have hhx' := abs_le.mp hhx
    have hA : M + (2 * Real.pi)⁻¹ * Real.log ρ ≤ |M + (2 * Real.pi)⁻¹ * Real.log ρ| :=
      le_abs_self _
    have hB : |h (e.symm c)| + 1 ≤ max |M + (2 * Real.pi)⁻¹ * Real.log ρ| (|h (e.symm c)| + 1) :=
      le_max_right _ _
    have hA' : |M + (2 * Real.pi)⁻¹ * Real.log ρ| ≤
        max |M + (2 * Real.pi)⁻¹ * Real.log ρ| (|h (e.symm c)| + 1) := le_max_left _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨G, hGharm, hGcl, hGfront, hGnonneg, hGpos, hGge, hblow, hlogb⟩

omit [ChartedSpace ℂ X] in
private lemma nhdsWithin_sdiff_singleton [T2Space X] {s : Set X} {p x : X} (hxp : x ≠ p) :
    𝓝[s \ {p}] x = 𝓝[s] x := by
  refine le_antisymm (nhdsWithin_mono x sdiff_subset) ?_
  intro A hA
  rw [mem_nhdsWithin] at hA ⊢
  rcases hA with ⟨O, hOopen, hxO, hOA⟩
  refine ⟨O ∩ {p}ᶜ, hOopen.inter isOpen_compl_singleton, ⟨hxO, hxp⟩, ?_⟩
  rintro y ⟨⟨hyO, hyp⟩, hys⟩
  exact hOA ⟨hyO, ⟨hys, by simpa using hyp⟩⟩

/-- **Uniqueness of the Green function.** Two functions harmonic off the pole, continuous on the
closed domain away from the pole, vanishing on the frontier, and with a bounded log-corrected
singularity at the pole agree on `closure U \ {e.symm c}`. -/
theorem eqOn_of_greenFunction_properties [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hne : (frontier U).Nonempty) {G₁ G₂ : X → ℝ}
    (hG₁ : HarmonicOnNhd G₁ (U \ {e.symm c}))
    (hG₁c : ContinuousOn G₁ (closure U \ {e.symm c}))
    (hG₁fr : EqOn G₁ 0 (frontier U))
    (hG₁b : IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
      fun x => |G₁ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|)
    (hG₂ : HarmonicOnNhd G₂ (U \ {e.symm c}))
    (hG₂c : ContinuousOn G₂ (closure U \ {e.symm c}))
    (hG₂fr : EqOn G₂ 0 (frontier U))
    (hG₂b : IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
      fun x => |G₂ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|) :
    EqOn G₁ G₂ (closure U \ {e.symm c}) := by
  classical
  let p : X := e.symm c
  have hRpos : 0 < R := hρ.trans hρR
  have hpU : p ∈ U := by
    refine hcoord ⟨c, Metric.mem_closedBall_self hRpos.le, rfl⟩
  let D : X → ℝ := fun x => G₁ x - G₂ x
  have hDharm : HarmonicOnNhd D (U \ {p}) := hG₁.sub hG₂
  have hDcont : ContinuousOn D (closure U \ {p}) := hG₁c.sub hG₂c
  have hDbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun x => |D x| := by
    obtain ⟨C₁, hC₁⟩ := hG₁b
    obtain ⟨C₂, hC₂⟩ := hG₂b
    have hC₁' : ∀ᶠ x in 𝓝[≠] p,
        |G₁ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖| ≤ C₁ :=
      Filter.eventually_map.1 hC₁
    have hC₂' : ∀ᶠ x in 𝓝[≠] p,
        |G₂ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖| ≤ C₂ :=
      Filter.eventually_map.1 hC₂
    refine isBoundedUnder_of_eventually_le (a := C₁ + C₂) ?_
    filter_upwards [hC₁', hC₂'] with x hx₁ hx₂
    have htri : |D x| = |(G₁ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖) -
        (G₂ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖)| := by
      simp only [D]; ring_nf
    rw [htri]
    calc |(G₁ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖) -
          (G₂ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖)| ≤
        |G₁ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖| +
          |G₂ x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖| := abs_sub _ _
      _ ≤ C₁ + C₂ := add_le_add hx₁ hx₂
  let D' : X → ℝ := Function.update D p (limUnder (𝓝[≠] p) D)
  have hD'harm : HarmonicOnNhd D' U :=
    harmonicOnNhd_update_limUnder_of_isBoundedUnder hU hpU hDharm hDbdd
  have hD'cont : ContinuousOn D' (closure U) := by
    intro x hxcl
    by_cases hxp : x = p
    · subst hxp
      exact (hD'harm.subharmonicOn.continuousOn.continuousAt
        (hU.mem_nhds hpU)).continuousWithinAt
    · have hxV : x ∈ closure U \ {p} := ⟨hxcl, by simpa using hxp⟩
      have hnotp : {p}ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hxp
      have hev : D' =ᶠ[𝓝[closure U] x] D := by
        filter_upwards [nhdsWithin_le_nhds hnotp] with y hy
        simp only [D', Function.update_apply, ite_eq_right (by simpa using hy : y ≠ p)]
      have hDc0 : ContinuousWithinAt D (closure U \ {p}) x := hDcont x hxV
      have hDc : ContinuousWithinAt D (closure U) x := by
        have h' := hDc0
        rw [ContinuousWithinAt, nhdsWithin_sdiff_singleton hxp] at h'
        exact h'
      exact hDc.congr_of_eventuallyEq hev
        (by simp only [D', Function.update_apply, ite_eq_right hxp])
  have hD'front : EqOn D' 0 (frontier U) := by
    intro x hx
    have hxp : x ≠ p := by
      intro h
      apply hx.2
      rw [h]
      have hpInt : p ∈ interior U := by rwa [hU.interior_eq]
      exact hpInt
    change Function.update D p (limUnder (𝓝[≠] p) D) x = 0
    rw [Function.update_apply, ite_eq_right hxp]
    have h1 : G₁ x = 0 := by simpa only [Pi.zero_apply] using hG₁fr hx
    have h2 : G₂ x = 0 := by simpa only [Pi.zero_apply] using hG₂fr hx
    simp only [D, h1, h2, sub_self]
  have hle : ∀ x ∈ closure U, D' x ≤ 0 := by
    refine SubharmonicOn.le_of_le_frontier hU hUpre hKcomp hne
      hD'harm.subharmonicOn hD'cont (harmonicOnNhd_const (0 : ℝ))
      continuousOn_const ?_
    intro x hx
    rw [hD'front hx]
    simp
  have hge : ∀ x ∈ closure U, 0 ≤ D' x := by
    have hneg : HarmonicOnNhd (-D') U := hD'harm.neg
    have hnegcont : ContinuousOn (-D') (closure U) := hD'cont.neg
    have hnegfront : EqOn (-D') 0 (frontier U) := by
      intro x hx
      simp [hD'front hx]
    have h := SubharmonicOn.le_of_le_frontier hU hUpre hKcomp hne
      hneg.subharmonicOn hnegcont (harmonicOnNhd_const (0 : ℝ))
      continuousOn_const ?_
    · intro x hx
      have hx' := h x hx
      simpa only [Pi.neg_apply, neg_nonpos] using hx'
    · intro x hx
      rw [hnegfront hx]
      simp
  intro x hx
  have hxp : x ≠ e.symm c := by simpa using hx.2
  have hzero : D' x = 0 := le_antisymm (hle x hx.1) (hge x hx.1)
  have hDx : D x = 0 := by
    have hxp' : x ≠ p := hxp
    have hval : D' x = D x := by
      simp only [D', Function.update_apply, ite_eq_right hxp']
    rwa [hval] at hzero
  simp only [D] at hDx
  linarith

/-- **The Green function.** Chosen from `exists_greenFunction` as a function on `X` harmonic on
`U \ {e.symm c}`, continuous on `closure U \ {e.symm c}`, vanishing on `frontier U`, nonnegative
and positive on `U` off the pole, blowing up at the pole, and with a bounded log-corrected
singularity. -/
noncomputable def greenFunction [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) : X → ℝ :=
  Classical.choose (exists_greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)

/-- Specification of `greenFunction`. -/
theorem greenFunction_spec [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    HarmonicOnNhd (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
        (U \ {e.symm c}) ∧
      ContinuousOn (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
        (closure U \ {e.symm c}) ∧
      EqOn (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne) 0 (frontier U) ∧
      (∀ x ∈ U, 0 ≤ greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x) ∧
      (∀ x ∈ U, x ≠ e.symm c →
        0 < greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x) ∧
      (∀ x ∈ coordBall e c R, x ≠ e.symm c →
        greenKernelCoord e c R c x ≤
          greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x) ∧
      Tendsto (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
        (𝓝[≠] (e.symm c)) atTop ∧
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
        (fun x => |greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x +
          (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|) :=
  Classical.choose_spec (exists_greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)

theorem greenFunction_harmonicOnNhd [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    HarmonicOnNhd (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
      (U \ {e.symm c}) :=
  (greenFunction_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).1

theorem greenFunction_continuousOn [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    ContinuousOn (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
      (closure U \ {e.symm c}) :=
  (greenFunction_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).2.1

theorem greenFunction_eq_zero_of_mem_frontier [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) {x : X} (hx : x ∈ frontier U) :
    greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x = 0 := by
  have h := (greenFunction_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).2.2.1 hx
  simpa using h

theorem greenFunction_nonneg [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) {x : X} (hx : x ∈ U) :
    0 ≤ greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x :=
  (greenFunction_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).2.2.2.1 x hx

theorem greenFunction_pos [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) {x : X} (hx : x ∈ U) (hxne : x ≠ e.symm c) :
    0 < greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x :=
  (greenFunction_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).2.2.2.2.1 x hx hxne

theorem greenFunction_ge_greenKernelCoord [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) {x : X} (hx : x ∈ coordBall e c R) (hxne : x ≠ e.symm c) :
    greenKernelCoord e c R c x ≤
      greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x :=
  (greenFunction_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).2.2.2.2.2.1 x hx hxne

theorem greenFunction_tendsto_atTop [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    Tendsto (greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne)
      (𝓝[≠] (e.symm c)) atTop :=
  (greenFunction_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).2.2.2.2.2.2.1

theorem greenFunction_log_bounded [IsManifold 𝓘(ℂ) 1 X] [T2Space X] {U : Set X}
    (hU : IsOpen U) (hUpre : IsPreconnected U) {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hball : Metric.closedBall c R ⊆ e.target)
    (hcoord : e.symm '' Metric.closedBall c R ⊆ U)
    (hKcomp : IsCompact (closure U))
    (hfront : ∀ q ∈ frontier U, ∃ b : X → ℝ, IsLocalBarrierAt U q b)
    (hne : (frontier U).Nonempty) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
      (fun x => |greenFunction hU hUpre he hρ hρR hball hcoord hKcomp hfront hne x +
        (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|) :=
  (greenFunction_spec hU hUpre he hρ hρR hball hcoord hKcomp hfront hne).2.2.2.2.2.2.2

/-! ### Coordinate-ball barriers and identification of the Green kernel -/

omit [ChartedSpace ℂ X] in
/-- The coordinate ball is preconnected. -/
private lemma isPreconnected_coordBall {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {R : ℝ}
    (hball : Metric.closedBall c R ⊆ e.target) : IsPreconnected (coordBall e c R) := by
  have hpre : IsPreconnected (Metric.ball c R) := (convex_ball c R).isPreconnected
  have hcont : ContinuousOn e.symm (Metric.ball c R) :=
    e.symm.continuousOn.mono (fun z hz => hball (Metric.ball_subset_closedBall hz))
  simpa only [coordBall] using hpre.image e.symm hcont

omit [ChartedSpace ℂ X] in
/-- The closure of a coordinate ball is compact. -/
private lemma isCompact_closure_coordBall [T2Space X] {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) :
    IsCompact (closure (coordBall e c R)) := by
  rw [closure_coordBall hR hball]
  exact (isCompact_closedBall c R).image_of_continuousOn (e.symm.continuousOn.mono hball)

omit [ChartedSpace ℂ X] in
/-- The frontier of a coordinate ball is nonempty. -/
private lemma frontier_coordBall_nonempty [T2Space X] {e : OpenPartialHomeomorph X ℂ} {c : ℂ}
    {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) :
    (frontier (coordBall e c R)).Nonempty := by
  obtain ⟨q, hq⟩ := (NormedSpace.sphere_nonempty (x := c) (r := R)).mpr hR.le
  refine ⟨e.symm q, ?_⟩
  rw [frontier_coordBall hR hball]
  exact ⟨q, hq, rfl⟩

/-- A concrete barrier at a frontier point of a coordinate ball. -/
private theorem isBarrierAt_coordBall_sphere [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {q : ℂ}
    (hq : q ∈ Metric.sphere c R) :
    IsBarrierAt (coordBall e c R) (e.symm q)
      (fun x => 1 - (((q - c) / R) * starRingEnd ℂ ((e x - c) / R)).re) := by
  have hqnorm : ‖q - c‖ = R := by simpa only [Metric.mem_sphere, dist_eq_norm] using hq
  have hqle : q ∈ Metric.closedBall c R := Metric.sphere_subset_closedBall hq
  have hb0 : IsPlaneBarrier (Metric.ball c R) q
      (fun z => 1 - (((q - c) / R) * starRingEnd ℂ ((z - c) / R)).re) :=
    isPlaneBarrier_ball hR hqnorm
  simpa only [coordBall] using isBarrierAt_chart_of_planar_barrier he hR hball hqle hb0

/-- Every frontier point of a coordinate ball has a local barrier. -/
private theorem isLocalBarrierAt_coordBall_frontier [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {q : X}
    (hq : q ∈ frontier (coordBall e c R)) :
    ∃ b : X → ℝ, IsLocalBarrierAt (coordBall e c R) q b := by
  rw [frontier_coordBall hR hball] at hq
  rcases hq with ⟨z, hz, rfl⟩
  exact ⟨_, (isBarrierAt_coordBall_sphere he hR hball hz).isLocalBarrierAt⟩

/-- **Identification of the Green function of a coordinate ball with the coordinate kernel.**
Any function harmonic on `coordBall e c R \ {e.symm c}`, continuous on its closure away from the
pole, vanishing on the frontier, and with a bounded log-corrected singularity at the pole agrees
with `greenKernelCoord e c R c`. -/
theorem eqOn_greenKernelCoord_of_greenFunction_properties [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) {G : X → ℝ}
    (hGharm : HarmonicOnNhd G (coordBall e c R \ {e.symm c}))
    (hGcl : ContinuousOn G (closure (coordBall e c R) \ {e.symm c}))
    (hGzero : ∀ x ∈ frontier (coordBall e c R), G x = 0)
    (hlogb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
      (fun x => |G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|)) :
    EqOn G (greenKernelCoord e c R c) (closure (coordBall e c R) \ {e.symm c}) := by
  classical
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[closure (coordBall e c R) \ {e.symm c}] (e.symm c))
      (fun x => |G x - greenKernelCoord e c R c x|) := by
    obtain ⟨h, hhharm, hheq⟩ := greenKernelCoord_exists_harmonicOnNhd_add_log
      (a := c) he hR hball (by simpa only [sub_self, norm_zero] using hR)
    have hpD : e.symm c ∈ coordBall e c R := ⟨c, Metric.mem_ball_self hR, rfl⟩
    have hhcont : ContinuousAt h (e.symm c) :=
      (hhharm.subharmonicOn.continuousOn).continuousAt
        ((isOpen_coordBall hball).mem_nhds hpD)
    have hh_ev : ∀ᶠ x in 𝓝 (e.symm c), |h x| ≤ |h (e.symm c)| + 1 := by
      have hdist := Metric.tendsto_nhds.mp hhcont.tendsto 1 one_pos
      filter_upwards [hdist] with x hx
      rw [Real.dist_eq] at hx
      have hx' := abs_lt.mp hx
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [le_abs_self (h (e.symm c)),
        neg_abs_le (h (e.symm c))]
    obtain ⟨C, hC⟩ := hlogb
    have hC' : ∀ᶠ x in 𝓝[≠] (e.symm c),
        |G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖| ≤ C :=
      Filter.eventually_map.1 hC
    have hsub : closure (coordBall e c R) \ {e.symm c} ⊆ {e.symm c}ᶜ := by
      intro x hx hxp
      exact hx.2 (by simpa using hxp)
    have hh_ev' : ∀ᶠ x in 𝓝[closure (coordBall e c R) \ {e.symm c}] (e.symm c),
        |h x| ≤ |h (e.symm c)| + 1 :=
      (nhdsWithin_le_nhds : 𝓝[closure (coordBall e c R) \ {e.symm c}] (e.symm c) ≤
        𝓝 (e.symm c)) hh_ev
    have hC'' : ∀ᶠ x in 𝓝[closure (coordBall e c R) \ {e.symm c}] (e.symm c),
        |G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖| ≤ C :=
      (nhdsWithin_mono (e.symm c) hsub) hC'
    have hball_ev : ∀ᶠ x in 𝓝[closure (coordBall e c R) \ {e.symm c}] (e.symm c),
        x ∈ coordBall e c R :=
      (nhdsWithin_le_nhds : 𝓝[closure (coordBall e c R) \ {e.symm c}] (e.symm c) ≤
        𝓝 (e.symm c)) ((isOpen_coordBall hball).mem_nhds hpD)
    refine isBoundedUnder_of_eventually_le
      (a := C + (|h (e.symm c)| + 1)) ?_
    filter_upwards [hC'', hh_ev', hball_ev, self_mem_nhdsWithin] with x hxG hxh hxball hxne
    have hxne' : x ≠ e.symm c := by simpa using hxne.2
    have hmem : x ∈ coordBall e c R \ {e.symm c} := ⟨hxball, by simpa using hxne'⟩
    have hhx : h x = greenKernelCoord e c R c x +
        (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖ := hheq hmem
    have htri : G x - greenKernelCoord e c R c x =
        (G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖) - h x := by
      rw [hhx]
      ring
    rw [htri]
    calc |(G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖) - h x| ≤
          |G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖| + |h x| := abs_sub _ _
      _ ≤ C + (|h (e.symm c)| + 1) := add_le_add hxG hxh
  exact eqOn_greenKernelCoord_of_isBoundedUnder_sub he hR hball
    (by simpa only [sub_self, norm_zero] using hR) hGharm hGcl hb hGzero

/-- **Green function of a coordinate ball and identification with the coordinate Green kernel.**
On a coordinate ball `coordBall e c R` there is a Green function with pole `e.symm c`, and it
agrees on `closure (coordBall e c R) \ {e.symm c}` with `greenKernelCoord e c R c`. -/
theorem exists_greenFunction_coordBall [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) :
    ∃ G : X → ℝ,
      HarmonicOnNhd G (coordBall e c R \ {e.symm c}) ∧
      ContinuousOn G (closure (coordBall e c R) \ {e.symm c}) ∧
      EqOn G 0 (frontier (coordBall e c R)) ∧
      (∀ x ∈ coordBall e c R, 0 ≤ G x) ∧
      (∀ x ∈ coordBall e c R, x ≠ e.symm c → 0 < G x) ∧
      Tendsto G (𝓝[≠] (e.symm c)) atTop ∧
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
        (fun x => |G x + (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|) ∧
      EqOn G (greenKernelCoord e c R c) (closure (coordBall e c R) \ {e.symm c}) := by
  classical
  let R' : ℝ := R / 2
  let ρ : ℝ := R / 4
  have hρpos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρR' : ρ < R' := by dsimp only [ρ, R']; linarith
  have hball' : Metric.closedBall c R' ⊆ e.target := fun z hz =>
    hball (Metric.closedBall_subset_closedBall (by dsimp only [R']; linarith) hz)
  have hcoord' : e.symm '' Metric.closedBall c R' ⊆ coordBall e c R := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, Metric.mem_ball.mpr ?_, rfl⟩
    rw [dist_eq_norm]
    have hzle : ‖z - c‖ ≤ R' := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    dsimp only [R'] at hzle
    linarith
  have hUopen : IsOpen (coordBall e c R) := isOpen_coordBall hball
  have hUpre : IsPreconnected (coordBall e c R) := isPreconnected_coordBall hball
  have hKcomp : IsCompact (closure (coordBall e c R)) := isCompact_closure_coordBall hR hball
  have hfront : ∀ q ∈ frontier (coordBall e c R),
      ∃ b : X → ℝ, IsLocalBarrierAt (coordBall e c R) q b :=
    fun q hq => isLocalBarrierAt_coordBall_frontier he hR hball hq
  have hne : (frontier (coordBall e c R)).Nonempty := frontier_coordBall_nonempty hR hball
  obtain ⟨G, hGharm, hGcl, hGfront, hGnonneg, hGpos, _hGge, hblow, hlogb⟩ :=
    exists_greenFunction hUopen hUpre he hρpos hρR' hball' hcoord' hKcomp hfront hne
  have hGzero : ∀ x ∈ frontier (coordBall e c R), G x = 0 := fun x hx => by
    simpa using hGfront hx
  have hkernel := eqOn_greenKernelCoord_of_greenFunction_properties he hR hball hGharm hGcl
    hGzero hlogb
  exact ⟨G, hGharm, hGcl, hGfront, hGnonneg, hGpos, hblow, hlogb, hkernel⟩

/-- The Green function of a coordinate ball, chosen from `exists_greenFunction_coordBall`. -/
noncomputable def greenFunctionCoordBall [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) : X → ℝ :=
  Classical.choose (exists_greenFunction_coordBall he hR hball)

/-- Specification of `greenFunctionCoordBall`, including agreement with `greenKernelCoord`. -/
theorem greenFunctionCoordBall_spec [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hball : Metric.closedBall c R ⊆ e.target) :
    HarmonicOnNhd (greenFunctionCoordBall he hR hball) (coordBall e c R \ {e.symm c}) ∧
      ContinuousOn (greenFunctionCoordBall he hR hball)
        (closure (coordBall e c R) \ {e.symm c}) ∧
      EqOn (greenFunctionCoordBall he hR hball) 0 (frontier (coordBall e c R)) ∧
      (∀ x ∈ coordBall e c R, 0 ≤ greenFunctionCoordBall he hR hball x) ∧
      (∀ x ∈ coordBall e c R, x ≠ e.symm c → 0 < greenFunctionCoordBall he hR hball x) ∧
      Tendsto (greenFunctionCoordBall he hR hball) (𝓝[≠] (e.symm c)) atTop ∧
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (e.symm c))
        (fun x => |greenFunctionCoordBall he hR hball x +
          (2 * Real.pi)⁻¹ * Real.log ‖e x - c‖|) ∧
      EqOn (greenFunctionCoordBall he hR hball) (greenKernelCoord e c R c)
        (closure (coordBall e c R) \ {e.symm c}) :=
  Classical.choose_spec (exists_greenFunction_coordBall he hR hball)

end TauCeti.RiemannSurface
