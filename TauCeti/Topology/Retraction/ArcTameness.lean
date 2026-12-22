/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.BranchTameRayGaps
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.JordanCurve.Path

/-!
# Tameness of arcs in surfaces, and the branch boundary ray without `harc`

The branch boundary ray theorem `exists_tameBoundaryRay_of_branch_of_arcTame` isolates the
arc-tameness hypothesis `harc`: every injective proper ray in a surface is locally flat at each
interior parameter.  This file proves that hypothesis using the plane Schoenflies theorem.

Given an arc in `ℂ` and an interior point `t₀`, the last exits `c < t₀ < d` from a small ball cut
out a subarc which, together with a circular arc, is a Jordan curve
(`exists_arc_jordanCurve`).  Schoenflies straightens it, and the Cayley transform sends the
circle to a line, yielding a slice chart.  Transporting to charts gives
`exists_sliceChart_of_injective_path`, and therefore `harc` for surfaces charted on `ℂ`.
For branches `Z ⊆ X` of an ambient surface, an interior parameter of a boundary-avoiding ray lies
in `interior Z`, so the ambient chart restricts to a chart on `↥Z`.  This yields
`exists_tameBoundaryRay_of_branch_of_manifold` without `harc`.

## Main results

* `exists_sliceChart_of_injective_arc`: arcs in `ℂ` are locally flat at interior parameters.
* `exists_sliceChart_of_injective_path` and `exists_sliceChart_of_injective_path_mem_interior`:
  local flatness of a simple proper ray, and of a ray in a subset at an interior point.
* `exists_tameBoundaryRay_of_branch_of_manifold`: the branch boundary tame ray from a ray with
  collar-normal germ, with no arc-tameness hypothesis.
-/

open Set Topology Filter Metric
open scoped unitInterval OnePoint

public section

namespace TauCeti

noncomputable section
/-! ## Exit parameters of a simple arc from a ball -/
private lemma exists_exit_parameters {α : ℝ → ℂ} {a b t0 : ℝ}
    (hab : a < b) (hat : a < t0) (htb : t0 < b)
    (hcont : ContinuousOn α (Icc a b)) (hinj : Set.InjOn α (Icc a b)) :
    ∃ c d r : ℝ, a ≤ c ∧ c < t0 ∧ t0 < d ∧ d ≤ b ∧ 0 < r ∧
      dist (α c) (α t0) = r ∧ dist (α d) (α t0) = r ∧
      (∀ t ∈ Icc c d, dist (α t) (α t0) ≤ r) ∧
      (∀ t ∈ Ioo c d, dist (α t) (α t0) < r) ∧
      (∀ t ∈ Icc c d, dist (α t) (α t0) = r → t = c ∨ t = d) := by
  have ha_in : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb_in : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have ht0_in : t0 ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hne_a : α a ≠ α t0 := fun h => (ne_of_lt hat) (hinj ha_in ht0_in h)
  have hne_b : α b ≠ α t0 := fun h => (ne_of_gt htb) (hinj hb_in ht0_in h)
  have hda : 0 < dist (α a) (α t0) := dist_pos.mpr hne_a
  have hdb : 0 < dist (α b) (α t0) := dist_pos.mpr hne_b
  let r : ℝ := min (dist (α a) (α t0)) (dist (α b) (α t0)) / 2
  have hr : 0 < r := by
    have : 0 < min (dist (α a) (α t0)) (dist (α b) (α t0)) := lt_min hda hdb
    dsimp [r]; linarith
  have hra : r < dist (α a) (α t0) := by
    have hmin : min (dist (α a) (α t0)) (dist (α b) (α t0)) ≤ dist (α a) (α t0) :=
      min_le_left _ _
    have _hpos : 0 < min (dist (α a) (α t0)) (dist (α b) (α t0)) := lt_min hda hdb
    dsimp [r]; linarith
  have hrb : r < dist (α b) (α t0) := by
    have hmin : min (dist (α a) (α t0)) (dist (α b) (α t0)) ≤ dist (α b) (α t0) :=
      min_le_right _ _
    have _hpos : 0 < min (dist (α a) (α t0)) (dist (α b) (α t0)) := lt_min hda hdb
    dsimp [r]; linarith
  let f : ℝ → ℝ := fun t => dist (α t) (α t0)
  have hfcont : ContinuousOn f (Icc a b) := by
    have hsub : ContinuousOn (fun t => α t - α t0) (Icc a b) := hcont.sub continuousOn_const
    have hnorm : ContinuousOn (fun t => ‖α t - α t0‖) (Icc a b) := hsub.norm
    simpa [f, dist_eq_norm] using hnorm
  have hf_at0 : f t0 = 0 := by simp [f]
  -- Left exit parameter: last point before `t0` at distance `r` from `α t0`.
  let S1 : Set ℝ := {t | t ∈ Icc a t0 ∧ f t = r}
  have hS1closed : IsClosed S1 := by
    have hsub : Icc a t0 ⊆ Icc a b := Icc_subset_Icc le_rfl (le_of_lt htb)
    have hclosed : IsClosed (Icc a t0 ∩ f ⁻¹' ({r} : Set ℝ)) :=
      (hfcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    simpa [S1, Set.inter_def] using hclosed
  have hS1ne : S1.Nonempty := by
    have hsub : Icc a t0 ⊆ Icc a b := Icc_subset_Icc le_rfl (le_of_lt htb)
    have hf' : ContinuousOn f (Icc a t0) := hfcont.mono hsub
    have hmem : r ∈ Icc (f t0) (f a) := by
      rw [hf_at0]
      exact ⟨hr.le, le_of_lt hra⟩
    obtain ⟨t, htI, hft⟩ := intermediate_value_Icc' (le_of_lt hat) hf' hmem
    exact ⟨t, htI, hft⟩
  have hS1bdd : BddAbove S1 := ⟨t0, fun t ht => ht.1.2⟩
  let c : ℝ := sSup S1
  have hcS1 : c ∈ S1 := hS1closed.csSup_mem hS1ne hS1bdd
  have hca : a ≤ c := hcS1.1.1
  have hct0le : c ≤ t0 := hcS1.1.2
  have hfc : f c = r := hcS1.2
  have hct0 : c < t0 := by
    refine lt_of_le_of_ne hct0le fun h => ?_
    rw [h, hf_at0] at hfc
    linarith
  have hleft_lt : ∀ t, c < t → t ≤ t0 → f t < r := by
    intro t hct hle
    by_contra hnot
    have hge : r ≤ f t := le_of_not_gt hnot
    rcases eq_or_lt_of_le hle with hEq | hlt
    · subst hEq
      rw [hf_at0] at hge
      linarith
    · have hsub : Icc t t0 ⊆ Icc a b := fun x hx =>
        ⟨le_trans hca (le_trans (le_of_lt hct) hx.1), le_trans hx.2 (le_of_lt htb)⟩
      have hf' : ContinuousOn f (Icc t t0) := hfcont.mono hsub
      have hmem : r ∈ Icc (f t0) (f t) := by
        rw [hf_at0]
        exact ⟨hr.le, hge⟩
      obtain ⟨s, hsI, hfs⟩ := intermediate_value_Icc' (le_of_lt hlt) hf' hmem
      have has : a ≤ s := le_trans hca (le_trans (le_of_lt hct) hsI.1)
      have hsS1 : s ∈ S1 := ⟨⟨has, hsI.2⟩, hfs⟩
      have hsle : s ≤ c := le_csSup hS1bdd hsS1
      linarith [hsI.1]
  -- Right exit parameter: first point after `t0` at distance `r` from `α t0`.
  let S2 : Set ℝ := {t | t ∈ Icc t0 b ∧ f t = r}
  have hS2closed : IsClosed S2 := by
    have hsub : Icc t0 b ⊆ Icc a b := Icc_subset_Icc (le_of_lt hat) le_rfl
    have hclosed : IsClosed (Icc t0 b ∩ f ⁻¹' ({r} : Set ℝ)) :=
      (hfcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    simpa [S2, Set.inter_def] using hclosed
  have hS2ne : S2.Nonempty := by
    have hsub : Icc t0 b ⊆ Icc a b := Icc_subset_Icc (le_of_lt hat) le_rfl
    have hf' : ContinuousOn f (Icc t0 b) := hfcont.mono hsub
    have hmem : r ∈ Icc (f t0) (f b) := by
      rw [hf_at0]
      exact ⟨hr.le, le_of_lt hrb⟩
    obtain ⟨t, htI, hft⟩ := intermediate_value_Icc (le_of_lt htb) hf' hmem
    exact ⟨t, htI, hft⟩
  have hS2bdd : BddBelow S2 := ⟨t0, fun t ht => ht.1.1⟩
  let d : ℝ := sInf S2
  have hdS2 : d ∈ S2 := hS2closed.csInf_mem hS2ne hS2bdd
  have ht0d : t0 ≤ d := hdS2.1.1
  have hdb : d ≤ b := hdS2.1.2
  have hfd : f d = r := hdS2.2
  have ht0d' : t0 < d := by
    refine lt_of_le_of_ne ht0d fun h => ?_
    rw [← h, hf_at0] at hfd
    linarith
  have hright_lt : ∀ t, t0 ≤ t → t < d → f t < r := by
    intro t hle htd
    by_contra hnot
    have hge : r ≤ f t := le_of_not_gt hnot
    rcases eq_or_lt_of_le hle with hEq | hlt
    · subst hEq
      rw [hf_at0] at hge
      linarith
    · have hsub : Icc t0 t ⊆ Icc a b := fun x hx =>
        ⟨le_trans (le_of_lt hat) hx.1, le_trans hx.2 (le_trans (le_of_lt htd) hdb)⟩
      have hf' : ContinuousOn f (Icc t0 t) := hfcont.mono hsub
      have hmem : r ∈ Icc (f t0) (f t) := by
        rw [hf_at0]
        exact ⟨hr.le, hge⟩
      obtain ⟨s, hsI, hfs⟩ := intermediate_value_Icc (le_of_lt hlt) hf' hmem
      have hsb : s ≤ b := le_trans hsI.2 (le_trans (le_of_lt htd) hdb)
      have hsS2 : s ∈ S2 := ⟨⟨hsI.1, hsb⟩, hfs⟩
      have hds : d ≤ s := csInf_le hS2bdd hsS2
      linarith [hsI.2]
  refine ⟨c, d, r, hca, hct0, ht0d', hdb, hr, by simpa [f] using hfc,
    by simpa [f] using hfd, ?_, ?_, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with hceq | hcgt
    · rw [← hceq]; simpa [f] using (le_of_eq hfc)
    · rcases eq_or_lt_of_le ht.2 with hdeq | hclt
      · rw [hdeq]; simpa [f] using (le_of_eq hfd)
      · rcases le_total t t0 with hle | hge
        · rcases eq_or_lt_of_le hle with hEq | _hlt
          · rw [hEq]; simpa using hr.le
          · exact le_of_lt (hleft_lt t hcgt hle)
        · rcases eq_or_lt_of_le hge with hEq | _hlt
          · rw [← hEq]; simpa using hr.le
          · exact le_of_lt (hright_lt t hge hclt)
  · intro t ht
    rcases le_total t t0 with hle | hge
    · rcases eq_or_lt_of_le hle with hEq | _hlt
      · rw [hEq]; simpa using hr
      · exact hleft_lt t ht.1 hle
    · rcases eq_or_lt_of_le hge with hEq | _hlt
      · rw [← hEq]; simpa using hr
      · exact hright_lt t hge ht.2
  · intro t ht hfr
    change dist (α t) (α t0) = r at hfr
    rcases le_total t t0 with hle | hge
    · have htS1 : t ∈ S1 := ⟨⟨le_trans hca ht.1, hle⟩, hfr⟩
      have hle' : t ≤ c := le_csSup hS1bdd htS1
      exact Or.inl (le_antisymm hle' ht.1)
    · have htS2 : t ∈ S2 := ⟨⟨hge, le_trans ht.2 hdb⟩, hfr⟩
      have hge' : d ≤ t := csInf_le hS2bdd htS2
      exact Or.inr (le_antisymm ht.2 hge')
/-! ## The auxiliary Jordan curve formed by the arc and a circular arc -/
private lemma exists_arc_jordanCurve {α : ℝ → ℂ} {a b t0 : ℝ}
    (hcont : ContinuousOn α (Icc a b)) (hinj : Set.InjOn α (Icc a b))
    {c d r : ℝ} (hca : a ≤ c) (hct0 : c < t0) (ht0d : t0 < d) (hdb : d ≤ b) (hr : 0 < r)
    (hfc : dist (α c) (α t0) = r) (hfd : dist (α d) (α t0) = r)
    (hle : ∀ t ∈ Icc c d, dist (α t) (α t0) ≤ r)
    (hlt : ∀ t ∈ Ioo c d, dist (α t) (α t0) < r)
    (heq : ∀ t ∈ Icc c d, dist (α t) (α t0) = r → t = c ∨ t = d) :
    ∃ C : Set ℂ, IsJordanCurve C ∧ α '' Icc c d ⊆ C ∧ C ⊆ closedBall (α t0) r ∧
      α t0 ∈ C ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < r → C ∩ ball (α t0) ρ ⊆ α '' Icc c d) := by
  have hcd : c < d := lt_trans hct0 ht0d
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hcd_sub : Icc c d ⊆ Icc a b := fun x hx => ⟨le_trans hca hx.1, le_trans hx.2 hdb⟩
  -- The affine reparametrization of the arc on `Icc c d`.
  let g : ℝ → ℂ := fun t => α (c + (d - c) * t)
  have hlin_cont : ContinuousOn (fun t : ℝ => c + (d - c) * t) (Icc 0 1) := by fun_prop
  have hlin_maps : MapsTo (fun t : ℝ => c + (d - c) * t) (Icc 0 1) (Icc c d) := by
    intro t ht
    constructor
    · nlinarith [ht.1, hdc]
    · nlinarith [ht.2, hdc]
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hcont.mono hcd_sub).comp hlin_cont hlin_maps
  have hg0 : g 0 = α c := by simp [g]
  have hg1 : g 1 = α d := by dsimp [g]; congr 1; ring
  let γ : Path (α c) (α d) := Path.ofLine hg_cont hg0 hg1
  have hγ_apply : ∀ t : I, γ t = α (c + (d - c) * (t : ℝ)) := fun _ => rfl
  have haff : ∀ u : I, c + (d - c) * (u : ℝ) ∈ Icc c d := fun u => hlin_maps u.property
  have hγ_inj : Function.Injective γ := by
    intro s t hst
    rw [hγ_apply, hγ_apply] at hst
    have harg : c + (d - c) * (s : ℝ) = c + (d - c) * (t : ℝ) :=
      hinj (hcd_sub (haff s)) (hcd_sub (haff t)) hst
    have hstval : (s : ℝ) = (t : ℝ) := by nlinarith
    exact Subtype.ext hstval
  have hγ_sub : range γ ⊆ α '' Icc c d := by
    rintro y ⟨u, rfl⟩
    exact ⟨c + (d - c) * (u : ℝ), haff u, rfl⟩
  have hα_mem_range : ∀ t ∈ Icc c d, α t ∈ range γ := by
    intro t ht
    have hu_mem : (t - c) / (d - c) ∈ Icc 0 1 := by
      constructor
      · exact div_nonneg (by linarith [ht.1]) hdc.le
      · rw [div_le_one hdc]
        linarith [ht.2]
    let u : I := ⟨(t - c) / (d - c), hu_mem⟩
    refine ⟨u, ?_⟩
    rw [hγ_apply]
    congr 1
    dsimp [u]
    field_simp [ne_of_gt hdc]
    ring
  -- A path in the circle of radius `r` joining the two exit points.
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hpc : IsPathConnected (sphere (α t0) r) :=
    isPathConnected_sphere (E := ℂ) hrank (α t0) hr.le
  have hc_sph : α c ∈ sphere (α t0) r := by
    rw [mem_sphere]
    simpa [dist_comm] using hfc
  have hd_sph : α d ∈ sphere (α t0) r := by
    rw [mem_sphere]
    simpa [dist_comm] using hfd
  have hjoined : JoinedIn (sphere (α t0) r) (α c) (α d) :=
    hpc.joinedIn (α c) hc_sph (α d) hd_sph
  let δ0 : Path (α c) (α d) := hjoined.somePath
  have hδ0_mem : ∀ t, δ0 t ∈ sphere (α t0) r := fun t => hjoined.somePath_mem t
  have hne_cd : α c ≠ α d := by
    intro h
    have hcd_eq : c = d := hinj (hcd_sub ⟨le_rfl, hcd.le⟩) (hcd_sub ⟨hcd.le, le_rfl⟩) h
    linarith
  obtain ⟨δ, hδ_inj, hδ_sub⟩ := Path.exists_injective_path δ0 hne_cd
  have hδ_sph : range δ ⊆ sphere (α t0) r := by
    intro y hy
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨s, hs⟩ := hδ_sub (mem_range_self t)
    rw [← hs]
    exact hδ0_mem s
  have hmeet : range γ ∩ range δ = ({α c, α d} : Set ℂ) := by
    apply Subset.antisymm
    · rintro y ⟨hyγ, hyδ⟩
      obtain ⟨t, ht, rfl⟩ := hγ_sub hyγ
      have hmem_sph : α t ∈ sphere (α t0) r := hδ_sph hyδ
      rw [mem_sphere] at hmem_sph
      have hdist : dist (α t) (α t0) = r := by simpa [dist_comm] using hmem_sph
      rcases heq t ht hdist with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨hα_mem_range c ⟨le_rfl, hcd.le⟩, ⟨0, Path.source δ⟩⟩
      · exact ⟨hα_mem_range d ⟨hcd.le, le_rfl⟩, ⟨1, Path.target δ⟩⟩
  let C : Set ℂ := range γ ∪ range δ
  have hC : IsJordanCurve C :=
    isJordanCurve_range_union_range_of_inter_eq_pair hγ_inj hδ_inj hmeet
  refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    exact Or.inl (hα_mem_range t ht)
  · rintro y (hy | hy)
    · obtain ⟨t, ht, rfl⟩ := hγ_sub hy
      exact mem_closedBall.mpr (hle t ht)
    · have hsph := hδ_sph hy
      rw [mem_sphere] at hsph
      exact mem_closedBall.mpr (le_of_eq (by simpa [dist_comm] using hsph))
  · left
    exact hα_mem_range t0 ⟨hct0.le, ht0d.le⟩
  · intro ρ _hρ0 hρr
    rintro y ⟨hyC, hyball⟩
    rcases hyC with hyγ | hyδ
    · obtain ⟨t, ht, rfl⟩ := hγ_sub hyγ
      exact ⟨t, ht, rfl⟩
    · exfalso
      have hball : dist y (α t0) < ρ := by
        simpa [mem_ball, dist_comm] using hyball
      have hsph := hδ_sph hyδ
      rw [mem_sphere] at hsph
      have _hdist : dist y (α t0) = r := by simpa [dist_comm] using hsph
      linarith
/-! ## The Cayley transform of a circle to a line -/
private def circleToLine (w u : ℂ) : ℂ :=
  Complex.I * ((u + w) / (u - w))

private lemma circleToLine_im_eq_zero_iff {w u : ℂ} (hw : ‖w‖ = 1) (hu : u ≠ w) :
    (circleToLine w u).im = 0 ↔ ‖u‖ = 1 := by
  have hden : 0 < Complex.normSq (u - w) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hu)
  have hre : (circleToLine w u).im =
      (Complex.normSq u - Complex.normSq w) / Complex.normSq (u - w) := by
    unfold circleToLine
    rw [Complex.I_mul_im, Complex.div_re]
    rw [← add_div]
    congr 1
    rw [Complex.normSq_apply u, Complex.normSq_apply w]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hw1 : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw]
    norm_num
  rw [hre]
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h | h
    · have hn : Complex.normSq u = 1 := by linarith
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        exact hn
      rcases sq_eq_one_iff.mp hsq with h' | h'
      · exact h'
      · exfalso
        linarith [norm_nonneg u]
    · exact absurd h hden.ne'
  · intro hu1
    have hu1' : Complex.normSq u = 1 := by
      rw [Complex.normSq_eq_norm_sq, hu1]
      norm_num
    rw [hu1', hw1, sub_self, zero_div]

private noncomputable def cayleyOp (w : ℂ) (hw : w ≠ 0) : OpenPartialHomeomorph ℂ ℂ where
  toFun u := circleToLine w u
  invFun v := w * ((v + Complex.I) / (v - Complex.I))
  source := {u | u ≠ w}
  target := {v | v ≠ Complex.I}
  map_source' := by
    intro u hu
    change circleToLine w u ≠ Complex.I
    intro h
    have h' : Complex.I * ((u + w) / (u - w)) = Complex.I * 1 := by
      simpa [circleToLine] using h
    have hratio : (u + w) / (u - w) = 1 := mul_left_cancel₀ Complex.I_ne_zero h'
    have huw : u - w ≠ 0 := sub_ne_zero.mpr hu
    field_simp [huw] at hratio
    have hw_eq : w = -w := by
      have := congrArg (fun z : ℂ => z - u) hratio
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    have h2w : (2 : ℂ) * w = 0 := by linear_combination hw_eq
    have hw0 : w = 0 := (mul_eq_zero.mp h2w).resolve_left (by norm_num)
    exact hw hw0
  map_target' := by
    intro v hv
    change w * ((v + Complex.I) / (v - Complex.I)) ≠ w
    intro h
    have h' : w * ((v + Complex.I) / (v - Complex.I)) = w * 1 := by simpa using h
    have hratio : (v + Complex.I) / (v - Complex.I) = 1 := mul_left_cancel₀ hw h'
    have hvi : v - Complex.I ≠ 0 := sub_ne_zero.mpr hv
    field_simp [hvi] at hratio
    have : Complex.I = -Complex.I := by
      have := congrArg (fun z : ℂ => z - v) hratio
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination this
    exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) h2I
  left_inv' := by
    intro u hu
    have huw : u - w ≠ 0 := sub_ne_zero.mpr hu
    change w * ((circleToLine w u + Complex.I) / (circleToLine w u - Complex.I)) = u
    unfold circleToLine
    field_simp [hw, huw]
    ring
  right_inv' := by
    intro v hv
    have hvi : v - Complex.I ≠ 0 := sub_ne_zero.mpr hv
    change circleToLine w (w * ((v + Complex.I) / (v - Complex.I))) = v
    unfold circleToLine
    field_simp [hw, hvi]
    ring
  open_source := isOpen_ne
  open_target := isOpen_ne
  continuousOn_toFun := by
    have hcont : ContinuousOn (fun u : ℂ => Complex.I * ((u + w) / (u - w))) {u | u ≠ w} := by
      have hnum : ContinuousOn (fun u : ℂ => u + w) {u | u ≠ w} := by fun_prop
      have hden : ContinuousOn (fun u : ℂ => u - w) {u | u ≠ w} := by fun_prop
      exact continuousOn_const.mul (hnum.div hden (fun u hu => sub_ne_zero.mpr hu))
    simpa [circleToLine] using hcont
  continuousOn_invFun := by
    have hcont : ContinuousOn
        (fun v : ℂ => w * ((v + Complex.I) / (v - Complex.I))) {v | v ≠ Complex.I} := by
      have hnum : ContinuousOn (fun v : ℂ => v + Complex.I) {v | v ≠ Complex.I} := by fun_prop
      have hden : ContinuousOn (fun v : ℂ => v - Complex.I) {v | v ≠ Complex.I} := by fun_prop
      exact continuousOn_const.mul (hnum.div hden (fun v hv => sub_ne_zero.mpr hv))
    exact hcont
/-! ## Local flatness of a simple arc in the plane -/
theorem exists_sliceChart_of_injective_arc {α : ℝ → ℂ} {a b t0 : ℝ}
    (hab : a < b) (hat : a < t0) (htb : t0 < b)
    (hcont : ContinuousOn α (Icc a b)) (hinj : Set.InjOn α (Icc a b)) :
    ∃ (φ : OpenPartialHomeomorph ℂ (ℝ × ℝ)) (ρ : ℝ),
      0 < ρ ∧ φ.source = ball (α t0) ρ ∧
      IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (α '' Icc a b) := by
  obtain ⟨c, d, r, hca, hct0, ht0d, hdb, hr, hfc, hfd, hle, hlt, heq⟩ :=
    exists_exit_parameters hab hat htb hcont hinj
  obtain ⟨C, hC, harcC, _hCball, _ht0C, hCball_sub⟩ :=
    exists_arc_jordanCurve hcont hinj hca hct0 ht0d hdb hr hfc hfd hle hlt heq
  have hcd : c < d := lt_trans hct0 ht0d
  -- A small ball around `α t0` meeting the arc only in the exit subarc `[c, d]`.
  have hKsub : Icc a c ∪ Icc d b ⊆ Icc a b := by
    intro t ht
    rcases ht with ht | ht
    · exact ⟨ht.1, le_trans ht.2 (le_trans hct0.le (le_trans ht0d.le hdb))⟩
    · exact ⟨le_trans (le_trans hca hct0.le) (le_trans ht0d.le ht.1), ht.2⟩
  have hKcont : ContinuousOn (fun t : ℝ => dist (α t) (α t0)) (Icc a c ∪ Icc d b) := by
    have hsub : ContinuousOn (fun t : ℝ => α t - α t0) (Icc a c ∪ Icc d b) :=
      (hcont.mono hKsub).sub continuousOn_const
    simpa [dist_eq_norm] using hsub.norm
  have hKpos : ∀ t ∈ Icc a c ∪ Icc d b, (0 : ℝ) < dist (α t) (α t0) := by
    intro t ht
    apply dist_pos.mpr
    intro h
    have htI : t ∈ Icc a b := hKsub ht
    have ht_eq : t = t0 := hinj htI ⟨hat.le, htb.le⟩ h
    rcases ht with ht | ht
    · linarith [ht.2, ht_eq]
    · linarith [ht.1, ht_eq]
  obtain ⟨δ0, hδ0pos, hδ0le⟩ :=
    (isCompact_Icc.union isCompact_Icc).exists_forall_le' hKcont (a := (0 : ℝ)) hKpos
  let ρ : ℝ := min δ0 r / 2
  have hρ : 0 < ρ := by
    have := lt_min hδ0pos hr
    dsimp [ρ]; linarith
  have hρr : ρ < r := by
    have hmin : min δ0 r ≤ r := min_le_right _ _
    have _hpos : 0 < min δ0 r := lt_min hδ0pos hr
    dsimp [ρ]; linarith
  have hρδ : ρ < δ0 := by
    have hmin : min δ0 r ≤ δ0 := min_le_left _ _
    have _hpos : 0 < min δ0 r := lt_min hδ0pos hr
    dsimp [ρ]; linarith
  have hsep : ∀ t ∈ Icc a b, t ∉ Icc c d → ρ ≤ dist (α t) (α t0) := by
    intro t ht hnot
    have htK : t ∈ Icc a c ∪ Icc d b := by
      rcases lt_or_ge t c with htc | htc
      · exact Or.inl ⟨ht.1, htc.le⟩
      · have hdt : d ≤ t := by
          by_contra hdtnot
          exact hnot ⟨htc, (lt_of_not_ge hdtnot).le⟩
        exact Or.inr ⟨hdt, ht.2⟩
    have := hδ0le t htK
    linarith
  -- The Schoenflies homeomorphism and the Cayley chart on the unit circle.
  obtain ⟨e, he, -, -⟩ := hC.exists_homeomorph_image_sphere
  let w : ℂ := e.symm (α c)
  have hαcC : α c ∈ C := harcC ⟨c, ⟨le_rfl, hcd.le⟩, rfl⟩
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
    rw [← he] at hαcC
    obtain ⟨u, hu, hEq⟩ := hαcC
    have hwu : w = u := by
      dsimp [w]
      rw [← hEq, Homeomorph.symm_apply_apply]
    rwa [hwu]
  have hw_norm : ‖w‖ = 1 := by
    simpa [mem_sphere_zero_iff_norm] using hw_sph
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    norm_num at hw_norm
  let hOp : OpenPartialHomeomorph ℂ ℂ :=
    (Homeomorph.toOpenPartialHomeomorph e.symm).trans (cayleyOp w hw_ne)
  have hOp_source : hOp.source = {z : ℂ | e.symm z ≠ w} := by
    ext z
    have hdef : hOp = (Homeomorph.toOpenPartialHomeomorph e.symm).trans
        (cayleyOp w hw_ne) := rfl
    rw [hdef, OpenPartialHomeomorph.trans_source]
    simp only [Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_univ,
      true_and, mem_preimage]
    change e.symm z ∈ (cayleyOp w hw_ne).source ↔ e.symm z ≠ w
    rfl
  have hOp_apply : ∀ z ∈ hOp.source,
      hOp z = circleToLine w (e.symm z) := by
    intro z _hz
    change circleToLine w (e.symm z) = circleToLine w (e.symm z)
    rfl
  let φ0 : OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
    hOp.transHomeomorph Complex.equivRealProdCLM.toHomeomorph
  have hφ0_source : φ0.source = hOp.source := by
    rfl
  have hφ0_apply : ∀ z ∈ hOp.source,
      φ0 z = ((hOp z).re, (hOp z).im) := by
    intro z _hz
    -- `transHomeomorph` composes with the homeomorphism `ℂ ≃ₜ ℝ × ℝ`
    have hcoe : ⇑(Complex.equivRealProdCLM.toHomeomorph) = Complex.equivRealProdCLM :=
      ContinuousLinearEquiv.coe_toHomeomorph _
    calc φ0 z = Complex.equivRealProdCLM.toHomeomorph (hOp z) := rfl
      _ = Complex.equivRealProdCLM (hOp z) := by rw [hcoe]
      _ = ((hOp z).re, (hOp z).im) := Complex.equivRealProdCLM_apply _
  have hball_sub : ball (α t0) ρ ⊆ φ0.source := by
    intro z hz
    rw [hφ0_source, hOp_source]
    intro hzw
    have hz_eq : z = α c := by
      have := congrArg e hzw
      simpa [w] using this
    have hzlt : dist z (α t0) < ρ := by
      simpa [mem_ball, dist_comm] using hz
    have hzeq : dist z (α t0) = r := by
      rw [hz_eq]
      simpa [dist_comm] using hfc
    linarith
  let φ : OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
    φ0.restrOpen (ball (α t0) ρ) Metric.isOpen_ball
  have hφ_source : φ.source = ball (α t0) ρ := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_right.mpr hball_sub
  refine ⟨φ, ρ, hρ, hφ_source, ?_⟩
  rw [isSliceChart_iff]
  intro z hz
  rw [hφ_source] at hz
  have hz_ball : dist z (α t0) < ρ := by
    simpa [mem_ball, dist_comm] using hz
  have hzφ0 : z ∈ φ0.source := hball_sub hz
  have hzop : z ∈ hOp.source := by rwa [← hφ0_source]
  have hzu : e.symm z ≠ w := by
    intro h
    rw [hOp_source] at hzop
    exact hzop h
  have hφz : φ z = ((hOp z).re, (hOp z).im) := by
    change φ0 z = _
    exact hφ0_apply z hzop
  have hslice_iff : φ z ∈ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ↔ (hOp z).im = 0 := by
    rw [hφz]
    simp
  have him_iff : (hOp z).im = 0 ↔ ‖e.symm z‖ = 1 := by
    rw [hOp_apply z hzop]
    exact circleToLine_im_eq_zero_iff hw_norm hzu
  have hsphere_iff : ‖e.symm z‖ = 1 ↔ z ∈ C := by
    constructor
    · intro h1
      have hmem : e.symm z ∈ sphere (0 : ℂ) 1 := by
        simpa [mem_sphere_zero_iff_norm] using h1
      have hzC : e (e.symm z) ∈ e '' sphere (0 : ℂ) 1 := ⟨e.symm z, hmem, rfl⟩
      rw [he] at hzC
      simpa using hzC
    · intro hzC
      rw [← he] at hzC
      obtain ⟨u, hu, hEq⟩ := hzC
      have : e.symm z = u := by rw [← hEq, Homeomorph.symm_apply_apply]
      rw [this]
      simpa [mem_sphere_zero_iff_norm] using hu
  have hC_iff : z ∈ C ↔ z ∈ α '' Icc a b := by
    constructor
    · intro hzC
      have hzcd : z ∈ α '' Icc c d := hCball_sub ρ hρ hρr ⟨hzC, by
        rw [mem_ball]
        simpa [dist_comm] using hz_ball⟩
      obtain ⟨t, ht, rfl⟩ := hzcd
      exact ⟨t, ⟨hca.trans ht.1, ht.2.trans hdb⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htcd : t ∈ Icc c d
      · exact harcC ⟨t, htcd, rfl⟩
      · exfalso
        have hge := hsep t ht htcd
        linarith
  rw [hslice_iff, him_iff, hsphere_iff, hC_iff]
/-! ## Choosing a parameter interval inside an open set of the ray domain -/
private lemma exists_Icc_subset_of_isOpen {U : Set ↥(Ico (0 : ℝ) 1)} (hU : IsOpen U)
    {t0 : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) 1)
    (hUt0 : (⟨t0, ⟨ht0.1.le, ht0.2⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈ U) :
    ∃ a b : ℝ, 0 < a ∧ a < t0 ∧ t0 < b ∧ b < 1 ∧
      ∀ t : ℝ, t ∈ Icc a b → ∀ ht : t ∈ Ico (0 : ℝ) 1, (⟨t, ht⟩ : ↥(Ico (0 : ℝ) 1)) ∈ U := by
  obtain ⟨V, hVopen, hUV⟩ :=
    isOpen_induced_iff (f := (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ)).mp hU
  have ht0V : t0 ∈ V := by
    have : (⟨t0, ⟨ht0.1.le, ht0.2⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈
        (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) ⁻¹' V := by
      rw [hUV]
      exact hUt0
    simpa using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen t0 ht0V
  let δ : ℝ := min ε (min (t0 / 2) ((1 - t0) / 2))
  have hδ : 0 < δ := by
    have h1 : 0 < t0 / 2 := by linarith [ht0.1]
    have h2 : 0 < (1 - t0) / 2 := by linarith [ht0.2]
    exact lt_min hε (lt_min h1 h2)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ t0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (1 - t0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t0 - δ / 2, t0 + δ / 2, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · intro t ht htIco
    have htV : t ∈ V := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : t0 - δ / 2 ≤ t := ht.1
      have h2 : t ≤ t0 + δ / 2 := ht.2
      have : |t - t0| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hmem : (⟨t, htIco⟩ : ↥(Ico (0 : ℝ) 1)) ∈
        (Subtype.val : ↥(Ico (0 : ℝ) 1) → ℝ) ⁻¹' V := by
      exact htV
    rw [hUV] at hmem
    exact hmem
/-! ## Local flatness of a simple proper ray in a surface -/
theorem exists_sliceChart_of_injective_path_of_chart {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [WeaklyLocallyCompactSpace Z]
    {p : Z} (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ)
    (t0 : ↥(Ioo (0 : ℝ) 1)) (c : OpenPartialHomeomorph Z ℂ)
    (hc : rhoOfInjectivePath (Z := Z) (p := p) γ hγ
        ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩ ∈ c.source) :
    ∃ φ : OpenPartialHomeomorph Z (ℝ × ℝ),
      rhoOfInjectivePath (Z := Z) (p := p) γ hγ
          ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩ ∈ φ.source ∧
        IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
          (range (rhoOfInjectivePath (Z := Z) (p := p) γ hγ)) := by
  let ρ : ↥(Ico (0 : ℝ) 1) → Z := rhoOfInjectivePath (Z := Z) (p := p) γ hγ
  have hcontρ : Continuous ρ := continuous_rhoOfInjectivePath γ hγ
  have hinjρ : Function.Injective ρ := injective_rhoOfInjectivePath γ hγ
  have hesc := escapes_rhoOfInjectivePath γ hγ
  let t0' : ↥(Ico (0 : ℝ) 1) := ⟨t0.val, ⟨t0.property.1.le, t0.property.2⟩⟩
  let z0 : Z := ρ t0'
  have hz0src : z0 ∈ c.source := by simpa [z0, t0'] using hc
  -- A parameter interval around `t0` on which the ray stays in the chart source.
  let U : Set ↥(Ico (0 : ℝ) 1) := {t | ρ t ∈ c.source}
  have hUopen : IsOpen U := c.open_source.preimage hcontρ
  have hUt0 : t0' ∈ U := hz0src
  obtain ⟨a, b, ha0, hat0, ht0b, hb1, hIccU⟩ :=
    exists_Icc_subset_of_isOpen hUopen t0.property hUt0
  have hab : a < b := lt_trans hat0 ht0b
  have hIccIoo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
  -- A total lift of the finite ray to `ℝ`, agreeing with `ρ` near `t0`.
  let ρbar : ℝ → Z := fun s =>
    if hs : s ∈ Ioo (0 : ℝ) 1 then ρ ⟨s, ⟨hs.1.le, hs.2⟩⟩ else p
  have hρbar_eq : ∀ s : ℝ, ∀ hs : s ∈ Ioo (0 : ℝ) 1,
      ρbar s = ρ ⟨s, ⟨hs.1.le, hs.2⟩⟩ := by
    intro s hs
    change (if h : s ∈ Ioo (0 : ℝ) 1 then ρ ⟨s, ⟨h.1.le, h.2⟩⟩ else p) =
      ρ ⟨s, ⟨hs.1.le, hs.2⟩⟩
    rw [dite_eq_left hs]
  have hρbar_cont : ContinuousOn ρbar (Ioo (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous
        (fun s : ↥(Ioo (0 : ℝ) 1) => (⟨(s : ℝ), ⟨s.property.1.le, s.property.2⟩⟩ :
          ↥(Ico (0 : ℝ) 1))) := by
      exact Continuous.subtype_mk continuous_subtypeVal
        (fun s => ⟨s.property.1.le, s.property.2⟩)
    have hcomp := hcontρ.comp hmap
    convert hcomp using 1
    funext s
    exact hρbar_eq (s : ℝ) s.property
  let α : ℝ → ℂ := fun s => c (ρbar s)
  have hmaps : MapsTo ρbar (Icc a b) c.source := by
    intro s hs
    have hsIoo := hIccIoo hs
    have hsIco : s ∈ Ico (0 : ℝ) 1 := ⟨hsIoo.1.le, hsIoo.2⟩
    rw [hρbar_eq s hsIoo]
    exact hIccU s hs hsIco
  have hα_cont : ContinuousOn α (Icc a b) :=
    c.continuousOn.comp (hρbar_cont.mono hIccIoo) hmaps
  have hα_inj : Set.InjOn α (Icc a b) := by
    intro s hs t ht hst
    have hsIoo := hIccIoo hs
    have htIoo := hIccIoo ht
    have hρbar_eq' : ρbar s = ρbar t := c.injOn (hmaps hs) (hmaps ht) hst
    rw [hρbar_eq s hsIoo, hρbar_eq t htIoo] at hρbar_eq'
    exact congrArg Subtype.val (hinjρ hρbar_eq')
  obtain ⟨φ0, ρ0, hρ0pos, hφ0_source, hφ0_slice⟩ :=
    exists_sliceChart_of_injective_arc hab hat0 ht0b hα_cont hα_inj
  have hαt0 : α t0 = c z0 := by
    have ht0Ioo : (t0 : ℝ) ∈ Ioo (0 : ℝ) 1 := t0.property
    have h1 : ρbar (t0 : ℝ) = z0 := by
      rw [hρbar_eq (t0 : ℝ) ht0Ioo]
    simp [α, h1]
  have hφ0_source' : φ0.source = ball (c z0) ρ0 := by
    rw [hφ0_source, hαt0]
  -- The part of the ray outside the local parameter interval.
  let bad : Set Z :=
    ρ '' {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ a} ∪
      ρ '' {t : ↥(Ico (0 : ℝ) 1) | b ≤ (t : ℝ)}
  have hpref_compact : IsCompact {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ a} := by
    have hset : {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ a} =
        {t : ↥(Ico (0 : ℝ) 1) | (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ a} := by
      ext t
      constructor
      · intro h
        exact ⟨t.property.1, h⟩
      · intro h
        exact h.2
    rw [hset]
    exact isCompact_param_Icc le_rfl (lt_trans hat0 (lt_trans ht0b hb1))
  have hpref_closed : IsClosed (ρ '' {t : ↥(Ico (0 : ℝ) 1) | (t : ℝ) ≤ a}) :=
    (hpref_compact.image hcontρ).isClosed
  have hb0 : 0 < b := lt_trans ha0 (lt_trans hat0 ht0b)
  have htail_closed : IsClosed (ρ '' {t : ↥(Ico (0 : ℝ) 1) | b ≤ (t : ℝ)}) :=
    isClosed_range_tail_of_escapes hcontρ hesc hb0
  have hbad_closed : IsClosed bad := hpref_closed.union htail_closed
  have hz0_not_bad : z0 ∉ bad := by
    intro h
    rcases h with hpref | htail
    · obtain ⟨t, ht, hEq⟩ := hpref
      have hEq' : ρ t = ρ t0' := by simpa [z0] using hEq
      have hval : (t : ℝ) = t0 := congrArg Subtype.val (hinjρ hEq')
      change (t : ℝ) ≤ a at ht
      linarith [ht, hval, hat0]
    · obtain ⟨t, ht, hEq⟩ := htail
      have hEq' : ρ t = ρ t0' := by simpa [z0] using hEq
      have hval : (t : ℝ) = t0 := congrArg Subtype.val (hinjρ hEq')
      change b ≤ (t : ℝ) at ht
      linarith [ht, hval, ht0b]
  -- A small ball in the chart around `c z0` avoiding the rest of the ray.
  have hopen_src : IsOpen (c.source \ bad) := c.open_source.sdiff hbad_closed
  have hopen_img : IsOpen (c '' (c.source \ bad)) :=
    c.isOpen_image_of_subset_source hopen_src Set.sdiff_subset
  have hcz0_mem : c z0 ∈ c '' (c.source \ bad) :=
    ⟨z0, ⟨hz0src, hz0_not_bad⟩, rfl⟩
  obtain ⟨ε, hεpos, hballε⟩ := Metric.isOpen_iff.mp hopen_img (c z0) hcz0_mem
  let ρ1 : ℝ := min ρ0 ε / 2
  have hρ1pos : 0 < ρ1 := by
    have := lt_min hρ0pos hεpos
    dsimp [ρ1]; linarith
  have hρ1ρ0 : ρ1 < ρ0 := by
    have hmin : min ρ0 ε ≤ ρ0 := min_le_left _ _
    have _hpos : 0 < min ρ0 ε := lt_min hρ0pos hεpos
    dsimp [ρ1]; linarith
  have hρ1ε : ρ1 < ε := by
    have hmin : min ρ0 ε ≤ ε := min_le_right _ _
    have _hpos : 0 < min ρ0 ε := lt_min hρ0pos hεpos
    dsimp [ρ1]; linarith
  let V : Set ℂ := ball (c z0) ρ1
  have hV_sub_source : V ⊆ c '' (c.source \ bad) := by
    intro z hz
    apply hballε
    have hzlt : dist z (c z0) < ρ1 := by simpa [V, mem_ball, dist_comm] using hz
    rw [Metric.mem_ball]
    exact lt_trans hzlt hρ1ε
  have hV_sub_φ0 : V ⊆ φ0.source := by
    intro z hz
    rw [hφ0_source']
    have hzlt : dist z (c z0) < ρ1 := by simpa [V, mem_ball, dist_comm] using hz
    rw [Metric.mem_ball]
    exact lt_trans hzlt hρ1ρ0
  let φℂ : OpenPartialHomeomorph ℂ (ℝ × ℝ) := φ0.restrOpen V Metric.isOpen_ball
  have hφℂ_source : φℂ.source = V := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_right.mpr hV_sub_φ0
  let φZ : OpenPartialHomeomorph Z (ℝ × ℝ) := c.trans φℂ
  have hφZ_source : φZ.source = {z : Z | z ∈ c.source ∧ c z ∈ V} := by
    ext z
    change z ∈ (c.trans φℂ).source ↔ z ∈ c.source ∧ c z ∈ V
    rw [OpenPartialHomeomorph.trans_source, hφℂ_source]
    simp [Set.mem_preimage]
  have hz0V : c z0 ∈ V := by
    rw [mem_ball]
    simpa [dist_comm] using hρ1pos
  refine ⟨φZ, ?_, ?_⟩
  · rw [hφZ_source]
    exact ⟨hz0src, hz0V⟩
  · rw [isSliceChart_iff]
    intro z hz
    rw [hφZ_source] at hz
    obtain ⟨hzc, hzV⟩ := hz
    have hφZ_apply : φZ z = φ0 (c z) := by
      simp [φZ, φℂ, OpenPartialHomeomorph.restrOpen]
    have hczφ0 : c z ∈ φ0.source := hV_sub_φ0 hzV
    have hslice_iff : φZ z ∈ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ↔
        c z ∈ α '' Icc a b := by
      rw [hφZ_apply]
      exact (hφ0_slice.mem_iff hczφ0).symm
    have hz_not_bad : z ∉ bad := by
      have hmem := hV_sub_source hzV
      obtain ⟨y, ⟨hyc, hybad⟩, hEq⟩ := hmem
      have hyz : y = z := c.injOn hyc hzc hEq
      rwa [hyz] at hybad
    have hrange_iff : z ∈ range ρ ↔ c z ∈ α '' Icc a b := by
      constructor
      · rintro ⟨t, rfl⟩
        have htIcc : (t : ℝ) ∈ Icc a b := by
          by_contra hnot
          have hnot' : (t : ℝ) < a ∨ b < (t : ℝ) := by
            simp only [mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with h | h
            · exact Or.inl h
            · exact Or.inr h
          rcases hnot' with hlt | hgt
          · apply hz_not_bad
            exact Or.inl ⟨t, hlt.le, rfl⟩
          · apply hz_not_bad
            exact Or.inr ⟨t, hgt.le, rfl⟩
        have htIco : (t : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨t.property.1, t.property.2⟩
        refine ⟨(t : ℝ), htIcc, ?_⟩
        have hαρ : α (t : ℝ) = c (ρ t) := by
          have h1 : ρbar (t : ℝ) = ρ ⟨(t : ℝ), htIco⟩ := hρbar_eq _ (hIccIoo htIcc)
          have h2 : (⟨(t : ℝ), htIco⟩ : ↥(Ico (0 : ℝ) 1)) = t := Subtype.ext rfl
          simp [α, h1, h2]
        exact hαρ
      · rintro ⟨s, hs, hEq⟩
        have hsIoo := hIccIoo hs
        have hsIco : s ∈ Ico (0 : ℝ) 1 := ⟨hsIoo.1.le, hsIoo.2⟩
        have hρbar : ρbar s = ρ ⟨s, hsIco⟩ := hρbar_eq s hsIoo
        have hcs : c (ρ ⟨s, hsIco⟩) = c z := by
          rw [← hρbar]; exact hEq
        have hρsrc : ρ ⟨s, hsIco⟩ ∈ c.source := hIccU s hs hsIco
        have hEq2 : ρ ⟨s, hsIco⟩ = z := c.injOn hρsrc hzc hcs
        exact ⟨⟨s, hsIco⟩, hEq2⟩
    rw [hslice_iff, hrange_iff]

theorem exists_sliceChart_of_injective_path {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [WeaklyLocallyCompactSpace Z] [ChartedSpace ℂ Z]
    {p : Z} (γ : Path (p : OnePoint Z) ∞) (hγ : Function.Injective γ)
    (t0 : ↥(Ioo (0 : ℝ) 1)) :
    ∃ φ : OpenPartialHomeomorph Z (ℝ × ℝ),
      rhoOfInjectivePath (Z := Z) (p := p) γ hγ
          ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩ ∈ φ.source ∧
        IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
          (range (rhoOfInjectivePath (Z := Z) (p := p) γ hγ)) :=
  exists_sliceChart_of_injective_path_of_chart γ hγ t0
    (chartAt ℂ (rhoOfInjectivePath (Z := Z) (p := p) γ hγ
      ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩))
    (mem_chart_source ℂ _)
/-! ## A chart on a subspace at an interior point -/
private lemma exists_chart_at_interior {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Z : Set X} {z0 : X} (hz0 : z0 ∈ interior Z) :
    ∃ cZ : OpenPartialHomeomorph ↥Z ℂ,
      (⟨z0, interior_subset hz0⟩ : ↥Z) ∈ cZ.source ∧
      (∀ z : ↥Z, z ∈ cZ.source → cZ z = chartAt ℂ z0 (z : X)) ∧
      (∀ z : ↥Z, z ∈ cZ.source → (z : X) ∈ interior Z) := by
  classical
  let cX : OpenPartialHomeomorph X ℂ := chartAt ℂ z0
  have hcxsrc : z0 ∈ cX.source := mem_chart_source ℂ z0
  let W : Set X := interior Z ∩ cX.source
  have hWopen : IsOpen W := isOpen_interior.inter cX.open_source
  have hz0W : z0 ∈ W := ⟨hz0, hcxsrc⟩
  have hWZ : W ⊆ Z := fun x hx => interior_subset hx.1
  let cX' : OpenPartialHomeomorph X ℂ := cX.restrOpen W hWopen
  have hsrc'_eq : cX'.source = cX.source ∩ W := OpenPartialHomeomorph.restrOpen_source cX W hWopen
  have hsrc'_sub_W : cX'.source ⊆ W := by
    rw [hsrc'_eq]; exact inter_subset_right
  let cZ : OpenPartialHomeomorph ↥Z ℂ :=
    { toFun := fun z => cX' (z : X)
      invFun := fun y =>
        if hy : y ∈ cX'.target then
          ⟨cX'.symm y, by
            have hmem : cX'.symm y ∈ cX'.source := cX'.map_target hy
            exact hWZ (hsrc'_sub_W hmem)⟩
        else ⟨z0, interior_subset hz0⟩
      source := {z : ↥Z | (z : X) ∈ cX'.source}
      target := cX'.target
      map_source' := by
        intro z hz
        exact cX'.map_source hz
      map_target' := by
        intro y hy
        change (if h : y ∈ cX'.target then
          (⟨cX'.symm y, by
            have hmem : cX'.symm y ∈ cX'.source := cX'.map_target h
            exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)
          else (⟨z0, interior_subset hz0⟩ : ↥Z)) ∈ {z : ↥Z | (z : X) ∈ cX'.source}
        rw [dite_eq_left hy]
        exact cX'.map_target hy
      left_inv' := by
        intro z hz
        change (if h : cX' (z : X) ∈ cX'.target then
          (⟨cX'.symm (cX' (z : X)), by
            have hmem : cX'.symm (cX' (z : X)) ∈ cX'.source := cX'.map_target h
            exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)
          else (⟨z0, interior_subset hz0⟩ : ↥Z)) = z
        rw [dite_eq_left (cX'.map_source hz)]
        apply Subtype.ext
        exact cX'.left_inv hz
      right_inv' := by
        intro y hy
        rw [dite_eq_left hy]
        exact cX'.right_inv hy
      open_source := by
        have hset : {z : ↥Z | (z : X) ∈ cX'.source} =
            (Subtype.val : ↥Z → X) ⁻¹' cX'.source := rfl
        rw [hset]
        exact cX'.open_source.preimage continuous_subtypeVal
      open_target := cX'.open_target
      continuousOn_toFun := by
        exact cX'.continuousOn.comp continuous_subtypeVal.continuousOn (fun z hz => hz)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hsymm : Continuous (fun y : ↥cX'.target => cX'.symm (y : ℂ)) :=
          cX'.continuousOn_symm.comp_continuous continuous_subtypeVal (fun y => y.property)
        have hsub : Continuous (fun y : ↥cX'.target =>
            (⟨cX'.symm (y : ℂ), by
              have hmem : cX'.symm (y : ℂ) ∈ cX'.source := cX'.map_target y.property
              exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)) :=
          Continuous.subtype_mk hsymm (fun y => by
            have hmem : cX'.symm (y : ℂ) ∈ cX'.source := cX'.map_target y.property
            exact hWZ (hsrc'_sub_W hmem))
        convert hsub using 1
        funext y
        change (if h : (y : ℂ) ∈ cX'.target then
          (⟨cX'.symm (y : ℂ), by
            have hmem : cX'.symm (y : ℂ) ∈ cX'.source := cX'.map_target h
            exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)
          else (⟨z0, interior_subset hz0⟩ : ↥Z)) =
          (⟨cX'.symm (y : ℂ), by
            have hmem : cX'.symm (y : ℂ) ∈ cX'.source := cX'.map_target y.property
            exact hWZ (hsrc'_sub_W hmem)⟩ : ↥Z)
        rw [dite_eq_left y.property] }
  refine ⟨cZ, ?_, ?_, ?_⟩
  · change z0 ∈ cX'.source
    rw [hsrc'_eq]
    exact ⟨hcxsrc, hz0W⟩
  · intro z _hz
    change cX' (z : X) = cX (z : X)
    exact congrFun (OpenPartialHomeomorph.coe_restrOpen cX hWopen) (z : X)
  · intro z hz
    exact (hsrc'_sub_W hz).1
/-! ## Local flatness of a ray in a subset, at a point of its ambient interior -/
theorem exists_sliceChart_of_injective_path_mem_interior {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {Z : Set X} [T2Space ↥Z] [WeaklyLocallyCompactSpace ↥Z]
    {p : ↥Z} (γ : Path (p : OnePoint ↥Z) ∞) (hγ : Function.Injective γ)
    (t0 : ↥(Ioo (0 : ℝ) 1))
    (hint : ((rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ
      ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩ : ↥Z) : X) ∈ interior Z) :
    ∃ φ : OpenPartialHomeomorph ↥Z (ℝ × ℝ),
      rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ
          ⟨t0.val, ⟨le_of_lt t0.property.1, t0.property.2⟩⟩ ∈ φ.source ∧
        IsSliceChart φ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))
          (range (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ)) := by
  let ρ : ↥(Ico (0 : ℝ) 1) → ↥Z := rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ
  let t0' : ↥(Ico (0 : ℝ) 1) := ⟨t0.val, ⟨t0.property.1.le, t0.property.2⟩⟩
  let z0 : ↥Z := ρ t0'
  obtain ⟨cZ, hz0cZ, -, -⟩ := exists_chart_at_interior (Z := Z) (z0 := (z0 : X)) hint
  have hz0src : z0 ∈ cZ.source := by
    convert hz0cZ using 1
  exact exists_sliceChart_of_injective_path_of_chart (Z := ↥Z) (p := p) γ hγ t0 cZ hz0src
/-! ## The branch tame ray without the arc-tameness hypothesis -/
theorem exists_tameBoundaryRay_of_branch_of_manifold {X N : Type*} [TopologicalSpace X]
    [TopologicalSpace N] [ChartedSpace ℂ X]
    {D : Set X} (c : BoundaryComponentData X N D) {Z : Set X}
    [T2Space ↥Z] [NormalSpace ↥Z] [WeaklyLocallyCompactSpace ↥Z]
    (hZclosed : IsClosed Z) (hfront : frontier Z = range c.f)
    (hZD : ∀ z ∈ D, z ∈ Z → z ∈ range c.f)
    (hneg : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z)
    (e : OpenPartialHomeomorph N ℝ) (y0 : N) (hy0 : y0 ∈ e.source)
    (p : ↥Z) (hpX : (p : X) = c.f y0)
    (γ : Path (p : OnePoint ↥Z) ∞) (hγ : Function.Injective γ)
    (hnormal : ∃ a : ℝ, 0 < a ∧ ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) < a →
      (rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t : X) = c.b (y0, -(t : ℝ)))
    (hboundary : ∀ t : ↥(Ico (0 : ℝ) 1), (t : ℝ) ≠ 0 →
      rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ t ∉ {z : ↥Z | (z : X) ∈ range c.f}) :
    Nonempty (TameBoundaryRay ↥Z {z : ↥Z | (z : X) ∈ range c.f} p) := by
  refine exists_tameBoundaryRay_of_branch_normal c hZclosed hfront hZD hneg e y0 hy0 p hpX
    γ hγ ?_ hnormal hboundary
  intro t
  let ρ : ↥(Ico (0 : ℝ) 1) → ↥Z := rhoOfInjectivePath (Z := ↥Z) (p := p) γ hγ
  let t' : ↥(Ico (0 : ℝ) 1) := ⟨t.val, ⟨le_of_lt t.property.1, t.property.2⟩⟩
  let z0 : ↥Z := ρ t'
  have hnotbd : (z0 : X) ∉ range c.f := by
    have h := hboundary t' (ne_of_gt t.property.1)
    simpa [z0, t', ρ] using h
  have hz0Z : (z0 : X) ∈ Z := z0.property
  have hint : (z0 : X) ∈ interior Z := by
    rw [mem_interior_iff_notMem_frontier hz0Z]
    rwa [hfront]
  exact exists_sliceChart_of_injective_path_mem_interior (Z := Z) γ hγ t hint

end

end TauCeti

end
