module

public import TauCeti.Topology.Retraction.GlobalBankLabelTransport

/-!
# A global bank label for the tame-ray cut boundary

This file proves the overlap flip cocycle and assembles the unconditional global bank label.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.show false
set_option linter.style.haveILetI false

public section

open Set Topology Filter
open scoped unitInterval OnePoint

namespace TauCeti

noncomputable section

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [WeaklyLocallyCompactSpace Z]
  {bd : Set Z} {p : Z}

lemma overlap_comp_eq (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {i j k : CutIndex} {t : ↥(Ico (0 : ℝ) 1)}
    (hi : R.ray.rho t ∈ cutCover R hbd i) (hj : R.ray.rho t ∈ cutCover R hbd j)
    (hk : R.ray.rho t ∈ cutCover R hbd k) (htpos : 0 < (t : ℝ)) :
    (tameOverlapHomeo R hbd j k
      ⟨(tameOverlapHomeo R hbd i j
          ⟨bankUpper R hbd i t hi,
            by rw [bankUpper_q R hbd i t hi]; exact hj⟩).val,
        by
          rw [tameOverlapHomeo_q_comm R hbd i j
            ⟨bankUpper R hbd i t hi, by rw [bankUpper_q R hbd i t hi]; exact hj⟩]
          rw [bankUpper_q R hbd i t hi]
          exact hk⟩).val =
    (tameOverlapHomeo R hbd i k
      ⟨bankUpper R hbd i t hi, by rw [bankUpper_q R hbd i t hi]; exact hk⟩).val := by
  classical
  let u := bankUpper R hbd i t hi
  let yij : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j :=
    ⟨u, by rw [bankUpper_q R hbd i t hi]; exact hj⟩
  let yik : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i k :=
    ⟨u, by rw [bankUpper_q R hbd i t hi]; exact hk⟩
  let yjk : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) j k :=
    ⟨(tameOverlapHomeo R hbd i j yij).val, by
      rw [tameOverlapHomeo_q_comm R hbd i j yij]
      dsimp only [yij, u]
      rw [bankUpper_q R hbd i t hi]
      exact hk⟩
  change (tameOverlapHomeo R hbd j k yjk).val = (tameOverlapHomeo R hbd i k yik).val
  let D : Set (cutY R hbd i) :=
    {y | ((tameLocalCutGluing R hbd i).q y : Z) ∈ cutCover R hbd j ∧
      ((tameLocalCutGluing R hbd i).q y : Z) ∈ cutCover R hbd k}
  have hDopen : IsOpen D :=
    (((isOpen_cutCover R hbd j).preimage
        (continuous_subtypeVal.comp (tameLocalCutGluing R hbd i).q.continuous)).inter
      ((isOpen_cutCover R hbd k).preimage
        (continuous_subtypeVal.comp (tameLocalCutGluing R hbd i).q.continuous)))
  let F : ↥D → cutY R hbd k := fun y =>
    (tameOverlapHomeo R hbd j k
      ⟨(tameOverlapHomeo R hbd i j ⟨y.val, y.property.1⟩).val, by
        rw [tameOverlapHomeo_q_comm R hbd i j ⟨y.val, y.property.1⟩]
        exact y.property.2⟩).val
  let G : ↥D → cutY R hbd k := fun y =>
    (tameOverlapHomeo R hbd i k ⟨y.val, y.property.2⟩).val
  have hFcont : Continuous F := by
    have h1 : Continuous (fun y : ↥D =>
        (⟨y.val, y.property.1⟩ : Overlap (cutCover R hbd) (cutY R hbd)
          (tameLocalCutGluing R hbd) i j)) :=
      Continuous.subtype_mk continuous_subtypeVal (fun y => y.property.1)
    have h2 : Continuous (fun y : ↥D =>
        (tameOverlapHomeo R hbd i j ⟨y.val, y.property.1⟩).val) :=
      continuous_subtypeVal.comp ((tameOverlapHomeo R hbd i j).continuous.comp h1)
    have h3 : Continuous (fun y : ↥D =>
        (⟨(tameOverlapHomeo R hbd i j ⟨y.val, y.property.1⟩).val, by
          rw [tameOverlapHomeo_q_comm R hbd i j ⟨y.val, y.property.1⟩]
          exact y.property.2⟩ : Overlap (cutCover R hbd) (cutY R hbd)
            (tameLocalCutGluing R hbd) j k)) :=
      Continuous.subtype_mk h2 (fun y => by
        rw [tameOverlapHomeo_q_comm R hbd i j ⟨y.val, y.property.1⟩]
        exact y.property.2)
    exact continuous_subtypeVal.comp ((tameOverlapHomeo R hbd j k).continuous.comp h3)
  have hGcont : Continuous G := by
    have h1 : Continuous (fun y : ↥D =>
        (⟨y.val, y.property.2⟩ : Overlap (cutCover R hbd) (cutY R hbd)
          (tameLocalCutGluing R hbd) i k)) :=
      Continuous.subtype_mk continuous_subtypeVal (fun y => y.property.2)
    exact continuous_subtypeVal.comp ((tameOverlapHomeo R hbd i k).continuous.comp h1)
  let OffD : Set ↥D := {y | ((tameLocalCutGluing R hbd i).q y.val : Z) ∉ tameCutS R}
  haveI : T2Space (cutY R hbd k) := by
    cases k with
    | none =>
        change T2Space ↥((range R.ray.rho)ᶜ)
        infer_instance
    | some j =>
        cases j with
        | none =>
            change T2Space ↥(((baseLocalCutGluing.q :
              (↥Qup ⊕ ↥Qdown) → HalfPlaneModel) ⁻¹' (goodBaseChart R).target))
            infer_instance
        | some s =>
            change T2Space ↥(((planeSlitGluing.q :
              (↥SlitUpperHalfPlane ⊕ ↥SlitLowerHalfPlane) → ℝ × ℝ) ⁻¹'
                (interiorChart R hbd s).target))
            infer_instance
  have hEqOff : OffD ⊆ {y : ↥D | F y = G y} := by
    intro y hy
    have hFq : ((tameLocalCutGluing R hbd k).q (F y) : Z) =
        ((tameLocalCutGluing R hbd i).q y.val : Z) := by
      dsimp only [F]
      rw [tameOverlapHomeo_q_comm R hbd j k,
          tameOverlapHomeo_q_comm R hbd i j]
    have hGq : ((tameLocalCutGluing R hbd k).q (G y) : Z) =
        ((tameLocalCutGluing R hbd i).q y.val : Z) := by
      dsimp only [G]
      rw [tameOverlapHomeo_q_comm R hbd i k]
    have hFB : F y ∉ (tameLocalCutGluing R hbd k).B := by
      rw [tameCutGluing_B_eq R hbd k]
      intro hmem
      exact hy (by rw [← hFq]; exact hmem)
    have hGB : G y ∉ (tameLocalCutGluing R hbd k).B := by
      rw [tameCutGluing_B_eq R hbd k]
      intro hmem
      exact hy (by rw [← hGq]; exact hmem)
    apply (tameLocalCutGluing R hbd k).injOn_compl_B hFB hGB
    exact Subtype.ext (hFq.trans hGq.symm)
  let uD : ↥D := ⟨u, by
    dsimp only [u]
    rw [bankUpper_q R hbd i t hi]
    exact hj, by
    dsimp only [u]
    rw [bankUpper_q R hbd i t hi]
    exact hk⟩
  have hucl : uD ∈ closure OffD := by
    rw [mem_closure_iff]
    intro O hO hOuD
    obtain ⟨O', hO'open, hO'eq⟩ := isOpen_induced_iff.mp hO
    have huO' : u ∈ O' := by
      have : uD ∈ Subtype.val ⁻¹' O' := by rwa [hO'eq]
      exact this
    have hden := upper_mem_closure_offCut R hbd i hi htpos
    rw [mem_closure_iff] at hden
    have hO'Dopen : IsOpen (O' ∩ D) := hO'open.inter hDopen
    have huO'D : u ∈ O' ∩ D :=
      ⟨huO', by dsimp only [u]; rw [bankUpper_q R hbd i t hi]; exact hj,
        by dsimp only [u]; rw [bankUpper_q R hbd i t hi]; exact hk⟩
    obtain ⟨y, ⟨hyO', hyD⟩, hyoff⟩ := hden (O' ∩ D) hO'Dopen huO'D
    refine ⟨⟨y, hyD⟩, ?_, ?_⟩
    · rw [← hO'eq]
      exact hyO'
    · exact hyoff
  have hclosed : IsClosed {y : ↥D | F y = G y} := isClosed_eq hFcont hGcont
  have hmemcl : uD ∈ closure {y : ↥D | F y = G y} := closure_mono hEqOff hucl
  rw [hclosed.closure_eq] at hmemcl
  have hFG : F uD = G uD := hmemcl
  simpa only [F, G, uD, yjk, yik, u] using hFG

lemma bankFlip_self_of_pos (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (i : CutIndex) {t : ↥(Ico (0 : ℝ) 1)} (hi : R.ray.rho t ∈ cutCover R hbd i)
    (htpos : 0 < (t : ℝ)) :
    bankFlip R hbd i i t hi hi = false := by
  let u := bankUpper R hbd i t hi
  let y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i i :=
    ⟨u, by rw [bankUpper_q R hbd i t hi]; exact hi⟩
  have hcomp := overlap_comp_eq R hbd (i := i) (j := i) (k := i) (t := t) hi hi hi htpos
  have hval : (tameOverlapHomeo R hbd i i (tameOverlapHomeo R hbd i i y)).val =
      (tameOverlapHomeo R hbd i i y).val := by
    simpa only [u, y] using hcomp
  have heq : tameOverlapHomeo R hbd i i (tameOverlapHomeo R hbd i i y) =
      tameOverlapHomeo R hbd i i y := Subtype.ext hval
  have hyfix : tameOverlapHomeo R hbd i i y = y :=
    (tameOverlapHomeo R hbd i i).injective heq
  unfold bankFlip
  have hydef : (⟨bankUpper R hbd i t hi,
      by rw [bankUpper_q R hbd i t hi]; exact hi⟩ :
        Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i i) = y := rfl
  rw [hydef, hyfix]
  simp [y, u, bankUpper_side]


lemma bankFlip_self_zero (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {i : CutIndex}
    (hi : R.ray.rho (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) ∈
      cutCover R hbd i) :
    bankFlip R hbd i i (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) hi hi = false := by
  have hbase := eq_base_of_mem_zero R hbd hi
  subst i
  rcases bankFlip_local R hbd (some none) (some none)
      (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) hi hi with ⟨V, hV, hflip⟩
  have hpre : R.ray.rho ⁻¹' V ∈ 𝓝 (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) :=
    R.ray.continuous_rho.continuousAt.preimage_mem_nhds hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let δ : ℝ := min (ε / 2) (min (baseNbd R) 1 / 2)
  have hδpos : 0 < δ := by
    have hb : 0 < baseNbd R := baseNbd_pos R
    have hmpos : 0 < min (baseNbd R) 1 := lt_min hb zero_lt_one
    exact lt_min (by linarith) (by linarith)
  have hδleε : δ ≤ ε / 2 := min_le_left _ _
  have hδle := min_le_right (ε / 2) (min (baseNbd R) 1 / 2)
  let t' : ↥(Ico (0 : ℝ) 1) :=
    ⟨δ, ⟨le_of_lt hδpos, by
      have hb : 0 < baseNbd R := baseNbd_pos R
      have hm : min (baseNbd R) 1 ≤ 1 := min_le_right _ _
      linarith⟩⟩
  have ht'pos : 0 < (t' : ℝ) := hδpos
  have ht'ε : (t' : ℝ) < ε := by
    have : δ ≤ ε / 2 := hδleε
    linarith
  have ht'base : (t' : ℝ) < baseNbd R := by
    have hb : 0 < baseNbd R := baseNbd_pos R
    have hm1 : min (baseNbd R) 1 ≤ baseNbd R := min_le_left _ _
    linarith
  have hmemV : R.ray.rho t' ∈ V := by
    apply hball
    rw [Metric.mem_ball]
    have hdist : dist t' (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) = (t' : ℝ) := by
      rw [Subtype.dist_eq]
      simp [Real.dist_eq, abs_of_nonneg t'.property.1]
    rw [hdist]
    exact ht'ε
  have hb' : R.ray.rho t' ∈ cutCover R hbd (some none) :=
    rho_mem_base_of_lt_baseNbd R hbd ht'base
  have hflip' := hflip t' hb' hb' hmemV
  have hpos := bankFlip_self_of_pos R hbd (some none) hb' ht'pos
  exact hflip'.symm.trans hpos

lemma bankFlip_cocycle_pos (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {i j k : CutIndex} {t : ↥(Ico (0 : ℝ) 1)}
    (hi : R.ray.rho t ∈ cutCover R hbd i) (hj : R.ray.rho t ∈ cutCover R hbd j)
    (hk : R.ray.rho t ∈ cutCover R hbd k) (htpos : 0 < (t : ℝ)) :
    bankFlip R hbd i k t hi hk =
      (bankFlip R hbd i j t hi hj ^^ bankFlip R hbd j k t hj hk) := by
  classical
  let u := bankUpper R hbd i t hi
  let yij : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j :=
    ⟨u, by rw [bankUpper_q R hbd i t hi]; exact hj⟩
  let yik : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i k :=
    ⟨u, by rw [bankUpper_q R hbd i t hi]; exact hk⟩
  let yjv : cutY R hbd j := (tameOverlapHomeo R hbd i j yij).val
  have hyj : ((tameLocalCutGluing R hbd j).q yjv : Z) = R.ray.rho t := by
    dsimp only [yjv]
    rw [tameOverlapHomeo_q_comm R hbd i j yij]
    exact bankUpper_q R hbd i t hi
  let yjk : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) j k :=
    ⟨yjv, by rw [hyj]; exact hk⟩
  have hflipij : (tameSide R hbd i u ^^ tameSide R hbd j yjv) =
      bankFlip R hbd i j t hi hj :=
    bankFlip_eq_overlap R hbd i j t hi hj yij (bankUpper_q R hbd i t hi)
  have hflipjk : (tameSide R hbd j yjv ^^
      tameSide R hbd k (tameOverlapHomeo R hbd j k yjk).val) =
      bankFlip R hbd j k t hj hk :=
    bankFlip_eq_overlap R hbd j k t hj hk yjk hyj
  have hflipik : (tameSide R hbd i u ^^
      tameSide R hbd k (tameOverlapHomeo R hbd i k yik).val) =
      bankFlip R hbd i k t hi hk :=
    bankFlip_eq_overlap R hbd i k t hi hk yik (bankUpper_q R hbd i t hi)
  have hcomp := overlap_comp_eq R hbd (i := i) (j := j) (k := k) (t := t) hi hj hk htpos
  have hval : (tameOverlapHomeo R hbd j k yjk).val =
      (tameOverlapHomeo R hbd i k yik).val := by
    simpa only [u, yij, yik, yjv, yjk] using hcomp
  have hside : tameSide R hbd k (tameOverlapHomeo R hbd j k yjk).val =
      tameSide R hbd k (tameOverlapHomeo R hbd i k yik).val := by rw [hval]
  have hsi : tameSide R hbd i u = true := bankUpper_side R hbd i t hi
  have h1 : bankFlip R hbd i j t hi hj = !(tameSide R hbd j yjv) := by
    rw [← hflipij, hsi]
    cases tameSide R hbd j yjv <;> rfl
  have h2 : bankFlip R hbd i k t hi hk =
      !(tameSide R hbd k (tameOverlapHomeo R hbd i k yik).val) := by
    rw [← hflipik, hsi]
    cases tameSide R hbd k (tameOverlapHomeo R hbd i k yik).val <;> rfl
  have h3 : bankFlip R hbd j k t hj hk =
      (tameSide R hbd j yjv ^^ tameSide R hbd k (tameOverlapHomeo R hbd j k yjk).val) :=
    hflipjk.symm
  rw [h1, h2, h3, ← hside]
  exact bool_cocycle'' _ _

lemma bankFlip_cocycle (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    BankFlipCocycle R hbd := by
  refine ⟨?_, ?_⟩
  · intro i t hi
    by_cases htpos : 0 < (t : ℝ)
    · exact bankFlip_self_of_pos R hbd i hi htpos
    · have ht0 : t = (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) :=
        Subtype.ext (le_antisymm (le_of_not_gt htpos) t.property.1)
      subst t
      exact bankFlip_self_zero R hbd hi
  · intro i j k t hi hj hk
    by_cases htpos : 0 < (t : ℝ)
    · exact bankFlip_cocycle_pos R hbd hi hj hk htpos
    · have ht0 : t = (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) :=
        Subtype.ext (le_antisymm (le_of_not_gt htpos) t.property.1)
      subst t
      have hbi := eq_base_of_mem_zero R hbd hi
      have hbj := eq_base_of_mem_zero R hbd hj
      have hbk := eq_base_of_mem_zero R hbd hk
      subst i
      subst j
      subst k
      have h1 : bankFlip R hbd (some none) (some none)
          (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) hi hk = false :=
        bankFlip_self_zero R hbd hi
      have h2 : bankFlip R hbd (some none) (some none)
          (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) hi hj = false :=
        bankFlip_self_zero R hbd hi
      have h3 : bankFlip R hbd (some none) (some none)
          (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : ↥(Ico (0 : ℝ) 1)) hj hk = false :=
        bankFlip_self_zero R hbd hj
      rw [h1]
      simp

lemma old_eq_new_of_gap (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hcoc : BankFlipCocycle R hbd) {r : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} (hf : IsSol R hbd r f)
    {i j : CutIndex} {t : ↥(Ico (0 : ℝ) 1)} (ht : (t : ℝ) < r)
    (hi : R.ray.rho t ∈ cutCover R hbd i) (hj : R.ray.rho t ∈ cutCover R hbd j)
    (c : Bool) (hc0 : f j (bankUpper R hbd j t hj) = c)
    (y : cutY R hbd i) (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t) :
    f i y = (if i = j then c else (c ^^ bankFlip R hbd i j t hi hj)) := by
  have hup : f i (bankUpper R hbd i t hi) =
      (if i = j then c else (c ^^ bankFlip R hbd i j t hi hj)) := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      simpa using hc0
    · rw [if_neg hij]
      let yU : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j :=
        ⟨bankUpper R hbd i t hi, by rw [bankUpper_q R hbd i t hi]; exact hj⟩
      have hqU : ((tameLocalCutGluing R hbd i).q yU.val : Z) = R.ray.rho t :=
        bankUpper_q R hbd i t hi
      have hqj : ((tameLocalCutGluing R hbd j).q
          (tameOverlapHomeo R hbd i j yU).val : Z) = R.ray.rho t := by
        rw [tameOverlapHomeo_q_comm R hbd i j yU]; exact hqU
      have hfj := hf.2.2.1 i j t hi hj yU hqU ht
      have hside : f j (tameOverlapHomeo R hbd i j yU).val = c := by
        rcases bank_eq_upper_or_lower R hbd j t hj (tameOverlapHomeo R hbd i j yU).val hqj
            with ⟨hE, _⟩ | ⟨hE, _⟩
        · rw [hE]; exact hc0
        · rw [hE]
          have h4 := hf.2.2.2 j t hj ht
          rw [← h4]
          exact hc0
      rw [hside] at hfj
      exact eq_xor_of_eq_xor _ _ _ hfj
  rcases bank_eq_upper_or_lower R hbd i t hi y hy with ⟨hE, _⟩ | ⟨hE, _⟩
  · rw [hE]; exact hup
  · rw [hE]
    have h4 := hf.2.2.2 i t hi ht
    rw [← h4]
    exact hup

lemma f_j_const_on_interval (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} (hf : IsSol R hbd r f)
    {j : CutIndex} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hbr : b ≤ r)
    (hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), a < (t : ℝ) → (t : ℝ) < b →
      R.ray.rho t ∈ cutCover R hbd j) :
    ∀ (t1 t2 : ↥(Ico (0 : ℝ) 1)), a < (t1 : ℝ) → (t1 : ℝ) < b →
      a < (t2 : ℝ) → (t2 : ℝ) < b →
      ∀ (h1 : R.ray.rho t1 ∈ cutCover R hbd j) (h2 : R.ray.rho t2 ∈ cutCover R hbd j),
      f j (bankUpper R hbd j t1 h1) = f j (bankUpper R hbd j t2 h2) := by
  intro t1 t2 ht1a ht1b ht2a ht2b h1 h2
  classical
  let s : Set ↥(Ico (0 : ℝ) 1) := {t | a < (t : ℝ) ∧ (t : ℝ) < b}
  have hsopen : IsOpen s :=
    isOpen_lt continuous_const continuous_subtypeVal |>.inter
      (isOpen_lt continuous_subtypeVal continuous_const)
  have hsp : IsPreconnected s := isPreconnected_ray_interval ha hb
  let g : ↥(Ico (0 : ℝ) 1) → Bool := fun t =>
    if h : R.ray.rho t ∈ cutCover R hbd j then f j (bankUpper R hbd j t h) else false
  have hg_eq : ∀ t (ht : t ∈ s), g t = f j (bankUpper R hbd j t (hjcov t ht.1 ht.2)) := by
    intro t ht
    unfold g
    rw [dif_pos (hjcov t ht.1 ht.2)]
  have hloc : ∀ t0 ∈ s, ∃ U ∈ 𝓝 t0, ∀ t ∈ U, t ∈ s → g t = g t0 := by
    intro t0 ht0
    have h0 : R.ray.rho t0 ∈ cutCover R hbd j := hjcov t0 ht0.1 ht0.2
    have hy0 : ((tameLocalCutGluing R hbd j).q (bankUpper R hbd j t0 h0) : Z) =
        R.ray.rho t0 := bankUpper_q R hbd j t0 h0
    have hne : j ≠ none := ne_none_of_q_eq_rho R hbd hy0
    rcases hf.1 j t0 (bankUpper R hbd j t0 h0) hy0 (lt_of_lt_of_le ht0.2 hbr) with
      ⟨U, hU, hfU⟩
    have hcont : ContinuousAt (fun t : {t : ↥(Ico (0 : ℝ) 1) //
        R.ray.rho t ∈ cutCover R hbd j} => bankUpper R hbd j t.val t.property)
        (⟨t0, h0⟩ : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd j}) :=
      (continuous_bankUpper_ray R hbd j hne).continuousAt
    have hN : (fun t : {t : ↥(Ico (0 : ℝ) 1) //
        R.ray.rho t ∈ cutCover R hbd j} => bankUpper R hbd j t.val t.property) ⁻¹' U ∈
          𝓝 (⟨t0, h0⟩ : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd j}) :=
      hcont.preimage_mem_nhds hU
    obtain ⟨V, hV, hVsub⟩ := (mem_nhds_subtype (R.ray.rho ⁻¹' cutCover R hbd j)
      (⟨t0, h0⟩ : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd j})
      ((fun t : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd j} =>
        bankUpper R hbd j t.val t.property) ⁻¹' U)).mp hN
    refine ⟨V ∩ s, Filter.inter_mem hV (hsopen.mem_nhds ht0), ?_⟩
    intro t ht hts
    obtain ⟨htV, hts'⟩ := ht
    have htc : R.ray.rho t ∈ cutCover R hbd j := hjcov t hts'.1 hts'.2
    have ht0mem : (⟨t, htc⟩ : {t : ↥(Ico (0 : ℝ) 1) // R.ray.rho t ∈ cutCover R hbd j}) ∈
        Subtype.val ⁻¹' V := by simpa using htV
    have hmemU : bankUpper R hbd j t htc ∈ U := hVsub ht0mem
    have hf' := hfU (bankUpper R hbd j t htc) hmemU t
      (bankUpper_q R hbd j t htc) (lt_of_lt_of_le hts'.2 hbr)
    have hgt : g t = f j (bankUpper R hbd j t htc) := hg_eq t hts'
    have hgt0 : g t0 = f j (bankUpper R hbd j t0 h0) := hg_eq t0 ht0
    rw [hgt, hgt0]
    exact hf'
  have hres := preconnected_eq_of_locally_const hsopen hsp hloc
    (x0 := t2) (x := t1) ⟨ht2a, ht2b⟩ ⟨ht1a, ht1b⟩
  rw [hg_eq t2 ⟨ht2a, ht2b⟩, hg_eq t1 ⟨ht1a, ht1b⟩] at hres
  exact hres

@[expose] noncomputable def extendF (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (r r' : ℝ) (f : (i : CutIndex) → cutY R hbd i → Bool) (jref : CutIndex)
    (hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref)
    (c : Bool) : (i : CutIndex) → cutY R hbd i → Bool := by
  classical
  exact fun i y =>
    if h : ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho then
      if ht : (rayParam R h : ℝ) < r then f i y
      else if ht' : (rayParam R h : ℝ) < r' then
        if i = jref then c
        else (c ^^ bankFlip R hbd i jref (rayParam R h)
          (by rw [rayParam_rho R h]; exact q_mem_cutCover R hbd i y)
          (hjcov (rayParam R h) (le_of_not_gt ht) ht'))
      else false
    else false

lemma extendF_eq_old (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r r' : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} {jref : CutIndex}
    {hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref} {c : Bool}
    {i : CutIndex} {y : cutY R hbd i} {t : ↥(Ico (0 : ℝ) 1)}
    (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t) (ht : (t : ℝ) < r) :
    extendF R hbd r r' f jref hjcov c i y = f i y := by
  have hray : ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho := ⟨t, hy.symm⟩
  have hparam : rayParam R hray = t := by
    apply rayParam_eq_of_rho_eq
    exact hy.symm
  unfold extendF
  rw [dif_pos hray]
  rw [dif_pos (show (rayParam R hray : ℝ) < r from by rw [hparam]; exact ht)]

lemma extendF_eq_new_self (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r r' : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} {jref : CutIndex}
    {hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref} {c : Bool}
    {y : cutY R hbd jref} {t : ↥(Ico (0 : ℝ) 1)}
    (hy : ((tameLocalCutGluing R hbd jref).q y : Z) = R.ray.rho t)
    (hrt : r ≤ (t : ℝ)) (ht' : (t : ℝ) < r') :
    extendF R hbd r r' f jref hjcov c jref y = c := by
  have hray : ((tameLocalCutGluing R hbd jref).q y : Z) ∈ range R.ray.rho :=
    ⟨t, hy.symm⟩
  have hparam : rayParam R hray = t := by
    apply rayParam_eq_of_rho_eq
    exact hy.symm
  unfold extendF
  rw [dif_pos hray]
  rw [dif_neg (show ¬ ((rayParam R hray : ℝ) < r) from by
    rw [hparam]; exact not_lt.mpr hrt)]
  rw [dif_pos (show (rayParam R hray : ℝ) < r' from by rw [hparam]; exact ht')]
  rw [if_pos rfl]

lemma extendF_eq_new_other (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r r' : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} {jref : CutIndex}
    {hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref} {c : Bool}
    {i : CutIndex} {y : cutY R hbd i} {t : ↥(Ico (0 : ℝ) 1)}
    (hij : i ≠ jref) (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t)
    (hi : R.ray.rho t ∈ cutCover R hbd i)
    (hrt : r ≤ (t : ℝ)) (ht' : (t : ℝ) < r') :
    extendF R hbd r r' f jref hjcov c i y =
      (c ^^ bankFlip R hbd i jref t hi (hjcov t hrt ht')) := by
  have hray : ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho :=
    ⟨t, hy.symm⟩
  have hparam : rayParam R hray = t := by
    apply rayParam_eq_of_rho_eq
    exact hy.symm
  unfold extendF
  rw [dif_pos hray]
  rw [dif_neg (show ¬ ((rayParam R hray : ℝ) < r) from by
    rw [hparam]; exact not_lt.mpr hrt)]
  rw [dif_pos (show (rayParam R hray : ℝ) < r' from by rw [hparam]; exact ht')]
  rw [if_neg hij]
  subst hparam
  rfl

lemma extendF_F1 (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hloc : BankFlipLocal R hbd) (hcoc : BankFlipCocycle R hbd)
    {r r' η : ℝ} (hη : 0 < η)
    {f : (i : CutIndex) → cutY R hbd i → Bool} {jref : CutIndex}
    {hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref} {c : Bool}
    (hf : IsSol R hbd r f)
    (hgapcov : ∀ t : ↥(Ico (0 : ℝ) 1), r - η < (t : ℝ) → (t : ℝ) < r →
      R.ray.rho t ∈ cutCover R hbd jref)
    (hgap : ∀ (t : ↥(Ico (0 : ℝ) 1)) (hj : R.ray.rho t ∈ cutCover R hbd jref),
      r - η < (t : ℝ) → (t : ℝ) < r →
      f jref (bankUpper R hbd jref t hj) = c) :
    ∀ (i : CutIndex) (t : ↥(Ico (0 : ℝ) 1)) (y : cutY R hbd i),
      ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t → (t : ℝ) < r' →
      ∃ U ∈ 𝓝 y, ∀ y' ∈ U, ∀ (t' : ↥(Ico (0 : ℝ) 1)),
        ((tameLocalCutGluing R hbd i).q y' : Z) = R.ray.rho t' → (t' : ℝ) < r' →
        extendF R hbd r r' f jref hjcov c i y' = extendF R hbd r r' f jref hjcov c i y := by
  intro i t y hy ht'
  have hi_ne : i ≠ none := ne_none_of_q_eq_rho R hbd hy
  have hi : R.ray.rho t ∈ cutCover R hbd i := by
    rw [← hy]; exact q_mem_cutCover R hbd i y
  have hcont : ContinuousAt ((tameLocalCutGluing R hbd i).q) y :=
    (tameLocalCutGluing R hbd i).q.continuous.continuousAt
  by_cases htr : (t : ℝ) < r
  · rcases hf.1 i t y hy htr with ⟨U0, hU0, hfU⟩
    have hV : {t' : ↥(Ico (0 : ℝ) 1) | (t' : ℝ) < r} ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtypeVal).mem_nhds htr
    rcases ray_local_inverse R t _ hV with ⟨Uz, hUz, hinv⟩
    have hUz' : (fun y' : cutY R hbd i =>
        ((tameLocalCutGluing R hbd i).q y' : Z)) ⁻¹' Uz ∈ 𝓝 y :=
      (continuous_subtypeVal.comp (tameLocalCutGluing R hbd i).q.continuous).continuousAt.preimage_mem_nhds
        (by
          change Uz ∈ 𝓝 (((tameLocalCutGluing R hbd i).q y : Z))
          rw [hy]; exact hUz)
    refine ⟨U0 ∩ _, Filter.inter_mem hU0 hUz', ?_⟩
    intro y' hy' t' hy'eq ht''
    obtain ⟨hyU0, hyUz⟩ := hy'
    have ht'r : (t' : ℝ) < r := by
      apply hinv t'
      rw [← hy'eq]
      exact hyUz
    have hfEq := hfU y' hyU0 t' hy'eq ht'r
    rw [extendF_eq_old R hbd hy'eq ht'r, extendF_eq_old R hbd hy htr]
    exact hfEq
  · have htrle : r ≤ (t : ℝ) := le_of_not_gt htr
    have hj0 : R.ray.rho t ∈ cutCover R hbd jref := hjcov t htrle ht'
    rcases lt_or_eq_of_le htrle with hgt | heq
    · -- t > r
      have hV : {t' : ↥(Ico (0 : ℝ) 1) | (t + r) / 2 < (t' : ℝ)} ∈ 𝓝 t :=
        (isOpen_Ioi.preimage continuous_subtypeVal).mem_nhds (by
          change (t + r) / 2 < (t : ℝ); linarith)
      rcases ray_local_inverse R t _ hV with ⟨Uz, hUz, hinv⟩
      rcases bankFlip_local_y R hbd hloc hi hj0 hy with ⟨Ufl, hUfl, hflip⟩
      have hUz' : (fun y' : cutY R hbd i =>
          ((tameLocalCutGluing R hbd i).q y' : Z)) ⁻¹' Uz ∈ 𝓝 y :=
        (continuous_subtypeVal.comp (tameLocalCutGluing R hbd i).q.continuous).continuousAt.preimage_mem_nhds
          (by
            change Uz ∈ 𝓝 (((tameLocalCutGluing R hbd i).q y : Z))
            rw [hy]; exact hUz)
      refine ⟨_ ∩ Ufl, Filter.inter_mem hUz' hUfl, ?_⟩
      intro y' hy' t' hy'eq ht''
      obtain ⟨hyUz, hyUfl⟩ := hy'
      have ht'gt : r < (t' : ℝ) := by
        have hmem := hinv t' (by rw [← hy'eq]; exact hyUz)
        change (t + r) / 2 < (t' : ℝ) at hmem
        linarith
      have hi' : R.ray.rho t' ∈ cutCover R hbd i := by
        rw [← hy'eq]; exact q_mem_cutCover R hbd i y'
      have hj0' : R.ray.rho t' ∈ cutCover R hbd jref := hjcov t' (le_of_lt ht'gt) ht''
      by_cases hij : i = jref
      · subst i
        rw [extendF_eq_new_self R hbd hy'eq (le_of_lt ht'gt) ht'',
            extendF_eq_new_self R hbd hy (le_of_lt hgt) ht']
      · rw [extendF_eq_new_other R hbd hij hy'eq hi' (le_of_lt ht'gt) ht'',
            extendF_eq_new_other R hbd hij hy hi (le_of_lt hgt) ht']
        rw [hflip y' hyUfl t' hi' hj0' hy'eq]
    · -- t = r
      have hV : {t' : ↥(Ico (0 : ℝ) 1) | r - η / 2 < (t' : ℝ)} ∈ 𝓝 t :=
        (isOpen_Ioi.preimage continuous_subtypeVal).mem_nhds (by
          change r - η / 2 < (t : ℝ); linarith)
      rcases ray_local_inverse R t _ hV with ⟨Uz, hUz, hinv⟩
      rcases bankFlip_local_y R hbd hloc hi hj0 hy with ⟨Ufl, hUfl, hflip⟩
      have hUz' : (fun y' : cutY R hbd i =>
          ((tameLocalCutGluing R hbd i).q y' : Z)) ⁻¹' Uz ∈ 𝓝 y :=
        (continuous_subtypeVal.comp (tameLocalCutGluing R hbd i).q.continuous).continuousAt.preimage_mem_nhds
          (by
            change Uz ∈ 𝓝 (((tameLocalCutGluing R hbd i).q y : Z))
            rw [hy]; exact hUz)
      refine ⟨_ ∩ Ufl, Filter.inter_mem hUz' hUfl, ?_⟩
      intro y' hy' t' hy'eq ht''
      obtain ⟨hyUz, hyUfl⟩ := hy'
      have ht'low : r - η / 2 < (t' : ℝ) := by
        have hmem := hinv t' (by rw [← hy'eq]; exact hyUz)
        simpa using hmem
      have hi' : R.ray.rho t' ∈ cutCover R hbd i := by
        rw [← hy'eq]; exact q_mem_cutCover R hbd i y'
      have hrt0 : r ≤ (t : ℝ) := le_of_eq heq
      by_cases ht'r : (t' : ℝ) < r
      · -- y' in the old gap
        have hj0' : R.ray.rho t' ∈ cutCover R hbd jref :=
          hgapcov t' (by linarith) ht'r
        have hc0' : f jref (bankUpper R hbd jref t' hj0') = c :=
          hgap t' hj0' (by linarith) ht'r
        have hold := old_eq_new_of_gap R hbd hcoc hf ht'r hi' hj0' c hc0' y' hy'eq
        rw [extendF_eq_old R hbd hy'eq ht'r]
        by_cases hij : i = jref
        · subst i
          rw [if_pos rfl] at hold
          rw [extendF_eq_new_self R hbd hy hrt0 ht']
          exact hold
        · rw [if_neg hij] at hold
          rw [extendF_eq_new_other R hbd hij hy hi hrt0 ht']
          rw [hold]
          have hfl := hflip y' hyUfl t' hi' hj0' hy'eq
          rw [hfl]
      · have ht'rle : r ≤ (t' : ℝ) := le_of_not_gt ht'r
        have hj0' : R.ray.rho t' ∈ cutCover R hbd jref := hjcov t' ht'rle ht''
        by_cases hij : i = jref
        · subst i
          rw [extendF_eq_new_self R hbd hy'eq ht'rle ht'',
              extendF_eq_new_self R hbd hy hrt0 ht']
        · rw [extendF_eq_new_other R hbd hij hy'eq hi' ht'rle ht'',
              extendF_eq_new_other R hbd hij hy hi hrt0 ht']
          rw [hflip y' hyUfl t' hi' hj0' hy'eq]

lemma xor_xor_self_right (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> rfl

lemma extendF_base_false (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r r' : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} {jref : CutIndex}
    {hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref} {c : Bool}
    (hf : IsSol R hbd r f) (hrbase : baseDelta R ≤ r)
    {t : ↥(Ico (0 : ℝ) 1)} {y : cutY R hbd (some none)}
    (hy : ((tameLocalCutGluing R hbd (some none)).q y : Z) = R.ray.rho t)
    (ht' : (t : ℝ) < r') :
    extendF R hbd r r' f jref hjcov c (some none) y = false := by
  by_cases htr : (t : ℝ) < r
  · rw [extendF_eq_old R hbd hy htr]
    exact hf.2.1 t y hy htr
  · exfalso
    have hi : R.ray.rho t ∈ cutCover R hbd (some none) := by
      rw [← hy]; exact q_mem_cutCover R hbd (some none) y
    have := lt_baseDelta_of_mem_base R hbd hi
    linarith [le_of_not_gt htr]

lemma extendF_F4 (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r r' : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} {jref : CutIndex}
    {hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref} {c : Bool}
    (hf : IsSol R hbd r f)
    {i : CutIndex} {t : ↥(Ico (0 : ℝ) 1)} (hi : R.ray.rho t ∈ cutCover R hbd i)
    (ht' : (t : ℝ) < r') :
    extendF R hbd r r' f jref hjcov c i (bankUpper R hbd i t hi) =
      extendF R hbd r r' f jref hjcov c i (bankLower R hbd i t hi) := by
  by_cases htr : (t : ℝ) < r
  · rw [extendF_eq_old R hbd (bankUpper_q R hbd i t hi) htr,
        extendF_eq_old R hbd (bankLower_q R hbd i t hi) htr]
    exact hf.2.2.2 i t hi htr
  · have hrt : r ≤ (t : ℝ) := le_of_not_gt htr
    by_cases hij : i = jref
    · subst i
      rw [extendF_eq_new_self R hbd (bankUpper_q R hbd jref t hi) hrt ht',
          extendF_eq_new_self R hbd (bankLower_q R hbd jref t hi) hrt ht']
    · rw [extendF_eq_new_other R hbd hij (bankUpper_q R hbd i t hi) hi hrt ht',
          extendF_eq_new_other R hbd hij (bankLower_q R hbd i t hi) hi hrt ht']

lemma extendF_F3 (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hcoc : BankFlipCocycle R hbd) {r r' : ℝ}
    {f : (i : CutIndex) → cutY R hbd i → Bool} {jref : CutIndex}
    {hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref} {c : Bool}
    (hf : IsSol R hbd r f)
    {i j : CutIndex} {t : ↥(Ico (0 : ℝ) 1)}
    (hi : R.ray.rho t ∈ cutCover R hbd i) (hj : R.ray.rho t ∈ cutCover R hbd j)
    (y : Overlap (cutCover R hbd) (cutY R hbd) (tameLocalCutGluing R hbd) i j)
    (hy : ((tameLocalCutGluing R hbd i).q y.val : Z) = R.ray.rho t)
    (ht' : (t : ℝ) < r') :
    extendF R hbd r r' f jref hjcov c j (tameOverlapHomeo R hbd i j y).val =
      (extendF R hbd r r' f jref hjcov c i y.val ^^ bankFlip R hbd i j t hi hj) := by
  have hqj : ((tameLocalCutGluing R hbd j).q
      (tameOverlapHomeo R hbd i j y).val : Z) = R.ray.rho t := by
    rw [tameOverlapHomeo_q_comm R hbd i j y]; exact hy
  by_cases htr : (t : ℝ) < r
  · rw [extendF_eq_old R hbd hqj htr, extendF_eq_old R hbd hy htr]
    exact hf.2.2.1 i j t hi hj y hy htr
  · have hrt : r ≤ (t : ℝ) := le_of_not_gt htr
    have hjref : R.ray.rho t ∈ cutCover R hbd jref := hjcov t hrt ht'
    by_cases hij : i = jref
    · subst i
      by_cases hjj : j = jref
      · subst j
        have hbb : bankFlip R hbd jref jref t hi hj = false := hcoc.1 jref t hjref
        rw [extendF_eq_new_self R hbd hqj hrt ht',
            extendF_eq_new_self R hbd hy hrt ht', hbb]
        rw [Bool.xor_false]
      · rw [extendF_eq_new_other R hbd hjj hqj hj hrt ht',
            extendF_eq_new_self R hbd hy hrt ht']
        rw [bankFlip_symm R hbd hcoc j jref t hj hjref]
    · by_cases hjj : j = jref
      · subst j
        rw [extendF_eq_new_self R hbd hqj hrt ht',
            extendF_eq_new_other R hbd hij hy hi hrt ht']
        rw [show bankFlip R hbd i jref t hi hjref = bankFlip R hbd i jref t hi hj from rfl]
        exact (xor_xor_self_right _ _).symm
      · rw [extendF_eq_new_other R hbd hjj hqj hj hrt ht',
            extendF_eq_new_other R hbd hij hy hi hrt ht']
        rw [hcoc.2 i j jref t hi hj hjref]
        simp [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

lemma solvable_extend (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hloc : BankFlipLocal R hbd) (hcoc : BankFlipCocycle R hbd)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrbase : baseDelta R ≤ r)
    (h : Solvable R hbd r) :
    ∃ r' > r, r' ≤ 1 ∧ Solvable R hbd r' := by
  rcases h with ⟨f, hf⟩
  let s : ↥(Ioo (0 : ℝ) 1) := ⟨r, ⟨hr0, hr1⟩⟩
  let t0 : ↥(Ico (0 : ℝ) 1) := ⟨r, ⟨le_of_lt hr0, hr1⟩⟩
  let jref : CutIndex := some (some s)
  have hj0 : R.ray.rho t0 ∈ cutCover R hbd jref := by
    change R.ray.rho ⟨r, ⟨le_of_lt hr0, hr1⟩⟩ ∈ (interiorChart R hbd s).source
    exact interiorChart_ray_mem R hbd s
  have hopen : R.ray.rho ⁻¹' cutCover R hbd jref ∈ 𝓝 t0 :=
    ((isOpen_cutCover R hbd jref).preimage R.ray.continuous_rho).mem_nhds hj0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hopen
  let η : ℝ := min ε (r / 4)
  have hηpos : 0 < η := lt_min hε (by linarith)
  have hηle : η ≤ ε := min_le_left _ _
  have hηle_r : η ≤ r / 4 := min_le_right _ _
  let r' : ℝ := min 1 (r + η / 2)
  have hr'gt : r < r' := lt_min (by linarith) (by linarith)
  have hr'le : r' ≤ 1 := min_le_left 1 _
  have hr'le_r : r' ≤ r + η / 2 := min_le_right 1 _
  have hcover : ∀ t : ↥(Ico (0 : ℝ) 1), |(t : ℝ) - r| < η →
      R.ray.rho t ∈ cutCover R hbd jref := by
    intro t ht
    apply hball
    rw [Metric.mem_ball]
    have hdist : dist t t0 = |(t : ℝ) - r| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [hdist]
    exact lt_of_lt_of_le ht hηle
  let tref : ↥(Ico (0 : ℝ) 1) :=
    ⟨r - η / 2, ⟨by linarith, by linarith⟩⟩
  have htref_gap : r - η < (tref : ℝ) := by
    simp [tref]; linarith
  have htref_lt : (tref : ℝ) < r := by
    simp [tref]; linarith
  have htref_abs : |(tref : ℝ) - r| < η := by
    have hsub : (tref : ℝ) - r = -(η / 2) := by simp only [tref]; ring
    rw [hsub, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hjref : R.ray.rho tref ∈ cutCover R hbd jref := hcover tref htref_abs
  let c : Bool := f jref (bankUpper R hbd jref tref hjref)
  have hjcov : ∀ t : ↥(Ico (0 : ℝ) 1), r ≤ (t : ℝ) → (t : ℝ) < r' →
      R.ray.rho t ∈ cutCover R hbd jref := by
    intro t hrt htr'
    apply hcover
    have hle : (t : ℝ) - r < η := by linarith
    have hge : 0 ≤ (t : ℝ) - r := by linarith
    rw [abs_of_nonneg hge]
    exact hle
  have hgapcov : ∀ t : ↥(Ico (0 : ℝ) 1), r - η < (t : ℝ) → (t : ℝ) < r →
      R.ray.rho t ∈ cutCover R hbd jref := by
    intro t hlow hhigh
    apply hcover
    have hneg : (t : ℝ) - r ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith
  have hgap : ∀ (t : ↥(Ico (0 : ℝ) 1))
      (hj : R.ray.rho t ∈ cutCover R hbd jref),
      r - η < (t : ℝ) → (t : ℝ) < r →
      f jref (bankUpper R hbd jref t hj) = c := by
    intro t hj hlow hhigh
    have ha : 0 ≤ r - η := by linarith
    have hb : r ≤ 1 := le_of_lt hr1
    have hconst := f_j_const_on_interval R hbd hf (j := jref) (a := r - η) (b := r)
      ha hb le_rfl
      (fun t' hta htb => hcover t' (by
        have hneg : (t' : ℝ) - r ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        linarith))
      t tref hlow hhigh htref_gap htref_lt hj hjref
    exact hconst
  have hf' : IsSol R hbd r' (extendF R hbd r r' f jref hjcov c) :=
    ⟨extendF_F1 R hbd hloc hcoc hηpos hf hgapcov hgap,
     fun t y hy ht' => extendF_base_false R hbd hf hrbase hy ht',
     fun i j t hi hj y hy ht' => extendF_F3 R hbd hcoc hf hi hj y hy ht',
     fun i t hi ht' => extendF_F4 R hbd hf hi ht'⟩
  exact ⟨r', hr'gt, hr'le, ⟨_, hf'⟩⟩

@[expose] noncomputable def glueF (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    {r : ℝ} (h : ∀ r' : ℝ, r' < r → Solvable R hbd r') :
    (i : CutIndex) → cutY R hbd i → Bool := by
  classical
  exact fun i y =>
    if hq : ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho then
      let t := rayParam R hq
      if ht : (t : ℝ) < r then
        let g := Classical.choose (h (((t : ℝ) + r) / 2) (by linarith))
        g i y
      else false
    else false

lemma glueF_eq (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    (h : ∀ r' : ℝ, r' < r → Solvable R hbd r')
    {r' : ℝ} (hr'r : r' < r) {g : (i : CutIndex) → cutY R hbd i → Bool}
    (hg : IsSol R hbd r' g) {i : CutIndex} {t : ↥(Ico (0 : ℝ) 1)}
    {y : cutY R hbd i} (hy : ((tameLocalCutGluing R hbd i).q y : Z) = R.ray.rho t)
    (ht' : (t : ℝ) < r') : glueF R hbd h i y = g i y := by
  classical
  have htr : (t : ℝ) < r := lt_trans ht' hr'r
  have hray : ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho := ⟨t, hy.symm⟩
  have hparam : rayParam R hray = t := by
    apply rayParam_eq_of_rho_eq
    exact hy.symm
  let rt : ℝ := ((t : ℝ) + r) / 2
  have hrt : rt < r := by simp only [rt]; linarith
  let gm := Classical.choose (h rt hrt)
  have hgm : IsSol R hbd rt gm := Classical.choose_spec (h rt hrt)
  have htmin : (t : ℝ) < min r' rt := lt_min ht' (by simp only [rt]; linarith)
  have hminpos : 0 < min r' rt := lt_of_le_of_lt t.property.1 htmin
  have heq := eq_of_isSol R hbd hminpos
    (isSol_mono R hbd hg (min_le_left _ _))
    (isSol_mono R hbd hgm (min_le_right _ _)) hy htmin
  unfold glueF
  rw [dif_pos hray]
  have htrp : (rayParam R hray : ℝ) < r := by rw [hparam]; exact htr
  rw [dif_pos htrp]
  subst hparam
  exact heq.symm

lemma solvable_limit (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h : ∀ r' : ℝ, r' < r → Solvable R hbd r') : Solvable R hbd r := by
  classical
  refine ⟨glueF R hbd h, ?_, ?_, ?_, ?_⟩
  · intro i t y hy ht
    let r' : ℝ := ((t : ℝ) + r) / 2
    have htr'r : r' < r := by simp only [r']; linarith
    have htr' : (t : ℝ) < r' := by simp only [r']; linarith
    let g := Classical.choose (h r' htr'r)
    have hg : IsSol R hbd r' g := Classical.choose_spec (h r' htr'r)
    rcases hg.1 i t y hy htr' with ⟨U0, hU0, hgU⟩
    have hV : {t' : ↥(Ico (0 : ℝ) 1) | (t' : ℝ) < r'} ∈ 𝓝 t :=
      (isOpen_Iio.preimage continuous_subtypeVal).mem_nhds htr'
    rcases ray_local_inverse R t _ hV with ⟨Uz, hUz, hinv⟩
    have hUz' : (fun y' : cutY R hbd i =>
        ((tameLocalCutGluing R hbd i).q y' : Z)) ⁻¹' Uz ∈ 𝓝 y :=
      (continuous_subtypeVal.comp (tameLocalCutGluing R hbd i).q.continuous).continuousAt.preimage_mem_nhds
        (by
          change Uz ∈ 𝓝 (((tameLocalCutGluing R hbd i).q y : Z))
          rw [hy]; exact hUz)
    refine ⟨U0 ∩ _, Filter.inter_mem hU0 hUz', ?_⟩
    intro y' hy' t' hy'eq ht''
    obtain ⟨hyU0, hyUz⟩ := hy'
    have ht'lt : (t' : ℝ) < r' := by
      apply hinv t'
      rw [← hy'eq]
      exact hyUz
    have hgEq := hgU y' hyU0 t' hy'eq ht'lt
    rw [glueF_eq R hbd h htr'r hg hy'eq ht'lt,
        glueF_eq R hbd h htr'r hg hy htr']
    exact hgEq
  · intro t y hy ht
    let r' : ℝ := ((t : ℝ) + r) / 2
    have htr'r : r' < r := by simp only [r']; linarith
    have htr' : (t : ℝ) < r' := by simp only [r']; linarith
    let g := Classical.choose (h r' htr'r)
    have hg : IsSol R hbd r' g := Classical.choose_spec (h r' htr'r)
    rw [glueF_eq R hbd h htr'r hg hy htr']
    exact hg.2.1 t y hy htr'
  · intro i j t hi hj y hy ht
    let r' : ℝ := ((t : ℝ) + r) / 2
    have htr'r : r' < r := by simp only [r']; linarith
    have htr' : (t : ℝ) < r' := by simp only [r']; linarith
    let g := Classical.choose (h r' htr'r)
    have hg : IsSol R hbd r' g := Classical.choose_spec (h r' htr'r)
    have hqj : ((tameLocalCutGluing R hbd j).q
        (tameOverlapHomeo R hbd i j y).val : Z) = R.ray.rho t := by
      rw [tameOverlapHomeo_q_comm R hbd i j y]; exact hy
    rw [glueF_eq R hbd h htr'r hg hqj htr',
        glueF_eq R hbd h htr'r hg hy htr']
    exact hg.2.2.1 i j t hi hj y hy htr'
  · intro i t hi ht
    let r' : ℝ := ((t : ℝ) + r) / 2
    have htr'r : r' < r := by simp only [r']; linarith
    have htr' : (t : ℝ) < r' := by simp only [r']; linarith
    let g := Classical.choose (h r' htr'r)
    have hg : IsSol R hbd r' g := Classical.choose_spec (h r' htr'r)
    rw [glueF_eq R hbd h htr'r hg (bankUpper_q R hbd i t hi) htr',
        glueF_eq R hbd h htr'r hg (bankLower_q R hbd i t hi) htr']
    exact hg.2.2.2 i t hi htr'

lemma solvable_one (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hloc : BankFlipLocal R hbd) (hcoc : BankFlipCocycle R hbd) :
    Solvable R hbd 1 := by
  classical
  have hbase : Solvable R hbd (baseDelta R) := solvable_baseDelta R hbd hloc hcoc
  have hbdpos : 0 < baseDelta R := baseDelta_pos R
  have hbdlt : baseDelta R < 1 := baseDelta_lt_one R
  let S : Set ℝ := {r | baseDelta R ≤ r ∧ r ≤ 1 ∧ Solvable R hbd r}
  have hSne : S.Nonempty := ⟨baseDelta R, le_rfl, le_of_lt hbdlt, hbase⟩
  have hSbdd : BddAbove S := ⟨1, fun r hr => hr.2.1⟩
  let R0 : ℝ := sSup S
  have hR0ge : baseDelta R ≤ R0 := le_csSup hSbdd ⟨le_rfl, le_of_lt hbdlt, hbase⟩
  have hR0le : R0 ≤ 1 := csSup_le hSne (fun r hr => hr.2.1)
  have hR0pos : 0 < R0 := lt_of_lt_of_le hbdpos hR0ge
  have hR0sol : Solvable R hbd R0 := by
    apply solvable_limit R hbd hR0pos hR0le
    intro r' hr'
    by_cases hbasele : baseDelta R ≤ r'
    · obtain ⟨s, hsS, hlt⟩ := exists_lt_of_lt_csSup hSne (by simpa [R0] using hr')
      exact solvable_mono R hbd hsS.2.2 (le_of_lt hlt)
    · exact solvable_mono R hbd hbase (le_of_lt (lt_of_not_ge hbasele))
  have hR0eq : R0 = 1 := by
    by_contra hne
    have hlt1 : R0 < 1 := lt_of_le_of_ne hR0le hne
    rcases solvable_extend R hbd hloc hcoc hR0pos hlt1 hR0ge hR0sol with
      ⟨r', hr'gt, hr'le, hsol'⟩
    have hmemS : r' ∈ S := ⟨le_trans hR0ge (le_of_lt hr'gt), hr'le, hsol'⟩
    have hle : r' ≤ R0 := le_csSup hSbdd hmemS
    linarith
  rwa [hR0eq] at hR0sol

theorem exists_global_bank_label_of_flip (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd)
    (hloc : BankFlipLocal R hbd) (hcoc : BankFlipCocycle R hbd) :
    ∃ sig : (i : CutIndex) → cutY R hbd i → Bool,
      (∀ i y, ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
      ∧ (∀ y : cutY R hbd (some none),
          ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
          |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
            sig (some none) y = tameSide R hbd (some none) y)
      ∧ (∀ i j y,
          ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
            sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val) :=
  exists_global_bank_label_of_solvable R hbd (solvable_one R hbd hloc hcoc)

lemma solvable_one_unconditional (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    Solvable R hbd 1 :=
  solvable_one R hbd (bankFlip_local R hbd) (bankFlip_cocycle R hbd)

/-- **A global bank label for the tame-ray cut boundary.**  The label is locally constant on
every chart piece over the ray, agrees with `tameSide` on the base chart, and is invariant under
the overlap homeomorphisms. -/
theorem exists_global_bank_label (R : TameBoundaryRay Z bd p) (hbd : IsClosed bd) :
    ∃ sig : (i : CutIndex) → cutY R hbd i → Bool,
      (∀ i y, ((tameLocalCutGluing R hbd i).q y : Z) ∈ range R.ray.rho →
        ∃ U ∈ 𝓝 y, ∀ y' ∈ U,
          ((tameLocalCutGluing R hbd i).q y' : Z) ∈ range R.ray.rho → sig i y' = sig i y)
      ∧ (∀ y : cutY R hbd (some none),
          ((tameLocalCutGluing R hbd (some none)).q y : Z) ∈ range R.ray.rho →
          |(baseLocalCutGluing.q y.val).val.2| < tameBaseEdgeEps R →
            sig (some none) y = tameSide R hbd (some none) y)
      ∧ (∀ i j y,
          ((tameLocalCutGluing R hbd i).q y.val : Z) ∈ range R.ray.rho →
            sig j (tameOverlapHomeo R hbd i j y).val = sig i y.val) :=
  exists_global_bank_label_of_flip R hbd (bankFlip_local R hbd) (bankFlip_cocycle R hbd)

/-!
## Remaining inputs for the unconditional global bank label

`exists_global_bank_label_of_solvable` converts a global correction family
`Solvable R hbd 1` into the required `σ`.  The initial interval is supplied by
`solvable_base`, which uses `BankFlipLocal` and `BankFlipCocycle`.  The missing
steps from that initial interval to `Solvable R hbd 1` are:

* `solvable_limit`: if `0 < r ≤ 1` and `Solvable R hbd r'` for every `r' < r`, then
  `Solvable R hbd r`.  The ingredients (uniqueness `eq_of_isSol`, local invertibility
  `ray_local_inverse`) are proved above.
* `solvable_extend`: if `0 < r < 1` and `Solvable R hbd r`, then there is `r' > r`
  with `r' ≤ 1` and `Solvable R hbd r'`.  Extending across `r` uses a reference
  chart at the endpoint and the cocycle; to keep the base-chart condition `F2` on
  the newly covered interval one also needs the ray part of `goodBaseChart.source`
  to be an initial interval, e.g.
  `∀ t, R.ray.rho t ∈ cutCover R hbd (some none) → (t : ℝ) < baseDelta R`.
  In the current module system this cannot be derived from `goodBaseChart_source`
  because `TauCeti.baseTargetCut` and `TauCeti.baseHalfStripChart` are not
  `@[expose]`d, so their defining equations (`baseTargetCut.eq_1`,
  `baseHalfStripChart.eq_1`) are not available downstream; `lake env lean` reports
  `Unknown constant TauCeti.baseTargetCut.eq_1`.
  The predicate `BaseChartInitial` records this input.
* `BankFlipLocal` and `BankFlipCocycle`: local constancy and the cocycle identity
  for `bankFlip`.  Both follow from the explicit chart transitions
  (`baseIntTransition`, `intTransition`) and the `UpperToUpper`/`UpperToLower`
  dichotomy of `PlaneSlitSide`; they are not formalized here.
-/

end
end TauCeti

