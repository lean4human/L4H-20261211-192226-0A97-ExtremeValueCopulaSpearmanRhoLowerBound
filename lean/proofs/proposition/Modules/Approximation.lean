import Mathlib.Data.Finset.Sort
import CopulaBasic
import PickandsExtract
import PiecewiseAlgebra
import PiecewiseMeasure

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace EVC0A97

/-- The triangular lower-bound Pickands function `t ↦ max t (1 - t)`. -/
noncomputable def plTri : PLPickands 1 where
  x := ![0, 1 / 2, 1]
  y := ![1, 1 / 2, 1]
  hx0 := rfl
  hx_last := rfl
  hy0 := rfl
  hy_last := rfl
  hx_mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  hy_lo := by
    intro i
    fin_cases i <;> norm_num
  hy_hi := by
    intro i
    fin_cases i <;> norm_num
  hslope_mono := by
    intro i
    fin_cases i
    norm_num

lemma plTri_eq_max {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    plTri.plEval t = max t (1 - t) := by
  by_cases h : t ≤ 1 / 2
  · have hmem : t ∈ Icc (plTri.x (0 : Fin 2).castSucc) (plTri.x (0 : Fin 2).succ) := by
      change 0 ≤ t ∧ t ≤ 1 / 2; exact ⟨ht.1, h⟩
    rw [plTri.plEval_eq_segVal 0 hmem]
    unfold PLPickands.segVal PLPickands.slope
    have hmax : max t (1 - t) = 1 - t := max_eq_right (by linarith)
    rw [hmax]; norm_num [plTri]; ring
  · push Not at h
    have hmem : t ∈ Icc (plTri.x (1 : Fin 2).castSucc) (plTri.x (1 : Fin 2).succ) := by
      change 1 / 2 ≤ t ∧ t ≤ 1; exact ⟨h.le, ht.2⟩
    rw [plTri.plEval_eq_segVal 1 hmem]
    unfold PLPickands.segVal PLPickands.slope
    have hmax : max t (1 - t) = t := max_eq_left (by linarith)
    rw [hmax]; norm_num [plTri]

/-- Every piecewise linear Pickands function is 1-Lipschitz on `[0, 1]`. -/
lemma plEval_lipschitz_one {n : ℕ} (P : PLPickands n) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |P.plEval t - P.plEval s| ≤ |t - s| := by
  have hseg : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      |P.plEval b - P.plEval a| ≤ b - a := by
    intro a b ha hb hab
    have haux : ∀ (r m : ℕ) (hm : m < n + 1) (hr : m + r < n + 1) (a : ℝ),
        a ∈ Icc (P.x (⟨m, hm⟩ : Fin (n + 1)).castSucc) (P.x (⟨m, hm⟩ : Fin (n + 1)).succ) →
        b ∈ Icc (P.x (⟨m + r, hr⟩ : Fin (n + 1)).castSucc) (P.x (⟨m + r, hr⟩ : Fin (n + 1)).succ) →
        a ≤ b → |P.plEval b - P.plEval a| ≤ b - a := by
      intro r
      induction r with
      | zero =>
        intro m hm hr a ham hbm hab'
        have hm_eq : (⟨m + 0, hr⟩ : Fin (n + 1)) = ⟨m, hm⟩ := Fin.ext (by simp)
        rw [hm_eq] at hbm
        rw [P.plEval_eq_segVal ⟨m, hm⟩ hbm, P.plEval_eq_segVal ⟨m, hm⟩ ham]
        have hd : P.segVal ⟨m, hm⟩ b - P.segVal ⟨m, hm⟩ a = P.slope ⟨m, hm⟩ * (b - a) := by
          unfold PLPickands.segVal; ring
        rw [hd, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab')]
        have hsl : |P.slope ⟨m, hm⟩| ≤ 1 := abs_le.mpr ⟨P.slope_ge_neg_one _, P.slope_le_one _⟩
        nlinarith
      | succ r ihr =>
        intro m hm hr a ham hbm _
        have hm1 : m + 1 < n + 1 := by omega
        set mid := P.x ⟨m + 1, by omega⟩
        have ham_le : a ≤ mid := ham.2
        have hmid_le : mid ≤ b := by
          have := P.hx_mono.monotone (show (⟨m + 1, by omega⟩ : Fin (n + 2)) ≤ ⟨m + (r + 1), by omega⟩ by
            change m + 1 ≤ m + (r + 1); omega)
          exact this.trans hbm.1
        have hmid_mem_m : mid ∈ Icc (P.x (⟨m, hm⟩ : Fin (n + 1)).castSucc) (P.x (⟨m, hm⟩ : Fin (n + 1)).succ) :=
          ⟨(P.hx_mono (⟨m, hm⟩ : Fin (n + 1)).castSucc_lt_succ).le, le_rfl⟩
        have hmid_mem_m1 : mid ∈ Icc (P.x (⟨m + 1, hm1⟩ : Fin (n + 1)).castSucc) (P.x (⟨m + 1, hm1⟩ : Fin (n + 1)).succ) :=
          ⟨le_rfl, (P.hx_mono (⟨m + 1, hm1⟩ : Fin (n + 1)).castSucc_lt_succ).le⟩
        have h1 : |P.plEval mid - P.plEval a| ≤ mid - a := by
          rw [P.plEval_eq_segVal ⟨m, hm⟩ hmid_mem_m, P.plEval_eq_segVal ⟨m, hm⟩ ham]
          have hd : P.segVal ⟨m, hm⟩ mid - P.segVal ⟨m, hm⟩ a = P.slope ⟨m, hm⟩ * (mid - a) := by
            unfold PLPickands.segVal; ring
          rw [hd, abs_mul, abs_of_nonneg (sub_nonneg.mpr ham_le)]
          have hsl : |P.slope ⟨m, hm⟩| ≤ 1 := abs_le.mpr ⟨P.slope_ge_neg_one _, P.slope_le_one _⟩
          nlinarith
        have hbm' : b ∈ Icc (P.x (⟨m + 1 + r, by omega⟩ : Fin (n + 1)).castSucc)
            (P.x (⟨m + 1 + r, by omega⟩ : Fin (n + 1)).succ) := by
          have heq : (⟨m + 1 + r, by omega⟩ : Fin (n + 1)) = ⟨m + (r + 1), hr⟩ := Fin.ext (by dsimp; omega)
          rwa [heq]
        have h2 : |P.plEval b - P.plEval mid| ≤ b - mid :=
          ihr (m + 1) hm1 (by omega) mid hmid_mem_m1 hbm' hmid_le
        calc |P.plEval b - P.plEval a|
            = |(P.plEval b - P.plEval mid) + (P.plEval mid - P.plEval a)| := by ring_nf
          _ ≤ |P.plEval b - P.plEval mid| + |P.plEval mid - P.plEval a| := abs_add_le _ _
          _ ≤ (b - mid) + (mid - a) := add_le_add h2 h1
          _ = b - a := by ring
    obtain ⟨j, hj⟩ := P.exists_seg_of_mem_Icc ha
    obtain ⟨k, hk⟩ := P.exists_seg_of_mem_Icc hb
    by_cases hjk : j.val ≤ k.val
    · have hk' : b ∈ Icc (P.x (⟨j.val + (k.val - j.val), by omega⟩ : Fin (n + 1)).castSucc)
          (P.x (⟨j.val + (k.val - j.val), by omega⟩ : Fin (n + 1)).succ) := by
        have heq : (⟨j.val + (k.val - j.val), by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
        rwa [heq]
      exact haux (k.val - j.val) j.val j.isLt (by omega) a hj hk' hab
    · have hge : k.val < j.val := Nat.lt_of_not_ge hjk
      have hx_le : P.x k.succ ≤ P.x j.castSucc :=
        P.hx_mono.monotone (show k.succ ≤ j.castSucc by change k.val + 1 ≤ j.val; omega)
      have hab_eq : a = b := le_antisymm hab (hk.2.trans (hx_le.trans hj.1))
      subst hab_eq; simp
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hseg s t hs ht h
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr h)]; exact hseg t s ht hs h

/-- Any convex Pickands function on `[0, 1]` is 1-Lipschitz on `[0, 1]`. -/
lemma pickands_lipschitz_one {A : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) A)
    (hlo : ∀ t ∈ Icc (0 : ℝ) 1, max t (1 - t) ≤ A t)
    (hhi : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |A t - A s| ≤ |t - s| := by
  have hord : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      |A b - A a| ≤ b - a := by
    intro a b ha hb hab
    have hlow : -(b - a) ≤ A b - A a := by
      by_cases ha0 : a = 0
      · subst ha0
        have hA0 : A 0 = 1 := le_antisymm (hhi 0 ha) (by linarith [hlo 0 ha, le_max_right (0 : ℝ) (1 - 0)])
        have := hlo b hb
        linarith [le_max_right b (1 - b)]
      · have h0lt : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
        have hsec := hconv.slope_mono_adjacent (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hb h0lt hab
        have hA0 : A 0 = 1 := le_antisymm (hhi 0 (by norm_num)) (by linarith [hlo 0 (by norm_num), le_max_right (0 : ℝ) (1 - 0)])
        have hsl0 : -1 ≤ (A a - A 0) / (a - 0) := by
          rw [hA0, sub_zero, le_div_iff₀ h0lt]
          linarith [hlo a ha, le_max_right a (1 - a)]
        have : -1 ≤ (A b - A a) / (b - a) := hsl0.trans hsec
        have := (le_div_iff₀ (sub_pos.mpr hab)).mp this
        linarith
    have hupp : A b - A a ≤ b - a := by
      by_cases hb1 : b = 1
      · subst hb1
        have hA1 : A 1 = 1 := le_antisymm (hhi 1 hb) (by linarith [hlo 1 hb, le_max_left (1 : ℝ) (1 - 1)])
        have := hlo a ha
        linarith [le_max_left a (1 - a)]
      · have hblt : b < 1 := lt_of_le_of_ne hb.2 hb1
        have hsec := hconv.slope_mono_adjacent ha (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hab hblt
        have hA1 : A 1 = 1 := le_antisymm (hhi 1 (by norm_num)) (by linarith [hlo 1 (by norm_num), le_max_left (1 : ℝ) (1 - 1)])
        have hsl1 : (A 1 - A b) / (1 - b) ≤ 1 := by
          rw [hA1, div_le_iff₀ (sub_pos.mpr hblt)]
          linarith [hlo b hb, le_max_left b (1 - b)]
        have : (A b - A a) / (b - a) ≤ 1 := hsec.trans hsl1
        have := (div_le_iff₀ (sub_pos.mpr hab)).mp this
        linarith
    exact abs_le.mpr ⟨hlow, hupp⟩
  rcases lt_trichotomy s t with h | rfl | h
  · rw [abs_of_pos (sub_pos.mpr h)]; exact hord s t hs ht h
  · simp
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_pos (sub_pos.mpr h)]; exact hord t s ht hs h

/-- Existence of a supporting affine line `t ↦ A c + m * (t - c)` with `m ∈ [-1, 1]` below a convex Pickands function. -/
lemma exists_supporting_slope {A : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) A)
    (hlo : ∀ t ∈ Icc (0 : ℝ) 1, max t (1 - t) ≤ A t)
    (hhi : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ 1)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ m ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, A c + m * (t - c) ≤ A t := by
  let S : Set ℝ := (fun s => (A c - A s) / (c - s)) '' Ico 0 c
  have hS_ne : S.Nonempty := ⟨(A c - A 0) / (c - 0), 0, ⟨le_rfl, hc.1⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, by
    rintro _ ⟨s, hs, rfl⟩
    have hlip := pickands_lipschitz_one hconv hlo hhi ⟨hs.1, (hs.2.trans hc.2).le⟩ (Ioo_subset_Icc_self hc)
    rw [abs_of_pos (sub_pos.mpr hs.2)] at hlip
    exact (div_le_iff₀ (sub_pos.mpr hs.2)).mpr (by linarith [(abs_le.mp hlip).2])⟩
  set m := sSup S
  have h0_in : (A c - A 0) / (c - 0) ∈ S := ⟨0, ⟨le_rfl, hc.1⟩, rfl⟩
  have hm_lo : -1 ≤ m := by
    have hlip := pickands_lipschitz_one hconv hlo hhi (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (Ioo_subset_Icc_self hc)
    rw [sub_zero, abs_of_pos hc.1] at hlip
    have h0ge : -1 ≤ (A c - A 0) / (c - 0) := by
      rw [sub_zero, le_div_iff₀ hc.1]; linarith [(abs_le.mp hlip).1]
    exact h0ge.trans (le_csSup hS_bdd h0_in)
  have hm_hi : m ≤ 1 := csSup_le hS_ne fun _ hr => by
    obtain ⟨s, hs, rfl⟩ := hr
    have hlip := pickands_lipschitz_one hconv hlo hhi ⟨hs.1, (hs.2.trans hc.2).le⟩ (Ioo_subset_Icc_self hc)
    rw [abs_of_pos (sub_pos.mpr hs.2)] at hlip
    exact (div_le_iff₀ (sub_pos.mpr hs.2)).mpr (by linarith [(abs_le.mp hlip).2])
  refine ⟨m, ⟨hm_lo, hm_hi⟩, fun t ht => ?_⟩
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · have hmem : (A c - A t) / (c - t) ∈ S := ⟨t, ⟨ht.1, hlt⟩, rfl⟩
    have hle : (A c - A t) / (c - t) ≤ m := le_csSup hS_bdd hmem
    have := (div_le_iff₀ (sub_pos.mpr hlt)).mp hle
    linarith
  · simp
  · have hle : m ≤ (A t - A c) / (t - c) := csSup_le hS_ne fun _ hr => by
      obtain ⟨s, hs, rfl⟩ := hr
      exact hconv.slope_mono_adjacent ⟨hs.1, (hs.2.trans hc.2).le⟩ ht hs.2 hgt
    have := (le_div_iff₀ (sub_pos.mpr hgt)).mp hle
    linarith

/-- Taking the pointwise maximum of a piecewise linear Pickands function with an admissible affine line
yields another piecewise linear Pickands function. -/
lemma exists_plPickands_max_affine {n : ℕ} (P : PLPickands n) {a b : ℝ}
    (_ha : a ∈ Icc (-1 : ℝ) 1) (hL0 : b ≤ 1) (hL1 : a + b ≤ 1) :
    ∃ (m : ℕ) (Q : PLPickands m),
      ∀ t ∈ Icc (0 : ℝ) 1, Q.plEval t = max (P.plEval t) (a * t + b) := by
  let L : ℝ → ℝ := fun t => a * t + b
  let f : ℝ → ℝ := fun t => max (P.plEval t) (L t)
  let g : ℝ → ℝ := fun t => L t - P.plEval t
  have hL_le1 : ∀ t ∈ Icc (0 : ℝ) 1, L t ≤ 1 := fun t ht => by
    dsimp [L]; nlinarith [ht.1, ht.2, hL0, hL1]
  have hf_lo : ∀ t ∈ Icc (0 : ℝ) 1, max t (1 - t) ≤ f t := fun t ht =>
    le_trans (P.plEval_bounds ht).1 (le_max_left _ _)
  have hf_hi : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 1 := fun t ht =>
    max_le (P.plEval_bounds ht).2 (hL_le1 t ht)
  have hf_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
    refine ⟨convex_Icc 0 1, fun s hs t ht u v hu hv huv => ?_⟩
    simp only [smul_eq_mul, f]
    apply max_le
    · have h1 := P.plEval_convex.2 hs ht hu hv huv
      simp only [smul_eq_mul] at h1
      exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
    · have haff' : L (u * s + v * t) = u * L s + v * L t := by
        dsimp [L]
        calc a * (u * s + v * t) + b = a * (u * s + v * t) + (u + v) * b := by rw [huv, one_mul]
          _ = u * (a * s + b) + v * (a * t + b) := by ring
      rw [haff']
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)
  have hg_cont : Continuous g :=
    ((continuous_const.mul continuous_id).add continuous_const).sub P.plEval_continuous
  have hg_conc : ∀ s t u v : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      0 ≤ u → 0 ≤ v → u + v = 1 → u * g s + v * g t ≤ g (u * s + v * t) := by
    intro s t u v hs ht hu hv huv
    have h1 := P.plEval_convex.2 hs ht hu hv huv
    simp only [smul_eq_mul] at h1
    dsimp [g, L]
    have haff : a * (u * s + v * t) + b = u * (a * s + b) + v * (a * t + b) := by
      calc a * (u * s + v * t) + b = a * (u * s + v * t) + (u + v) * b := by rw [huv, one_mul]
        _ = u * (a * s + b) + v * (a * t + b) := by ring
    linarith
  have hP0 : P.plEval 0 = 1 := by simpa [P.hx0, P.hy0] using P.plEval_x 0
  have hP1 : P.plEval 1 = 1 := by simpa [P.hx_last, P.hy_last] using P.plEval_x (Fin.last (n + 1))
  have hg0 : g 0 ≤ 0 := by
    dsimp [g, L]; rw [hP0]; linarith
  have hg1 : g 1 ≤ 0 := by
    dsimp [g, L]; rw [hP1]; linarith
  by_cases hneg : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ 0
  · refine ⟨n, P, fun t ht => ?_⟩
    exact (max_eq_left (sub_nonpos.mp (hneg t ht))).symm
  push Not at hneg
  obtain ⟨t0, ht0_mem, ht0_pos⟩ := hneg
  let Spos : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | 0 < g t}
  have hSpos_ne : Spos.Nonempty := ⟨t0, ht0_mem, ht0_pos⟩
  have hSpos_bl : BddBelow Spos := ⟨0, fun _ h => h.1.1⟩
  have hSpos_bu : BddAbove Spos := ⟨1, fun _ h => h.1.2⟩
  set tL := sInf Spos
  set tR := sSup Spos
  have htL_ge : 0 ≤ tL := le_csInf hSpos_ne fun _ h => h.1.1
  have htL_le_t0 : tL ≤ t0 := csInf_le hSpos_bl ⟨ht0_mem, ht0_pos⟩
  have ht0_le_tR : t0 ≤ tR := le_csSup hSpos_bu ⟨ht0_mem, ht0_pos⟩
  have htR_le : tR ≤ 1 := csSup_le hSpos_ne fun _ h => h.1.2
  have htL_mem : tL ∈ Icc (0 : ℝ) 1 := ⟨htL_ge, htL_le_t0.trans ht0_mem.2⟩
  have htR_mem : tR ∈ Icc (0 : ℝ) 1 := ⟨ht0_mem.1.trans ht0_le_tR, htR_le⟩
  have htL_lt_tR : tL < tR := by
    have h0_lt : 0 < t0 := lt_of_le_of_ne ht0_mem.1 fun heq => by linarith [heq ▸ hg0]
    have h1_lt : t0 < 1 := lt_of_le_of_ne ht0_mem.2 fun heq => by linarith [heq ▸ hg1]
    have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {t | 0 < g t}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hg_cont)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t0 ⟨⟨h0_lt, h1_lt⟩, ht0_pos⟩
    have hlo_in : t0 - δ / 2 ∈ Spos := by
      have hm := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show t0 - δ / 2 - t0 = -(δ / 2) by ring,
            abs_neg, abs_of_pos (by linarith)]
        linarith)
      exact ⟨Ioo_subset_Icc_self hm.1, hm.2⟩
    have h1 : tL ≤ t0 - δ / 2 := csInf_le hSpos_bl hlo_in
    linarith
  have hg_tL_eq : g tL = 0 := by
    have hge : 0 ≤ g tL := by
      have hcl : tL ∈ closure Spos := csInf_mem_closure hSpos_ne hSpos_bl
      exact (isClosed_le continuous_const hg_cont).closure_subset_iff.mpr (fun _ h => h.2.le) hcl
    have hle : g tL ≤ 0 := by
      by_cases htL0 : tL = 0
      · rwa [htL0]
      · have hp : 0 < tL := lt_of_le_of_ne htL_ge (Ne.symm htL0)
        have hlim : Tendsto g (𝓝[<] tL) (𝓝 (g tL)) :=
          (hg_cont.tendsto tL).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s in 𝓝[<] tL, g s ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsLT hp] with s hs
          by_contra hc; push Not at hc
          have : tL ≤ s := csInf_le hSpos_bl ⟨⟨hs.1.le, hs.2.le.trans htL_mem.2⟩, hc⟩
          linarith [hs.2]
        exact le_of_tendsto hlim hev
    linarith
  have hg_tR_eq : g tR = 0 := by
    have hge : 0 ≤ g tR := by
      have hcl : tR ∈ closure Spos := csSup_mem_closure hSpos_ne hSpos_bu
      exact (isClosed_le continuous_const hg_cont).closure_subset_iff.mpr (fun _ h => h.2.le) hcl
    have hle : g tR ≤ 0 := by
      by_cases htR1 : tR = 1
      · rwa [htR1]
      · have hp : tR < 1 := lt_of_le_of_ne htR_le htR1
        have hlim : Tendsto g (𝓝[>] tR) (𝓝 (g tR)) :=
          (hg_cont.tendsto tR).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s in 𝓝[>] tR, g s ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsGT hp] with s hs
          by_contra hc; push Not at hc
          have : s ≤ tR := le_csSup hSpos_bu ⟨⟨htR_mem.1.trans hs.1.le, hs.2.le⟩, hc⟩
          linarith [hs.1]
        exact le_of_tendsto hlim hev
    linarith
  have hg_mid_nn : ∀ t ∈ Icc tL tR, 0 ≤ g t := fun t ht => by
    have hd : 0 < tR - tL := sub_pos.mpr htL_lt_tR
    set w := (t - tL) / (tR - tL)
    have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr ht.1) hd.le
    have hw1 : w ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right ht.2 _)
    have heq : (1 - w) * tL + w * tR = t := by dsimp [w]; field_simp [hd.ne']; ring
    have hc := hg_conc tL tR (1 - w) w htL_mem htR_mem (by linarith) hw0 (by ring)
    rw [heq, hg_tL_eq, hg_tR_eq] at hc; linarith
  have hg_left_np : ∀ t ∈ Icc (0 : ℝ) tL, g t ≤ 0 := fun t ht => by
    by_cases heq : t = tL
    · rw [heq, hg_tL_eq]
    · by_contra hc; push Not at hc
      have : tL ≤ t := csInf_le hSpos_bl ⟨⟨ht.1, ht.2.trans htL_mem.2⟩, hc⟩
      linarith [lt_of_le_of_ne ht.2 heq]
  have hg_right_np : ∀ t ∈ Icc tR (1 : ℝ), g t ≤ 0 := fun t ht => by
    by_cases heq : t = tR
    · rw [heq, hg_tR_eq]
    · by_contra hc; push Not at hc
      have : t ≤ tR := le_csSup hSpos_bu ⟨⟨htR_mem.1.trans ht.1, ht.2⟩, hc⟩
      linarith [lt_of_le_of_ne ht.1 (Ne.symm heq)]
  -- Build sorted breakpoint set K
  let K : Finset ℝ :=
    ({0, 1, tL, tR} : Finset ℝ) ∪
      Finset.univ.image (fun i : Fin (n + 2) => if P.x i ≤ tL ∨ tR ≤ P.x i then P.x i else tL)
  have hK_sub : ∀ z ∈ K, z ∈ Icc (0 : ℝ) 1 := by
    intro z hz
    simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | ⟨i, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact htL_mem
    · exact htR_mem
    · split_ifs
      · exact P.x_mem_Icc i
      · exact htL_mem
  let xs : List ℝ := K.sort (· ≤ ·)
  have hxs_nodup : xs.Nodup := K.sort_nodup (· ≤ ·)
  have hxs_lt : xs.Pairwise (· < ·) := by
    have hp := K.pairwise_sort (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hp i j hi hj hij
      have hne := List.nodup_iff_injective_getElem.mp hxs_nodup |>.ne (show (⟨i, hi⟩ : Fin xs.length) ≠ ⟨j, hj⟩ by
        intro h; exact (Nat.ne_of_lt hij) (congrArg Fin.val h))
      exact lt_of_le_of_ne hle hne)
  have hxs_mem : ∀ z : ℝ, z ∈ xs ↔ z ∈ K := fun z => K.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ K := by simp [K]
  have h1_mem : (1 : ℝ) ∈ K := by simp [K]
  have htL_K : tL ∈ K := by simp [K]
  have htR_K : tR ∈ K := by simp [K]
  have hlen_ge : 2 ≤ xs.length := by
    have h0' : (0 : ℝ) ∈ xs := (hxs_mem 0).mpr h0_mem
    have h1' : (1 : ℝ) ∈ xs := (hxs_mem 1).mpr h1_mem
    by_contra hlt; push Not at hlt
    have : xs.length ≤ 1 := by omega
    obtain ⟨i0, hi0, h0eq⟩ := List.getElem_of_mem h0'
    obtain ⟨i1, hi1, h1eq⟩ := List.getElem_of_mem h1'
    have hi_eq : i0 = i1 := by omega
    subst hi_eq
    have h01 : (0 : ℝ) = 1 := h0eq.symm.trans h1eq
    norm_num at h01
  set m := xs.length - 2
  have hmlen : m + 2 = xs.length := by omega
  let qx : Fin (m + 2) → ℝ := fun i => xs[i.val]'(by omega)
  let qy : Fin (m + 2) → ℝ := fun i => f (qx i)
  have hqx_mono : StrictMono qx := fun i j hij =>
    List.pairwise_iff_getElem.mp hxs_lt i.val j.val (by omega) (by omega) hij
  have hqx_mem : ∀ i : Fin (m + 2), qx i ∈ Icc (0 : ℝ) 1 := fun i =>
    hK_sub _ ((hxs_mem _).mp (List.getElem_mem _))
  have hqx0 : qx 0 = 0 := by
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((hxs_mem 0).mpr h0_mem)
    have hle : qx 0 ≤ 0 := by
      have := hqx_mono.monotone (show (0 : Fin (m + 2)) ≤ ⟨j, by omega⟩ by exact Nat.zero_le j)
      simpa [qx, hjeq] using this
    exact le_antisymm hle (hqx_mem 0).1
  have hqx_last : qx (Fin.last (m + 1)) = 1 := by
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((hxs_mem 1).mpr h1_mem)
    have hge : 1 ≤ qx (Fin.last (m + 1)) := by
      have := hqx_mono.monotone (show (⟨j, by omega⟩ : Fin (m + 2)) ≤ Fin.last (m + 1) by
        change j ≤ m + 1; omega)
      simpa [qx, hjeq] using this
    exact le_antisymm (hqx_mem _).2 hge
  have hqy0 : qy 0 = 1 := by
    dsimp [qy]; rw [hqx0]; dsimp [f, L]
    rw [hP0]; exact max_eq_left (by linarith)
  have hqy_last : qy (Fin.last (m + 1)) = 1 := by
    dsimp [qy]; rw [hqx_last]; dsimp [f, L]
    rw [hP1]; exact max_eq_left (by linarith)
  let Q : PLPickands m :=
    { x := qx
      y := qy
      hx0 := hqx0
      hx_last := hqx_last
      hy0 := hqy0
      hy_last := hqy_last
      hx_mono := hqx_mono
      hy_lo := fun i => hf_lo (qx i) (hqx_mem i)
      hy_hi := fun i => hf_hi (qx i) (hqx_mem i)
      hslope_mono := fun i => by
        let i0 : Fin (m + 2) := ⟨i.val, by omega⟩
        let i1 : Fin (m + 2) := ⟨i.val + 1, by omega⟩
        let i2 : Fin (m + 2) := ⟨i.val + 2, by omega⟩
        exact hf_conv.slope_mono_adjacent (hqx_mem i0) (hqx_mem i2)
          (hqx_mono (show i0 < i1 from Fin.mk_lt_mk.mpr (by omega)))
          (hqx_mono (show i1 < i2 from Fin.mk_lt_mk.mpr (by omega))) }
  refine ⟨m, Q, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := Q.exists_seg_of_mem_Icc ht
  rw [Q.plEval_eq_segVal k hk]
  have hno_K_between : ∀ z ∈ K, ¬ (qx k.castSucc < z ∧ z < qx k.succ) := by
    intro z hz ⟨h1, h2⟩
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((hxs_mem z).mpr hz)
    have hlt1 : k.val < j := by
      by_contra hc; push Not at hc
      have := hqx_mono.monotone (show (⟨j, by omega⟩ : Fin (m + 2)) ≤ k.castSucc by exact hc)
      dsimp [qx] at this h1; linarith
    have hlt2 : j < k.val + 1 := by
      by_contra hc; push Not at hc
      have := hqx_mono.monotone (show k.succ ≤ (⟨j, by omega⟩ : Fin (m + 2)) by exact hc)
      dsimp [qx] at this h2; linarith
    omega
  -- Helper: if f is affine on [qx k.castSucc, qx k.succ], then Q.segVal k t = f t
  have haff_match : ∀ c d : ℝ, (∀ s ∈ Icc (qx k.castSucc) (qx k.succ), f s = c * s + d) →
      Q.segVal k t = f t := by
    intro c d hcd
    have hdx : 0 < qx k.succ - qx k.castSucc := Q.dx_pos k
    have hle : qx k.castSucc ≤ qx k.succ := (sub_pos.mp hdx).le
    have h1 := hcd (qx k.castSucc) ⟨le_rfl, hle⟩
    have h2 := hcd (qx k.succ) ⟨hle, le_rfl⟩
    have h3 := hcd t hk
    have hslope_eq : Q.slope k = c := by
      unfold PLPickands.slope
      change (f (qx k.succ) - f (qx k.castSucc)) / (qx k.succ - qx k.castSucc) = c
      rw [h1, h2]
      rw [show (c * qx k.succ + d) - (c * qx k.castSucc + d) = c * (qx k.succ - qx k.castSucc) by ring]
      exact mul_div_cancel_right₀ c hdx.ne'
    unfold PLPickands.segVal
    change f (qx k.castSucc) + Q.slope k * (t - qx k.castSucc) = f t
    rw [h1, h3, hslope_eq]; ring
  -- Split into the 3 cases determined by tL and tR
  by_cases hL : qx k.succ ≤ tL
  · have hmid_mem : (qx k.castSucc + qx k.succ) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hqx_mem k.castSucc).1, (hqx_mem k.succ).1],
       by linarith [(hqx_mem k.castSucc).2, (hqx_mem k.succ).2]⟩
    obtain ⟨j, hj⟩ := P.exists_seg_of_mem_Icc hmid_mem
    have hj1 : P.x j.castSucc ≤ qx k.castSucc := by
      by_contra hc; push Not at hc
      have hlt2 : P.x j.castSucc < qx k.succ := by linarith [hj.1, Q.dx_pos k]
      have hK : P.x j.castSucc ∈ K := by
        simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        right; exact ⟨j.castSucc, by simp [hlt2.le.trans hL]⟩
      exact hno_K_between _ hK ⟨hc, hlt2⟩
    have hj2 : qx k.succ ≤ P.x j.succ := by
      by_contra hc; push Not at hc
      have hlt1 : qx k.castSucc < P.x j.succ := by linarith [hj.2, Q.dx_pos k]
      have hK : P.x j.succ ∈ K := by
        simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        right; exact ⟨j.succ, by simp [hc.le.trans hL]⟩
      exact hno_K_between _ hK ⟨hlt1, hc⟩
    refine haff_match (P.slope j) (P.y j.castSucc - P.slope j * P.x j.castSucc) fun s hs => ?_
    have hg_le : g s ≤ 0 := hg_left_np s ⟨(hqx_mem k.castSucc).1.trans hs.1, hs.2.trans hL⟩
    dsimp [f]; rw [max_eq_left (sub_nonpos.mp hg_le), P.plEval_eq_segVal j ⟨hj1.trans hs.1, hs.2.trans hj2⟩]
    unfold PLPickands.segVal; ring
  · by_cases hR : tR ≤ qx k.castSucc
    · have hmid_mem : (qx k.castSucc + qx k.succ) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [(hqx_mem k.castSucc).1, (hqx_mem k.succ).1],
         by linarith [(hqx_mem k.castSucc).2, (hqx_mem k.succ).2]⟩
      obtain ⟨j, hj⟩ := P.exists_seg_of_mem_Icc hmid_mem
      have hj1 : P.x j.castSucc ≤ qx k.castSucc := by
        by_contra hc; push Not at hc
        have hlt2 : P.x j.castSucc < qx k.succ := by linarith [hj.1, Q.dx_pos k]
        have hK : P.x j.castSucc ∈ K := by
          simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨j.castSucc, by simp [hR.trans hc.le]⟩
        exact hno_K_between _ hK ⟨hc, hlt2⟩
      have hj2 : qx k.succ ≤ P.x j.succ := by
        by_contra hc; push Not at hc
        have hlt1 : qx k.castSucc < P.x j.succ := by linarith [hj.2, Q.dx_pos k]
        have hK : P.x j.succ ∈ K := by
          simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right; exact ⟨j.succ, by simp [hR.trans hlt1.le]⟩
        exact hno_K_between _ hK ⟨hlt1, hc⟩
      refine haff_match (P.slope j) (P.y j.castSucc - P.slope j * P.x j.castSucc) fun s hs => ?_
      have hg_le : g s ≤ 0 := hg_right_np s ⟨hR.trans hs.1, hs.2.trans (hqx_mem k.succ).2⟩
      dsimp [f]; rw [max_eq_left (sub_nonpos.mp hg_le), P.plEval_eq_segVal j ⟨hj1.trans hs.1, hs.2.trans hj2⟩]
      unfold PLPickands.segVal; ring
    · push Not at hL hR
      have h1 : tL ≤ qx k.castSucc := by
        by_contra hc; push Not at hc
        exact hno_K_between tL htL_K ⟨hc, hL⟩
      have h2 : qx k.succ ≤ tR := by
        by_contra hc; push Not at hc
        exact hno_K_between tR htR_K ⟨hR, hc⟩
      refine haff_match a b fun s hs => ?_
      have hg_ge : 0 ≤ g s := hg_mid_nn s ⟨h1.trans hs.1, hs.2.trans h2⟩
      dsimp [f]; exact max_eq_right (sub_nonneg.mp hg_ge)

/-- For every convex Pickands function `A` and every `N : ℕ`, there exists a piecewise linear
Pickands function `P` satisfying `P.plEval ≤ A` and `A - P.plEval ≤ 2 / (N + 1)` on `[0, 1]`. -/
theorem exists_pl_lower_approx {A : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) A)
    (hlo : ∀ t ∈ Icc (0 : ℝ) 1, max t (1 - t) ≤ A t)
    (hhi : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ 1)
    (N : ℕ) :
    ∃ (m : ℕ) (P : PLPickands m),
      (∀ t ∈ Icc (0 : ℝ) 1, P.plEval t ≤ A t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, A t - P.plEval t ≤ 2 / (N + 1 : ℝ)) := by
  have hfold : ∀ k : ℕ, k ≤ N →
      ∃ (m : ℕ) (P : PLPickands m),
        (∀ t ∈ Icc (0 : ℝ) 1, P.plEval t ≤ A t) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k → P.plEval ((j : ℝ) / (N + 1)) = A ((j : ℝ) / (N + 1))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, plTri, fun t ht => by rw [plTri_eq_max ht]; exact hlo t ht, fun _ h1 h2 => by omega⟩
    | succ k ih =>
      obtain ⟨m, P, hle, hagree⟩ := ih (by omega)
      set c := ((k + 1 : ℕ) : ℝ) / (N + 1 : ℝ)
      have hc : c ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : k + 1 < N + 1)
      obtain ⟨sl, hsl_mem, hsl_supp⟩ := exists_supporting_slope hconv hlo hhi hc
      set b := A c - sl * c
      have hL0 : b ≤ 1 := by
        have := hsl_supp 0 (by norm_num)
        have hA0 : A 0 = 1 := le_antisymm (hhi 0 (by norm_num)) (by linarith [hlo 0 (by norm_num), le_max_right (0 : ℝ) (1 - 0)])
        dsimp [b]; linarith
      have hL1 : sl + b ≤ 1 := by
        have := hsl_supp 1 (by norm_num)
        have hA1 : A 1 = 1 := le_antisymm (hhi 1 (by norm_num)) (by linarith [hlo 1 (by norm_num), le_max_left (1 : ℝ) (1 - 1)])
        dsimp [b]; linarith
      obtain ⟨m', Q, hQ⟩ := exists_plPickands_max_affine P hsl_mem hL0 hL1
      refine ⟨m', Q, ?_, ?_⟩
      · intro t ht
        rw [hQ t ht]
        exact max_le (hle t ht) (by have := hsl_supp t ht; dsimp [b]; linarith)
      · intro j hj1 hjk
        have hjm : (j : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : j ≤ N + 1))⟩
        apply le_antisymm
        · rw [hQ _ hjm]
          exact max_le (hle _ hjm) (by have := hsl_supp _ hjm; dsimp [b]; linarith)
        · rw [hQ _ hjm]
          by_cases hjeq : j = k + 1
          · subst hjeq
            have : A c ≤ sl * c + b := by dsimp [b]; linarith
            exact this.trans (le_max_right _ _)
          · have hprev := hagree j hj1 (by omega)
            rw [← hprev]; exact le_max_left _ _
  obtain ⟨m, P, hle, hagree⟩ := hfold N le_rfl
  refine ⟨m, P, hle, fun t ht => ?_⟩
  set j := Nat.floor (t * (N + 1 : ℝ))
  have hj_le : j ≤ N + 1 := by
    have : t * (N + 1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; nlinarith [ht.2]
    exact Nat.floor_le_of_le this
  set g : ℝ := if j = N + 1 then 1 else (j : ℝ) / (N + 1 : ℝ)
  have hg_mem : g ∈ Icc (0 : ℝ) 1 := by
    dsimp [g]; split_ifs with h
    · norm_num
    · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj_le)⟩
  have hg_eq : P.plEval g = A g := by
    dsimp [g]; split_ifs with h
    · have hP1 : P.plEval 1 = 1 := by simpa [P.hx_last, P.hy_last] using P.plEval_x (Fin.last (m + 1))
      have hA1 : A 1 = 1 := le_antisymm (hhi 1 (by norm_num)) (by linarith [hlo 1 (by norm_num), le_max_left (1 : ℝ) (1 - 1)])
      rw [hP1, hA1]
    · by_cases hj0 : j = 0
      · have hP0 : P.plEval 0 = 1 := by simpa [P.hx0, P.hy0] using P.plEval_x 0
        have hA0 : A 0 = 1 := le_antisymm (hhi 0 (by norm_num)) (by linarith [hlo 0 (by norm_num), le_max_right (0 : ℝ) (1 - 0)])
        rw [hj0]; simp [hP0, hA0]
      · exact hagree j (Nat.pos_of_ne_zero hj0) (by omega)
  have hdist : |t - g| ≤ 1 / (N + 1 : ℝ) := by
    dsimp [g]; split_ifs with h
    · have h1 : (N + 1 : ℝ) ≤ t * (N + 1 : ℝ) := by
        have hfl := Nat.floor_le (mul_nonneg ht.1 (by positivity : (0 : ℝ) ≤ N + 1))
        have hcast : (j : ℝ) = (N + 1 : ℝ) := by exact_mod_cast h
        linarith
      have ht1 : t = 1 := le_antisymm ht.2 (by nlinarith)
      rw [ht1, sub_self, abs_zero]; positivity
    · have h1 : (j : ℝ) ≤ t * (N + 1 : ℝ) := Nat.floor_le (mul_nonneg ht.1 (by positivity))
      have h2 : t * (N + 1 : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hpos : (0 : ℝ) < N + 1 := by positivity
      have hlo' : (j : ℝ) / (N + 1 : ℝ) ≤ t := (div_le_iff₀ hpos).mpr h1
      have hhi' : t ≤ (j : ℝ) / (N + 1 : ℝ) + 1 / (N + 1 : ℝ) := by
        rw [← add_div, le_div_iff₀ hpos]; linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hlo')]; linarith
  have hlipA := pickands_lipschitz_one hconv hlo hhi hg_mem ht
  have hlipP := plEval_lipschitz_one P hg_mem ht
  have h1 := (abs_le.mp hlipA).2
  have h2 := (abs_le.mp hlipP).1
  have h2eq : (2 : ℝ) / (N + 1 : ℝ) = 2 * (1 / (N + 1 : ℝ)) := by ring
  linarith [hg_eq]

/-- Main theorem (Mroz-Trutschnig 2018, Theorem 3.3 / Schreyer-Paulin-Trutschnig 2017, Conjecture C2 lower bound):
For every bivariate extreme-value copula, `3 * tau / (2 + tau) ≤ rho`. -/
theorem evc_spearman_lower_bound {μ : Measure (ℝ × ℝ)}
    (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ) :
    3 * tauOf μ / (2 + tauOf μ) ≤ rhoOf μ := by
  let A := pickandsOf μ
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) A := pickandsOf_convexOn hμ hmax
  have hlo : ∀ t ∈ Icc (0 : ℝ) 1, max t (1 - t) ≤ A t := fun _ ht => max_le_pickandsOf hμ hmax ht
  have hhi : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ 1 := fun _ ht => pickandsOf_le_one hμ hmax ht
  have htau_nn : 0 ≤ tauOf μ :=
    tauOf_nonneg_of_prod_le hμ fun _ hu _ hv => prod_le_copulaOf_of_maxStable hμ hmax hu hv
  have happrox_bound : ∀ N : ℕ, 3 * tauOf μ / (2 + tauOf μ) ≤ rhoOf μ + 24 / (N + 1 : ℝ) := by
    intro N
    obtain ⟨m, P, hPle, hPclose⟩ := exists_pl_lower_approx hconv hlo hhi N
    have hPlaw : IsCopulaLaw P.plMeasure := P.plMeasure_isCopulaLaw
    have hC_le : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        copulaOf μ u v ≤ copulaOf P.plMeasure u v := by
      intro u hu v hv
      by_cases hu0 : u = 0
      · subst hu0; simp [copulaOf_eq_zero_of_fst_le hμ le_rfl, copulaOf_eq_zero_of_fst_le hPlaw le_rfl]
      by_cases hv0 : v = 0
      · subst hv0; simp [copulaOf_eq_zero_of_snd_le hμ _ le_rfl, copulaOf_eq_zero_of_snd_le hPlaw _ le_rfl]
      by_cases hu1 : u = 1
      · subst hu1; simp [copulaOf_one_left hμ hv, copulaOf_one_left hPlaw hv]
      by_cases hv1 : v = 1
      · subst hv1; simp [copulaOf_one_right hμ hu, copulaOf_one_right hPlaw hu]
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
      have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩
      rw [copulaOf_eq_exp_pickands hμ hmax hu' hv', P.copulaOf_plMeasure hu' hv']
      have hp : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu'.1 hu'.2)
      have hq : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv'.1 hv'.2)
      have htm : (-Real.log u) / ((-Real.log u) + (-Real.log v)) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hp.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      exact Real.exp_le_exp.mpr (by nlinarith [hPle _ htm])
    have htau_le : tauOf μ ≤ P.plTau := by
      rw [← P.tauOf_plMeasure]
      exact tauOf_mono hμ hPlaw hC_le
    have hmono_phi : 3 * tauOf μ / (2 + tauOf μ) ≤ 3 * P.plTau / (2 + P.plTau) := by
      have h1 : 0 < 2 + tauOf μ := by linarith
      have h2 : 0 < 2 + P.plTau := by linarith [P.plTau_nonneg]
      rw [div_le_div_iff₀ h1 h2]; nlinarith
    have hmroz := P.pl_mroz_trutschnig
    have hrho_diff : P.plRho - rhoOf μ ≤ 24 / (N + 1 : ℝ) := by
      rw [rhoOf_eq_pickands hμ hmax]
      unfold PLPickands.plRho
      rw [← P.intervalIntegral_plEval_inv_sq]
      have hP_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 3 / 2 ≤ 1 + P.plEval t := fun t ht => by
        have := (P.plEval_bounds (Ioo_subset_Icc_self ht)).1
        rcases le_total t (1 / 2) with h | h
        · linarith [le_max_right t (1 - t)]
        · linarith [le_max_left t (1 - t)]
      have hA_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 3 / 2 ≤ 1 + A t := fun t ht => by
        have := hlo t (Ioo_subset_Icc_self ht)
        rcases le_total t (1 / 2) with h | h
        · linarith [le_max_right t (1 - t)]
        · linarith [le_max_left t (1 - t)]
      have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
          (1 + P.plEval t)⁻¹ ^ 2 - (1 + A t)⁻¹ ^ 2 ≤ 2 / (N + 1 : ℝ) := fun t ht => by
        set u := 1 + P.plEval t
        set v := 1 + A t
        have hu : 3 / 2 ≤ u := hP_pos t ht
        have hv : 3 / 2 ≤ v := hA_pos t ht
        have huv : u ≤ v := by linarith [hPle t (Ioo_subset_Icc_self ht)]
        have hdiff_eq : u⁻¹ ^ 2 - v⁻¹ ^ 2 = (v - u) * (u + v) / (u ^ 2 * v ^ 2) := by
          field_simp [(by linarith : u ≠ 0), (by linarith : v ≠ 0)]; ring
        rw [hdiff_eq]
        have hfac : u + v ≤ u ^ 2 * v ^ 2 := by
          have h1 : u ≤ u * v := by nlinarith
          have h2 : v ≤ u * v := by nlinarith
          have h3 : (2 : ℝ) ≤ u * v := by nlinarith
          nlinarith
        have hvu_nn : 0 ≤ v - u := by linarith
        calc (v - u) * (u + v) / (u ^ 2 * v ^ 2)
            ≤ (v - u) * (u ^ 2 * v ^ 2) / (u ^ 2 * v ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hvu_nn) (by positivity)
          _ = v - u := by field_simp [(by positivity : 0 < u ^ 2 * v ^ 2).ne']
          _ = A t - P.plEval t := by dsimp [u, v]; ring
          _ ≤ 2 / (N + 1 : ℝ) := hPclose t (Ioo_subset_Icc_self ht)
      have hintP : IntegrableOn (fun t => (1 + P.plEval t)⁻¹ ^ 2) (Ioo (0 : ℝ) 1) := by
        have hcm : ContinuousOn (fun t => (1 + P.plEval t)⁻¹ ^ 2) (Icc (0 : ℝ) 1) := by
          refine ContinuousOn.pow (ContinuousOn.inv₀
            (continuousOn_const.add P.plEval_continuous.continuousOn) fun t ht => ?_) 2
          change 1 + P.plEval t ≠ 0
          linarith [(P.plEval_bounds ht).1, le_max_left t (1 - t), le_max_right t (1 - t)]
        exact hcm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hintA : IntegrableOn (fun t => (1 + A t)⁻¹ ^ 2) (Ioo (0 : ℝ) 1) := by
        have hcm : ContinuousOn (fun t => (1 + A t)⁻¹ ^ 2) (Icc (0 : ℝ) 1) := by
          refine ContinuousOn.pow (ContinuousOn.inv₀
            (continuousOn_const.add (pickandsOf_continuousOn hμ hmax)) fun t ht => ?_) 2
          change 1 + A t ≠ 0
          linarith [hlo t ht, le_max_left t (1 - t), le_max_right t (1 - t)]
        exact hcm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hint_le : (∫ t in Ioo (0 : ℝ) 1, (1 + P.plEval t)⁻¹ ^ 2) -
          (∫ t in Ioo (0 : ℝ) 1, (1 + A t)⁻¹ ^ 2) ≤ 2 / (N + 1 : ℝ) := by
        rw [← integral_sub hintP hintA]
        calc ∫ t in Ioo (0 : ℝ) 1, ((1 + P.plEval t)⁻¹ ^ 2 - (1 + A t)⁻¹ ^ 2)
            ≤ ∫ _ in Ioo (0 : ℝ) 1, (2 / (N + 1 : ℝ)) :=
              setIntegral_mono_on (hintP.sub hintA) (integrableOn_const (by simp))
                measurableSet_Ioo hpt
          _ = 2 / (N + 1 : ℝ) := by simp
      dsimp [A] at hint_le
      have h24 : (24 : ℝ) / (N + 1 : ℝ) = 12 * (2 / (N + 1 : ℝ)) := by ring
      linarith
    linarith
  by_contra hlt; push Not at hlt
  set ε := 3 * tauOf μ / (2 + tauOf μ) - rhoOf μ
  have hε : 0 < ε := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (24 / ε)
  have hbd := happrox_bound N
  have hsmall : 24 / (N + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  linarith

end EVC0A97
