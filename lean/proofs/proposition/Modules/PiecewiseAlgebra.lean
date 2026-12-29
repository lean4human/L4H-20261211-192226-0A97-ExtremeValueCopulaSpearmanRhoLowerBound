import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace EVC0A97

/-- A piecewise linear Pickands dependence function with `n` interior vertices
`0 = x_0 < x_1 < ... < x_n < x_{n+1} = 1` and values `y_i = A(x_i)`. -/
structure PLPickands (n : ℕ) where
  x : Fin (n + 2) → ℝ
  y : Fin (n + 2) → ℝ
  hx0 : x 0 = 0
  hx_last : x (Fin.last (n + 1)) = 1
  hx_mono : StrictMono x
  hy0 : y 0 = 1
  hy_last : y (Fin.last (n + 1)) = 1
  hy_lo : ∀ i : Fin (n + 2), max (x i) (1 - x i) ≤ y i
  hy_hi : ∀ i : Fin (n + 2), y i ≤ 1
  hslope_mono : ∀ i : Fin n,
    (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩) /
      (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) ≤
    (y ⟨i.val + 2, by omega⟩ - y ⟨i.val + 1, by omega⟩) /
      (x ⟨i.val + 2, by omega⟩ - x ⟨i.val + 1, by omega⟩)

namespace PLPickands

/-- Slope of the `i`-th linear piece `[x_i, x_{i+1}]`. -/
noncomputable def slope {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : ℝ :=
  (P.y i.succ - P.y i.castSucc) / (P.x i.succ - P.x i.castSucc)

/-- Intercept `β_i = y_i - α_i x_i` of the `i`-th linear piece, written as `B_i(t) = α_i t + β_i`. -/
noncomputable def intercept {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : ℝ :=
  P.y i.castSucc - P.slope i * P.x i.castSucc

/-- Coefficient `α_i = slope_i + intercept_i = B_i(1)` so `B_i(t) = α_i t + β_i (1 - t)`. -/
noncomputable def endOne {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : ℝ :=
  P.slope i + P.intercept i

/-- Linear value of the `i`-th piece at `t`. -/
noncomputable def segVal {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  P.y i.castSucc + P.slope i * (t - P.x i.castSucc)

lemma dx_pos {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) :
    0 < P.x i.succ - P.x i.castSucc :=
  sub_pos.mpr (P.hx_mono i.castSucc_lt_succ)

lemma x_mem_Icc {n : ℕ} (P : PLPickands n) (i : Fin (n + 2)) :
    P.x i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← P.hx0]; exact P.hx_mono.monotone (Fin.zero_le i)
  · rw [← P.hx_last]; exact P.hx_mono.monotone (Fin.le_last i)

lemma y_pos {n : ℕ} (P : PLPickands n) (i : Fin (n + 2)) : 0 < P.y i := by
  have h1 := P.hy_lo i
  have h2 : (1 / 2 : ℝ) ≤ max (P.x i) (1 - P.x i) := by
    rcases le_total (P.x i) (1 / 2) with hx | hx
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans hx (le_max_left _ _)
  linarith

lemma y_half_le {n : ℕ} (P : PLPickands n) (i : Fin (n + 2)) : (1 / 2 : ℝ) ≤ P.y i := by
  have h1 := P.hy_lo i
  rcases le_total (P.x i) (1 / 2) with hx | hx
  · linarith [le_max_right (P.x i) (1 - P.x i)]
  · linarith [le_max_left (P.x i) (1 - P.x i)]

lemma slope_le_of_le {n : ℕ} (P : PLPickands n) {i j : Fin (n + 1)} (hij : i ≤ j) :
    P.slope i ≤ P.slope j := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
  induction k generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ k ih =>
    have hj_lt : i.val + k < n + 1 := by omega
    let m : Fin (n + 1) := ⟨i.val + k, hj_lt⟩
    have h1 : P.slope i ≤ P.slope m := ih (by change i.val ≤ i.val + k; omega) (by dsimp [m])
    have h2 : P.slope m ≤ P.slope j := by
      have hm_n : m.val < n := by dsimp [m]; omega
      have hstep := P.hslope_mono ⟨m.val, hm_n⟩
      have hmeq : (⟨m.val, by omega⟩ : Fin (n + 2)) = m.castSucc := Fin.ext rfl
      have hmeq1 : (⟨m.val + 1, by omega⟩ : Fin (n + 2)) = m.succ := Fin.ext rfl
      have hjeq : (⟨m.val + 1, by omega⟩ : Fin (n + 2)) = j.castSucc := Fin.ext (by dsimp [m]; omega)
      have hjeq1 : (⟨m.val + 2, by omega⟩ : Fin (n + 2)) = j.succ := Fin.ext (by dsimp [m]; omega)
      have hstep' : P.slope m ≤ P.slope j := by
        unfold slope
        rw [← hmeq, ← hmeq1, ← hjeq1, ← hjeq]
        exact hstep
      exact hstep'
    exact h1.trans h2

lemma slope_ge_neg_one {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : -1 ≤ P.slope i := by
  have h0 : (0 : Fin (n + 1)) ≤ i := Fin.zero_le i
  refine le_trans ?_ (P.slope_le_of_le h0)
  unfold slope
  have hd : 0 < P.x (Fin.succ 0) - P.x (Fin.castSucc 0) := P.dx_pos 0
  rw [le_div_iff₀ hd]
  have hx0 : P.x (Fin.castSucc 0) = 0 := P.hx0
  have hy0 : P.y (Fin.castSucc 0) = 1 := P.hy0
  have hlo : 1 - P.x (Fin.succ 0) ≤ P.y (Fin.succ 0) := le_trans (le_max_right _ _) (P.hy_lo _)
  linarith

lemma slope_le_one {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : P.slope i ≤ 1 := by
  have hl : i ≤ Fin.last n := Fin.le_last i
  refine le_trans (P.slope_le_of_le hl) ?_
  unfold slope
  have hd : 0 < P.x (Fin.last n).succ - P.x (Fin.last n).castSucc := P.dx_pos (Fin.last n)
  rw [div_le_iff₀ hd]
  have hx1 : P.x (Fin.last n).succ = 1 := by
    have : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [this]; exact P.hx_last
  have hy1 : P.y (Fin.last n).succ = 1 := by
    have : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [this]; exact P.hy_last
  have hlo : P.x (Fin.last n).castSucc ≤ P.y (Fin.last n).castSucc :=
    le_trans (le_max_left _ _) (P.hy_lo _)
  linarith

lemma segVal_left {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) :
    P.segVal i (P.x i.castSucc) = P.y i.castSucc := by
  simp [segVal]

lemma segVal_right {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) :
    P.segVal i (P.x i.succ) = P.y i.succ := by
  unfold segVal slope
  have hne : P.x i.succ - P.x i.castSucc ≠ 0 := (P.dx_pos i).ne'
  field_simp [hne]; ring

lemma segVal_eq_convex_combo {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) (t : ℝ) :
    P.segVal i t = P.endOne i * t + P.intercept i * (1 - t) := by
  unfold endOne intercept segVal; ring

lemma intercept_ge_zero {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : 0 ≤ P.intercept i := by
  have h1 := P.slope_le_one i
  have h2 := P.hy_lo i.castSucc
  have h3 : P.x i.castSucc ≤ P.y i.castSucc := le_trans (le_max_left _ _) h2
  have hx0 : 0 ≤ P.x i.castSucc := (P.x_mem_Icc i.castSucc).1
  unfold intercept; nlinarith

lemma endOne_ge_zero {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : 0 ≤ P.endOne i := by
  have h1 := P.slope_ge_neg_one i
  have h2 := P.hy_lo i.succ
  have h3 : 1 - P.x i.succ ≤ P.y i.succ := le_trans (le_max_right _ _) h2
  have hx1 : P.x i.succ ≤ 1 := (P.x_mem_Icc i.succ).2
  have hsr : P.y i.succ = P.y i.castSucc + P.slope i * (P.x i.succ - P.x i.castSucc) := (P.segVal_right i).symm
  unfold endOne intercept; nlinarith

lemma intercept_le_one {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : P.intercept i ≤ 1 := by
  have h1 := P.slope_ge_neg_one i
  have h2 := P.hy_hi i.castSucc
  have hx0 : 0 ≤ P.x i.castSucc := (P.x_mem_Icc i.castSucc).1
  have h3 : P.y i.castSucc + P.slope i * (0 - P.x i.castSucc) = P.intercept i := by unfold intercept; ring
  have h0 : P.y 0 = 1 := P.hy0
  -- Since slopes are non-decreasing, segVal i 0 ≤ y 0 = 1
  have hle : P.y i.castSucc - P.y 0 ≤ P.slope i * (P.x i.castSucc - P.x 0) := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i.val = k := ⟨i.val, rfl⟩
    have hind : ∀ m (hm : m ≤ i.val),
        P.y ⟨m, by omega⟩ - P.y 0 ≤ P.slope i * (P.x ⟨m, by omega⟩ - P.x 0) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hprev := ih (by omega)
        have hsm : P.slope ⟨m, by omega⟩ ≤ P.slope i := P.slope_le_of_le (by change m ≤ i.val; omega)
        have hd : 0 < P.x (Fin.succ ⟨m, by omega⟩) - P.x (Fin.castSucc ⟨m, by omega⟩) := P.dx_pos _
        have hstep : P.y ⟨m + 1, by omega⟩ - P.y ⟨m, by omega⟩ ≤
            P.slope i * (P.x ⟨m + 1, by omega⟩ - P.x ⟨m, by omega⟩) :=
          (div_le_iff₀ hd).mp hsm
        linarith
    exact hind i.val le_rfl
  rw [P.hx0, P.hy0, sub_zero] at hle
  unfold intercept; linarith

lemma endOne_le_one {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : P.endOne i ≤ 1 := by
  have hind : ∀ m (hm : i.val + 1 ≤ m) (hmn : m < n + 2),
      P.y ⟨m, hmn⟩ - P.y i.succ ≥ P.slope i * (P.x ⟨m, hmn⟩ - P.x i.succ) := by
    intro m hm hmn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = i.val + 1 + k := ⟨m - (i.val + 1), by omega⟩
    induction k with
    | zero => simp [Fin.succ]
    | succ k ih =>
      have hprev := ih (by omega) (by omega)
      have hsm : P.slope i ≤ P.slope ⟨i.val + 1 + k, by omega⟩ :=
        P.slope_le_of_le (by change i.val ≤ i.val + 1 + k; omega)
      have hd : 0 < P.x (Fin.succ ⟨i.val + 1 + k, by omega⟩) - P.x (Fin.castSucc ⟨i.val + 1 + k, by omega⟩) := P.dx_pos _
      have hstep : P.slope i * (P.x ⟨i.val + 1 + k + 1, by omega⟩ - P.x ⟨i.val + 1 + k, by omega⟩) ≤
          P.y ⟨i.val + 1 + k + 1, by omega⟩ - P.y ⟨i.val + 1 + k, by omega⟩ :=
        (le_div_iff₀ hd).mp hsm
      have heq_f : (⟨i.val + 1 + (k + 1), hmn⟩ : Fin (n + 2)) = ⟨i.val + 1 + k + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq_f]; linarith
  have hl := hind (n + 1) (by omega) (by omega)
  have hxeq : P.x ⟨n + 1, by omega⟩ = 1 := P.hx_last
  have hyeq : P.y ⟨n + 1, by omega⟩ = 1 := P.hy_last
  have hsr : P.y i.succ = P.y i.castSucc + P.slope i * (P.x i.succ - P.x i.castSucc) := (P.segVal_right i).symm
  rw [hxeq, hyeq, hsr] at hl
  unfold endOne intercept; linarith

lemma segVal_le_segVal {n : ℕ} (P : PLPickands n) (i j : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Icc (P.x j.castSucc) (P.x j.succ)) :
    P.segVal i t ≤ P.segVal j t := by
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · -- i < j: slope i ≤ slope i+1 ≤ ... ≤ slope j
      have hind : ∀ (m : Fin (n + 1)), i ≤ m → m ≤ j →
          P.segVal i (P.x m.castSucc) ≤ P.y m.castSucc := by
        intro m him hmj
        obtain ⟨k, hk⟩ : ∃ k : ℕ, m.val = i.val + k := ⟨m.val - i.val, by omega⟩
        induction k generalizing m with
        | zero =>
          have : m = i := Fin.ext (by omega)
          subst this; rw [P.segVal_left]
        | succ k ih =>
          have hpm : i.val + k < n + 1 := by omega
          let p : Fin (n + 1) := ⟨i.val + k, hpm⟩
          have hprev := ih p (by change i.val ≤ i.val + k; omega) (by change i.val + k ≤ j.val; omega) rfl
          have hsm : P.slope i ≤ P.slope p := P.slope_le_of_le (by change i.val ≤ i.val + k; omega)
          have hdx : 0 < P.x p.succ - P.x p.castSucc := P.dx_pos p
          have hstep : P.slope i * (P.x p.succ - P.x p.castSucc) ≤ P.y p.succ - P.y p.castSucc :=
            (le_div_iff₀ hdx).mp hsm
          have hpeq : p.succ = m.castSucc := Fin.ext (by dsimp [p]; omega)
          rw [← hpeq]; unfold segVal at hprev ⊢; linarith
      have hleft := hind j (le_of_lt hlt) le_rfl
      have hsm : P.slope i ≤ P.slope j := P.slope_le_of_le (le_of_lt hlt)
      have hmul : P.slope i * (t - P.x j.castSucc) ≤ P.slope j * (t - P.x j.castSucc) :=
        mul_le_mul_of_nonneg_right hsm (sub_nonneg.mpr ht.1)
      unfold segVal at hleft ⊢; linarith
    · -- j < i
      have hind : ∀ (m : Fin (n + 1)), j ≤ m → m ≤ i →
          P.segVal i (P.x m.succ) ≤ P.y m.succ := by
        intro m hjm hmi
        obtain ⟨k, hk⟩ : ∃ k : ℕ, i.val = m.val + k := ⟨i.val - m.val, by omega⟩
        induction k generalizing m with
        | zero =>
          have : m = i := Fin.ext (by omega)
          subst this; rw [P.segVal_right]
        | succ k ih =>
          have hpm : m.val + 1 < n + 1 := by omega
          let p : Fin (n + 1) := ⟨m.val + 1, hpm⟩
          have hnext := ih p (by change j.val ≤ m.val + 1; omega) (by change m.val + 1 ≤ i.val; omega) (by dsimp [p]; omega)
          have hsm : P.slope p ≤ P.slope i := P.slope_le_of_le (by change m.val + 1 ≤ i.val; omega)
          have hdx : 0 < P.x p.succ - P.x p.castSucc := P.dx_pos p
          have hstep : P.y p.succ - P.y p.castSucc ≤ P.slope i * (P.x p.succ - P.x p.castSucc) :=
            (div_le_iff₀ hdx).mp hsm
          have hpeq : p.castSucc = m.succ := Fin.ext (by dsimp [p])
          rw [← hpeq]; unfold segVal at hnext ⊢; linarith
      have hright := hind j le_rfl (le_of_lt hgt)
      have hsm : P.slope j ≤ P.slope i := P.slope_le_of_le (le_of_lt hgt)
      have hmul : P.slope i * (t - P.x j.succ) ≤ P.slope j * (t - P.x j.succ) :=
        mul_le_mul_of_nonpos_right hsm (sub_nonpos.mpr ht.2)
      have hrj : P.segVal j t = P.y j.succ + P.slope j * (t - P.x j.succ) := by
        have := P.segVal_right j; unfold segVal at this ⊢; linarith
      have hri : P.segVal i t = P.segVal i (P.x j.succ) + P.slope i * (t - P.x j.succ) := by
        unfold segVal; ring
      linarith

/-- Evaluate a piecewise linear Pickands function as the pointwise maximum of its affine pieces. -/
noncomputable def plEval {n : ℕ} (P : PLPickands n) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) => P.segVal i t)

lemma plEval_eq_segVal {n : ℕ} (P : PLPickands n) (j : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Icc (P.x j.castSucc) (P.x j.succ)) :
    P.plEval t = P.segVal j t := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => P.segVal_le_segVal i j ht
  · exact Finset.le_sup' (fun i : Fin (n + 1) => P.segVal i t) (Finset.mem_univ j)

lemma exists_seg_of_mem_Icc {n : ℕ} (P : PLPickands n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j : Fin (n + 1), t ∈ Icc (P.x j.castSucc) (P.x j.succ) := by
  have hind : ∀ (m : ℕ) (hm : m < n + 1), t ≤ P.x ⟨m + 1, by omega⟩ →
      ∃ j : Fin (n + 1), t ∈ Icc (P.x j.castSucc) (P.x j.succ) := by
    intro m hm hle
    induction m with
    | zero => exact ⟨0, by rw [show (Fin.castSucc (0 : Fin (n + 1))) = 0 from rfl, P.hx0]; exact ht.1, hle⟩
    | succ m ih =>
      by_cases hprev : t ≤ P.x ⟨m + 1, by omega⟩
      · exact ih (Nat.lt_of_succ_lt hm) hprev
      · exact ⟨⟨m + 1, hm⟩, le_of_not_ge hprev, hle⟩
  exact hind n (Nat.lt_succ_self n) (by rw [show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from Fin.ext rfl, P.hx_last]; exact ht.2)

lemma plEval_x {n : ℕ} (P : PLPickands n) (i : Fin (n + 2)) : P.plEval (P.x i) = P.y i := by
  by_cases hi : i.val < n + 1
  · let j : Fin (n + 1) := ⟨i.val, hi⟩
    have hj : j.castSucc = i := Fin.ext rfl
    rw [← hj, P.plEval_eq_segVal j ⟨le_rfl, (P.hx_mono j.castSucc_lt_succ).le⟩, P.segVal_left]
  · have hi_eq : i = Fin.last (n + 1) := Fin.ext (by simp [Fin.val_last]; omega)
    let j : Fin (n + 1) := Fin.last n
    have hj : j.succ = i := by rw [hi_eq]; rfl
    rw [← hj, P.plEval_eq_segVal j ⟨(P.hx_mono j.castSucc_lt_succ).le, le_rfl⟩, P.segVal_right]

lemma plEval_continuous {n : ℕ} (P : PLPickands n) : Continuous P.plEval := by
  unfold plEval
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))

lemma plEval_convex {n : ℕ} (P : PLPickands n) : ConvexOn ℝ (Icc (0 : ℝ) 1) P.plEval := by
  refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab => ?_⟩
  unfold plEval
  refine Finset.sup'_le _ _ fun i _ => ?_
  have haff : P.segVal i (a • s + b • t) = a * P.segVal i s + b * P.segVal i t := by
    simp only [smul_eq_mul, segVal]
    calc P.y i.castSucc + P.slope i * (a * s + b * t - P.x i.castSucc)
        = (a + b) * P.y i.castSucc + P.slope i * (a * s + b * t - (a + b) * P.x i.castSucc) := by
          rw [hab, one_mul, one_mul]
      _ = a * (P.y i.castSucc + P.slope i * (s - P.x i.castSucc)) +
          b * (P.y i.castSucc + P.slope i * (t - P.x i.castSucc)) := by ring
  change P.segVal i (a • s + b • t) ≤ a * _ + b * _
  rw [haff]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin (n + 1) => P.segVal j s) (Finset.mem_univ i)) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin (n + 1) => P.segVal j t) (Finset.mem_univ i)) hb)

lemma plEval_bounds {n : ℕ} (P : PLPickands n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    max t (1 - t) ≤ P.plEval t ∧ P.plEval t ≤ 1 := by
  obtain ⟨j, htj⟩ := P.exists_seg_of_mem_Icc ht
  rw [P.plEval_eq_segVal j htj]
  have hd := P.dx_pos j
  set w := (t - P.x j.castSucc) / (P.x j.succ - P.x j.castSucc)
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr htj.1) hd.le
  have hw1 : w ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right htj.2 _)
  have ht_eq : t = (1 - w) * P.x j.castSucc + w * P.x j.succ := by
    dsimp [w]; field_simp [hd.ne']; ring
  have hs_eq : P.segVal j t = (1 - w) * P.y j.castSucc + w * P.y j.succ := by
    unfold segVal slope; dsimp [w]; field_simp [hd.ne']; ring
  rw [hs_eq]
  have hl1 := P.hy_lo j.castSucc
  have hl2 := P.hy_lo j.succ
  have hh1 := P.hy_hi j.castSucc
  have hh2 := P.hy_hi j.succ
  constructor
  · apply max_le
    · rw [ht_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hl1) (by linarith))
        (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hl2) hw0)
    · have : 1 - t = (1 - w) * (1 - P.x j.castSucc) + w * (1 - P.x j.succ) := by rw [ht_eq]; ring
      rw [this]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hl1) (by linarith))
        (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hl2) hw0)
  · calc (1 - w) * P.y j.castSucc + w * P.y j.succ
        ≤ (1 - w) * 1 + w * 1 := add_le_add (mul_le_mul_of_nonneg_left hh1 (by linarith)) (mul_le_mul_of_nonneg_left hh2 hw0)
      _ = 1 := by ring

/-- Exact Kendall's tau of a piecewise linear Pickands function (Mroz-Trutschnig eq. (4)). -/
noncomputable def plTau {n : ℕ} (P : PLPickands n) : ℝ :=
  ∑ i : Fin n,
    P.x ⟨i.val + 1, by omega⟩ * (1 - P.x ⟨i.val + 1, by omega⟩) / P.y ⟨i.val + 1, by omega⟩ *
      (P.slope ⟨i.val + 1, by omega⟩ - P.slope ⟨i.val, by omega⟩)

/-- Exact Spearman's rho of a piecewise linear Pickands function (Mroz-Trutschnig eq. (5)). -/
noncomputable def plRho {n : ℕ} (P : PLPickands n) : ℝ :=
  12 * (∑ i : Fin (n + 1),
    (P.x i.succ - P.x i.castSucc) / ((1 + P.y i.castSucc) * (1 + P.y i.succ))) - 3

lemma plTau_nonneg {n : ℕ} (P : PLPickands n) : 0 ≤ P.plTau := by
  unfold plTau
  refine Finset.sum_nonneg fun i _ => ?_
  have hx := P.x_mem_Icc ⟨i.val + 1, by omega⟩
  have hy := P.y_pos ⟨i.val + 1, by omega⟩
  have hs := P.hslope_mono i
  exact mul_nonneg (div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) hy.le) (sub_nonneg.mpr hs)

/-- Exact 1D integral formula for Spearman's rho of a piecewise linear Pickands function. -/
theorem intervalIntegral_plEval_inv_sq {n : ℕ} (P : PLPickands n) :
    ∫ t in Ioo (0 : ℝ) 1, (1 + P.plEval t)⁻¹ ^ 2 =
      ∑ i : Fin (n + 1),
        (P.x i.succ - P.x i.castSucc) / ((1 + P.y i.castSucc) * (1 + P.y i.succ)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont : Continuous (fun t => (1 + P.plEval t)⁻¹ ^ 2) := by
    refine Continuous.pow (Continuous.inv₀ (continuous_const.add P.plEval_continuous) fun t => ?_) 2
    dsimp only [Pi.add_apply]
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · linarith [(P.plEval_bounds ht).1, le_max_left t (1 - t), le_max_right t (1 - t)]
    · have hbound : 1 ≤ P.plEval t := by
        rcases le_total t 0 with ht0 | ht0
        · have hsl : P.slope 0 ≤ 0 := by
            unfold slope
            exact div_nonpos_of_nonpos_of_nonneg
              (by rw [show (Fin.castSucc (0 : Fin (n + 1))) = 0 from rfl, P.hy0]; linarith [P.hy_hi (Fin.succ 0)])
              (P.dx_pos 0).le
          have h0 : 1 ≤ P.segVal 0 t := by
            unfold segVal
            have hx0 : P.x (Fin.castSucc (0 : Fin (n + 1))) = 0 := P.hx0
            have hy0 : P.y (Fin.castSucc (0 : Fin (n + 1))) = 1 := P.hy0
            rw [hx0, hy0, sub_zero]
            linarith [mul_nonneg_of_nonpos_of_nonpos hsl ht0]
          exact le_trans h0 (Finset.le_sup' (fun i : Fin (n + 1) => P.segVal i t) (Finset.mem_univ 0))
        · have ht1 : 1 ≤ t := by by_contra hc; exact ht ⟨ht0, le_of_not_ge hc⟩
          have hsl : 0 ≤ P.slope (Fin.last n) := by
            unfold slope
            exact div_nonneg
              (by rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl, P.hy_last]; linarith [P.hy_hi (Fin.last n).castSucc])
              (P.dx_pos (Fin.last n)).le
          have hr : P.segVal (Fin.last n) t = 1 + P.slope (Fin.last n) * (t - 1) := by
            have := P.segVal_right (Fin.last n)
            have hxl : P.x (Fin.last n).succ = 1 := P.hx_last
            have hyl : P.y (Fin.last n).succ = 1 := P.hy_last
            rw [hxl, hyl] at this
            unfold segVal at this ⊢; linarith
          have h1 : 1 ≤ P.segVal (Fin.last n) t := by
            rw [hr]; linarith [mul_nonneg hsl (sub_nonneg.mpr ht1)]
          exact le_trans h1 (Finset.le_sup' (fun i : Fin (n + 1) => P.segVal i t) (Finset.mem_univ (Fin.last n)))
      linarith
  have hseg_int : ∀ j : Fin (n + 1),
      ∫ t in P.x j.castSucc..P.x j.succ, (1 + P.plEval t)⁻¹ ^ 2 =
        (P.x j.succ - P.x j.castSucc) / ((1 + P.y j.castSucc) * (1 + P.y j.succ)) := by
    intro j
    have hseg : EqOn (fun t => (1 + P.plEval t)⁻¹ ^ 2) (fun t => (1 + P.segVal j t)⁻¹ ^ 2)
        (Icc (P.x j.castSucc) (P.x j.succ)) := fun t ht => by dsimp only; rw [P.plEval_eq_segVal j ht]
    have hdx := P.dx_pos j
    rw [intervalIntegral.integral_congr (by rw [uIcc_of_le (P.hx_mono j.castSucc_lt_succ).le]; exact hseg)]
    have hya : 0 < 1 + P.y j.castSucc := by linarith [P.y_pos j.castSucc]
    have hyb : 0 < 1 + P.y j.succ := by linarith [P.y_pos j.succ]
    by_cases hα : P.slope j = 0
    · have hyeq : P.y j.succ = P.y j.castSucc := by
        have := P.segVal_right j; unfold segVal at this; rw [hα] at this; linarith
      have hconst : ∀ t, (1 + P.segVal j t)⁻¹ ^ 2 = (1 + P.y j.castSucc)⁻¹ ^ 2 := fun t => by
        unfold segVal; rw [hα]; ring
      simp_rw [hconst]; rw [intervalIntegral.integral_const, smul_eq_mul, hyeq]
      field_simp [hya.ne']
    · let F : ℝ → ℝ := fun t => -(1 / (P.slope j * (1 + P.segVal j t)))
      have hderiv : ∀ t ∈ uIcc (P.x j.castSucc) (P.x j.succ),
          HasDerivAt F ((1 + P.segVal j t)⁻¹ ^ 2) t := fun t ht => by
        rw [uIcc_of_le (P.hx_mono j.castSucc_lt_succ).le] at ht
        have hpos : 0 < 1 + P.segVal j t := by
          rw [← P.plEval_eq_segVal j ht]
          have hti : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (P.x_mem_Icc j.castSucc).1 ht.1, le_trans ht.2 (P.x_mem_Icc j.succ).2⟩
          linarith [(P.plEval_bounds hti).1, le_max_left t (1 - t), le_max_right t (1 - t)]
        have hs0 : HasDerivAt (fun s : ℝ => s - P.x j.castSucc) 1 t := (hasDerivAt_id t).sub_const (P.x j.castSucc)
        have hs1 : HasDerivAt (fun s : ℝ => P.slope j * (s - P.x j.castSucc)) (P.slope j) t := by
          simpa using hs0.const_mul (P.slope j)
        have hg : HasDerivAt (fun s : ℝ => 1 + P.segVal j s) (P.slope j) t := by
          unfold segVal; simpa [add_assoc] using hs1.const_add (1 + P.y j.castSucc)
        have hmul : HasDerivAt (fun s : ℝ => P.slope j * (1 + P.segVal j s)) (P.slope j * P.slope j) t := by
          simpa using hg.const_mul (P.slope j)
        have hinv := ((hasDerivAt_inv (mul_ne_zero hα hpos.ne')).comp t hmul).neg
        convert hinv using 1
        · ext s; simp [F]
        · field_simp [hα, hpos.ne']
      have hint : IntervalIntegrable (fun t => (1 + P.segVal j t)⁻¹ ^ 2) volume (P.x j.castSucc) (P.x j.succ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (P.hx_mono j.castSucc_lt_succ).le]
        have hc : Continuous (fun t => 1 + P.segVal j t) := by
          unfold segVal; fun_prop
        refine ContinuousOn.pow (ContinuousOn.inv₀ hc.continuousOn fun t ht => ?_) 2
        rw [← P.plEval_eq_segVal j ht]
        have hti : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (P.x_mem_Icc j.castSucc).1 ht.1, le_trans ht.2 (P.x_mem_Icc j.succ).2⟩
        linarith [(P.plEval_bounds hti).1, le_max_left t (1 - t), le_max_right t (1 - t)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [F, P.segVal_left, P.segVal_right]
      have hsl : P.slope j * (P.x j.succ - P.x j.castSucc) = P.y j.succ - P.y j.castSucc := by
        unfold slope; field_simp [hdx.ne']
      have hnum : -(1 / (P.slope j * (1 + P.y j.succ))) - -(1 / (P.slope j * (1 + P.y j.castSucc))) =
          (P.y j.succ - P.y j.castSucc) / (P.slope j * (1 + P.y j.castSucc) * (1 + P.y j.succ)) := by
        field_simp [hα, hya.ne', hyb.ne']; ring
      rw [hnum, ← hsl]
      field_simp [hα, hya.ne', hyb.ne']
  -- Split integral along P.x
  have hsplit : ∀ m (hm : m < n + 1),
      ∫ t in (0 : ℝ)..P.x ⟨m + 1, by omega⟩, (1 + P.plEval t)⁻¹ ^ 2 =
        ∑ i : Fin (m + 1),
          (P.x ⟨i.val + 1, by omega⟩ - P.x ⟨i.val, by omega⟩) /
            ((1 + P.y ⟨i.val, by omega⟩) * (1 + P.y ⟨i.val + 1, by omega⟩)) := by
    intro m hm
    induction m with
    | zero =>
      rw [Fin.sum_univ_one]
      have hx0 : P.x (Fin.castSucc (0 : Fin (n + 1))) = 0 := P.hx0
      rw [← hx0, show (⟨0 + 1, by omega⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ from Fin.ext rfl]
      exact hseg_int 0
    | succ m ih =>
      have hprev := ih (by omega)
      let j : Fin (n + 1) := ⟨m + 1, hm⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (P.x j.castSucc))
        (hcont.intervalIntegrable (μ := volume) (P.x j.castSucc) (P.x j.succ))
      rw [show (⟨m + 1 + 1, by omega⟩ : Fin (n + 2)) = j.succ from rfl, ← hadd,
          show j.castSucc = ⟨m + 1, by omega⟩ from rfl, hprev,
          show (∑ i : Fin (m + 1 + 1),
            (P.x ⟨i.val + 1, by omega⟩ - P.x ⟨i.val, by omega⟩) /
              ((1 + P.y ⟨i.val, by omega⟩) * (1 + P.y ⟨i.val + 1, by omega⟩))) =
          (∑ i : Fin (m + 1),
            (P.x ⟨i.val + 1, by omega⟩ - P.x ⟨i.val, by omega⟩) /
              ((1 + P.y ⟨i.val, by omega⟩) * (1 + P.y ⟨i.val + 1, by omega⟩))) +
          (P.x j.succ - P.x j.castSucc) / ((1 + P.y j.castSucc) * (1 + P.y j.succ)) from
            by rw [Fin.sum_univ_castSucc]; rfl]
      exact congrArg₂ (· + ·) rfl (hseg_int j)
  have hfin := hsplit n (by omega)
  have hxl : P.x ⟨n + 1, by omega⟩ = 1 := P.hx_last
  rw [hxl] at hfin
  exact hfin

/-- The triangular Pickands function with single interior vertex `(x₁, y₁)`. -/
def tri (x₁ y₁ : ℝ) (hx0 : 0 < x₁) (hx1 : x₁ < 1)
    (hlo : max x₁ (1 - x₁) ≤ y₁) (hhi : y₁ ≤ 1) : PLPickands 1 where
  x := ![0, x₁, 1]
  y := ![1, y₁, 1]
  hx0 := rfl
  hx_last := rfl
  hx_mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  hy0 := rfl
  hy_last := rfl
  hy_lo := by
    intro i; fin_cases i <;> simp [hlo]
  hy_hi := by
    intro i; fin_cases i <;> simp [hhi]
  hslope_mono := by
    intro i; fin_cases i
    change (y₁ - 1) / (x₁ - 0) ≤ (1 - y₁) / (1 - x₁)
    have h1 : 0 < x₁ - 0 := by linarith
    have h2 : 0 < 1 - x₁ := by linarith
    rw [div_le_div_iff₀ h1 h2]
    nlinarith

lemma plTau_zero (P : PLPickands 0) : P.plTau = 0 := by
  simp [plTau]

lemma plRho_zero (P : PLPickands 0) : P.plRho = 0 := by
  unfold plRho
  rw [Fin.sum_univ_one]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, show (1 : Fin 2) = Fin.last 1 from rfl,
    P.hx0, P.hx_last, P.hy0, P.hy_last]
  norm_num

lemma plTau_one (P : PLPickands 1) : P.plTau = (1 - P.y 1) / P.y 1 := by
  unfold plTau slope
  rw [Fin.sum_univ_one]
  have hx0 : P.x 0 = 0 := P.hx0
  have hx2 : P.x 2 = 1 := P.hx_last
  have hy0 : P.y 0 = 1 := P.hy0
  have hy2 : P.y 2 = 1 := P.hy_last
  have hx1_pos : 0 < P.x 1 := by rw [← hx0]; exact P.hx_mono (by decide)
  have hx1_lt : P.x 1 < 1 := by rw [← hx2]; exact P.hx_mono (by decide)
  have hy1_pos : 0 < P.y 1 := P.y_pos 1
  change P.x 1 * (1 - P.x 1) / P.y 1 *
      ((P.y 2 - P.y 1) / (P.x 2 - P.x 1) - (P.y 1 - P.y 0) / (P.x 1 - P.x 0)) =
      (1 - P.y 1) / P.y 1
  rw [hx0, hx2, hy0, hy2]
  field_simp [hx1_pos.ne', (sub_pos.mpr hx1_lt).ne', hy1_pos.ne']
  ring

lemma plRho_one (P : PLPickands 1) : P.plRho = 3 * (1 - P.y 1) / (1 + P.y 1) := by
  unfold plRho
  rw [Fin.sum_univ_two]
  have hx0 : P.x 0 = 0 := P.hx0
  have hx2 : P.x 2 = 1 := P.hx_last
  have hy0 : P.y 0 = 1 := P.hy0
  have hy2 : P.y 2 = 1 := P.hy_last
  have hy1_pos : 0 < 1 + P.y 1 := by linarith [P.y_pos 1]
  change 12 * ((P.x 1 - P.x 0) / ((1 + P.y 0) * (1 + P.y 1)) +
      (P.x 2 - P.x 1) / ((1 + P.y 1) * (1 + P.y 2))) - 3 =
      3 * (1 - P.y 1) / (1 + P.y 1)
  rw [hx0, hx2, hy0, hy2]
  field_simp [hy1_pos.ne']
  ring

lemma bound_of_zero (P : PLPickands 0) : 3 * P.plTau / (2 + P.plTau) ≤ P.plRho := by
  rw [P.plTau_zero, P.plRho_zero]; norm_num

lemma bound_of_one (P : PLPickands 1) : 3 * P.plTau / (2 + P.plTau) = P.plRho := by
  rw [P.plTau_one, P.plRho_one]
  have hy1 : 0 < P.y 1 := P.y_pos 1
  have hy2 : 0 < 1 + P.y 1 := by linarith
  have h2t : 2 + (1 - P.y 1) / P.y 1 = (1 + P.y 1) / P.y 1 := by field_simp [hy1.ne']; ring
  rw [h2t]
  field_simp [hy1.ne', hy2.ne']

/-- Drop the first interior vertex `x₁`, producing a piecewise linear Pickands function with `n` interior vertices. -/
def dropFirst {n : ℕ} (P : PLPickands (n + 1)) : PLPickands n where
  x i := if i.val = 0 then 0 else P.x ⟨i.val + 1, by omega⟩
  y i := if i.val = 0 then 1 else P.y ⟨i.val + 1, by omega⟩
  hx0 := by simp
  hx_last := by
    simp only [Fin.val_last, show n + 1 ≠ 0 by omega, ite_false]
    exact P.hx_last
  hx_mono := by
    intro i j hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by omega
      simp only [hi, ite_true, hj, ite_false]
      rw [← P.hx0]; exact P.hx_mono (by change 0 < j.val + 1; omega)
    · have hj : j.val ≠ 0 := by omega
      simp only [hi, hj, ite_false]
      exact P.hx_mono (by change i.val + 1 < j.val + 1; omega)
  hy0 := by simp
  hy_last := by
    simp only [Fin.val_last, show n + 1 ≠ 0 by omega, ite_false]
    exact P.hy_last
  hy_lo := by
    intro i
    by_cases hi : i.val = 0
    · simp [hi]
    · simp only [hi, ite_false]; exact P.hy_lo ⟨i.val + 1, by omega⟩
  hy_hi := by
    intro i
    by_cases hi : i.val = 0
    · simp [hi]
    · simp only [hi, ite_false]; exact P.hy_hi ⟨i.val + 1, by omega⟩
  hslope_mono := by
    intro i
    by_cases hi : i.val = 0
    · simp only [hi, ite_true, show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 2 ≠ 0 by omega, ite_false]
      have h1 := P.hslope_mono ⟨0, by omega⟩
      have h2 := P.hslope_mono ⟨1, by omega⟩
      have hx0 : P.x 0 = 0 := P.hx0
      have hy0 : P.y 0 = 1 := P.hy0
      have hd1 : 0 < P.x 1 - P.x 0 := sub_pos.mpr (P.hx_mono (show (0 : Fin (n + 3)) < 1 by change (0 : ℕ) < 1; omega))
      have hd2 : 0 < P.x 2 - P.x 1 := sub_pos.mpr (P.hx_mono (show (1 : Fin (n + 3)) < 2 by change (1 : ℕ) < 2; omega))
      have hdt : 0 < P.x 2 - 0 := by linarith
      have hsec : (P.y 2 - 1) / (P.x 2 - 0) ≤ (P.y 2 - P.y 1) / (P.x 2 - P.x 1) := by
        rw [div_le_div_iff₀ hdt hd2]
        have hs1 : (P.y 1 - 1) / (P.x 1 - 0) ≤ (P.y 2 - P.y 1) / (P.x 2 - P.x 1) := by
          have h0_eq : (⟨0, by omega⟩ : Fin (n + 3)) = 0 := Fin.ext rfl
          have h1_eq : (⟨0 + 1, by omega⟩ : Fin (n + 3)) = 1 := Fin.ext rfl
          have h2_eq : (⟨0 + 2, by omega⟩ : Fin (n + 3)) = 2 := Fin.ext rfl
          rw [h0_eq, h1_eq, h2_eq, hx0, hy0] at h1
          exact h1
        have hmul := (div_le_div_iff₀ (by linarith : 0 < P.x 1 - 0) hd2).mp hs1
        nlinarith
      have h2' : (P.y 2 - P.y 1) / (P.x 2 - P.x 1) ≤ (P.y ⟨3, by omega⟩ - P.y 2) / (P.x ⟨3, by omega⟩ - P.x 2) := by
        have h1_eq : (⟨1, by omega⟩ : Fin (n + 3)) = 1 := Fin.ext rfl
        have h2_eq : (⟨1 + 1, by omega⟩ : Fin (n + 3)) = 2 := Fin.ext rfl
        rw [h1_eq, h2_eq] at h2
        exact h2
      have h2_eq : (⟨2, by omega⟩ : Fin (n + 3)) = 2 := Fin.ext rfl
      rw [h2_eq]; exact hsec.trans h2'
    · simp only [hi, show i.val + 1 ≠ 0 by omega, show i.val + 2 ≠ 0 by omega, ite_false]
      exact P.hslope_mono ⟨i.val + 1, by omega⟩

/-- Key algebraic step of Mroz-Trutschnig eq. (8): dropping `x₁` changes `τ` by `δτ ≥ 0`. -/
lemma plTau_sub_dropFirst {n : ℕ} (P : PLPickands (n + 1)) (hn : 1 ≤ n) :
    let x1 := P.x ⟨1, by omega⟩
    let y1 := P.y ⟨1, by omega⟩
    let x2 := P.x ⟨2, by omega⟩
    let y2 := P.y ⟨2, by omega⟩
    P.plTau - P.dropFirst.plTau =
      (x2 - x1 + x1 * y2 - x2 * y1) * (y2 - y1 - x1 * y2 + x2 * y1) /
        ((x2 - x1) * y1 * y2) := by
  intro x1 y1 x2 y2
  have hx0 : P.x ⟨0, by omega⟩ = 0 := P.hx0
  have hy0 : P.y ⟨0, by omega⟩ = 1 := P.hy0
  have hx1_pos : 0 < x1 := by rw [← hx0]; exact P.hx_mono (show (⟨0, by omega⟩ : Fin (n + 3)) < ⟨1, by omega⟩ by exact Nat.lt_succ_self 0)
  have hx12 : 0 < x2 - x1 := sub_pos.mpr (P.hx_mono (show (⟨1, by omega⟩ : Fin (n + 3)) < ⟨2, by omega⟩ by exact Nat.lt_succ_self 1))
  have hx2_pos : 0 < x2 := by linarith
  have hy1_pos : 0 < y1 := P.y_pos ⟨1, by omega⟩
  have hy2_pos : 0 < y2 := P.y_pos ⟨2, by omega⟩
  have hsum_P : P.plTau =
      (x1 * (1 - x1) / y1 * ((y2 - y1) / (x2 - x1) - (y1 - 1) / x1)) +
      (x2 * (1 - x2) / y2 * (P.slope ⟨2, by omega⟩ - (y2 - y1) / (x2 - x1))) +
      ∑ i : Fin (n - 1),
        P.x ⟨i.val + 3, by omega⟩ * (1 - P.x ⟨i.val + 3, by omega⟩) / P.y ⟨i.val + 3, by omega⟩ *
          (P.slope ⟨i.val + 3, by omega⟩ - P.slope ⟨i.val + 2, by omega⟩) := by
    unfold plTau
    cases n with
    | zero => omega
    | succ m =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have ht0 : P.slope ⟨0, by omega⟩ = (y1 - 1) / x1 := by
        unfold slope; simp only [Fin.castSucc_mk, Fin.succ_mk, hx0, hy0, sub_zero]; rfl
      have ht1 : P.slope ⟨1, by omega⟩ = (y2 - y1) / (x2 - x1) := rfl
      change P.x ⟨1, by omega⟩ * (1 - P.x ⟨1, by omega⟩) / P.y ⟨1, by omega⟩ *
          (P.slope ⟨1, by omega⟩ - P.slope ⟨0, by omega⟩) +
        (P.x ⟨2, by omega⟩ * (1 - P.x ⟨2, by omega⟩) / P.y ⟨2, by omega⟩ *
          (P.slope ⟨2, by omega⟩ - P.slope ⟨1, by omega⟩) +
          ∑ i : Fin m,
            P.x ⟨i.val + 3, by omega⟩ * (1 - P.x ⟨i.val + 3, by omega⟩) / P.y ⟨i.val + 3, by omega⟩ *
              (P.slope ⟨i.val + 3, by omega⟩ - P.slope ⟨i.val + 2, by omega⟩)) = _
      rw [ht0, ht1, ← add_assoc]
      dsimp only [x1, y1, x2, y2]
      rfl
  have hsum_Q : P.dropFirst.plTau =
      x2 * (1 - x2) / y2 * (P.slope ⟨2, by omega⟩ - (y2 - 1) / x2) +
      ∑ i : Fin (n - 1),
        P.x ⟨i.val + 3, by omega⟩ * (1 - P.x ⟨i.val + 3, by omega⟩) / P.y ⟨i.val + 3, by omega⟩ *
          (P.slope ⟨i.val + 3, by omega⟩ - P.slope ⟨i.val + 2, by omega⟩) := by
    unfold plTau
    cases n with
    | zero => omega
    | succ m =>
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
      · simp only [dropFirst, slope, Fin.val_zero, Fin.castSucc_mk, Fin.succ_mk,
          ite_true, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, ite_false, sub_zero,
          Nat.zero_add, x2, y2]
      · simp only [dropFirst, slope, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk,
          show i.val + 1 ≠ 0 by omega, show i.val + 2 ≠ 0 by omega, show i.val + 3 ≠ 0 by omega,
          ite_false, show i.val + 1 + 1 = i.val + 2 by omega, show i.val + 2 + 1 = i.val + 3 by omega]
  rw [hsum_P, hsum_Q]
  field_simp [hx1_pos.ne', hx12.ne', hx2_pos.ne', hy1_pos.ne', hy2_pos.ne']
  ring

/-- Key algebraic step of Mroz-Trutschnig eq. (9): dropping `x₁` changes `ρ` by `δρ`. -/
lemma plRho_sub_dropFirst {n : ℕ} (P : PLPickands (n + 1)) :
    let x1 := P.x ⟨1, by omega⟩
    let y1 := P.y ⟨1, by omega⟩
    let x2 := P.x ⟨2, by omega⟩
    let y2 := P.y ⟨2, by omega⟩
    P.plRho - P.dropFirst.plRho =
      6 * (x2 * (1 - y1) - x1 * (1 - y2)) / ((1 + y1) * (1 + y2)) := by
  intro x1 y1 x2 y2
  have hx0 : P.x ⟨0, by omega⟩ = 0 := P.hx0
  have hy0 : P.y ⟨0, by omega⟩ = 1 := P.hy0
  have hy1_pos : 0 < 1 + y1 := by linarith [P.y_pos ⟨1, by omega⟩]
  have hy2_pos : 0 < 1 + y2 := by linarith [P.y_pos ⟨2, by omega⟩]
  unfold plRho
  have hsP : ∑ i : Fin (n + 2),
      (P.x i.succ - P.x i.castSucc) / ((1 + P.y i.castSucc) * (1 + P.y i.succ)) =
      x1 / (2 * (1 + y1)) + (x2 - x1) / ((1 + y1) * (1 + y2)) +
      ∑ i : Fin n,
        (P.x ⟨i.val + 3, by omega⟩ - P.x ⟨i.val + 2, by omega⟩) /
          ((1 + P.y ⟨i.val + 2, by omega⟩) * (1 + P.y ⟨i.val + 3, by omega⟩)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change (P.x ⟨1, by omega⟩ - P.x ⟨0, by omega⟩) / ((1 + P.y ⟨0, by omega⟩) * (1 + P.y ⟨1, by omega⟩)) +
      ((P.x ⟨2, by omega⟩ - P.x ⟨1, by omega⟩) / ((1 + P.y ⟨1, by omega⟩) * (1 + P.y ⟨2, by omega⟩)) +
        ∑ i : Fin n, (P.x ⟨i.val + 3, by omega⟩ - P.x ⟨i.val + 2, by omega⟩) /
          ((1 + P.y ⟨i.val + 2, by omega⟩) * (1 + P.y ⟨i.val + 3, by omega⟩))) = _
    rw [hx0, hy0, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num, ← add_assoc]
  have hsQ : ∑ i : Fin (n + 1),
      (P.dropFirst.x i.succ - P.dropFirst.x i.castSucc) /
        ((1 + P.dropFirst.y i.castSucc) * (1 + P.dropFirst.y i.succ)) =
      x2 / (2 * (1 + y2)) +
      ∑ i : Fin n,
        (P.x ⟨i.val + 3, by omega⟩ - P.x ⟨i.val + 2, by omega⟩) /
          ((1 + P.y ⟨i.val + 2, by omega⟩) * (1 + P.y ⟨i.val + 3, by omega⟩)) := by
    rw [Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · simp only [dropFirst, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero, Fin.val_one,
        ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num]
      rfl
    · simp only [dropFirst, Fin.val_succ, Fin.val_castSucc, show i.val + 1 ≠ 0 by omega,
        show i.val + 2 ≠ 0 by omega, ite_false]
  rw [hsP, hsQ]
  field_simp [hy1_pos.ne', hy2_pos.ne']
  ring

lemma dropFirst_tau_le {n : ℕ} (P : PLPickands (n + 1)) (hn : 1 ≤ n) :
    P.dropFirst.plTau ≤ P.plTau := by
  have heq := P.plTau_sub_dropFirst hn
  have h1 := P.hslope_mono ⟨0, by omega⟩
  have hx0 : P.x ⟨0, by omega⟩ = 0 := P.hx0
  have hy0 : P.y ⟨0, by omega⟩ = 1 := P.hy0
  set x1 := P.x ⟨1, by omega⟩
  set y1 := P.y ⟨1, by omega⟩
  set x2 := P.x ⟨2, by omega⟩
  set y2 := P.y ⟨2, by omega⟩
  have hx1_pos : 0 < x1 := by rw [← hx0]; exact P.hx_mono (show (⟨0, by omega⟩ : Fin (n + 3)) < ⟨1, by omega⟩ by exact Nat.lt_succ_self 0)
  have hx12 : 0 < x2 - x1 := sub_pos.mpr (P.hx_mono (show (⟨1, by omega⟩ : Fin (n + 3)) < ⟨2, by omega⟩ by exact Nat.lt_succ_self 1))
  have hy1_pos : 0 < y1 := P.y_pos ⟨1, by omega⟩
  have hy2_pos : 0 < y2 := P.y_pos ⟨2, by omega⟩
  have hhi1 : y1 ≤ 1 := P.hy_hi ⟨1, by omega⟩
  have hlo2 : 1 - x2 ≤ y2 := le_trans (le_max_right _ _) (P.hy_lo ⟨2, by omega⟩)
  have h0eq : (⟨(⟨0, by omega⟩ : Fin n).val, by omega⟩ : Fin (n + 3)) = ⟨0, by omega⟩ := Fin.ext rfl
  rw [h0eq, hx0, hy0] at h1
  have hm := (div_le_div_iff₀ (by linarith : 0 < x1 - 0) hx12).mp h1
  have hlo1 : 1 - x1 ≤ y1 := le_trans (le_max_right _ _) (P.hy_lo ⟨1, by omega⟩)
  have hx1_lt1 : x1 ≤ 1 := (P.x_mem_Icc ⟨1, by omega⟩).2
  have hf1 : 0 ≤ x2 - x1 + x1 * y2 - x2 * y1 := by linarith [hm]
  have hf2 : 0 ≤ y2 - y1 - x1 * y2 + x2 * y1 := by
    have hmul : 0 ≤ x1 * (y2 - y1 - x1 * y2 + x2 * y1) := by
      have hid : x1 * (y2 - y1 - x1 * y2 + x2 * y1) =
          (1 - x1) * (x2 - x1 + x1 * y2 - x2 * y1) + (x2 - x1) * (y1 - (1 - x1)) := by ring
      rw [hid]
      nlinarith
    nlinarith [hx1_pos]
  have hnn : 0 ≤ (x2 - x1 + x1 * y2 - x2 * y1) * (y2 - y1 - x1 * y2 + x2 * y1) /
      ((x2 - x1) * y1 * y2) :=
    div_nonneg (mul_nonneg hf1 hf2) (by positivity)
  linarith

/-- Reflection `t ↦ 1 - t` preserves `PLPickands` and `plTau`. -/
def reflect {n : ℕ} (P : PLPickands n) : PLPickands n where
  x i := 1 - P.x i.rev
  y i := P.y i.rev
  hx0 := by simp [Fin.rev_zero, P.hx_last]
  hx_last := by simp [Fin.rev_last, P.hx0]
  hx_mono := by
    intro i j hij
    exact sub_lt_sub_left (P.hx_mono (Fin.rev_lt_rev.mpr hij)) 1
  hy0 := by simp [Fin.rev_zero, P.hy_last]
  hy_last := by simp [Fin.rev_last, P.hy0]
  hy_lo := by
    intro i
    have := P.hy_lo i.rev
    rwa [show max (1 - P.x i.rev) (1 - (1 - P.x i.rev)) = max (P.x i.rev) (1 - P.x i.rev) by
      rw [sub_sub_cancel, max_comm]]
  hy_hi := fun i => P.hy_hi i.rev
  hslope_mono := by
    intro i
    have hrev := P.hslope_mono i.rev
    have hi_lt : i.val < n := i.isLt
    have hr0 : (⟨i.val, by omega⟩ : Fin (n + 2)).rev = ⟨i.rev.val + 2, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
    have hr1 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)).rev = ⟨i.rev.val + 1, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
    have hr2 : (⟨i.val + 2, by omega⟩ : Fin (n + 2)).rev = ⟨i.rev.val, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
    simp only [hr0, hr1, hr2]
    have hd1 : P.x ⟨i.rev.val + 1, by omega⟩ - P.x ⟨i.rev.val, by omega⟩ > 0 :=
      sub_pos.mpr (P.hx_mono (by change i.rev.val < i.rev.val + 1; omega))
    have hd2 : P.x ⟨i.rev.val + 2, by omega⟩ - P.x ⟨i.rev.val + 1, by omega⟩ > 0 :=
      sub_pos.mpr (P.hx_mono (by change i.rev.val + 1 < i.rev.val + 2; omega))
    have eq1 : (P.y ⟨i.rev.val + 1, by omega⟩ - P.y ⟨i.rev.val + 2, by omega⟩) /
        ((1 - P.x ⟨i.rev.val + 1, by omega⟩) - (1 - P.x ⟨i.rev.val + 2, by omega⟩)) =
        -((P.y ⟨i.rev.val + 2, by omega⟩ - P.y ⟨i.rev.val + 1, by omega⟩) /
          (P.x ⟨i.rev.val + 2, by omega⟩ - P.x ⟨i.rev.val + 1, by omega⟩)) := by
      have : (1 - P.x ⟨i.rev.val + 1, by omega⟩) - (1 - P.x ⟨i.rev.val + 2, by omega⟩) =
          P.x ⟨i.rev.val + 2, by omega⟩ - P.x ⟨i.rev.val + 1, by omega⟩ := by ring
      rw [this]; ring
    have eq2 : (P.y ⟨i.rev.val, by omega⟩ - P.y ⟨i.rev.val + 1, by omega⟩) /
        ((1 - P.x ⟨i.rev.val, by omega⟩) - (1 - P.x ⟨i.rev.val + 1, by omega⟩)) =
        -((P.y ⟨i.rev.val + 1, by omega⟩ - P.y ⟨i.rev.val, by omega⟩) /
          (P.x ⟨i.rev.val + 1, by omega⟩ - P.x ⟨i.rev.val, by omega⟩)) := by
      have : (1 - P.x ⟨i.rev.val, by omega⟩) - (1 - P.x ⟨i.rev.val + 1, by omega⟩) =
          P.x ⟨i.rev.val + 1, by omega⟩ - P.x ⟨i.rev.val, by omega⟩ := by ring
      rw [this]; ring
    rw [eq1, eq2]; linarith

lemma plTau_reflect {n : ℕ} (P : PLPickands n) : P.reflect.plTau = P.plTau := by
  unfold plTau
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have hi_lt : i.val < n := i.isLt
  have hr1 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)).rev = ⟨i.rev.val + 1, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hre : (⟨i.val, by omega⟩ : Fin (n + 2)).rev = ⟨i.rev.val + 2, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hr2 : (⟨i.val + 2, by omega⟩ : Fin (n + 2)).rev = ⟨i.rev.val, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev])
  have hs : P.reflect.slope ⟨i.val + 1, by omega⟩ - P.reflect.slope ⟨i.val, by omega⟩ =
      P.slope ⟨i.rev.val + 1, by omega⟩ - P.slope ⟨i.rev.val, by omega⟩ := by
    unfold slope reflect
    change (P.y (⟨i.val + 2, by omega⟩ : Fin (n + 2)).rev - P.y (⟨i.val + 1, by omega⟩ : Fin (n + 2)).rev) /
        ((1 - P.x (⟨i.val + 2, by omega⟩ : Fin (n + 2)).rev) - (1 - P.x (⟨i.val + 1, by omega⟩ : Fin (n + 2)).rev)) -
      (P.y (⟨i.val + 1, by omega⟩ : Fin (n + 2)).rev - P.y (⟨i.val, by omega⟩ : Fin (n + 2)).rev) /
        ((1 - P.x (⟨i.val + 1, by omega⟩ : Fin (n + 2)).rev) - (1 - P.x (⟨i.val, by omega⟩ : Fin (n + 2)).rev)) =
      (P.y ⟨i.rev.val + 2, by omega⟩ - P.y ⟨i.rev.val + 1, by omega⟩) /
        (P.x ⟨i.rev.val + 2, by omega⟩ - P.x ⟨i.rev.val + 1, by omega⟩) -
      (P.y ⟨i.rev.val + 1, by omega⟩ - P.y ⟨i.rev.val, by omega⟩) /
        (P.x ⟨i.rev.val + 1, by omega⟩ - P.x ⟨i.rev.val, by omega⟩)
    rw [hr1, hre, hr2]
    set a0 := P.x ⟨i.rev.val, by omega⟩
    set a1 := P.x ⟨i.rev.val + 1, by omega⟩
    set a2 := P.x ⟨i.rev.val + 2, by omega⟩
    set b0 := P.y ⟨i.rev.val, by omega⟩
    set b1 := P.y ⟨i.rev.val + 1, by omega⟩
    set b2 := P.y ⟨i.rev.val + 2, by omega⟩
    have hd1 : a1 - a0 ≠ 0 := (sub_pos.mpr (P.hx_mono (by change i.rev.val < i.rev.val + 1; omega))).ne'
    have hd2 : a2 - a1 ≠ 0 := (sub_pos.mpr (P.hx_mono (by change i.rev.val + 1 < i.rev.val + 2; omega))).ne'
    have h1 : (1 - a0) - (1 - a1) = a1 - a0 := by ring
    have h2 : (1 - a1) - (1 - a2) = a2 - a1 := by ring
    rw [h1, h2]; field_simp [hd1, hd2]; ring
  rw [hs]; simp only [reflect, hr1, Fin.revPerm_apply]; ring

/-- Lower bound `τ(Q) ≥ (1 - y₁) / y₁` for any `PLPickands (m + 1)` (from `Q ≤ T(x₁, y₁)`). -/
lemma plTau_ge_tri {m : ℕ} (Q : PLPickands (m + 1)) :
    (1 - Q.y ⟨1, by omega⟩) / Q.y ⟨1, by omega⟩ ≤ Q.plTau := by
  induction m with
  | zero =>
    rw [show Q.plTau = (1 - Q.y 1) / Q.y 1 from Q.plTau_one]; rfl
  | succ m ih =>
    -- Drop the LAST interior vertex by reflecting, dropping first, and reflecting back
    let R := Q.reflect.dropFirst.reflect
    have hle : R.plTau ≤ Q.plTau := by
      rw [plTau_reflect]
      calc Q.reflect.dropFirst.plTau ≤ Q.reflect.plTau := Q.reflect.dropFirst_tau_le (by omega)
        _ = Q.plTau := Q.plTau_reflect
    have hy1_eq : R.y ⟨1, by omega⟩ = Q.y ⟨1, by omega⟩ := by
      simp only [R, reflect, dropFirst]
      have hr1 : (⟨1, by omega⟩ : Fin (m + 3)).rev = ⟨m + 1, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
      simp only [hr1, show m + 1 ≠ 0 by omega, ite_false]
      have hr2 : (⟨m + 1 + 1, by omega⟩ : Fin (m + 4)).rev = ⟨1, by omega⟩ := Fin.ext (by simp [Fin.val_rev])
      rw [hr2]
    have hih := ih R
    rw [hy1_eq] at hih
    exact hih.trans hle

/-- Mroz-Trutschnig Lemma 3.2: for every triangular `T(x₂, y₂)` and admissible `(x₁, y₁)`. -/
lemma mroz_lemma_3_2 {x₁ x₂ y₁ y₂ : ℝ}
    (hx1_pos : 0 < x₁) (hx12 : x₁ < x₂) (hx2_lt : x₂ < 1)
    (hy1_lo : max x₁ (1 - x₁) ≤ y₁) (hy1_hi : y₁ ≤ 1)
    (hy2_lo : max x₂ (1 - x₂) ≤ y₂) (hy2_hi : y₂ ≤ 1)
    (hconv : (y₁ - 1) / x₁ ≤ (y₂ - y₁) / (x₂ - x₁))
    (hconv2 : (y₂ - y₁) / (x₂ - x₁) ≤ (1 - y₂) / (1 - x₂)) :
    let dt := (x₂ - x₁ + x₁ * y₂ - x₂ * y₁) * (y₂ - y₁ - x₁ * y₂ + x₂ * y₁) /
        ((x₂ - x₁) * y₁ * y₂)
    let dr := 6 * (x₂ * (1 - y₁) - x₁ * (1 - y₂)) / ((1 + y₁) * (1 + y₂))
    let tauT := (1 - y₂) / y₂
    0 ≤ dr - 6 * dt / ((2 + tauT) * (2 + tauT + dt)) := by
  intro dt dr tauT
  have _ := hy1_hi
  have hx2_pos : 0 < x₂ := lt_trans hx1_pos hx12
  have h1x2 : 0 < 1 - x₂ := sub_pos.mpr hx2_lt
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx12
  have hy1_pos : 0 < y₁ := by linarith [le_max_left x₁ (1 - x₁)]
  have hy2_pos : 0 < y₂ := by linarith [le_max_left x₂ (1 - x₂)]
  have hM1 : 0 ≤ x₂ * (1 - y₁) - x₁ * (1 - y₂) := by
    have := (div_le_div_iff₀ hx1_pos hdx).mp hconv; nlinarith
  have hM2 : 0 ≤ x₂ - x₁ + x₁ * y₂ - x₂ * y₁ := by linarith [hM1]
  have hN1_np : x₁ * (1 - y₂) - x₂ * (1 - y₁) ≤ 0 := by
    linarith [hM1]
  have hN2_np : x₁ * (1 - y₂) - x₂ * (1 - y₁) + y₂ - y₁ ≤ 0 := by
    have := (div_le_div_iff₀ hdx h1x2).mp hconv2; nlinarith
  set N1 := x₁ * (1 - y₂) - x₂ * (1 - y₁)
  set N2 := x₁ * (1 - y₂) - x₂ * (1 - y₁) + y₂ - y₁
  set N3 := y₁ * (x₂ + y₂) + y₂ * (1 - x₁)
  set D1 := 1 + y₁
  set D2 := 1 + y₂
  set D3 := x₂ * y₁ * (x₂ - x₁ + y₁ * (1 - x₂))
  set D4 := y₂ * (1 - x₁) * (x₂ - x₁)
  set D5 := 2 * x₁ * y₁ * y₂ * (1 - x₂)
  set D6 := (1 - x₁) * x₁ * y₂ ^ 2
  set Den := D3 + D4 - D5 + D6
  have hdt_nn : 0 ≤ dt := by
    dsimp [dt]
    have hf2 : 0 ≤ y₂ - y₁ - x₁ * y₂ + x₂ * y₁ := by
      have hlo1 : 1 - x₁ ≤ y₁ := le_trans (le_max_right _ _) hy1_lo
      have hid : x₁ * (y₂ - y₁ - x₁ * y₂ + x₂ * y₁) =
          (1 - x₁) * (x₂ - x₁ + x₁ * y₂ - x₂ * y₁) + (x₂ - x₁) * (y₁ - (1 - x₁)) := by ring
      have hx1_le1 : x₁ ≤ 1 := le_trans hx12.le hx2_lt.le
      nlinarith [hx1_pos, hM2, hdx, hlo1, hx1_le1, hid]
    exact div_nonneg (mul_nonneg hM2 hf2) (mul_pos (mul_pos hdx hy1_pos) hy2_pos).le
  have htauT_nn : 0 ≤ tauT := div_nonneg (by linarith) hy2_pos.le
  have hden1 : 0 < 2 + tauT := by linarith
  have hden2 : 0 < 2 + tauT + dt := by linarith
  have hN3_pos : 0 < N3 := by dsimp [N3]; nlinarith [hy1_pos, hx2_pos, hy2_pos, hx12, hx2_lt]
  -- Prove Den > 0 using the shifted variable b = y₁ - (y₂ - (x₂ - x₁)(1 - y₂)/(1 - x₂))
  set b := y₁ - (y₂ - (x₂ - x₁) * (1 - y₂) / (1 - x₂))
  have hb_nn : 0 ≤ b := by
    dsimp [b]
    have hmul : (y₂ - y₁) * (1 - x₂) ≤ (1 - y₂) * (x₂ - x₁) :=
      (div_le_div_iff₀ hdx h1x2).mp hconv2
    have hdiv : (y₂ - y₁) ≤ (x₂ - x₁) * (1 - y₂) / (1 - x₂) := by
      rw [le_div_iff₀ h1x2]; linarith
    linarith
  have hDen_eq : Den =
      b ^ 2 * x₂ * (1 - x₂) + b * (x₂ - x₁) * (2 * y₂ - x₂) +
      (x₂ - x₁) * y₂ * (x₁ * (1 - y₂) - 2 * x₂ + y₂ + 1) / (1 - x₂) := by
    dsimp [Den, D3, D4, D5, D6, b]
    field_simp [h1x2.ne']; ring
  have hDen_pos : 0 < Den := by
    rw [hDen_eq]
    have t1 : 0 ≤ b ^ 2 * x₂ * (1 - x₂) := by positivity
    have t2 : 0 ≤ b * (x₂ - x₁) * (2 * y₂ - x₂) := by
      have : x₂ ≤ y₂ := le_trans (le_max_left _ _) hy2_lo
      exact mul_nonneg (mul_nonneg hb_nn hdx.le) (by linarith)
    have t3 : 0 < (x₂ - x₁) * y₂ * (x₁ * (1 - y₂) - 2 * x₂ + y₂ + 1) / (1 - x₂) := by
      have hx2y2 : x₂ ≤ y₂ := le_trans (le_max_left _ _) hy2_lo
      have hpos_lin : 0 < x₁ * (1 - y₂) - 2 * x₂ + y₂ + 1 := by
        have : 0 ≤ x₁ * (1 - y₂) := mul_nonneg hx1_pos.le (by linarith)
        linarith
      positivity
    linarith
  have hfact : dr - 6 * dt / ((2 + tauT) * (2 + tauT + dt)) = 6 * N1 * N2 * N3 / (D1 * D2 * Den) := by
    have hD1_ne : 1 + y₁ ≠ 0 := by linarith
    have hD2_ne : 1 + y₂ ≠ 0 := by linarith
    have hDen_ne : Den ≠ 0 := hDen_pos.ne'
    have heq_den : (2 + tauT) * (2 + tauT + dt) = (1 + y₂) * Den / ((x₂ - x₁) * y₁ * y₂ ^ 2) := by
      dsimp [tauT, dt, Den, D3, D4, D5, D6]
      field_simp [hy1_pos.ne', hy2_pos.ne', hdx.ne']; ring
    have hfrac : 6 * dt / ((1 + y₂) * Den / ((x₂ - x₁) * y₁ * y₂ ^ 2)) =
        6 * (dt * ((x₂ - x₁) * y₁ * y₂ ^ 2)) / ((1 + y₂) * Den) := by
      field_simp [hy1_pos.ne', hy2_pos.ne', hdx.ne', hD2_ne, hDen_ne]
    rw [heq_den, hfrac]
    dsimp [dr, N1, N2, N3, D1, D2]
    field_simp [hD1_ne, hD2_ne, hDen_ne]
    dsimp [dt, Den, D3, D4, D5, D6]
    field_simp [hy1_pos.ne', hy2_pos.ne', hdx.ne']
    ring
  rw [hfact]
  have hnum_nn : 0 ≤ 6 * N1 * N2 * N3 := by
    have : 0 ≤ N1 * N2 := mul_nonneg_of_nonpos_of_nonpos hN1_np hN2_np
    nlinarith [hN3_pos]
  have hden_pos : 0 < D1 * D2 * Den := by
    have hD1_pos : 0 < D1 := by dsimp [D1]; linarith
    have hD2_pos : 0 < D2 := by dsimp [D2]; linarith
    positivity
  exact div_nonneg hnum_nn hden_pos.le

/-- Mroz-Trutschnig Theorem 3.3 for all piecewise linear Pickands dependence functions. -/
theorem pl_mroz_trutschnig {n : ℕ} (P : PLPickands n) :
    3 * P.plTau / (2 + P.plTau) ≤ P.plRho := by
  induction n with
  | zero => exact P.bound_of_zero
  | succ n ih =>
    cases n with
    | zero => exact (P.bound_of_one).le
    | succ m =>
      let Q := P.dropFirst
      have hQ : 3 * Q.plTau / (2 + Q.plTau) ≤ Q.plRho := ih Q
      set x₁ := P.x ⟨1, by omega⟩
      set y₁ := P.y ⟨1, by omega⟩
      set x₂ := P.x ⟨2, by omega⟩
      set y₂ := P.y ⟨2, by omega⟩
      set dt := P.plTau - Q.plTau
      set dr := P.plRho - Q.plRho
      have hdt_eq : dt = (x₂ - x₁ + x₁ * y₂ - x₂ * y₁) * (y₂ - y₁ - x₁ * y₂ + x₂ * y₁) /
          ((x₂ - x₁) * y₁ * y₂) := P.plTau_sub_dropFirst (by omega)
      have hdr_eq : dr = 6 * (x₂ * (1 - y₁) - x₁ * (1 - y₂)) / ((1 + y₁) * (1 + y₂)) :=
        P.plRho_sub_dropFirst
      have hdt_nn : 0 ≤ dt := sub_nonneg.mpr (P.dropFirst_tau_le (by omega))
      have htauQ_ge : (1 - y₂) / y₂ ≤ Q.plTau := by
        have := Q.plTau_ge_tri
        have hyq : Q.y ⟨1, by omega⟩ = y₂ := by simp [Q, dropFirst]; rfl
        rwa [hyq] at this
      have htauQ_nn : 0 ≤ Q.plTau := Q.plTau_nonneg
      have htauT_nn : 0 ≤ (1 - y₂) / y₂ := div_nonneg (sub_nonneg.mpr (P.hy_hi ⟨2, by omega⟩)) (P.y_pos ⟨2, by omega⟩).le
      have hdelta_mono :
          dr - 6 * dt / ((2 + (1 - y₂) / y₂) * (2 + (1 - y₂) / y₂ + dt)) ≤
          dr - 6 * dt / ((2 + Q.plTau) * (2 + Q.plTau + dt)) := by
        have hpos1 : 0 < (2 + (1 - y₂) / y₂) * (2 + (1 - y₂) / y₂ + dt) := by positivity
        have hle_den : (2 + (1 - y₂) / y₂) * (2 + (1 - y₂) / y₂ + dt) ≤
            (2 + Q.plTau) * (2 + Q.plTau + dt) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have hfrac : 6 * dt / ((2 + Q.plTau) * (2 + Q.plTau + dt)) ≤
            6 * dt / ((2 + (1 - y₂) / y₂) * (2 + (1 - y₂) / y₂ + dt)) :=
          div_le_div_of_nonneg_left (by linarith) hpos1 hle_den
        linarith
      have hconv1 : (y₁ - 1) / x₁ ≤ (y₂ - y₁) / (x₂ - x₁) := by
        have h0 := P.hslope_mono ⟨0, by omega⟩
        change (P.y ⟨1, by omega⟩ - P.y ⟨0, by omega⟩) / (P.x ⟨1, by omega⟩ - P.x ⟨0, by omega⟩) ≤
          (P.y ⟨2, by omega⟩ - P.y ⟨1, by omega⟩) / (P.x ⟨2, by omega⟩ - P.x ⟨1, by omega⟩) at h0
        have hx0' : P.x ⟨0, by omega⟩ = 0 := P.hx0
        have hy0' : P.y ⟨0, by omega⟩ = 1 := P.hy0
        rw [hx0', hy0', sub_zero] at h0
        exact h0
      have hconv2 : (y₂ - y₁) / (x₂ - x₁) ≤ (1 - y₂) / (1 - x₂) := by
        have hx2_lt : x₂ < 1 := by rw [← P.hx_last]; exact P.hx_mono (by change 2 < m + 3; omega)
        have hind : ∀ k (hk : 2 ≤ k) (hkn : k < m + 4),
            P.slope ⟨1, by omega⟩ * (P.x ⟨k, hkn⟩ - x₂) ≤ P.y ⟨k, hkn⟩ - y₂ := by
          intro k hk hkn
          obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = 2 + r := ⟨k - 2, by omega⟩
          induction r with
          | zero => simp [x₂, y₂]
          | succ r ihr =>
            have hp := ihr (by omega) (by omega)
            have hsm : P.slope ⟨1, by omega⟩ ≤ P.slope ⟨2 + r, by omega⟩ :=
              P.slope_le_of_le (by change 1 ≤ 2 + r; omega)
            have hdx := P.dx_pos ⟨2 + r, by omega⟩
            have hst := (le_div_iff₀ hdx).mp hsm
            have hs1 : (⟨2 + r, by omega⟩ : Fin (m + 3)).succ = ⟨2 + (r + 1), hkn⟩ :=
              Fin.ext (by simp; omega)
            have hs2 : (⟨2 + r, by omega⟩ : Fin (m + 3)).castSucc = ⟨2 + r, by omega⟩ := Fin.ext rfl
            rw [hs1, hs2] at hst
            linarith
        have hf := hind (m + 3) (by omega) (by omega)
        have hx_l : P.x ⟨m + 3, by omega⟩ = 1 := P.hx_last
        have hy_l : P.y ⟨m + 3, by omega⟩ = 1 := P.hy_last
        rw [hx_l, hy_l] at hf
        exact (le_div_iff₀ (sub_pos.mpr hx2_lt)).mpr hf
      have hlem32 := mroz_lemma_3_2 (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
        (by rw [← P.hx0]; exact P.hx_mono (show (⟨0, by omega⟩ : Fin (m + 4)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by decide)))
        (P.hx_mono (show (⟨1, by omega⟩ : Fin (m + 4)) < ⟨2, by omega⟩ from Fin.mk_lt_mk.mpr (by decide)))
        (by rw [← P.hx_last]; exact P.hx_mono (show (⟨2, by omega⟩ : Fin (m + 4)) < Fin.last (m + 3) from Fin.lt_def.mpr (by simp [Fin.val_last])))
        (P.hy_lo ⟨1, by omega⟩) (P.hy_hi ⟨1, by omega⟩)
        (P.hy_lo ⟨2, by omega⟩) (P.hy_hi ⟨2, by omega⟩)
        hconv1 hconv2
      have hdelta_nn : 0 ≤ dr - 6 * dt / ((2 + Q.plTau) * (2 + Q.plTau + dt)) := by
        rw [← hdt_eq, ← hdr_eq] at hlem32
        exact hlem32.trans hdelta_mono
      have hratio : 3 * P.plTau / (2 + P.plTau) - 3 * Q.plTau / (2 + Q.plTau) =
          6 * dt / ((2 + Q.plTau) * (2 + Q.plTau + dt)) := by
        have h1 : 0 < 2 + Q.plTau := by linarith
        have h2 : 0 < 2 + P.plTau := by linarith [P.plTau_nonneg]
        have h3 : 2 + Q.plTau + dt = 2 + P.plTau := by dsimp [dt]; ring
        rw [h3]; dsimp [dt]; field_simp [h1.ne', h2.ne']; ring
      have : dr - (3 * P.plTau / (2 + P.plTau) - 3 * Q.plTau / (2 + Q.plTau)) ≥ 0 := by
        rwa [hratio]
      dsimp [dr] at this
      linarith

end PLPickands

end EVC0A97
