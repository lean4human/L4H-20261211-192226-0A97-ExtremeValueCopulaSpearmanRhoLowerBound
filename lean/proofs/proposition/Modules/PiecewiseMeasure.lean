import CopulaBasic
import PiecewiseAlgebra

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace EVC0A97

namespace PLPickands

/-- Exponential coordinate map `(s, t) ↦ (exp(-s t), exp(-s (1 - t)))`. -/
noncomputable def phiMap (st : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-st.1 * st.2), Real.exp (-st.1 * (1 - st.2)))

lemma phiMap_continuous : Continuous phiMap :=
  (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd)).prodMk
    (Real.continuous_exp.comp (continuous_fst.neg.mul (continuous_const.sub continuous_snd)))

lemma phiMap_measurable : Measurable phiMap := phiMap_continuous.measurable

/-- Gamma-2 tail integral: `∫_{s > m} s * exp(-B * s) ds = (1 + m * B) / B^2 * exp(-m * B)`. -/
lemma integral_mul_exp_neg_Ioi_tail {B m : ℝ} (hB : 0 < B) (hm : 0 ≤ m) :
    ∫ s in Ioi m, s * Real.exp (-B * s) = (1 + m * B) / B ^ 2 * Real.exp (-m * B) := by
  let F : ℝ → ℝ := fun s => -(s / B + 1 / B ^ 2) * Real.exp (-B * s)
  have hderiv : ∀ s ∈ Ici m, HasDerivAt F (s * Real.exp (-B * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun x => -(x / B + 1 / B ^ 2)) (-(1 / B)) s := by
      have h := (((hasDerivAt_id s).div_const B).add_const (1 / B ^ 2)).neg
      convert h using 1
      ext x; simp [id_eq]
    have h2 : HasDerivAt (fun x => Real.exp (-B * x)) (-B * Real.exp (-B * s)) s := by
      have h := ((hasDerivAt_id s).const_mul (-B)).exp
      convert h using 1
      · ext x; rfl
      · change -B * Real.exp (-B * s) = Real.exp (-B * s) * (-B * 1); ring
    convert h1.mul h2 using 1
    field_simp [hB.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcx : Tendsto (fun s : ℝ => B * s) atTop atTop := tendsto_id.const_mul_atTop hB
    have h1 : Tendsto (fun s : ℝ => (-(1 / B ^ 2)) * ((B * s) * Real.exp (-(B * s)))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul (hlin.comp hcx)
    have h2 : Tendsto (fun s : ℝ => (-(1 / B ^ 2)) * Real.exp (-(B * s))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcx)
    convert h1.add h2 using 1
    · ext s; dsimp [F]; field_simp [hB.ne']; ring
    · simp
  have hF_cont : ContinuousWithinAt F (Ici m) m :=
    (hderiv m (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun s => s * Real.exp (-B * s)) (Ioi m) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont
      (fun s hs => hderiv s (mem_Ici.mpr (le_of_lt hs)))
      (fun s hs => mul_nonneg (le_trans hm (mem_Ioi.mp hs).le) (Real.exp_pos _).le) htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s hs => hderiv s hs) hint htend
  have hFm : F m = -((1 + m * B) / B ^ 2 * Real.exp (-m * B)) := by
    dsimp [F]; field_simp [hB.ne']; ring
  rw [hFm] at hval; linarith

lemma lintegral_mul_exp_neg_Ioi_tail {B m : ℝ} (hB : 0 < B) (hm : 0 ≤ m) :
    ∫⁻ s in Ioi m, ENNReal.ofReal (s * Real.exp (-B * s)) =
      ENNReal.ofReal ((1 + m * B) / B ^ 2 * Real.exp (-m * B)) := by
  let F : ℝ → ℝ := fun s => -(s / B + 1 / B ^ 2) * Real.exp (-B * s)
  have hderiv : ∀ s ∈ Ici m, HasDerivAt F (s * Real.exp (-B * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun x => -(x / B + 1 / B ^ 2)) (-(1 / B)) s := by
      have h := (((hasDerivAt_id s).div_const B).add_const (1 / B ^ 2)).neg
      convert h using 1
      ext x; simp [id_eq]
    have h2 : HasDerivAt (fun x => Real.exp (-B * x)) (-B * Real.exp (-B * s)) s := by
      have h := ((hasDerivAt_id s).const_mul (-B)).exp
      convert h using 1
      · ext x; rfl
      · change -B * Real.exp (-B * s) = Real.exp (-B * s) * (-B * 1); ring
    convert h1.mul h2 using 1
    field_simp [hB.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcx : Tendsto (fun s : ℝ => B * s) atTop atTop := tendsto_id.const_mul_atTop hB
    have h1 : Tendsto (fun s : ℝ => (-(1 / B ^ 2)) * ((B * s) * Real.exp (-(B * s)))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul (hlin.comp hcx)
    have h2 : Tendsto (fun s : ℝ => (-(1 / B ^ 2)) * Real.exp (-(B * s))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcx)
    convert h1.add h2 using 1
    · ext s; dsimp [F]; field_simp [hB.ne']; ring
    · simp
  have hF_cont : ContinuousWithinAt F (Ici m) m :=
    (hderiv m (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun s => s * Real.exp (-B * s)) (Ioi m) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont
      (fun s hs => hderiv s (mem_Ici.mpr (le_of_lt hs)))
      (fun s hs => mul_nonneg (le_trans hm (mem_Ioi.mp hs).le) (Real.exp_pos _).le) htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => mul_nonneg (le_trans hm (mem_Ioi.mp hs).le) (Real.exp_pos _).le),
      integral_mul_exp_neg_Ioi_tail hB hm]

lemma lintegral_exp_neg_Ioi_tail {y m : ℝ} (hy : 0 < y) :
    ∫⁻ s in Ioi m, ENNReal.ofReal (y * Real.exp (-y * s)) = ENNReal.ofReal (Real.exp (-y * m)) := by
  let F : ℝ → ℝ := fun s => -Real.exp (-y * s)
  have hderiv : ∀ s ∈ Ici m, HasDerivAt F (y * Real.exp (-y * s)) s := fun s _ => by
    have h := ((hasDerivAt_id s).const_mul (-y)).exp.neg
    convert h using 1
    · ext x; simp [F]
    · simp [mul_comm]
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa only [F, neg_zero, Function.comp_def, id_eq, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hy)).neg
  have hF_cont : ContinuousWithinAt F (Ici m) m :=
    (hderiv m (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun s => y * Real.exp (-y * s)) (Ioi m) :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont
      (fun s hs => hderiv s (mem_Ici.mpr (le_of_lt hs)))
      (fun s _ => mul_nonneg hy.le (Real.exp_pos _).le) htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => mul_nonneg hy.le (Real.exp_pos _).le)]
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s hs => hderiv s hs) hint htend
  dsimp [F] at hval; rw [show ∫ s in Ioi m, y * Real.exp (-y * s) = Real.exp (-y * m) by linarith]

/-- The absolutely continuous component measure on segment `i` of `P`. -/
noncomputable def acMeasure {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) : Measure (ℝ × ℝ) :=
  let α := P.endOne i
  let β := P.intercept i
  let dens : ℝ × ℝ → ℝ≥0∞ := fun st =>
    if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ) then
      ENNReal.ofReal (α * β * st.1 * Real.exp (-st.1 * P.segVal i st.2))
    else 0
  ((volume.prod volume).withDensity dens).map phiMap

/-- The singular component measure at interior breakpoint `j` of `P`. -/
noncomputable def singMeasure {n : ℕ} (P : PLPickands n) (j : Fin n) : Measure (ℝ × ℝ) :=
  let x := P.x ⟨j.val + 1, by omega⟩
  let y := P.y ⟨j.val + 1, by omega⟩
  let c := x * (1 - x) / y * (P.slope ⟨j.val + 1, by omega⟩ - P.slope ⟨j.val, by omega⟩)
  let dens : ℝ → ℝ≥0∞ := fun s =>
    if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0
  (volume.withDensity dens).map (fun s => phiMap (s, x))

/-- The exact doubly stochastic measure associated with a piecewise linear Pickands function `P`. -/
noncomputable def plMeasure {n : ℕ} (P : PLPickands n) : Measure (ℝ × ℝ) :=
  (∑ i : Fin (n + 1), P.acMeasure i) + (∑ j : Fin n, P.singMeasure j)

/-- Left antiderivative `F₁(i, a, t) = α_i t / B_i(t) * exp(-a B_i(t) / t)`. -/
noncomputable def F1 {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) (a t : ℝ) : ℝ :=
  if t = 0 then 0 else P.endOne i * t / P.segVal i t * Real.exp (-(a / t) * P.segVal i t)

/-- Right antiderivative `F₂(i, b, t) = -β_i (1 - t) / B_i(t) * exp(-b B_i(t) / (1 - t))`. -/
noncomputable def F2 {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) (b t : ℝ) : ℝ :=
  if t = 1 then 0 else -(P.intercept i * (1 - t) / P.segVal i t) * Real.exp (-(b / (1 - t)) * P.segVal i t)

lemma segVal_pos_of_mem_Icc {n : ℕ} (P : PLPickands n) (i : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Icc (P.x i.castSucc) (P.x i.succ)) : 0 < P.segVal i t := by
  rw [← P.plEval_eq_segVal i ht]
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (P.x_mem_Icc i.castSucc).1 ht.1, le_trans ht.2 (P.x_mem_Icc i.succ).2⟩
  have := (P.plEval_bounds hti).1
  rcases le_total t (1 / 2) with h | h
  · linarith [le_max_right t (1 - t)]
  · linarith [le_max_left t (1 - t)]

lemma hasDerivAt_F1 {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) {a t : ℝ}
    (ht0 : 0 < t) (hB : 0 < P.segVal i t) :
    HasDerivAt (P.F1 i a)
      (P.endOne i * P.intercept i * ((1 + (a / t) * P.segVal i t) / (P.segVal i t) ^ 2 *
        Real.exp (-(a / t) * P.segVal i t))) t := by
  set α := P.endOne i
  set β := P.intercept i
  have heq_nhd : P.F1 i a =ᶠ[𝓝 t] fun s => α * s / (α * s + β * (1 - s)) * Real.exp (-a * (α * s + β * (1 - s)) / s) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht0] with s hs
    simp only [F1, (mem_Ioi.mp hs).ne', ite_false, P.segVal_eq_convex_combo i s]
    congr 2; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq_nhd
  have hBs : P.segVal i t = α * t + β * (1 - t) := P.segVal_eq_convex_combo i t
  have hB_pos : 0 < α * t + β * (1 - t) := hBs ▸ hB
  have hdB : HasDerivAt (fun s => α * s + β * (1 - s)) (α - β) t := by
    have h1 : HasDerivAt (fun s => α * s) α t := by
      convert (hasDerivAt_id t).const_mul α using 1
      · ext s; simp [id_eq]
      · ring
    have h2 : HasDerivAt (fun s => β * (1 - s)) (-β) t := by
      have hm : HasDerivAt (fun s => 1 - s) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · ext s; simp [id_eq]
        · ring
      convert hm.const_mul β using 1; ring
    convert h1.add h2 using 1
  have hd1 : HasDerivAt (fun s => α * s / (α * s + β * (1 - s)))
      (α * β / (α * t + β * (1 - t)) ^ 2) t := by
    have h := ((hasDerivAt_id t).const_mul α).div hdB hB_pos.ne'
    convert h using 1
    · ext s; simp [id_eq]
    · simp only [id_eq]; field_simp [hB_pos.ne']; ring
  have hd_arg : HasDerivAt (fun s => -a * (α * s + β * (1 - s)) / s)
      (a * β / t ^ 2) t := by
    have h := (hdB.const_mul (-a)).div (hasDerivAt_id t) ht0.ne'
    convert h using 1
    · ext s; simp [id_eq]
    · simp only [id_eq]; field_simp [ht0.ne']; ring
  have hd2 := hd_arg.exp
  convert hd1.mul hd2 using 1
  rw [hBs]; field_simp [ht0.ne', hB_pos.ne']

lemma hasDerivAt_F2 {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) {b t : ℝ}
    (ht1 : t < 1) (hB : 0 < P.segVal i t) :
    HasDerivAt (P.F2 i b)
      (P.endOne i * P.intercept i * ((1 + (b / (1 - t)) * P.segVal i t) / (P.segVal i t) ^ 2 *
        Real.exp (-(b / (1 - t)) * P.segVal i t))) t := by
  set α := P.endOne i
  set β := P.intercept i
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have heq_nhd : P.F2 i b =ᶠ[𝓝 t] fun s => -(β * (1 - s) / (α * s + β * (1 - s))) * Real.exp (-b * (α * s + β * (1 - s)) / (1 - s)) := by
    filter_upwards [isOpen_Iio.mem_nhds ht1] with s hs
    simp only [F2, (mem_Iio.mp hs).ne, ite_false, P.segVal_eq_convex_combo i s]
    congr 2; ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq_nhd
  have hBs : P.segVal i t = α * t + β * (1 - t) := P.segVal_eq_convex_combo i t
  have hB_pos : 0 < α * t + β * (1 - t) := hBs ▸ hB
  have hd1m : HasDerivAt (fun s => 1 - s) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · ext s; simp [id_eq]
    · ring
  have hdB : HasDerivAt (fun s => α * s + β * (1 - s)) (α - β) t := by
    have h1 : HasDerivAt (fun s => α * s) α t := by
      convert (hasDerivAt_id t).const_mul α using 1
      · ext s; simp [id_eq]
      · ring
    have h2 : HasDerivAt (fun s => β * (1 - s)) (-β) t := by
      convert hd1m.const_mul β using 1; ring
    convert h1.add h2 using 1
  have hd1 : HasDerivAt (fun s => -(β * (1 - s) / (α * s + β * (1 - s))))
      (α * β / (α * t + β * (1 - t)) ^ 2) t := by
    have h := ((hd1m.const_mul β).div hdB hB_pos.ne').neg
    convert h using 1; field_simp [hB_pos.ne']; ring
  have hd_arg : HasDerivAt (fun s => -b * (α * s + β * (1 - s)) / (1 - s))
      (-(b * α / (1 - t) ^ 2)) t := by
    have h := (hdB.const_mul (-b)).div hd1m h1t.ne'
    convert h using 1; field_simp [h1t.ne']; ring
  have hd2 := hd_arg.exp
  convert hd1.mul hd2 using 1
  rw [hBs]; field_simp [h1t.ne', hB_pos.ne']

lemma lintegral_ac_left {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) {a p q : ℝ}
    (ha : 0 < a) (hxp : P.x i.castSucc ≤ p) (hpq : p ≤ q) (hqx : q ≤ P.x i.succ) :
    ∫⁻ t in Ioo p q,
      ENNReal.ofReal (P.endOne i * P.intercept i *
        ((1 + (a / t) * P.segVal i t) / (P.segVal i t) ^ 2 *
          Real.exp (-(a / t) * P.segVal i t))) =
      ENNReal.ofReal (P.F1 i a q - P.F1 i a p) := by
  by_cases hαβ : P.endOne i * P.intercept i = 0
  · rcases mul_eq_zero.mp hαβ with hα | hβ
    · simp [hα, F1]
    · -- If β = 0, then segVal i t = α t, so F1 is fixed at exp(-a α) (when t > 0)
      have hα_pos : 0 < P.endOne i := by
        have hpos := P.segVal_pos_of_mem_Icc i ⟨le_rfl, (P.hx_mono i.castSucc_lt_succ).le⟩
        rw [P.segVal_eq_convex_combo, hβ] at hpos; nlinarith [(P.x_mem_Icc i.castSucc).1]
      have hx_pos : 0 < P.x i.castSucc := by
        have hpos := P.segVal_pos_of_mem_Icc i ⟨le_rfl, (P.hx_mono i.castSucc_lt_succ).le⟩
        rw [P.segVal_eq_convex_combo, hβ] at hpos; nlinarith
      have hfp : P.F1 i a p = Real.exp (-a * P.endOne i) := by
        have hp0 : p ≠ 0 := by linarith
        simp only [F1, hp0, ite_false, P.segVal_eq_convex_combo, hβ, zero_mul, add_zero]
        field_simp [hα_pos.ne', hp0]
      have hfq : P.F1 i a q = Real.exp (-a * P.endOne i) := by
        have hq0 : q ≠ 0 := by linarith
        simp only [F1, hq0, ite_false, P.segVal_eq_convex_combo, hβ, zero_mul, add_zero]
        field_simp [hα_pos.ne', hq0]
      simp [hβ, hfp, hfq]
  · have hα : 0 < P.endOne i := lt_of_le_of_ne (P.endOne_ge_zero i) (fun h => hαβ (by rw [← h, zero_mul]))
    have hβ : 0 < P.intercept i := lt_of_le_of_ne (P.intercept_ge_zero i) (fun h => hαβ (by rw [← h, mul_zero]))
    have hp0 : 0 ≤ p := le_trans (P.x_mem_Icc i.castSucc).1 hxp
    have hcont_F1 : ContinuousOn (P.F1 i a) (Icc p q) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have hF0 : P.F1 i a 0 = 0 := by simp [F1]
        have hlim : Tendsto (P.F1 i a) (𝓝[>] 0) (𝓝 0) := by
          have hB0 : 0 < P.segVal i 0 := by rw [P.segVal_eq_convex_combo]; linarith
          have harg : Tendsto (fun s : ℝ => (a / s) * P.segVal i s) (𝓝[>] 0) atTop := by
            have hc1 : Tendsto (fun s : ℝ => a / s) (𝓝[>] 0) atTop :=
              Tendsto.const_mul_atTop ha tendsto_inv_nhdsGT_zero
            have hc2 : Tendsto (fun s : ℝ => P.segVal i s) (𝓝[>] 0) (𝓝 (P.segVal i 0)) :=
              (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto 0 |>.mono_left nhdsWithin_le_nhds
            exact Tendsto.atTop_mul_pos hB0 hc1 hc2
          have hexp0 : Tendsto (fun s : ℝ => Real.exp (-((a / s) * P.segVal i s))) (𝓝[>] 0) (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
          have hpref : Tendsto (fun s : ℝ => P.endOne i * s / P.segVal i s) (𝓝[>] 0) (𝓝 0) := by
            have hc1 : Tendsto (fun s : ℝ => P.endOne i * s) (𝓝[>] 0) (𝓝 0) := by
              have hc : Continuous (fun s : ℝ => P.endOne i * s) := continuous_const.mul continuous_id
              simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
            have hc2 : Tendsto (fun s : ℝ => P.segVal i s) (𝓝[>] 0) (𝓝 (P.segVal i 0)) :=
              (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto 0 |>.mono_left nhdsWithin_le_nhds
            convert hc1.div hc2 hB0.ne' using 1; simp
          refine (show Tendsto (fun s => P.endOne i * s / P.segVal i s * Real.exp (-(a / s) * P.segVal i s)) (𝓝[>] 0) (𝓝 0) from ?_).congr' ?_
          · simpa only [mul_zero, neg_mul] using hpref.mul hexp0
          · filter_upwards [self_mem_nhdsWithin] with s hs
            simp only [F1, (mem_Ioi.mp hs).ne', ite_false, neg_mul]
        have hwa : Tendsto (P.F1 i a) (𝓝[Icc 0 q] 0) (𝓝 0) := by
          rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := hlim ε hε
          refine ⟨δ, hδ, fun s hs hdist => ?_⟩
          by_cases hs0 : s = 0
          · subst hs0; simp [F1, hε]
          · exact h (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hdist
        have hwa' : Tendsto (P.F1 i a) (𝓝[Icc 0 q] 0) (𝓝 (P.F1 i a 0)) := by rwa [hF0]
        exact hwa'.mono_left (nhdsWithin_mono _ (Icc_subset_Icc hp0 le_rfl))
      · have htp : 0 < t := lt_of_le_of_ne (le_trans hp0 ht.1) (Ne.symm ht0)
        have hB := P.segVal_pos_of_mem_Icc i ⟨le_trans hxp ht.1, le_trans ht.2 hqx⟩
        exact (P.hasDerivAt_F1 i htp hB).continuousAt.continuousWithinAt
    let g := fun t => P.endOne i * P.intercept i *
      ((1 + (a / t) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(a / t) * P.segVal i t))
    have hnn : ∀ t ∈ Ioo p q, 0 ≤ g t := fun t ht => by
      have htp : 0 < t := lt_of_le_of_lt hp0 ht.1
      have hB := P.segVal_pos_of_mem_Icc i ⟨le_trans hxp ht.1.le, le_trans ht.2.le hqx⟩
      dsimp [g]; positivity
    have hint : IntegrableOn g (Ioo p q) := by
      have hIoc := intervalIntegral.integrableOn_deriv_of_nonneg hcont_F1
        (fun t ht => P.hasDerivAt_F1 i (lt_of_le_of_lt hp0 ht.1)
          (P.segVal_pos_of_mem_Icc i ⟨le_trans hxp ht.1.le, le_trans ht.2.le hqx⟩))
        hnn
      exact hIoc.mono_set Ioo_subset_Ioc_self
    have hval := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hpq hcont_F1
      (fun t ht => (P.hasDerivAt_F1 i (lt_of_le_of_lt hp0 ht.1)
        (P.segVal_pos_of_mem_Icc i ⟨le_trans hxp ht.1.le, le_trans ht.2.le hqx⟩)).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpq).mpr hint)
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioo).mono hnn),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq, hval]

lemma lintegral_ac_right {n : ℕ} (P : PLPickands n) (i : Fin (n + 1)) {b p q : ℝ}
    (hb : 0 < b) (hxp : P.x i.castSucc ≤ p) (hpq : p ≤ q) (hqx : q ≤ P.x i.succ) :
    ∫⁻ t in Ioo p q,
      ENNReal.ofReal (P.endOne i * P.intercept i *
        ((1 + (b / (1 - t)) * P.segVal i t) / (P.segVal i t) ^ 2 *
          Real.exp (-(b / (1 - t)) * P.segVal i t))) =
      ENNReal.ofReal (P.F2 i b q - P.F2 i b p) := by
  by_cases hαβ : P.endOne i * P.intercept i = 0
  · rcases mul_eq_zero.mp hαβ with hα | hβ
    · have hβ_pos : 0 < P.intercept i := by
        have hpos := P.segVal_pos_of_mem_Icc i ⟨(P.hx_mono i.castSucc_lt_succ).le, le_rfl⟩
        rw [P.segVal_eq_convex_combo, hα] at hpos; nlinarith [(P.x_mem_Icc i.succ).2]
      have hx_lt : P.x i.succ < 1 := by
        have hpos := P.segVal_pos_of_mem_Icc i ⟨(P.hx_mono i.castSucc_lt_succ).le, le_rfl⟩
        rw [P.segVal_eq_convex_combo, hα] at hpos; nlinarith
      have hfp : P.F2 i b p = -Real.exp (-b * P.intercept i) := by
        have hp1 : p ≠ 1 := by linarith
        simp only [F2, hp1, ite_false, P.segVal_eq_convex_combo, hα, zero_mul, zero_add]
        field_simp [hβ_pos.ne', (sub_ne_zero.mpr hp1.symm)]
      have hfq : P.F2 i b q = -Real.exp (-b * P.intercept i) := by
        have hq1 : q ≠ 1 := by linarith
        simp only [F2, hq1, ite_false, P.segVal_eq_convex_combo, hα, zero_mul, zero_add]
        field_simp [hβ_pos.ne', (sub_ne_zero.mpr hq1.symm)]
      simp [hα, hfp, hfq]
    · simp [hβ, F2]
  · have hα : 0 < P.endOne i := lt_of_le_of_ne (P.endOne_ge_zero i) (fun h => hαβ (by rw [← h, zero_mul]))
    have hβ : 0 < P.intercept i := lt_of_le_of_ne (P.intercept_ge_zero i) (fun h => hαβ (by rw [← h, mul_zero]))
    have hq1 : q ≤ 1 := le_trans hqx (P.x_mem_Icc i.succ).2
    have hcont_F2 : ContinuousOn (P.F2 i b) (Icc p q) := by
      intro t ht
      by_cases ht1 : t = 1
      · subst ht1
        have hF1 : P.F2 i b 1 = 0 := by simp [F2]
        have hlim : Tendsto (P.F2 i b) (𝓝[<] 1) (𝓝 0) := by
          have hB1 : 0 < P.segVal i 1 := by rw [P.segVal_eq_convex_combo]; linarith
          have harg : Tendsto (fun s : ℝ => (b / (1 - s)) * P.segVal i s) (𝓝[<] 1) atTop := by
            have h1s : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by
                  have hc : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
                  simpa only [sub_self] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds)
                (by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr (mem_Iio.mp hs))
            have hc1 : Tendsto (fun s : ℝ => b / (1 - s)) (𝓝[<] 1) atTop :=
              Tendsto.const_mul_atTop hb (tendsto_inv_nhdsGT_zero.comp h1s)
            have hc2 : Tendsto (fun s : ℝ => P.segVal i s) (𝓝[<] 1) (𝓝 (P.segVal i 1)) :=
              (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto 1 |>.mono_left nhdsWithin_le_nhds
            exact Tendsto.atTop_mul_pos hB1 hc1 hc2
          have hexp0 : Tendsto (fun s : ℝ => Real.exp (-((b / (1 - s)) * P.segVal i s))) (𝓝[<] 1) (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
          have hpref : Tendsto (fun s : ℝ => -(P.intercept i * (1 - s) / P.segVal i s)) (𝓝[<] 1) (𝓝 0) := by
            have hc1 : Tendsto (fun s : ℝ => P.intercept i * (1 - s)) (𝓝[<] 1) (𝓝 0) := by
              have hc : Continuous (fun s : ℝ => P.intercept i * (1 - s)) := continuous_const.mul (continuous_const.sub continuous_id)
              simpa only [sub_self, mul_zero] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
            have hc2 : Tendsto (fun s : ℝ => P.segVal i s) (𝓝[<] 1) (𝓝 (P.segVal i 1)) :=
              (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto 1 |>.mono_left nhdsWithin_le_nhds
            convert (hc1.div hc2 hB1.ne').neg using 1; simp
          refine (show Tendsto (fun s => -(P.intercept i * (1 - s) / P.segVal i s) * Real.exp (-(b / (1 - s)) * P.segVal i s)) (𝓝[<] 1) (𝓝 0) from ?_).congr' ?_
          · simpa only [mul_zero, neg_mul] using hpref.mul hexp0
          · filter_upwards [self_mem_nhdsWithin] with s hs
            simp only [F2, (mem_Iio.mp hs).ne, ite_false, neg_mul]
        have hwa : Tendsto (P.F2 i b) (𝓝[Icc p 1] 1) (𝓝 0) := by
          rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := hlim ε hε
          refine ⟨δ, hδ, fun s hs hdist => ?_⟩
          by_cases hs1 : s = 1
          · subst hs1; simp [F2, hε]
          · exact h (lt_of_le_of_ne hs.2 hs1) hdist
        have hwa' : Tendsto (P.F2 i b) (𝓝[Icc p 1] 1) (𝓝 (P.F2 i b 1)) := by rwa [hF1]
        exact hwa'.mono_left (nhdsWithin_mono _ (Icc_subset_Icc le_rfl hq1))
      · have htp : t < 1 := lt_of_le_of_ne (le_trans ht.2 hq1) ht1
        have hB := P.segVal_pos_of_mem_Icc i ⟨le_trans hxp ht.1, le_trans ht.2 hqx⟩
        exact (P.hasDerivAt_F2 i htp hB).continuousAt.continuousWithinAt
    let g := fun t => P.endOne i * P.intercept i *
      ((1 + (b / (1 - t)) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(b / (1 - t)) * P.segVal i t))
    have hnn : ∀ t ∈ Ioo p q, 0 ≤ g t := fun t ht => by
      have htp : t < 1 := lt_of_lt_of_le ht.2 hq1
      have h1t : 0 < 1 - t := sub_pos.mpr htp
      have hB := P.segVal_pos_of_mem_Icc i ⟨le_trans hxp ht.1.le, le_trans ht.2.le hqx⟩
      dsimp [g]; positivity
    have hint : IntegrableOn g (Ioo p q) := by
      have hIoc := intervalIntegral.integrableOn_deriv_of_nonneg hcont_F2
        (fun t ht => P.hasDerivAt_F2 i (lt_of_lt_of_le ht.2 hq1)
          (P.segVal_pos_of_mem_Icc i ⟨le_trans hxp ht.1.le, le_trans ht.2.le hqx⟩))
        hnn
      exact hIoc.mono_set Ioo_subset_Ioc_self
    have hval := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hpq hcont_F2
      (fun t ht => (P.hasDerivAt_F2 i (lt_of_lt_of_le ht.2 hq1)
        (P.segVal_pos_of_mem_Icc i ⟨le_trans hxp ht.1.le, le_trans ht.2.le hqx⟩)).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpq).mpr hint)
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioo).mono hnn),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq, hval]

/-- Exact CDF of `plMeasure P` on `(0, 1)^2` via 1D FTC telescoping. -/
theorem plMeasure_Iic_prod_Iic {n : ℕ} (P : PLPickands n) {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    P.plMeasure (Iic u ×ˢ Iic v) =
      ENNReal.ofReal (Real.exp (-((-Real.log u) + (-Real.log v)) *
        P.plEval ((-Real.log u) / ((-Real.log u) + (-Real.log v))))) := by
  set a := -Real.log u
  set b := -Real.log v
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hb : 0 < b := neg_pos.mpr (Real.log_neg hv.1 hv.2)
  set s0 := a + b
  set ts := a / s0
  have hs0 : 0 < s0 := by linarith
  have hts0 : 0 < ts := div_pos ha hs0
  have hts1 : ts < 1 := (div_lt_one hs0).mpr (by linarith)
  have hpre : ∀ st : ℝ × ℝ, 0 < st.1 → st.2 ∈ Ioo (0 : ℝ) 1 →
      (phiMap st ∈ Iic u ×ˢ Iic v ↔ max (a / st.2) (b / (1 - st.2)) < st.1 ∨ st.1 = max (a / st.2) (b / (1 - st.2))) := by
    intro st hs ht
    simp only [phiMap, mem_prod, mem_Iic]
    have h1 : Real.exp (-st.1 * st.2) ≤ u ↔ a / st.2 ≤ st.1 := by
      rw [← Real.exp_log hu.1, Real.exp_le_exp, div_le_iff₀ ht.1]; dsimp [a]; constructor <;> intro h <;> linarith
    have h2 : Real.exp (-st.1 * (1 - st.2)) ≤ v ↔ b / (1 - st.2) ≤ st.1 := by
      rw [← Real.exp_log hv.1, Real.exp_le_exp, div_le_iff₀ (sub_pos.mpr ht.2)]; dsimp [b]; constructor <;> intro h <;> linarith
    rw [h1, h2, ← max_le_iff, le_iff_lt_or_eq]
    exact ⟨fun h => h.elim Or.inl (fun he => Or.inr he.symm), fun h => h.elim Or.inl (fun he => Or.inr he.symm)⟩
  let acTerm : Fin (n + 1) → ℝ := fun i =>
    (P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc))) +
    (P.F2 i b (max ts (P.x i.succ)) - P.F2 i b (max ts (P.x i.castSucc)))
  let singTerm : Fin n → ℝ := fun j =>
    let x := P.x ⟨j.val + 1, by omega⟩
    let y := P.y ⟨j.val + 1, by omega⟩
    x * (1 - x) / y * (P.slope ⟨j.val + 1, by omega⟩ - P.slope ⟨j.val, by omega⟩) *
      Real.exp (-y * max (a / x) (b / (1 - x)))
  -- Evaluate each AC piece
  have hac : ∀ i : Fin (n + 1),
      P.acMeasure i (Iic u ×ˢ Iic v) = ENNReal.ofReal (acTerm i) ∧ 0 ≤ acTerm i := by
    intro i
    unfold acMeasure
    rw [Measure.map_apply phiMap_measurable (measurableSet_Iic.prod measurableSet_Iic),
        withDensity_apply _ (phiMap_measurable (measurableSet_Iic.prod measurableSet_Iic))]
    have hswap : ∫⁻ st in phiMap ⁻¹' (Iic u ×ˢ Iic v),
        (if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
         then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-st.1 * P.segVal i st.2)) else 0)
        ∂(volume.prod volume) =
        ∫⁻ t in Ioo (P.x i.castSucc) (P.x i.succ),
          ∫⁻ s in Ioi (max (a / t) (b / (1 - t))),
            ENNReal.ofReal (P.endOne i * P.intercept i * s * Real.exp (-P.segVal i t * s)) := by
      rw [← lintegral_indicator (phiMap_measurable (measurableSet_Iic.prod measurableSet_Iic))]
      have hmeas_g : Measurable (fun st : ℝ × ℝ =>
          (phiMap ⁻¹' (Iic u ×ˢ Iic v)).indicator
            (fun st => if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
              then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-st.1 * P.segVal i st.2)) else 0) st) := by
        refine Measurable.indicator ?_ (phiMap_measurable (measurableSet_Iic.prod measurableSet_Iic))
        refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst |>.inter (measurableSet_Ioo.preimage measurable_snd)) ?_ measurable_const
        exact ENNReal.measurable_ofReal.comp
          ((measurable_const.mul measurable_fst).mul
            (Real.continuous_exp.measurable.comp (measurable_fst.neg.mul
              (measurable_const.add (measurable_const.mul (measurable_snd.sub measurable_const))))))
      rw [lintegral_prod_symm _ hmeas_g.aemeasurable]
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioo (P.x i.castSucc) (P.x i.succ)
      · rw [indicator_of_mem ht]
        have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (P.x_mem_Icc i.castSucc).1 ht.1, lt_of_lt_of_le ht.2 (P.x_mem_Icc i.succ).2⟩
        have hm_pos : 0 < max (a / t) (b / (1 - t)) := lt_of_lt_of_le (div_pos ha ht01.1) (le_max_left _ _)
        have hcongr : ∀ᵐ s ∂volume,
            (phiMap ⁻¹' (Iic u ×ˢ Iic v)).indicator
              (fun st => if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
                then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-st.1 * P.segVal i st.2)) else 0) (s, t) =
            (Ioi (max (a / t) (b / (1 - t)))).indicator
              (fun s => ENNReal.ofReal (P.endOne i * P.intercept i * s * Real.exp (-P.segVal i t * s))) s := by
          have hne : ∀ᵐ s ∂volume, s ≠ max (a / t) (b / (1 - t)) := by
            rw [ae_iff]; simp
          filter_upwards [hne] with s hs_ne
          by_cases hgt : max (a / t) (b / (1 - t)) < s
          · have hs_pos : 0 < s := lt_trans hm_pos hgt
            have hmem : (s, t) ∈ phiMap ⁻¹' (Iic u ×ˢ Iic v) := (hpre (s, t) hs_pos ht01).mpr (Or.inl hgt)
            simp only [indicator_of_mem hmem, indicator_of_mem (mem_Ioi.mpr hgt), mem_Ioi, hs_pos, ht, and_self, ite_true]
            refine congrArg ENNReal.ofReal ?_
            rw [show -s * P.segVal i t = -P.segVal i t * s by ring]
          · have hnot : (s, t) ∉ phiMap ⁻¹' (Iic u ×ˢ Iic v) := by
              intro hmem
              by_cases hs_pos : 0 < s
              · rcases (hpre (s, t) hs_pos ht01).mp hmem with h1 | h2
                · exact hgt h1
                · exact hs_ne h2
              · exact not_le.mpr (by
                  have h1 : Real.exp (-s * t) ≤ Real.exp (Real.log u) := by
                    rw [Real.exp_log hu.1]; exact hmem.1
                  have := Real.exp_le_exp.mp h1
                  have : 0 < s * t := by dsimp [a] at ha; linarith
                  exact pos_of_mul_pos_left this ht01.1.le) (le_of_not_gt hs_pos)
            simp only [indicator_of_notMem hnot, indicator_of_notMem (by rwa [mem_Ioi] : s ∉ Ioi (max (a / t) (b / (1 - t))))]
        rw [lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Ioi]
      · rw [indicator_of_notMem ht]
        exact (lintegral_congr_ae (Eventually.of_forall fun x => by simp [indicator, ht])).trans lintegral_zero
    rw [hswap]
    have hinner : ∀ t ∈ Ioo (P.x i.castSucc) (P.x i.succ),
        ∫⁻ s in Ioi (max (a / t) (b / (1 - t))),
          ENNReal.ofReal (P.endOne i * P.intercept i * s * Real.exp (-P.segVal i t * s)) =
        if t < ts then
          ENNReal.ofReal (P.endOne i * P.intercept i *
            ((1 + (a / t) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(a / t) * P.segVal i t)))
        else
          ENNReal.ofReal (P.endOne i * P.intercept i *
            ((1 + (b / (1 - t)) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(b / (1 - t)) * P.segVal i t))) := by
      intro t ht
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (P.x_mem_Icc i.castSucc).1 ht.1, lt_of_lt_of_le ht.2 (P.x_mem_Icc i.succ).2⟩
      have hB := P.segVal_pos_of_mem_Icc i (Ioo_subset_Icc_self ht)
      have hconst : ∀ s : ℝ, ENNReal.ofReal (P.endOne i * P.intercept i * s * Real.exp (-P.segVal i t * s)) =
          ENNReal.ofReal (P.endOne i * P.intercept i) * ENNReal.ofReal (s * Real.exp (-P.segVal i t * s)) := fun s => by
        rw [← ENNReal.ofReal_mul (mul_nonneg (P.endOne_ge_zero i) (P.intercept_ge_zero i))]; congr 1; ring
      simp_rw [hconst]
      have hmeas_e : Measurable (fun s : ℝ => ENNReal.ofReal (s * Real.exp (-P.segVal i t * s))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_id.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      rw [lintegral_const_mul _ hmeas_e]
      rw [lintegral_mul_exp_neg_Ioi_tail hB (le_trans (div_pos ha ht01.1).le (le_max_left _ _)),
          ← ENNReal.ofReal_mul (mul_nonneg (P.endOne_ge_zero i) (P.intercept_ge_zero i))]
      split_ifs with hlt
      · have hm : max (a / t) (b / (1 - t)) = a / t := max_eq_left (by
          rw [div_le_div_iff₀ (sub_pos.mpr ht01.2) ht01.1]
          have : t * s0 < a := (lt_div_iff₀ hs0).mp hlt
          dsimp [s0] at this; nlinarith)
        rw [hm]
      · have hm : max (a / t) (b / (1 - t)) = b / (1 - t) := max_eq_right (by
          rw [div_le_div_iff₀ ht01.1 (sub_pos.mpr ht01.2)]
          have : a ≤ t * s0 := (div_le_iff₀ hs0).mp (le_of_not_gt hlt)
          dsimp [s0] at this; nlinarith)
        rw [hm]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    -- Split Ioo (x i) (x (i+1)) at ts
    have hsplit : ∫⁻ t in Ioo (P.x i.castSucc) (P.x i.succ),
        (if t < ts then ENNReal.ofReal (P.endOne i * P.intercept i *
          ((1 + (a / t) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(a / t) * P.segVal i t)))
         else ENNReal.ofReal (P.endOne i * P.intercept i *
          ((1 + (b / (1 - t)) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(b / (1 - t)) * P.segVal i t)))) =
        (∫⁻ t in Ioo (min ts (P.x i.castSucc)) (min ts (P.x i.succ)),
          ENNReal.ofReal (P.endOne i * P.intercept i *
            ((1 + (a / t) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(a / t) * P.segVal i t)))) +
        (∫⁻ t in Ioo (max ts (P.x i.castSucc)) (max ts (P.x i.succ)),
          ENNReal.ofReal (P.endOne i * P.intercept i *
            ((1 + (b / (1 - t)) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(b / (1 - t)) * P.segVal i t)))) := by
      have hdx := (P.hx_mono i.castSucc_lt_succ).le
      by_cases h1 : P.x i.succ ≤ ts
      · rw [min_eq_right (hdx.trans h1), min_eq_right h1, max_eq_left (hdx.trans h1), max_eq_left h1]
        simp only [Ioo_self, Measure.restrict_empty, lintegral_zero_measure, add_zero]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [lt_of_lt_of_le ht.2 h1]
      · by_cases h2 : ts ≤ P.x i.castSucc
        · rw [min_eq_left h2, min_eq_left (h2.trans hdx), max_eq_right h2, max_eq_right (h2.trans hdx)]
          simp only [Ioo_self, Measure.restrict_empty, lintegral_zero_measure, zero_add]
          exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [not_lt.mpr (le_trans h2 ht.1.le)]
        · push Not at h1 h2
          rw [min_eq_right h2.le, min_eq_left h1.le, max_eq_left h2.le, max_eq_right h1.le]
          have hdisj : Disjoint (Ioo (P.x i.castSucc) ts) (Ioo ts (P.x i.succ)) := by
            rw [disjoint_left]; rintro t ht1 ht2; linarith [ht1.2, ht2.1]
          have hcongr_set : Ioo (P.x i.castSucc) (P.x i.succ) =ᵐ[volume]
              Ioo (P.x i.castSucc) ts ∪ Ioo ts (P.x i.succ) := by
            have hdiff1 : (Ioo (P.x i.castSucc) (P.x i.succ)) \ (Ioo (P.x i.castSucc) ts ∪ Ioo ts (P.x i.succ)) ⊆ {ts} := by
              intro t ht; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff] at ht ⊢
              by_contra hne
              rcases lt_or_gt_of_ne hne with hl | hg
              · exact ht.2 (Or.inl ⟨ht.1.1, hl⟩)
              · exact ht.2 (Or.inr ⟨hg, ht.1.2⟩)
            have hdiff2 : (Ioo (P.x i.castSucc) ts ∪ Ioo ts (P.x i.succ)) \ Ioo (P.x i.castSucc) (P.x i.succ) = ∅ := by
              ext t
              simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false]
              rintro ⟨(⟨ha, hb⟩ | ⟨ha, hb⟩), hnot⟩
              · exact hnot ⟨ha, hb.trans h1⟩
              · exact hnot ⟨h2.trans ha, hb⟩
            exact ae_eq_set.mpr
              ⟨measure_mono_null hdiff1 Real.volume_singleton, by rw [hdiff2, measure_empty]⟩
          rw [setLIntegral_congr hcongr_set, lintegral_union measurableSet_Ioo hdisj]
          congr 1
          · exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [ht.2]
          · exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [not_lt.mpr ht.1.le]
    rw [hsplit]
    have hdx := (P.hx_mono i.castSucc_lt_succ).le
    have hval1 : ∫⁻ t in Ioo (min ts (P.x i.castSucc)) (min ts (P.x i.succ)),
        ENNReal.ofReal (P.endOne i * P.intercept i *
          ((1 + (a / t) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(a / t) * P.segVal i t))) =
        ENNReal.ofReal (P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc))) := by
      by_cases h2 : ts ≤ P.x i.castSucc
      · rw [min_eq_left h2, min_eq_left (h2.trans hdx)]; simp
      · push Not at h2
        rw [min_eq_right h2.le]
        exact P.lintegral_ac_left i ha le_rfl (le_min h2.le hdx) (min_le_right ts _)
    have hval2 : ∫⁻ t in Ioo (max ts (P.x i.castSucc)) (max ts (P.x i.succ)),
        ENNReal.ofReal (P.endOne i * P.intercept i *
          ((1 + (b / (1 - t)) * P.segVal i t) / (P.segVal i t) ^ 2 * Real.exp (-(b / (1 - t)) * P.segVal i t))) =
        ENNReal.ofReal (P.F2 i b (max ts (P.x i.succ)) - P.F2 i b (max ts (P.x i.castSucc))) := by
      by_cases h1 : P.x i.succ ≤ ts
      · rw [max_eq_left (hdx.trans h1), max_eq_left h1]; simp
      · push Not at h1
        rw [max_eq_right h1.le]
        exact P.lintegral_ac_right i hb (le_max_right ts _) (max_le h1.le hdx) le_rfl
    have hnn1 : 0 ≤ P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc)) := by
      by_cases h2 : ts ≤ P.x i.castSucc
      · rw [min_eq_left h2, min_eq_left (h2.trans hdx), sub_self]
      · push Not at h2
        by_cases hpos : P.endOne i * P.intercept i = 0
        · rcases mul_eq_zero.mp hpos with hα | hβ
          · simp [hα, F1]
          · have hα_pos : 0 < P.endOne i := by
              have hp := P.segVal_pos_of_mem_Icc i ⟨le_rfl, hdx⟩
              rw [P.segVal_eq_convex_combo, hβ] at hp; nlinarith [(P.x_mem_Icc i.castSucc).1]
            have hx_pos : 0 < P.x i.castSucc := by
              have hp := P.segVal_pos_of_mem_Icc i ⟨le_rfl, hdx⟩
              rw [P.segVal_eq_convex_combo, hβ] at hp; nlinarith
            have hf : ∀ t : ℝ, 0 < t → P.F1 i a t = Real.exp (-a * P.endOne i) := fun t ht => by
              simp only [F1, ht.ne', ite_false, P.segVal_eq_convex_combo, hβ, zero_mul, add_zero]
              field_simp [hα_pos.ne', ht.ne']
            rw [min_eq_right h2.le]
            rw [hf _ (lt_of_lt_of_le hx_pos (le_min h2.le hdx)),
                hf _ hx_pos, sub_self]
        · have hne : P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc)) ≥ 0 := by
            have hm_le : P.F1 i a (min ts (P.x i.castSucc)) ≤ P.F1 i a (min ts (P.x i.succ)) := by
              have hcont : ContinuousOn (P.F1 i a) (Icc (min ts (P.x i.castSucc)) (min ts (P.x i.succ))) := by
                intro t ht
                rw [min_eq_right h2.le] at ht
                by_cases ht0 : t = 0
                · subst ht0
                  have hα : 0 < P.endOne i := lt_of_le_of_ne (P.endOne_ge_zero i) (fun h => hpos (by rw [← h, zero_mul]))
                  have hβ : 0 < P.intercept i := lt_of_le_of_ne (P.intercept_ge_zero i) (fun h => hpos (by rw [← h, mul_zero]))
                  have hB0 : 0 < P.segVal i 0 := by rw [P.segVal_eq_convex_combo]; linarith
                  have hlim : Tendsto (P.F1 i a) (𝓝[>] 0) (𝓝 0) := by
                    have harg : Tendsto (fun s : ℝ => (a / s) * P.segVal i s) (𝓝[>] 0) atTop :=
                      Tendsto.atTop_mul_pos hB0 (Tendsto.const_mul_atTop ha tendsto_inv_nhdsGT_zero)
                        ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
                    have hpref : Tendsto (fun s : ℝ => P.endOne i * s / P.segVal i s) (𝓝[>] 0) (𝓝 0) := by
                      have hc1 : Tendsto (fun s : ℝ => P.endOne i * s) (𝓝[>] 0) (𝓝 0) := by
                        have hc : Continuous (fun s : ℝ => P.endOne i * s) := continuous_const.mul continuous_id
                        simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
                      have hc2 : Tendsto (fun s : ℝ => P.segVal i s) (𝓝[>] 0) (𝓝 (P.segVal i 0)) :=
                        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto 0 |>.mono_left nhdsWithin_le_nhds
                      convert hc1.div hc2 hB0.ne' using 1; simp
                    refine (show Tendsto (fun s => P.endOne i * s / P.segVal i s * Real.exp (-((a / s) * P.segVal i s))) (𝓝[>] 0) (𝓝 0) from ?_).congr' ?_
                    · simpa only [mul_zero, Function.comp_def] using hpref.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg)
                    filter_upwards [self_mem_nhdsWithin] with s hs
                    simp only [F1, (mem_Ioi.mp hs).ne', ite_false, neg_mul]
                  have hwa : Tendsto (P.F1 i a) (𝓝[Icc 0 (min ts (P.x i.succ))] 0) (𝓝 0) := by
                    rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
                    intro ε hε; obtain ⟨δ, hδ, h⟩ := hlim ε hε
                    refine ⟨δ, hδ, fun s hs hd => ?_⟩
                    by_cases hs0 : s = 0
                    · subst hs0; simp [F1, hε]
                    · exact h (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hd
                  have hwa' : Tendsto (P.F1 i a) (𝓝[Icc 0 (min ts (P.x i.succ))] 0) (𝓝 (P.F1 i a 0)) := by
                    simpa [F1] using hwa
                  exact hwa'.mono_left (nhdsWithin_mono _ (Icc_subset_Icc (by rw [min_eq_right h2.le]; exact (P.x_mem_Icc i.castSucc).1) le_rfl))
                · have htp : 0 < t := lt_of_le_of_ne (le_trans (P.x_mem_Icc i.castSucc).1 ht.1) (Ne.symm ht0)
                  exact (P.hasDerivAt_F1 i htp (P.segVal_pos_of_mem_Icc i ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩)).continuousAt.continuousWithinAt
              have hmono : MonotoneOn (P.F1 i a) (Icc (min ts (P.x i.castSucc)) (min ts (P.x i.succ))) :=
                monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
                  (fun t ht => by
                    rw [interior_Icc] at ht
                    have htp : 0 < t := lt_of_le_of_lt (by rw [min_eq_right h2.le]; exact (P.x_mem_Icc i.castSucc).1) ht.1
                    have hB := P.segVal_pos_of_mem_Icc i ⟨by rw [min_eq_right h2.le] at ht; exact ht.1.le, le_trans ht.2.le (min_le_right _ _)⟩
                    exact (P.hasDerivAt_F1 i htp hB).differentiableAt.differentiableWithinAt)
                  (fun t ht => by
                    rw [interior_Icc] at ht
                    have htp : 0 < t := lt_of_le_of_lt (by rw [min_eq_right h2.le]; exact (P.x_mem_Icc i.castSucc).1) ht.1
                    have hB := P.segVal_pos_of_mem_Icc i ⟨by rw [min_eq_right h2.le] at ht; exact ht.1.le, le_trans ht.2.le (min_le_right _ _)⟩
                    rw [(P.hasDerivAt_F1 i htp hB).deriv]
                    have := P.endOne_ge_zero i; have := P.intercept_ge_zero i; positivity)
              exact hmono (left_mem_Icc.mpr (min_le_min_left ts hdx)) (right_mem_Icc.mpr (min_le_min_left ts hdx)) (min_le_min_left ts hdx)
            linarith
          exact hne
    have hnn2 : 0 ≤ P.F2 i b (max ts (P.x i.succ)) - P.F2 i b (max ts (P.x i.castSucc)) := by
      by_cases h1 : P.x i.succ ≤ ts
      · rw [max_eq_left (hdx.trans h1), max_eq_left h1, sub_self]
      · push Not at h1
        by_cases hpos : P.endOne i * P.intercept i = 0
        · rcases mul_eq_zero.mp hpos with hα | hβ
          · have hβ_pos : 0 < P.intercept i := by
              have hp := P.segVal_pos_of_mem_Icc i ⟨hdx, le_rfl⟩
              rw [P.segVal_eq_convex_combo, hα] at hp; nlinarith [(P.x_mem_Icc i.succ).2]
            have hx_lt : P.x i.succ < 1 := by
              have hp := P.segVal_pos_of_mem_Icc i ⟨hdx, le_rfl⟩
              rw [P.segVal_eq_convex_combo, hα] at hp; nlinarith
            have hf : ∀ t : ℝ, t < 1 → P.F2 i b t = -Real.exp (-b * P.intercept i) := fun t ht => by
              simp only [F2, ht.ne, ite_false, P.segVal_eq_convex_combo, hα, zero_mul, zero_add]
              field_simp [hβ_pos.ne', (sub_ne_zero.mpr ht.ne')]
            rw [max_eq_right h1.le]
            rw [hf _ hx_lt, hf _ (lt_of_le_of_lt (max_le h1.le hdx) hx_lt), sub_self]
          · simp [hβ, F2]
        · have hcont : ContinuousOn (P.F2 i b) (Icc (max ts (P.x i.castSucc)) (max ts (P.x i.succ))) := by
            intro t ht
            rw [max_eq_right h1.le] at ht
            by_cases ht1 : t = 1
            · subst ht1
              have hα : 0 < P.endOne i := lt_of_le_of_ne (P.endOne_ge_zero i) (fun h => hpos (by rw [← h, zero_mul]))
              have hβ : 0 < P.intercept i := lt_of_le_of_ne (P.intercept_ge_zero i) (fun h => hpos (by rw [← h, mul_zero]))
              have hB1 : 0 < P.segVal i 1 := by rw [P.segVal_eq_convex_combo]; linarith
              have hlim : Tendsto (P.F2 i b) (𝓝[<] 1) (𝓝 0) := by
                have h1s : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) :=
                  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                    (by
                      have hc : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
                      simpa only [sub_self] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds)
                    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_pos.mpr (mem_Iio.mp hs))
                have harg : Tendsto (fun s : ℝ => (b / (1 - s)) * P.segVal i s) (𝓝[<] 1) atTop :=
                  Tendsto.atTop_mul_pos hB1 (Tendsto.const_mul_atTop hb (tendsto_inv_nhdsGT_zero.comp h1s))
                    ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto 1 |>.mono_left nhdsWithin_le_nhds)
                have hpref : Tendsto (fun s : ℝ => -(P.intercept i * (1 - s) / P.segVal i s)) (𝓝[<] 1) (𝓝 0) := by
                  have hc1 : Tendsto (fun s : ℝ => P.intercept i * (1 - s)) (𝓝[<] 1) (𝓝 0) := by
                    have hc : Continuous (fun s : ℝ => P.intercept i * (1 - s)) := continuous_const.mul (continuous_const.sub continuous_id)
                    simpa only [sub_self, mul_zero] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
                  have hc2 : Tendsto (fun s : ℝ => P.segVal i s) (𝓝[<] 1) (𝓝 (P.segVal i 1)) :=
                    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).tendsto 1 |>.mono_left nhdsWithin_le_nhds
                  convert (hc1.div hc2 hB1.ne').neg using 1; simp
                refine (show Tendsto (fun s => -(P.intercept i * (1 - s) / P.segVal i s) * Real.exp (-((b / (1 - s)) * P.segVal i s))) (𝓝[<] 1) (𝓝 0) from ?_).congr' ?_
                · simpa only [mul_zero, Function.comp_def] using hpref.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg)
                filter_upwards [self_mem_nhdsWithin] with s hs
                simp only [F2, (mem_Iio.mp hs).ne, ite_false, neg_mul]
              have hwa : Tendsto (P.F2 i b) (𝓝[Icc (max ts (P.x i.castSucc)) 1] 1) (𝓝 0) := by
                rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
                intro ε hε; obtain ⟨δ, hδ, h⟩ := hlim ε hε
                refine ⟨δ, hδ, fun s hs hd => ?_⟩
                by_cases hs1 : s = 1
                · subst hs1; simp [F2, hε]
                · exact h (lt_of_le_of_ne hs.2 hs1) hd
              have hwa' : Tendsto (P.F2 i b) (𝓝[Icc (max ts (P.x i.castSucc)) 1] 1) (𝓝 (P.F2 i b 1)) := by
                simpa [F2] using hwa
              exact hwa'.mono_left (nhdsWithin_mono _ (Icc_subset_Icc le_rfl (by rw [max_eq_right h1.le]; exact (P.x_mem_Icc i.succ).2)))
            · have htp : t < 1 := lt_of_le_of_ne (le_trans ht.2 (P.x_mem_Icc i.succ).2) ht1
              exact (P.hasDerivAt_F2 i htp (P.segVal_pos_of_mem_Icc i ⟨le_trans (le_max_right _ _) ht.1, ht.2⟩)).continuousAt.continuousWithinAt
          have hmono : MonotoneOn (P.F2 i b) (Icc (max ts (P.x i.castSucc)) (max ts (P.x i.succ))) :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
              (fun t ht => by
                rw [interior_Icc] at ht
                have htp : t < 1 := lt_of_lt_of_le ht.2 (by rw [max_eq_right h1.le]; exact (P.x_mem_Icc i.succ).2)
                have hB := P.segVal_pos_of_mem_Icc i ⟨le_trans (le_max_right _ _) ht.1.le, by rw [max_eq_right h1.le] at ht; exact ht.2.le⟩
                exact (P.hasDerivAt_F2 i htp hB).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                rw [interior_Icc] at ht
                have htp : t < 1 := lt_of_lt_of_le ht.2 (by rw [max_eq_right h1.le]; exact (P.x_mem_Icc i.succ).2)
                have h1t : 0 < 1 - t := sub_pos.mpr htp
                have hB := P.segVal_pos_of_mem_Icc i ⟨le_trans (le_max_right _ _) ht.1.le, by rw [max_eq_right h1.le] at ht; exact ht.2.le⟩
                rw [(P.hasDerivAt_F2 i htp hB).deriv]
                have := P.endOne_ge_zero i; have := P.intercept_ge_zero i; positivity)
          have := hmono (left_mem_Icc.mpr (max_le_max_left ts hdx)) (right_mem_Icc.mpr (max_le_max_left ts hdx)) (max_le_max_left ts hdx)
          linarith
    rw [hval1, hval2, ← ENNReal.ofReal_add hnn1 hnn2]
    exact ⟨rfl, add_nonneg hnn1 hnn2⟩
  -- Evaluate each singular piece
  have hsing : ∀ j : Fin n,
      P.singMeasure j (Iic u ×ˢ Iic v) = ENNReal.ofReal (singTerm j) ∧ 0 ≤ singTerm j := by
    intro j
    set x := P.x ⟨j.val + 1, by omega⟩
    set y := P.y ⟨j.val + 1, by omega⟩
    set c := x * (1 - x) / y * (P.slope ⟨j.val + 1, by omega⟩ - P.slope ⟨j.val, by omega⟩)
    have hx01 : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨by rw [← P.hx0]; exact P.hx_mono (by change 0 < j.val + 1; omega),
       by rw [← P.hx_last]; exact P.hx_mono (by change j.val + 1 < n + 1; omega)⟩
    have hy_pos : 0 < y := P.y_pos ⟨j.val + 1, by omega⟩
    have hc_nn : 0 ≤ c := mul_nonneg (div_nonneg (mul_nonneg hx01.1.le (sub_nonneg.mpr hx01.2.le)) hy_pos.le)
      (sub_nonneg.mpr (P.hslope_mono j))
    unfold singMeasure
    have hmeas_p : Measurable (fun s : ℝ => phiMap (s, x)) :=
      phiMap_measurable.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hmeas_p (measurableSet_Iic.prod measurableSet_Iic),
        withDensity_apply _ (hmeas_p (measurableSet_Iic.prod measurableSet_Iic))]
    have hm_pos : 0 < max (a / x) (b / (1 - x)) := lt_of_lt_of_le (div_pos ha hx01.1) (le_max_left _ _)
    have hcongr : ∀ᵐ s ∂volume,
        ((fun s => phiMap (s, x)) ⁻¹' (Iic u ×ˢ Iic v)).indicator
          (fun s => if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0) s =
        (Ioi (max (a / x) (b / (1 - x)))).indicator
          (fun s => ENNReal.ofReal (c * (y * Real.exp (-y * s)))) s := by
      have hne : ∀ᵐ s ∂volume, s ≠ max (a / x) (b / (1 - x)) := by rw [ae_iff]; simp
      filter_upwards [hne] with s hs_ne
      by_cases hgt : max (a / x) (b / (1 - x)) < s
      · have hs_pos : 0 < s := lt_trans hm_pos hgt
        have hmem : s ∈ (fun s => phiMap (s, x)) ⁻¹' (Iic u ×ˢ Iic v) := (hpre (s, x) hs_pos hx01).mpr (Or.inl hgt)
        simp only [indicator_of_mem hmem, indicator_of_mem (mem_Ioi.mpr hgt), hs_pos, ite_true]
      · have hnot : s ∉ (fun s => phiMap (s, x)) ⁻¹' (Iic u ×ˢ Iic v) := by
          intro hmem
          by_cases hs_pos : 0 < s
          · rcases (hpre (s, x) hs_pos hx01).mp hmem with h1 | h2
            · exact hgt h1
            · exact hs_ne h2
          · simp only [mem_preimage, phiMap, mem_prod, mem_Iic] at hmem
            have := Real.exp_le_exp.mp (by rw [Real.exp_log hu.1]; exact hmem.1 : Real.exp (-s * x) ≤ Real.exp (Real.log u))
            have : 0 < s * x := by dsimp [a] at ha; linarith
            exact hs_pos (pos_of_mul_pos_left this hx01.1.le)
        simp only [indicator_of_notMem hnot, indicator_of_notMem (by rwa [mem_Ioi] : s ∉ Ioi (max (a / x) (b / (1 - x))))]
    rw [← lintegral_indicator (hmeas_p (measurableSet_Iic.prod measurableSet_Iic)),
        lintegral_congr_ae hcongr, lintegral_indicator measurableSet_Ioi]
    have hmul : ∀ s : ℝ, ENNReal.ofReal (c * (y * Real.exp (-y * s))) =
        ENNReal.ofReal c * ENNReal.ofReal (y * Real.exp (-y * s)) := fun s => ENNReal.ofReal_mul hc_nn
    simp_rw [hmul]
    have hmeas_e : Measurable (fun s : ℝ => ENNReal.ofReal (y * Real.exp (-y * s))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
    rw [lintegral_const_mul _ hmeas_e]
    rw [lintegral_exp_neg_Ioi_tail hy_pos, ← ENNReal.ofReal_mul hc_nn]
    exact ⟨rfl, mul_nonneg hc_nn (Real.exp_pos _).le⟩
  -- Sum all AC and singular pieces
  unfold plMeasure
  rw [Measure.add_apply, Measure.finsetSum_apply, Measure.finsetSum_apply]
  have hsum_eq_ac : ∑ i : Fin (n + 1), P.acMeasure i (Iic u ×ˢ Iic v) =
      ENNReal.ofReal (∑ i : Fin (n + 1), acTerm i) := by
    simp_rw [(hac _).1]
    exact (ENNReal.ofReal_sum_of_nonneg fun i _ => (hac i).2).symm
  have hsum_eq_sing : ∑ j : Fin n, P.singMeasure j (Iic u ×ˢ Iic v) =
      ENNReal.ofReal (∑ j : Fin n, singTerm j) := by
    simp_rw [(hsing _).1]
    exact (ENNReal.ofReal_sum_of_nonneg fun j _ => (hsing j).2).symm
  rw [hsum_eq_ac, hsum_eq_sing,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => (hac i).2)
                           (Finset.sum_nonneg fun j _ => (hsing j).2)]
  congr 1
  -- Telescope LEFT of k and RIGHT of k separately (k is any segment containing ts)!
  obtain ⟨k, hk⟩ := P.exists_seg_of_mem_Icc ⟨hts0.le, hts1.le⟩
  have hF1_ts : ∀ i : Fin (n + 1), P.F1 i a ts = P.endOne i * ts / P.segVal i ts * Real.exp (-s0 * P.segVal i ts) := fun i => by
    simp only [F1, hts0.ne', ite_false]; congr 2; dsimp [ts]; field_simp [hs0.ne']
  have hF2_ts : ∀ i : Fin (n + 1), P.F2 i b ts = -(P.intercept i * (1 - ts) / P.segVal i ts) * Real.exp (-s0 * P.segVal i ts) := fun i => by
    simp only [F2, hts1.ne, ite_false]; congr 2; dsimp [ts, s0]; field_simp [hs0.ne', hb.ne']; ring
  have hslope_diff : ∀ j : Fin n,
      P.endOne j.succ - P.endOne j.castSucc =
        (1 - P.x ⟨j.val + 1, by omega⟩) * (P.slope j.succ - P.slope j.castSucc) := fun j => by
    have hBL : P.segVal j.castSucc (P.x ⟨j.val + 1, by omega⟩) = P.y ⟨j.val + 1, by omega⟩ := P.segVal_right j.castSucc
    have hBR : P.segVal j.succ (P.x ⟨j.val + 1, by omega⟩) = P.y ⟨j.val + 1, by omega⟩ := P.segVal_left j.succ
    unfold endOne intercept; unfold segVal at hBL hBR; linarith
  have hbeta_diff : ∀ j : Fin n,
      P.intercept j.castSucc - P.intercept j.succ =
        P.x ⟨j.val + 1, by omega⟩ * (P.slope j.succ - P.slope j.castSucc) := fun j => by
    have hBL : P.segVal j.castSucc (P.x ⟨j.val + 1, by omega⟩) = P.y ⟨j.val + 1, by omega⟩ := P.segVal_right j.castSucc
    have hBR : P.segVal j.succ (P.x ⟨j.val + 1, by omega⟩) = P.y ⟨j.val + 1, by omega⟩ := P.segVal_left j.succ
    unfold intercept; unfold segVal at hBL hBR; linarith
  have hjumpL : ∀ j : Fin n, P.x ⟨j.val + 1, by omega⟩ ≤ ts →
      P.F1 j.castSucc a (P.x ⟨j.val + 1, by omega⟩) - P.F1 j.succ a (P.x ⟨j.val + 1, by omega⟩) + singTerm j = 0 := by
    intro j hj
    set x := P.x ⟨j.val + 1, by omega⟩
    set y := P.y ⟨j.val + 1, by omega⟩
    have hx01 : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨by rw [← P.hx0]; exact P.hx_mono (by change 0 < j.val + 1; omega),
       by rw [← P.hx_last]; exact P.hx_mono (by change j.val + 1 < n + 1; omega)⟩
    have hy_pos : 0 < y := P.y_pos ⟨j.val + 1, by omega⟩
    have hm : max (a / x) (b / (1 - x)) = a / x := max_eq_left (by
      rw [div_le_div_iff₀ (sub_pos.mpr hx01.2) hx01.1]
      have : x * s0 ≤ a := (le_div_iff₀ hs0).mp hj
      dsimp [s0] at this; nlinarith)
    dsimp [singTerm]; rw [hm]
    have hBL : P.segVal j.castSucc x = y := P.segVal_right j.castSucc
    have hBR : P.segVal j.succ x = y := P.segVal_left j.succ
    simp only [F1, hx01.1.ne', ite_false, hBL, hBR]
    have hsd : P.endOne j.succ - P.endOne j.castSucc =
        (1 - x) * (P.slope ⟨j.val + 1, by omega⟩ - P.slope ⟨j.val, by omega⟩) := hslope_diff j
    rw [show -y * (a / x) = -(a / x) * y by ring]
    rw [show P.endOne j.castSucc * x / y * Real.exp (-(a / x) * y) -
        P.endOne j.succ * x / y * Real.exp (-(a / x) * y) =
        -(x / y * (P.endOne j.succ - P.endOne j.castSucc) * Real.exp (-(a / x) * y)) by ring]
    rw [hsd]; ring
  have hjumpR : ∀ j : Fin n, ts ≤ P.x ⟨j.val + 1, by omega⟩ →
      P.F2 j.castSucc b (P.x ⟨j.val + 1, by omega⟩) - P.F2 j.succ b (P.x ⟨j.val + 1, by omega⟩) + singTerm j = 0 := by
    intro j hj
    set x := P.x ⟨j.val + 1, by omega⟩
    set y := P.y ⟨j.val + 1, by omega⟩
    have hx01 : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨by rw [← P.hx0]; exact P.hx_mono (by change 0 < j.val + 1; omega),
       by rw [← P.hx_last]; exact P.hx_mono (by change j.val + 1 < n + 1; omega)⟩
    have hy_pos : 0 < y := P.y_pos ⟨j.val + 1, by omega⟩
    have hm : max (a / x) (b / (1 - x)) = b / (1 - x) := max_eq_right (by
      rw [div_le_div_iff₀ hx01.1 (sub_pos.mpr hx01.2)]
      have : a ≤ x * s0 := (div_le_iff₀ hs0).mp hj
      dsimp [s0] at this; nlinarith)
    dsimp [singTerm]; rw [hm]
    have hBL : P.segVal j.castSucc x = y := P.segVal_right j.castSucc
    have hBR : P.segVal j.succ x = y := P.segVal_left j.succ
    simp only [F2, hx01.2.ne, ite_false, hBL, hBR]
    have hbd : P.intercept j.castSucc - P.intercept j.succ =
        x * (P.slope ⟨j.val + 1, by omega⟩ - P.slope ⟨j.val, by omega⟩) := hbeta_diff j
    rw [show -y * (b / (1 - x)) = -(b / (1 - x)) * y by ring]
    rw [show -(P.intercept j.castSucc * (1 - x) / y) * Real.exp (-(b / (1 - x)) * y) -
        -(P.intercept j.succ * (1 - x) / y) * Real.exp (-(b / (1 - x)) * y) =
        -((1 - x) / y * (P.intercept j.castSucc - P.intercept j.succ) * Real.exp (-(b / (1 - x)) * y)) by ring]
    rw [hbd]; ring
  -- Left telescoping induction for m ≤ k.val
  have htelL : ∀ m (hm : m ≤ k.val),
      (∑ i : Fin (m + 1), (P.F1 ⟨i.val, by omega⟩ a (min ts (P.x (⟨i.val, by omega⟩ : Fin (n + 1)).succ)) -
                           P.F1 ⟨i.val, by omega⟩ a (min ts (P.x (⟨i.val, by omega⟩ : Fin (n + 1)).castSucc)))) +
      (∑ j : Fin m, singTerm ⟨j.val, by omega⟩) =
      P.F1 ⟨m, by omega⟩ a (min ts (P.x (⟨m, by omega⟩ : Fin (n + 1)).succ)) := by
    intro m hm
    induction m with
    | zero =>
      rw [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      have hx0 : P.x (0 : Fin (n + 1)).castSucc = 0 := P.hx0
      change P.F1 0 a (min ts (P.x (0 : Fin (n + 1)).succ)) - P.F1 0 a (min ts (P.x (0 : Fin (n + 1)).castSucc)) =
        P.F1 0 a (min ts (P.x (0 : Fin (n + 1)).succ))
      rw [hx0, min_eq_right hts0.le]
      simp [F1]
    | succ m ihm =>
      have hprev := ihm (by omega)
      have hxm_le : P.x ⟨m + 1, by omega⟩ ≤ ts :=
        le_trans (P.hx_mono.monotone (by change m + 1 ≤ k.val; omega)) hk.1
      have h1 : (⟨m, by omega⟩ : Fin (n + 1)).succ = ⟨m + 1, by omega⟩ := rfl
      have h2 : (⟨m + 1, by omega⟩ : Fin (n + 1)).castSucc = ⟨m + 1, by omega⟩ := rfl
      have hj' : P.F1 ⟨m, by omega⟩ a (P.x ⟨m + 1, by omega⟩) - P.F1 ⟨m + 1, by omega⟩ a (P.x ⟨m + 1, by omega⟩) +
          singTerm ⟨m, by omega⟩ = 0 := hjumpL ⟨m, by omega⟩ hxm_le
      have hsp1 : (∑ i : Fin (m + 1 + 1), (P.F1 ⟨i.val, by omega⟩ a (min ts (P.x (⟨i.val, by omega⟩ : Fin (n + 1)).succ)) -
          P.F1 ⟨i.val, by omega⟩ a (min ts (P.x (⟨i.val, by omega⟩ : Fin (n + 1)).castSucc)))) =
          (∑ i : Fin (m + 1), (P.F1 ⟨i.val, by omega⟩ a (min ts (P.x (⟨i.val, by omega⟩ : Fin (n + 1)).succ)) -
          P.F1 ⟨i.val, by omega⟩ a (min ts (P.x (⟨i.val, by omega⟩ : Fin (n + 1)).castSucc)))) +
          (P.F1 ⟨m + 1, by omega⟩ a (min ts (P.x (⟨m + 1, by omega⟩ : Fin (n + 1)).succ)) -
          P.F1 ⟨m + 1, by omega⟩ a (min ts (P.x (⟨m + 1, by omega⟩ : Fin (n + 1)).castSucc))) := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hsp2 : (∑ j : Fin (m + 1), singTerm ⟨j.val, by omega⟩) =
          (∑ j : Fin m, singTerm ⟨j.val, by omega⟩) + singTerm ⟨m, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [hsp1, hsp2]
      simp only [h1, h2, min_eq_right hxm_le] at hprev ⊢
      linarith [hprev, hj']
  -- Right telescoping induction from k.val to n
  have htelR : ∀ r (hr : k.val + r ≤ n),
      (∑ i : Fin (r + 1), (P.F2 ⟨k.val + i.val, by omega⟩ b (max ts (P.x (⟨k.val + i.val, by omega⟩ : Fin (n + 1)).succ)) -
                           P.F2 ⟨k.val + i.val, by omega⟩ b (max ts (P.x (⟨k.val + i.val, by omega⟩ : Fin (n + 1)).castSucc)))) +
      (∑ j : Fin r, singTerm ⟨k.val + j.val, by omega⟩) =
      P.F2 ⟨k.val + r, by omega⟩ b (max ts (P.x (⟨k.val + r, by omega⟩ : Fin (n + 1)).succ)) -
      P.F2 k b (max ts (P.x k.castSucc)) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ihr =>
      have hprev := ihr (by omega)
      have hxr_ge : ts ≤ P.x ⟨k.val + r + 1, by omega⟩ :=
        le_trans hk.2 (P.hx_mono.monotone (by change k.val + 1 ≤ k.val + r + 1; omega))
      have h1 : (⟨k.val + r, by omega⟩ : Fin (n + 1)).succ = ⟨k.val + r + 1, by omega⟩ := rfl
      have h2 : (⟨k.val + r + 1, by omega⟩ : Fin (n + 1)).castSucc = ⟨k.val + r + 1, by omega⟩ := rfl
      have hj' : P.F2 ⟨k.val + r, by omega⟩ b (P.x ⟨k.val + r + 1, by omega⟩) -
          P.F2 ⟨k.val + r + 1, by omega⟩ b (P.x ⟨k.val + r + 1, by omega⟩) +
          singTerm ⟨k.val + r, by omega⟩ = 0 := hjumpR ⟨k.val + r, by omega⟩ hxr_ge
      have hsp1 : (∑ i : Fin (r + 1 + 1), (P.F2 ⟨k.val + i.val, by omega⟩ b (max ts (P.x (⟨k.val + i.val, by omega⟩ : Fin (n + 1)).succ)) -
          P.F2 ⟨k.val + i.val, by omega⟩ b (max ts (P.x (⟨k.val + i.val, by omega⟩ : Fin (n + 1)).castSucc)))) =
          (∑ i : Fin (r + 1), (P.F2 ⟨k.val + i.val, by omega⟩ b (max ts (P.x (⟨k.val + i.val, by omega⟩ : Fin (n + 1)).succ)) -
          P.F2 ⟨k.val + i.val, by omega⟩ b (max ts (P.x (⟨k.val + i.val, by omega⟩ : Fin (n + 1)).castSucc)))) +
          (P.F2 ⟨k.val + r + 1, by omega⟩ b (max ts (P.x (⟨k.val + r + 1, by omega⟩ : Fin (n + 1)).succ)) -
          P.F2 ⟨k.val + r + 1, by omega⟩ b (max ts (P.x (⟨k.val + r + 1, by omega⟩ : Fin (n + 1)).castSucc))) := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hsp2 : (∑ j : Fin (r + 1), singTerm ⟨k.val + j.val, by omega⟩) =
          (∑ j : Fin r, singTerm ⟨k.val + j.val, by omega⟩) + singTerm ⟨k.val + r, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [hsp1, hsp2]
      simp only [show k.val + (r + 1) = k.val + r + 1 by omega, h1, h2, max_eq_right hxr_ge] at hprev ⊢
      linarith [hprev, hj']
  -- Combine left and right sums
  have hL_tot : (∑ i : Fin (n + 1), (P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc)))) +
      (∑ j : Fin k.val, singTerm ⟨j.val, by omega⟩) = P.F1 k a ts := by
    have hvan : ∀ i : Fin (n + 1), k.val < i.val →
        P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc)) = 0 := fun i hi => by
      have hge : ts ≤ P.x i.castSucc :=
        le_trans hk.2 (P.hx_mono.monotone (by change k.val + 1 ≤ i.val; omega))
      rw [min_eq_left hge, min_eq_left (hge.trans (P.hx_mono i.castSucc_lt_succ).le), sub_self]
    have hsplit_s : ∑ i : Fin (n + 1), (P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc))) =
        ∑ i : Fin (k.val + 1), (P.F1 ⟨i.val, by omega⟩ a (min ts (P.x (⟨i.val, by omega⟩ : Fin (n + 1)).succ)) -
                                P.F1 ⟨i.val, by omega⟩ a (min ts (P.x (⟨i.val, by omega⟩ : Fin (n + 1)).castSucc))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => i.val ≤ k.val)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ i.val ≤ k.val),
          (P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc))) = 0 :=
        Finset.sum_eq_zero fun i hi => hvan i (by simp at hi; omega)
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i hi => ⟨i.val, by simp at hi; omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg (fun z : Fin (k.val + 1) => z.val) h))
        (fun b _ => ⟨⟨b.val, by have := b.isLt; have := k.isLt; omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.lt_succ_iff.mp b.isLt, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit_s, htelL k.val le_rfl]
    simp [min_eq_left hk.2]
  have hR_tot : (∑ i : Fin (n + 1), (P.F2 i b (max ts (P.x i.succ)) - P.F2 i b (max ts (P.x i.castSucc)))) +
      (∑ j : Fin (n - k.val), singTerm ⟨k.val + j.val, by omega⟩) = -P.F2 k b ts := by
    have hvan : ∀ i : Fin (n + 1), i.val < k.val →
        P.F2 i b (max ts (P.x i.succ)) - P.F2 i b (max ts (P.x i.castSucc)) = 0 := fun i hi => by
      have hle : P.x i.succ ≤ ts :=
        le_trans (P.hx_mono.monotone (by change i.val + 1 ≤ k.val; omega)) hk.1
      rw [max_eq_left hle, max_eq_left ((P.hx_mono i.castSucc_lt_succ).le.trans hle), sub_self]
    have hsplit_s : ∑ i : Fin (n + 1), (P.F2 i b (max ts (P.x i.succ)) - P.F2 i b (max ts (P.x i.castSucc))) =
        ∑ i : Fin (n - k.val + 1), (P.F2 ⟨k.val + i.val, by omega⟩ b (max ts (P.x (⟨k.val + i.val, by omega⟩ : Fin (n + 1)).succ)) -
                                    P.F2 ⟨k.val + i.val, by omega⟩ b (max ts (P.x (⟨k.val + i.val, by omega⟩ : Fin (n + 1)).castSucc))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => k.val ≤ i.val)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ k.val ≤ i.val),
          (P.F2 i b (max ts (P.x i.succ)) - P.F2 i b (max ts (P.x i.castSucc))) = 0 :=
        Finset.sum_eq_zero fun i hi => hvan i (by simp at hi; omega)
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i hi => ⟨i.val - k.val, by simp at hi; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by simp at ha hb; have := congrArg (fun z : Fin (n - k.val + 1) => z.val) h; dsimp at this; omega))
        (fun b _ => ⟨⟨k.val + b.val, by omega⟩,
          by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_add_right _ _, Fin.ext (by simp)⟩)
        (fun a ha => by
          simp at ha
          have heq : (⟨k.val + (a.val - k.val), by omega⟩ : Fin (n + 1)) = a := Fin.ext (by dsimp; omega)
          rw [heq])
    rw [hsplit_s, htelR (n - k.val) (by omega)]
    have hlast : (⟨k.val + (n - k.val), by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
    rw [hlast, show P.x (Fin.last n).succ = 1 from P.hx_last, max_eq_right hts1.le,
        show P.F2 (Fin.last n) b 1 = 0 by simp [F2], max_eq_left hk.1, zero_sub]
  have hsing_split : (∑ j : Fin n, singTerm j) =
      (∑ j : Fin k.val, singTerm ⟨j.val, by omega⟩) +
      (∑ j : Fin (n - k.val), singTerm ⟨k.val + j.val, by omega⟩) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < k.val)]
    congr 1
    · refine Finset.sum_bij (fun j hj => ⟨j.val, by simp at hj; exact hj⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg (fun z : Fin k.val => z.val) h))
        (fun b _ => ⟨⟨b.val, by omega⟩, by simp [b.isLt], rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.sum_bij (fun j hj => ⟨j.val - k.val, by simp at hj; omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by simp at ha hb; have := congrArg (fun z : Fin (n - k.val) => z.val) h; dsimp at this; omega))
        (fun b _ => ⟨⟨k.val + b.val, by omega⟩, by simp, Fin.ext (by simp)⟩)
        (fun a ha => by simp at ha; congr 1; exact Fin.ext (by simp; omega))
  have hsum_ac : (∑ i : Fin (n + 1), acTerm i) =
      (∑ i : Fin (n + 1), (P.F1 i a (min ts (P.x i.succ)) - P.F1 i a (min ts (P.x i.castSucc)))) +
      (∑ i : Fin (n + 1), (P.F2 i b (max ts (P.x i.succ)) - P.F2 i b (max ts (P.x i.castSucc)))) :=
    Finset.sum_add_distrib
  rw [hsum_ac, hsing_split]
  have htot : P.F1 k a ts - P.F2 k b ts = Real.exp (-s0 * P.plEval ts) := by
    rw [hF1_ts, hF2_ts, P.plEval_eq_segVal k hk]
    have hB := P.segVal_pos_of_mem_Icc k hk
    have hcomb := P.segVal_eq_convex_combo k ts
    field_simp [hB.ne']; linarith
  linarith

lemma plMeasure_compl_Ioo_prod {n : ℕ} (P : PLPickands n) :
    P.plMeasure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ = 0 := by
  unfold plMeasure
  rw [Measure.add_apply, Measure.finsetSum_apply, Measure.finsetSum_apply]
  have hac : ∀ i : Fin (n + 1), P.acMeasure i (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ = 0 := fun i => by
    unfold acMeasure
    rw [Measure.map_apply phiMap_measurable (measurableSet_Ioo.prod measurableSet_Ioo).compl,
        withDensity_apply _ (phiMap_measurable (measurableSet_Ioo.prod measurableSet_Ioo).compl)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem (phiMap_measurable (measurableSet_Ioo.prod measurableSet_Ioo).compl)] with st hst
    split_ifs with h
    · exfalso; apply hst
      have ht01 : st.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (P.x_mem_Icc i.castSucc).1 h.2.1, lt_of_lt_of_le h.2.2 (P.x_mem_Icc i.succ).2⟩
      exact ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [mem_Ioi.mp h.1, ht01.1])⟩,
             ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [mem_Ioi.mp h.1, ht01.2])⟩⟩
    · rfl
  have hsing : ∀ j : Fin n, P.singMeasure j (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ = 0 := fun j => by
    unfold singMeasure
    have hmp : Measurable (fun s : ℝ => phiMap (s, P.x ⟨j.val + 1, by omega⟩)) :=
      phiMap_measurable.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hmp (measurableSet_Ioo.prod measurableSet_Ioo).compl,
        withDensity_apply _ (hmp (measurableSet_Ioo.prod measurableSet_Ioo).compl)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem (hmp (measurableSet_Ioo.prod measurableSet_Ioo).compl)] with s hs
    split_ifs with h
    · exfalso; apply hs
      have hx01 : P.x ⟨j.val + 1, by omega⟩ ∈ Ioo (0 : ℝ) 1 :=
        ⟨by rw [← P.hx0]; exact P.hx_mono (by change 0 < j.val + 1; omega),
         by rw [← P.hx_last]; exact P.hx_mono (by change j.val + 1 < n + 1; omega)⟩
      exact ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [h, hx01.1])⟩,
             ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [h, hx01.2])⟩⟩
    · rfl
  simp [hac, hsing]

lemma plMeasure_Iic_univ_fst {n : ℕ} (P : PLPickands n) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    P.plMeasure (Prod.fst ⁻¹' Iic u) = ENNReal.ofReal u := by
  let vseq : ℕ → ℝ := fun m => 1 - (1 : ℝ) / (m + 2)
  have hv_mem : ∀ m, vseq m ∈ Ioo (0 : ℝ) 1 := fun m => by
    dsimp [vseq]; constructor
    · have : (1 : ℝ) / (m + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    · have : (0 : ℝ) < 1 / (m + 2) := by positivity
      linarith
  have hv_mono : Monotone vseq := fun a b hab => by
    dsimp [vseq]; have : (1 : ℝ) / (b + 2) ≤ 1 / (a + 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    linarith
  have hun : (⋃ m : ℕ, Iic u ×ˢ Iic (vseq m)) = Iic u ×ˢ Iio 1 := by
    ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_Iic, mem_Iio]; constructor
    · rintro ⟨m, hx, hy⟩; exact ⟨hx, lt_of_le_of_lt hy (hv_mem m).2⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - y))
      refine ⟨m, hx, ?_⟩
      dsimp [vseq]
      have : 1 / (m + 2 : ℝ) < 1 - y := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (sub_pos.mpr hy)).mp hm
        nlinarith
      linarith
  have hmono_set : Monotone (fun m => Iic u ×ˢ Iic (vseq m)) := fun a b hab =>
    prod_mono Subset.rfl (Iic_subset_Iic.mpr (hv_mono hab))
  have hlim_m : Tendsto (fun m => P.plMeasure (Iic u ×ˢ Iic (vseq m))) atTop (𝓝 (P.plMeasure (Iic u ×ˢ Iio 1))) := by
    rw [← hun]; exact tendsto_measure_iUnion_atTop hmono_set
  have heq_set : P.plMeasure (Prod.fst ⁻¹' Iic u) = P.plMeasure (Iic u ×ˢ Iio 1) := by
    refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (show Prod.fst ⁻¹' Iic u \ (Iic u ×ˢ Iio 1) ⊆ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ from ?_) (P.plMeasure_compl_Ioo_prod)
      intro p hp hmem; exact hp.2 ⟨hp.1, hmem.2.2⟩
    · rw [show (Iic u ×ˢ Iio 1) \ (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iic u = ∅ by
            ext ⟨x, y⟩; simp only [Set.mem_sdiff, mem_prod, mem_Iic, mem_Iio, mem_preimage, mem_empty_iff_false, iff_false]
            rintro ⟨⟨hx, _⟩, hnot⟩; exact hnot hx, measure_empty]
  have hlim_r : Tendsto (fun m => ENNReal.ofReal (Real.exp (-((-Real.log u) + (-Real.log (vseq m))) *
      P.plEval ((-Real.log u) / ((-Real.log u) + (-Real.log (vseq m))))))) atTop (𝓝 (ENNReal.ofReal u)) := by
    have hv_lim : Tendsto vseq atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
        Tendsto.congr (fun m => by simp only [Function.comp_def]; congr 1; push_cast; ring)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hlog_v : Tendsto (fun m => -Real.log (vseq m)) atTop (𝓝 0) := by
      simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hv_lim).neg
    have hlog_u : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    have hsum : Tendsto (fun m => (-Real.log u) + (-Real.log (vseq m))) atTop (𝓝 (-Real.log u)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hlog_v
    have hrat : Tendsto (fun m => (-Real.log u) / ((-Real.log u) + (-Real.log (vseq m)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m => (-Real.log u) / ((-Real.log u) + (-Real.log (vseq m)))) atTop
          (𝓝 ((-Real.log u) / (-Real.log u))) :=
        Tendsto.div tendsto_const_nhds hsum hlog_u.ne'
      rwa [div_self hlog_u.ne'] at h0
    have hA1 : P.plEval 1 = 1 :=
      calc P.plEval 1 = P.plEval (P.x (Fin.last (n + 1))) := by rw [P.hx_last]
        _ = P.y (Fin.last (n + 1)) := P.plEval_x _
        _ = 1 := P.hy_last
    have hA : Tendsto (fun m => P.plEval ((-Real.log u) / ((-Real.log u) + (-Real.log (vseq m))))) atTop (𝓝 1) := by
      simpa [hA1, Function.comp_def] using (P.plEval_continuous.tendsto 1).comp hrat
    have hexp : Tendsto (fun m => Real.exp (-((-Real.log u) + (-Real.log (vseq m))) *
        P.plEval ((-Real.log u) / ((-Real.log u) + (-Real.log (vseq m)))))) atTop (𝓝 u) := by
      simpa [mul_one, neg_neg, Real.exp_log hu.1, Function.comp_def] using (Real.continuous_exp.tendsto _).comp ((hsum.neg).mul hA)
    exact ENNReal.continuous_ofReal.tendsto u |>.comp hexp
  have hlim_m' : Tendsto (fun m => ENNReal.ofReal (Real.exp (-((-Real.log u) + (-Real.log (vseq m))) *
      P.plEval ((-Real.log u) / ((-Real.log u) + (-Real.log (vseq m))))))) atTop (𝓝 (P.plMeasure (Iic u ×ˢ Iio 1))) := by
    refine hlim_m.congr fun m => P.plMeasure_Iic_prod_Iic hu (hv_mem m)
  rw [heq_set]
  exact tendsto_nhds_unique hlim_m' hlim_r

lemma plMeasure_Iic_univ_snd {n : ℕ} (P : PLPickands n) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    P.plMeasure (Prod.snd ⁻¹' Iic v) = ENNReal.ofReal v := by
  let useq : ℕ → ℝ := fun m => 1 - (1 : ℝ) / (m + 2)
  have hu_mem : ∀ m, useq m ∈ Ioo (0 : ℝ) 1 := fun m => by
    dsimp [useq]; constructor
    · have : (1 : ℝ) / (m + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    · have : (0 : ℝ) < 1 / (m + 2) := by positivity
      linarith
  have hu_mono : Monotone useq := fun a b hab => by
    dsimp [useq]; have : (1 : ℝ) / (b + 2) ≤ 1 / (a + 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    linarith
  have hun : (⋃ m : ℕ, Iic (useq m) ×ˢ Iic v) = Iio 1 ×ˢ Iic v := by
    ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_Iic, mem_Iio]; constructor
    · rintro ⟨m, hx, hy⟩; exact ⟨lt_of_le_of_lt hx (hu_mem m).2, hy⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - x))
      refine ⟨m, ?_, hy⟩
      dsimp [useq]
      have : 1 / (m + 2 : ℝ) < 1 - x := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (sub_pos.mpr hx)).mp hm
        nlinarith
      linarith
  have hmono_set : Monotone (fun m => Iic (useq m) ×ˢ Iic v) := fun a b hab =>
    prod_mono (Iic_subset_Iic.mpr (hu_mono hab)) Subset.rfl
  have hlim_m : Tendsto (fun m => P.plMeasure (Iic (useq m) ×ˢ Iic v)) atTop (𝓝 (P.plMeasure (Iio 1 ×ˢ Iic v))) := by
    rw [← hun]; exact tendsto_measure_iUnion_atTop hmono_set
  have heq_set : P.plMeasure (Prod.snd ⁻¹' Iic v) = P.plMeasure (Iio 1 ×ˢ Iic v) := by
    refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (show Prod.snd ⁻¹' Iic v \ (Iio 1 ×ˢ Iic v) ⊆ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ from ?_) (P.plMeasure_compl_Ioo_prod)
      intro p hp hmem; exact hp.2 ⟨hmem.1.2, hp.1⟩
    · rw [show (Iio 1 ×ˢ Iic v) \ (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Iic v = ∅ by
            ext ⟨x, y⟩; simp only [Set.mem_sdiff, mem_prod, mem_Iic, mem_Iio, mem_preimage, mem_empty_iff_false, iff_false]
            rintro ⟨⟨_, hy⟩, hnot⟩; exact hnot hy, measure_empty]
  have hlim_r : Tendsto (fun m => ENNReal.ofReal (Real.exp (-((-Real.log (useq m)) + (-Real.log v)) *
      P.plEval ((-Real.log (useq m)) / ((-Real.log (useq m)) + (-Real.log v)))))) atTop (𝓝 (ENNReal.ofReal v)) := by
    have hu_lim : Tendsto useq atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
        Tendsto.congr (fun m => by simp only [Function.comp_def]; congr 1; push_cast; ring)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hlog_u : Tendsto (fun m => -Real.log (useq m)) atTop (𝓝 0) := by
      simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp hu_lim).neg
    have hlog_v : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv.1 hv.2)
    have hsum : Tendsto (fun m => (-Real.log (useq m)) + (-Real.log v)) atTop (𝓝 (-Real.log v)) := by
      simpa only [zero_add] using hlog_u.add tendsto_const_nhds
    have hrat : Tendsto (fun m => (-Real.log (useq m)) / ((-Real.log (useq m)) + (-Real.log v))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m => (-Real.log (useq m)) / ((-Real.log (useq m)) + (-Real.log v))) atTop
          (𝓝 (0 / (-Real.log v))) :=
        hlog_u.div hsum hlog_v.ne'
      rwa [zero_div] at h0
    have hA0 : P.plEval 0 = 1 :=
      calc P.plEval 0 = P.plEval (P.x 0) := by rw [P.hx0]
        _ = P.y 0 := P.plEval_x _
        _ = 1 := P.hy0
    have hA : Tendsto (fun m => P.plEval ((-Real.log (useq m)) / ((-Real.log (useq m)) + (-Real.log v)))) atTop (𝓝 1) := by
      simpa [hA0, Function.comp_def] using (P.plEval_continuous.tendsto 0).comp hrat
    have hexp : Tendsto (fun m => Real.exp (-((-Real.log (useq m)) + (-Real.log v)) *
        P.plEval ((-Real.log (useq m)) / ((-Real.log (useq m)) + (-Real.log v))))) atTop (𝓝 v) := by
      simpa [mul_one, neg_neg, Real.exp_log hv.1, Function.comp_def] using (Real.continuous_exp.tendsto _).comp ((hsum.neg).mul hA)
    exact ENNReal.continuous_ofReal.tendsto v |>.comp hexp
  have hlim_m' : Tendsto (fun m => ENNReal.ofReal (Real.exp (-((-Real.log (useq m)) + (-Real.log v)) *
      P.plEval ((-Real.log (useq m)) / ((-Real.log (useq m)) + (-Real.log v)))))) atTop (𝓝 (P.plMeasure (Iio 1 ×ˢ Iic v))) := by
    refine hlim_m.congr fun m => P.plMeasure_Iic_prod_Iic (hu_mem m) hv
  rw [heq_set]
  exact tendsto_nhds_unique hlim_m' hlim_r

lemma plMeasure_isCopulaLaw {n : ℕ} (P : PLPickands n) : IsCopulaLaw P.plMeasure := by
  have huniv : P.plMeasure univ = 1 := by
    let useq : ℕ → ℝ := fun m => 1 - (1 : ℝ) / (m + 2)
    have hu_mem : ∀ m, useq m ∈ Ioo (0 : ℝ) 1 := fun m => by
      dsimp [useq]; constructor
      · have : (1 : ℝ) / (m + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      · have : (0 : ℝ) < 1 / (m + 2) := by positivity
        linarith
    have hu_mono : Monotone useq := fun a b hab => by
      dsimp [useq]; have : (1 : ℝ) / (b + 2) ≤ 1 / (a + 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
      linarith
    have hun : (⋃ m : ℕ, (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iic (useq m)) = (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iio (1 : ℝ) := by
      ext p; simp only [mem_iUnion, mem_preimage, mem_Iic, mem_Iio]; constructor
      · rintro ⟨m, h⟩; exact lt_of_le_of_lt h (hu_mem m).2
      · intro hp; obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - p.1))
        refine ⟨m, ?_⟩; dsimp [useq]
        have : 1 / (m + 2 : ℝ) < 1 - p.1 := by
          rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ (sub_pos.mpr hp)).mp hm; nlinarith
        linarith
    have hlim_m : Tendsto (fun m => P.plMeasure (Prod.fst ⁻¹' Iic (useq m))) atTop (𝓝 (P.plMeasure (Prod.fst ⁻¹' Iio 1))) := by
      rw [← hun]; exact tendsto_measure_iUnion_atTop fun a b hab => preimage_mono (Iic_subset_Iic.mpr (hu_mono hab))
    have hlim_r : Tendsto (fun m => ENNReal.ofReal (useq m)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
        Tendsto.congr (fun m => by simp only [Function.comp_def]; congr 1; push_cast; ring)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      have h1 : Tendsto useq atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      simpa only [ENNReal.ofReal_one, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp h1
    have h1 : P.plMeasure (Prod.fst ⁻¹' Iio 1) = 1 :=
      tendsto_nhds_unique (hlim_m.congr fun m => P.plMeasure_Iic_univ_fst (hu_mem m)) hlim_r
    have heq : P.plMeasure univ = P.plMeasure (Prod.fst ⁻¹' Iio 1) := by
      refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
      · refine measure_mono_null (show univ \ Prod.fst ⁻¹' Iio 1 ⊆ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ from ?_) P.plMeasure_compl_Ioo_prod
        intro p hp hm; exact hp.2 hm.1.2
      · rw [show (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Iio 1 \ univ = ∅ by simp, measure_empty]
    rw [heq, h1]
  have : IsProbabilityMeasure P.plMeasure := ⟨huniv⟩
  have hmarg : ∀ (proj : ℝ × ℝ → ℝ) (hm : Measurable proj)
      (hIoo : ∀ x ∈ Ioo (0 : ℝ) 1, P.plMeasure (proj ⁻¹' Iic x) = ENNReal.ofReal x)
      (hsupp : P.plMeasure (proj ⁻¹' Ioo (0 : ℝ) 1)ᶜ = 0),
      P.plMeasure.map proj = volume.restrict (Icc (0 : ℝ) 1) := by
    intro proj hm hIoo hsupp
    have hIic : ∀ x : ℝ, (P.plMeasure.map proj) (Iic x) = (volume.restrict (Icc (0 : ℝ) 1)) (Iic x) := by
      intro x
      rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
      by_cases hx0 : x ≤ 0
      · have hL : P.plMeasure (proj ⁻¹' Iic x) = 0 := by
          refine measure_mono_null (show proj ⁻¹' Iic x ⊆ (proj ⁻¹' Ioo (0 : ℝ) 1)ᶜ from ?_) hsupp
          intro p hp hmem; exact not_lt.mpr (hp.trans hx0) hmem.1
        have hR : volume (Iic x ∩ Icc (0 : ℝ) 1) = 0 := by
          refine measure_mono_null (show Iic x ∩ Icc (0 : ℝ) 1 ⊆ {0} from ?_) Real.volume_singleton
          intro y hy; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff] at hy ⊢; linarith
        rw [hL, hR]
      · by_cases hx1 : 1 ≤ x
        · have hL : P.plMeasure (proj ⁻¹' Iic x) = 1 := by
            have heq : P.plMeasure (proj ⁻¹' Iic x) = P.plMeasure univ := by
              refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
              · rw [show proj ⁻¹' Iic x \ univ = ∅ by simp, measure_empty]
              · refine measure_mono_null (show univ \ proj ⁻¹' Iic x ⊆ (proj ⁻¹' Ioo (0 : ℝ) 1)ᶜ from ?_) hsupp
                intro p hp hmem; exact hp.2 (hmem.2.le.trans hx1)
            rw [heq, huniv]
          have hR : volume (Iic x ∩ Icc (0 : ℝ) 1) = 1 := by
            rw [inter_eq_right.mpr (fun y hy => hy.2.trans hx1), Real.volume_Icc]; simp
          rw [hL, hR]
        · push Not at hx0 hx1
          rw [hIoo x ⟨hx0, hx1⟩, volume_Iic_inter_Icc ⟨hx0.le, hx1.le⟩]
    exact Measure.ext_of_Iic (P.plMeasure.map proj) (volume.restrict (Icc (0 : ℝ) 1)) hIic
  refine ⟨⟨huniv⟩, ?_, ?_⟩
  · exact hmarg Prod.fst measurable_fst (fun _ hx => P.plMeasure_Iic_univ_fst hx)
      (measure_mono_null (show (Prod.fst ⁻¹' Ioo (0 : ℝ) 1)ᶜ ⊆ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ from fun _ hp hm => hp hm.1) P.plMeasure_compl_Ioo_prod)
  · exact hmarg Prod.snd measurable_snd (fun _ hx => P.plMeasure_Iic_univ_snd hx)
      (measure_mono_null (show (Prod.snd ⁻¹' Ioo (0 : ℝ) 1)ᶜ ⊆ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ from fun _ hp hm => hp hm.2) P.plMeasure_compl_Ioo_prod)

lemma copulaOf_plMeasure {n : ℕ} (P : PLPickands n) {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    copulaOf P.plMeasure u v =
      Real.exp (-((-Real.log u) + (-Real.log v)) *
        P.plEval ((-Real.log u) / ((-Real.log u) + (-Real.log v)))) := by
  unfold copulaOf
  rw [P.plMeasure_Iic_prod_Iic hu hv, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Exact Kendall's tau of `plMeasure P` equals `P.plTau`. -/
theorem tauOf_plMeasure {n : ℕ} (P : PLPickands n) : tauOf P.plMeasure = P.plTau := by
  have hlaw := P.plMeasure_isCopulaLaw
  have := hlaw.1
  have hC_phi : ∀ s t : ℝ, 0 < s → t ∈ Ioo (0 : ℝ) 1 →
      copulaOf P.plMeasure (Real.exp (-s * t)) (Real.exp (-s * (1 - t))) =
        Real.exp (-s * P.plEval t) := by
    intro s t hs ht
    have hu : Real.exp (-s * t) ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [ht.1])⟩
    have hv : Real.exp (-s * (1 - t)) ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [ht.2])⟩
    rw [P.copulaOf_plMeasure hu hv, Real.log_exp, Real.log_exp]
    have hsum : -(-s * t) + -(-s * (1 - t)) = s := by ring
    have hrat : -(-s * t) / s = t := by field_simp [hs.ne']
    rw [hsum, hrat]
  -- Evaluate 4 * ∫ C d(acMeasure i) = (acMeasure i univ).toReal
  have hac_eq : ∀ i : Fin (n + 1),
      4 * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2) ∂(P.acMeasure i) =
        P.acMeasure i univ := by
    intro i
    unfold acMeasure
    dsimp only
    have hmdens : Measurable (fun st : ℝ × ℝ =>
        if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
        then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-st.1 * P.segVal i st.2)) else 0) := by
      refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst |>.inter (measurableSet_Ioo.preimage measurable_snd)) ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp
        ((measurable_const.mul measurable_fst).mul (Real.continuous_exp.measurable.comp
          (measurable_fst.neg.mul (measurable_const.add (measurable_const.mul (measurable_snd.sub measurable_const))))))
    have hmC : Measurable (fun st : ℝ × ℝ => ENNReal.ofReal (copulaOf P.plMeasure (phiMap st).1 (phiMap st).2)) :=
      (ENNReal.measurable_ofReal.comp (copulaOf_measurable hlaw)).comp phiMap_measurable
    rw [lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2))
          (ENNReal.measurable_ofReal.comp (copulaOf_measurable hlaw)) phiMap_measurable,
        Measure.map_apply phiMap_measurable MeasurableSet.univ, preimage_univ,
        lintegral_withDensity_eq_lintegral_mul _ hmdens hmC,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hfin : ∀ st : ℝ × ℝ,
        (if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
         then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-st.1 * P.segVal i st.2)) else 0) *
        ENNReal.ofReal (copulaOf P.plMeasure (phiMap st).1 (phiMap st).2) =
        if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
        then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-(2 * P.segVal i st.2) * st.1)) else 0 := by
      intro st
      split_ifs with h
      · have ht01 : st.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (P.x_mem_Icc i.castSucc).1 h.2.1, lt_of_lt_of_le h.2.2 (P.x_mem_Icc i.succ).2⟩
        rw [show copulaOf P.plMeasure (phiMap st).1 (phiMap st).2 = Real.exp (-st.1 * P.plEval st.2) from hC_phi st.1 st.2 h.1 ht01,
            P.plEval_eq_segVal i (Ioo_subset_Icc_self h.2),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (P.endOne_ge_zero i) (P.intercept_ge_zero i)) (mem_Ioi.mp h.1).le) (Real.exp_pos _).le)]
        congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · simp
    change 4 * ∫⁻ st : ℝ × ℝ,
        (if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
         then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-st.1 * P.segVal i st.2)) else 0) *
        ENNReal.ofReal (copulaOf P.plMeasure (phiMap st).1 (phiMap st).2) ∂(volume.prod volume) = _
    simp_rw [hfin]
    have hmeas1 : Measurable (fun st : ℝ × ℝ =>
        if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
        then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-(2 * P.segVal i st.2) * st.1)) else 0) := by
      refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst |>.inter (measurableSet_Ioo.preimage measurable_snd)) ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp
        ((measurable_const.mul measurable_fst).mul (Real.continuous_exp.measurable.comp
          (((measurable_const.mul (measurable_const.add (measurable_const.mul (measurable_snd.sub measurable_const)))).neg).mul measurable_fst)))
    have hmeas2 : Measurable (fun st : ℝ × ℝ =>
        if st.1 ∈ Ioi (0 : ℝ) ∧ st.2 ∈ Ioo (P.x i.castSucc) (P.x i.succ)
        then ENNReal.ofReal (P.endOne i * P.intercept i * st.1 * Real.exp (-st.1 * P.segVal i st.2)) else 0) := by
      refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst |>.inter (measurableSet_Ioo.preimage measurable_snd)) ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp
        ((measurable_const.mul measurable_fst).mul (Real.continuous_exp.measurable.comp
          (measurable_fst.neg.mul (measurable_const.add (measurable_const.mul (measurable_snd.sub measurable_const))))))
    rw [lintegral_prod_symm _ hmeas1.aemeasurable, lintegral_prod_symm _ hmeas2.aemeasurable,
        ← lintegral_const_mul _ (hmeas1.lintegral_prod_left')]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (P.x i.castSucc) (P.x i.succ)
    · have hB := P.segVal_pos_of_mem_Icc i (Ioo_subset_Icc_self ht)
      have hsub1 : ∀ (c : ℝ), 0 < c → ∫⁻ s : ℝ,
          (if s ∈ Ioi (0 : ℝ) ∧ t ∈ Ioo (P.x i.castSucc) (P.x i.succ)
           then ENNReal.ofReal (P.endOne i * P.intercept i * s * Real.exp (-c * s)) else 0) =
          ENNReal.ofReal (P.endOne i * P.intercept i * c⁻¹ ^ 2) := fun c hc => by
        have heq : (fun s : ℝ => if s ∈ Ioi (0 : ℝ) ∧ t ∈ Ioo (P.x i.castSucc) (P.x i.succ)
            then ENNReal.ofReal (P.endOne i * P.intercept i * s * Real.exp (-c * s)) else 0) =
            (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (P.endOne i * P.intercept i) *
              ENNReal.ofReal (s * Real.exp (-c * s))) := by
          ext s; by_cases hs : s ∈ Ioi (0 : ℝ)
          · simp only [hs, ht, and_self, ite_true, indicator_of_mem hs,
              ← ENNReal.ofReal_mul (mul_nonneg (P.endOne_ge_zero i) (P.intercept_ge_zero i))]
            congr 1; ring
          · simp [hs]
        rw [heq, lintegral_indicator measurableSet_Ioi]
        have hmeas_e : Measurable (fun s : ℝ => ENNReal.ofReal (s * Real.exp (-(c) * s))) :=
          ENNReal.measurable_ofReal.comp
            (measurable_id.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
        rw [lintegral_const_mul _ hmeas_e,
            lintegral_mul_exp_neg_Ioi_tail hc le_rfl,
            ← ENNReal.ofReal_mul (mul_nonneg (P.endOne_ge_zero i) (P.intercept_ge_zero i))]
        simp
      have hl := hsub1 (2 * P.segVal i t) (by linarith)
      have hr : ∫⁻ s : ℝ,
          (if s ∈ Ioi (0 : ℝ) ∧ t ∈ Ioo (P.x i.castSucc) (P.x i.succ)
           then ENNReal.ofReal (P.endOne i * P.intercept i * s * Real.exp (-s * P.segVal i t)) else 0) =
          ENNReal.ofReal (P.endOne i * P.intercept i * (P.segVal i t)⁻¹ ^ 2) := by
        rw [← hsub1 (P.segVal i t) hB]
        refine lintegral_congr fun s => ?_
        rw [show -s * P.segVal i t = -P.segVal i t * s by ring]
      rw [hl, hr, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1; field_simp [hB.ne']; ring
    · simp [ht]
  -- Evaluate 4 * ∫ C d(singMeasure j) = (singMeasure j univ).toReal + c_j
  have hsing_eq : ∀ j : Fin n,
      4 * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2) ∂(P.singMeasure j) =
        P.singMeasure j univ + ENNReal.ofReal
          (P.x ⟨j.val + 1, by omega⟩ * (1 - P.x ⟨j.val + 1, by omega⟩) / P.y ⟨j.val + 1, by omega⟩ *
            (P.slope ⟨j.val + 1, by omega⟩ - P.slope ⟨j.val, by omega⟩)) := by
    intro j
    set x := P.x ⟨j.val + 1, by omega⟩
    set y := P.y ⟨j.val + 1, by omega⟩
    set c := x * (1 - x) / y * (P.slope ⟨j.val + 1, by omega⟩ - P.slope ⟨j.val, by omega⟩)
    have hx01 : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨by rw [← P.hx0]; exact P.hx_mono (by change 0 < j.val + 1; omega),
       by rw [← P.hx_last]; exact P.hx_mono (by change j.val + 1 < n + 1; omega)⟩
    have hy_pos : 0 < y := P.y_pos ⟨j.val + 1, by omega⟩
    have hc_nn : 0 ≤ c := mul_nonneg (div_nonneg (mul_nonneg hx01.1.le (sub_nonneg.mpr hx01.2.le)) hy_pos.le)
      (sub_nonneg.mpr (P.hslope_mono j))
    have hmp : Measurable (fun s : ℝ => phiMap (s, x)) :=
      phiMap_measurable.comp (measurable_id.prodMk measurable_const)
    unfold singMeasure
    dsimp only
    have hmdens : Measurable (fun s : ℝ =>
        if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_const.mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))))
        measurable_const
    have hmC : Measurable (fun s : ℝ => ENNReal.ofReal (copulaOf P.plMeasure (phiMap (s, x)).1 (phiMap (s, x)).2)) :=
      (ENNReal.measurable_ofReal.comp (copulaOf_measurable hlaw)).comp hmp
    rw [lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2))
          (ENNReal.measurable_ofReal.comp (copulaOf_measurable hlaw)) hmp,
        Measure.map_apply hmp MeasurableSet.univ, preimage_univ,
        lintegral_withDensity_eq_lintegral_mul _ hmdens hmC,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : ∫⁻ s : ℝ, (if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0) *
        ENNReal.ofReal (copulaOf P.plMeasure (phiMap (s, x)).1 (phiMap (s, x)).2) =
        ENNReal.ofReal (c / 2) := by
      have heq : (fun s : ℝ => (if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0) *
          ENNReal.ofReal (copulaOf P.plMeasure (phiMap (s, x)).1 (phiMap (s, x)).2)) =
          (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (c / 2) * ENNReal.ofReal ((2 * y) * Real.exp (-(2 * y) * s))) := by
        ext s; by_cases hs : 0 < s
        · simp only [hs, ite_true, indicator_of_mem (mem_Ioi.mpr hs), phiMap]
          rw [hC_phi s x hs hx01, P.plEval_x ⟨j.val + 1, by omega⟩,
              ← ENNReal.ofReal_mul (mul_nonneg hc_nn (mul_nonneg hy_pos.le (Real.exp_pos _).le)),
              ← ENNReal.ofReal_mul (div_nonneg hc_nn (by norm_num))]
          refine congrArg ENNReal.ofReal ?_
          change c * (y * Real.exp (-y * s)) * Real.exp (-s * y) = c / 2 * (2 * y * Real.exp (-(2 * y) * s))
          rw [show c * (y * Real.exp (-y * s)) * Real.exp (-s * y) = c * y * (Real.exp (-y * s) * Real.exp (-s * y)) by ring,
              ← Real.exp_add, show -y * s + -s * y = -(2 * y) * s by ring]
          ring
        · simp [hs]
      rw [heq, lintegral_indicator measurableSet_Ioi]
      have hmeas_e : Measurable (fun s : ℝ => ENNReal.ofReal (2 * y * Real.exp (-(2 * y) * s))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      rw [lintegral_const_mul _ hmeas_e,
          lintegral_exp_neg_Ioi_tail (by linarith : 0 < 2 * y)]
      simp
    have h2 : ∫⁻ s : ℝ, (if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0) =
        ENNReal.ofReal c := by
      have heq : (fun s : ℝ => if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0) =
          (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal c * ENNReal.ofReal (y * Real.exp (-y * s))) := by
        ext s; by_cases hs : 0 < s
        · simp only [hs, ite_true, indicator_of_mem (mem_Ioi.mpr hs), ← ENNReal.ofReal_mul hc_nn]
        · simp [hs]
      rw [heq, lintegral_indicator measurableSet_Ioi]
      have hmeas_e : Measurable (fun s : ℝ => ENNReal.ofReal (y * Real.exp (-y * s))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      rw [lintegral_const_mul _ hmeas_e,
          lintegral_exp_neg_Ioi_tail hy_pos]
      simp
    change 4 * ∫⁻ s : ℝ, (if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0) *
        ENNReal.ofReal (copulaOf P.plMeasure (phiMap (s, x)).1 (phiMap (s, x)).2) =
        (∫⁻ s : ℝ, if 0 < s then ENNReal.ofReal (c * (y * Real.exp (-y * s))) else 0) + ENNReal.ofReal c
    rw [h1, h2, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_add hc_nn hc_nn]
    congr 1; ring
  have htot_l : 4 * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2) ∂P.plMeasure =
      1 + ENNReal.ofReal P.plTau := by
    have huniv : P.plMeasure univ = 1 := measure_univ
    calc 4 * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2) ∂P.plMeasure
        = (∑ i : Fin (n + 1), 4 * ∫⁻ p, ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2) ∂(P.acMeasure i)) +
          (∑ j : Fin n, 4 * ∫⁻ p, ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2) ∂(P.singMeasure j)) := by
            unfold plMeasure
            rw [lintegral_add_measure, lintegral_finsetSum_measure, lintegral_finsetSum_measure,
                mul_add, Finset.mul_sum, Finset.mul_sum]
      _ = (∑ i : Fin (n + 1), P.acMeasure i univ) +
          (∑ j : Fin n, (P.singMeasure j univ + ENNReal.ofReal
            (P.x ⟨j.val + 1, by omega⟩ * (1 - P.x ⟨j.val + 1, by omega⟩) / P.y ⟨j.val + 1, by omega⟩ *
              (P.slope ⟨j.val + 1, by omega⟩ - P.slope ⟨j.val, by omega⟩)))) := by
            simp_rw [hac_eq, hsing_eq]
      _ = P.plMeasure univ + ENNReal.ofReal P.plTau := by
            rw [Finset.sum_add_distrib, ← add_assoc]
            congr 1
            · unfold plMeasure; rw [Measure.add_apply, Measure.finsetSum_apply, Measure.finsetSum_apply]
            · unfold plTau
              exact (ENNReal.ofReal_sum_of_nonneg fun j _ =>
                mul_nonneg (div_nonneg (mul_nonneg (P.x_mem_Icc _).1 (sub_nonneg.mpr (P.x_mem_Icc _).2))
                  (P.y_pos _).le) (sub_nonneg.mpr (P.hslope_mono j))).symm
      _ = 1 + ENNReal.ofReal P.plTau := by rw [huniv]
  unfold tauOf
  have hint_eq : ∫ p : ℝ × ℝ, copulaOf P.plMeasure p.1 p.2 ∂P.plMeasure =
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (copulaOf P.plMeasure p.1 p.2) ∂P.plMeasure).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => copulaOf_nonneg _ p.1 p.2)
      (copulaOf_continuous hlaw).aestronglyMeasurable
  rw [hint_eq]
  have htr := congrArg ENNReal.toReal htot_l
  rw [ENNReal.toReal_mul, show (4 : ℝ≥0∞).toReal = 4 by norm_num,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal P.plTau_nonneg] at htr
  linarith

end PLPickands

end EVC0A97

