import CopulaBasic
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace EVC0A97

/-- A copula law is max-stable if `C(u^r, v^r) = C(u, v)^r` for all `u, v ∈ [0, 1]` and `r > 0`. -/
def IsMaxStable (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ u v r : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → 0 < r →
    copulaOf μ (u ^ r) (v ^ r) = (copulaOf μ u v) ^ r

/-- Strict positivity of a max-stable copula on `(0, 1]^2`. -/
lemma copulaOf_pos_of_maxStable {μ : Measure (ℝ × ℝ)}
    (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    0 < copulaOf μ u v := by
  by_contra hle
  push Not at hle
  have hzero : copulaOf μ u v = 0 := le_antisymm hle (copulaOf_nonneg μ u v)
  have hseq : ∀ n : ℕ, copulaOf μ (u ^ ((1 : ℝ) / (n + 1))) (v ^ ((1 : ℝ) / (n + 1))) = 0 := by
    intro n
    have hr : (0 : ℝ) < 1 / (n + 1) := by positivity
    rw [hmax u v (1 / (n + 1)) (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hv) hr, hzero, Real.zero_rpow hr.ne']
  have ht_r : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_u : Tendsto (fun n : ℕ => u ^ ((1 : ℝ) / (n + 1))) atTop (𝓝 1) := by
    have hcu : ContinuousAt (fun x : ℝ => u ^ x) 0 := Real.continuousAt_const_rpow hu.1.ne'
    have := hcu.tendsto.comp ht_r
    simpa only [Function.comp_def, Real.rpow_zero] using this
  have ht_v : Tendsto (fun n : ℕ => v ^ ((1 : ℝ) / (n + 1))) atTop (𝓝 1) := by
    have hcv : ContinuousAt (fun x : ℝ => v ^ x) 0 := Real.continuousAt_const_rpow hv.1.ne'
    have := hcv.tendsto.comp ht_r
    simpa only [Function.comp_def, Real.rpow_zero] using this
  have ht_c : Tendsto (fun n : ℕ => copulaOf μ (u ^ ((1 : ℝ) / (n + 1))) (v ^ ((1 : ℝ) / (n + 1))))
      atTop (𝓝 (copulaOf μ 1 1)) := by
    have hcont : Tendsto (Function.uncurry (copulaOf μ)) (𝓝 ((1 : ℝ), (1 : ℝ))) (𝓝 (copulaOf μ 1 1)) :=
      (copulaOf_continuous hμ).continuousAt (x := (1, 1))
    have hprod : Tendsto (fun n : ℕ => (u ^ ((1 : ℝ) / (n + 1)), v ^ ((1 : ℝ) / (n + 1))))
        atTop (𝓝 ((1 : ℝ), (1 : ℝ))) := by
      rw [nhds_prod_eq]; exact ht_u.prodMk ht_v
    exact (hcont.comp hprod).congr fun _ => rfl
  have ht_0 : Tendsto (fun n : ℕ => copulaOf μ (u ^ ((1 : ℝ) / (n + 1))) (v ^ ((1 : ℝ) / (n + 1))))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hseq n).symm
  have h11 : copulaOf μ 1 1 = 0 := tendsto_nhds_unique ht_c ht_0
  have : copulaOf μ 1 1 = 1 := copulaOf_one_right hμ ⟨zero_le_one, le_rfl⟩
  linarith

/-- The homogeneous tail-dependence function `homA μ p q = -log C(e^{-p}, e^{-q})`. -/
noncomputable def homA (μ : Measure (ℝ × ℝ)) (p q : ℝ) : ℝ :=
  -Real.log (copulaOf μ (Real.exp (-p)) (Real.exp (-q)))

/-- The Pickands dependence function `A(t) = homA μ t (1 - t)`. -/
noncomputable def pickandsOf (μ : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  homA μ t (1 - t)

lemma exp_neg_mem_Ioc {p : ℝ} (hp : 0 ≤ p) : Real.exp (-p) ∈ Ioc (0 : ℝ) 1 :=
  ⟨Real.exp_pos (-p), Real.exp_le_one_iff.mpr (by linarith)⟩

lemma homA_pos_homog {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    homA μ (r * p) (r * q) = r * homA μ p q := by
  unfold homA
  have h1 : Real.exp (-(r * p)) = (Real.exp (-p)) ^ r := by
    rw [← Real.exp_mul]; congr 1; ring
  have h2 : Real.exp (-(r * q)) = (Real.exp (-q)) ^ r := by
    rw [← Real.exp_mul]; congr 1; ring
  have hpos := copulaOf_pos_of_maxStable hμ hmax (exp_neg_mem_Ioc hp) (exp_neg_mem_Ioc hq)
  rw [h1, h2, hmax _ _ r (Ioc_subset_Icc_self (exp_neg_mem_Ioc hp))
      (Ioc_subset_Icc_self (exp_neg_mem_Ioc hq)) hr, Real.log_rpow hpos]
  ring

lemma homA_zero_zero {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) : homA μ 0 0 = 0 := by
  unfold homA
  simp [copulaOf_one_right hμ ⟨zero_le_one, le_rfl⟩]

lemma homA_zero_left {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) {q : ℝ} (hq : 0 ≤ q) :
    homA μ 0 q = q := by
  unfold homA
  simp [copulaOf_one_left hμ (Ioc_subset_Icc_self (exp_neg_mem_Ioc hq))]

lemma homA_zero_right {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) {p : ℝ} (hp : 0 ≤ p) :
    homA μ p 0 = p := by
  unfold homA
  simp [copulaOf_one_right hμ (Ioc_subset_Icc_self (exp_neg_mem_Ioc hp))]

lemma copulaOf_exp_neg_eq {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    copulaOf μ (Real.exp (-p)) (Real.exp (-q)) = Real.exp (-homA μ p q) := by
  unfold homA
  rw [neg_neg, Real.exp_log (copulaOf_pos_of_maxStable hμ hmax (exp_neg_mem_Ioc hp) (exp_neg_mem_Ioc hq))]

lemma homA_eq_mul_pickands {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p + q) :
    homA μ p q = (p + q) * pickandsOf μ (p / (p + q)) := by
  unfold pickandsOf
  have h1 : 0 ≤ p / (p + q) := div_nonneg hp hs.le
  have h2 : 0 ≤ 1 - p / (p + q) := by
    rw [sub_nonneg, div_le_one hs]; linarith
  have := homA_pos_homog hμ hmax h1 h2 hs
  have hp_eq : (p + q) * (p / (p + q)) = p := by field_simp [hs.ne']
  have hq_eq : (p + q) * (1 - p / (p + q)) = q := by field_simp [hs.ne']; ring
  rwa [hp_eq, hq_eq] at this

lemma copulaOf_eq_exp_pickands {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    copulaOf μ u v =
      Real.exp (-((-Real.log u) + (-Real.log v)) *
        pickandsOf μ ((-Real.log u) / ((-Real.log u) + (-Real.log v)))) := by
  have hp : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hq : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv.1 hv.2)
  have h1 : u = Real.exp (-(-Real.log u)) := by rw [neg_neg, Real.exp_log hu.1]
  have h2 : v = Real.exp (-(-Real.log v)) := by rw [neg_neg, Real.exp_log hv.1]
  conv_lhs => rw [h1, h2]
  rw [copulaOf_exp_neg_eq hμ hmax hp.le hq.le, homA_eq_mul_pickands hμ hmax hp.le hq.le (by linarith)]
  congr 1; ring

lemma pickandsOf_zero {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) : pickandsOf μ 0 = 1 := by
  unfold pickandsOf; simpa using homA_zero_left hμ (show (0 : ℝ) ≤ 1 by norm_num)

lemma pickandsOf_one {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) : pickandsOf μ 1 = 1 := by
  unfold pickandsOf; simpa using homA_zero_right hμ (show (0 : ℝ) ≤ 1 by norm_num)

lemma pickandsOf_continuousOn {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ) :
    ContinuousOn (pickandsOf μ) (Icc (0 : ℝ) 1) := by
  unfold pickandsOf homA
  refine ContinuousOn.neg (ContinuousOn.log ?_ ?_)
  · exact (copulaOf_continuous hμ).comp_continuousOn
      ((Real.continuous_exp.comp continuous_neg).prodMk
        (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.sub continuous_id)))).continuousOn
  · intro t ht
    exact (copulaOf_pos_of_maxStable hμ hmax (exp_neg_mem_Ioc ht.1) (exp_neg_mem_Ioc (sub_nonneg.mpr ht.2))).ne'

lemma max_le_pickandsOf {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : max t (1 - t) ≤ pickandsOf μ t := by
  unfold pickandsOf homA
  have hpos := copulaOf_pos_of_maxStable hμ hmax (exp_neg_mem_Ioc ht.1) (exp_neg_mem_Ioc (sub_nonneg.mpr ht.2))
  have hle1 : copulaOf μ (Real.exp (-t)) (Real.exp (-(1 - t))) ≤ Real.exp (-t) :=
    copulaOf_le_fst hμ (Ioc_subset_Icc_self (exp_neg_mem_Ioc ht.1)) _
  have hle2 : copulaOf μ (Real.exp (-t)) (Real.exp (-(1 - t))) ≤ Real.exp (-(1 - t)) :=
    copulaOf_le_snd hμ _ (Ioc_subset_Icc_self (exp_neg_mem_Ioc (sub_nonneg.mpr ht.2)))
  apply max_le
  · have := Real.log_le_log hpos hle1; rw [Real.log_exp] at this; linarith
  · have := Real.log_le_log hpos hle2; rw [Real.log_exp] at this; linarith

/-- Submodularity of `homA` derived directly from 2-increasingness of the copula as `ε → 0+`. -/
lemma homA_submodular {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {p₁ p₂ q₁ q₂ : ℝ} (hp1 : 0 ≤ p₁) (hq1 : 0 ≤ q₁) (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    homA μ p₂ q₂ + homA μ p₁ q₁ ≤ homA μ p₁ q₂ + homA μ p₂ q₁ := by
  have := hμ.1
  have hp2 : 0 ≤ p₂ := hp1.trans hp
  have hq2 : 0 ≤ q₂ := hq1.trans hq
  set a := homA μ p₁ q₁
  set b := homA μ p₁ q₂
  set c := homA μ p₂ q₁
  set d := homA μ p₂ q₂
  have hdiff : ∀ ε : ℝ, 0 < ε →
      0 ≤ (Real.exp (-ε * a) - 1) / ε - (Real.exp (-ε * b) - 1) / ε -
          (Real.exp (-ε * c) - 1) / ε + (Real.exp (-ε * d) - 1) / ε := by
    intro ε hε
    have hu : Real.exp (-(ε * p₂)) ≤ Real.exp (-(ε * p₁)) := Real.exp_le_exp.mpr (by nlinarith)
    have hv : Real.exp (-(ε * q₂)) ≤ Real.exp (-(ε * q₁)) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 := copulaOf_two_inc (μ := μ) hu hv
    rw [copulaOf_exp_neg_eq hμ hmax (mul_nonneg hε.le hp1) (mul_nonneg hε.le hq1),
        copulaOf_exp_neg_eq hμ hmax (mul_nonneg hε.le hp1) (mul_nonneg hε.le hq2),
        copulaOf_exp_neg_eq hμ hmax (mul_nonneg hε.le hp2) (mul_nonneg hε.le hq1),
        copulaOf_exp_neg_eq hμ hmax (mul_nonneg hε.le hp2) (mul_nonneg hε.le hq2),
        homA_pos_homog hμ hmax hp1 hq1 hε,
        homA_pos_homog hμ hmax hp1 hq2 hε,
        homA_pos_homog hμ hmax hp2 hq1 hε,
        homA_pos_homog hμ hmax hp2 hq2 hε] at h2
    have h2' : 0 ≤ (Real.exp (-ε * a) - Real.exp (-ε * b) - Real.exp (-ε * c) + Real.exp (-ε * d)) / ε :=
      div_nonneg (by simpa only [neg_mul] using h2) hε.le
    have : (Real.exp (-ε * a) - 1) / ε - (Real.exp (-ε * b) - 1) / ε -
        (Real.exp (-ε * c) - 1) / ε + (Real.exp (-ε * d) - 1) / ε =
        (Real.exp (-ε * a) - Real.exp (-ε * b) - Real.exp (-ε * c) + Real.exp (-ε * d)) / ε := by
      field_simp [hε.ne']; ring
    rwa [this]
  have hlim_exp : ∀ z : ℝ, Tendsto (fun n : ℕ => (Real.exp (-((1 : ℝ) / (n + 1)) * z) - 1) / ((1 : ℝ) / (n + 1)))
      atTop (𝓝 (-z)) := by
    intro z
    have hd : HasDerivAt (fun x : ℝ => Real.exp (-x * z)) (-z) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => -x * z) (-z) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const z
      simpa using h1.exp
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd)
    have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity)
    simpa [Function.comp_def, slope_def_field, div_eq_mul_inv, mul_comm] using hs.comp hseq
  have hlim : Tendsto (fun n : ℕ =>
      (Real.exp (-((1 : ℝ) / (n + 1)) * a) - 1) / ((1 : ℝ) / (n + 1)) -
      (Real.exp (-((1 : ℝ) / (n + 1)) * b) - 1) / ((1 : ℝ) / (n + 1)) -
      (Real.exp (-((1 : ℝ) / (n + 1)) * c) - 1) / ((1 : ℝ) / (n + 1)) +
      (Real.exp (-((1 : ℝ) / (n + 1)) * d) - 1) / ((1 : ℝ) / (n + 1)))
      atTop (𝓝 (-a - (-b) - (-c) + (-d))) :=
    (((hlim_exp a).sub (hlim_exp b)).sub (hlim_exp c)).add (hlim_exp d)
  have hge : 0 ≤ -a - (-b) - (-c) + (-d) :=
    ge_of_tendsto hlim (Eventually.of_forall fun n => hdiff (1 / (n + 1)) (by positivity))
  linarith

lemma pickandsOf_le_one {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pickandsOf μ t ≤ 1 := by
  have hsub := homA_submodular hμ hmax (p₁ := 0) (p₂ := t) (q₁ := 0) (q₂ := 1 - t)
    le_rfl le_rfl ht.1 (sub_nonneg.mpr ht.2)
  rw [homA_zero_zero hμ, homA_zero_left hμ (sub_nonneg.mpr ht.2), homA_zero_right hμ ht.1] at hsub
  unfold pickandsOf; linarith

lemma prod_le_copulaOf_of_maxStable {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    u * v ≤ copulaOf μ u v := by
  by_cases hu0 : u = 0
  · subst hu0; simp [copulaOf_eq_zero_of_fst_le hμ le_rfl]
  by_cases hv0 : v = 0
  · subst hv0; simp [copulaOf_eq_zero_of_snd_le hμ _ le_rfl]
  by_cases hu1 : u = 1
  · subst hu1; simp [copulaOf_one_left hμ hv]
  by_cases hv1 : v = 1
  · subst hv1; simp [copulaOf_one_right hμ hu]
  have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), lt_of_le_of_ne hv.2 hv1⟩
  rw [copulaOf_eq_exp_pickands hμ hmax hu' hv']
  have hp : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu'.1 hu'.2)
  have hq : 0 < -Real.log v := neg_pos.mpr (Real.log_neg hv'.1 hv'.2)
  have ht : (-Real.log u) / ((-Real.log u) + (-Real.log v)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hA := pickandsOf_le_one hμ hmax ht
  calc u * v
      = Real.exp (Real.log u + Real.log v) := by rw [Real.exp_add, Real.exp_log hu'.1, Real.exp_log hv'.1]
    _ = Real.exp (-((-Real.log u) + (-Real.log v)) * 1) := by congr 1; ring
    _ ≤ Real.exp (-((-Real.log u) + (-Real.log v)) * pickandsOf μ ((-Real.log u) / ((-Real.log u) + (-Real.log v)))) :=
        Real.exp_le_exp.mpr (by nlinarith)

/-- Convexity of the extracted Pickands dependence function via the geometric-ratio submodularity argument. -/
theorem pickandsOf_convexOn {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (pickandsOf μ) := by
  let f : ℝ → ℝ := fun s => homA μ s 1
  have hf_sub : ∀ s r : ℝ, 0 < s → 1 < r →
      f s ≤ r / (1 + r) * f (s / r) + 1 / (1 + r) * f (r * s) := by
    intro s r hs hr
    have hsm := homA_submodular hμ hmax (p₁ := s) (p₂ := r * s) (q₁ := 1) (q₂ := r)
      hs.le zero_le_one (by nlinarith) hr.le
    have h1 : homA μ (r * s) r = r * f s := by
      dsimp [f]
      simpa only [mul_one] using homA_pos_homog hμ hmax hs.le zero_le_one (by linarith : 0 < r)
    have h2 : homA μ s r = r * f (s / r) := by
      dsimp [f]
      have := homA_pos_homog hμ hmax (div_nonneg hs.le (by linarith : 0 < r).le) zero_le_one (by linarith : 0 < r)
      have hrs : r * (s / r) = s := by field_simp [(by linarith : r ≠ 0)]
      simpa only [hrs, mul_one] using this
    rw [h1, h2] at hsm
    have hpos : 0 < 1 + r := by linarith
    have : (1 + r) * f s ≤ r * f (s / r) + f (r * s) := by dsimp [f]; linarith
    have hdiv := div_le_div_of_nonneg_right this hpos.le
    calc f s = (1 + r) * f s / (1 + r) := by field_simp [hpos.ne']
      _ ≤ (r * f (s / r) + f (r * s)) / (1 + r) := hdiv
      _ = r / (1 + r) * f (s / r) + 1 / (1 + r) * f (r * s) := by field_simp [hpos.ne']
  have hf_eq : ∀ s : ℝ, 0 ≤ s → f s = (1 + s) * pickandsOf μ (s / (1 + s)) := by
    intro s hs
    dsimp [f]
    simpa only [add_comm s 1] using homA_eq_mul_pickands hμ hmax hs zero_le_one (by linarith)
  have hf_cont : ContinuousOn f (Ici (0 : ℝ)) := by
    have heq : EqOn f (fun s => (1 + s) * pickandsOf μ (s / (1 + s))) (Ici 0) :=
      fun s hs => hf_eq s hs
    refine ContinuousOn.congr ?_ heq
    refine (continuous_const.add continuous_id).continuousOn.mul ?_
    refine (pickandsOf_continuousOn hμ hmax).comp ?_ ?_
    · exact ContinuousOn.div continuous_id.continuousOn (continuous_const.add continuous_id).continuousOn
        fun s hs => by linarith [mem_Ici.mp hs]
    · intro s hs; exact ⟨div_nonneg hs (by linarith [mem_Ici.mp hs]), (div_le_one (by linarith [mem_Ici.mp hs])).mpr (by linarith)⟩
  -- Prove convexity on (0, 1) using rightmost maximizer of h(s) = f(s) - chord(s)
  have hconv_Ioo : ∀ a b t : ℝ, 0 < a → a < b → b < 1 → t ∈ Icc a b →
      pickandsOf μ t ≤ (b - t) / (b - a) * pickandsOf μ a + (t - a) / (b - a) * pickandsOf μ b := by
    intro a b t ha hab hb ht
    set sa := a / (1 - a)
    set sb := b / (1 - b)
    have hsa_pos : 0 < sa := div_pos ha (by linarith)
    have hsab : sa < sb := by
      dsimp [sa, sb]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    set α := (f sb - f sa) / (sb - sa)
    set β := f sa - α * sa
    let h : ℝ → ℝ := fun s => f s - (α * s + β)
    have hh_a : h sa = 0 := by dsimp [h, β]; ring
    have hh_b : h sb = 0 := by
      dsimp [h, β, α]; field_simp [(sub_pos.mpr hsab).ne']; ring
    have hh_cont : ContinuousOn h (Icc sa sb) :=
      (hf_cont.mono fun s hs => le_trans hsa_pos.le hs.1).sub
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    have hcomp : IsCompact (Icc sa sb) := isCompact_Icc
    obtain ⟨sm, hsm_mem, hsm_max⟩ := hcomp.exists_isMaxOn (nonempty_Icc.mpr hsab.le) hh_cont
    have hh_le_zero : ∀ s ∈ Icc sa sb, h s ≤ 0 := by
      by_contra hnot; push Not at hnot
      obtain ⟨s1, hs1_mem, hs1_pos⟩ := hnot
      have hM_pos : 0 < h sm := lt_of_lt_of_le hs1_pos (hsm_max hs1_mem)
      let S := {s ∈ Icc sa sb | h s = h sm}
      have hS_ne : S.Nonempty := ⟨sm, hsm_mem, rfl⟩
      have hS_closed : IsClosed S :=
        hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hS_bdd : BddAbove S := ⟨sb, fun _ hs => hs.1.2⟩
      set s0 := sSup S
      have hs0_mem : s0 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hs0_gt : sa < s0 := by
        refine lt_of_le_of_ne hs0_mem.1.1 fun heq => ?_
        have : h sa = h sm := heq ▸ hs0_mem.2
        linarith
      have hs0_lt : s0 < sb := by
        refine lt_of_le_of_ne hs0_mem.1.2 fun heq => ?_
        have : h sb = h sm := heq ▸ hs0_mem.2
        linarith
      have hs0_pos : 0 < s0 := lt_trans hsa_pos hs0_gt
      set r := min ((s0 / sa + 1) / 2) ((sb / s0 + 1) / 2)
      have hr_gt : 1 < r := by
        apply lt_min
        · have : 1 < s0 / sa := (one_lt_div hsa_pos).mpr hs0_gt; linarith
        · have : 1 < sb / s0 := (one_lt_div hs0_pos).mpr hs0_lt; linarith
      have hr_pos : 0 < r := by linarith
      have hlo_mem : s0 / r ∈ Icc sa sb := by
        refine ⟨?_, ?_⟩
        · have hr_le : r ≤ s0 / sa := le_trans (min_le_left _ _) (by
            have : 1 < s0 / sa := (one_lt_div hsa_pos).mpr hs0_gt; linarith)
          rw [le_div_iff₀ hr_pos]; exact (le_div_iff₀ hsa_pos).mp hr_le |> fun h => by linarith
        · exact le_trans (div_le_self hs0_pos.le hr_gt.le) hs0_lt.le
      have hhi_mem : r * s0 ∈ Icc sa sb := by
        refine ⟨le_trans hs0_gt.le (le_mul_of_one_le_left hs0_pos.le hr_gt.le), ?_⟩
        have hr_le : r ≤ sb / s0 := le_trans (min_le_right _ _) (by
          have : 1 < sb / s0 := (one_lt_div hs0_pos).mpr hs0_lt; linarith)
        exact (le_div_iff₀ hs0_pos).mp hr_le
      have hconv_s0 := hf_sub s0 r hs0_pos hr_gt
      have haff : α * s0 + β =
          r / (1 + r) * (α * (s0 / r) + β) + 1 / (1 + r) * (α * (r * s0) + β) := by
        have hpos1 : (1 : ℝ) + r ≠ 0 := by linarith
        field_simp [hpos1, hr_pos.ne']; ring
      have hh_ineq : h s0 ≤ r / (1 + r) * h (s0 / r) + 1 / (1 + r) * h (r * s0) := by
        dsimp [h]; linarith
      have h1 : h (s0 / r) ≤ h s0 := by rw [hs0_mem.2]; exact hsm_max hlo_mem
      have h2 : h (r * s0) ≤ h s0 := by rw [hs0_mem.2]; exact hsm_max hhi_mem
      have hpos1 : 0 < 1 + r := by linarith
      have hsum_w : r / (1 + r) + 1 / (1 + r) = 1 := by field_simp [hpos1.ne']; ring
      have hhi_eq : h (r * s0) = h s0 := by
        by_contra hne
        have hlt : h (r * s0) < h s0 := lt_of_le_of_ne h2 hne
        have : r / (1 + r) * h (s0 / r) + 1 / (1 + r) * h (r * s0) <
            r / (1 + r) * h s0 + 1 / (1 + r) * h s0 :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_lt_mul_of_pos_left hlt (by positivity))
        rw [← add_mul, hsum_w, one_mul] at this
        linarith
      have hhi_in_S : r * s0 ∈ S := ⟨hhi_mem, hhi_eq.trans hs0_mem.2⟩
      have hle_sup : r * s0 ≤ s0 := le_csSup hS_bdd hhi_in_S
      nlinarith [hs0_pos, hr_gt]
    -- Translate h(st) ≤ 0 back to pickandsOf μ t
    set st := t / (1 - t)
    have hst_mem : st ∈ Icc sa sb := by
      refine ⟨?_, ?_⟩
      · dsimp [sa, st]; rw [div_le_div_iff₀ (by linarith) (by linarith [ht.2])]; nlinarith [ht.1]
      · dsimp [st, sb]; rw [div_le_div_iff₀ (by linarith [ht.2]) (by linarith)]; nlinarith [ht.2]
    have hh_st : f st ≤ α * st + β := sub_nonpos.mp (hh_le_zero st hst_mem)
    have hA_eq : ∀ u : ℝ, 0 < u → u < 1 → f (u / (1 - u)) = (1 / (1 - u)) * pickandsOf μ u := by
      intro u hu0 hu1
      have := hf_eq (u / (1 - u)) (div_nonneg hu0.le (by linarith))
      have h1u : 1 + u / (1 - u) = 1 / (1 - u) := by field_simp [(sub_pos.mpr hu1).ne']; ring
      have hrat : (u / (1 - u)) / (1 + u / (1 - u)) = u := by
        rw [h1u]; field_simp [(sub_pos.mpr hu1).ne']
      rwa [hrat, h1u] at this
    rw [hA_eq t (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hb)] at hh_st
    have hlin : α * st + β =
        (1 / (1 - t)) * ((b - t) / (b - a) * pickandsOf μ a + (t - a) / (b - a) * pickandsOf μ b) := by
      have h1a : (1 - a) ≠ 0 := by linarith
      have h1b : (1 - b) ≠ 0 := by linarith
      have h1t : (1 - t) ≠ 0 := by linarith [ht.2, hb]
      have hba : (b - a) ≠ 0 := by linarith
      dsimp [α, β, sa, sb, st]
      rw [hA_eq a ha (lt_trans hab hb), hA_eq b (lt_trans ha hab) hb]
      rw [show b / (1 - b) - a / (1 - a) = (b - a) / ((1 - a) * (1 - b)) by field_simp [h1a, h1b]; ring]
      field_simp [h1a, h1b, h1t, hba]
      ring
    rw [hlin] at hh_st
    exact le_of_mul_le_mul_left hh_st (one_div_pos.mpr (by linarith [ht.2, hb] : 0 < 1 - t))
  -- Extend from Ioo 0 1 to Icc 0 1 by continuity
  refine ⟨convex_Icc 0 1, fun x hx y hy u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    have hxy1 : u * x + v * x = x := by rw [← add_mul, huv, one_mul]
    rw [hxy1]
    exact le_of_eq (by rw [← add_mul, huv, one_mul])
  have hsym : ∀ a b w : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      0 ≤ w → w ≤ 1 →
      pickandsOf μ ((1 - w) * a + w * b) ≤ (1 - w) * pickandsOf μ a + w * pickandsOf μ b := by
    intro a b w ha hb hab hw0 hw1
    let a_n : ℕ → ℝ := fun n => a + (b - a) / (2 * (n + 2))
    let b_n : ℕ → ℝ := fun n => b - (b - a) / (2 * (n + 2))
    have h0_seq : Tendsto (fun n : ℕ => (b - a) / (2 * (n + 2 : ℝ))) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 2)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
    have ht_an : Tendsto a_n atTop (𝓝 a) := by
      simpa only [add_zero, a_n] using tendsto_const_nhds.add h0_seq
    have ht_bn : Tendsto b_n atTop (𝓝 b) := by
      simpa only [sub_zero, b_n] using tendsto_const_nhds.sub h0_seq
    have hstep : ∀ n : ℕ,
        pickandsOf μ ((1 - w) * a_n n + w * b_n n) ≤
          (1 - w) * pickandsOf μ (a_n n) + w * pickandsOf μ (b_n n) := by
      intro n
      have hδ : 0 < (b - a) / (2 * (n + 2 : ℝ)) := by positivity
      have hδ2 : (b - a) / (2 * (n + 2 : ℝ)) < (b - a) / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hlt_ab : a_n n < b_n n := by dsimp [a_n, b_n]; linarith
      have ha_pos : 0 < a_n n := by dsimp [a_n]; linarith [ha.1]
      have hb_lt : b_n n < 1 := by dsimp [b_n]; linarith [hb.2]
      have hmid_mem : (1 - w) * a_n n + w * b_n n ∈ Icc (a_n n) (b_n n) := ⟨by nlinarith, by nlinarith⟩
      have hcv := hconv_Ioo (a_n n) (b_n n) ((1 - w) * a_n n + w * b_n n) ha_pos hlt_ab hb_lt hmid_mem
      have hne : b_n n - a_n n ≠ 0 := (sub_pos.mpr hlt_ab).ne'
      have h1 : (b_n n - ((1 - w) * a_n n + w * b_n n)) / (b_n n - a_n n) = 1 - w := by
        field_simp [hne]; ring
      have h2 : ((1 - w) * a_n n + w * b_n n - a_n n) / (b_n n - a_n n) = w := by
        field_simp [hne]; ring
      rwa [h1, h2] at hcv
    have hcont := pickandsOf_continuousOn hμ hmax
    have ht_la : Tendsto (fun n => pickandsOf μ (a_n n)) atTop (𝓝 (pickandsOf μ a)) :=
      (hcont.continuousWithinAt ha).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_an
          (Eventually.of_forall fun n => by
            have hδ : 0 < (b - a) / (2 * (n + 2 : ℝ)) := by positivity
            have hδ2 : (b - a) / (2 * (n + 2 : ℝ)) < (b - a) / 2 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            exact ⟨by dsimp [a_n]; linarith [ha.1], by dsimp [a_n]; linarith [hb.2]⟩))
    have ht_lb : Tendsto (fun n => pickandsOf μ (b_n n)) atTop (𝓝 (pickandsOf μ b)) :=
      (hcont.continuousWithinAt hb).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_bn
          (Eventually.of_forall fun n => by
            have hδ : 0 < (b - a) / (2 * (n + 2 : ℝ)) := by positivity
            have hδ2 : (b - a) / (2 * (n + 2 : ℝ)) < (b - a) / 2 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            exact ⟨by dsimp [b_n]; linarith [ha.1], by dsimp [b_n]; linarith [hb.2]⟩))
    have ht_lm : Tendsto (fun n => pickandsOf μ ((1 - w) * a_n n + w * b_n n)) atTop
        (𝓝 (pickandsOf μ ((1 - w) * a + w * b))) :=
      (hcont.continuousWithinAt ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_const_nhds.mul ht_an).add (tendsto_const_nhds.mul ht_bn))
          (Eventually.of_forall fun n => by
            have hδ : 0 < (b - a) / (2 * (n + 2 : ℝ)) := by positivity
            have hδ2 : (b - a) / (2 * (n + 2 : ℝ)) < (b - a) / 2 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            have ha_n : a_n n ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [a_n]; linarith [ha.1], by dsimp [a_n]; linarith [hb.2]⟩
            have hb_n : b_n n ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [b_n]; linarith [ha.1], by dsimp [b_n]; linarith [hb.2]⟩
            exact ⟨by nlinarith [ha_n.1, hb_n.1], by nlinarith [ha_n.2, hb_n.2]⟩))
    exact le_of_tendsto_of_tendsto ht_lm
      ((tendsto_const_nhds.mul ht_la).add (tendsto_const_nhds.mul ht_lb))
      (Eventually.of_forall hstep)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have := hsym x y v hx hy hlt hv (by linarith)
    simpa only [show 1 - v = u by linarith] using this
  · have := hsym y x u hy hx hgt hu (by linarith)
    simpa only [show 1 - u = v by linarith, add_comm] using this

/-- Integrability and value of the Gamma-2 integral `∫_0^∞ s * exp(-c * s) ds = c⁻¹ ^ 2` for `c > 0`. -/
lemma integrableOn_and_integral_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-c * s)) (Ioi 0) volume ∧
      ∫ s in Ioi (0 : ℝ), s * Real.exp (-c * s) = c⁻¹ ^ 2 := by
  let F : ℝ → ℝ := fun s => -(s / c + 1 / c ^ 2) * Real.exp (-c * s)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (s * Real.exp (-c * s)) s := fun s _ => by
    have h1 : HasDerivAt (fun x => -(x / c + 1 / c ^ 2)) (-(1 / c)) s := by
      have h1' := (((hasDerivAt_id s).div_const c).add_const (1 / c ^ 2)).neg
      convert h1' using 1
      ext x; simp only [Pi.neg_apply, id_eq]
    have h2 : HasDerivAt (fun x => Real.exp (-c * x)) (-c * Real.exp (-c * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-c)).exp
    convert h1.mul h2 using 1
    field_simp [hc.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcx : Tendsto (fun s : ℝ => c * s) atTop atTop :=
      tendsto_id.const_mul_atTop hc
    have h1 : Tendsto (fun s : ℝ => (-(1 / c ^ 2)) * ((c * s) * Real.exp (-(c * s)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds.mul (hlin.comp hcx))
    have h2 : Tendsto (fun s : ℝ => (-(1 / c ^ 2)) * Real.exp (-(c * s))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hcx))
    convert h1.add h2 using 1
    · ext s; dsimp [F]; field_simp [hc.ne']; ring
    · simp
  have h0 : F 0 = -(c⁻¹ ^ 2) := by simp [F]
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 :=
    (hderiv 0 (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
  have hcont : IntegrableOn (fun s => s * Real.exp (-c * s)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg hF_cont
      (fun s hs => hderiv s (mem_Ici.mpr (le_of_lt hs)))
      (fun s hs => mul_nonneg hs.le (Real.exp_pos _).le) htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s hs => hderiv s hs) hcont htend
  rw [h0] at hval
  exact ⟨hcont, by linarith⟩

/-- One-dimensional integral formula for Spearman's rho of an extreme-value copula. -/
theorem spearman_pickands_formula {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ) :
    ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, copulaOf μ x y =
      ∫ t in Ioo (0 : ℝ) 1, (1 + pickandsOf μ t)⁻¹ ^ 2 := by
  let A := pickandsOf μ
  -- Work with nonnegative lintegral for painless Tonelli + 1D substitution
  have h_nn_l : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (1 + A t)⁻¹ ^ 2 := fun _ _ => sq_nonneg _
  have h_lhs_eq : ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, copulaOf μ x y =
      (∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (copulaOf μ x y)).toReal := by
    have hinner : ∀ x ∈ Ioo (0 : ℝ) 1,
        ∫ y in Ioo (0 : ℝ) 1, copulaOf μ x y =
          (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (copulaOf μ x y)).toReal := fun x _ =>
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => copulaOf_nonneg μ x y)
        ((copulaOf_continuous hμ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    rw [setIntegral_congr_fun measurableSet_Ioo hinner]
    have h_int_outer : IntegrableOn (fun x => (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (copulaOf μ x y)).toReal) (Ioo 0 1) := by
      have hm : Measurable (fun x => ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (copulaOf μ x y)) :=
        (ENNReal.measurable_ofReal.comp (copulaOf_measurable hμ)).lintegral_prod_right'
      refine Integrable.of_bound (ENNReal.measurable_toReal.comp hm).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hbd : ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (copulaOf μ x y) ≤ 1 := by
        calc ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (copulaOf μ x y)
            ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) :=
              lintegral_mono fun y => by
                simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (copulaOf_le_one hμ x y)
          _ = 1 := by simp [Real.volume_Ioo]
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hbd
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) h_int_outer.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ENNReal.ofReal_toReal ?_
    refine (lt_of_le_of_lt ?_ ENNReal.one_lt_top).ne
    calc ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (copulaOf μ x y)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) :=
          lintegral_mono fun y => by
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (copulaOf_le_one hμ x y)
      _ = 1 := by simp [Real.volume_Ioo]
  -- Substitute x = exp(-p) and y = exp(-q)
  have hsub_xy : ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (copulaOf μ x y) =
      ∫⁻ p in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p - q - homA μ p q)) := by
    have hsub1 : ∀ (g : ℝ → ℝ≥0∞),
        ∫⁻ x in Ioo (0 : ℝ) 1, g x = ∫⁻ p in Ioi (0 : ℝ), g (Real.exp (-p)) * ENNReal.ofReal (Real.exp (-p)) := by
      intro g
      have hderiv : ∀ p ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun p => Real.exp (-p)) (-Real.exp (-p)) (Ioi 0) p :=
        fun p _ => by simpa using (hasDerivAt_id p).neg.exp.hasDerivWithinAt
      have hinj : InjOn (fun p : ℝ => Real.exp (-p)) (Ioi 0) :=
        fun _ _ _ _ heq => neg_injective (Real.exp_injective heq)
      have himg : (fun p : ℝ => Real.exp (-p)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
        ext x; constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hp])⟩
        · rintro ⟨h0, h1⟩; exact ⟨-Real.log x, neg_pos.mpr (Real.log_neg h0 h1), by dsimp only; rw [neg_neg, Real.exp_log h0]⟩
      have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj g
      rw [himg] at hch
      rw [hch]
      exact lintegral_congr_ae (Eventually.of_forall fun p => by
        dsimp only
        rw [abs_of_neg (neg_lt_zero.mpr (Real.exp_pos _)), neg_neg, mul_comm])
    rw [hsub1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
    rw [hsub1]
    have hmc : Measurable (fun q : ℝ => ENNReal.ofReal (copulaOf μ (Real.exp (-p)) (Real.exp (-q))) *
        ENNReal.ofReal (Real.exp (-q))) :=
      (ENNReal.measurable_ofReal.comp ((copulaOf_measurable hμ).comp
        (measurable_const.prodMk (Real.continuous_exp.measurable.comp measurable_neg)))).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg))
    rw [← lintegral_mul_const'' _ hmc.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
    rw [copulaOf_exp_neg_eq hμ hmax hp.le hq.le]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    congr 1
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- Substitute q = p * (1 - t) / t for fixed p > 0
  have hsub_t : ∫⁻ p in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p - q - homA μ p q)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 + A t)⁻¹ ^ 2) := by
    have hq_sub : ∀ p ∈ Ioi (0 : ℝ),
        ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p - q - homA μ p q)) =
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (p / t ^ 2 * Real.exp (-(p / t) * (1 + A t))) := by
      intro p hp
      have hp' : 0 < p := hp
      have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivWithinAt (fun t => p * (1 - t) / t) (-(p / t ^ 2)) (Ioo 0 1) t := by
        intro t ht
        have h1 : HasDerivAt (fun t => p * (1 - t)) (-p) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul p
        have hd := h1.div (hasDerivAt_id t) ht.1.ne'
        convert hd.hasDerivWithinAt using 1
        · ext s; simp [mul_sub]
        · dsimp only [id_eq]; field_simp [ht.1.ne']; ring
      have hinj : InjOn (fun t : ℝ => p * (1 - t) / t) (Ioo 0 1) := by
        intro t1 ht1 t2 ht2 heq
        have : p * (1 - t1) * t2 = p * (1 - t2) * t1 := (div_eq_div_iff ht1.1.ne' ht2.1.ne').mp heq
        nlinarith [hp']
      have himg : (fun t : ℝ => p * (1 - t) / t) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
        ext q; constructor
        · rintro ⟨t, ht, rfl⟩; exact div_pos (mul_pos hp' (sub_pos.mpr ht.2)) ht.1
        · intro hq
          have hps : 0 < p + q := by linarith [mem_Ioi.mp hp, mem_Ioi.mp hq]
          refine ⟨p / (p + q), ⟨div_pos hp' hps, (div_lt_one hps).mpr (by linarith [mem_Ioi.mp hq])⟩, ?_⟩
          field_simp [hp'.ne', hps.ne']; ring
      have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
        (fun q => ENNReal.ofReal (Real.exp (-p - q - homA μ p q)))
      rw [himg] at hch
      rw [hch]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [abs_of_neg (neg_lt_zero.mpr (div_pos hp' (sq_pos_of_pos ht.1))), neg_neg,
          ← ENNReal.ofReal_mul (div_pos hp' (sq_pos_of_pos ht.1)).le]
      congr 1; congr 1
      have hq_nn : 0 ≤ p * (1 - t) / t := div_nonneg (mul_nonneg hp'.le (sub_nonneg.mpr ht.2.le)) ht.1.le
      rw [homA_eq_mul_pickands hμ hmax hp'.le hq_nn (add_pos_of_pos_of_nonneg hp' hq_nn)]
      have hsum : p + p * (1 - t) / t = p / t := by field_simp [ht.1.ne']; ring
      have hrat : p / (p / t) = t := by field_simp [hp'.ne', ht.1.ne']
      rw [hsum, hrat]; dsimp [A]; field_simp [ht.1.ne']; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hq_sub]
    have hmeas_pt : Measurable (fun pt : ℝ × ℝ =>
        ENNReal.ofReal (pt.1 / pt.2 ^ 2 * Real.exp (-(pt.1 / pt.2) * (1 + A pt.2)))) := by
      have hmA : Measurable (fun t : ℝ => A t) := by
        dsimp [A, pickandsOf, homA]
        exact ((((copulaOf_continuous hμ).comp
          ((Real.continuous_exp.comp continuous_neg).prodMk
            (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.sub continuous_id))))).measurable).log).neg
      exact ENNReal.measurable_ofReal.comp
        ((measurable_fst.div (measurable_snd.pow_const 2)).mul
          (Real.continuous_exp.measurable.comp
            ((measurable_fst.div measurable_snd).neg.mul (measurable_const.add (hmA.comp measurable_snd)))))
    rw [lintegral_lintegral_swap hmeas_pt.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hsub_s : ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p / t ^ 2 * Real.exp (-(p / t) * (1 + A t))) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-(1 + A t) * s)) := by
      have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s => t * s) t (Ioi 0) s :=
        fun s _ => by simpa using ((hasDerivAt_id s).const_mul t).hasDerivWithinAt
      have hinj : InjOn (fun s : ℝ => t * s) (Ioi 0) := fun _ _ _ _ heq => mul_left_cancel₀ ht.1.ne' heq
      have himg : (fun s : ℝ => t * s) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext p; constructor
        · rintro ⟨s, hs, rfl⟩; exact mul_pos ht.1 hs
        · intro hp; exact ⟨p / t, div_pos hp ht.1, by field_simp [ht.1.ne']⟩
      have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
        (fun p => ENNReal.ofReal (p / t ^ 2 * Real.exp (-(p / t) * (1 + A t))))
      rw [himg] at hch
      rw [hch]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [abs_of_pos ht.1, ← ENNReal.ofReal_mul ht.1.le]
      congr 1; field_simp [ht.1.ne']
    rw [hsub_s]
    have hc_pos : 0 < 1 + A t := by linarith [max_le_pickandsOf hμ hmax (Ioo_subset_Icc_self ht), le_max_left t (1 - t), ht.1]
    obtain ⟨h_int_s, hgamma⟩ := integrableOn_and_integral_mul_exp_neg_Ioi hc_pos
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_s
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => mul_nonneg hs.le (Real.exp_pos _).le),
        hgamma]
  have h_rhs_eq : ∫ t in Ioo (0 : ℝ) 1, (1 + A t)⁻¹ ^ 2 =
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 + A t)⁻¹ ^ 2)).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ?_
    have hcont : ContinuousOn (fun t => (1 + A t)⁻¹ ^ 2) (Ioo 0 1) := by
      refine ContinuousOn.pow (ContinuousOn.inv₀
        (continuousOn_const.add ((pickandsOf_continuousOn hμ hmax).mono Ioo_subset_Icc_self))
        fun t ht => ?_) 2
      dsimp only [Pi.add_apply]; linarith [max_le_pickandsOf hμ hmax (Ioo_subset_Icc_self ht), le_max_left t (1 - t), ht.1]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  rw [h_lhs_eq, hsub_xy, hsub_t, ← h_rhs_eq]

/-- Spearman's rho formula in terms of the Pickands dependence function. -/
theorem rhoOf_eq_pickands {μ : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) (hmax : IsMaxStable μ) :
    rhoOf μ = 12 * (∫ t in Ioo (0 : ℝ) 1, (1 + pickandsOf μ t)⁻¹ ^ 2) - 3 := by
  unfold rhoOf
  rw [integral_mul_eq_integral_copula hμ, spearman_pickands_formula hμ hmax]

end EVC0A97
