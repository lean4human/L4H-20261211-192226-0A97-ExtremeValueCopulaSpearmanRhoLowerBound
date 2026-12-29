import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace EVC0A97

/-- A probability measure on the real plane with uniform marginals on `[0, 1]`. -/
def IsCopulaLaw (μ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    μ.map Prod.fst = volume.restrict (Icc (0 : ℝ) 1) ∧
    μ.map Prod.snd = volume.restrict (Icc (0 : ℝ) 1)

/-- The copula cumulative distribution function associated with a plane measure. -/
noncomputable def copulaOf (μ : Measure (ℝ × ℝ)) (u v : ℝ) : ℝ :=
  (μ (Iic u ×ˢ Iic v)).toReal

/-- Kendall's tau functional for a bivariate copula law. -/
noncomputable def tauOf (μ : Measure (ℝ × ℝ)) : ℝ :=
  4 * (∫ p : ℝ × ℝ, copulaOf μ p.1 p.2 ∂μ) - 1

/-- Spearman's rho functional for a bivariate copula law. -/
noncomputable def rhoOf (μ : Measure (ℝ × ℝ)) : ℝ :=
  12 * (∫ p : ℝ × ℝ, p.1 * p.2 ∂μ) - 3

lemma fst_preimage_measure {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ (Prod.fst ⁻¹' s) = volume (s ∩ Icc (0 : ℝ) 1) := by
  have := congrArg (fun ν : Measure ℝ => ν s) h.2.1
  rwa [Measure.map_apply measurable_fst hs, Measure.restrict_apply hs] at this

lemma snd_preimage_measure {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ (Prod.snd ⁻¹' s) = volume (s ∩ Icc (0 : ℝ) 1) := by
  have := congrArg (fun ν : Measure ℝ => ν s) h.2.2
  rwa [Measure.map_apply measurable_snd hs, Measure.restrict_apply hs] at this

lemma measure_compl_Icc_prod {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    μ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ ⊆
      Prod.fst ⁻¹' (Icc (0 : ℝ) 1)ᶜ ∪ Prod.snd ⁻¹' (Icc (0 : ℝ) 1)ᶜ := by
    intro p hp
    by_contra hnot
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hnot
    exact hp ⟨hnot.1, hnot.2⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [fst_preimage_measure h measurableSet_Icc.compl, compl_inter_self, measure_empty]
  · rw [snd_preimage_measure h measurableSet_Icc.compl, compl_inter_self, measure_empty]

lemma measure_compl_Ioo_prod {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    μ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ ⊆
      Prod.fst ⁻¹' (Ioo (0 : ℝ) 1)ᶜ ∪ Prod.snd ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := by
    intro p hp
    by_contra hnot
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hnot
    exact hp ⟨hnot.1, hnot.2⟩
  have hvol : volume ((Ioo (0 : ℝ) 1)ᶜ ∩ Icc (0 : ℝ) 1) = 0 := by
    have : (Ioo (0 : ℝ) 1)ᶜ ∩ Icc (0 : ℝ) 1 = {0, 1} := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Icc, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hnot, h0, h1⟩
        by_contra hne; push Not at hne
        exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
      · rintro (rfl | rfl) <;> simp
    rw [this]; exact (Set.toFinite _).measure_zero volume
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [fst_preimage_measure h measurableSet_Ioo.compl, hvol]
  · rw [snd_preimage_measure h measurableSet_Ioo.compl, hvol]

lemma measure_vert_line {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) (c : ℝ) :
    μ ({c} ×ˢ univ) = 0 := by
  have heq : ({c} : Set ℝ) ×ˢ (univ : Set ℝ) = Prod.fst ⁻¹' {c} := by ext p; simp
  rw [heq, fst_preimage_measure h (measurableSet_singleton c)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)

lemma measure_horiz_line {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) (c : ℝ) :
    μ (univ ×ˢ {c}) = 0 := by
  have heq : (univ : Set ℝ) ×ˢ ({c} : Set ℝ) = Prod.snd ⁻¹' {c} := by ext p; simp
  rw [heq, snd_preimage_measure h (measurableSet_singleton c)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)

lemma ae_mem_Ioo_prod {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    ∀ᵐ p ∂μ, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  exact measure_compl_Ioo_prod h

lemma ae_mem_Icc_prod {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    ∀ᵐ p ∂μ, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  exact measure_compl_Icc_prod h

lemma volume_Iic_inter_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    volume (Iic u ∩ Icc (0 : ℝ) 1) = ENNReal.ofReal u := by
  have : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
    · rintro ⟨hx, h0, _⟩; exact ⟨h0, hx⟩
    · rintro ⟨h0, hx⟩; exact ⟨hx, h0, hx.trans hu.2⟩
  rw [this, Real.volume_Icc, sub_zero]

lemma copulaOf_nonneg (μ : Measure (ℝ × ℝ)) (u v : ℝ) : 0 ≤ copulaOf μ u v :=
  ENNReal.toReal_nonneg

lemma copulaOf_le_one {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) (u v : ℝ) :
    copulaOf μ u v ≤ 1 := by
  have := h.1
  unfold copulaOf
  calc (μ (Iic u ×ˢ Iic v)).toReal
      ≤ (μ univ).toReal := ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
    _ = 1 := by simp

lemma copulaOf_eq_zero_of_fst_le {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {u : ℝ} (hu : u ≤ 0) (v : ℝ) : copulaOf μ u v = 0 := by
  unfold copulaOf
  have h0 : μ (Iic u ×ˢ Iic v) = 0 := by
    refine measure_mono_null (show Iic u ×ˢ Iic v ⊆ Prod.fst ⁻¹' Iic u from fun _ hp => hp.1) ?_
    rw [fst_preimage_measure h measurableSet_Iic]
    have : Iic u ∩ Icc (0 : ℝ) 1 ⊆ {0} := by
      intro x hx; simp only [mem_inter_iff, mem_Iic, mem_Icc] at hx; simp only [mem_singleton_iff]; linarith
    exact measure_mono_null this Real.volume_singleton
  rw [h0, ENNReal.toReal_zero]

lemma copulaOf_eq_zero_of_snd_le {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    (u : ℝ) {v : ℝ} (hv : v ≤ 0) : copulaOf μ u v = 0 := by
  unfold copulaOf
  have h0 : μ (Iic u ×ˢ Iic v) = 0 := by
    refine measure_mono_null (show Iic u ×ˢ Iic v ⊆ Prod.snd ⁻¹' Iic v from fun _ hp => hp.2) ?_
    rw [snd_preimage_measure h measurableSet_Iic]
    have : Iic v ∩ Icc (0 : ℝ) 1 ⊆ {0} := by
      intro x hx; simp only [mem_inter_iff, mem_Iic, mem_Icc] at hx; simp only [mem_singleton_iff]; linarith
    exact measure_mono_null this Real.volume_singleton
  rw [h0, ENNReal.toReal_zero]

lemma copulaOf_one_right {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : copulaOf μ u 1 = u := by
  have := h.1
  unfold copulaOf
  have heq : μ (Iic u ×ˢ Iic 1) = μ (Prod.fst ⁻¹' Iic u) := by
    refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · rw [show (Iic u ×ˢ Iic (1 : ℝ)) \ Prod.fst ⁻¹' Iic u = ∅ by ext p; simp [Prod.le_def]; tauto, measure_empty]
    · refine measure_mono_null (show Prod.fst ⁻¹' Iic u \ (Iic u ×ˢ Iic 1) ⊆ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ from ?_) (measure_compl_Icc_prod h)
      intro p hp hmem; exact hp.2 ⟨hp.1, hmem.2.2⟩
  rw [heq, fst_preimage_measure h measurableSet_Iic, volume_Iic_inter_Icc hu, ENNReal.toReal_ofReal hu.1]

lemma copulaOf_one_left {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : copulaOf μ 1 v = v := by
  have := h.1
  unfold copulaOf
  have heq : μ (Iic 1 ×ˢ Iic v) = μ (Prod.snd ⁻¹' Iic v) := by
    refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · rw [show (Iic (1 : ℝ) ×ˢ Iic v) \ Prod.snd ⁻¹' Iic v = ∅ by ext p; simp [Prod.le_def], measure_empty]
    · refine measure_mono_null (show Prod.snd ⁻¹' Iic v \ (Iic 1 ×ˢ Iic v) ⊆ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ from ?_) (measure_compl_Icc_prod h)
      intro p hp hmem; exact hp.2 ⟨hmem.1.2, hp.1⟩
  rw [heq, snd_preimage_measure h measurableSet_Iic, volume_Iic_inter_Icc hv, ENNReal.toReal_ofReal hv.1]

lemma copulaOf_mono {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    copulaOf μ u₁ v₁ ≤ copulaOf μ u₂ v₂ :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (prod_mono (Iic_subset_Iic.mpr hu) (Iic_subset_Iic.mpr hv)))

lemma copulaOf_le_fst {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) : copulaOf μ u v ≤ u := by
  have := h.1
  calc copulaOf μ u v
      ≤ (μ (Prod.fst ⁻¹' Iic u)).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ hp => hp.1))
    _ = u := by rw [fst_preimage_measure h measurableSet_Iic, volume_Iic_inter_Icc hu, ENNReal.toReal_ofReal hu.1]

lemma copulaOf_le_snd {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    (u : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : copulaOf μ u v ≤ v := by
  have := h.1
  calc copulaOf μ u v
      ≤ (μ (Prod.snd ⁻¹' Iic v)).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ hp => hp.2))
    _ = v := by rw [snd_preimage_measure h measurableSet_Iic, volume_Iic_inter_Icc hv, ENNReal.toReal_ofReal hv.1]

lemma copulaOf_le_min {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    copulaOf μ u v ≤ min u v :=
  le_min (copulaOf_le_fst h hu v) (copulaOf_le_snd h u hv)

lemma copulaOf_two_inc {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ copulaOf μ u₂ v₂ - copulaOf μ u₂ v₁ - copulaOf μ u₁ v₂ + copulaOf μ u₁ v₁ := by
  have hrect : μ (Ioc u₁ u₂ ×ˢ Ioc v₁ v₂) + μ (Iic u₂ ×ˢ Iic v₁) + μ (Iic u₁ ×ˢ Iic v₂) =
      μ (Iic u₂ ×ˢ Iic v₂) + μ (Iic u₁ ×ˢ Iic v₁) := by
    have hdisj1 : Disjoint (Ioc u₁ u₂ ×ˢ Ioc v₁ v₂) (Ioc u₁ u₂ ×ˢ Iic v₁) := by
      rw [disjoint_left]; rintro p hp1 hp2; exact not_lt.mpr hp2.2 hp1.2.1
    have hdisj2 : Disjoint (Iic u₁ ×ˢ Iic v₂) (Ioc u₁ u₂ ×ˢ Iic v₂) := by
      rw [disjoint_left]; rintro p hp1 hp2; exact not_lt.mpr hp1.1 hp2.1.1
    have hun1 : Ioc u₁ u₂ ×ˢ Ioc v₁ v₂ ∪ Ioc u₁ u₂ ×ˢ Iic v₁ = Ioc u₁ u₂ ×ˢ Iic v₂ := by
      rw [← prod_union, union_comm, Iic_union_Ioc_eq_Iic hv]
    have hun2 : Iic u₁ ×ˢ Iic v₂ ∪ Ioc u₁ u₂ ×ˢ Iic v₂ = Iic u₂ ×ˢ Iic v₂ := by
      rw [← union_prod, Iic_union_Ioc_eq_Iic hu]
    have hdisj3 : Disjoint (Iic u₁ ×ˢ Iic v₁) (Ioc u₁ u₂ ×ˢ Iic v₁) := by
      rw [disjoint_left]; rintro p hp1 hp2; exact not_lt.mpr hp1.1 hp2.1.1
    have hun3 : Iic u₁ ×ˢ Iic v₁ ∪ Ioc u₁ u₂ ×ˢ Iic v₁ = Iic u₂ ×ˢ Iic v₁ := by
      rw [← union_prod, Iic_union_Ioc_eq_Iic hu]
    have hm1 := measure_union (μ := μ) hdisj1 (measurableSet_Ioc.prod measurableSet_Iic)
    have hm2 := measure_union (μ := μ) hdisj2 (measurableSet_Ioc.prod measurableSet_Iic)
    have hm3 := measure_union (μ := μ) hdisj3 (measurableSet_Ioc.prod measurableSet_Iic)
    rw [hun1] at hm1; rw [hun2] at hm2; rw [hun3] at hm3
    calc μ (Ioc u₁ u₂ ×ˢ Ioc v₁ v₂) + μ (Iic u₂ ×ˢ Iic v₁) + μ (Iic u₁ ×ˢ Iic v₂)
        = (μ (Ioc u₁ u₂ ×ˢ Ioc v₁ v₂) + μ (Ioc u₁ u₂ ×ˢ Iic v₁)) + μ (Iic u₁ ×ˢ Iic v₂) + μ (Iic u₁ ×ˢ Iic v₁) := by
          rw [hm3]; ring
      _ = μ (Ioc u₁ u₂ ×ˢ Iic v₂) + μ (Iic u₁ ×ˢ Iic v₂) + μ (Iic u₁ ×ˢ Iic v₁) := by rw [← hm1]
      _ = μ (Iic u₂ ×ˢ Iic v₂) + μ (Iic u₁ ×ˢ Iic v₁) := by rw [add_comm (μ (Ioc u₁ u₂ ×ˢ Iic v₂)), ← hm2]
  have htr := congrArg ENNReal.toReal hrect
  simp only [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) (measure_ne_top μ _)] at htr
  have hnn : 0 ≤ (μ (Ioc u₁ u₂ ×ˢ Ioc v₁ v₂)).toReal := ENNReal.toReal_nonneg
  unfold copulaOf; linarith

lemma copulaOf_fst_diff_le {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (v : ℝ) :
    copulaOf μ u₂ v - copulaOf μ u₁ v ≤ u₂ - u₁ := by
  have := h.1
  have hdisj : Disjoint (Iic u₁ ×ˢ Iic v) (Ioc u₁ u₂ ×ˢ Iic v) := by
    rw [disjoint_left]; rintro p hp1 hp2; exact not_lt.mpr hp1.1 hp2.1.1
  have hun : Iic u₁ ×ˢ Iic v ∪ Ioc u₁ u₂ ×ˢ Iic v = Iic u₂ ×ˢ Iic v := by
    rw [← union_prod, Iic_union_Ioc_eq_Iic hu]
  have hm : μ (Iic u₂ ×ˢ Iic v) = μ (Iic u₁ ×ˢ Iic v) + μ (Ioc u₁ u₂ ×ˢ Iic v) := by
    rw [← hun, measure_union hdisj (measurableSet_Ioc.prod measurableSet_Iic)]
  have htr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at htr
  have hbd : (μ (Ioc u₁ u₂ ×ˢ Iic v)).toReal ≤ u₂ - u₁ := by
    calc (μ (Ioc u₁ u₂ ×ˢ Iic v)).toReal
        ≤ (μ (Prod.fst ⁻¹' Ioc u₁ u₂)).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ hp => hp.1))
      _ = (volume (Ioc u₁ u₂ ∩ Icc (0 : ℝ) 1)).toReal := by rw [fst_preimage_measure h measurableSet_Ioc]
      _ ≤ (volume (Ioc u₁ u₂)).toReal :=
          ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
      _ = u₂ - u₁ := by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
  unfold copulaOf; linarith

lemma copulaOf_snd_diff_le {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    (u : ℝ) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    copulaOf μ u v₂ - copulaOf μ u v₁ ≤ v₂ - v₁ := by
  have := h.1
  have hdisj : Disjoint (Iic u ×ˢ Iic v₁) (Iic u ×ˢ Ioc v₁ v₂) := by
    rw [disjoint_left]; rintro p hp1 hp2; exact not_lt.mpr hp1.2 hp2.2.1
  have hun : Iic u ×ˢ Iic v₁ ∪ Iic u ×ˢ Ioc v₁ v₂ = Iic u ×ˢ Iic v₂ := by
    rw [← prod_union, Iic_union_Ioc_eq_Iic hv]
  have hm : μ (Iic u ×ˢ Iic v₂) = μ (Iic u ×ˢ Iic v₁) + μ (Iic u ×ˢ Ioc v₁ v₂) := by
    rw [← hun, measure_union hdisj (measurableSet_Iic.prod measurableSet_Ioc)]
  have htr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at htr
  have hbd : (μ (Iic u ×ˢ Ioc v₁ v₂)).toReal ≤ v₂ - v₁ := by
    calc (μ (Iic u ×ˢ Ioc v₁ v₂)).toReal
        ≤ (μ (Prod.snd ⁻¹' Ioc v₁ v₂)).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ hp => hp.2))
      _ = (volume (Ioc v₁ v₂ ∩ Icc (0 : ℝ) 1)).toReal := by rw [snd_preimage_measure h measurableSet_Ioc]
      _ ≤ (volume (Ioc v₁ v₂)).toReal :=
          ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
      _ = v₂ - v₁ := by rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv)]
  unfold copulaOf; linarith

lemma copulaOf_abs_sub_le {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) (u₁ v₁ u₂ v₂ : ℝ) :
    |copulaOf μ u₁ v₁ - copulaOf μ u₂ v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := by
  have := h.1
  have hf : |copulaOf μ u₁ v₁ - copulaOf μ u₂ v₁| ≤ |u₁ - u₂| := by
    rcases le_total u₁ u₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (copulaOf_mono hle le_rfl)), abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [copulaOf_fst_diff_le h hle v₁]
    · rw [abs_of_nonneg (sub_nonneg.mpr (copulaOf_mono hle le_rfl)), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact copulaOf_fst_diff_le h hle v₁
  have hs : |copulaOf μ u₂ v₁ - copulaOf μ u₂ v₂| ≤ |v₁ - v₂| := by
    rcases le_total v₁ v₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (copulaOf_mono le_rfl hle)), abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [copulaOf_snd_diff_le h u₂ hle]
    · rw [abs_of_nonneg (sub_nonneg.mpr (copulaOf_mono le_rfl hle)), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact copulaOf_snd_diff_le h u₂ hle
  calc |copulaOf μ u₁ v₁ - copulaOf μ u₂ v₂|
      = |(copulaOf μ u₁ v₁ - copulaOf μ u₂ v₁) + (copulaOf μ u₂ v₁ - copulaOf μ u₂ v₂)| := by ring_nf
    _ ≤ |copulaOf μ u₁ v₁ - copulaOf μ u₂ v₁| + |copulaOf μ u₂ v₁ - copulaOf μ u₂ v₂| := abs_add_le _ _
    _ ≤ |u₁ - u₂| + |v₁ - v₂| := add_le_add hf hs

lemma copulaOf_continuous {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    Continuous (Function.uncurry (copulaOf μ)) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, by linarith, fun q hq => ?_⟩
  rw [Real.dist_eq]
  have h1 : |q.1 - p.1| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  have h2 : |q.2 - p.2| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  calc |copulaOf μ q.1 q.2 - copulaOf μ p.1 p.2|
      ≤ |q.1 - p.1| + |q.2 - p.2| := copulaOf_abs_sub_le h q.1 q.2 p.1 p.2
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

lemma copulaOf_measurable {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    Measurable (Function.uncurry (copulaOf μ)) :=
  (copulaOf_continuous h).measurable

lemma copulaOf_integrable {μ ν : Measure (ℝ × ℝ)} (hμ : IsCopulaLaw μ) [IsProbabilityMeasure ν] :
    Integrable (fun p : ℝ × ℝ => copulaOf μ p.1 p.2) ν := by
  refine Integrable.of_bound (copulaOf_continuous hμ).aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (copulaOf_nonneg μ p.1 p.2)]
  exact copulaOf_le_one hμ p.1 p.2

/-- Upper-tail probability identity for a copula law on `(0, 1)^2`. -/
lemma measure_Ici_prod_Ici {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (μ (Ici u ×ˢ Ici v)).toReal = 1 - u - v + copulaOf μ u v := by
  have := h.1
  have h1 : μ (Ici u ×ˢ Ici v) = μ (Ioi u ×ˢ Ioi v) := by
    refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (show (Ici u ×ˢ Ici v) \ (Ioi u ×ˢ Ioi v) ⊆ ({u} ×ˢ univ) ∪ (univ ×ˢ {v}) from ?_)
        (measure_union_null (measure_vert_line h u) (measure_horiz_line h v))
      intro p hp
      simp only [Set.mem_sdiff, mem_prod, mem_Ici, mem_Ioi, mem_union, mem_singleton_iff, mem_univ, and_true, true_and] at hp ⊢
      by_contra hnot; push Not at hnot
      exact hp.2 ⟨lt_of_le_of_ne hp.1.1 (Ne.symm hnot.1), lt_of_le_of_ne hp.1.2 (Ne.symm hnot.2)⟩
    · have : (Ioi u ×ˢ Ioi v) \ (Ici u ×ˢ Ici v) = ∅ := by
        ext p; simp only [Set.mem_sdiff, mem_prod, mem_Ioi, mem_Ici, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, hc⟩; exact hc ⟨h1.le, h2.le⟩
      rw [this, measure_empty]
  have hcompl : (Ioi u ×ˢ Ioi v)ᶜ = (Prod.fst ⁻¹' Iic u) ∪ (Prod.snd ⁻¹' Iic v) := by
    ext p; simp only [mem_compl_iff, mem_prod, mem_Ioi, mem_union, mem_preimage, mem_Iic, not_and_or, not_lt]
  have hun : μ ((Prod.fst ⁻¹' Iic u) ∪ (Prod.snd ⁻¹' Iic v)) + μ (Iic u ×ˢ Iic v) =
      μ (Prod.fst ⁻¹' Iic u) + μ (Prod.snd ⁻¹' Iic v) := by
    have := measure_union_add_inter (μ := μ) (Prod.fst ⁻¹' Iic u) (measurable_snd (measurableSet_Iic (a := v)))
    simpa [show Prod.fst ⁻¹' Iic u ∩ Prod.snd ⁻¹' Iic v = Iic u ×ˢ Iic v by ext p; simp [Prod.le_def]] using this
  have htot : μ (Ioi u ×ˢ Ioi v) + μ (Ioi u ×ˢ Ioi v)ᶜ = 1 := by
    rw [measure_add_measure_compl (measurableSet_Ioi.prod measurableSet_Ioi), measure_univ]
  rw [hcompl] at htot
  have htr1 := congrArg ENNReal.toReal htot
  have htr2 := congrArg ENNReal.toReal hun
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at htr1
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at htr2
  have hm1 : (μ (Prod.fst ⁻¹' Iic u)).toReal = u := by
    rw [fst_preimage_measure h measurableSet_Iic, volume_Iic_inter_Icc hu, ENNReal.toReal_ofReal hu.1]
  have hm2 : (μ (Prod.snd ⁻¹' Iic v)).toReal = v := by
    rw [snd_preimage_measure h measurableSet_Iic, volume_Iic_inter_Icc hv, ENNReal.toReal_ofReal hv.1]
  rw [h1]; unfold copulaOf; linarith

lemma integral_fst_eq_half {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    ∫ p : ℝ × ℝ, p.1 ∂μ = 1 / 2 := by
  have heq : ∫ p : ℝ × ℝ, p.1 ∂μ = ∫ x : ℝ, x ∂(μ.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [heq, h.2.1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp [integral_id]

lemma integral_snd_eq_half {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    ∫ p : ℝ × ℝ, p.2 ∂μ = 1 / 2 := by
  have heq : ∫ p : ℝ × ℝ, p.2 ∂μ = ∫ y : ℝ, y ∂(μ.map Prod.snd) :=
    (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [heq, h.2.2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp [integral_id]

/-- Spearman's rho integral identity via Tonelli on the unit square. -/
theorem integral_mul_eq_integral_copula {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂μ =
      ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, copulaOf μ x y := by
  have := h.1
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν := inferInstance
  -- Show (1 - p.1) * (1 - p.2) = ∫_{q in (0,1)^2} 1_{p ≤ q} dq for p in (0,1)^2
  have h1 : ∫ p : ℝ × ℝ, (1 - p.1) * (1 - p.2) ∂μ =
      ∫ q : ℝ × ℝ, copulaOf μ q.1 q.2 ∂ν := by
    have hnn_eq : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∈ Ioo (0 : ℝ) 1 →
        ENNReal.ofReal ((1 - p.1) * (1 - p.2)) =
          ∫⁻ q : ℝ × ℝ, (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν := by
      intro p hp1 hp2
      have hset : {q : ℝ × ℝ | p ∈ Iic q.1 ×ˢ Iic q.2} = Ici p.1 ×ˢ Ici p.2 := by
        ext q; simp
      have hm : MeasurableSet (Ici p.1 ×ˢ Ici p.2) := measurableSet_Ici.prod measurableSet_Ici
      have hl : ∫⁻ q : ℝ × ℝ, (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν =
          ν (Ici p.1 ×ˢ Ici p.2) := by
        have hind : (fun q : ℝ × ℝ => (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p) =
            (Ici p.1 ×ˢ Ici p.2).indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext q; by_cases hq : p.1 ≤ q.1 ∧ p.2 ≤ q.2
          · simp only [Set.indicator_apply, mem_prod, mem_Iic, mem_Ici, hq, and_self, ite_true]
          · simp only [Set.indicator_apply, mem_prod, mem_Iic, mem_Ici, hq, ite_false]
        rw [hind, lintegral_indicator hm, lintegral_one, Measure.restrict_apply_univ]
      rw [hl, Measure.prod_prod, Measure.restrict_apply measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
      have hi1 : Ici p.1 ∩ Ioo (0 : ℝ) 1 = Ico p.1 1 := by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]; constructor
        · rintro ⟨hx, _, h1⟩; exact ⟨hx, h1⟩
        · rintro ⟨hx, h1⟩; exact ⟨hx, lt_of_lt_of_le hp1.1 hx, h1⟩
      have hi2 : Ici p.2 ∩ Ioo (0 : ℝ) 1 = Ico p.2 1 := by
        ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]; constructor
        · rintro ⟨hx, _, h1⟩; exact ⟨hx, h1⟩
        · rintro ⟨hx, h1⟩; exact ⟨hx, lt_of_lt_of_le hp2.1 hx, h1⟩
      rw [hi1, hi2, Real.volume_Ico, Real.volume_Ico, ENNReal.ofReal_mul (by linarith [hp1.2])]
    have hmeas_ind : Measurable (Function.uncurry fun (p q : ℝ × ℝ) =>
        (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p) := by
      let hs_set : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {pq | pq.1.1 ≤ pq.2.1 ∧ pq.1.2 ≤ pq.2.2}
      have hs : MeasurableSet hs_set := by
        change MeasurableSet ({pq : (ℝ × ℝ) × (ℝ × ℝ) | pq.1.1 ≤ pq.2.1} ∩ {pq | pq.1.2 ≤ pq.2.2})
        exact (measurableSet_le (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
          (measurableSet_le (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))
      have heq : (Function.uncurry fun (p q : ℝ × ℝ) =>
          (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p) =
          hs_set.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext ⟨p, q⟩
        by_cases hle : p.1 ≤ q.1 ∧ p.2 ≤ q.2
        · simp only [Function.uncurry, Set.indicator_apply, mem_prod, mem_Iic, hs_set, Set.mem_ofPred_eq, hle, and_self, ite_true]
        · simp only [Function.uncurry, Set.indicator_apply, mem_prod, mem_Iic, hs_set, Set.mem_ofPred_eq, hle, ite_false]
      rw [heq]
      exact measurable_const.indicator hs
    have hlhs : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 - p.1) * (1 - p.2)) ∂μ =
        ∫⁻ q : ℝ × ℝ, μ (Iic q.1 ×ˢ Iic q.2) ∂ν := by
      calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 - p.1) * (1 - p.2)) ∂μ
          = ∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p ∂ν ∂μ :=
            lintegral_congr_ae ((ae_mem_Ioo_prod h).mono fun p hp => hnn_eq p hp.1 hp.2)
        _ = ∫⁻ q : ℝ × ℝ, ∫⁻ p : ℝ × ℝ, (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p ∂μ ∂ν :=
            lintegral_lintegral_swap hmeas_ind.aemeasurable
        _ = ∫⁻ q : ℝ × ℝ, μ (Iic q.1 ×ˢ Iic q.2) ∂ν := by
            congr 1; ext q
            rw [lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic), lintegral_one, Measure.restrict_apply_univ]
    have htr := congrArg ENNReal.toReal hlhs
    have h_int_l : Integrable (fun p : ℝ × ℝ => (1 - p.1) * (1 - p.2)) μ := by
      refine Integrable.of_bound ((continuous_const.sub continuous_fst).mul (continuous_const.sub continuous_snd)).aestronglyMeasurable 1 ?_
      filter_upwards [ae_mem_Ioo_prod h] with p ⟨hp1, hp2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hp1.2]) (by linarith [hp2.2]))]
      nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
    have h_nn_l : 0 ≤ᵐ[μ] fun p : ℝ × ℝ => (1 - p.1) * (1 - p.2) :=
      (ae_mem_Ioo_prod h).mono fun p ⟨hp1, hp2⟩ => mul_nonneg (by linarith [hp1.2]) (by linarith [hp2.2])
    have h_eq_l : ∫ p : ℝ × ℝ, (1 - p.1) * (1 - p.2) ∂μ =
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 - p.1) * (1 - p.2)) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae h_nn_l h_int_l.aestronglyMeasurable
    have h_eq_r : ∫ q : ℝ × ℝ, copulaOf μ q.1 q.2 ∂ν =
        (∫⁻ q : ℝ × ℝ, μ (Iic q.1 ×ˢ Iic q.2) ∂ν).toReal := by
      have h_nn_r : 0 ≤ᵐ[ν] fun q : ℝ × ℝ => copulaOf μ q.1 q.2 :=
        Eventually.of_forall fun q => copulaOf_nonneg μ q.1 q.2
      rw [integral_eq_lintegral_of_nonneg_ae h_nn_r (copulaOf_continuous h).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun q => ?_
      unfold copulaOf
      exact ENNReal.ofReal_toReal (measure_ne_top μ _)
    rw [h_eq_l, h_eq_r, htr]
  -- Expand LHS: ∫ (1 - p.1) * (1 - p.2) = 1 - 1/2 - 1/2 + ∫ p.1 * p.2
  have h_int_fst : Integrable (fun p : ℝ × ℝ => p.1) μ := by
    refine Integrable.of_bound continuous_fst.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc_prod h] with p ⟨hp1, _⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hp1.1]; exact hp1.2
  have h_int_snd : Integrable (fun p : ℝ × ℝ => p.2) μ := by
    refine Integrable.of_bound continuous_snd.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc_prod h] with p ⟨_, hp2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hp2.1]; exact hp2.2
  have h_int_mul : Integrable (fun p : ℝ × ℝ => p.1 * p.2) μ := by
    refine Integrable.of_bound (continuous_fst.mul continuous_snd).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc_prod h] with p ⟨hp1, hp2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp1.1 hp2.1)]; nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
  have hexp : ∫ p : ℝ × ℝ, (1 - p.1) * (1 - p.2) ∂μ = ∫ p : ℝ × ℝ, p.1 * p.2 ∂μ := by
    have hfn : (fun p : ℝ × ℝ => (1 - p.1) * (1 - p.2)) = fun p => (1 - p.1 - p.2) + p.1 * p.2 := by
      ext p; ring
    have h12 : Integrable (fun p : ℝ × ℝ => 1 - p.1) μ := (integrable_const (1 : ℝ)).sub h_int_fst
    have h123 : Integrable (fun p : ℝ × ℝ => 1 - p.1 - p.2) μ := h12.sub h_int_snd
    rw [hfn, integral_add h123 h_int_mul, integral_sub h12 h_int_snd,
        integral_sub (integrable_const (1 : ℝ)) h_int_fst,
        integral_const, integral_fst_eq_half h, integral_snd_eq_half h]
    simp; ring
  -- Rewrite RHS via Fubini
  have h_int_c : Integrable (fun q : ℝ × ℝ => copulaOf μ q.1 q.2) ν := by
    refine Integrable.of_bound (copulaOf_continuous h).aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (copulaOf_nonneg μ q.1 q.2)]; exact copulaOf_le_one h q.1 q.2
  rw [← hexp, h1, integral_prod _ h_int_c]

/-- Cross-integral symmetry for Kendall's tau (eq. (12) of Mroz-Trutschnig 2018). -/
theorem copula_cross_integral_eq {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (h₁ : IsCopulaLaw μ₁) (h₂ : IsCopulaLaw μ₂) :
    ∫ p : ℝ × ℝ, copulaOf μ₁ p.1 p.2 ∂μ₂ = ∫ p : ℝ × ℝ, copulaOf μ₂ p.1 p.2 ∂μ₁ := by
  have hprob1 : IsProbabilityMeasure μ₁ := h₁.1
  have hprob2 : IsProbabilityMeasure μ₂ := h₂.1
  have hmeas_ind : Measurable (Function.uncurry fun (q p : ℝ × ℝ) =>
      (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p) := by
    let hs_set : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {qp | qp.2.1 ≤ qp.1.1 ∧ qp.2.2 ≤ qp.1.2}
    have hs : MeasurableSet hs_set := by
      change MeasurableSet ({qp : (ℝ × ℝ) × (ℝ × ℝ) | qp.2.1 ≤ qp.1.1} ∩ {qp | qp.2.2 ≤ qp.1.2})
      exact (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_fst))
    have heq : (Function.uncurry fun (q p : ℝ × ℝ) =>
        (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p) =
        hs_set.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext ⟨q, p⟩
      by_cases hle : p.1 ≤ q.1 ∧ p.2 ≤ q.2
      · simp only [Function.uncurry, Set.indicator_apply, mem_prod, mem_Iic, hs_set, Set.mem_ofPred_eq, hle, and_self, ite_true]
      · simp only [Function.uncurry, Set.indicator_apply, mem_prod, mem_Iic, hs_set, Set.mem_ofPred_eq, hle, ite_false]
    rw [heq]
    exact measurable_const.indicator hs
  have hswap : ∫⁻ q : ℝ × ℝ, μ₁ (Iic q.1 ×ˢ Iic q.2) ∂μ₂ =
      ∫⁻ p : ℝ × ℝ, μ₂ (Ici p.1 ×ˢ Ici p.2) ∂μ₁ := by
    calc ∫⁻ q : ℝ × ℝ, μ₁ (Iic q.1 ×ˢ Iic q.2) ∂μ₂
        = ∫⁻ q : ℝ × ℝ, ∫⁻ p : ℝ × ℝ, (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p ∂μ₁ ∂μ₂ := by
          refine lintegral_congr fun q => ?_
          rw [lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic), lintegral_one, Measure.restrict_apply_univ]
      _ = ∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p ∂μ₂ ∂μ₁ :=
          lintegral_lintegral_swap hmeas_ind.aemeasurable
      _ = ∫⁻ p : ℝ × ℝ, μ₂ (Ici p.1 ×ˢ Ici p.2) ∂μ₁ := by
          refine lintegral_congr fun p => ?_
          have hind : (fun q : ℝ × ℝ => (Iic q.1 ×ˢ Iic q.2).indicator (fun _ => (1 : ℝ≥0∞)) p) =
              (Ici p.1 ×ˢ Ici p.2).indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext q; by_cases hle : p.1 ≤ q.1 ∧ p.2 ≤ q.2
            · simp only [Set.indicator_apply, mem_prod, mem_Iic, mem_Ici, hle, and_self, ite_true]
            · simp only [Set.indicator_apply, mem_prod, mem_Iic, mem_Ici, hle, ite_false]
          rw [hind, lintegral_indicator (measurableSet_Ici.prod measurableSet_Ici), lintegral_one, Measure.restrict_apply_univ]
  have hl : ∫ q : ℝ × ℝ, copulaOf μ₁ q.1 q.2 ∂μ₂ =
      (∫⁻ q : ℝ × ℝ, μ₁ (Iic q.1 ×ˢ Iic q.2) ∂μ₂).toReal := by
    have h1l : ∫ q : ℝ × ℝ, copulaOf μ₁ q.1 q.2 ∂μ₂ =
        (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (copulaOf μ₁ q.1 q.2) ∂μ₂).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q => copulaOf_nonneg μ₁ q.1 q.2)
        (copulaOf_continuous h₁).aestronglyMeasurable
    have h2l : (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (copulaOf μ₁ q.1 q.2) ∂μ₂) =
        ∫⁻ q : ℝ × ℝ, μ₁ (Iic q.1 ×ˢ Iic q.2) ∂μ₂ :=
      lintegral_congr fun q => ENNReal.ofReal_toReal (measure_ne_top μ₁ _)
    rw [h1l, h2l]
  have h_int_surv : Integrable (fun p : ℝ × ℝ => (μ₂ (Ici p.1 ×ˢ Ici p.2)).toReal) μ₁ := by
    have hcont : Integrable (fun p : ℝ × ℝ => 1 - p.1 - p.2 + copulaOf μ₂ p.1 p.2) μ₁ := by
      have h1 : Integrable (fun p : ℝ × ℝ => p.1) μ₁ := by
        refine Integrable.of_bound continuous_fst.aestronglyMeasurable 1 ?_
        filter_upwards [ae_mem_Icc_prod h₁] with p ⟨hp1, _⟩; rw [Real.norm_eq_abs, abs_of_nonneg hp1.1]; exact hp1.2
      have h2 : Integrable (fun p : ℝ × ℝ => p.2) μ₁ := by
        refine Integrable.of_bound continuous_snd.aestronglyMeasurable 1 ?_
        filter_upwards [ae_mem_Icc_prod h₁] with p ⟨_, hp2⟩; rw [Real.norm_eq_abs, abs_of_nonneg hp2.1]; exact hp2.2
      exact (((integrable_const (1 : ℝ)).sub h1).sub h2).add (copulaOf_integrable h₂)
    exact hcont.congr ((ae_mem_Icc_prod h₁).mono fun p hp => (measure_Ici_prod_Ici h₂ hp.1 hp.2).symm)
  have hr : ∫ p : ℝ × ℝ, (μ₂ (Ici p.1 ×ˢ Ici p.2)).toReal ∂μ₁ =
      (∫⁻ p : ℝ × ℝ, μ₂ (Ici p.1 ×ˢ Ici p.2) ∂μ₁).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) h_int_surv.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_congr fun p => ENNReal.ofReal_toReal (measure_ne_top μ₂ _))
  have h1_int : Integrable (fun p : ℝ × ℝ => p.1) μ₁ := by
    refine Integrable.of_bound continuous_fst.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc_prod h₁] with p ⟨hp1, _⟩; rw [Real.norm_eq_abs, abs_of_nonneg hp1.1]; exact hp1.2
  have h2_int : Integrable (fun p : ℝ × ℝ => p.2) μ₁ := by
    refine Integrable.of_bound continuous_snd.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc_prod h₁] with p ⟨_, hp2⟩; rw [Real.norm_eq_abs, abs_of_nonneg hp2.1]; exact hp2.2
  have hr_eq : ∫ p : ℝ × ℝ, (μ₂ (Ici p.1 ×ˢ Ici p.2)).toReal ∂μ₁ =
      ∫ p : ℝ × ℝ, copulaOf μ₂ p.1 p.2 ∂μ₁ := by
    rw [integral_congr_ae ((ae_mem_Icc_prod h₁).mono fun p hp => measure_Ici_prod_Ici h₂ hp.1 hp.2)]
    have h12 : Integrable (fun p : ℝ × ℝ => 1 - p.1) μ₁ := (integrable_const (1 : ℝ)).sub h1_int
    have h123 : Integrable (fun p : ℝ × ℝ => 1 - p.1 - p.2) μ₁ := h12.sub h2_int
    rw [integral_add h123 (copulaOf_integrable h₂), integral_sub h12 h2_int,
        integral_sub (integrable_const (1 : ℝ)) h1_int,
        integral_const, integral_fst_eq_half h₁, integral_snd_eq_half h₁]
    simp; ring
  rw [hl, hswap, ← hr, hr_eq]

/-- Monotonicity of Kendall's tau with respect to pointwise ordering of copulas. -/
theorem tauOf_mono {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (h₁ : IsCopulaLaw μ₁) (h₂ : IsCopulaLaw μ₂)
    (hle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, copulaOf μ₁ u v ≤ copulaOf μ₂ u v) :
    tauOf μ₁ ≤ tauOf μ₂ := by
  have hprob1 : IsProbabilityMeasure μ₁ := h₁.1
  have hprob2 : IsProbabilityMeasure μ₂ := h₂.1
  have hstep1 : ∫ p : ℝ × ℝ, copulaOf μ₁ p.1 p.2 ∂μ₁ ≤ ∫ p : ℝ × ℝ, copulaOf μ₂ p.1 p.2 ∂μ₁ :=
    integral_mono_ae (copulaOf_integrable h₁) (copulaOf_integrable h₂)
      ((ae_mem_Icc_prod h₁).mono fun p hp => hle p.1 hp.1 p.2 hp.2)
  have hstep2 : ∫ p : ℝ × ℝ, copulaOf μ₁ p.1 p.2 ∂μ₂ ≤ ∫ p : ℝ × ℝ, copulaOf μ₂ p.1 p.2 ∂μ₂ :=
    integral_mono_ae (copulaOf_integrable h₁) (copulaOf_integrable h₂)
      ((ae_mem_Icc_prod h₂).mono fun p hp => hle p.1 hp.1 p.2 hp.2)
  have hsym := copula_cross_integral_eq h₁ h₂
  unfold tauOf; linarith

/-- Every copula dominating the product copula has nonnegative Kendall's tau. -/
theorem tauOf_nonneg_of_prod_le {μ : Measure (ℝ × ℝ)} (h : IsCopulaLaw μ)
    (hle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u * v ≤ copulaOf μ u v) :
    0 ≤ tauOf μ := by
  have := h.1
  let uM : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob_u : IsProbabilityMeasure uM :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let μP : Measure (ℝ × ℝ) := uM.prod uM
  have hP : IsCopulaLaw μP := by
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Measure.map_fst_prod, measure_univ, one_smul]
    · rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, copulaOf μP u v = u * v := by
    intro u hu v hv
    unfold copulaOf
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
        volume_Iic_inter_Icc hu, volume_Iic_inter_Icc hv, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hu.1, ENNReal.toReal_ofReal hv.1]
  have htauP : tauOf μP = 0 := by
    unfold tauOf
    have heq : ∫ p : ℝ × ℝ, copulaOf μP p.1 p.2 ∂μP = ∫ p : ℝ × ℝ, p.1 * p.2 ∂μP :=
      integral_congr_ae ((ae_mem_Icc_prod hP).mono fun p hp => hC p.1 hp.1 p.2 hp.2)
    rw [heq, integral_mul_eq_integral_copula hP]
    have hinner : ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, copulaOf μP x y =
        ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, x * y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      exact hC x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
    rw [hinner]
    have hy : ∀ x : ℝ, ∫ y in Ioo (0 : ℝ) 1, x * y = x / 2 := fun x => by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simp [integral_id]; ring
    simp_rw [hy]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_div]; simp [integral_id]; norm_num
  rw [← htauP]
  exact tauOf_mono hP h (fun u hu v hv => by rw [hC u hu v hv]; exact hle u hu v hv)

end EVC0A97
