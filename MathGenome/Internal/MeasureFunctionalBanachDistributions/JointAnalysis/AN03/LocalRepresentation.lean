import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LocalRepresentation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.LocalGlue
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.SliceFunctional

open Set MeasureTheory D11.Ch20.LocalNullEndpointRepresentative D11.Ch20.IntegralPairing
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.LocalRepresentation

variable {X : Type u} [MeasurableSpace X] (μ : Measure X)

/-- The finite-measure restrictions determine a functional even if the whole
space has no countable finite-measure exhaustion. -/
lemma ext_of_finite_sets (L N : Lp ℝ 1 μ →L[ℝ] ℝ)
    (h : ∀ E (hm : MeasurableSet E), μ E < ∞ → ∀ f : Lp ℝ 1 (μ.restrict E),
      L (extendZero μ E hm f) = N (extendZero μ E hm f)) : L = N := by
  apply ContinuousLinearMap.ext
  intro f
  let U (n : ℕ) := {x | 1 / (n + 1 : ℝ) < ‖f x‖}
  have hm (n : ℕ) : MeasurableSet (U n) :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable f).norm.measurable
  have hf (n : ℕ) : μ (U n) < ∞ :=
    (L1.integrable_coeFn f).measure_norm_gt_lt_top (by positivity)
  have hmono : Monotone U := by
    intro i j hij x hx
    change 1 / (j + 1 : ℝ) < ‖f x‖
    apply lt_of_le_of_lt _ (show 1 / (i + 1 : ℝ) < ‖f x‖ from hx)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hcov : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ ⋃ n, U n :=
    ae_of_all μ fun x hx => mem_iUnion.mpr (exists_nat_one_div_lt (norm_pos_iff.mpr hx))
  have ht := tendsto_cut μ f U hm hmono hcov
  refine tendsto_nhds_unique ((L.continuous.tendsto f).comp ht)
    (((N.continuous.tendsto f).comp ht).congr fun n => ?_)
  change N (cut μ f (U n) (hm n)) = L (cut μ f (U n) (hm n))
  rw [cut_eq_extendZero]
  exact (h _ (hm n) (hf n) _).symm

theorem representation (hl : D02_01.localizable μ) (Λ : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, |g x| ≤ ‖Λ‖) ∧ ∀ f : Lp ℝ 1 μ,
      Integrable (fun x => f x * g x) μ ∧ Λ f = ∫ x, f x * g x ∂μ := by
  obtain ⟨d, hd, hover⟩ := SliceFunctional.slices μ Λ
  obtain ⟨g, hm, hb, hagree⟩ := LocalGlue.glue μ hl ‖Λ‖ (norm_nonneg Λ)
    (fun E x => d E.val x.val)
    (fun E => (hd E.val E.property.1 E.property.2).1.comp measurable_subtype_coe)
    (fun E x => by simpa only [Real.norm_eq_abs] using
      (hd E.val E.property.1 E.property.2).2.1 x.val)
    (by
      intro E F
      have he := hover E.val F.val E.property.1 E.property.2 F.property.1 F.property.2
      filter_upwards [(ae_restrict_iff' (E.property.1.inter F.property.1)).mp he] with x hx
      exact fun hE hF => hx ⟨hE, hF⟩)
  have htop : MemLp g ∞ μ :=
    memLp_top_of_bound hm.aestronglyMeasurable ‖Λ‖
      (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  let N := pairing μ 1 ∞ (htop.toLp g)
  have hN (f : Lp ℝ 1 μ) : Integrable (fun x => f x * g x) μ ∧
      N f = ∫ x, f x * g x ∂μ := by
    obtain ⟨hi, he⟩ := pairing_eq_integral μ 1 ∞ (htop.toLp g) f
    have heq : (fun x => f x * htop.toLp g x) =ᵐ[μ] fun x => f x * g x := by
      filter_upwards [MemLp.coeFn_toLp htop] with x hx
      rw [hx]
    exact ⟨hi.congr heq, he.trans (integral_congr_ae heq)⟩
  have hΛ : Λ = N := by
    apply ext_of_finite_sets μ
    intro E hE hfin f
    rw [(hN _).2, integral_extendZero_mul, (hd E hE hfin).2.2 f |>.2]
    apply integral_congr_ae
    apply (ae_restrict_iff' hE).mpr
    filter_upwards [hagree ⟨E, hE, hfin⟩] with x hx
    exact fun h => congrArg (fun z => f x * z) (hx h).symm
  exact ⟨g, hm, hb, fun f => ⟨(hN f).1, (congrArg (fun L : Lp ℝ 1 μ →L[ℝ] ℝ => L f) hΛ).trans
    (hN f).2⟩⟩

end JointAnalysis.AN03.LocalRepresentation
