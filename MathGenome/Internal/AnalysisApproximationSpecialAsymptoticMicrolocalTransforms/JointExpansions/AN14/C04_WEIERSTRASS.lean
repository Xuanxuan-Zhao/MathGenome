import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_WEIERSTRASS
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.SecantAddition
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.HalfPeriodValues
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.WeierstrassPeriods
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.LegendreLatticeShifts

open Filter D12Complex.Ch22
open scoped Topology
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP lattice)
namespace JointExpansions.AN14

theorem normalizedOrigin : Specs.JointExpansions.AN14.normalizedOrigin := by
  intro u v hu hv
  let L := WeierstrassSeries.periodPair hu hv
  refine ⟨L.weierstrassPExcept 0, L.analyticAt_weierstrassPExcept 0,
    L.weierstrassPExcept_zero 0, Eventually.of_forall fun z => ?_⟩
  change L.weierstrassP z = _
  rw [← L.weierstrassPExcept_add 0]
  simp [add_comm]

private theorem numerator {u v : ℂ} (hu : u ≠ 0) (hv : 0 < (v / u).im) (a : ℂ) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A a ∧
      ∀ᶠ z in 𝓝 a, z ≠ a → z ∉ lattice u v ∧
        A z = weierstrassP u v z * (z - a)^2 := by
  let L := WeierstrassSeries.periodPair hu hv
  have he : ∀ᶠ z in 𝓝 a, z ≠ a → z ∉ lattice u v :=
    eventually_nhdsWithin_iff.mp (WeierstrassEquations.eventually_notMem_lattice L a)
  have hd : AnalyticAt ℂ (fun z => (z - a)^2) a :=
    (analyticAt_id.sub analyticAt_const).pow 2
  by_cases ha : a ∈ lattice u v
  · obtain ⟨g, hg, h⟩ := WeierstrassSeries.principal_part u v hu hv a ha
    refine ⟨fun z => 1 + g z * (z - a)^2, analyticAt_const.add (hg.mul hd), ?_⟩
    filter_upwards [he, eventually_nhdsWithin_iff.mp h] with z hz hgz
    intro hne
    refine ⟨hz hne, ?_⟩
    rw [hgz hne, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
  · have hp := L.analyticAt_weierstrassPExcept a
    rw [L.weierstrassPExcept_of_notMem a ha] at hp
    exact ⟨_, hp.mul hd, he.mono fun z hz hne => ⟨hz hne, rfl⟩⟩

private theorem genericPairs {u v : ℂ} (hu : u ≠ 0) (hv : 0 < (v / u).im) (a b : ℂ) :
    ∃ᶠ q in 𝓝 (a,b), q.1 ≠ a ∧ q.2 ≠ b ∧ q.1 + q.2 ≠ a + b ∧
      weierstrassP u v q.1 ≠ weierstrassP u v q.2 := by
  rw [frequently_iff]
  intro U hU
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨w, hw, hwb⟩ := (show ∀ᶠ w in 𝓝[≠] b, w ∈ t ∧ w ≠ b from
    Eventually.and (mem_nhdsWithin_of_mem_nhds ht) self_mem_nhdsWithin).exists
  have hn : a ≠ a + b - w := by
    intro h
    exact hwb (by linear_combination h)
  obtain ⟨z, hz, hza, hsum, hne⟩ := (show ∀ᶠ z in 𝓝[≠] a,
      z ∈ s ∧ z ≠ a ∧ z ≠ a + b - w ∧ weierstrassP u v z ≠ weierstrassP u v w from by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin,
      eventually_ne_nhdsWithin hn, D12Complex.SecantAddition.eventually_wp_ne_const
        hu hv (weierstrassP u v w) a] with z hz ha hn he
    exact ⟨hz, ha, hn, he⟩).exists
  exact ⟨(z,w), hst ⟨hz,hw⟩, hza, hwb, fun h => hsum (eq_sub_iff_add_eq.mpr h), hne⟩

theorem jointAddition : Specs.JointExpansions.AN14.jointAddition := by
  rintro u v hu hv ⟨a,b⟩
  obtain ⟨A, hA, eA⟩ := numerator hu hv a
  obtain ⟨B, hB, eB⟩ := numerator hu hv b
  obtain ⟨C, hC, eC⟩ := numerator hu hv (a+b)
  let X := fun q : ℂ × ℂ => (q.1 - a)^2
  let Y := fun q : ℂ × ℂ => (q.2 - b)^2
  let Z := fun q : ℂ × ℂ => (q.1 + q.2 - (a+b))^2
  let R := fun q : ℂ × ℂ => X q * Y q * (A q.1 * Y q - B q.2 * X q)
  have hf : AnalyticAt ℂ Prod.fst (a,b) := analyticAt_fst
  have hg : AnalyticAt ℂ Prod.snd (a,b) := analyticAt_snd
  have hx : AnalyticAt ℂ X (a,b) := (hf.sub analyticAt_const).pow 2
  have hy : AnalyticAt ℂ Y (a,b) := (hg.sub analyticAt_const).pow 2
  have hz : AnalyticAt ℂ Z (a,b) := ((hf.add hg).sub analyticAt_const).pow 2
  have hr : AnalyticAt ℂ R (a,b) :=
    (hx.mul hy).mul (((hA.fun_comp hf).mul hy).sub ((hB.fun_comp hg).mul hx))
  have er : ∀ᶠ q in 𝓝 (a,b), R q * Z q ≠ 0 ↔
      q.1 ≠ a ∧ q.2 ≠ b ∧ q.1 + q.2 ≠ a + b ∧
        weierstrassP u v q.1 ≠ weierstrassP u v q.2 := by
    filter_upwards [hf.continuousAt.eventually eA, hg.continuousAt.eventually eB] with q ha hb
    by_cases hqa : q.1 = a
    · simp [R, X, hqa]
    by_cases hqb : q.2 = b
    · simp [R, Y, hqb]
    have hx0 : X q ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hqa)
    have hy0 : Y q ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hqb)
    have hdiff : A q.1 * Y q - B q.2 * X q =
        (weierstrassP u v q.1 - weierstrassP u v q.2) * X q * Y q := by
      rw [(ha hqa).2, (hb hqb).2]
      unfold X Y
      ring
    simp [R, hdiff, hx0, hy0, Z, sub_ne_zero, hqa, hqb, and_comm]
  refine ⟨fun q => R q * C (q.1 + q.2), fun q => R q * Z q,
    hr.mul (AnalyticAt.fun_comp (f := fun q : ℂ × ℂ => q.1 + q.2) (x := (a,b)) hC (hf.add hg)), hr.mul hz, ?_, ?_⟩
  · exact ((genericPairs hu hv a b).and_eventually er).mono fun q h => h.2.mpr h.1
  filter_upwards [er, hf.continuousAt.eventually eA, hg.continuousAt.eventually eB,
    (hf.add hg).continuousAt.eventually eC] with q he ha hb hc
  intro hd
  obtain ⟨hqa,hqb,hqs,hne⟩ := he.mp hd
  obtain ⟨hs, hadd⟩ := D12Complex.SecantAddition.addition_formula u v hu hv q.1 q.2
    (ha hqa).1 (hb hqb).1 hne
  refine ⟨(ha hqa).1, (hb hqb).1, hs, hne, ?_, ?_⟩
  all_goals
    try rw [← hadd]
    apply (eq_div_iff hd).mpr
    rw [show C (q.1 + q.2) = weierstrassP u v (q.1 + q.2) * Z q from (hc hqs).2]
    ring

theorem weierstrassData : Specs.JointExpansions.AN14.weierstrassData :=
  ⟨WeierstrassSeries.series_representation, WeierstrassSeries.series_normal,
   WeierstrassSeries.meromorphic, WeierstrassSeries.principal_part, normalizedOrigin,
   WeierstrassPeriods.even, WeierstrassPeriods.periodic, WeierstrassPeriods.period_iff,
   HalfPeriodValues.classes, HalfPeriodValues.zeros, HalfPeriodValues.simple_zeros,
   HalfPeriodValues.all_simple_zeros, HalfPeriodValues.distinct_values,
   WeierstrassEquations.absolute_convergence, WeierstrassEquations.first_equation,
   WeierstrassEquations.first_equation_germ, HalfPeriodValues.factorization,
   ZetaSigmaConvergence.factor_two, ZetaSigmaConvergence.zeta_normal,
   ZetaSigmaConvergence.sigma_normal, ZetaSigmaConvergence.zeta_meromorphic,
   ZetaSigmaConvergence.sigma_entire, ZetaSigmaConvergence.sigma_zero_iff,
   ZetaSigmaConvergence.zeta_derivative, ZetaSigmaConvergence.sigma_logDeriv,
   ZetaSigmaConvergence.meromorphic_identities, ZetaSigmaQuasiperiods.zeta_quasiperiod,
   LegendreLatticeShifts.legendre_relation, D12Complex.SecantAddition.addition_formula,
   D12Complex.SecantAddition.meromorphic_identity, jointAddition⟩

end JointExpansions.AN14
