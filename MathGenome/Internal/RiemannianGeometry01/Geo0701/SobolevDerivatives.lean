import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SobolevDerivatives
import MathGenome.Internal.FourierSobolev.P102.U4.DifferenceQuotientConverse

noncomputable section
namespace Geo0701.SobolevDerivatives

open Set TopologicalSpace MeasureTheory Filter
open P201Specs (Domain Lp H domainMeasure hUnderlying hToW)
open P201Specs.InteriorH2 (LocallyH)
open P102.U4 P102.U4.DifferenceQuotient
open Spec (RepresentsDerivative)
open scoped ENNReal ContDiff

private theorem derivative_iff_test {n : ℕ} {Ω : Domain n} {α : MultiIndex n}
    {u v : Space n → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (hv : LocallyIntegrableOn v Ω volume) :
    RepresentsDerivative Ω α u v ↔
      ∀ φ : TestSpace ℝ Ω,
        (-1 : ℝ) ^ α.card * (∫ x, multiPartial φ α x * u x) = ∫ x, φ x * v x := by
  change distributionPartial α (regularDistribution Ω u) = regularDistribution Ω v ↔ _
  rw [ContinuousLinearMap.ext_iff]
  simp only [distributionPartial, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral hu,
    TestFunction.integralAgainstBilinCLM_eq_integral hv, ContinuousLinearMap.mul_apply',
    testPartialWord_coe, multiPartial]

theorem restrictDerivative : Spec.restrictDerivative := by
  intro n V Ω h α u v hu hv hd
  apply (derivative_iff_test (hu.mono_set h) (hv.mono_set h)).mpr
  intro φ
  let ψ := zeroExtension ℝ h φ
  have hψ : (ψ : Space n → ℝ) = φ :=
    funext (zeroExtensionProperties n ℝ V Ω h φ).1
  simpa only [hψ] using (derivative_iff_test hu hv).mp hd ψ

theorem congrDerivative : Spec.congrDerivative := by
  intro n Ω α u u' v v' hu hu' hv hv' eU eV
  have hU := (regular_injectivity n ℝ Ω u u' hu hu').mpr eU
  have hV := (regular_injectivity n ℝ Ω v v' hv hv').mpr eV
  simp only [RepresentsDerivative, P201Specs.distributionDerivative,
    P201Specs.regularDistribution]
  rw [hU, hV]

theorem uniqueDerivative : Spec.uniqueDerivative := by
  intro n Ω α u v w hv hw hα hβ
  exact (regular_injectivity n ℝ Ω v w hv hw).mp (hα.symm.trans hβ)

theorem composeDerivatives : Spec.composeDerivatives := by
  intro n Ω α β u v w hα hβ
  simp only [RepresentsDerivative, P201Specs.distributionDerivative,
    P201Specs.regularDistribution] at *
  rw [add_comm α β, P102.U4.derivative_add n ℝ Ω, hα, hβ]

private theorem hUnderlying_w {n m : ℕ} {V : Domain n} (w : H ℝ V m) :
    sobolevUnderlying (hToW ℝ V m w) = hUnderlying V m w := rfl

theorem locallyMemLp_of_locallyH {n m : ℕ} {Ω : Domain n} {u : Space n → ℝ}
    (hu : LocallyH Ω m u) : LocallyMemLp Ω 2 u := by
  intro V hV
  obtain ⟨w, hw⟩ := hu V hV
  exact (MeasureTheory.Lp.memLp (hUnderlying V m w)).ae_eq hw

theorem reconstruct : Spec.reconstruct := by
  intro n _ Ω m u hu hs V hV
  have hsub : V ≤ Ω := subset_closure.trans hV.2
  have huV := hu V hV
  have huI := hu.locallyIntegrableOn (by norm_num)
  let uV := huV.toLp u
  have h : HasSobolevDerivatives V m 2 uV := by
    intro α hα
    obtain ⟨v, hv, hd⟩ := hs α hα
    have hvV := hv V hV
    let vV := hvV.toLp v
    refine ⟨vV, ?_⟩
    have hvI := hv.locallyIntegrableOn (by norm_num)
    apply (congrDerivative
      (domainLp_locallyIntegrable V 2 uV) (huI.mono_set hsub)
      (domainLp_locallyIntegrable V 2 vV) (hvI.mono_set hsub)
      huV.coeFn_toLp hvV.coeFn_toLp).mpr
    exact restrictDerivative hsub huI hvI hd
  obtain ⟨w, hw⟩ := (Set.ext_iff.mp (sobolev_range V m 2) uV).mpr h
  refine ⟨(hToW ℝ V m).symm w, ?_⟩
  rw [← hUnderlying_w, ContinuousLinearEquiv.apply_symm_apply, hw]
  exact huV.coeFn_toLp

/-- Agreeing local (L^2) derivative classes give one representative on the domain. -/
private theorem glue_derivative {n : ℕ} {Ω : Domain n} {α : MultiIndex n}
    {u : Space n → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (h : ∀ V : Domain n, RelativelyCompactIn V Ω →
      ∃ g : DomainLp ℝ V 2, RepresentsDerivative V α u g) :
    ∃ v : Space n → ℝ, LocallyMemLp Ω 2 v ∧ RepresentsDerivative Ω α u v := by
  classical
  obtain ⟨V, hV⟩ := exists_exhaustion Ω
  choose g hg using fun k => h (V k) (hV.2.1 k)
  have hsub k : V k ≤ Ω := subset_closure.trans (hV.2.1 k).2
  have hgI k := domainLp_locallyIntegrable (V k) 2 (g k)
  have hcompat (i j : ℕ) (hij : i ≤ j) :
      (g i : Space n → ℝ) =ᵐ[domainMeasure (V i)] g j :=
    uniqueDerivative (hgI i) ((hgI j).mono_set (hV.1 hij)) (hg i)
      (restrictDerivative (hV.1 hij) (hu.mono_set (hsub j)) (hgI j) (hg j))
  let v : Space n → ℝ := fun x =>
    if hx : ∃ k, x ∈ (V k : Set (Space n)) then g (Nat.find hx) x else 0
  have hvn (j : ℕ) : v =ᵐ[domainMeasure (V j)] g j := by
    have hall (i : ℕ) : ∀ᵐ x ∂domainMeasure (V j),
        i ≤ j → x ∈ (V i : Set (Space n)) → g i x = g j x := by
      by_cases hij : i ≤ j
      · exact (ae_restrict_of_ae ((ae_restrict_iff' (V i).isOpen.measurableSet).mp
          (hcompat i j hij))).mono (fun _ hx _ => hx)
      · exact Eventually.of_forall (fun _ h => (hij h).elim)
    filter_upwards [ae_all_iff.mpr hall, ae_restrict_mem (V j).isOpen.measurableSet]
      with x hx hxj
    have hex : ∃ k, x ∈ (V k : Set (Space n)) := ⟨j, hxj⟩
    simp only [v, dite_eq_left hex]
    exact hx (Nat.find hex) (Nat.find_min' hex hxj) (Nat.find_spec hex)
  have hv : LocallyMemLp Ω 2 v := by
    intro W hW
    obtain ⟨j, hj⟩ := hV.cofinal hW.1 hW.2
    have hWj : W ≤ V j := subset_closure.trans hj
    have heq : v =ᵐ[domainMeasure W] g j :=
      ae_restrict_of_ae_restrict_of_subset hWj (hvn j)
    exact ((MeasureTheory.Lp.memLp (g j)).mono_measure
      (Measure.restrict_mono hWj le_rfl)).ae_eq heq.symm
  refine ⟨v, hv, (derivative_iff_test hu (hv.locallyIntegrableOn (by norm_num))).mpr ?_⟩
  intro φ
  obtain ⟨j, hj⟩ := hV.cofinal φ.hasCompactSupport φ.tsupport_subset
  let ψ : TestSpace ℝ (V j) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hj⟩
  have hψ : (ψ : Space n → ℝ) = φ := rfl
  rw [← hψ]
  refine ((derivative_iff_test (hu.mono_set (hsub j)) (hgI j)).mp (hg j) ψ).trans ?_
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' (V j).isOpen.measurableSet).mp (hvn j)] with x hx
  by_cases hxj : x ∈ (V j : Set (Space n))
  · rw [hx hxj]
  · simp [ψ.zero_on_compl hxj]

private theorem exists_derivative_lp {n m : ℕ} {Ω : Domain n} {u : Space n → ℝ}
    (hu : LocallyH Ω m u) (α : MultiIndex n) (hα : α.card ≤ m) :
    ∃ v : Space n → ℝ, LocallyMemLp Ω 2 v ∧ RepresentsDerivative Ω α u v := by
  have huI := (locallyMemLp_of_locallyH hu).locallyIntegrableOn (by norm_num)
  apply glue_derivative huI
  intro V hV
  obtain ⟨w, hw⟩ := hu V hV
  let w' := hToW ℝ V m w
  let g := sobolevDerivative w' ⟨α, hα⟩
  refine ⟨g, ?_⟩
  apply (congrDerivative (domainLp_locallyIntegrable V 2 (sobolevUnderlying w'))
    (huI.mono_set (subset_closure.trans hV.2))
    (domainLp_locallyIntegrable V 2 g) (domainLp_locallyIntegrable V 2 g)
    (by simpa only [w', hUnderlying_w] using hw) EventuallyEq.rfl).mp
  exact sobolev_derivative_distribution V m 2 w' ⟨α, hα⟩

theorem derivative : Spec.derivative := by
  intro n hn Ω m u hu α hα
  obtain ⟨v, hv, hd⟩ := exists_derivative_lp hu α hα
  refine ⟨v, reconstruct hn hv ?_, hd⟩
  intro β hβ
  have hab : (α + β).card ≤ m := by rw [Multiset.card_add]; omega
  obtain ⟨w, hw, hdw⟩ := exists_derivative_lp hu (α + β) hab
  refine ⟨w, hw, ?_⟩
  simp only [RepresentsDerivative, P201Specs.distributionDerivative,
    P201Specs.regularDistribution] at *
  rw [add_comm α β, P102.U4.derivative_add n ℝ Ω, hd] at hdw
  exact hdw

private theorem split_index {n : ℕ} (γ : MultiIndex n) (k : ℕ) (hk : k ≤ γ.card) :
    ∃ α β : MultiIndex n, α.card = k ∧ γ = α + β := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep γ
  let α : MultiIndex n := l.take k
  let β : MultiIndex n := l.drop k
  refine ⟨α, β, ?_, ?_⟩
  · simp [α, List.length_take, Nat.min_eq_left (show k ≤ l.length from hk)]
  · change (l : Multiset (Fin n)) = (l.take k : Multiset (Fin n)) + l.drop k
    exact congrArg (fun s : List (Fin n) => (s : Multiset (Fin n)))
      (List.take_append_drop k l).symm

theorem raiseOrder : Spec.raiseOrder := by
  intro n hn Ω m u hm hu htop
  apply reconstruct hn (locallyMemLp_of_locallyH hu)
  intro γ hγ
  by_cases hle : γ.card ≤ m
  · exact exists_derivative_lp hu γ hle
  obtain ⟨α, β, hα, rfl⟩ := split_index γ (m - 1) (by omega)
  obtain ⟨v, hv, hd⟩ := htop α hα
  have hβ : β.card ≤ 2 := by rw [Multiset.card_add, hα] at hγ; omega
  obtain ⟨w, hw, hwd⟩ := exists_derivative_lp hv β hβ
  exact ⟨w, hw, composeDerivatives hd hwd⟩

end Geo0701.SobolevDerivatives
