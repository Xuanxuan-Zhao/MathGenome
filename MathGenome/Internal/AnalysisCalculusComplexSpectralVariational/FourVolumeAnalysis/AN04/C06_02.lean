import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C06_02
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch17.FiniteOrderDivisorGrowth

noncomputable section
open D12Complex D12Complex.OrderDivisorDefinitions D12Complex.ExponentCountingRank
open D12Complex.ZeroCounting D12Complex.FiniteOrderDivisorGrowth

namespace FourVolumeAnalysis.AN04.C06_02

theorem constants : Spec.constants := order_constant
theorem polynomials : Spec.polynomials := order_polynomial
theorem growth : Spec.growth := counting_growth

private lemma count_transfer (f h : NonzeroEntireFunction)
    (hz : ∀ z, z ≠ 0 → f.toFun z = 0 → h.toFun z = 0)
    (ho : ∀ z, z ≠ 0 → analyticOrderAt f.toFun z = analyticOrderAt h.toFun z)
    (r : ℝ) : countingFunction (zeroLocation f) r ≤ zeroCount h.toFun r := by
  let : Finite {i // ‖zeroLocation h i‖ ≤ r} := zeros_locallyFinite h r
  refine le_trans ?_ (counting_le_zeroCount h r)
  let liftZero : {i // ‖zeroLocation f i‖ ≤ r} → {i // ‖zeroLocation h i‖ ≤ r} :=
    fun ⟨⟨⟨z, hn, hf⟩, k⟩, hr⟩ =>
      ⟨⟨⟨z, hn, hz z hn hf⟩, Fin.cast (congrArg ENat.toNat (ho z hn)) k⟩, hr⟩
  apply Nat.card_le_card_of_injective liftZero
  rintro ⟨⟨⟨z, hn, hf⟩, k⟩, hr⟩ ⟨⟨⟨w, hw, hg⟩, l⟩, hs⟩ e
  have ez : z = w := congrArg (fun i : {i // ‖zeroLocation h i‖ ≤ r} => zeroLocation h i.val) e
  subst w
  have ek : k.val = l.val := congrArg (fun i : {i // ‖zeroLocation h i‖ ≤ r} => i.val.2.val) e
  cases Fin.ext ek
  rfl

theorem jensen : Spec.jensen := by
  intro f m g hg hg0 he r hr
  let u := fun z => g z / g 0
  have hu : HolomorphicOn Set.univ u :=
    ⟨isOpen_univ, fun z hz => (hg.2 z hz).div_const _⟩
  have hu0 : u 0 = 1 := div_self hg0
  let H : NonzeroEntireFunction := ⟨u, hu, 0, hu0.trans_ne one_ne_zero⟩
  let p : ℂ → ℂ := fun z => z ^ m * g 0
  have hp (z : ℂ) (hz : z ≠ 0) : p z ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) hg0
  have hf : f.toFun = p * u := by
    funext z
    simp only [he, Pi.mul_apply, p, u, mul_assoc, mul_div_cancel₀ _ hg0]
  have hc : countingFunction (zeroLocation f) r ≤ zeroCount u r := by
    apply count_transfer f H
    · intro z hz h
      rw [hf, Pi.mul_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (hp z hz)
    · intro z hz
      have ha : AnalyticAt ℂ p z := by unfold p; fun_prop
      rw [hf, analyticOrderAt_mul ha (entire_analytic hu z),
        ha.analyticOrderAt_eq_zero.mpr (hp z hz), zero_add]
  have hR : 0 < 2 * r := by positivity
  have du : Differentiable ℂ u := fun z => hu.2 z (Set.mem_univ _)
  have dg : Differentiable ℂ g := fun z => hg.2 z (Set.mem_univ _)
  obtain ⟨z, hz, hmax, _⟩ := maximumModulus_attained u du.continuous _ hR
  obtain ⟨_, _, _, hbound⟩ := maximumModulus_attained g dg.continuous _ hR
  calc
    _ ≤ (zeroCount u r : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Real.log_nonneg (by norm_num))
    _ ≤ Real.log (maximumModulus u (2 * r)) := counting_zeros u hu hu0 r hr
    _ ≤ _ := by
      apply Real.log_le_log (zero_lt_one.trans_le (one_le_maximumModulus hu hu0 hR))
      change ‖u z‖ = maximumModulus u (2 * r) at hmax
      rw [← hmax, show ‖u z‖ = ‖g z‖ / ‖g 0‖ from norm_div _ _]
      exact div_le_div_of_nonneg_right (hbound z hz) (norm_nonneg _)

end FourVolumeAnalysis.AN04.C06_02
