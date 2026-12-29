import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Regularity
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory P201 P201.InteriorTesting
open scoped ENNReal
namespace FourVolumes.EQ01.C02_02
open FluxProduct.Spec Regularity.Spec
open private pair regCongr regSum from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FluxProduct
open private negPair from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Regularity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "R" => P102.U4.regularDistribution
local notation "D" => P102.U4.distributionPartial
local notation "μ" => domainMeasure
local notation "N" => P201Specs.negativeDivergenceDistribution

theorem testing : Spec.testing := by
  intro n hn Ω A u f hA
  exact FluxProduct.testing hn Ω _ f (FluxProduct.fluxL2 Ω A u hA)

theorem converse : Spec.converse := by
  intro m Ω hb hc A hA θ hθ hell u f h
  obtain ⟨_,_,hr⟩ := Regularity.converse Ω hb hc A hA θ hθ hell
  obtain ⟨_,w,F,_,hw,_,hF,he⟩ := hr u f h
  exact ⟨w,F,hw,hF,he⟩

private lemma divergence {n : ℕ} {Ω : Domain n} {F : Space n → Space n}
    (v : Fin n → H ℝ Ω 1)
    (hv : ∀ i, ⇑(hUnderlying Ω 1 (v i)) =ᵐ[μ Ω] fun x => F x i)
    (f : P201.Lp ℝ Ω 2)
    (he : ∀ᵐ x ∂μ Ω, -(∑ i, hFirstDerivative (v i) i x) = f x) :
    N Ω F = R Ω f := by
  let g (i : Fin n) := ⇑(hFirstDerivative (v i) i)
  have hg (i) : MemLp (g i) 2 (μ Ω) := Lp.memLp _
  have hs := memLp_finsetSum Finset.univ fun i _ => hg i
  have hr : N Ω F = -R Ω (fun x => ∑ i, g i x) := by
    rw [regSum g hg]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    change D {i} (R Ω (fun x => F x i)) = R Ω (g i)
    rw [← regCongr (Lp.memLp _) (hv i)]
    exact hilbertDerivativeDistribution Ω 1 (v i) ⟨{i}, by simp⟩
  rw [hr, ← regCongr hs.neg he]
  ext φ
  change -(R Ω (fun x => ∑ i, g i x) φ) = R Ω (-(fun x => ∑ i, g i x)) φ
  rw [pair hs.neg (by norm_num), pair hs (by norm_num)]
  simp only [Pi.neg_apply, neg_mul, integral_neg]

theorem strongToWeak : Spec.strongToWeak := by
  intro n hn Ω A a ha u w hw f he
  have hd (j : Fin n) : d1 w j = hFirstDerivative u.val j := by
    apply P102.U4.sobolev_derivative_unique Ω 1 2 (hToW ℝ Ω 1 u.val) ⟨{j}, by simp⟩
    change D {j} (R Ω (hZeroUnderlying Ω u)) = R Ω (d1 w j)
    rw [← hw]
    exact hilbertDerivativeDistribution Ω 2 w ⟨{j}, by simp⟩
  choose V hV hD using FluxProduct.product Ω a w
  have hA (i j) := (Lp.memLp _).ae_eq (ha i j)
  have hF := FluxProduct.fluxL2 Ω A u.val hA
  have hv (i) : ⇑(hUnderlying Ω 1 (V i)) =ᵐ[μ Ω] fun x => flux A u.val x i := by
    refine (hV i).trans ?_
    filter_upwards [ae_all_iff.mpr (ha i)] with x hx
    exact Finset.sum_congr rfl fun j _ => by rw [hx j, hd]
  have hN : N Ω (flux A u.val) = R Ω f := by
    apply divergence V hv
    filter_upwards [he, ae_all_iff.mpr (fun i => hD i i),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (ha i))] with x hx hy hz
    rw [← hx]
    simp_rw [hy, hz]
  intro v
  rw [← pivotPairing]
  apply (FluxProduct.testing hn Ω _ (pivot Ω f) hF).mp _ v
  intro φ t ht
  rw [← negPair hF, hN, pair (Lp.memLp f) (by norm_num), pivotPairing, ht]
  apply integral_congr_ae
  filter_upwards [P102.U4.testToDomainLp_ae Ω 2 φ] with x hx
  rw [hx]

theorem ballExample : Spec.ballExample := by
  intro m z r hr Ω A
  refine ⟨fun c _ => c, fun c => ⟨continuous_const, fun _ => rfl, ?_⟩, ?_⟩
  · have : IsFiniteMeasure (μ Ω) :=
      ⟨by change volume.restrict (Metric.ball z r) Set.univ < ∞
          rw [Measure.restrict_apply_univ]
          exact measure_ball_lt_top⟩
    have hc : MemLp (fun _ => c) 2 (μ Ω) := memLp_const c
    have hd (i : Fin (m+1)) : D {i} (R Ω (hc.toLp _)) = R Ω (0 : P201.Lp ℝ Ω 2) := by
      rw [← regCongr hc hc.coeFn_toLp.symm,
        P102.U4.derivative_classicalCompatibility (m+1) ℝ Ω {i} (fun _ => c)
          contDiffOn_const, regCongr (Lp.memLp _) (Lp.coeFn_zero ℝ 2 (μ Ω))]
      simp [P102.U4.multiPartial, P102.U4.partialWord, Pi.zero_def]
    obtain ⟨u,hu,hu'⟩ := InteriorH2.h1FromWeakDerivatives Ω (hc.toLp _) (fun _ => 0) hd
    refine ⟨u, by rw [hu]; exact hc.coeFn_toLp, fun v => ?_⟩
    have hf : flux A u =ᵐ[μ Ω] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (μ Ω)] with x hx
      ext i
      change (∑ j, A x i j * hFirstDerivative u j x) = 0
      simp only [hu', hx, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    refine Eq.trans ?_ (show (∫ _x in (Ω : Set (Space (m+1))), (0 : ℝ)) = 0 from integral_zero _ _)
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    simp [hx]
  · obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := z)).mpr hr.le
    exact ⟨x, by change x ∈ frontier (Metric.ball z r); rwa [frontier_ball z hr.ne'], one_ne_zero⟩

end FourVolumes.EQ01.C02_02
