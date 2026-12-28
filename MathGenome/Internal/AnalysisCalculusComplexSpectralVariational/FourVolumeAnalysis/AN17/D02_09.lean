import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D02_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ZeroLaplacian
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakComparison

open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Penalty
open Obstacle.Spec
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} (Ω : Opens (Domain d))

open P201.Truncation in
private lemma vanishing_load (hd : 0 < d) (w : H1Zero Ω 1)
    (h : Lp ℝ 2 (domainMeasure Ω)) (hw : negLaplacian Ω w = load Ω h) :
    ∀ᵐ x ∂domainMeasure Ω, valueTwo Ω w x = 0 → h x = 0 := by
  obtain ⟨e, e₀, he, hv, _, _, hp, _⟩ := PDECoordinates.identification Ω
  have rep (v : H1Zero Ω 1) :
      P201Specs.hUnderlying Ω 1 (e v.val) =ᵐ[domainMeasure Ω] valueTwo Ω v :=
    (hv v.val).trans (valueTwo_ae Ω v).symm
  have eqn : P201Specs.InteriorH2.WeakEquation Ω
      (fun _ => ContinuousLinearMap.id ℝ (Domain d)) (e w.val) h := by
    intro φ
    have hz : testToH Ω φ ∈ P201Specs.hZeroSubmodule ℝ Ω := by
      change testToH Ω φ ∈ (P201Specs.hZeroSubmodule ℝ Ω : Set _)
      rw [hZero_eq_closure_test]
      exact subset_closure ⟨φ,rfl⟩
    obtain ⟨v, hv'⟩ := e₀.surjective ⟨testToH Ω φ, hz⟩
    have ht : e v.val = testToH Ω φ := by rw [← he, hv']
    have ha := rep v
    have hb := hp w.val v.val
    rw [ht] at ha hb
    have hg : P201Specs.hGradient (testToH Ω φ) =ᵐ[domainMeasure Ω]
        P201Specs.gradient φ := by
      filter_upwards [gradient_ae Ω (testToH Ω φ),
        ae_all_iff.mpr (P201.WeakComparison.testToH_derivative Ω φ)] with x hx hj
      rw [hx]
      exact PiLp.ext (fun j => hj j)
    trans negLaplacian Ω w v
    · rw [(Obstacle.hilbertMatch Ω).2.1]
      unfold Flux.dirichletPairing
      apply integral_congr_ae
      filter_upwards [hg, hb] with x hx hy
      rw [← hx]
      exact hy
    · rw [hw]
      change inner ℝ h (valueTwo Ω v) = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha.symm.trans (testToH_underlying Ω φ)] with x hx
      rw [Real.inner_apply, hx, mul_comm]
  filter_upwards [rep w, ZeroLaplacian.vanishing hd Ω (e w.val) h (Lp.memLp h) eqn]
    with x hx hz
  exact fun hh => hz (hx.trans hh)

private lemma residual_sub (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ u : H1Zero Ω 1)
    (g l : Lp ℝ 2 (domainMeasure Ω)) (hg : negLaplacian Ω ψ - f = load Ω g)
    (hl : load Ω l = negLaplacian Ω u - f) :
    negLaplacian Ω (u - ψ) = load Ω (l - g) := by
  ext v
  change inner ℝ (gradTwo Ω (u - ψ)) (gradTwo Ω v) = inner ℝ (l - g) (valueTwo Ω v)
  rw [map_sub, inner_sub_left, inner_sub_left]
  change negLaplacian Ω u v - negLaplacian Ω ψ v = load Ω l v - load Ω g v
  rw [hl, ← hg, sub_apply, sub_apply, sub_sub_sub_cancel_right]

theorem contactForce : Spec.ContactForce := by
  intro d hd Ω hΩ f ψ u g hg hu hm
  have ex : ∀ ε : ℝ, ∃ v, 0 < ε → ∀ z, energy Ω f ψ ε v ≤ energy Ω f ψ ε z := by
    intro ε
    by_cases he : 0 < ε
    · obtain ⟨v,hv⟩ := (euler hd Ω hΩ f ψ ε he).1.exists
      exact ⟨v,fun _ => hv⟩
    · exact ⟨ψ, fun h => (he h).elim⟩
  choose U hU using ex
  obtain ⟨l,hl,_,hn,_⟩ := multiplierLimit hd Ω hΩ f ψ u g hg hu hm U hU
  refine ⟨l,hl,?_⟩
  have hv := vanishing_load Ω hd (u-ψ) (l-g) (residual_sub Ω f ψ u g l hg hl)
  have hc : (negLaplacian Ω u - f) (u-ψ) = 0 := by
    cases d with
    | zero => exact (Nat.lt_irrefl _ hd).elim
    | succ n => exact (((D02_06.poissonObstacle Ω hΩ f ψ).2 u hu).1.mp hm).2
  rw [← hl] at hc
  change inner ℝ l (valueTwo Ω (u-ψ)) = 0 at hc
  rw [L2.inner_def] at hc
  have rep (w : H1Zero Ω 1) : (valueTwo Ω w : Domain d → ℝ) = scalar Ω Exponent.two w :=
    lpExponentEquiv_coe (domainMeasure Ω)
      (show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal])
      (scalar Ω Exponent.two w)
  have hle : ∀ᵐ x ∂domainMeasure Ω, valueTwo Ω ψ x ≤ valueTwo Ω u x := by
    simp only [rep]
    exact hu
  have diff : valueTwo Ω (u-ψ) =ᵐ[domainMeasure Ω]
      fun x => valueTwo Ω u x - valueTwo Ω ψ x := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hp : 0 ≤ᵐ[domainMeasure Ω] fun x => inner ℝ (l x) (valueTwo Ω (u-ψ) x) := by
    filter_upwards [hn, hle, diff] with x hx hy hz
    rw [Pi.zero_apply, Real.inner_apply, hz]
    exact mul_nonneg hx (sub_nonneg.mpr hy)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp (L2.integrable_inner _ _)).mp hc
  filter_upwards [hn, hle, diff, hv, hz, Lp.coeFn_sub l g] with x hx hy hdif hvx hzx hsub
  have contact : valueTwo Ω u x = valueTwo Ω ψ x → l x = g x := by
    intro he
    have h := hvx (hdif.trans (sub_eq_zero.mpr he))
    rw [hsub, Pi.sub_apply] at h
    exact sub_eq_zero.mp h
  have inactive : valueTwo Ω ψ x < valueTwo Ω u x → l x = 0 := by
    intro ht
    rw [Real.inner_apply, hdif, Pi.zero_apply] at hzx
    exact (mul_eq_zero.mp hzx).resolve_right (sub_pos.mpr ht).ne'
  refine ⟨hx, ?_, contact, inactive⟩
  rcases hy.eq_or_lt with he|ht
  · rw [contact he.symm]
    exact le_max_left _ _
  · rw [inactive ht]
    exact le_max_right _ _

end FourVolumeAnalysis.AN17.Penalty
