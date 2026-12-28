import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.LogDerivativeMean
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.LogDerivativeRadii

open Real Set D12Complex D12Complex.LocalQuotientsArithmetic
namespace FourVolumeAnalysis.Nevanlinna

private lemma rootBound {x : ℝ} (hx : 0 ≤ x) : √x ≤ 1 + x := by
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg x]

private lemma estimate {r s R U A n B K : ℝ}
    (hr : 1 ≤ r) (hs : r < s) (hR : r + (s-r)/3 < R)
    (hu : 1 ≤ U) (hb : 0 < B) (hk : 0 < K) (hn : 0 ≤ n)
    (ha : A ≤ B*s*U/(s-r)^2) (hc : n ≤ B*s*U/(s-r)) :
    2 * log (1 + √A + n * (K * (√r)⁻¹ + (√(R-r))⁻¹)) ≤
      2 * log (2+B+B*(K+4)) + 4 * (log U + log s + posLog (1/(s-r))) := by
  let D := max 1 (1/(s-r))
  have hd : 1 ≤ D := le_max_left _ _
  have hi : 1/(s-r) ≤ D := le_max_right _ _
  have hs1 := hr.trans hs.le
  have hsp : 0 < s := by linarith
  have hup : 0 < U := by linarith
  have hd' : 0 < D := by linarith
  have hsr := sub_pos.mpr hs
  have hrr : 0 < R-r := by linarith
  have hA : √A ≤ 1 + B*s*U*D^2 := by
    apply (sqrt_le_sqrt ha).trans
    apply (rootBound (by positivity)).trans
    rw [show B*s*U/(s-r)^2 = B*s*U*(1/(s-r))^2 by rw [one_div, inv_pow, div_eq_mul_inv]]
    gcongr
  have hn' : n ≤ B*s*U*D := by
    apply hc.trans
    rw [show B*s*U/(s-r) = B*s*U*(1/(s-r)) by ring]
    gcongr
  have hinv : (R-r)⁻¹ ≤ 3*D := by
    calc
      _ ≤ ((s-r)/3)⁻¹ := inv_anti₀ (by positivity)
        (show (s-r)/3 ≤ R-r by linarith)
      _ = 3*(1/(s-r)) := by rw [inv_div, one_div, div_eq_mul_inv]
      _ ≤ _ := by gcongr
  have hterm : K * (√r)⁻¹ + (√(R-r))⁻¹ ≤ (K+4)*D := by
    rw [← Real.sqrt_inv (R-r)]
    have hx := (rootBound (inv_nonneg.mpr hrr.le)).trans (add_le_add_right hinv 1)
    have hy := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hr)
    nlinarith [mul_le_mul_of_nonneg_left hy hk.le, mul_le_mul_of_nonneg_left hd hk.le]
  have hone : 1 ≤ s*U*D^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hs1 hu)
      (one_le_pow₀ hd)
  have htotal : 1 + √A + n * (K * (√r)⁻¹ + (√(R-r))⁻¹) ≤
      (2+B+B*(K+4))*s*U*D^2 := by
    have hprod := mul_le_mul hn' hterm (by positivity) (by positivity)
    linarith only [hone,hA,hprod]
  apply (mul_le_mul_of_nonneg_left (log_le_log (by positivity) htotal)
    (show (0:ℝ) ≤ 2 by norm_num)).trans
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, posLog_eq_log_max_one (by positivity)]
  change _ ≤ _ + 4 * (log U + log s + log D)
  norm_num
  linarith [log_nonneg hs1, log_nonneg hu]

private lemma unitBound (g : Map) {s : ℝ} (hs : 1 ≤ s) :
    1 ≤ 1 + characteristic g s := by
  apply le_add_of_nonneg_right
  change 0 ≤ proximity g s + counting g sphereInfty s
  apply add_nonneg
  · unfold proximity Expected.proximity
    exact Real.circleAverage_nonneg_of_nonneg fun _ _ => Real.posLog_nonneg
  · exact finsum_nonneg fun z => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg s hs z)

private lemma constantQuotient (c : RiemannSphere) :
    meromorphicDiv (derivative (fun _ => c)) (fun _ => c) = fun _ => sphereFinite 0 := by
  have hf : fill (fun _ : ℂ => (0 : ℂ)) = fun _ => sphereFinite 0 := by
    funext z
    exact fill_of_analyticAt analyticAt_const
  have hd : derivative (fun _ => c) = fun _ => sphereFinite 0 := by
    change fill (deriv (fun _ : ℂ => finiteCoordinate c)) = _
    rw [deriv_const', hf]
  rw [hd]
  change fill ((0 : ℂ → ℂ) / scalarFinitePart (fun _ => c)) = _
  convert hf using 2
  funext z
  simp

private lemma innerSum (g : Map) (a : RiemannSphere) (R : ℝ) (S : Finset ℂ)
    (hi : ∀ z ∈ S, ‖z‖ < R) (ho : ∀ z, ‖z‖ < R → g z = a → z ∈ S) :
    (∑ᶠ z : ℂ, if ‖z‖ < R then (multiplicity g a z : ℝ) else 0) =
      ∑ z ∈ S, (multiplicity g a z : ℝ) := by
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact Finset.sum_congr rfl fun z hz => ite_eq_left (hi z hz)
  · intro z hz
    change (if ‖z‖ < R then (multiplicity g a z : ℝ) else 0) ≠ 0 at hz
    by_cases h : ‖z‖ < R
    · apply ho z h
      by_contra he
      simp [multiplicity, Expected.multiplicity, he] at hz
    · simp [h] at hz

theorem twoRadiusLogDerivative :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Map, NonzeroMap g → ∃ Cg : ℝ,
      ∀ r s : ℝ, 1 ≤ r → r < s →
        proximity (meromorphicDiv (derivative g) g) r ≤
          Cg + C * (log (1 + characteristic g s) + log s + posLog (1 / (s-r))) := by
  classical
  obtain ⟨K, hk, -, mean⟩ := logDerivativeMean
  refine ⟨4, by norm_num, ?_⟩
  intro g hg
  by_cases h : NonconstantMap g
  · obtain ⟨B,hb,radii⟩ := logDerivativeRadii g h
    refine ⟨2 * log (2+B+B*(K+4)), ?_⟩
    intro r s hr hs
    obtain ⟨R,hl,-,avoid,ha,hc⟩ := radii r s hr hs
    have fin : {z : ℂ | ‖z‖ < R ∧ (g z = sphereFinite 0 ∨ g z = sphereInfty)}.Finite := by
      apply (((CountingBridge.finiteFiber g (sphereFinite 0) (.inl h)).2 R).union
        ((CountingBridge.finiteFiber g sphereInfty (.inl h)).2 R)).subset
      rintro z ⟨hz,e|e⟩
      · exact .inl ⟨hz.le,e⟩
      · exact .inr ⟨hz.le,e⟩
    let S := fin.toFinset
    have hS : ∀ z, z ∈ S ↔ ‖z‖ < R ∧ (g z = sphereFinite 0 ∨ g z = sphereInfty) :=
      fun z => fin.mem_toFinset
    have hi : ∀ z ∈ S, ‖z‖ < R := fun z hz => ((hS z).mp hz).1
    apply (mean g hg r R hr (by linarith) avoid S hS).trans
    apply estimate hr hs hl (unitBound g (hr.trans hs.le)) hb hk (by positivity)
    · rw [div_mul_eq_mul_div]
      exact ha
    · push_cast
      rw [Finset.sum_add_distrib,
        ← innerSum g (sphereFinite 0) R S hi (fun z hz e => (hS z).mpr ⟨hz,.inl e⟩),
        ← innerSum g sphereInfty R S hi (fun z hz e => (hS z).mpr ⟨hz,.inr e⟩)]
      exact hc
  · have eg : g = fun _ => g 0 := by
      funext z
      by_contra he
      exact h ⟨hg.1,z,0,he⟩
    refine ⟨0, ?_⟩
    intro r s hr hs
    have hs1 := hr.trans hs.le
    have hz : proximity (meromorphicDiv (derivative g) g) r = 0 := by
      rw [eg, constantQuotient]
      exact proximity_zero r
    rw [hz, zero_add]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg
      (log_nonneg (unitBound g hs1)) (log_nonneg hs1)) posLog_nonneg)

end FourVolumeAnalysis.Nevanlinna
