import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.MobiusCounts
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ReducedFinite
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_04
import Batteries.Tactic.OpenPrivate

open Set MeasureTheory D12Complex D12Complex.Mobius D12Complex.LocalQuotientsArithmetic Real
namespace FourVolumeAnalysis.Nevanlinna
open private unitBound from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_05

namespace Expected

private lemma characteristicChange (F : Map) (hF : NonconstantMap F)
    (M : Coefficients) (hM : Regular M) (hG : NonconstantMap (mobiusMap M ∘ F)) :
    ∃ B : ℝ, ∀ r : ℝ, 1 ≤ r →
      |characteristic (mobiusMap M ∘ F) r - characteristic F r| ≤ B := by
  have he : mobiusMap M ∘ F = fill (fun z =>
      (M 0 0 * scalarFinitePart F z + M 0 1) / (M 1 0 * scalarFinitePart F z + M 1 1)) := by
    funext z
    rw [scalar_eq_fill univ _ hG.1 (mem_univ z)]
    apply fill_congr
    filter_upwards [(scalar_meromorphicAt univ F hF.1 z trivial).eventually_analyticAt] with w hw
    have hf : F w = sphereFinite (scalarFinitePart F w) :=
      (scalar_eq_fill univ F hF.1 (mem_univ w)).trans (fill_of_analyticAt hw)
    change finiteCoordinate (mobiusMap M (F w)) = _
    rw [hf]
    by_cases hd : M 1 0 * scalarFinitePart F w + M 1 1 = 0
    · simp [mobiusMap, spherePair, hd, finiteCoordinate, sphereInfty, sphereFinite]
    · rw [mobiusMap_finite M _ hd, finiteCoordinate_sphereFinite]
  rw [he]
  exact Nevanlinna.moebiusCharacteristic F hF _ _ _ _ (by
    simpa only [Regular, Matrix.det_fin_two, mul_comm (M 0 1)] using hM)

private lemma finiteRecovery {p : RiemannSphere} (hp : p ≠ sphereInfty) :
    sphereFinite (finiteCoordinate p) = p := by
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => rfl

private lemma normalized (F : Map) (hF : NonconstantMap F)
    (A : Finset RiemannSphere) (hA : 3 ≤ A.card) (hi : sphereInfty ∈ A) :
    ∃ E : Set ℝ, E ⊆ Ici 1 ∧ MeasurableSet E ∧ volume E < ⊤ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → r ∉ E →
        ((A.card : ℝ) - 2) * characteristic F r ≤
          (∑ a ∈ A, reducedCounting F a r) +
            C * (log (1 + characteristic F r) + log r) := by
  classical
  let S := A.erase sphereInfty
  have hr (p) (hp : p ∈ S) := finiteRecovery (Finset.mem_erase.mp hp).1
  have hinj : InjOn finiteCoordinate (S : Set RiemannSphere) := by
    intro p hp q hq he
    exact (hr p hp).symm.trans ((congrArg sphereFinite he).trans (hr q hq))
  have hc : (S.image finiteCoordinate).card = A.card - 1 :=
    (Finset.card_image_of_injOn hinj).trans (Finset.card_erase_of_mem hi)
  have he : ((S.image finiteCoordinate).card : ℝ) - 1 = A.card - (2 : ℝ) := by
    rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  obtain ⟨E,hE,hm,hv,C,hC,H⟩ := Nevanlinna.reducedFinite F hF (S.image finiteCoordinate)
    (by omega)
  refine ⟨E,hE,hm,hv,C,hC,?_⟩
  intro r hrr hout
  have h := H r hrr hout
  rw [he, Finset.sum_image hinj, Finset.sum_congr (s₂ := S) (g := fun p => reducedCounting F p r)
    rfl (fun p hp => by rw [hr p hp]), Finset.sum_erase_add _ _ hi] at h
  exact h

private lemma transfer {x y b c t n s : ℝ} (hx : 1 ≤ 1 + x) (hy : 1 ≤ 1 + y)
    (ht : 1 ≤ t) (hc : 0 < c) (hn : 0 ≤ n) (hb : |y - x| ≤ b)
    (h : n * y ≤ s + c * (log (1 + y) + t)) :
    n * x ≤ s + (c + n*b + c*log (1+b)) * (log (1+x) + t) := by
  have hb0 := (abs_nonneg _).trans hb
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  have hlog : log (1+y) ≤ log (1+b) + log (1+x) := by
    rw [← log_mul (by positivity) (by linarith)]
    exact log_le_log (by linarith) (by nlinarith)
  have h1 : 1 ≤ log (1+x) + t := by linarith [log_nonneg hx]
  have h2 := le_mul_of_one_le_right (show 0 ≤ n*b + c*log (1+b) from
    add_nonneg (mul_nonneg hn hb0) (mul_nonneg hc.le (log_nonneg (by linarith)))) h1
  linarith [mul_le_mul_of_nonneg_left hl hn, mul_le_mul_of_nonneg_left hlog hc.le]

private lemma sphereEstimate : secondMainTheorem := by
  classical
  intro F hF A hA
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨M,hM,hpM⟩ := Nevanlinna.mobiusToInfinity p
  obtain ⟨hG,hcounts⟩ := Nevanlinna.mobiusCounts M hM F hF
  have hi := (mobiusMap_inverse M hM).1.injective
  have hk := Finset.card_image_of_injective A hi
  obtain ⟨E,hE,hm,hv,C,hC,H⟩ := normalized _ hG (A.image (mobiusMap M))
    (by omega) (Finset.mem_image.mpr ⟨p,hp,hpM⟩)
  obtain ⟨B,hB⟩ := characteristicChange F hF M hM hG
  have hb := (abs_nonneg _).trans (hB 1 le_rfl)
  have hn : 0 ≤ (A.card : ℝ) - 2 := by
    have : (3 : ℝ) ≤ A.card := by exact_mod_cast hA
    linarith
  have hl : 0 ≤ log (1+B) := log_nonneg (by linarith)
  refine ⟨E ∪ Icc 1 (exp 1), union_subset hE Icc_subset_Ici_self,
    hm.union measurableSet_Icc, measure_union_lt_top hv measure_Icc_lt_top,
    C + (A.card - (2 : ℝ))*B + C*log (1+B), by positivity, ?_⟩
  intro r hr hout
  have ht : 1 ≤ log r := by
    have he : exp 1 ≤ r := le_of_not_ge fun h => hout (.inr ⟨hr,h⟩)
    simpa using log_le_log (exp_pos 1) he
  have h := H r hr fun h => hout (.inl h)
  rw [hk, Finset.sum_image hi.injOn] at h
  have hs : (∑ a ∈ A, reducedCounting (mobiusMap M ∘ F) (mobiusMap M a) r) =
      ∑ a ∈ A, reducedCounting F a r :=
    Finset.sum_congr rfl fun a _ => congrFun (hcounts a).2.2 r
  rw [hs] at h
  exact transfer (unitBound F hr) (unitBound _ hr) ht hC hn (hB r hr) h

end Expected

theorem secondMainTheorem : Expected.secondMainTheorem := Expected.sphereEstimate

end FourVolumeAnalysis.Nevanlinna
