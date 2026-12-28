import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.ReducedFinite
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ProximityEstimate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_06

open Set MeasureTheory D12Complex D12Complex.LocalQuotientsArithmetic
namespace FourVolumeAnalysis.Nevanlinna
open private unitBound from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_05

private lemma combineReduced {q t n m b d z l c p u k x : ℝ}
    (h₁ : q * t ≤ m + n + b)
    (h₂ : m ≤ d - z + l + c)
    (h₃ : d ≤ t + p + u)
    (h₄ : n - x ≤ z)
    (h₅ : l + u + (b + c) ≤ k) :
    (q - 1) * t ≤ x + p + k := by
  linarith

namespace Expected

private lemma zeroShift (F : Map) (hF : NonconstantMap F) :
    meromorphicSub F (fun _ => sphereFinite 0) = F := by
  funext z
  simp only [meromorphicSub, D12Complex.LocalQuotientsArithmetic.sub, Pi.sub_def,
    scalarFinitePart, finiteCoordinate_sphereFinite, sub_zero]
  exact (scalar_eq_fill univ F hF.1 (mem_univ z)).symm

open Real

private lemma finiteEstimate : reducedFinite := by
  classical
  intro F hF A _
  choose B hB using Nevanlinna.firstMainTheorem F hF
  obtain ⟨c, hc⟩ := Nevanlinna.ProximityEstimate.sumBound F hF A
  obtain ⟨K, hK⟩ := Nevanlinna.exceptionalLogDerivative F hF
  obtain ⟨E, hE, hm, hv, H⟩ := hK (insert 0 A)
  let b := ∑ a ∈ A, B a
  let L := ∑ a ∈ A, K a
  have hL : 0 ≤ L := Finset.sum_nonneg fun a ha => (H a (Finset.mem_insert_of_mem ha)).1.le
  obtain ⟨hk, hzero⟩ := H 0 (Finset.mem_insert_self _ _)
  refine ⟨E ∪ Icc 1 (exp 1), union_subset hE Icc_subset_Ici_self,
    hm.union measurableSet_Icc, measure_union_lt_top hv measure_Icc_lt_top,
    L + K 0 + |b + c|, by positivity, ?_⟩
  intro r hr hout
  have he : r ∉ E := fun h => hout (.inl h)
  let S := log (1 + characteristic F r) + log r
  have hs : 1 ≤ S := by
    have h : exp 1 ≤ r := le_of_not_ge fun h => hout (.inr ⟨hr,h⟩)
    have hy : 1 ≤ log r := by simpa using log_le_log (exp_pos 1) h
    exact hy.trans (le_add_of_nonneg_left (log_nonneg (unitBound F hr)))
  let m := fun a : ℂ => proximity (meromorphicInv (meromorphicSub F (fun _ => sphereFinite a))) r
  let n := fun a : ℂ => counting F (sphereFinite a) r
  let l := fun a : ℂ => proximity (meromorphicDiv (derivative F)
    (meromorphicSub F (fun _ => sphereFinite a))) r
  have hfirst : (A.card : ℝ) * characteristic F r ≤
      (∑ a ∈ A, m a) + (∑ a ∈ A, n a) + b := by
    have h := Finset.sum_le_sum (s := A) (fun a _ =>
      show characteristic F r ≤ m a + n a + B a from by
        unfold m n
        linarith only [(abs_le.mp (hB a r hr)).1])
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, b] using h
  have hex := Nevanlinna.Ramification.excess F hF A r hr
  rw [Finset.sum_sub_distrib] at hex
  refine combineReduced hfirst (hc r hr) (Nevanlinna.ProximityEstimate.derivativeBound F hF r hr) hex ?_
  have hl : (∑ a ∈ A, l a) ≤ L * S := by
    unfold L
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha => (le_abs_self _).trans
      ((H a (Finset.mem_insert_of_mem ha)).2 r hr he)
  have hu := hzero r hr he
  rw [zeroShift F hF] at hu
  have hb := (le_abs_self (b+c)).trans (le_mul_of_one_le_right (abs_nonneg _) hs)
  change (∑ a ∈ A, l a) + _ + (b + c) ≤ (L + K 0 + |b + c|) * S
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add hl ((le_abs_self _).trans hu)) hb

end Expected

theorem reducedFinite : Expected.reducedFinite := Expected.finiteEstimate

end FourVolumeAnalysis.Nevanlinna
