import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedComplete
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSynthesis
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open P102.Specs.U3 (Euclidean Test WeakTempered)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.WeightedComplete
open Specs.JointAnalysis.AN11.D02_04
namespace JointAnalysis.AN11.D02_04

open private decay from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedComplete
open private profile from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries

private lemma homogeneous {d : ℕ} (w : Euclidean d → ℝ) (s : ℝ)
    {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) (F : Bool) (z : ℂ) (g : Family d) :
    mixed w s p q F (z • g) = ‖z‖ₑ * mixed w s p q F g := by
  cases F
  · change bSize w s p q (z • g) = ‖z‖ₑ * bSize w s p q g
    unfold bSize
    simp only [Pi.smul_apply, eLpNorm_const_smul, mul_left_comm (factor s _) ‖z‖ₑ,
      eLpNorm_const_mul_ennreal_of_pos hq]
  · change fSize w s p q (z • g) = ‖z‖ₑ * fSize w s p q g
    unfold fSize
    simp only [Pi.smul_apply, enorm_smul, mul_left_comm (factor s _) ‖z‖ₑ,
      eLpNorm_const_mul_ennreal_of_pos hq, eLpNorm_const_mul_ennreal_of_pos hp]

theorem quasiNorm : quasiNormType := by
  intro d hd a ha φ hφ w hw s p q hp hq F hF N S
  have mem (u) : u ∈ S ↔ N u < ∞ := by
    cases F <;> simp [S, N, mixed, Besov, TriebelLizorkin, ha, hφ, hw, hp, hq, hF]
  have sm (z : ℂ) (u) : N (z • u) = ‖z‖ₑ * N u := by
    have he : blockFun φ (z • u) = z • blockFun φ u := by funext j x; rfl
    unfold N
    rw [he, homogeneous w s hp hq]
  have tri (u v) : N (u+v) ^ power p q ≤ N u ^ power p q + N v ^ power p q := by
    have he : blockFun φ (u+v) = blockFun φ u + blockFun φ v := by funext j x; rfl
    unfold N
    rw [he]
    exact WeightedComplete.triangle w s hp hq F _ _
      (WeightedComplete.blocks_meas φ u _) (WeightedComplete.blocks_meas φ v _)
  refine ⟨mem, ?_, sm, tri, ?_, ?_⟩
  · intro u
    constructor
    · intro hu
      obtain ⟨R,_,H⟩ := decay ha hφ hw s hp hq F
      ext η
      have hz (j) : block φ j u η = 0 := by
        have h : ‖block φ j u η‖ ≤ ((2:ℝ)^j)⁻¹ * R η * (N u).toReal :=
          H u (hu.trans_lt ENNReal.zero_lt_top) j η
        simpa [hu] using h
      exact (WeightedSeries.resolution ha hφ u η).unique (by simp [hz])
    · rintro rfl
      have hz : (0 : ℂ) • (0 : WeakTempered d) = 0 := by
        ext η
        exact mul_zero (0 : ℂ)
      simpa only [hz, enorm_zero, zero_mul] using sm 0 0
  · intro u hu v hv
    apply (mem _).mpr
    rw [← ENNReal.rpow_lt_top_iff_of_pos (WeightedComplete.power_bounds hp hq).1]
    exact (tri u v).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(ENNReal.rpow_lt_top_iff_of_pos (WeightedComplete.power_bounds hp hq).1).mpr ((mem u).mp hu),
       (ENNReal.rpow_lt_top_iff_of_pos (WeightedComplete.power_bounds hp hq).1).mpr ((mem v).mp hv)⟩)
  · intro z u hu
    rw [mem, sm]
    exact ENNReal.mul_lt_top (by finiteness) ((mem u).mp hu)

theorem synthesis : synthesisType := by
  intro d hd a ha φ hφ w hw s p q hp hq F hF c C hc hC M N inputs
  have casesM (g : Family d) (hg : M g < ∞) :
      bSize w s p q g < ∞ ∨ (p < ∞ ∧ fSize w s p q g < ∞) := by
    cases F
    · exact Or.inl hg
    · exact Or.inr ⟨hF rfl, hg⟩
  have estimate := WeightedSynthesis.synthesis ha hφ hw s hp hq F
    (fun h => (hF h).ne) c C hc hC
  have series := WeightedSeries.synthesis ha hw s hp hq c C hc hC
  constructor
  · obtain ⟨K,hK,H⟩ := estimate φ (profile hφ)
    refine ⟨K,hK,?_⟩
    rintro u g ⟨hg,hu,hm⟩
    obtain ⟨f,hf⟩ := (series u g hg hu (casesM g hm)).1.2
    have hb : N f ≤ K * M g := H u g hg hu hm f (.inl hf)
    exact ⟨f,hf,hb.trans_lt (ENNReal.mul_lt_top hK hm),hb⟩
  · intro ψ hψ
    obtain ⟨K,hK,H⟩ := estimate ψ hψ
    refine ⟨K,hK,?_⟩
    rintro u g ⟨hg,hu,hm⟩
    obtain ⟨f,hf⟩ := ((series u g hg hu (casesM g hm)).2 ψ hψ).2
    have hb : N f ≤ K * M g := H u g hg hu hm f (.inr hf)
    exact ⟨f,hf,hb.trans_lt (ENNReal.mul_lt_top hK hm),hb⟩

theorem weightedModels : theoremType :=
  ⟨quasiNorm, WeightedComplete.blocks, WeightedSynthesis.independence,
    WeightedSynthesis.kernels, synthesis⟩

end JointAnalysis.AN11.D02_04
