import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.ZeroFreeFactors
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyFactors
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.H2Limits
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyFactorization

noncomputable section
open MeasureTheory ExpandedFA.PartIV
open ExpandedFA.PartIV.HardyDisk hiding Disk disk Circle
namespace FourVolumeAnalysis.AN04.ZeroFreeFactors
open HardySpec HardyFactorsSpec

def Cyclic : ZeroFreeFactorsSpec.CyclicType := ZeroFreeFactorsSpec.Cyclic

theorem cyclic_of_outer (a : H2) (ha : IsOuter a) :
    Cyclic (fun z : Disk => eval a z) := by
  obtain ⟨E, he, _, hr, hn, _⟩ := RadialParseval.model
  let V := Submodule.span ℂ (Set.range (fun n : ℕ => (shift^[n]) a))
  have him : V.map E = Submodule.span ℂ
      (Set.range (fun n : ℕ => fun z : Disk => z.val ^ n * eval a z)) := by
    unfold V
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext n z
    exact (he _ z).trans (Beurling.iterate_evaluation n a z z.property)
  unfold Cyclic ZeroFreeFactorsSpec.Cyclic
  dsimp only
  rw [← him, ← hr]
  constructor
  · rintro _ ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩
  rintro _ ⟨b, rfl⟩ ε hε
  have hb : b ∈ V.topologicalClosure := by
    change V.topologicalClosure = ⊤ at ha
    rw [ha]
    exact Submodule.mem_top
  obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp
    (show b ∈ closure (V : Set H2) from hb) ε hε
  refine ⟨E d, ⟨d, hd, rfl⟩, ?_⟩
  rw [← map_sub, hn, ← dist_eq_norm]
  exact hdist

theorem factorization : ZeroFreeFactorsSpec.factorization := by
  intro f hf hfree
  obtain ⟨E, he, _, hr, _, _⟩ := RadialParseval.model
  rw [← hr] at hf
  obtain ⟨b, rfl⟩ := hf
  have hb : b ≠ 0 := by
    intro h
    apply hfree ⟨0, HardyFactorization.zero_mem_disk⟩
    rw [h, map_zero]
    rfl
  have ha := H2Limits.boundary_limits (E b) b (he b)
  obtain ⟨i, o, hi, ho, hp, hform⟩ :=
    HardyInnerOuter.factorization b hb 1 norm_one
  have hifree : HardyFactorization.ZeroFree i := by
    intro z hz h
    apply hfree ⟨z, hz⟩
    rw [he, hp z hz, h, zero_mul]
  obtain ⟨⟨μ, c⟩, ⟨hμ, hc, hiμ⟩, _⟩ :=
    HardyFactorization.zero_free_representation i hi hifree
  obtain ⟨s, hs, _, hsμ⟩ := HardyFactorization.singular_converse μ hμ 1 norm_one
  have es : (fun z : Disk => singular μ z) = E s := by
    funext z
    exact (hsμ z.property).symm.trans (he s z).symm
  have eo : (fun z : Disk => outerOf (E b) z) = E o := by
    funext z
    rw [he, hform z.property, HardyLogModulus.exponentialFactor, one_mul]
    apply congrArg Complex.exp
    apply integral_congr_ae
    filter_upwards [ha] with t ht
    simp only [ht.1, HardyLogModulus.boundaryLog]
  refine ⟨μ, c, ?_⟩
  dsimp only
  rw [es, eo]
  have hmem (x : H2) : E x ∈ Hp 2 := by
    rw [← hr]
    exact ⟨x, rfl⟩
  refine ⟨hμ, hc, ?_, ⟨(hmem s).2.1, ?_⟩, ?_, hmem o, ?_, ?_⟩
  · intro z
    rw [congrFun es z, congrFun eo z, he, hp z z.property, hiμ z.property, he, hsμ z.property, he]
    simp [HardyFactorization.singularFactor]
  · obtain ⟨C, hC⟩ := hs.1
    exact ⟨C, fun z => (he s z).symm ▸ hC z z.property⟩
  · filter_upwards [H2Limits.boundary_limits (E s) s (he s), hs.2] with t ht hu
    exact congrArg norm ht.1 |>.trans hu
  · rw [show E o = fun z : Disk => eval o z from funext (he o)]
    exact cyclic_of_outer o ho
  · obtain ⟨_, _, p, hpf, hmod, _⟩ :=
      HardyLogModulus.factor_construction b hb 1 norm_one
    have hop := evaluation_injective o p (hform.trans hpf.symm)
    subst p
    filter_upwards [ha, H2Limits.boundary_limits (E o) o (he o), hmod] with t ht hu hm
    rw [ht.1, hu.1]
    exact hm

end FourVolumeAnalysis.AN04.ZeroFreeFactors
