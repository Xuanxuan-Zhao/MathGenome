import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D01_02
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set
open scoped ContDiff

namespace FourVolumeAnalysis.AN02

theorem implicit_function_finite_dimensional :
    Specs.FourVolumeAnalysis.AN02.implicit_function_finite_dimensional := by
  intro p q r hr G W a b c hW hab hG hc hbij
  let H := fun z => G z - c
  have hH : ContDiffOn ℝ r H W := hG.sub contDiffOn_const
  have hzero : H (a, b) = 0 := sub_eq_zero.mpr hc
  have hinv : ((fderiv ℝ H (a, b)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))).IsInvertible := by
    simp only [H, fderiv_sub_const]
    let L := (fderiv ℝ G (a, b)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)))
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩
  obtain ⟨A, B, φ, hA, hB, ha, hb, hsub, hbase, hmap, _, hgraph, hder, hreg⟩ :=
    implicit_function H a b W (hW.mem_nhds hab) (hH.of_le hr) hzero hinv
  have graph : ∀ x ∈ A, ∀ y ∈ B, G (x, y) = c ↔ y = φ x := by
    simpa only [H, sub_eq_zero] using hgraph
  refine ⟨A, B, φ, hA, hB, ha, hb, hsub, hbase, hmap, hreg r (hH.mono hsub),
    graph, ?_, ?_⟩
  · intro ψ hψ hsol x hx
    exact (graph x hx _ (hψ hx)).mp (hsol x hx)
  · simpa only [H, fderiv_sub_const] using hder

end FourVolumeAnalysis.AN02
