import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.RankMultiplier
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.RankFiber
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C06_01
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace

open Set
open Specs.D04.C01.EuclideanInterfaces.Model

namespace FourVolumeAnalysis.AN02

private theorem extendFromRange {n m : ℕ} (A : E n →L[ℝ] E m) (B : E n →L[ℝ] ℝ)
    (h : ∀ x, A x = 0 → B x = 0) :
    ∃ L : E m →L[ℝ] ℝ, B = L.comp A := by
  let D := A.toLinearMap
  have hk : LinearMap.ker D ≤ LinearMap.ker B.toLinearMap := fun x hx => h x hx
  let q := (LinearMap.ker D).liftQ B.toLinearMap hk
  let b := q.comp D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := b.exists_extend
  refine ⟨L.toContinuousLinearMap, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  let y : LinearMap.range D := ⟨D x, x, rfl⟩
  change B x = (L.comp (LinearMap.range D).subtype) y
  rw [hL]
  exact (congrArg q (D.quotKerEquivRange_symm_apply_image x y.property)).symm

theorem rankMultiplier : Specs.FourVolumeAnalysis.AN02.rankMultiplier := by
  intro n m U f G a c k hU hf hG ha hc hk he
  obtain ⟨_, Φ, J, V, θ, π, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    velocities, _⟩ := rankFiber U G a c k hU hG ha hc hk
  apply extendFromRange
  intro v hv
  obtain ⟨γ, h0, _, hd, hs⟩ := (velocities v).mp hv
  have df := (hf.contDiffAt (hU.mem_nhds ha)).differentiableAt (by decide)
  exact feasible_curve_stationary df.hasFDerivAt he h0 hd hs

theorem multiplier_eqOn_range : Specs.FourVolumeAnalysis.AN02.multiplier_eqOn_range := by
  intro n m f G a L₁ L₂ h₁ h₂ y hy
  obtain ⟨x, rfl⟩ := hy
  exact DFunLike.congr_fun (h₁.symm.trans h₂) x

end FourVolumeAnalysis.AN02
