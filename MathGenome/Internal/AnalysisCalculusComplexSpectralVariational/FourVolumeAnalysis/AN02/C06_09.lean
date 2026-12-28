import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_01
import MathGenome.Internal.MultivariableAnalysis.D04.C05.CriticalCone
import MathGenome.Internal.MultivariableAnalysis.D04.C05.LagrangeMultipliers
import Batteries.Tactic.OpenPrivate

noncomputable section
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C05.ActiveConstraintCoordinates
open Specs.D04.C05.ActiveConstraints
open D04.LagrangeMultipliers (covector_coordinates)
open private D04.extended_sum from MathGenome.Internal.MultivariableAnalysis.D04.C05.ActiveConstraints

namespace FourVolumeAnalysis.AN02

private theorem rowExpansion {n q : ℕ} {g : E n → E q} {a : E n}
    (hg : DifferentiableAt ℝ g a) (ℓ : E q →L[ℝ] ℝ) (v : E n) :
    ℓ (fderiv ℝ g a v) =
      ∑ j, ℓ (standardBasis q j) * fderiv ℝ (fun x => g x j) a v := by
  rw [covector_coordinates]
  apply Finset.sum_congr rfl
  intro j _
  have hcomp := ((PiLp.hasFDerivAt_apply 2 (g a) j).comp a hg.hasFDerivAt).fderiv
  have he : fderiv ℝ (fun x => g x j) a = _ := hcomp
  rw [he]
  rfl

theorem active_minimum : Specs.FourVolumeAnalysis.AN02.active_minimum := by
  intro n q s U f g h c a hU hf hg hh hi hm
  have dg := (hg.contDiffAt (hU.mem_nhds hm.1.1)).differentiableAt (by norm_num)
  have F := (finite_iff_crOn 1 U f hU).mp hf
  have G := (finite_iff_crOn 1 U g hU).mp hg
  have H := (finite_iff_crOn 1 U h hU).mp hh
  obtain ⟨⟨l, μ⟩, hp, hu⟩ := D04.active_constraints_minimum U f g h c a hU F G H hi hm
  let ℓ := ((standardBasis q).constr ℝ l).toContinuousLinearMap
  have hl (j : Fin q) : ℓ (standardBasis q j) = l j := by simp [ℓ]
  have he := D04.active_constraints_extension U f g h a (l, μ) hU hm.1.1 F G H hp
  refine ⟨(ℓ, μ), ⟨hp.1, ?_, he.2.1⟩, ?_⟩
  · intro v
    simp only [rowExpansion dg ℓ v, hl]
    exact hp.2 v
  · rintro ⟨m, ν⟩ ⟨hs, hm', _⟩
    have e := hu ((fun j => m (standardBasis q j)), ν) ⟨hs, fun v => by
      have hv := hm' v
      dsimp only at hv
      rw [rowExpansion dg m v] at hv
      exact hv⟩
    have hν : ν = μ := congrArg Prod.snd e
    refine Prod.ext ?_ hν
    change m = ℓ
    apply ContinuousLinearMap.ext
    intro y
    rw [covector_coordinates m, covector_coordinates ℓ]
    apply Finset.sum_congr rfl
    intro j _
    rw [hl]
    exact congrArg (· * y j) (congrFun (congrArg Prod.fst e) j)

theorem critical_tests : Specs.FourVolumeAnalysis.AN02.critical_tests := by
  intro n q s U f g h c a ℓ μ hU hf hg hh ha hi hs hm
  let l := fun j => ℓ (standardBasis q j)
  have dg := (hg.contDiffAt (hU.mem_nhds ha.1)).differentiableAt (by norm_num)
  have hp : MultiplierEquation f g h a (l, μ) := by
    refine ⟨hs, fun v => ?_⟩
    have e := hm v
    rw [rowExpansion dg ℓ v] at e
    exact e
  have he := D04.active_constraints_extension U f g h a (l, μ) hU ha.1
    ((finite_iff_crOn 1 U f hU).mp (hf.of_le (by norm_num)))
    ((finite_iff_crOn 1 U g hU).mp (hg.of_le (by norm_num)))
    ((finite_iff_crOn 1 U h hU).mp (hh.of_le (by norm_num))) hp
  have F := (finite_iff_crOn 2 U f hU).mp hf
  have G := (finite_iff_crOn 2 U g hU).mp hg
  have H := (finite_iff_crOn 2 U h hU).mp hh
  have hL : (fun x => f x - ℓ (g x) - ∑ i : Active h a, μ i * h x i.val) =
      lagrangian f g h l (extendMultiplier h a μ) := by
    funext x
    unfold lagrangian
    rw [covector_coordinates ℓ, D04.extended_sum h a μ (fun i => h x i)]
  dsimp only
  rw [hL]
  exact ⟨D04.critical_cone_necessary U f g h c a l (extendMultiplier h a μ)
    hU F G H hi he.1 he.2.1 he.2.2.2.1,
    D04.critical_cone_sufficient U f g h c a l (extendMultiplier h a μ)
    hU F G H ha hi he.1 he.2.1 he.2.2.2.1⟩

end FourVolumeAnalysis.AN02
