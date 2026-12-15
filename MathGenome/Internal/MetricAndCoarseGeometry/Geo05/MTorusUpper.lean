import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPeriodicApprox
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusLipEnergy
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MFieldEnergy
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusUpper
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Geo05

/-- Smooth approximation gives the upper relaxation bound for every periodic
Sobolev function and its distributional gradient. -/
theorem cheegerEnergy_le_fieldEnergy (F : PlaneNorm)
    [m : MetricSpace (Flat F)] [CompactSpace (Flat F)] [BorelSpace (Flat F)]
    [IsProbabilityMeasure (flatMeasure F)] (hm : m.toDist.dist = flatDist F)
    (f : TorusL2) (G : TorusVectorL2) (hG : HasDistributionalGradient f G) :
    cheegerEnergy (flatMeasure F) (flatL2Equiv F f) ≤ ENNReal.ofReal (fieldEnergy F G) ∧
      ENNReal.ofReal (fieldEnergy F G) < ⊤ := by
  obtain ⟨φ, u, V, hφ, hu, hV, hu_lim, hV_lim⟩ :=
    exists_smooth_periodic_approximation f G hG
  choose ψ W hψ _ hW henergy using
    fun n => smooth_periodic_gradient_energy F hm (φ n) (hφ n)
  have hu_eq (n : ℕ) : lipschitzToL2 (flatMeasure F) (ψ n) = flatL2Equiv F (u n) := by
    apply Lp.ext
    have hleft : (lipschitzToL2 (flatMeasure F) (ψ n) : Flat F → ℝ)
        =ᵐ[flatMeasure F] (ψ n).1 := by
      unfold lipschitzToL2 Specs.Geo05.MCheeger.lipschitzToL2Value
      exact MemLp.coeFn_toLp _
    have hright : (flatL2Equiv F (u n) : Flat F → ℝ)
        =ᵐ[flatMeasure F] u n ∘ (torusEquiv F).symm :=
      Lp.coeFn_compMeasurePreserving (u n) (measurePreserving_torusEquiv_symm F)
    rw [hψ n] at hleft
    have hcomp := (measurePreserving_torusEquiv_symm F).quasiMeasurePreserving.ae_eq_comp (hu n)
    exact hleft.trans (hcomp.symm.trans hright.symm)
  have hWV (n : ℕ) : W n = V n := by
    apply Lp.ext
    filter_upwards [hW n, ae_all_iff.mpr (hV n)] with x hxW hxV
    exact WithLp.ofLp_injective 2 (funext fun i => (hxW i).trans (hxV i).symm)
  have hψ_lim : Tendsto (fun n => lipschitzToL2 (flatMeasure F) (ψ n))
      atTop (𝓝 (flatL2Equiv F f)) := by
    rw [funext hu_eq]
    exact (flatL2Equiv F).continuous.continuousAt.tendsto.comp hu_lim
  have henergy_lim : Tendsto (fun n => lipschitzEnergy (flatMeasure F) (ψ n)) atTop
      (𝓝 (ENNReal.ofReal (fieldEnergy F G))) := by
    have hvalue (n : ℕ) : lipschitzEnergy (flatMeasure F) (ψ n) =
        ENNReal.ofReal (fieldEnergy F (V n)) := by
      rw [← hWV n]
      exact henergy n
    rw [funext hvalue]
    exact ENNReal.tendsto_ofReal ((fieldEnergy_continuous F).continuousAt.tendsto.comp hV_lim)
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  rw [← henergy_lim.liminf_eq]
  exact (iInf_le _ ψ).trans (iInf_le _ hψ_lim)

end Geo05
