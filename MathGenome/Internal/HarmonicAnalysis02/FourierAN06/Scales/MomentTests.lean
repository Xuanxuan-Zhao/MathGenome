import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MomentTests
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The moment tests and polynomial distributions used in the homogeneous scales. -/

open MeasureTheory
open scoped Topology

namespace FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

abbrev monomial {d : ℕ} (α : Fin d → ℕ) : Euclidean d → ℂ :=
  Specs.FourierAN06.Scales.monomial α

abbrev monomialDistribution {d : ℕ} (α : Fin d → ℕ) : Tempered.Distribution d :=
  Specs.FourierAN06.Scales.monomialDistribution α

abbrev momentTests (d : ℕ) : Submodule ℂ (Schwartz d) :=
  Specs.FourierAN06.Scales.momentTests d

abbrev polynomials (d : ℕ) : Submodule ℂ (Tempered.Distribution d) :=
  Specs.FourierAN06.Scales.polynomials d

abbrev PolynomialQuotient (d : ℕ) : Type := Tempered.Distribution d ⧸ polynomials d

abbrev MomentDual (d : ℕ) : Type := momentTests d →Lₚₜ[ℂ] ℂ

abbrev restrict (d : ℕ) : Tempered.Distribution d →L[ℂ] MomentDual d :=
  Specs.FourierAN06.Scales.restrict d

open private monomial_hasTemperateGrowth from MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MomentTests

variable {d : ℕ}

@[simp]
theorem monomialDistribution_apply (α : Fin d → ℕ) (u : Schwartz d) :
    monomialDistribution α u = ∫ x, monomial α x * u x ∂volume := by
  change (∫ x, u x * monomial α x ∂volume) = _
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm (u x) (monomial α x))

theorem mem_momentTests_iff (u : Schwartz d) :
    u ∈ momentTests d ↔ ∀ α : Fin d → ℕ, (∫ x, monomial α x * u x ∂volume) = 0 := by
  change u ∈ (⨅ α : Fin d → ℕ, (monomialDistribution α).ker) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ α : Fin d → ℕ, monomialDistribution α u = 0) ↔ _
  simp only [monomialDistribution_apply]

/-- Multiplying a Schwartz test by a coordinate monomial gives an integrable function. -/
theorem integrable_monomial_mul (α : Fin d → ℕ) (u : Schwartz d) :
    Integrable (fun x => monomial α x * u x) volume := by
  let v := SchwartzMap.smulLeftCLM ℂ (monomial α) u
  have hv : (v : Euclidean d → ℂ) = fun x => monomial α x * u x := by
    funext x
    exact SchwartzMap.smulLeftCLM_apply_apply (monomial_hasTemperateGrowth α) u x
  rw [← hv]
  exact v.integrable

private theorem polynomialSum_apply (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ)
    (u : Schwartz d) :
    (∑ α ∈ s, c α • monomialDistribution α) u =
      ∫ x, (∑ α ∈ s, c α * monomial α x) * u x ∂volume := by
  calc
    _ = ∑ α ∈ s, c α * (∫ x, monomial α x * u x ∂volume) := by
      simp only [sum_apply, smul_apply, smul_eq_mul,
        monomialDistribution_apply]
    _ = ∫ x, ∑ α ∈ s, c α * (monomial α x * u x) ∂volume := by
      rw [integral_finsetSum s]
      · simp_rw [integral_const_mul]
      · intro α _
        exact (integrable_monomial_mul α u).const_mul (c α)
    _ = _ := by simp_rw [Finset.sum_mul, mul_assoc]

/-- Membership means representation by an ordinary polynomial under the bilinear pairing. -/
theorem mem_polynomials_iff (T : Tempered.Distribution d) :
    T ∈ polynomials d ↔
      ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ), ∀ u : Schwartz d,
        T u = ∫ x, (∑ α ∈ s, c α * monomial α x) * u x ∂volume := by
  classical
  change T ∈ Submodule.span ℂ (Set.range (monomialDistribution (d := d))) ↔ _
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    have hsum : ∑ α ∈ c.support, c α • monomialDistribution α = T := hc
    exact ⟨c.support, c, fun u => hsum ▸ polynomialSum_apply c.support c u⟩
  · rintro ⟨s, c, h⟩
    have ht : T = ∑ α ∈ s, c α • monomialDistribution α :=
      DFunLike.ext _ _ fun u => (h u).trans (polynomialSum_apply s c u).symm
    rw [ht]
    exact Submodule.sum_mem _ fun α _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self α))

@[simp]
theorem restrict_apply (T : Tempered.Distribution d) (u : momentTests d) :
    restrict d T u = T (u : Schwartz d) := rfl

theorem tendsto_momentDual_iff {ι : Type*} {l : Filter ι}
    {T : ι → MomentDual d} {S : MomentDual d} :
    Filter.Tendsto T l (𝓝 S) ↔
      ∀ u : momentTests d, Filter.Tendsto (fun i => T i u) l (𝓝 (S u)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto

end

end FourierAN06.Scales
