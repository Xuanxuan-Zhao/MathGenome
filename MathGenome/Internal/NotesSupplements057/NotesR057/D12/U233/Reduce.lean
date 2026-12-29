import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U233.Reduce
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch21.SymmetricConverse
import Mathlib.FieldTheory.RatFunc.Basic

open D12Complex D12Complex.SymmetricCoefficientData Filter
open scoped Topology

namespace NotesR057.D12.U233

/-- R057-D12-233. Cancellation preserves the coefficient identity even
where the original fraction had a removable singularity. -/
theorem reducedCoefficient : Specs.NotesR057.D12.U233.reducedCoefficientType := by
  intro E d B hB hg k _hk
  obtain ⟨A, Q, hQ, he, _⟩ := SymmetricCoefficients.rational_values E d B hB hg k
  let f : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) A /
    algebraMap (Polynomial ℂ) (RatFunc ℂ) Q
  have cross : f.num * Q = A * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr rfl
  refine ⟨f.num, f.denom, f.isCoprime_num_denom, f.denom_ne_zero, ?_⟩
  intro a ha
  let c := fun z : ℂ => coefficient B k (sphereFinite z)
  have ordinary : ∀ᶠ z in 𝓝 a, sphereFinite z ∉ E :=
    (E.finite_toSet.isClosed.preimage continuous_sphereFinite).isOpen_compl.mem_nhds ha
  have nearby : (fun z => f.denom.eval z * c z) =ᶠ[𝓝[≠] a] (fun z => f.num.eval z) := by
    filter_upwards [ordinary.filter_mono nhdsWithin_le_nhds,
      (Polynomial.eventually_eval_ne_zero_cofinite hQ).filter_mono
        (nhdsNE_le_cofinite a)] with z hz hn
    have old : Q.eval z * c z = A.eval z :=
      SymmetricConverse.cleared_coefficient hB k A Q hQ he z hz
    have h := congrArg (Polynomial.eval z) cross
    rw [Polynomial.eval_mul, Polynomial.eval_mul, ← old] at h
    apply mul_right_cancel₀ hn
    rw [h]
    ac_rfl
  have hc : ContinuousAt c a :=
    (SymmetricCoefficients.differentiable_finite hB k ha).continuousAt
  have identity : f.denom.eval a * c a = f.num.eval a :=
    tendsto_nhds_unique
      ((f.denom.continuous.continuousAt.mul hc).tendsto.mono_left nhdsWithin_le_nhds)
      ((f.num.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' nearby.symm)
  refine ⟨?_, identity⟩
  intro hz
  obtain ⟨U, V, hbez⟩ := f.isCoprime_num_denom
  have h := congrArg (Polynomial.eval a) hbez
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    ← identity, hz, zero_mul, mul_zero, add_zero] at h
  exact zero_ne_one h

end NotesR057.D12.U233
