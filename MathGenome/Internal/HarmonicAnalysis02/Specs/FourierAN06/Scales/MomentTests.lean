import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TemperedMultipliers
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! The moment tests and polynomial quotient of AN06-D04-05. -/

open MeasureTheory
open scoped Topology
universe u

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier

noncomputable section

def monomialType : Type := ∀ {d : ℕ}, (Fin d → ℕ) → Euclidean d → ℂ

/-- The coordinate monomial associated to a multi-index. -/
def monomial : monomialType :=
  fun α x => ∏ i, (x i : ℂ) ^ α i

private theorem monomial_hasTemperateGrowth {d : ℕ} (α : Fin d → ℕ) :
    (monomial α).HasTemperateGrowth := by
  classical
  have h (i : Fin d) :
      (fun x : Euclidean d => (x i : ℂ) ^ α i).HasTemperateGrowth := by
    let coordinate : Euclidean d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    simpa only [Pi.pow_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
      using! ((Complex.ofRealCLM.comp coordinate).hasTemperateGrowth).fun_pow (α i)
  have hprod (s : Finset (Fin d)) :
      (fun x : Euclidean d => ∏ i ∈ s, (x i : ℂ) ^ α i).HasTemperateGrowth := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using Function.HasTemperateGrowth.const (1 : ℂ)
    | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using! (h i).fun_mul ih
  exact hprod Finset.univ

def monomialDistributionType : Type :=
  ∀ {d : ℕ}, (Fin d → ℕ) → Tempered.Distribution d

/-- The regular distribution given by a monomial under the bilinear pairing. -/
def monomialDistribution : monomialDistributionType :=
  fun α => Tempered.regularFunction (monomial_hasTemperateGrowth α)

def momentTestsType : Type := (d : ℕ) → Submodule ℂ (Schwartz d)

/-- The submodule of Schwartz tests with all moments zero, with its inherited topology. -/
def momentTests : momentTestsType :=
  fun d => ⨅ α : Fin d → ℕ, (monomialDistribution α).ker

def polynomialsType : Type := (d : ℕ) → Submodule ℂ (Tempered.Distribution d)

/-- The submodule of polynomial distributions. The span consists of finite linear combinations. -/
def polynomials : polynomialsType :=
  fun d => Submodule.span ℂ (Set.range (monomialDistribution (d := d)))

def polynomialQuotientType : Type 1 := ℕ → Type

/-- Tempered distributions modulo the polynomial distributions. -/
abbrev PolynomialQuotient : polynomialQuotientType :=
  fun d => Tempered.Distribution d ⧸ polynomials d

def momentDualType : Type 1 := ℕ → Type

/-- The continuous complex-linear dual of the moment tests with pointwise convergence. -/
abbrev MomentDual : momentDualType := fun d => momentTests d →Lₚₜ[ℂ] ℂ

def restrictType : Type := (d : ℕ) → Tempered.Distribution d →L[ℂ] MomentDual d

/-- Restrict a tempered distribution by precomposing with the inclusion of the moment tests. -/
def restrict : restrictType :=
  fun d => PointwiseConvergenceCLM.precomp ℂ (momentTests d).subtypeL

def monomialDistributionApplyType : Prop :=
  ∀ {d : ℕ} (α : Fin d → ℕ) (u : Schwartz d),
    monomialDistribution α u = ∫ x, monomial α x * u x ∂volume

def memMomentTestsType : Prop :=
  ∀ {d : ℕ} (u : Schwartz d), u ∈ momentTests d ↔
    ∀ α : Fin d → ℕ, (∫ x, monomial α x * u x ∂volume) = 0

def memPolynomialsType : Prop :=
  ∀ {d : ℕ} (T : Tempered.Distribution d), T ∈ polynomials d ↔
    ∃ (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ), ∀ u : Schwartz d,
      T u = ∫ x, (∑ α ∈ s, c α * monomial α x) * u x ∂volume

def restrictApplyType : Prop :=
  ∀ {d : ℕ} (T : Tempered.Distribution d) (u : momentTests d),
    restrict d T u = T (u : Schwartz d)

def tendstoMomentDualType : Prop :=
  ∀ {d : ℕ} {ι : Type u} {l : Filter ι} {T : ι → MomentDual d} {S : MomentDual d},
    Filter.Tendsto T l (𝓝 S) ↔
      ∀ u : momentTests d, Filter.Tendsto (fun i => T i u) l (𝓝 (S u))

end

end Specs.FourierAN06.Scales
