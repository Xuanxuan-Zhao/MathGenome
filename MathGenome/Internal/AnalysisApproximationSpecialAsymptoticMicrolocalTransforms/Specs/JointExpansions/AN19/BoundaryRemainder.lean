import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BoundaryJets

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.BoundaryRemainder
open Flat Transmission BoundaryJets
variable {n : ℕ}

/-- The remainder after subtracting the first K inward Taylor coefficients. -/
def rest (p : Sym (n+1)) (K : ℕ) (y η : E n) (t τ : ℝ) : ℂ :=
  p (point y t, point η τ) -
    ∑ j ∈ Finset.range K, (t : ℂ)^j / j.factorial * jet p j η τ y

def product (p : Sym (n+1)) (u : E (n+1) → ℂ) (x ξ : E (n+1)) : ℂ :=
  p (x,ξ) * fourier (ePlus (rPlus u)) ξ

def normal (f : E (n+1) → ℂ) (ξ : E (n+1)) :=
  fderiv ℝ f ξ (EuclideanSpace.single (Fin.last n) (1 : ℝ))

/-- N normal integrations, for arbitrary smooth compact frequency cutoffs. -/
def Expected.integrations : Prop :=
  ∀ {n : ℕ} (m : ℤ) (q : Sym (n+1)) (u : E (n+1) → ℂ),
    IsClosedSymbol m q → compactSmoothUpTo u →
    ∀ a N : ℕ, max (m + a) 0 + 2 < (N : ℤ) →
    ∀ x ∈ Xclosed n,
      Integrable (fun ξ => rho ξ ^ a * ‖normal^[N] (product q u x) ξ‖) ∧
      ∀ χ, FrequencyCutoff χ →
        Tendsto (fun ε : ℝ => (-Complex.I * (x (Fin.last n) : ℂ))^N *
          inverseFourier (fun ξ => product q u x ξ * χ (ε • ξ)) x)
          (𝓝[>] 0) (𝓝 (inverseFourier (normal^[N] (product q u x)) x))

def Expected.estimate : Prop :=
  ∀ {n : ℕ} (m : ℤ) (p : Sym (n+1)) (u : E (n+1) → ℂ),
    IsClosedSymbol m p → compactSmoothUpTo u →
    ∀ a N K : ℕ, max (m + a) 0 + 2 < (N : ℤ) → N + a + 1 < K →
    ∃ v : E (n+1) → ℂ, ContDiff ℝ a v ∧
      (∀ y : E n, ∀ j ≤ a, iteratedFDeriv ℝ j v (point y 0) = 0) ∧
      (∀ S : Set (E n), IsCompact S → ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ S, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ j ≤ a,
          ‖iteratedFDeriv ℝ j v (point y t)‖ ≤ C * t^(K-N-a)) ∧
      ∀ χ, FrequencyCutoff χ → ∀ y : E n, ∀ t : ℝ, 0 < t →
        Tendsto (fun ε : ℝ => inverseFourier (fun ξ =>
          rest p K y (WithLp.toLp 2 (fun i : Fin n => ξ i.castSucc)) t (ξ (Fin.last n)) *
            fourier (ePlus (rPlus u)) ξ * χ (ε • ξ)) (point y t))
          (𝓝[>] 0) (𝓝 (v (point y t)))

end JointExpansions.AN19.BoundaryRemainder
