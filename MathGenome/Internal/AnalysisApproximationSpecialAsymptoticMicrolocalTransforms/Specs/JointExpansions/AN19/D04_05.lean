import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PoissonMass
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_01

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Flat

def solvesMass {n : ℕ} (k : ℝ) (T : ySpace n ≃L[ℂ] ySpace n)
    (a : E n → ℂ) (u : H1 n) : Prop :=
  (∃ S, representsSlices u S ∧ ⇑(T (S 0)) =ᵐ[volume] a) ∧
  ∀ φ : E (n+1) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ X n → massForm k u φ = 0

def Expected.massDirichlet : Prop :=
  ∀ (n : ℕ) (k : ℝ), 0 < k →
  ∃ T : ySpace n ≃L[ℂ] ySpace n, isYTransform T ∧
  ∀ (f : SobolevSpace n (1/2)) (a : E n → ℂ), isSobolevRepresentative (1/2) f.val a →
  ∃ (u : H1 n) (S W N : ℝ → ySpace n),
    solvesMass k T a u ∧ (∀ v, solvesMass k T a v → v = u) ∧
    representsSlices u S ∧
    (∀ t, 0 ≤ t → ⇑(T (S t)) =ᵐ[volume] massProfile k a t) ∧
    ContinuousOn W (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → ⇑(W t) =ᵐ[volume] sobolevWeight (1/2) (massProfile k a t)) ∧
    hasYTransform T (u.val.2 (Fin.last n)) (fun η t => -massProfile k (massFlux k a) t η) ∧
    ContinuousOn N (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → ⇑(N t) =ᵐ[volume] sobolevWeight (-(1/2)) (massProfile k (massFlux k a) t)) ∧
    (∃ g : SobolevSpace n (-(1/2)), isSobolevRepresentative (-(1/2)) g.val (massFlux k a)) ∧
    massGreen k u (massFlux k a)

def Expected.massSymbol : Prop :=
  ∀ (n : ℕ) (k : ℝ), 0 < k →
    PrincipalHomogeneous (Set.univ : Set (E n)) 1
      (fun z => (massRoot k z.2 : ℂ)) (fun z => (‖z.2‖ : ℂ))

def Expected.massPoint : Prop :=
  ∀ (k : ℝ), 0 < k → ∀ (a : E 0 → ℂ) (η : E 0),
    η = 0 ∧ massFlux k a η = k • a η ∧
    ∀ t, massProfile k a t η = Real.exp (-k * t) • a η

def Expected.halfLineODE : Prop :=
  ∀ (k : ℝ), 0 < k → ∀ c : ℂ,
    let u := fun t : ℝ => Real.exp (-k*t) • c
    u 0 = c ∧ -deriv u 0 = k • c ∧
    ∀ t, -deriv (deriv u) t + (k : ℂ)^2 * u t = 0

end JointExpansions.AN19.Flat
