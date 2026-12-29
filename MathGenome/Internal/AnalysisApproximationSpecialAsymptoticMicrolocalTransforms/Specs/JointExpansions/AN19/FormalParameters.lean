import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AlgebraicData
import Mathlib.RingTheory.MvPowerSeries.Equiv

noncomputable section
open FourVolumes.AN05
namespace JointExpansions.AN19.ParameterSpec
open AlgebraicSpec
variable {n m k : ℕ} (p : affinePoint n) (e : Fin n ≃ Fin m ⊕ Fin k)
  (g : Fin k → affinePolynomials n)

/-- Both blocks are increments from the given point. -/
def system (y : Cn m × Cn k) : Cn k :=
  fun j => MvPolynomial.eval (fun i => p.1 i + Sum.elim y.1 y.2 (e i)) (g j)

def coordinates : Prop :=
  ∃ V : Set (Cn m), ∃ W : Set (Cn k), ∃ f : Cn m → Cn k,
    0 ∈ V ∧ 0 ∈ W ∧ IsOpen W ∧ HolomorphicMapOn f V ∧ f 0 = 0 ∧
    Set.MapsTo f V W ∧ ∀ z ∈ V, ∀ w ∈ W, system p e g (z,w) = 0 ↔ w = f z

def polyMap : affinePolynomials n →+* algebraicLocal p :=
  (Ideal.Quotient.mk _).comp (algebraMap _ (ambientLocal p.1))

def params : affinePolynomials m →+* algebraicLocal p :=
  MvPolynomial.eval₂Hom (algebraicConstants p) fun j =>
    let i := e.symm (.inl j)
    polyMap p (MvPolynomial.X i - MvPolynomial.C (p.1 i))

def algIdeal := (IsLocalRing.maximalIdeal (ambientLocal p.1)).map
  (Ideal.Quotient.mk (localEquations p))

def anIdeal := (RingHom.ker (germValue (0 : Cn n))).map
  (Ideal.Quotient.mk ((localEquations p).map (ambientComparison p.1)))

/-- Identify completions as inverse systems. The transition maps commute
by surjectivity of polynomial representatives. The source system has limit
ℂ[[z]] via MvPowerSeries.toAdicCompletionAlgEquiv. -/
def jets {R : Type} [CommRing R] (I : Ideal R) (φ : affinePolynomials m →+* R) : Prop :=
  ∀ d : ℕ, ∃ E : (affinePolynomials m ⧸ MvPolynomial.idealOfVars (Fin m) ℂ ^ d) ≃+*
      (R ⧸ I ^ d), ∀ P, E (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (φ P)

def formalParameters : Prop :=
  ∀ {n m k : ℕ} (p : affinePoint n) (e : Fin n ≃ Fin m ⊕ Fin k)
    (g : Fin k → affinePolynomials n),
    localEquations p = (Ideal.span (Set.range g)).map (algebraMap _ (ambientLocal p.1)) →
    system p e g 0 = 0 →
    Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0) →
    coordinates p e g ∧ (algIdeal p).IsMaximal ∧ (anIdeal p).IsMaximal ∧
    jets (R := algebraicLocal p) (m := m) (algIdeal p) (params p e) ∧ jets (R := analyticLocal p) (m := m) (anIdeal p) ((localComparison p).comp (params p e))

end JointExpansions.AN19.ParameterSpec
