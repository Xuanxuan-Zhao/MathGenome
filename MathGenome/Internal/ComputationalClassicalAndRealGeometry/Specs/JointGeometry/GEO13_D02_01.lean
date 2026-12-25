import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic

namespace Specs.JointGeometry.GEO13_D02_01

open Set _root_.JointGeometry.OrderedRing

/-- The strict order on real formal power series compares the first differing coefficient. -/
def FormalArcLTType := PowerSeries ℝ → PowerSeries ℝ → Prop

def FormalArcLT : FormalArcLTType := fun f g =>
  ∃ k : ℕ, (∀ j < k, PowerSeries.coeff j f = PowerSeries.coeff j g) ∧
    PowerSeries.coeff k f < PowerSeries.coeff k g

def RealVanishingIdealType :=
  ∀ {n : ℕ}, Set (Fin n → ℝ) → Ideal (MvPolynomial (Fin n) ℝ)

/-- The ideal of the real point set. -/
noncomputable def RealVanishingIdeal : RealVanishingIdealType := fun X => MvPolynomial.vanishingIdeal ℝ X

/-- The input to the jet equations is a specified finite family of polynomials
together with its real zero locus. -/
structure RealPolynomialPresentation (n : ℕ) where
  carrier : Set (Fin n → ℝ)
  count : ℕ
  equation : Fin count → MvPolynomial (Fin n) ℝ
  mem_carrier : ∀ x, x ∈ carrier ↔ ∀ i, MvPolynomial.eval x (equation i) = 0

def RealPolynomialPresentationType := ℕ → Type
def RealPolynomialPresentationValue : RealPolynomialPresentationType := RealPolynomialPresentation

/-- The input coordinate of the graph comes first. Analyticity and the graph
are both taken on the whole two-sided open interval. -/
def AnalyticNashCurveSelection : Prop :=
  ∀ {n : ℕ} {S : Set (Fin n → ℝ)} {a : Fin n → ℝ},
    IsSemialgebraic S → a ∈ closure S →
    ∃ (δ : ℝ) (γ : ℝ → Fin n → ℝ),
      0 < δ ∧ AnalyticOnNhd ℝ γ (Ioo (-δ) δ) ∧
      IsSemialgebraicMap
        (fun x : {x : Fin 1 → ℝ | x 0 ∈ Ioo (-δ) δ} => γ (x.val 0)) ∧
      γ 0 = a ∧ (∀ t ∈ Ioo 0 δ, γ t ∈ S) ∧
      (a ∈ closure (S \ {a}) →
        (∃ t ∈ Ioo (-δ) δ, γ t ≠ γ 0) ∧ ∀ t ∈ Ioo 0 δ, γ t ≠ a)

end Specs.JointGeometry.GEO13_D02_01
