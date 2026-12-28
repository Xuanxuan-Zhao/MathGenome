import MathGenome.Internal.MultivariableAnalysis.D04.C02.DerivativeBridge
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Module.Determinant

noncomputable section
open D04
namespace Specs.FourVolumeAnalysis.AN02

def IsC1DiffeomorphismType := ∀ {n : ℕ}, Set (E n) → Set (E n) →
    OpenPartialHomeomorph (E n) (E n) → Prop

def IsC1DiffeomorphismValue : IsC1DiffeomorphismType :=
  fun {_} U V p => p.source = U ∧ p.target = V ∧
    ContDiffOn ℝ 1 p U ∧ ContDiffOn ℝ 1 p.symm V

def absJacobianType := ∀ {n : ℕ}, (E n → E n) → E n → ℝ

def absJacobianValue : absJacobianType :=
  fun {_} φ x => |(fderiv ℝ φ x).det|

def diffeomorphism_data : Prop :=
  ∀ {n : ℕ} {U V : Set (E n)} (p : OpenPartialHomeomorph (E n) (E n)),
    IsC1DiffeomorphismValue U V p →
    IsOpen U ∧ IsOpen V ∧ ContDiffOn ℝ 1 p U ∧ ContDiffOn ℝ 1 p.symm V ∧
      ∃ e : U ≃ₜ V, (∀ x : U, p x = e x) ∧ (∀ y : V, p.symm y = e.symm y)

def diffeomorphism_of_data : Prop :=
  ∀ {n : ℕ} {U V : Set (E n)} (e : U ≃ₜ V) (φ ψ : E n → E n),
    IsOpen U → IsOpen V → ContDiffOn ℝ 1 φ U → ContDiffOn ℝ 1 ψ V →
    (∀ x : U, φ x = e x) → (∀ y : V, ψ y = e.symm y) →
    ∃ p : OpenPartialHomeomorph (E n) (E n),
      IsC1DiffeomorphismValue U V p ∧ ⇑p = φ ∧ ⇑p.symm = ψ

def absJacobian_eq : Prop :=
  ∀ {n : ℕ} (φ : E n → E n) (x : E n),
    absJacobianValue φ x = |(D04.jacobian φ x).det|

end Specs.FourVolumeAnalysis.AN02
