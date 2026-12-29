import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GraphTrace
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskHilbert
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open MeasureTheory
open scoped InnerProductSpace NNReal
namespace A056.StationaryGraph
variable {m : ℕ}

def flux (p : E m) : E m := (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p

def grad (u : E m → ℝ) (x : E m) : E m :=
  WithLp.toLp 2 (fun i => Disk.partialD u i x)

def matrixField (u : E m → ℝ) (x : E m) := fderiv ℝ flux (grad u x)

def ellipticitySpec : Prop :=
  ∀ {m : ℕ} (p : E m),
    DifferentiableAt ℝ flux p ∧
    let A := fderiv ℝ flux p
    let r := Real.sqrt (1 + ‖p‖ ^ 2)
    A p = (r ^ 3)⁻¹ • p ∧
    (∀ v, ⟪p,v⟫_ℝ = 0 → A v = r⁻¹ • v) ∧
    (p = 0 → A = ContinuousLinearMap.id ℝ (E m)) ∧
    (∀ v w, ⟪A v,w⟫_ℝ = ⟪v,A w⟫_ℝ) ∧
    ∀ L : ℝ, ‖p‖ ≤ L → ∀ v : E m,
      (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ * ‖v‖ ^ 2 ≤ ⟪A v,v⟫_ℝ ∧
      ⟪A v,v⟫_ℝ ≤ ‖v‖ ^ 2

def parametrization (b : E (m+1)) (ι : E m →ₗᵢ[ℝ] E (m+1)) (n : E (m+1))
    (u : E m → ℝ) (x : E m) := b + ι x + u x • n

def StationaryUnit (D : Disk m) (u : E m → ℝ) : Prop :=
  ∃ (b : E (m+1)) (ι : E m →ₗᵢ[ℝ] E (m+1)) (n : E (m+1)),
    ‖n‖ = 1 ∧ (∀ v, ⟪ι v,n⟫_ℝ = 0) ∧
    let g := parametrization b ι n u
    ∃ (U : Set (E (m+1))) (V : Varifold U m) (T : E (m+1) → G (m+1) m),
      V.Represents (g '' D.domain) (fun _ => 1) T ∧
      (∀ x ∈ D.domain, planeSubspace (T (g x)) = (fderiv ℝ g x).range) ∧
      V.Stationary

def WeakEquation (D : Disk m) (u : E m → ℝ) : Prop :=
  ∀ φ : E m → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D.domain →
    (∫ x, ⟪flux (grad u x), grad φ x⟫_ℝ ∂D.measure) = 0

def verticalSpec : Prop :=
  ∀ {m : ℕ} (D : Disk m) (u : E m → ℝ), ContDiffOn ℝ 1 u D.domain →
    StationaryUnit D u → WeakEquation D u

def linearizationSpec : Prop :=
  ∀ {m : ℕ} (D : Disk m) (u : E m → ℝ), ContDiffOn ℝ 1 u D.domain →
    WeakEquation D u → ∀ (i : Fin m) (B : Disk m), closure B.domain ⊆ D.domain →
      ∃ w : B.Pair 1, (fun x => w.fst x 0) =ᵐ[B.measure] Disk.partialD u i ∧
        B.SolvesDiv (matrixField u) 0 w
end A056.StationaryGraph
