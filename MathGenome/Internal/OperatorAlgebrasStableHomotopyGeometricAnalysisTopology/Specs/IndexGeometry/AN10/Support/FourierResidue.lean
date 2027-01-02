import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiagonalResidue

noncomputable section
namespace IndexGeometry.AN10.FourierResidue
open Torus StarRegion DiagonalResidue LogIdeal.Spec MeasureTheory UnitAddTorus Filter Topology
open scoped ContDiff

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def wave (k : Freq d) (v : V) : C(T d,V) :=
  ⟨fun x => mFourier k x • v, by fun_prop⟩

def output (a : C(T d × S d,V →L[ℂ] V)) (k : Freq d) (v : V) : C(T d,V) :=
  ⟨fun x => mFourier k x • block (a.curry x) k v, by
    unfold block
    split <;> fun_prop⟩

def Specs.residue : Prop :=
  ∀ {d : ℕ} [NeZero d] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (a : C(T d × S d,V →L[ℂ] V)),
  (∀ p, ContDiff ℝ ∞ (fun x => a (project x, p))) →
  (∀ n : ℕ, Continuous (fun z : (Fin d → ℝ) × S d =>
    iteratedFDeriv ℝ n (fun x => a (project x, z.2)) z.1)) →
  let H := Lp V 2 (haar d)
  ∃ Q : H →L[ℂ] H, (∀ k v, Q ((wave k v).toLp 2 (haar d) ℂ) =
      (output a k v).toLp 2 (haar d) ℂ) ∧ MemLogIdeal Q ∧
    ∀ om F, TraceLaws om F → (∀ A, MemLogIdeal A → ‖F A‖ ≤ 4 * logNorm A) →
      F Q = (∫ x, ∫ θ, LinearMap.trace ℂ V (a (x,θ)).toLinearMap ∂area d ∂haar d) /
        ((d : ℂ) * (2 * Real.pi)^d)
end IndexGeometry.AN10.FourierResidue
