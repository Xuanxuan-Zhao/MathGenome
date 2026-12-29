import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

noncomputable section
namespace A056

/-- Quadratic Hopf–Lax operator for bounded Lipschitz data.
We extend it by the initial datum at negative times. -/
def hopfLax {n : ℕ} (r : ℝ) (f : E n → ℝ) (x : E n) : ℝ :=
  if 0 < r then ⨅ z : E n, f z + ‖x - z‖ ^ 2 / (2 * r) else f x

namespace OTHopfLaxSpec

def operatorType := ∀ {n : ℕ}, ℝ → (E n → ℝ) → E n → ℝ
def operatorValue : operatorType := fun {n} r f x =>
  if 0 < r then iInf (fun z : E n => f z + ‖x - z‖ ^ 2 / (2 * r)) else f x

def zero : Prop := ∀ {n : ℕ} (f : E n → ℝ), hopfLax 0 f = f

def positive : Prop :=
  ∀ {n : ℕ} {r : ℝ}, 0 < r → ∀ (f : E n → ℝ) (x : E n),
    hopfLax r f x = ⨅ z : E n, f z + ‖x - z‖ ^ 2 / (2 * r)

def glb : Prop :=
  ∀ {n : ℕ} {r : ℝ}, 0 < r → ∀ {f : E n → ℝ}, BddBelow (Set.range f) →
    ∀ x : E n, IsGLB (Set.range fun z : E n => f z + ‖x - z‖ ^ 2 / (2 * r))
      (hopfLax r f x)

end OTHopfLaxSpec
end A056
