import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.DotProduct

noncomputable section
open Module TensorProduct
namespace IndexGeometry.TOP08.IntegralSplit
universe u

def Good {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) : Prop :=
  B.IsSymm ∧ (∀ x, 2 ∣ B x x) ∧ Function.Bijective B

def HyperbolicAlong {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L)
    (S : Submodule ℤ L) : Prop :=
  let n := finrank ℤ S
  ∃ e : Basis (Fin n) ℤ S, ∃ f : Fin n → L,
    (∀ i j, B (e i) (f j) = if i = j then 1 else 0) ∧
    (∀ i j, B (f i) (f j) = 0) ∧
    Function.Bijective (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      (∑ i, p.1 i • (e i : L)) + ∑ i, p.2 i • f i)

def Split : Prop :=
  ∀ {L : Type u} [AddCommGroup L] [Free ℤ L] [Module.Finite ℤ L]
    (B : LinearMap.BilinForm ℤ L), Good B →
    ∀ S : Submodule ℤ L, (∃ T, IsCompl S T) →
    finrank ℤ S + finrank ℤ S = finrank ℤ L →
    (∀ x ∈ S, ∀ y ∈ S, B x y = 0) → HyperbolicAlong B S

def Lift : Prop :=
  ∀ {L : Type u} [AddCommGroup L] [Free ℤ L] [Module.Finite ℤ L]
    (B : LinearMap.BilinForm ℤ L), Good B →
    ∀ W : Submodule ℚ (ℚ ⊗[ℤ] L),
    finrank ℚ W + finrank ℚ W = finrank ℤ L →
    (∀ x ∈ W, ∀ y ∈ W, B.baseChange ℚ x y = 0) →
    ∃ S : Submodule ℤ L, (∀ x, x ∈ S ↔ (1 : ℚ) ⊗ₜ[ℤ] x ∈ W) ∧
      (∃ T, IsCompl S T) ∧ finrank ℤ S + finrank ℤ S = finrank ℤ L ∧
      (∀ x ∈ S, ∀ y ∈ S, B x y = 0) ∧ HyperbolicAlong B S

abbrev Z8 := Fin 8 → ℤ
abbrev Q8 := Fin 8 → ℚ
def D (x : Z8) : Prop := 2 ∣ ∑ i, x i
def half : Q8 := fun _ => 1/2
def E (x : Q8) : Prop := ∃ z : Z8, D z ∧ ∃ k : ℤ, x = (fun i => (z i : ℚ)) + k • half

/-- Two distinct cosets represented by zero and t. -/
def Two {A : Type} [AddCommGroup A] (U V : A → Prop) (t : A) : Prop :=
  ¬ U t ∧ ∀ x, V x ↔ U x ∨ U (x - t)

def Eight : Prop :=
  Two D (fun _ => True) (Pi.single 0 1) ∧
  Two (fun x : Q8 => ∃ z : Z8, D z ∧ x = fun i => (z i : ℚ)) E half ∧
  ∃ a : Z8 →ₗ[ℤ] Q8, Function.Injective a ∧ (∀ x, E x ↔ x ∈ LinearMap.range a) ∧
    ∃ B : LinearMap.BilinForm ℤ Z8, (∀ x y, (B x y : ℚ) = a x ⬝ᵥ a y) ∧
      Good B ∧ integralSignature B = 8
end IndexGeometry.TOP08.IntegralSplit
