import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Clifford
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # The vector action of the Euclidean spin group -/

noncomputable section

namespace Geo0702.SpinActionSpec

open CliffordSpec
open LinearAlgebraicGroups.Arithmetic.RealDefiniteSpinSpec

/-- The special orthogonal group of the original Euclidean space. -/
def specialOrthogonal (n : ℕ) : Subgroup (V n ≃ₗᵢ[ℝ] V n) :=
  ((LinearEquiv.det : (V n ≃ₗ[ℝ] V n) →* ℝˣ).comp
    { toFun := LinearIsometryEquiv.toLinearEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }).ker

abbrev SO (n : ℕ) := ↥(specialOrthogonal n)

/-- A product in the Clifford algebra of the indicated unit vectors in list order. -/
def wordValue {n : ℕ} (l : List {u : V n // ‖u‖ = 1}) : Cl n :=
  (l.map fun u => ι n u.1).prod

def MemSpinIffEvenWord : Prop :=
  ∀ (n : ℕ) (a : (Cl n)ˣ), a ∈ spinSubgroup n ↔
    ∃ l : List {u : V n // ‖u‖ = 1}, Even l.length ∧ (a : Cl n) = wordValue l

def NegOneMemSpin : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∃ s : SpinGroup n, spinVal s = -1

def SpinPointsEq : Prop :=
  ∀ (n : ℕ), 2 ≤ n → (spinSubgroup n : Set (Cl n)ˣ) = spinPoints (quadraticForm n)

def ReflectionAction : Prop :=
  ∀ (n : ℕ) (u : V n), ‖u‖ = 1 → ∀ (a : (Cl n)ˣ), (a : Cl n) = ι n u →
    ∀ v : V n, ι n ((ℝ ∙ u)ᗮ.reflection v) = -((a : Cl n) * ι n v * ↑a⁻¹)

abbrev CoverHomType := (n : ℕ) → 2 ≤ n → SpinGroup n →* SO n

/-- The homomorphism is characterized pointwise by Clifford conjugation. -/
def CoversByConjugation {n : ℕ} (f : SpinGroup n →* SO n) : Prop :=
  ∀ s : SpinGroup n, Acts (quadraticForm n) s.1 (f s).1.toLinearEquiv

/-- The canonical homomorphism, with existence of the conjugation action proved separately. -/
def q : CoverHomType := by
  classical
  intro n _
  exact if h : ∃ f : SpinGroup n →* SO n, CoversByConjugation f then h.choose else 1

def QConjugation : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), CoversByConjugation (q n hn)

def QSurjective : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), Function.Surjective (q n hn)

def QKernel : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (s : SpinGroup n),
    q n hn s = 1 ↔ spinVal s = 1 ∨ spinVal s = -1

def SpinPathConnected : Prop :=
  ∀ (n : ℕ), 2 ≤ n → @PathConnectedSpace (SpinGroup n) (spinTopology n)

end Geo0702.SpinActionSpec
