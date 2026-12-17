import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RetainedModule
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitCocycle
import Mathlib.Algebra.Group.Pi.Units

open Filter
open scoped Topology

namespace ArithmeticShiftLaws.RotatedScaleSpec

noncomputable section

open CoreSpec RetainedModuleSpec

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)

/-- The scalar torus of the retained algebra, in the same product coordinates as B. -/
abbrev Torus := Retained D G → Circle

/-- Include the retained scalar torus into the units, using each factor's unit. -/
def scalarUnits : Torus D G →* (B D G)ˣ :=
  MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun j =>
      (Units.map (algebraMap ℂ (D.factor j.val).Carrier)).comp Circle.toUnits |>.comp
        (Pi.evalMonoidHom (fun _ : Retained D G => Circle) j))

/-- The scalar coordinates of the rotation in a row. -/
def rotationPhase (t : ℕ → Retained D G → ℝ) (i n : ℕ) : Torus D G :=
  fun j => ShiftLimits.Phase.twist (t i j) n

/-- The rotation C_N(n) on the retained factors. -/
def rotation (t : ℕ → Retained D G → ℝ) (i n : ℕ) : (B D G)ˣ :=
  scalarUnits D G (rotationPhase D G t i n)

/-- The completely multiplicative extension of the extracted prime phases. -/
def limitPhase (c : Nat.Primes → Torus D G) (n : ℕ) : Torus D G :=
  fun j => ShiftLimits.Phase.ofPrimeValues
    (fun p => if hp : p.Prime then c ⟨p, hp⟩ j else 1) n

def limitRotation (c : Nat.Primes → Torus D G) (n : ℕ) : (B D G)ˣ :=
  scalarUnits D G (limitPhase D G c n)

/-- Y_N evaluated on M. Multiplication takes place in the original ambient algebra. -/
def rotatedObservation {r : ℕ} (V : ℕ → A)
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (i n : ℕ) : E D G V r :=
  let a : B D G := H D G n * ↑((rotation D G t i n)⁻¹)
  (L i).comp ((LinearMap.mulRight ℂ (embed D G a : A)).comp (M D G V).subtype)

/-- Prime-power labels formed from the unit part H. The unit witness can be
obtained for multiplicative G from the retained factor splitting theorem. -/
def primePowerLabels (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1)
    (c : Nat.Primes → Torus D G) : UnitCocycleSpec.PrimePowerLabels (B D G) :=
  ⟨fun p k => (hH ((p : ℕ) ^ k)).unit * (scalarUnits D G (c p))⁻¹ ^ k,
    fun p => by
      apply Units.ext
      simpa using hOne⟩

abbrev scalarUnitsType := type_of% @scalarUnits
abbrev rotationPhaseType := type_of% @rotationPhase
abbrev rotationType := type_of% @rotation
abbrev limitPhaseType := type_of% @limitPhase
abbrev limitRotationType := type_of% @limitRotation
abbrev rotatedObservationType := type_of% @rotatedObservation
abbrev primePowerLabelsType := type_of% @primePowerLabels

def scalarUnitsEmbedStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W) (v : Torus D G),
    embed D G (scalarUnits D G v : B D G) =
      ∑ j : Retained D G, (v j : ℂ) • D.idempotent j.val

def rotationMultiplicativeStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W)
    (t : ℕ → Retained D G → ℝ) (i : ℕ),
    IsCompletelyMultiplicative (rotation D G t i)

def limitRotationMultiplicativeStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W) (c : Nat.Primes → Torus D G),
    IsCompletelyMultiplicative (limitRotation D G c) ∧
      ∀ p : Nat.Primes, limitRotation D G c p = scalarUnits D G (c p)

def limitPhaseTendstoStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W)
    (t : ℕ → Retained D G → ℝ) (c : Nat.Primes → Torus D G),
    (∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (c p))) →
      ∀ n : ℕ, Tendsto (fun i => rotationPhase D G t i n) atTop (𝓝 (limitPhase D G c n))

def rotatedObservationActionStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) (r : ℕ) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ)
    (act : B D G →+* Module.End ℂ (M D G V))
    (rightAct : B D G →+* Module.End ℂ (E D G V r)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    (∀ a ξ x, rightAct a ξ x = ξ (act a x)) →
    ∀ i n, rotatedObservation D G V L t i n =
      rightAct (↑((rotation D G t i n)⁻¹) : B D G) (xi D G V L i n)

end

end ArithmeticShiftLaws.RotatedScaleSpec
