import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CircleImage
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_05
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace JointGeometry.MobiusSpec

abbrev Plane := Option ℂ
abbrev Coordinates := Fin 2 → ℂ

/-- Homogeneous coordinates in the order used by the fractional formula. -/
def representative : Plane → Coordinates
  | none => ![1, 0]
  | some z => ![z, 1]

theorem representative_ne_zero (z : Plane) : representative z ≠ 0 := by
  cases z with
  | none => intro h; exact one_ne_zero (congrFun h 0)
  | some z => intro h; exact one_ne_zero (congrFun h 1)

def complexPointType := Plane → Projectivization ℂ Coordinates

noncomputable def complexPoint : Plane → Projectivization ℂ Coordinates :=
  fun z => Projectivization.mk ℂ (representative z) (representative_ne_zero z)

/-- At a finite pole the value is infinity. At infinity the value is
infinity if the lower-left entry vanishes, and a/c otherwise. -/
def fractionalLinearType := ℂ → ℂ → ℂ → ℂ → Plane → Plane

noncomputable def fractionalLinear (a b c d : ℂ) : Plane → Plane
  | none => if c = 0 then none else some (a / c)
  | some z => if c * z + d = 0 then none else some ((a * z + b) / (c * z + d))

def extendedConjugationType := Plane → Plane

def extendedConjugation : Plane → Plane := Option.map (starRingEnd ℂ)

def complexCrossRatioType := (Fin 4 → Plane) → Option ℂ

noncomputable def complexCrossRatio (q : Fin 4 → Plane) : Option ℂ :=
  CrossRatioSpec.crossRatio (complexPoint ∘ q ∘ Fin.castSucc)
    (complexPoint (q (Fin.last 3)))

def coordinateDet (u v : Coordinates) : ℂ := u 0 * v 1 - u 1 * v 0

def ComplexPointBijective : Prop := Function.Bijective complexPoint

/-- Reversing coordinates takes the [1:z] convention to the [z:1] convention. -/
def ComplexPointCoordinateSwap : Prop :=
  ∃ e : Coordinates ≃ₗ[ℂ] Coordinates,
    (∀ v i, e v i = v i.rev) ∧
    ∀ z, ProjectiveSpec.projectivity e (FrameSpec.linePoint z) = complexPoint z

def FractionalLinearProjectivity : Prop :=
  ∀ a b c d : ℂ, a * d - b * c ≠ 0 →
    ∃ e : Coordinates ≃ₗ[ℂ] Coordinates,
      (∀ v, e v = ![a * v 0 + b * v 1, c * v 0 + d * v 1]) ∧
      ∀ z, complexPoint (fractionalLinear a b c d z) =
        ProjectiveSpec.projectivity e (complexPoint z)

def FractionalLinearBijective : Prop :=
  ∀ a b c d : ℂ, a * d - b * c ≠ 0 → Function.Bijective (fractionalLinear a b c d)

def ComplexCrossRatioDeterminant : Prop :=
  ∀ q : Fin 4 → Plane, Function.Injective q →
    let v := representative ∘ q
    coordinateDet (v 0) (v 3) ≠ 0 ∧ coordinateDet (v 1) (v 2) ≠ 0 ∧
      complexCrossRatio q =
        some (coordinateDet (v 0) (v 2) * coordinateDet (v 1) (v 3) /
          (coordinateDet (v 0) (v 3) * coordinateDet (v 1) (v 2)))

def FractionalLinearCrossRatio : Prop :=
  ∀ a b c d : ℂ, a * d - b * c ≠ 0 → ∀ q : Fin 4 → Plane, Function.Injective q →
    complexCrossRatio (fractionalLinear a b c d ∘ q) = complexCrossRatio q

def ExtendedConjugationCrossRatio : Prop :=
  ∀ q : Fin 4 → Plane, Function.Injective q →
    complexCrossRatio (extendedConjugation ∘ q) = extendedConjugation (complexCrossRatio q)

def ExtendedConjugationCircle : Prop :=
  ∀ C : Set Plane, Specs.GEO03.IsGeneralizedCircle C →
    Specs.GEO03.IsGeneralizedCircle (extendedConjugation '' C)

def FractionalLinearCircle : Prop :=
  ∀ a b c d : ℂ, a * d - b * c ≠ 0 → ∀ C : Set Plane,
    Specs.GEO03.IsGeneralizedCircle C →
    Specs.GEO03.IsGeneralizedCircle (fractionalLinear a b c d '' C)

/-- The projective triple normalization can be expressed by a fractional formula. -/
def FractionalLinearNormalizes : Prop :=
  ∀ p : Fin 3 → Plane, Function.Injective p →
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ∀ i, fractionalLinear a b c d (p i) = (![none, some 0, some 1] : Fin 3 → Plane) i

end JointGeometry.MobiusSpec
