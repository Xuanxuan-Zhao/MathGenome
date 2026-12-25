import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology
import Mathlib.Algebra.Field.ZMod

open CategoryTheory CategoryTheory.Limits

universe u w

namespace JointGeometry.RetractFinite.Specs

/-- A closed coordinate cube, allowing degenerate coordinates for its faces.
Independent positive rescalings of its coordinates are permitted. -/
structure Cube (d : ℕ) where
  lower : Fin d → ℝ
  upper : Fin d → ℝ
  lower_le_upper : lower ≤ upper

def Cube.carrier {d : ℕ} (C : Cube d) : Set (Fin d → ℝ) :=
  Set.Icc C.lower C.upper

def Cube.IsFace {d : ℕ} (A C : Cube d) : Prop :=
  ∀ j, (A.lower j = C.lower j ∧ A.upper j = C.upper j) ∨
    (A.lower j = C.lower j ∧ A.upper j = C.lower j) ∨
    (A.lower j = C.upper j ∧ A.upper j = C.upper j)

/-- A finite face-to-face family of closed cubes. Faces can be left implicit
when the space is presented by its maximal cells. -/
structure CubicalComplex (d : ℕ) where
  cubes : Finset (Cube d)
  commonFace : ∀ A ∈ cubes, ∀ B ∈ cubes,
    Disjoint A.carrier B.carrier ∨
      ∃ C : Cube d, C.IsFace A ∧ C.IsFace B ∧
        C.carrier = A.carrier ∩ B.carrier

def CubicalComplex.carrier {d : ℕ} (K : CubicalComplex d) : Set (Fin d → ℝ) :=
  {x | ∃ C ∈ K.cubes, x ∈ C.carrier}

def IntegralFinite (X : TopCat.{w}) : Prop :=
  (∀ n : ℤ, Module.Finite ℤ (Homology.Specs.H ℤ X n)) ∧
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → IsZero (Homology.Specs.H ℤ X n)

abbrev FieldFinite (F : Type u) [Field F] (X : TopCat.{w}) : Prop :=
  Homology.Specs.FiniteType F (fun n : ℕ => Homology.Specs.H F X (n : ℤ))

namespace Expected

def integralFinite_type : Prop :=
  ∀ {d : ℕ} (K : CubicalComplex d) (X : TopCat.{w})
    (s : C(X, K.carrier)) (r : C(K.carrier, X)),
    Function.LeftInverse r s → IntegralFinite X

def fieldFinite_type : Prop :=
  ∀ (F : Type u) [Field F] {d : ℕ} (K : CubicalComplex d) (X : TopCat.{w})
    (s : C(X, K.carrier)) (r : C(K.carrier, X)),
    Function.LeftInverse r s → FieldFinite F X

def euler_eq_type : Prop :=
  ∀ {d : ℕ} (K : CubicalComplex d) (X : TopCat.{w})
    (s : C(X, K.carrier)) (r : C(K.carrier, X)),
    Function.LeftInverse r s →
    ∃ (hQ : FieldFinite ℚ X) (h₂ : FieldFinite (ZMod 2) X),
      Homology.Specs.ordinaryEuler ℚ X hQ = Homology.Specs.ordinaryEuler (ZMod 2) X h₂

end Expected
end JointGeometry.RetractFinite.Specs
