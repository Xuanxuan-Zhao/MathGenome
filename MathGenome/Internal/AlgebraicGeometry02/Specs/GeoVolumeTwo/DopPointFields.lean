import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopSpencer

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPointFields
open Analytification Differential AnalyticD
set_option backward.isDefEq.respectTransparency false

variable {X : Space} [Fact (good X)] {B : AnalyticFunctor} {H : Functions (An X)}

def FieldExtensions (r : RegularMap X B H) : Prop :=
  ∀ U V (h : Above X V U) (P : Op X U), AlgebraicField P →
    ∃ Q : Operator H V, ExtendsField r h P Q

/-- The three fields of Spencer.Coordinates.Chart, exposed independently of proofs. -/
structure AnalyticFrame {n : ℕ} {T : TopCat.{0}} {O : Functions T} {V : Opens T}
    (x : Fin n → Sec O.F V) (b : Fin n → Operator O V) : Prop where
  field : ∀ i, VectorField (b i)
  dual : ∀ i j, b i * times O (x j) - times O (x j) * b i = if i = j then 1 else 0
  detect : ∀ W (h : W ≤ V) (A : Operator O W), Natural A → orderTest 2 A →
    (∀ i, A * times O (restrict O.F h (x i)) - times O (restrict O.F h (x i)) * A = 0) →
    orderTest 1 A

def CompatibleFrames (n : ℕ) (r : RegularMap X B H) : Prop :=
  ∀ p : Points X, ∃ U : X.left.Opens, underlying p ∈ U ∧
    ∃ V : Opens (An X), p ∈ V ∧ ∃ h : Above X V U,
    ∃ (x : Fin n → Γ(X.left,U)) (d : Fin n → Op X U) (b : Fin n → Operator H V),
      DOP01.frame d ∧ (∀ W (i : W ≤ U), DOP01.frame (fun j => res i (d j))) ∧
      (∀ i j, d i ⟨U,show U ≤ U from le_rfl⟩ (x j) = if i = j then 1 else 0) ∧
      (∀ i, ExtendsField r h (d i) (b i)) ∧ AnalyticFrame (fun i => r.pull h (x i)) b

def regularExistsType : Prop :=
  ∀ {X : Space} [Fact (good X)] {B : AnalyticFunctor} {H : Functions (An X)},
    Holomorphic X B H → Nonempty (RegularMap X B H)

def fieldsType : Prop :=
  ∀ {X : Space} [Fact (good X)] {n : ℕ} {B : AnalyticFunctor} {H : Functions (An X)},
    SmoothVariety X → SmoothOfRelativeDimension n X.hom → Holomorphic X B H →
    ∀ r : RegularMap X B H, FieldExtensions r ∧ CompatibleFrames n r
end GeoVolumeTwo.DopPointFields
