import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopDelta
import Mathlib.Topology.Sheaves.Skyscraper

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPoint
open Analytification Differential AnalyticD
set_option backward.isDefEq.respectTransparency false

variable {X : Space} {T : TopCat.{0}} {O : Functions T}

/-- The quotient by D times the ideal sheaf of the closed point.
At the point generation and the kernel are tested after shrinking. -/
def IsDelta (p : Points X) (M : LeftModule X) : Prop :=
  let z := underlying p
  (∀ U : X.left.Opens, z ∉ U → Subsingleton (Sections M U)) ∧
  ∃ v : Sections M ⊤, ∀ U : X.left.Opens, ∀ hz : z ∈ U,
    (∀ s : Sections M U, ∃ V, ∃ h : V ≤ U, z ∈ V ∧ ∃ P : Op X V,
      P ∈ operators X V ∧ rest M h s = M.act P (rest M le_top v)) ∧
    ∀ P : Op X U, P ∈ operators X U →
      (M.act P (rest M le_top v) = 0 ↔
        ∃ V, ∃ h : V ≤ U, ∃ hv : z ∈ V,
          res h P ∈ AddSubgroup.closure {R : Op X V | ∃ Q ∈ operators X V,
            ∃ f : Γ(X.left,V), ¬ IsUnit (X.left.presheaf.germ V z hv f) ∧ R = Q * mult f})

structure Frame {U : Opens T} {n : ℕ} (x : Fin n → Sec O.F U)
    (b : Fin n → Operator O U) : Prop where
  field : ∀ i, VectorField (b i)
  dual : ∀ i j, b i * times O (x j) - times O (x j) * b i = if i = j then 1 else 0
  detect : ∀ V (h : V ≤ U) (A : Operator O V), Natural A → orderTest 2 A →
    (∀ i, A * times O (restrict O.F h (x i)) - times O (restrict O.F h (x i)) * A = 0) →
    orderTest 1 A

def Vacuum (p : T) (E : DModule O) (v : Sec E.F ⊤) : Prop :=
  ∀ U : Opens T, ∀ h : p ∈ U, ∀ f : Sec O.F U, O.ev U f ⟨p,h⟩ = 0 →
    E.mul f (restrict E.F le_top v) = 0

/-- Reduction modulo the (m+1)st power of the maximal ideal suffices
for any operator of order at most m applied to the generator. -/
def FiniteJets (p : T) (E : DModule O) (v : Sec E.F ⊤) : Prop :=
  ∀ U : Opens T, ∀ h : p ∈ U, ∀ (m : ℕ) (P : Operator O U),
    Natural P → orderTest (m+1) P →
    ∀ f : Fin (m+1) → Sec O.F U, (∀ i, O.ev U (f i) ⟨p,h⟩ = 0) →
      (List.ofFn fun i => E.mul (f i)).prod (E.act P (restrict E.F le_top v)) = 0

def PolynomialModel (n : ℕ) (p : T) (E : DModule O) : Prop :=
  (∀ U : Opens T, p ∉ U → Subsingleton (Sec E.F U)) ∧
  (∃ U : Opens T, p ∈ U ∧ ∃ x : Fin n → Sec O.F U, ∃ b, Frame x b) ∧
  ∃ v : Sec E.F ⊤, Vacuum p E v ∧ FiniteJets p E v ∧
    ∀ U : Opens T, p ∈ U → ∀ (x : Fin n → Sec O.F U) b, Frame x b →
      ∃ e : Sec E.F U ≃ₗ[ℂ] MvPolynomial (Fin n) ℂ,
        e (restrict E.F le_top v) = 1 ∧
        ∀ i s, e (E.act (b i) s) = MvPolynomial.X i * e s

open Classical in
def sky (p : T) : D T :=
  DerivedCategory.Q.obj ((CochainComplex.singleFunctor (Sh T) (0 : ℤ)).obj
    (skyscraperSheaf p (ModuleCat.of ℂ ℂ)))

def Comparison : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom → ∀ p : Points X,
    (∃ M : LeftModule X, IsDelta p M) ∧
    ∀ M : LeftModule X, IsDelta p M →
      (∃ (H : Functions (An X)) (E : DModule H), Analytifies n M E) ∧
      ∀ (H : Functions (An X)) (E : DModule H), Analytifies n M E →
        PolynomialModel n (T := An X) p E ∧
        ∀ P : D (An X),
          (DR n E P ↔ Nonempty (sky (T := An X) p ≅ P)) ∧
          (Sol n E P ↔ Nonempty (sky (T := An X) p ≅ P))

end GeoVolumeTwo.DopPoint
