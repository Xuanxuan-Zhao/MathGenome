import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Homogenize

/-! The degree-first extension of a monomial order and the transfer of
Gröbner bases from the ideal of the individually homogenized generators. -/

namespace JointGeometry.Specs.Homogenize

open MvPolynomial
open _root_.Specs.JointGeometry.Groebner (isGroebnerBasisValue)

universe u v

/-- Compare total degrees first, then compare the original exponents. -/
def IsGradedExtension {n : ℕ} (m : MonomialOrder.{0, v} (Fin n))
    (M : MonomialOrder.{0, v} (Fin (n + 1))) : Prop :=
  let project := fun (a : Fin (n + 1) →₀ ℕ) =>
    Finsupp.comapDomain Fin.castSucc a (Fin.castSucc_injective n).injOn
  ∀ a b : Fin (n + 1) →₀ ℕ, M.toSyn a ≤ M.toSyn b ↔
    a.degree < b.degree ∨
      (a.degree = b.degree ∧ m.toSyn (project a) ≤ m.toSyn (project b))

def existsGradedExtensionType : Prop :=
  ∀ {n : ℕ} (m : MonomialOrder.{0, v} (Fin n)),
    ∃ M : MonomialOrder.{0, v} (Fin (n + 1)), IsGradedExtension m M

/-- A member of the original ideal has a homogeneous lift in the span of
the individual homogenizations, after padding to a common degree. -/
def existsHomogenizeToMemType : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) k) (f : MvPolynomial (Fin n) k),
    f ∈ Ideal.span (Set.range F) →
    ∃ (D : ℕ) (hf : f.totalDegree ≤ D),
      homogenizeToValue D f hf ∈ Ideal.span (Set.range fun i => homogenizeValue (F i))

/-- In the homogeneous ideal one can take the top homogeneous part of every
basis element and retain a Gröbner basis with the same degree bound. -/
def groebnerBasisTopComponentsType : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {ι : Type*} [Fintype ι]
    {m : MonomialOrder.{0, v} (Fin n)} {M : MonomialOrder.{0, v} (Fin (n + 1))},
    IsGradedExtension m M →
    ∀ (F : ι → MvPolynomial (Fin n) k) (G : List (MvPolynomial (Fin (n + 1)) k)),
      let J := Ideal.span (Set.range fun i => homogenizeValue (F i))
      let top := fun g : MvPolynomial (Fin (n + 1)) k => homogeneousComponent g.totalDegree g
      isGroebnerBasisValue M J G →
        isGroebnerBasisValue M J (G.map top) ∧
        ∀ g ∈ G, (top g).IsHomogeneous g.totalDegree ∧ (top g).totalDegree ≤ g.totalDegree

/-- Dehomogenizing a homogeneous Gröbner basis gives a Gröbner basis of
the original ideal, with no increase in degree for any element. -/
def groebnerBasisDehomogenizeType : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {ι : Type*} [Fintype ι]
    {m : MonomialOrder.{0, v} (Fin n)} {M : MonomialOrder.{0, v} (Fin (n + 1))},
    IsGradedExtension m M →
    ∀ (F : ι → MvPolynomial (Fin n) k) (G : List (MvPolynomial (Fin (n + 1)) k)),
      isGroebnerBasisValue M (Ideal.span (Set.range fun i => homogenizeValue (F i))) G →
      (∀ g ∈ G, ∃ D, g.IsHomogeneous D) →
        isGroebnerBasisValue m (Ideal.span (Set.range F)) (G.map dehomogenizeValue) ∧
        ∀ g ∈ G, (dehomogenizeValue g).totalDegree ≤ g.totalDegree

end JointGeometry.Specs.Homogenize
