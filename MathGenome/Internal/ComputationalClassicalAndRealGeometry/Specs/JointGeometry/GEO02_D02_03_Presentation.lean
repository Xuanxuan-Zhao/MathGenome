import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Finite affine presentations used by the normalization algorithm. -/

namespace JointGeometry.Normalization

open JointGeometry

universe u v w

/-- A finite polynomial expression as a list of exponent vectors and scalar codes.
Repeated exponents are allowed and contribute additively. -/
abbrev PolynomialCode := List (List ℕ × ℕ)

def PolynomialCode.Valid {k : Type u} (C : ScalarCoding k) (n : ℕ)
    (p : PolynomialCode) : Prop :=
  ∀ t ∈ p, t.1.length = n ∧ C.Valid t.2

noncomputable def PolynomialCode.denote {k : Type u} [CommRing k]
    (C : ScalarCoding k) (n : ℕ) (p : PolynomialCode) : MvPolynomial (Fin n) k :=
  SparseStorage.denote C (p.map fun t => (fun i => t.1[i.val]?.getD 0, t.2))

/-- Number of variables followed by a finite list of presenting relations. -/
abbrev PresentationCode := ℕ × List PolynomialCode

def PresentationCode.Valid {k : Type u} (C : ScalarCoding k)
    (p : PresentationCode) : Prop :=
  ∀ r ∈ p.2, PolynomialCode.Valid C p.1 r

noncomputable def PresentationCode.relations {k : Type u} [CommRing k]
    (C : ScalarCoding k) (p : PresentationCode) : Ideal (MvPolynomial (Fin p.1) k) :=
  Ideal.span {r | ∃ c ∈ p.2, PolynomialCode.denote C p.1 c = r}

variable {k : Type u} [Field k]

/-- A finite presentation of the original algebra, identified with the quotient
by exactly the supplied relations. The data passed to algorithms are the codes. -/
structure BasePresentation (C : ScalarCoding k) (A : Type v) [CommRing A] [Algebra k A] where
  code : PresentationCode
  valid : code.Valid C
  eval : MvPolynomial (Fin code.1) k →ₐ[k] A
  surjective : Function.Surjective eval
  exactRelations : code.relations C = RingHom.ker eval.toRingHom

variable {A : Type v} [CommRing A] [Algebra k A]
variable {C : ScalarCoding k}

/-- Elements of the original algebra are represented by polynomials in its generators. -/
noncomputable def BasePresentation.evalCode (P : BasePresentation C A)
    (p : PolynomialCode) : A :=
  P.eval (p.denote C P.code.1)

/-- A numerator and denominator in the original presenting variables. -/
abbrev FractionCode := PolynomialCode × PolynomialCode

def FractionCode.Valid (P : BasePresentation C A) (q : FractionCode) : Prop :=
  q.1.Valid C P.code.1 ∧ q.2.Valid C P.code.1 ∧ P.evalCode q.2 ≠ 0

variable (K : Type w) [Field K] [Algebra A K]

noncomputable def FractionCode.denote (P : BasePresentation C A) (q : FractionCode) : K :=
  algebraMap A K (P.evalCode q.1) / algebraMap A K (P.evalCode q.2)

/-- Presenting variables and relations, together with the image of each
variable as a fraction in the original algebra, in variable order. -/
abbrev EmbeddedPresentation := PresentationCode × List FractionCode

abbrev EmbeddedPresentation.presentation (Q : EmbeddedPresentation) : PresentationCode := Q.1

variable [Algebra k K]

noncomputable def EmbeddedPresentation.eval (P : BasePresentation C A)
    (Q : EmbeddedPresentation) : MvPolynomial (Fin Q.presentation.1) k →ₐ[k] K :=
  MvPolynomial.aeval fun i => (Q.2[i.val]?.map (FractionCode.denote K P)).getD 0

noncomputable def EmbeddedPresentation.image (P : BasePresentation C A)
    (Q : EmbeddedPresentation) : Subalgebra k K :=
  (Q.eval K P).range

/-- Validity includes equality with the full kernel of evaluation. -/
def EmbeddedPresentation.Valid (P : BasePresentation C A) (Q : EmbeddedPresentation) : Prop :=
  Q.presentation.Valid C ∧ Q.2.length = Q.presentation.1 ∧
    (∀ q ∈ Q.2, FractionCode.Valid P q) ∧
    Q.presentation.relations C = RingHom.ker (Q.eval K P).toRingHom

def EmbeddedPresentation.Presents (P : BasePresentation C A)
    (Q : EmbeddedPresentation) (B : Subalgebra k K) : Prop :=
  Q.Valid K P ∧ Q.image K P = B

def EmbeddedPresentation.Intermediate (P : BasePresentation C A)
    (Q : EmbeddedPresentation) : Prop :=
  Q.Valid K P ∧ (∀ b : A, algebraMap A K b ∈ Q.image K P) ∧
    ∀ z ∈ Q.image K P, IsIntegral A z

/-- Interpret a polynomial in the current generators as an element of the image algebra. -/
noncomputable def EmbeddedPresentation.evalCode (P : BasePresentation C A)
    (Q : EmbeddedPresentation) (p : PolynomialCode) : Q.image K P :=
  (Q.eval K P).rangeRestrict (p.denote C Q.presentation.1)

/-- The output generators span the radical of the principal ideal of the original
element in the current algebra. -/
def EmbeddedPresentation.RadicalGenerators (P : BasePresentation C A) (a : A)
    (Q : EmbeddedPresentation) (gs : List PolynomialCode) : Prop :=
  (∀ g ∈ gs, g.Valid C Q.presentation.1) ∧
    ∃ ha : algebraMap A K a ∈ Q.image K P,
      Ideal.span {b | ∃ g ∈ gs, Q.evalCode K P g = b} =
        (Ideal.span ({⟨algebraMap A K a, ha⟩} : Set (Q.image K P))).radical

/-- A single finite program for a fixed original algebra and test element.
Its inputs are valid presentations of any intermediate algebra in the original
fraction field, and its outputs are lists of polynomial representatives. -/
abbrev RadicalAlgorithm [IsDomain A] [IsFractionRing A K] [IsScalarTower k A K]
    (P : BasePresentation C A) (a : A) :=
  Realizer EmbeddedPresentation (List PolynomialCode)
    (fun Q => Q.Intermediate K P ∧ a ≠ 0)
    (fun Q gs => Q.RadicalGenerators K P a gs)

/-- Start the loop using the original relations and the fractions `Xᵢ/1`. -/
def BasePresentation.initialCode (E : EffectiveField k)
    (P : BasePresentation E.toScalarCoding A) : EmbeddedPresentation :=
  let n := P.code.1
  let one : PolynomialCode := [(List.ofFn (fun _ : Fin n => 0), E.oneCode)]
  (P.code, List.ofFn fun i : Fin n =>
    ([(List.ofFn (fun j : Fin n => if j = i then 1 else 0), E.oneCode)], one))

end JointGeometry.Normalization

namespace Specs.GEO02.D02_03.Presentation

set_option linter.checkUnivs false

open JointGeometry JointGeometry.Normalization

universe u v w

abbrev polynomialCodeType := Type
abbrev polynomialCodeValue : polynomialCodeType := PolynomialCode
abbrev presentationCodeType := Type
abbrev presentationCodeValue : presentationCodeType := PresentationCode
abbrev fractionCodeType := Type
abbrev fractionCodeValue : fractionCodeType := FractionCode
abbrev embeddedPresentationType := Type
abbrev embeddedPresentationValue : embeddedPresentationType := EmbeddedPresentation

abbrev polynomialValidType := ∀ {k : Type u}, ScalarCoding k → ℕ → PolynomialCode → Prop
abbrev polynomialValidValue : polynomialValidType := @PolynomialCode.Valid
abbrev polynomialDenoteType := ∀ {k : Type u} [CommRing k], ScalarCoding k →
  (n : ℕ) → PolynomialCode → MvPolynomial (Fin n) k
noncomputable abbrev polynomialDenoteValue : polynomialDenoteType := @PolynomialCode.denote
abbrev presentationValidType := ∀ {k : Type u}, ScalarCoding k → PresentationCode → Prop
abbrev presentationValidValue : presentationValidType := @PresentationCode.Valid
abbrev relationsType := ∀ {k : Type u} [CommRing k], ScalarCoding k →
  (p : PresentationCode) → Ideal (MvPolynomial (Fin p.1) k)
noncomputable abbrev relationsValue : relationsType := @PresentationCode.relations
abbrev basePresentationType := ∀ {k : Type u} [Field k], ScalarCoding k →
  (A : Type v) → [CommRing A] → [Algebra k A] → Type (max u v)
abbrev basePresentationValue : basePresentationType := @BasePresentation

abbrev baseEvalCodeType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k},
    BasePresentation C A → PolynomialCode → A
noncomputable abbrev baseEvalCodeValue : baseEvalCodeType := @BasePresentation.evalCode

abbrev fractionValidType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k},
    BasePresentation C A → FractionCode → Prop
abbrev fractionValidValue : fractionValidType := @FractionCode.Valid

abbrev fractionDenoteType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K],
    BasePresentation C A → FractionCode → K
noncomputable abbrev fractionDenoteValue : fractionDenoteType := @FractionCode.denote

abbrev embeddedEvalType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K] [Algebra k K],
    BasePresentation C A → (Q : EmbeddedPresentation) →
    MvPolynomial (Fin Q.presentation.1) k →ₐ[k] K
noncomputable abbrev embeddedEvalValue : embeddedEvalType := @EmbeddedPresentation.eval

abbrev imageType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K] [Algebra k K],
    BasePresentation C A → EmbeddedPresentation → Subalgebra k K
noncomputable abbrev imageValue : imageType := @EmbeddedPresentation.image

abbrev embeddedValidType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K] [Algebra k K],
    BasePresentation C A → EmbeddedPresentation → Prop
abbrev embeddedValidValue : embeddedValidType := @EmbeddedPresentation.Valid

abbrev presentsType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K] [Algebra k K],
    BasePresentation C A → EmbeddedPresentation → Subalgebra k K → Prop
abbrev presentsValue : presentsType := @EmbeddedPresentation.Presents

abbrev intermediateType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K] [Algebra k K],
    BasePresentation C A → EmbeddedPresentation → Prop
abbrev intermediateValue : intermediateType := @EmbeddedPresentation.Intermediate

abbrev embeddedEvalCodeType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K] [Algebra k K],
    (P : BasePresentation C A) → (Q : EmbeddedPresentation) →
    PolynomialCode → Q.image K P
noncomputable abbrev embeddedEvalCodeValue : embeddedEvalCodeType := @EmbeddedPresentation.evalCode

abbrev radicalGeneratorsType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K] [Algebra k K],
    BasePresentation C A → A → EmbeddedPresentation → List PolynomialCode → Prop
abbrev radicalGeneratorsValue : radicalGeneratorsType := @EmbeddedPresentation.RadicalGenerators

abbrev radicalAlgorithmType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (K : Type w) [Field K] [Algebra A K] [Algebra k K]
    [IsDomain A] [IsFractionRing A K] [IsScalarTower k A K],
    BasePresentation C A → A → Type
abbrev radicalAlgorithmValue : radicalAlgorithmType := @RadicalAlgorithm

abbrev initialCodeType := ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A],
    (E : EffectiveField k) → BasePresentation E.toScalarCoding A → EmbeddedPresentation
abbrev initialCodeValue : initialCodeType := @BasePresentation.initialCode

def polynomialRepresentable : Prop :=
  ∀ {k : Type u} [Field k] (C : ScalarCoding k) (n : ℕ) (p : MvPolynomial (Fin n) k),
    ∃ code : PolynomialCode, code.Valid C n ∧ code.denote C n = p

def baseRepresentable : Prop :=
  ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (C : ScalarCoding k) [Algebra.FiniteType k A], Nonempty (BasePresentation C A)

def baseQuotient : Prop :=
  ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    (P : BasePresentation C A),
    ∃ e : (MvPolynomial (Fin P.code.1) k ⧸ P.code.relations C) ≃ₐ[k] A,
      ∀ p, e (Ideal.Quotient.mk _ p) = P.eval p

def embeddedQuotient : Prop :=
  ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    {K : Type w} [Field K] [Algebra A K] [Algebra k K]
    (P : BasePresentation C A) (Q : EmbeddedPresentation) (B : Subalgebra k K),
    Q.Presents K P B →
    ∃ e : (MvPolynomial (Fin Q.presentation.1) k ⧸ Q.presentation.relations C) ≃ₐ[k] B,
      ∀ p, (e (Ideal.Quotient.mk _ p) : K) = Q.eval K P p

def embeddedRepresentable : Prop :=
  ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A] {C : ScalarCoding k}
    {K : Type w} [Field K] [Algebra A K] [Algebra k K] [IsDomain A] [IsFractionRing A K]
    (P : BasePresentation C A) (B : Subalgebra k K), B.FG →
    ∃ Q : EmbeddedPresentation, Q.Presents K P B

def initialPresents : Prop :=
  ∀ {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (K : Type w) [Field K] [Algebra A K] [Algebra k K] [IsDomain A] [IsFractionRing A K] [IsScalarTower k A K]
    (E : EffectiveField k) (P : BasePresentation E.toScalarCoding A),
    (P.initialCode E).Presents K P (IsScalarTower.toAlgHom k A K).range

end Specs.GEO02.D02_03.Presentation
