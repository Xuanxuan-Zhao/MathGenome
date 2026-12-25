import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_Clear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_Lines
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FieldLinear

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace Specs.JointGeometry.PlaneCurveRiemannRoch

open PlaneCurve PlaneCurveClear
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open Specs.SchemeFoundations.ProjectiveDehomogenization (dehomogenize)
open PlaneCurveCharts (chartPolynomials)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The local jet vanishes exactly when the section has the required order. -/
def JetOrder : Prop :=
  ∀ (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C) (_ : IsGeometricallyIntegral C)
    (M : Comparison) (m : ℤ) (P : ClosedPoint C) (i : Fin 3)
    (hi : P.val ∈ modelOpen C M i) (s : Γ(twist C M m, ⊤)) (n : ℕ),
    jet C M m P i hi n s = 0 ↔ (↑(n : ℤ) : WithTop ℤ) ≤ sectionOrder C hC M m P i hi s

/-- Only the support of the required effective divisor contributes equations. -/
def FiniteJetConditions : Prop :=
  ∀ (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C) (_ : IsGeometricallyIntegral C)
    (M : Comparison) (m : ℤ) (B : Divisor C) (_ : ∀ P, 0 ≤ B P)
    (s : Γ(twist C M m, ⊤)),
    (∀ (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ modelOpen C M i),
      (↑(B P) : WithTop ℤ) ≤ sectionOrder C hC M m P i hi s) ↔
    ∀ P ∈ B.support, ∀ (i : Fin 3) (hi : P.val ∈ modelOpen C M i),
      jet C M m P i hi (B P).toNat s = 0

/-- The value of a form in the function field, in a specified nonempty chart. -/
def formValue (C : Data ℚ) [IsIntegral (scheme C)] (i : Fin 3)
    [Nonempty (standardOpen C i)] (p : MvPolynomial (Fin 3) ℚ) : functionField C :=
  (scheme C).germToFunctionField _ (chartPolynomials C i (dehomogenize ℚ i p))

/-- Semantic correctness of a finite basis of ratios with a common denominator. -/
def IsRatioBasis (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (D : Divisor C) (m : ℕ) (h : Equation ℚ m) {n : ℕ} (p : Fin n → Equation ℚ m) : Prop :=
  letI : Module ℚ (functionField C) := Module.compHom _ (fieldScalars C)
  ∀ (i : Fin 3) [Nonempty (standardOpen C i)],
    formValue C i h.val ≠ 0 ∧
    LinearIndependent ℚ (fun j => formValue C i (p j).val / formValue C i h.val) ∧
    (Submodule.span ℚ (Set.range fun j => formValue C i (p j).val / formValue C i h.val) :
      Set (functionField C)) = riemannRoch C hC D

/-- Existence of homogeneous representatives for a basis obtained by clearing poles. -/
def RatioBasisExists : Prop :=
  ∀ (C : Data ℚ) (_ : 2 ≤ C.degree) (hC : IsSmooth C) (hI : IsGeometricallyIntegral C)
    (input : RationalDivisorInput C) (D : Divisor C) (_ : RepresentsDivisor C input D),
    letI : GeometricallyIntegral (structureMap C) := hI
    letI : IsIntegral (scheme C) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
    ∃ (m n : ℕ) (h : Equation ℚ m) (p : Fin n → Equation ℚ m),
      (positiveSupport C D = ∅ → m = 0 ∧ h.val = 1) ∧ IsRatioBasis C hC D m h p


open PlaneCurveLines
open Specs.GEO02.RationalFactorization (Output Correct)

/-- Each weighted line contributes the factor valuations multiplied by its exponent. -/
abbrev FactoredLine := Line × ℕ × Output

def lineProduct (lines : List FactoredLine) : MvPolynomial (Fin 3) ℚ :=
  (lines.map fun (L, n, _) => L.form ^ n).prod

def lineContributions (C : Data ℚ) (lines : List FactoredLine) : List (SupportCode × ℤ) :=
  lines.flatMap fun (L, n, out) =>
    (entries C L out.2).map fun (p, e) => (.inl (L, p), (n : ℤ) * e)

def requiredContributions (C : Data ℚ) (lines : List FactoredLine)
    (input : RationalDivisorInput C) : List (SupportCode × ℤ) :=
  lineContributions C lines ++ input.map (fun (v, n) => (.inr v.coordinates, -n))

/-- Combining factor exponents and subtracting the input multiplicities computes the
coefficients of the required jet divisor, including at nonrational points. -/
def CollectsOrders (merge : List (SupportCode × ℤ) → List (SupportCode × ℤ)) : Prop :=
  ∀ (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C) (_ : IsGeometricallyIntegral C)
    (_ : 2 ≤ C.degree) (M : Comparison) (m : ℕ) (s : Γ(twist C M m, ⊤))
    (lines : List FactoredLine) (input : RationalDivisorInput C) (D H : Divisor C),
    (∀ x ∈ lines, Correct (restriction C x.1) x.2.2) →
    RepresentsForm C M m (lineProduct lines) s → HasZeroDivisor C hC M m s H →
    RepresentsDivisor C input D →
    let collected := merge (requiredContributions C lines input)
    (∀ y ∈ collected, ∃ P, representsSupport C y.1 P) ∧
    (collected.map Prod.fst).Pairwise
      (fun x y => ∀ P, ¬ (representsSupport C x P ∧ representsSupport C y P)) ∧
    ∀ P, supportWeight C P collected = H P - D P


open _root_.JointGeometry.GEO02.FieldLinear
open _root_.JointGeometry.GEO02.IncrementalLinear (vectorValue)

/-- If the section coordinates are compatible with the assembled jet matrix, the
computed nullspace relations transported through the clearing isomorphism give a basis. -/
def KernelTransport : Prop :=
  ∀ {E : _root_.JointGeometry.EffectiveField ℚ} {d n : ℕ} (A : CodedMatrix E d n)
    {W : Type} [AddCommGroup W] [Module ℚ W]
    (V : Submodule ℚ W) (e : LinearMap.ker (matrix A).mulVecLin ≃ₗ[ℚ] V),
    ∃ b : Fin (analyze A).nullity → LinearMap.ker (matrix A).mulVecLin,
      (∀ j, (b j).val = vectorValue ((analyze A).relations j)) ∧
      LinearIndependent ℚ (fun j => (e (b j)).val) ∧
      Submodule.span ℚ (Set.range fun j => (e (b j)).val) = V

open _root_.JointGeometry.GEO02.IncrementalLinear (Code)

/-- Analyze the rows of the matrix of equation multiples. The rejected-row
relations are coordinate functionals on the quotient by the columns. -/
def rowAnalysis {K : Type} [Field K] {E : _root_.JointGeometry.EffectiveField K}
    {d n : ℕ} (B : CodedMatrix E d n) : Analysis E n d :=
  analyze fun i => Vector.ofFn (fun j => (B j).get i)

def quotientCoordinates {K : Type} [Field K] {E : _root_.JointGeometry.EffectiveField K}
    {d n : ℕ} (B : CodedMatrix E d n) : CodedMatrix E (rowAnalysis B).nullity d :=
  fun i => Vector.ofFn (fun j => ((rowAnalysis B).relations j).get i)

/-- The coordinate matrix identifies the quotient with a full coordinate space.
Representatives of its unit vectors are the standard vectors at rejected rows. -/
def QuotientCoordinatesCorrect : Prop :=
  ∀ {K : Type} [Field K] {E : _root_.JointGeometry.EffectiveField K}
    {d n : ℕ} (B : CodedMatrix E d n),
    let N := (matrix (quotientCoordinates B)).mulVecLin
    LinearMap.ker N = LinearMap.range (matrix B).mulVecLin ∧
    Function.Surjective N ∧
    ∀ j, N (Pi.single ((rowAnalysis B).rejected j) 1) = Pi.single j 1


/-- The homogeneous monomial coordinates of a representative of a quotient class. -/
def liftCoordinates {K : Type} [Field K] {E : _root_.JointGeometry.EffectiveField K}
    {d n : ℕ} (B : CodedMatrix E d n) (x : Fin (rowAnalysis B).nullity → K) : Fin d → K :=
  ∑ j, x j • Pi.single ((rowAnalysis B).rejected j) 1

def SectionCoordinates : Prop :=
  ∀ {K : Type} [Field K] {E : _root_.JointGeometry.EffectiveField K}
    {d n : ℕ} (B : CodedMatrix E d n) {V : Type} [AddCommGroup V] [Module K V]
    (r : (Fin d → K) →ₗ[K] V), Function.Surjective r →
    LinearMap.ker r = LinearMap.range (matrix B).mulVecLin →
    ∃ e : (Fin (rowAnalysis B).nullity → K) ≃ₗ[K] V,
      ∀ x, e x = r (liftCoordinates B x)

/-- Transform the computed kernel vectors into any ambient space where the
coordinate isomorphism identifies the finite jet conditions with a submodule. -/
def SolutionBasis : Prop :=
  ∀ {E : _root_.JointGeometry.EffectiveField ℚ} {d n : ℕ} (A : CodedMatrix E d n)
    {W U : Type} [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U]
    (V : Submodule ℚ W) (L : Submodule ℚ U) (g : (Fin n → ℚ) ≃ₗ[ℚ] W) (e : V ≃ₗ[ℚ] L),
    (∀ x, (matrix A).mulVecLin x = 0 ↔ g x ∈ V) →
    ∃ b : Fin (analyze A).nullity → V,
      (∀ j, (b j).val = g (vectorValue ((analyze A).relations j))) ∧
      LinearIndependent ℚ (fun j => (e (b j)).val) ∧
      Submodule.span ℚ (Set.range fun j => (e (b j)).val) = L

/-- Testing every power-basis coefficient of a truncated jet gives rational
homogeneous equations. For a rational point the basis is the singleton (1). -/
def JetPowerBasis : Prop :=
  ∀ (g : Polynomial ℚ) [Fact (Irreducible g)] (hg : g.Monic) (N : ℕ)
    (p : Polynomial (AdjoinRoot g)),
    (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial (AdjoinRoot g))))
      p = 0) ↔
    ∀ (j : Fin N) (k : Fin g.natDegree),
      (AdjoinRoot.modByMonicHom hg (p.coeff j)).coeff k = 0

/-- Correctness of the final matrix calculation. The matrix test compares its
kernel with the finitely many computed jets in section coordinates. -/
def RatioBasisFromJets : Prop :=
  ∀ (C : Data ℚ) (hC : IsSmooth C) (hI : IsGeometricallyIntegral C)
    (M : Comparison) (m : ℕ) (D H : Divisor C)
    (h : Equation ℚ m) (s : Γ(twist C M m, ⊤)),
    letI : GeometricallyIntegral (structureMap C) := hI
    letI : IsIntegral (scheme C) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
    ∀ {E : _root_.JointGeometry.EffectiveField ℚ} {d n : ℕ}
      (A : CodedMatrix E d n)
      (g : (Fin n → ℚ) ≃ₗ[ℚ] PlaneCurveSections.Sections C M m)
      (p : (Fin n → ℚ) → Equation ℚ m),
      RepresentsForm C M m h.val s →
      HasZeroDivisor C hC M m s H → (∀ P, max 0 (D P) ≤ H P) →
      (∀ i [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0) →
      (∀ x, RepresentsForm C M m (p x).val (g x)) →
      (∀ x, (matrix A).mulVecLin x = 0 ↔ ∀ P ∈ (H - D).support,
        ∃ (i : Fin 3) (hi : P.val ∈ modelOpen C M i),
          jet C M m P i hi ((H - D) P).toNat (g x) = 0) →
      IsRatioBasis C hC D m h
        (fun j => p (vectorValue ((analyze A).relations j)))


open PlaneCurveCharts (Indices equation evaluation)
open PlaneCurveJets (formEvaluation)

/-- Substitution at a normalized homogeneous presentation computes a vanishing
test at the represented closed point. One chart suffices for this local test. -/
def JetAtCoordinates : Prop :=
  ∀ (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C) (_ : IsGeometricallyIntegral C)
    (M : Comparison) (m : ℕ),
    ∃ r : Equation ℚ m →ₗ[ℚ] PlaneCurveSections.Sections C M m,
      Function.Surjective r ∧ LinearMap.ker r = PlaneCurveSectionsAndJets.equationMultiples C m ∧
      (∀ p, RepresentsForm C M m p.val (r p)) ∧
      ∀ (i : Fin 3) (K : Type) [Field K] [Algebra ℚ K]
        [Module.Finite ℚ K] [Algebra.IsSeparable ℚ K]
        (w : Fin 3 → K) (_ : w i = 1) (P : ClosedPoint C),
        (∀ d (f : MvPolynomial (Fin 3) ℚ), f.IsHomogeneous d →
          (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔ MvPolynomial.aeval w f = 0)) →
        let x := fun j : Indices i => w j.val
        (∃ j, MvPolynomial.aeval x (MvPolynomial.pderiv j (equation C i)) ≠ 0) ∧
        ∀ j, MvPolynomial.aeval x (MvPolynomial.pderiv j (equation C i)) ≠ 0 →
        ∃ hi : P.val ∈ modelOpen C M i, ∀ (N : ℕ) (p : Equation ℚ m),
          formEvaluation C i x j N p.val = 0 ↔
            (↑(N : ℤ) : WithTop ℤ) ≤ sectionOrder C hC M m P i hi (r p)


/-- A form is a finite list of rational coefficients and exponent triples. -/
abbrev FormCode := List ((Fin 3 → ℕ) × ℚ)

def FormCode.value (p : FormCode) : MvPolynomial (Fin 3) ℚ :=
  (p.map fun (a, c) => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) c).sum

structure InputCode where
  degree : ℕ
  equation : FormCode
  divisor : List ((Fin 3 → ℚ) × ℤ)

structure BasisCode where
  degree : ℕ
  denominator : FormCode
  numerators : List FormCode

/-- The scalar and exponent data of the input, before selecting any projective charts. -/
def RepresentsInput (input : InputCode) (C : Data ℚ) (divisor : RationalDivisorInput C) : Prop :=
  input.degree = C.degree ∧ input.equation.value = C.equation.val ∧
    input.divisor = divisor.map (fun (v, m) => (v.coordinates, m))

/-- The end-to-end specification for a computation on the finite coefficient data. -/
def ComputesRiemannRoch (run : InputCode → BasisCode) : Prop :=
  ∀ (input : InputCode) (C : Data ℚ) (_ : 2 ≤ C.degree)
    (hC : IsSmooth C) (hI : IsGeometricallyIntegral C) (divisor : RationalDivisorInput C)
    (D : Divisor C) (_ : RepresentsInput input C divisor) (_ : RepresentsDivisor C divisor D),
    letI : GeometricallyIntegral (structureMap C) := hI
    letI : IsIntegral (scheme C) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
    let out := run input
    ∃ (h : Equation ℚ out.degree) (p : Fin out.numerators.length → Equation ℚ out.degree),
      h.val = out.denominator.value ∧ (∀ j, (p j).val = (out.numerators.get j).value) ∧
      (positiveSupport C D = ∅ → out.degree = 0 ∧ h.val = 1) ∧
      IsRatioBasis C hC D out.degree h p


abbrev SupportAlgorithm :=
  (C : Data ℚ) → IsGeometricallyIntegral C → 2 ≤ C.degree →
    List (Line × ℕ) → RationalDivisorInput C → List (SupportCode × ℤ)

/-- The finite support calculation for specified weighted rational lines. -/
def SupportAlgorithmCorrect (run : SupportAlgorithm) : Prop :=
  ∀ (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C) (hI : IsGeometricallyIntegral C)
    (hd : 2 ≤ C.degree) (M : Comparison) (m : ℕ) (s : Γ(twist C M m, ⊤))
    (lines : List (Line × ℕ)) (input : RationalDivisorInput C) (D H : Divisor C),
    RepresentsForm C M m (lines.map (fun (L, n) => L.form ^ n)).prod s →
    HasZeroDivisor C hC M m s H → RepresentsDivisor C input D →
    let out := run C hI hd lines input
    (∀ y ∈ out, ∃ P, representsSupport C y.1 P) ∧
    (out.map Prod.fst).Pairwise
      (fun x y => ∀ P, ¬ (representsSupport C x P ∧ representsSupport C y P)) ∧
    ∀ P, supportWeight C P out = H P - D P


/-- A rational point yields a normalized rational line through it. -/
def LineThroughPoint (line : (Fin 3 → ℚ) → Line) : Prop :=
  ∀ v, MvPolynomial.eval v (line v).form = 0

/-- The positive part of the rational input has one finite representative per point. -/
def PositiveInputCorrect
    (collect : (C : Data ℚ) → RationalDivisorInput C → List ((Fin 3 → ℚ) × ℕ)) : Prop :=
  ∀ (C : Data ℚ) (input : RationalDivisorInput C) (D : Divisor C),
    RepresentsDivisor C input D →
    (∀ a ∈ collect C input, ∃ P, representsSupport C (.inr a.1) P ∧ (a.2 : ℤ) = D P ∧ 0 < D P) ∧
    ((collect C input).map Prod.fst).Pairwise (fun v w => ∀ P,
      ¬ (representsSupport C (.inr v) P ∧ representsSupport C (.inr w) P)) ∧
    ∀ P, 0 < D P ↔ ∃ a ∈ collect C input, representsSupport C (.inr a.1) P


/-- The product of the computed positive-support lines clears the input divisor. -/
def PositiveLineDenominator
    (run : (C : Data ℚ) → RationalDivisorInput C → List (Line × ℕ)) : Prop :=
  ∀ (C : Data ℚ) (hC : IsSmooth C) (hI : IsGeometricallyIntegral C) (_ : 2 ≤ C.degree)
    (M : Comparison) (input : RationalDivisorInput C) (D : Divisor C),
    RepresentsDivisor C input D →
    letI : GeometricallyIntegral (structureMap C) := hI
    letI : IsIntegral (scheme C) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
    let lines := run C input
    let m := (lines.map Prod.snd).sum
    let h := (lines.map (fun (L, n) => L.form ^ n)).prod
    h.IsHomogeneous m ∧ (positiveSupport C D = ∅ → m = 0 ∧ h = 1) ∧
      ∃ (s : Γ(twist C M m, ⊤)) (H : Divisor C),
        RepresentsForm C M m h s ∧
        (∀ i [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0) ∧
        HasZeroDivisor C hC M m s H ∧ ∀ P, max 0 (D P) ≤ H P


/-- The field used for a specific support code. -/
def supportRing (a : SupportCode) : Type :=
  match a with
  | .inl (_, p) => pointRing p
  | .inr _ => ℚ

instance (a : SupportCode) : CommRing (supportRing a) := by
  rcases a with ⟨L,p⟩ | v <;> unfold supportRing <;> infer_instance

instance (a : SupportCode) : Algebra ℚ (supportRing a) := by
  rcases a with ⟨L,p⟩ | v <;> unfold supportRing <;> infer_instance

abbrev SupportChart := SupportCode → Fin 3
abbrev SupportVector := ∀ a : SupportCode, Fin 3 → supportRing a

/-- A normalized homogeneous presentation of a support point in its computed chart. -/
def SupportPresentation (chart : SupportChart) (vector : SupportVector) : Prop :=
  ∀ (C : Data ℚ) (a : SupportCode) (P : ClosedPoint C), representsSupport C a P →
    vector a (chart a) = 1 ∧
    (∀ d (f : MvPolynomial (Fin 3) ℚ), f.IsHomogeneous d →
      (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔ MvPolynomial.aeval (vector a) f = 0))


/-- Exact reduction to the power-basis representative of a residue element. -/
def RemainderAlgorithmCorrect : Prop :=
  ∃ run : Polynomial ℚ → Polynomial ℚ → Polynomial ℚ,
    ∀ (g p : Polynomial ℚ), g.Monic → run g p = p %ₘ g


open _root_.JointGeometry.GEO02.IncrementalLinear (value)

/-- Form the rational matrix by testing each standard section coordinate against
every scalar component of every local jet. -/
def stackJetMatrix {E : _root_.JointGeometry.EffectiveField ℚ} {n d r : ℕ}
    (encode : ℚ → Code E) (size : Fin r → ℕ) (rows : Fin d ≃ (Σ a, Fin (size a)))
    {V : Type} [AddCommGroup V] [Module ℚ V] (g : (Fin n → ℚ) →ₗ[ℚ] V)
    (J : ∀ a : Fin r, V →ₗ[ℚ] (Fin (size a) → ℚ)) : CodedMatrix E d n :=
  fun j => Vector.ofFn fun i => encode (J (rows i).1 (g (Pi.single j 1)) (rows i).2)

def StackedJetMatrix : Prop :=
  ∀ {E : _root_.JointGeometry.EffectiveField ℚ} {n d r : ℕ} (encode : ℚ → Code E)
    (_ : ∀ q, value (encode q) = q) (size : Fin r → ℕ) (rows : Fin d ≃ (Σ a, Fin (size a)))
    {V : Type} [AddCommGroup V] [Module ℚ V] (g : (Fin n → ℚ) →ₗ[ℚ] V)
    (J : ∀ a : Fin r, V →ₗ[ℚ] (Fin (size a) → ℚ)) (x : Fin n → ℚ),
    (matrix (stackJetMatrix encode size rows g J)).mulVecLin x = 0 ↔
      ∀ a, J a (g x) = 0

/-- The coefficients of a truncated polynomial, expressed in the selected rational
basis of its residue field. -/
def flattenJet {K : Type} [Field K] [Algebra ℚ K] {r : ℕ}
    (b : Module.Basis (Fin r) ℚ K) (N : ℕ) :
    PlaneCurveJets.Truncated K N →ₗ[ℚ] (Fin N × Fin r → ℚ) :=
  LinearMap.pi fun i =>
    (b.coord i.2).comp
      (((Polynomial.lcoeff K i.1).comp
        (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow N))).restrictScalars ℚ)

def FlattenJetCorrect : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℚ K] {r : ℕ}
    (b : Module.Basis (Fin r) ℚ K) (N : ℕ),
    Function.Injective (flattenJet b N)


open PlaneCurveJets (Expression)

/-- Exact operations on finite representatives of a residue field. -/
structure ResidueOperations (R : Type*) where
  constant : ℚ → R
  add : R → R → R
  mul : R → R → R
  sub : R → R → R
  div : R → R → R

/-- Interpretation of the finite scalar operations used by the jet recurrence. -/
structure ResidueOperations.Realizes {R K : Type*} [Field K] [Algebra ℚ K]
    (A : ResidueOperations R) (value : R → K) : Prop where
  constant : ∀ q, value (A.constant q) = algebraMap ℚ K q
  add : ∀ x y, value (A.add x y) = value x + value y
  mul : ∀ x y, value (A.mul x y) = value x * value y
  sub : ∀ x y, value (A.sub x y) = value x - value y
  div : ∀ x y, value (A.div x y) = value x / value y

/-- The derivative test and the coefficients of a substituted jet on finite representatives. -/
structure ResidueJetAlgorithm where
  derivative : ∀ {R σ : Type} [DecidableEq σ],
    ResidueOperations R → Expression ℚ σ → (σ → R) → σ → R
  coefficient : ∀ {R σ : Type} [DecidableEq σ],
    ResidueOperations R → Expression ℚ σ → Expression ℚ σ → (σ → R) → σ → ℕ → ℕ → R

def ResidueJetAlgorithmCorrect : Prop :=
  ∃ run : ResidueJetAlgorithm,
    ∀ {R K σ : Type} [Field K] [Algebra ℚ K] [DecidableEq σ]
      (A : ResidueOperations R) (value : R → K) (_ : A.Realizes value)
      (F : Expression ℚ σ) (x : σ → R) (v : σ),
      value (run.derivative A F x v) =
        MvPolynomial.aeval (value ∘ x) (MvPolynomial.pderiv v F.polynomial) ∧
      ∀ (f : Expression ℚ σ) (N j : ℕ),
        value (run.coefficient A F f x v N j) =
          (PlaneCurveJets.substitute (value ∘ x) v
            (PlaneCurveJets.solution F.polynomial (value ∘ x) v N) f.polynomial).coeff j

/-- Exact rational operations with a finite encoding for every rational number. -/
def EffectiveRationals : Prop :=
  ∃ (E : _root_.JointGeometry.EffectiveField ℚ) (encode : ℚ → ℕ),
    ∀ q, E.toScalarCoding.decode (encode q) = some q

/-- Polynomial representatives for rational residue extensions. -/
def EffectiveResidueOperations : Prop :=
  ∃ run : Polynomial ℚ → ResidueOperations (Polynomial ℚ),
    ∀ (g : Polynomial ℚ) [Fact (Irreducible g)], g.Monic →
      (run g).Realizes (AdjoinRoot.mk g)

/-- Testing a computed block of rational coefficients checks vanishing in the truncated
local parameter, with residue field presented by a monic irreducible polynomial. -/
def ResidueJetRowsCorrect : Prop :=
  ∃ run : (g : Polynomial ℚ) → ∀ {σ : Type} [DecidableEq σ],
      Expression ℚ σ → Expression ℚ σ → (σ → Polynomial ℚ) → σ →
      (N : ℕ) → Fin N → Fin g.natDegree → ℚ,
    ∀ (g : Polynomial ℚ) [Fact (Irreducible g)], g.Monic →
    ∀ {σ : Type} [DecidableEq σ] (F f : Expression ℚ σ)
      (x : σ → Polynomial ℚ) (v : σ) (N : ℕ),
      let a := AdjoinRoot.mk g ∘ x
      (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial (AdjoinRoot g))))
        (PlaneCurveJets.substitute a v (PlaneCurveJets.solution F.polynomial a v N) f.polynomial) = 0)
        ↔ ∀ j k, run g F f x v N j k = 0


/-- The data-only support algorithm returns the normalized denominator lines and the
signed jet orders, with no scheme-theoretic input to the computation. -/
abbrev RawSupportAlgorithm := InputCode → List (Line × ℕ) × List (SupportCode × ℤ)

def RawSupportCorrect : Prop :=
  ∃ run : RawSupportAlgorithm,
    ∀ (C : Data ℚ) (hC : IsSmooth C) (hI : IsGeometricallyIntegral C) (_ : 2 ≤ C.degree)
      (M : Comparison) (input : InputCode) (d : RationalDivisorInput C) (D : Divisor C),
      RepresentsInput input C d → RepresentsDivisor C d D →
      letI : GeometricallyIntegral (structureMap C) := hI
      letI : IsIntegral (scheme C) :=
        GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
      let out := run input
      let m := (out.1.map Prod.snd).sum
      let h := (out.1.map (fun (L, n) => L.form ^ n)).prod
      h.IsHomogeneous m ∧ (positiveSupport C D = ∅ → m = 0 ∧ h = 1) ∧
      ∃ (s : Γ(twist C M m, ⊤)) (H : Divisor C),
        RepresentsForm C M m h s ∧
        (∀ i [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0) ∧
        HasZeroDivisor C hC M m s H ∧ (∀ P, max 0 (D P) ≤ H P) ∧
        (∀ y ∈ out.2, ∃ P, representsSupport C y.1 P) ∧
        (out.2.map Prod.fst).Pairwise
          (fun x y => ∀ P, ¬ (representsSupport C x P ∧ representsSupport C y P)) ∧
        ∀ P, supportWeight C P out.2 = H P - D P

/-- A finite algorithm on rational coefficient data computes a basis of the
Riemann–Roch space for each represented smooth, geometrically integral input. -/
def ComputingRiemannRoch : Prop :=
  ∃ run : InputCode → BasisCode, ComputesRiemannRoch run

end Specs.JointGeometry.PlaneCurveRiemannRoch
