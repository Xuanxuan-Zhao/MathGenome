import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_InvariantDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FieldLinear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MonomialCount

namespace JointGeometry.GEO02.ReynoldsProjection

open Invariants IncrementalLinear MvPolynomial MonomialCount
open Specs.GEO02.Arithmetic (Entry mulCode addCode negCode)

variable {k : Type*} [Field k] {n : ℕ} {G : Type*} [Group G]
variable {E : EffectiveField k}

def degreeExponents (n d : ℕ) : List (Exponent n) :=
  (boxExponents (fun _ => d)).filter (fun a => decide (exponentDegree a = d))

abbrev MonomialIndex (n d : ℕ) := Fin (degreeExponents n d).length

noncomputable def exponent {d : ℕ} (i : MonomialIndex n d) : Fin n →₀ ℕ :=
  Exponent.toFinsupp ((degreeExponents n d).get i)

def codeMatrix (input : MatrixGroupInput k n G E) (g : Fin input.codes.length)
    (i j : Fin n) : Code E :=
  ⟨input.codes.get g i j, input.representation (input.index.symm g) i j, by
    simpa only [Equiv.apply_symm_apply] using input.decode_correct (input.index.symm g) i j⟩

/-- Uncollected expansion. Repeated terms are combined when reading coefficients. -/
def multiplyTerms (xs ys : List (Entry E.toEffectiveRing n)) :
    List (Entry E.toEffectiveRing n) :=
  xs.flatMap fun a => ys.map fun b => (a.1 + b.1, mulCode E.toEffectiveRing a.2 b.2)

def variableTerms (M : Fin n → Fin n → Code E) (j : Fin n) :
    List (Entry E.toEffectiveRing n) :=
  (List.finRange n).map fun i => (fun l => if l = i then 1 else 0, M i j)

def substitutedTerms (M : Fin n → Fin n → Code E) (a : Exponent n) :
    List (Entry E.toEffectiveRing n) :=
  ((List.finRange n).flatMap fun j => List.replicate (a j) j).foldr
    (fun j acc => multiplyTerms (variableTerms M j) acc)
    [(0, FieldLinear.one E)]

def readCoefficient (a : Exponent n) : List (Entry E.toEffectiveRing n) → Code E
  | [] => zero E
  | b :: bs =>
    if a = b.1 then addCode E.toEffectiveRing b.2 (readCoefficient a bs)
    else readCoefficient a bs

/-- The row numbering is group-list position followed by monomial position. -/
def codedStack (input : MatrixGroupInput k n G E) (d : ℕ) :
    FieldLinear.CodedMatrix E (input.codes.length * (degreeExponents n d).length)
      (degreeExponents n d).length :=
  fun j => Vector.ofFn fun r =>
    let (g, i) := finProdFinEquiv.symm r
    let xs := substitutedTerms (codeMatrix input g) ((degreeExponents n d).get j)
    let c := readCoefficient ((degreeExponents n d).get i) xs
    if i = j then addCode E.toEffectiveRing c (negCode E.toEffectiveRing (FieldLinear.one E))
    else c

def invariantBasisCodes (input : MatrixGroupInput k n G E) (d : ℕ) :
    FieldLinear.Analysis E (input.codes.length * (degreeExponents n d).length)
      (degreeExponents n d).length :=
  FieldLinear.analyze (codedStack input d)

noncomputable def coordinates (n d : ℕ) :
    degreePiece k n d →ₗ[k] (MonomialIndex n d → k) where
  toFun f i := f.val.coeff (exponent i)
  map_add' f g := by ext i; exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f.val g.val) _
  map_smul' c f := by ext i; exact MvPolynomial.coeff_smul _ _ _

noncomputable def stackedMatrix (input : MatrixGroupInput k n G E) (d : ℕ) :
    Matrix (Fin (input.codes.length * (degreeExponents n d).length)) (MonomialIndex n d) k :=
  fun r j =>
    let (g, i) := finProdFinEquiv.symm r
    (substitution (input.representation (input.index.symm g))
      (monomial (exponent j) 1)).coeff (exponent i) - (if i = j then 1 else 0)

end JointGeometry.GEO02.ReynoldsProjection

namespace Specs.GEO02.D01_01

open JointGeometry JointGeometry.GEO02 JointGeometry.GEO02.Invariants
open JointGeometry.GEO02.ReynoldsProjection MvPolynomial

universe u v

def projection : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] [Fintype G]
    (A : MatrixRepresentation k n G), IsUnit (Fintype.card G : k) →
    ∃ P : MvPolynomial (Fin n) k →ₗ[fixedSubalgebra A] fixedSubalgebra A,
      (∀ f, (P f).val = reynolds A f) ∧
      (∀ a : fixedSubalgebra A, P a.val = a) ∧
      (∀ d (f : degreePiece k n d), (P f.val).val ∈ degreePiece k n d) ∧
      ∀ d, ((degreePiece k n d).map (reynolds A)).comap (degreePiece k n d).subtype =
        degreeFixed A d

def monomialCoordinates : Prop :=
  ∀ (k : Type u) [Field k] (n d : ℕ), Function.Bijective (coordinates (k := k) n d)

def commonKernel : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G]
    {E : EffectiveField k} (input : MatrixGroupInput k n G E) (d : ℕ),
    LinearMap.ker (stackedMatrix input d).mulVecLin =
      (degreeFixed input.representation d).map (coordinates n d)

def codedStackCorrect : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G]
    {E : EffectiveField k} (input : MatrixGroupInput k n G E) (d : ℕ),
    FieldLinear.matrix (codedStack input d) = stackedMatrix input d

def basisAlgorithm : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G]
    {E : EffectiveField k} (input : MatrixGroupInput k n G E) (d : ℕ),
    let result := invariantBasisCodes input d
    let rels := IncrementalLinear.vectorValue ∘ result.relations
    ∃ basis : Module.Basis (Fin result.nullity) k (degreeFixed input.representation d),
      ∀ i, coordinates n d (basis i).val = rels i

set_option linter.checkUnivs false in
def basisAlgorithmType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G]
    {E : EffectiveField k} (input : MatrixGroupInput k n G E) (d : ℕ),
    FieldLinear.Analysis E (input.codes.length * (degreeExponents n d).length)
      (degreeExponents n d).length

end Specs.GEO02.D01_01
