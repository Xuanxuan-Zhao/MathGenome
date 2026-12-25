import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_CADDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn

namespace JointGeometry.Specs.CADProjection

open CAD Polynomial VariableBlocks
open scoped BigOperators

/-- Finite rational storage with explicit exponents. Repeated exponents
are allowed and their coefficients are added. -/
abbrev Code (n : ℕ) := List (Exponent n × ℚ)

namespace Code

noncomputable def denote {n : ℕ} (p : Code n) : RationalPolynomial n :=
  (p.map fun (a, c) => MvPolynomial.monomial (Exponent.toFinsupp a) c).sum

noncomputable def family {n : ℕ} (ps : Finset (Code n)) : Finset (RationalPolynomial n) :=
  ps.image denote

def coeff {n : ℕ} (p : Code n) (a : Exponent n) : ℚ :=
  (p.map fun (b, c) => if a = b then c else 0).sum

def support {n : ℕ} (p : Code n) : Finset (Exponent n) :=
  (p.map Prod.fst).toFinset.filter fun a => p.coeff a ≠ 0

def sortByKey {α β : Type} [LinearOrder β] (s : Finset α)
    (key : α → β) (h : Function.Injective key) : List α :=
  letI : LinearOrder α := LinearOrder.lift' key h
  s.sort

def normalize {n : ℕ} (p : Code n) : Code n :=
  (sortByKey p.support List.ofFn List.ofFn_injective).map fun a => (a, p.coeff a)

def mul {n : ℕ} (p q : Code n) : Code n :=
  p.flatMap fun (a, c) => q.map fun (b, e) => (a + b, c * e)

def constant {n : ℕ} (c : ℚ) : Code n := [(0, c)]

def lastDegree {n : ℕ} (p : Code (n + 1)) : ℕ :=
  p.support.sup fun a => a (Fin.last n)

def lastCoeff {n : ℕ} (p : Code (n + 1)) (i : ℕ) : Code n :=
  (p.filter fun (a, _) => a (Fin.last n) == i).map
    fun (a, c) => (Fin.init a, c)

def derivative {n : ℕ} (p : Code (n + 1)) : Code (n + 1) :=
  p.map fun (a, c) => (Fin.snoc (Fin.init a) (a (Fin.last n) - 1), c * a (Fin.last n))

def derivativeFamily {n : ℕ} (ps : Finset (Code (n + 1))) : Finset (Code (n + 1)) :=
  ps.image normalize ∪ ps.biUnion fun p =>
    ((Finset.range (p.lastDegree + 1)).image fun j => ((derivative^[j]) p).normalize).erase []

private def orderKey {n : ℕ} (p : Code n) : List (List ℕ ×ₗ ℚ) :=
  p.map fun (a, c) => toLex (List.ofFn a, c)

private theorem orderKey_injective {n : ℕ} : Function.Injective (@orderKey n) := by
  apply List.map_injective_iff.mpr
  intro a b h
  have hp : (List.ofFn a.1, a.2) = (List.ofFn b.1, b.2) := congrArg ofLex h
  exact Prod.ext (List.ofFn_injective (congrArg Prod.fst hp)) (congrArg (fun z : List ℕ × ℚ => z.2) hp)

def product {n : ℕ} (ps : Finset (Code n)) : Code n :=
  (sortByKey ps orderKey orderKey_injective).foldr mul (constant 1)

def sylvester {n : ℕ} (p : Code (n + 1)) (d : ℕ) :
    Matrix (Fin (d + (d - 1))) (Fin (d + (d - 1))) (Code n) :=
  .of fun i j => j.addCases
    (fun j₁ => if (j₁ : ℕ) ≤ i ∧ (i : ℕ) ≤ j₁ + (d - 1) then
      let l := (i : ℕ) - j₁ + 1
      (p.lastCoeff l).map fun (a, c) => (a, c * l)
      else [])
    (fun j₁ => if (j₁ : ℕ) ≤ i ∧ (i : ℕ) ≤ j₁ + d then p.lastCoeff (i - j₁) else [])

def det {n : ℕ} : {r : ℕ} → Matrix (Fin r) (Fin r) (Code n) → Code n
  | 0, _ => constant 1
  | r + 1, a => (List.finRange (r + 1)).flatMap fun (j : Fin (r + 1)) =>
      mul (mul (constant ((-1 : ℚ) ^ (j : ℕ))) (a 0 j))
        (det (a.submatrix Fin.succ j.succAbove))

def minors {n m : ℕ} (a : Matrix (Fin m) (Fin m) (Code n)) : Finset (Code n) :=
  (Finset.Icc 1 m).biUnion fun r =>
    let selections := (Finset.univ : Finset (Fin m)).powersetCard r
    selections.attach.biUnion fun rows =>
      selections.attach.image fun cols =>
        det (a.submatrix (rows.val.orderEmbOfFin (Finset.mem_powersetCard.mp rows.property).2)
          (cols.val.orderEmbOfFin (Finset.mem_powersetCard.mp cols.property).2))

def projectProduct {n : ℕ} (p : Code (n + 1)) : Finset (Code n) :=
  ((Finset.range (p.lastDegree + 1)).image p.lastCoeff) ∪
    (Finset.Icc 1 p.lastDegree).biUnion fun d => minors (p.sylvester d)

/-- One executable projection step. Each subfamily uses one representative
for each distinct polynomial in the derivative closure. -/
def project {n : ℕ} (ps : Finset (Code (n + 1))) : Finset (Code (n + 1)) × Finset (Code n) :=
  let hs := derivativeFamily ps
  (hs, (hs.powerset.erase ∅).biUnion fun sub => projectProduct (product sub))

end Code

def projectType :=
  ∀ {n : ℕ}, Finset (Code (n + 1)) → Finset (Code (n + 1)) × Finset (Code n)

def codeCovers : Prop :=
  ∀ n, Function.Surjective (@Code.denote n)

def projectionExact : Prop :=
  ∀ {n : ℕ} (ps : Finset (Code (n + 1))),
    Code.family (Code.project ps).1 = derivativeClosure (Code.family ps) ∧
    Code.family (Code.project ps).2 = CAD.project (Code.family ps)

def projectCoefficients : Prop :=
  ∀ {n : ℕ} (fs : Finset (RationalPolynomial (n + 1)))
    (sub : Finset (RationalPolynomial (n + 1))), sub ⊆ derivativeClosure fs → sub.Nonempty →
    ∀ i ≤ (lastVariableValue ℚ n (∏ f ∈ sub, f)).natDegree,
      lastCoefficientValue (∏ f ∈ sub, f) i ∈ CAD.project fs

def projectMinors : Prop :=
  ∀ {n : ℕ} (fs : Finset (RationalPolynomial (n + 1)))
    (sub : Finset (RationalPolynomial (n + 1))), sub ⊆ derivativeClosure fs → sub.Nonempty →
    let p := lastVariableValue ℚ n (∏ f ∈ sub, f)
    ∀ d, 1 ≤ d → d ≤ p.natDegree →
      ∀ r, 1 ≤ r →
        ∀ (rows cols : Finset (Fin (d + (d - 1)))) (hr : rows.card = r) (hc : cols.card = r),
          matrixMinor (sylvesterAtDegree p d) rows cols hr hc ∈ CAD.project fs

def zeroProductProjection : Prop :=
  ∀ n, productProjection (0 : RationalPolynomial (n + 1)) = {0}

universe u v

def specializeCoeff : Prop :=
  ∀ {L : Type u} [CommRing L] [Algebra ℚ L] {n : ℕ} (x : Fin n → L)
    (f : RationalPolynomial (n + 1)) (i : ℕ),
    (specializeLastValue x f).coeff i = MvPolynomial.aeval x (lastCoefficientValue f i)

def specializeDerivative : Prop :=
  ∀ {L : Type u} [CommRing L] [Algebra ℚ L] {n : ℕ} (x : Fin n → L)
    (f : RationalPolynomial (n + 1)) (j : ℕ),
    specializeLastValue x ((lastVariableValue ℚ n).symm
      ((Polynomial.derivative^[j]) (lastVariableValue ℚ n f))) =
        (Polynomial.derivative^[j]) (specializeLastValue x f)

def specializeProduct : Prop :=
  ∀ {L : Type u} [CommRing L] [Algebra ℚ L] {n : ℕ} (x : Fin n → L)
    (sub : Finset (RationalPolynomial (n + 1))),
    specializeLastValue x (∏ f ∈ sub, f) = ∏ f ∈ sub, specializeLastValue x f

def mapSylvesterAtDegree : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] (e : A →+* B)
    (p : Polynomial A) (d : ℕ),
    e.mapMatrix (sylvesterAtDegree p d) = sylvesterAtDegree (p.map e) d

def mapMatrixMinor : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] (e : A →+* B)
    {m r : ℕ} (a : Matrix (Fin m) (Fin m) A)
    (rows cols : Finset (Fin m)) (hr : rows.card = r) (hc : cols.card = r),
    e (matrixMinor a rows cols hr hc) = matrixMinor (e.mapMatrix a) rows cols hr hc

/-- The matrix uses the actual specialized degree when it is positive,
which can be strictly smaller than the symbolic degree. -/
def specializeAtActualDegree : Prop :=
  ∀ {L : Type u} [CommRing L] [Algebra ℚ L] {n : ℕ} (x : Fin n → L)
    (f : RationalPolynomial (n + 1)) {d : ℕ},
    (specializeLastValue x f).natDegree ≤ d →
    (MvPolynomial.aeval x).toRingHom.mapMatrix
      (sylvesterAtDegree (lastVariableValue ℚ n f) d) =
      (specializeLastValue x f).sylvester (specializeLastValue x f).derivative d (d - 1)

end JointGeometry.Specs.CADProjection
