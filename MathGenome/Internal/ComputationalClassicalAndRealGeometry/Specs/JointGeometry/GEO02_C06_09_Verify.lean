import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08_Lift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09_Truth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_RootIsolation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06_Candidates

namespace JointGeometry.Specs.CAD.Verify

open OrderedRing CADProjection CADLift VariableBlocks
open Truth (Quantifier realPoint matrixPolynomials stackIndex)
open _root_.Specs.JointGeometry.GEO13_Cylinders (pointCell stackCell)
open scoped BigOperators

/-- A rational polynomial (ascending coefficients) and two rational endpoints. -/
structure RawCoordinate where
  coefficients : List ℚ
  lower : ℚ
  upper : ℚ

noncomputable def RawCoordinate.denote (c : RawCoordinate) : CoordinateCode :=
  ⟨JointGeometry.GEO02_C05_06_Candidates.Specs.decode c.coefficients, c.lower, c.upper⟩

/-- The prefix order puts the free levels first. A free level builds a stack
but does not propagate a quantifier. -/
inductive Schedule : ℕ → Type
  | done {n : ℕ} (matrix : Formula ℚ n) : Schedule n
  | step {n : ℕ} (binder : Option Quantifier) (rest : Schedule (n + 1)) : Schedule n

def Schedule.ofPrefix {m : ℕ} (matrix : Formula ℚ m) :
    {n : ℕ} → Truth.Prefix m n → Schedule n
  | _, .done => .done matrix
  | _, .step q rest => .step (some q) (ofPrefix matrix rest)

def Schedule.addFreeLevels : (n : ℕ) → Schedule n → Schedule 0
  | 0, s => s
  | n + 1, s => addFreeLevels n (.step none s)

def Schedule.WellFormed : {n : ℕ} → Schedule n → Bool → Prop
  | _, .done matrix, _ => matrix.IsQF
  | _, .step none rest, free => free = true ∧ rest.WellFormed true
  | _, .step (some _) rest, _ => rest.WellFormed false

noncomputable def Schedule.family : {n : ℕ} → Schedule n → Finset (RationalPolynomial n)
  | _, .done matrix => matrixPolynomials matrix
  | _, .step _ rest => project rest.family

/-- The suffix formula is present beginning at the last free level. -/
def Schedule.formula : {n : ℕ} → Schedule n → Option (Formula ℚ n)
  | _, .done matrix => some matrix
  | _, .step none _ => none
  | _, .step (some q) rest =>
    rest.formula.map (fun f => match q with | .ex => .ex f | .all => .all f)

structure RawSample (n : ℕ) where
  coordinates : List RawCoordinate
  signs : List (CADProjection.Code n × SignType)
  truth : Option Bool

/-- Truth labels are supplied from the last free level onward. Polynomial
labels must cover the tracked family, and every supplied label is checked. -/
noncomputable def RawSample.denote {n : ℕ} (s : RawSample n)
    (hlen : s.coordinates.length = n) : Sample n where
  coordinates i := (s.coordinates.get (i.cast hlen.symm)).denote
  signs := s.signs.map fun (p, sign) => (p.denote, sign)
  truth := s.truth

mutual
  inductive RawTree : ℕ → Type
    | leaf {n : ℕ} (sample : RawSample n) : RawTree n
    | branch {n : ℕ} (sample : RawSample n) (count : ℕ)
        (children : RawChildren (n + 1)) : RawTree n
  inductive RawChildren : ℕ → Type
    | nil {n : ℕ} : RawChildren n
    | cons {n : ℕ} (index : StackIndex) (child : RawTree n)
        (rest : RawChildren n) : RawChildren n
end

def RawChildren.entries {n : ℕ} : RawChildren n → List (StackIndex × RawTree n)
  | .nil => []
  | .cons i t ts => (i, t) :: ts.entries

/-- Sections in increasing root order, followed by sectors in increasing order. -/
def indices (count : ℕ) : List StackIndex :=
  (List.range count).map Sum.inl ++ (List.range (count + 1)).map Sum.inr

def SampleCorrect {n : ℕ} (s : RawSample n) (labels : Finset (RationalPolynomial n))
    (formula : Option (Formula ℚ n)) (cell : Cell n) (a : Fin n → RealAlgebraic) : Prop :=
  (∃ h, (s.denote h).Denotes a) ∧ realPoint a ∈ cell.carrier ∧
  (∀ p ∈ labels, ∃ sign, ∃ entry ∈ s.signs, entry.1.denote = p ∧ entry.2 = sign) ∧
  (∀ entry ∈ s.signs, entry.2 = polynomialSign entry.1.denote (realPoint a)) ∧
  match formula with
  | none => s.truth = none
  | some f => ∃ b, s.truth = some b ∧
      ∀ x ∈ cell.carrier, b = true ↔ f.realize (algebraMap ℚ ℝ) x

def StackCorrect {n : ℕ} (family : Finset (RationalPolynomial (n + 1)))
    {cell : Cell n} (stack : Stack cell) : Prop :=
  ∀ x : cell.carrier,
    Set.range (fun i => stack.cut i x) =
      (specializeLastValue x.val (∏ f ∈ activeMembers family cell, f)).rootSet ℝ

def Interprets : {n : ℕ} → Schedule n → RawTree n → Finset (RationalPolynomial n) →
    Cell n → (Fin n → RealAlgebraic) → Prop
  | _, .done matrix, .leaf sample, labels, cell, a =>
      SampleCorrect sample labels (some matrix) cell a ∧ IsConnected cell.carrier ∧
        SignInvariantOn labels cell.carrier
  | _, .step q rest, .branch sample count children, labels, cell, a =>
      SampleCorrect sample labels (Schedule.formula (.step q rest)) cell a ∧
        IsConnected cell.carrier ∧ SignInvariantOn labels cell.carrier ∧
        ∃ (stack : Stack cell) (child : Fin stack.count ⊕ Fin (stack.count + 1) → RawTree _),
          StackCorrect rest.family stack ∧ stack.count = count ∧
          (children.entries.map Prod.fst) = indices count ∧
          (∀ pair, pair ∈ children.entries ↔ ∃ i, pair = (stackIndex i, child i)) ∧
          ∀ i, ∃ b, Fin.init b = a ∧
            Interprets rest (child i) (derivativeClosure rest.family) (stackCell stack i) b
  | _, _, _, _, _, _ => False

/-- Operations on finite scalar codes. Their real-algebraic interpretation is
specified separately, so the decision procedure uses only these operations. -/
structure ScalarOps (α : Type) where
  rat : ℚ → α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  inv : α → α
  compare : α → α → Ordering

def ScalarOps.equal {α : Type} (A : ScalarOps α) (x y : α) : Bool :=
  A.compare x y == .eq

def ScalarOps.less {α : Type} (A : ScalarOps α) (x y : α) : Bool :=
  A.compare x y == .lt

def ScalarOps.sign {α : Type} (A : ScalarOps α) (x : α) : SignType :=
  match A.compare x (A.rat 0) with
  | .lt => -1
  | .eq => 0
  | .gt => 1

structure ScalarOps.Exact {α : Type} (A : ScalarOps α) (v : α → ℝ) : Prop where
  rat : ∀ q, v (A.rat q) = (q : ℝ)
  add : ∀ x y, v (A.add x y) = v x + v y
  mul : ∀ x y, v (A.mul x y) = v x * v y
  neg : ∀ x, v (A.neg x) = -v x
  inv : ∀ x, v (A.inv x) = (v x)⁻¹
  compareLt : ∀ x y, A.compare x y = .lt ↔ v x < v y
  compareEq : ∀ x y, A.compare x y = .eq ↔ v x = v y

structure Backend where
  Code : Type
  ops : ScalarOps Code
  read : RawCoordinate → Option Code

structure Backend.Exact (B : Backend) where
  value : B.Code → RealAlgebraic
  ops : B.ops.Exact (fun a => (value a : ℝ))
  read : ∀ c x, c.denote.Denotes x ↔ ∃ k, B.read c = some k ∧ value k = x

namespace Fiber

/-- Sparse terms. Exponents may repeat and need not be sorted. -/
abbrev Terms (α : Type) := List (ℕ × α)

def coeff {α : Type} (A : ScalarOps α) (p : Terms α) (i : ℕ) : α :=
  p.foldr (fun (j, a) acc => if i = j then A.add a acc else acc) (A.rat 0)

def bound {α : Type} (p : Terms α) : ℕ :=
  p.foldr (fun (i, _) b => max (i + 1) b) 0

def degreeBelow {α : Type} (A : ScalarOps α) (p : Terms α) : ℕ → Option ℕ
  | 0 => none
  | d + 1 => if A.equal (coeff A p d) (A.rat 0) then degreeBelow A p d else some d

def degree {α : Type} (A : ScalarOps α) (p : Terms α) : Option ℕ :=
  degreeBelow A p (bound p)

def eval {α : Type} (A : ScalarOps α) (pow : α → ℕ → α) (p : Terms α) (x : α) : α :=
  p.foldr (fun (n, a) acc => A.add (A.mul a (pow x n)) acc) (A.rat 0)

def derivative {α : Type} (A : ScalarOps α) (p : Terms α) : Terms α :=
  p.map (fun (i, a) => (i - 1, A.mul (A.rat i) a))

def cancel {α : Type} (A : ScalarOps α) (p q : Terms α) (i j : ℕ) : Terms α :=
  let c := A.neg (A.mul (coeff A p i) (A.inv (coeff A q j)))
  p ++ q.map (fun (k, a) => (k + (i - j), A.mul c a))

/-- Fuel bounds the number of leading terms that can cancel. -/
def remainderLoop {α : Type} (A : ScalarOps α) (q : Terms α) (j : ℕ) :
    ℕ → Terms α → Terms α
  | 0, p => p
  | fuel + 1, p =>
    match degree A p with
    | none => p
    | some i =>
      if i < j then p else remainderLoop A q j fuel (cancel A p q i j)

def remainder {α : Type} (A : ScalarOps α) (p q : Terms α) : Terms α :=
  match degree A q with
  | none => p
  | some j => remainderLoop A q j (bound p) p

def neg {α : Type} (A : ScalarOps α) (p : Terms α) : Terms α :=
  p.map (fun (i, a) => (i, A.neg a))

def chainLoop {α : Type} (A : ScalarOps α) : ℕ → Terms α → Terms α → List (Terms α)
  | 0, _, _ => []
  | fuel + 1, p, q =>
    match degree A p with
    | none => []
    | some _ => p :: chainLoop A fuel q (neg A (remainder A p q))

def chain {α : Type} (A : ScalarOps α) (p : Terms α) : List (Terms α) :=
  chainLoop A (bound p + 2) p (remainder A (derivative A p) p)

def signAtInfinity {α : Type} (A : ScalarOps α) (negative : Bool) (p : Terms α) :
    SignType :=
  match degree A p with
  | none => 0
  | some d => A.sign (coeff A p d) * (if negative then (-1 : SignType) ^ d else 1)

/-- Read the two sign variations of the signed remainder chain. -/
def count {α : Type} (A : ScalarOps α) (p : Terms α) : ℤ :=
  let l := chain A p
  (l.map (signAtInfinity A true)).signVariations -
    (l.map (signAtInfinity A false)).signVariations

end Fiber

/-- Translate terms into the finite rational presentation used by projection. -/
def termCode {n : ℕ} : Term ℚ n → CADProjection.Code n
  | .const q => Code.constant q
  | .var i => [(fun j => if j = i then 1 else 0, 1)]
  | .add p q => termCode p ++ termCode q
  | .mul p q => (termCode p).mul (termCode q)
  | .neg p => (termCode p).map fun (a, q) => (a, -q)

def matrixCodes : {n : ℕ} → Formula ℚ n → Finset (CADProjection.Code n)
  | _, .atom _ t => {(termCode t).normalize}
  | _, .neg f => matrixCodes f
  | _, .conj f g | _, .disj f g => matrixCodes f ∪ matrixCodes g
  | _, _ => ∅

def codeFamily : {n : ℕ} → Schedule n → Finset (CADProjection.Code n)
  | _, .done matrix => matrixCodes matrix
  | _, .step _ rest => (Code.project (codeFamily rest)).2

def RawTree.sample {n : ℕ} : RawTree n → RawSample n
  | .leaf s | .branch s _ _ => s

section Algorithm

def readPoint (B : Backend) {n : ℕ} (s : RawSample n) :
    Option (Fin n → B.Code) := do
  let xs ← s.coordinates.mapM B.read
  if h : xs.length = n then
    return fun i => xs.get (i.cast h.symm)
  else none

def equal (B : Backend) (x y : B.Code) : Bool :=
  B.ops.equal x y

def less (B : Backend) (x y : B.Code) : Bool :=
  B.ops.less x y

def scalarPow (B : Backend) (x : B.Code) : ℕ → B.Code
  | 0 => B.ops.rat 1
  | j + 1 => B.ops.mul (scalarPow B x j) x

def evalMonomial (B : Backend) {n : ℕ} (x : Fin n → B.Code)
    (e : Exponent n) (q : ℚ) : B.Code :=
  (List.finRange n).foldr
    (fun i acc => B.ops.mul (scalarPow B (x i) (e i)) acc)
    (B.ops.rat q)

def evalCode (B : Backend) {n : ℕ} (x : Fin n → B.Code)
    (p : CADProjection.Code n) : B.Code :=
  p.foldr (fun (e, q) acc => B.ops.add (evalMonomial B x e q) acc)
    (B.ops.rat 0)

def specialize (B : Backend) {n : ℕ} (x : Fin n → B.Code)
    (p : CADProjection.Code (n + 1)) : Fiber.Terms B.Code :=
  p.map (fun (e, q) => (e (Fin.last n), evalMonomial B x (Fin.init e) q))

def signsMatch (B : Backend) {n : ℕ} (x : Fin n → B.Code)
    (labels : Finset (CADProjection.Code n)) (s : RawSample n) : Bool :=
  decide (∀ p ∈ labels, s.signs.any (fun e => e.1.normalize == p.normalize) = true) &&
    s.signs.all (fun (p, sign) => decide (B.ops.sign (evalCode B x p) = sign))

def checkStack (B : Backend) {n : ℕ} (x : Fin n → B.Code)
    (family : Finset (CADProjection.Code (n + 1))) (count : ℕ)
    (points : List (StackIndex × (Fin (n + 1) → B.Code))) : Bool :=
  let active := family.filter fun p => (Fiber.degree B.ops (specialize B x p)).isSome
  let product := specialize B x (Code.product active)
  let roots := points.filterMap fun (j, y) =>
    match j with | .inl _ => some (y (Fin.last n)) | .inr _ => none
  (Fiber.degree B.ops product).isSome &&
    decide (Fiber.count B.ops product = (count : ℤ)) &&
    decide (roots.Pairwise fun a b => less B a b = true) &&
    roots.all (fun r => B.ops.equal (Fiber.eval B.ops (scalarPow B) product r) (B.ops.rat 0)) &&
    points.all (fun (j, y) =>
      decide (∀ i : Fin n, equal B (Fin.init y i) (x i) = true) &&
      match j with
      | .inl _ => true
      | .inr sector =>
        decide (∀ i : Fin roots.length,
          if i.val < sector then less B roots[i.val] (y (Fin.last n)) = true
          else less B (y (Fin.last n)) roots[i.val] = true))

def check (B : Backend) :
    {n : ℕ} → Schedule n → Finset (CADProjection.Code n) → RawTree n → Option (Option Bool)
  | _, .done matrix, labels, .leaf sample => do
      let x ← readPoint B sample
      let b := Truth.matrixTruth (fun t => B.ops.sign (evalCode B x (termCode t))) matrix
      if matrix.isQF && signsMatch B x labels sample && sample.truth == some b then
        return some b
      else none
  | _, .step binder rest, labels, .branch sample count children => do
      let x ← readPoint B sample
      let es := children.entries
      if signsMatch B x labels sample && decide (es.map Prod.fst = indices count) then
        let family := (Code.project (codeFamily rest)).1
        let points ← es.mapM fun (j, t) => (readPoint B t.sample).map (j, ·)
        if checkStack B x family count points then
          let values ← es.mapM fun (_, t) => check B rest family t
          let result := match binder with
            | none => none
            | some .ex => some (values.any (fun v => v.getD false))
            | some .all => some (values.all (fun v => v.getD false))
          if sample.truth == result then return result else none
        else none
      else none
  | _, _, _, _ => none

def Schedule.wellFormed : {n : ℕ} → Schedule n → Bool → Bool
  | _, .done matrix, _ => matrix.isQF
  | _, .step none rest, free => free && rest.wellFormed true
  | _, .step (some _) rest, _ => rest.wellFormed false

def VerifierType := Backend → Schedule 0 → RawTree 0 → Bool

end Algorithm

def verifier : VerifierType :=
  fun B s tree => s.wellFormed true && (check B s (codeFamily s) tree).isSome

def BackendExists : Prop := ∃ B : Backend, Nonempty B.Exact

def Verification (verify : VerifierType) : Prop :=
  ∀ B : Backend, B.Exact → ∀ (s : Schedule 0) (tree : RawTree 0),
    verify B s tree = true ↔ s.WellFormed true ∧
      Interprets s tree s.family (pointCell ℝ) Fin.elim0

def VerificationStatement : Prop := Verification verifier

end JointGeometry.Specs.CAD.Verify
