import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_09

namespace JointGeometry.Specs.CertificateSamples

open OrderedRing CAD CAD.Verify CADQE
open CAD.Truth (Prefix realPoint matrixTruth)

abbrev Codes (n : ℕ) := Fin n → RawCoordinate

def Encodes {n : ℕ} (c : Codes n) (a : Fin n → RealAlgebraic) : Prop :=
  ∀ i, (c i).denote.Denotes (a i)

def EncodeAll : Prop :=
  ∀ {n : ℕ} (a : Fin n → RealAlgebraic), ∃ c : Codes n, Encodes c a

/-- Horner form for an ascending list of rational coefficients. -/
def horner {n : ℕ} (t : Term ℚ n) : List ℚ → Term ℚ n
  | [] => .const 0
  | a :: tail => .add (.const a) (.mul t (horner t tail))

def isolator {n : ℕ} (t : Term ℚ n) (c : RawCoordinate) : Formula ℚ n :=
  .conj (.atom .positive (.add t (.neg (.const c.lower))))
    (.conj (.atom .positive (.add (.const c.upper) (.neg t)))
      (.atom .zero (horner t c.coefficients)))

/-- The first coordinates identify the parameters, followed by the unknowns. -/
def rationalMatrix {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n) :
    Formula ℚ (k + n) :=
  (List.finRange k).foldr
    (fun i g => .conj (isolator (.var (i.castAdd n)) (c i)) g)
    f.withParameters

def existentialBlock (m : ℕ) : Prefix m 0 :=
  grow m 0 (show Prefix m (0 + m) by simpa only [Nat.zero_add] using (Prefix.done : Prefix m m))
where
  grow (remaining d : ℕ) (p : Prefix m (d + remaining)) : Prefix m d :=
    match remaining with
    | 0 => p
    | r + 1 => .step .ex (grow r (d + 1) (Nat.add_right_comm d r 1 ▸ p))

def RationalMatrixType := ∀ {k n : ℕ}, Codes k → Formula (ℚ ⊕ Fin k) n → Formula ℚ (k + n)

def MatrixExact : Prop :=
  ∀ {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
    (a : Fin k → RealAlgebraic), Encodes c a →
    (f.IsQF → (rationalMatrix c f).IsQF) ∧
    (∀ y : Fin (k + n) → ℝ,
      (rationalMatrix c f).realize (algebraMap ℚ ℝ) y ↔
        ∃ x : Fin n → ℝ, y = Fin.append (realPoint a) x ∧
          f.interpret (Sum.elim (algebraMap ℚ ℝ) (realPoint a)) x) ∧
    (∀ y : Fin (k + n) → RealAlgebraic,
      (rationalMatrix c f).realize (algebraMap ℚ RealAlgebraic) y ↔
        ∃ x : Fin n → RealAlgebraic, y = Fin.append a x ∧
          f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x)

def SentenceExact : Prop :=
  ∀ {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
    (a : Fin k → RealAlgebraic), Encodes c a →
    let s := (existentialBlock (k + n)).formula (rationalMatrix c f)
    (s.realize (algebraMap ℚ ℝ) Fin.elim0 ↔
      ∃ x : Fin n → ℝ, f.interpret (Sum.elim (algebraMap ℚ ℝ) (realPoint a)) x) ∧
    (s.realize (algebraMap ℚ RealAlgebraic) Fin.elim0 ↔
      ∃ x : Fin n → RealAlgebraic, f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x) ∧
    (s.realize (algebraMap ℚ ℝ) Fin.elim0 ↔
      s.realize (algebraMap ℚ RealAlgebraic) Fin.elim0)

def evalTerm (B : Backend) {n : ℕ} (x : Fin n → B.Code) : Term ℚ n → B.Code
  | .const q => B.ops.rat q
  | .var i => x i
  | .add p q => B.ops.add (evalTerm B x p) (evalTerm B x q)
  | .mul p q => B.ops.mul (evalTerm B x p) (evalTerm B x q)
  | .neg p => B.ops.neg (evalTerm B x p)

def bareSample {n : ℕ} (c : Codes n) : RawSample n :=
  ⟨List.ofFn c, [], none⟩

/-- Evaluate the original tests on the proposed coefficients using exact
algebraic arithmetic. The only sample data used are its coordinate codes. -/
def check (B : Backend) {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
    (w : Codes n) : Bool :=
  match readPoint B (bareSample (Fin.append c w)) with
  | none => false
  | some x => matrixTruth (fun t => B.ops.sign (evalTerm B x t)) f.withParameters

def CheckType := Backend → ∀ {k n : ℕ}, Codes k → Formula (ℚ ⊕ Fin k) n → Codes n → Bool

def CheckExact : Prop :=
  ∀ (B : Backend), B.Exact → ∀ {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
    (w : Codes n), f.IsQF →
    (check B c f w = true ↔
      ∃ (a : Fin k → RealAlgebraic) (x : Fin n → RealAlgebraic),
        Encodes c a ∧ Encodes w x ∧
          f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x)

def witnessCodes {k n : ℕ} (s : RawSample (k + n)) : Option (Codes n) :=
  if h : s.coordinates.length = k + n then
    some (fun i => s.coordinates.get ((Fin.natAdd k i).cast h.symm))
  else none

/-- Verify the rational CAD tree, follow true children, then check the
returned unknowns against the original tests and the original parameters. -/
def solveUsing (B : Backend) (run : Schedule 0 → RawTree 0)
    {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n) : Option (Codes n) :=
  let pre := existentialBlock (k + n)
  let matrix := rationalMatrix c f
  let schedule := Schedule.ofPrefix matrix pre
  let tree := run schedule
  if verifier B schedule tree then do
    let s ← witnessFrom pre tree
    let w ← witnessCodes s
    if check B c f w then some w else none
  else none

def SolveType := Backend → (Schedule 0 → RawTree 0) →
  ∀ {k n : ℕ}, Codes k → Formula (ℚ ⊕ Fin k) n → Option (Codes n)

def SolveExact : Prop :=
  ∀ (B : Backend), B.Exact → ∀ (run : Schedule 0 → RawTree 0), ComputesTrees B run →
    ∀ {k n : ℕ} (c : Codes k) (f : Formula (ℚ ⊕ Fin k) n)
      (a : Fin k → RealAlgebraic), Encodes c a → f.IsQF →
      let out := solveUsing B run c f
      (out.isSome = true ↔
        ∃ x : Fin n → ℝ, f.interpret (Sum.elim (algebraMap ℚ ℝ) (realPoint a)) x) ∧
      (out.isSome = true ↔
        ∃ x : Fin n → RealAlgebraic, f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x) ∧
      ∀ w, out = some w → check B c f w = true ∧
        ∃ x : Fin n → RealAlgebraic, Encodes w x ∧
          f.interpret (Sum.elim (algebraMap ℚ RealAlgebraic) a) x

/-- A total finite-code realizer, with a separate denotational correctness theorem. -/
structure Solver where
  backend : Backend
  run : Schedule 0 → RawTree 0

def Solver.Exact (s : Solver) : Prop :=
  Nonempty s.backend.Exact ∧ ComputesTrees s.backend s.run

def EffectiveSamples : Prop := ∃ s : Solver, s.Exact

end JointGeometry.Specs.CertificateSamples
