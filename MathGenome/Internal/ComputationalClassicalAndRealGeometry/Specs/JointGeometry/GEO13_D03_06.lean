import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_06_Existence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_01_Samples
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.Fin.Basic

namespace Specs.JointGeometry.GEO13_D03_06

open _root_.JointGeometry
open _root_.JointGeometry.Specs (RealAlgebraic)
open _root_.JointGeometry.Specs.CertificateSamples
open OrderedRing MvPolynomial BoundedGram MonomialCount GEO13 GEO13_D03_06_Formula

abbrev Input (n : ℕ) := Term ℚ n
abbrev Coeff := ℚ ⊕ Fin 0
abbrev Expr (m : ℕ) := Term Coeff m
abbrev Sparse (n m : ℕ) := List ((Fin n → ℕ) × Expr m)

def rat {m : ℕ} (q : ℚ) : Expr m := .const (.inl q)

private def exponentCode {n : ℕ} (e : Fin n → ℕ) : ℕ :=
  Encodable.encode (List.ofFn e)

private theorem exponentCode_injective {n : ℕ} : Function.Injective (@exponentCode n) :=
  fun _ _ h => List.ofFn_injective (Encodable.encode_injective h)

private def exponentLE {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  exponentCode a ≤ exponentCode b

private instance {n : ℕ} : DecidableRel (@exponentLE n) :=
  fun a b => inferInstanceAs (Decidable (exponentCode a ≤ exponentCode b))

private instance {n : ℕ} : IsTrans (Fin n → ℕ) exponentLE :=
  ⟨fun _ _ _ => Nat.le_trans⟩

private instance {n : ℕ} : Std.Antisymm (@exponentLE n) :=
  ⟨fun _ _ h₁ h₂ => exponentCode_injective (Nat.le_antisymm h₁ h₂)⟩

private instance {n : ℕ} : Std.Total (@exponentLE n) :=
  ⟨fun _ _ => Nat.le_total _ _⟩

def exponentList (n B : ℕ) : List (Fin n → ℕ) :=
  (exponentsUpTo n B).sort exponentLE

def indexEquiv (n B : ℕ) : Fin (exponentList n B).length ≃ Index n B :=
  ((Finset.sort_nodup (exponentsUpTo n B) exponentLE).getEquiv (exponentList n B)).trans
    (Equiv.subtypeEquivRight fun _ => Finset.mem_sort (r := exponentLE))

def dimension (n k B : ℕ) :=
  ((k + 1) * Nat.choose (n + B) n) * (exponentList n B).length + n

def coordinateEquiv (n k B : ℕ) : Variable n k B ≃ Fin (dimension n k B) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr
      ((Equiv.prodCongr (finSuccEquiv k).symm (Equiv.refl _)).trans finProdFinEquiv)
      (indexEquiv n B).symm).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

def sparseNeg {n m : ℕ} (p : Sparse n m) : Sparse n m :=
  p.map fun (e, c) => (e, .neg c)

def sparseMul {n m : ℕ} (p q : Sparse n m) : Sparse n m :=
  p.flatMap fun (a, c) => q.map fun (b, d) => (a + b, .mul c d)

def expand {n m : ℕ} : Input n → Sparse n m
  | .const q => [(0, rat q)]
  | .var i => [(fun j => if j = i then 1 else 0, rat 1)]
  | .add p q => expand p ++ expand q
  | .mul p q => sparseMul (expand p) (expand q)
  | .neg p => sparseNeg (expand p)

def squareTerms {n k B : ℕ} (b : Option (Fin k)) (j : Fin (Nat.choose (n + B) n)) :
    Sparse n (dimension n k B) :=
  (List.finRange (exponentList n B).length).map fun i =>
    let e := indexEquiv n B i
    (e.val, .var (coordinateEquiv n k B (.inl ((b, j), e))))

def squareSum {n k B : ℕ} (b : Option (Fin k)) : Sparse n (dimension n k B) :=
  (List.finRange (Nat.choose (n + B) n)).flatMap fun j =>
    let q := squareTerms b j
    sparseMul q q

def residualTerms {n k : ℕ} (B : ℕ) (f : Input n) (g : Fin k → Input n) (l : ℚ) :
    Sparse n (dimension n k B) :=
  expand f ++ [(0, rat (-l))] ++
    sparseNeg (squareSum none ++ (List.finRange k).flatMap fun i =>
      sparseMul (squareSum (some i)) (expand (g i)))

def coefficientTerm {n m : ℕ} (p : Sparse n m) (e : Fin n → ℕ) : Expr m :=
  p.foldr (fun (a, c) s => if a = e then .add c s else s) (rat 0)

def conjoin {m : ℕ} (fs : List (Formula Coeff m)) : Formula Coeff m :=
  fs.foldr Formula.conj Formula.verum

def test {n k : ℕ} (B : ℕ) (f : Input n) (g : Fin k → Input n) (l ε : ℚ) :
    Formula Coeff (dimension n k B) :=
  let p := residualTerms B f g l
  let coord := fun i : Fin n => coordinateEquiv n k B (.inr i)
  .conj (conjoin (p.map fun e => .atom .zero (coefficientTerm p e.1)))
    (.conj (conjoin ((List.finRange k).map fun i =>
      .neg (.atom .negative ((g i).replace rat (.var ∘ coord)))))
      (.atom .positive (.add (rat (l + ε)) (.neg (f.replace rat (.var ∘ coord))))))

def trial (s : Solver) {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε l : ℚ) (B : ℕ) :
    Option (Codes (dimension n k B)) :=
  solveUsing s.backend s.run Fin.elim0 (test B f g l ε)

structure Output (n k : ℕ) where
  lower : ℚ
  degree : ℕ
  codes : Codes (dimension n k degree)

/-- Each stage tries all rational codes and degree bounds up to its index. -/
def stage (s : Solver) {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ)
    (r : ℕ) : Option (Output n k) :=
  let ns := List.range (r + 1)
  (ns.filterMap (Encodable.decode (α := ℚ))).findSome? fun l =>
    ns.findSome? fun B => (trial s f g ε l B).map (Output.mk l B)

/-- The first successful stage, justified by a proof of termination. -/
def search (s : Solver) {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ)
    (h : ∃ r, (stage s f g ε r).isSome) : Output n k :=
  (stage s f g ε (Nat.find h)).get (Nat.find_spec h)

def SearchType :=
  ∀ (s : Solver) {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ),
    (∃ r, (stage s f g ε r).isSome) → Output n k

noncomputable def realPolynomial {n : ℕ} (f : Input n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.map (Rat.castHom ℝ) f.toPolynomial

def admissible {n k : ℕ} (g : Fin k → Input n) (ε : ℚ) : Prop :=
  (basicClosedSet (realPolynomial ∘ g)).Nonempty ∧
  (∃ N : ℝ, C N - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule (realPolynomial ∘ g)) ∧
  0 < ε

/-- Codes cover both all squared-polynomial coefficients and the feasible point. -/
def certifies {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ) (out : Output n k) : Prop :=
  ∃ x : Fin (dimension n k out.degree) → RealAlgebraic, Encodes out.codes x ∧
    let z := x ∘ coordinateEquiv n k out.degree
    let a : Fin n → ℝ := fun j => (z (.inr j) : ℝ)
    let K := basicClosedSet (realPolynomial ∘ g)
    SquareIdentity
      (MvPolynomial.map (Rat.castHom RealAlgebraic) f.toPolynomial - C (out.lower : RealAlgebraic))
      (fun i => MvPolynomial.map (Rat.castHom RealAlgebraic) (g i).toPolynomial)
      (decodedSquare z) ∧
    (∀ y ∈ K, (out.lower : ℝ) ≤ eval y (realPolynomial f)) ∧
    a ∈ K ∧ 0 ≤ eval a (realPolynomial f) - (out.lower : ℝ) ∧
    eval a (realPolynomial f) - (out.lower : ℝ) < (ε : ℝ)

def Terminates : Prop :=
  ∀ s : Solver, s.Exact → ∀ {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ),
    admissible g ε → ∃ r, (stage s f g ε r).isSome

def StageSound : Prop :=
  ∀ s : Solver, s.Exact → ∀ {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ)
    (r : ℕ) (out : Output n k), stage s f g ε r = some out → certifies f g ε out

def CertifiedSearch : Prop :=
  ∃ s : Solver, s.Exact ∧
    ∀ {n k : ℕ} (f : Input n) (g : Fin k → Input n) (ε : ℚ), admissible g ε →
      ∃ h : ∃ r, (stage s f g ε r).isSome, certifies f g ε (search s f g ε h)

/-- Every polynomial input has a finite exact expression that the search accepts. -/
def InputsRepresentable : Prop :=
  ∀ {n k : ℕ} (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n),
    ∃ (F : Input n) (G : Fin k → Input n),
      F.toPolynomial = f ∧ ∀ i, (G i).toPolynomial = g i

/-- The search applies to every rational polynomial input with an Archimedean
quadratic module and a nonempty feasible set. -/
def PolynomialMinimum : Prop :=
  ∃ s : Solver, s.Exact ∧
    ∀ {n k : ℕ} (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (ε : ℚ),
      let gℝ := fun i => MvPolynomial.map (Rat.castHom ℝ) (g i)
      (basicClosedSet gℝ).Nonempty →
      (∃ N : ℝ, C N - (∑ j : Fin n, X j ^ 2) ∈ generatedQuadraticModule gℝ) →
      0 < ε →
      ∃ (F : Input n) (G : Fin k → Input n),
        F.toPolynomial = f ∧ (∀ i, (G i).toPolynomial = g i) ∧
        ∃ h : ∃ r, (stage s F G ε r).isSome, certifies F G ε (search s F G ε h)

end Specs.JointGeometry.GEO13_D03_06
