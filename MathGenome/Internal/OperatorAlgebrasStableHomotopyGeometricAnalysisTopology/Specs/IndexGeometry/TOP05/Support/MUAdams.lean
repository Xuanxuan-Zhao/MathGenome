import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomEdgeComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PrimeAdams
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MUAdamsSpec
open TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication AdamsCompletionSpec
open ThomLevels MilnorGradedModelSpec ThomCobarChangeSpec ThomEdgeComparisonSpec
open ThomHomologySpec (weight)
open ThomComoduleSpec (special)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Use index i for weight i+1. The omitted exponent of a₀ is s minus cost. -/
def cost (p : ℕ) (m : Exp) := m.sum fun i a => if special p i then a else 0
def column (m : Exp) : ℤ := -(2 * (weight m : ℤ))
abbrev Row (n : ℤ) := {m : Exp // column m = n}
abbrev Cell (p s : ℕ) (n : ℤ) := {m : Exp // column m = n ∧ cost p m ≤ s}
def exterior {p : ℕ} (M : Model p) := complex M MilnorGradedModelSpec.E cd ⊤ (trivial p (I := C p))
def exponent (p : ℕ) (l : List ℕ) (c : C p) : Exp :=
  c.val + (l.map (fun j => if j = 0 then 0 else ThomStableCoactionSpec.pExp p j)).sum

/-- All permutations of primitive bars represent the same monomial.
The signs normalize the positive indecomposable Hurewicz image. -/
def ExteriorBasis {p : ℕ} (M : Model p) : Prop :=
  ∃ e : ∀ s d : ℕ, H (exterior M) s d ≃ₗ[ZMod p] Vec p (Cell p s (s-(d:ℤ))),
    ∀ (l : List ℕ) (c : C p) (d : ℕ),
      (l.map (fun j => deg (t p j))).sum + cd c = d →
      ∃ (h : b p (l.map (t p),c) ∈ cycles (exterior M) l.length d)
        (a : Cell p l.length (l.length-(d:ℤ))),
        a.val = exponent p l c ∧
        e _ _ (cls _ _ _ ⟨_,h⟩) = (l.map (sgn p)).prod • b p a

variable {P : Presentation.{0}} {E X : Ho.{0}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F X} {V : Data D} {U : Symbols V}
  {J : Degrees P} {m : AdamsSpec.smash P X X ⟶ X}
abbrev Pair (V : Data D) (U : Symbols V) (J : Degrees P)
    (m : AdamsSpec.smash P X X ⟶ X) := Pairing V V V J m U U U

def Collapse (V : Data D) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ i j n h, V.pages.d r i j n h = 0

abbrev Chart (p : ℕ) (V : Data D) :=
  ∀ (s : ℕ) (n : ℤ), Vec p (Cell p s n) ≃+ (V.pages.page 1 s n).G

def PolynomialPage {p : ℕ} (W : Pair V U J m) (e : Chart p V) : Prop :=
  ∀ s r n k (x : Cell p s n) (y : Cell p r k),
    ∃ z : Cell p (s+r) (n+k), z.val = x.val + y.val ∧
      (W.pages 1).mul s r n k (s+r : ℕ) (n+k) (by omega) rfl
        (e _ _ (b p x)) (e _ _ (b p y)) = e _ _ (b p z)

/-- Compare normalized geometric representatives with unnormalized Milnor
cobar chains, then apply the quotient and coefficient projection. -/
def Comparison {p : Nat.Primes} (M : Model p.val) (A : PrimeAdamsSpec.ExtPage p V)
    (e : Chart p.val V) : Prop :=
  ∃ (f : ∀ s d : ℕ, group (cobarObject P E X s) d ≃+ (source M).C s d)
    (g : ∀ s d : ℕ, H (exterior M) s d ≃+ Vec p.val (Cell p.val s (s-(d:ℤ)))),
    (∀ s d x, (f (s+1) d (CobarSpec.differential P E R X s d x)).val =
      (source M).D (f s d x).val) ∧
    (∀ (s d : ℕ) (x : (A.d s d).ker),
      ∃ h : toExterior M (f s d x.val.val).val ∈ cycles (exterior M) s d,
        e s _ (g s d (cls _ _ _ ⟨_,h⟩)) = A.cls s d x) ∧
    ∀ (l : List ℕ) (c : C p.val) (d : ℕ),
      (l.map (fun j => deg (t p.val j))).sum + cd c = d →
      ∃ (h : b p.val (l.map (t p.val),c) ∈ cycles (exterior M) l.length d)
        (a : Cell p.val l.length (l.length-(d:ℤ))),
        a.val = exponent p.val l c ∧
        g _ _ (cls _ _ _ ⟨_,h⟩) = (l.map (sgn p.val)).prod • b p.val a

/-- A symbol is specified on the actual layer before taking the E₂ quotient. -/
def Leading (V : Data D) (s : ℕ) (n : ℤ) (x : group V.lim.target (-n))
    (a : (V.pages.page 1 s n).G) : Prop :=
  x ∈ filtration V.lim (-n) s ∧ ∃ y h, Detects V s n x y ∧ (V.pages.page 1 s n).cls y h = a

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Coeff (p : Nat.Primes) (n : ℤ) := Row n →₀ PadicInt p.val

def Extensions (p : Nat.Primes) (W : Pair V U J m) (e : Chart p.val V) : Prop :=
  ∃ a : ∀ n : ℤ, Coeff p n ≃+ group V.lim.target (-n),
    (∀ n k (x : Row n) (y : Row k) r u, ∃ z : Row (n+k), z.val = x.val + y.val ∧
      W.mul n k (a n (Finsupp.single x r)) (a k (Finsupp.single y u)) =
        a (n+k) (Finsupp.single z (r*u))) ∧
    (∀ n s f, a n f ∈ filtration V.lim (-n) s ↔
      ∀ i : Row n, (p.val : PadicInt p.val)^(s-cost p.val i.val) ∣ f i) ∧
    ∀ s n (i : Cell p.val s n),
      Leading V s n (p.val^(s-cost p.val i.val) •
        a n (Finsupp.single ⟨i.val,i.property.1⟩ 1)) (e s n (b p.val i))

open IndexGeometry.TOP05.Sequential
abbrev Cube (Y : SequentialSpectrum.{0}) (j : ℤ) (i : ℕ) :=
  CubicalLoop (excessDegree j+i+2) (Y.obj.stage (tailStart j+i))
def value {Y : SequentialSpectrum.{0}} {j : ℤ} {i : ℕ} (a : Cube Y j i) : stablePi Y.obj j :=
  colimit.ι (stablePiDiagram Y.obj j) i (Quotient.mk' a)

def levelPoint {T : Utower} {Y : SequentialSpectrum.{0}} {j : ℤ} {i r : ℕ}
    (h : Y.obj.stage (tailStart j+i) = T.level r) (a : Cube Y j i)
    (x : Fin (excessDegree j+i+2) → unitInterval) : T.level r :=
  cast (congrArg (fun Z : BasedSpace => ↥Z) h) (a x)

/-- Pin the coefficient multiplication to the block maps on even levels. -/
def BlockProduct (T : Utower) (B : ThomRingSpec.Ring T) (Y : SequentialSpectrum.{0})
    {X' : Ho.{0}} (mul : ∀ n k : ℤ, group X' (-n) →+ group X' (-k) →+ group X' (-(n+k)))
    (q : ∀ j : ℤ, stablePi Y.obj j →+ group X' j) : Prop :=
  ∀ (n k : ℤ) (r s i j : ℕ)
    (_hr : tailStart (-n)+i = 2*r) (_hs : tailStart (-k)+j = 2*s)
    (h : Y.obj.stage (tailStart (-n)+i) = T.level r)
    (g : Y.obj.stage (tailStart (-k)+j) = T.level s)
    (a : Cube Y (-n) i) (b' : Cube Y (-k) j),
    ∃ (l : ℕ) (_ : tailStart (-(n+k))+l = 2*(r+s))
      (u : Y.obj.stage (tailStart (-(n+k))+l) = T.level (r+s))
      (v : excessDegree (-n)+i+2 + (excessDegree (-k)+j+2) = excessDegree (-(n+k))+l+2)
      (c : Cube Y (-(n+k)) l),
      (∀ x y, levelPoint u c (Fin.append x y ∘ (finCongr v).symm) =
        B.mul r s (levelPoint h a x) (levelPoint g b' y)) ∧
      mul n k (q _ (value a)) (q _ (value b')) = q _ (value c)

def unitCell (p s : ℕ) : Cell p s 0 :=
  ⟨0, by simp [column, weight, cost]⟩

def RingLaws (p : Nat.Primes) (W : Pair V U J m) (e : Chart p.val V) : Prop :=
  (∀ n k l x y z, HEq (W.mul (n+k) l (W.mul n k x y) z)
    (W.mul n (k+l) x (W.mul k l y z))) ∧
  (∀ n k x y, HEq (W.mul n k x y) (W.mul k n y x)) ∧
  ∃ u : group V.lim.target (-0),
    (∀ n x, HEq (W.mul 0 n u x) x) ∧
    Leading V 0 0 u (e 0 0 (b p.val (unitCell p.val 0))) ∧
    Leading V 1 0 (p.val • u) (e 1 0 (b p.val (unitCell p.val 1)))

def Resolved (p : Nat.Primes) (W : Pair V U J m) (e : Chart p.val V) : Prop :=
  Collapse V ∧ RingLaws p W e ∧ Extensions p W e

def Calculation (p : Nat.Primes) (T : Utower) (B : ThomRingSpec.Ring T)
    (Y : SequentialSpectrum.{0}) (Q : ∀ {P : Presentation.{0}} {E X : Ho.{0}}
      {R : StableRing P E} {F : Fiber P R} {D : Resolution F X}
      {V : Data D} {U : Symbols V} {J : Degrees P} {m : AdamsSpec.smash P X X ⟶ X},
      Pair V U J m → Chart p.val V → Prop) : Prop :=
  ∃ (P : Presentation.{0}) (E : Ho.{0}) (R : StableRing P E)
    (N : Model p.val) (L : Comodule N.toCoalgebra Exp),
    let X := (seq P).obj Y
    ModPrime p E ∧ StableComm P E R ∧ Input P X ∧ GeneratorLaws N ∧
    ThomStableCoactionSpec.regular N L ∧ models N L ∧
    ∃ (F : Fiber P R) (_ : IsIso F.loc) (D : Resolution F X) (V : Data D)
      (U : Symbols V) (J : Degrees P) (m : AdamsSpec.smash P X X ⟶ X)
      (W : Pair V U J m) (A : PrimeAdamsSpec.ExtPage p V) (e : Chart p.val V)
      (ι : ∀ j, (seq P ⋙ homotopy j) ≅ stableGroupFunctor j),
      PrimeAdamsSpec.Calculation p V U ∧ PrimeAdamsSpec.AlgebraicPage A ∧
      BlockProduct T B Y W.mul (fun j =>
        ((homotopy j).map V.lim.compare).hom.comp ((ι j).inv.app Y).hom) ∧
      Comparison N A e ∧ PolynomialPage W e ∧ Q W e

def result : Prop :=
  ThomRingSpec.complex ∧
  ∀ (T : Utower) (B : ThomRingSpec.Ring T), T.finiteReduction → T.blocks →
    ThomRingSpec.comparison B → ThomRingSpec.swapHomotopy B →
    ∀ d, RankOneSpec.Stage T B d → ∀ Y, interleaves T.level d Y →
      ∀ p : Nat.Primes, Calculation p T B Y (Resolved p)

def algebra : Prop :=
  ∀ p : ℕ, p.Prime → ∀ M : Model p, GeneratorLaws M → ExteriorBasis M

end IndexGeometry.TOP05.MUAdamsSpec
