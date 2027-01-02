import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorConvolution

noncomputable section
namespace IndexGeometry.TOP05.MargolisLineSpec
open MilnorSpec MilnorConvolutionSpec UniversalHomologySpec
open scoped Classical

/-- The Milnor basis of operations, dual to the monomials of MilnorSpec. -/
abbrev Op (p : ℕ) := Σ d, Index p d
abbrev Vec (p : ℕ) (I : Type) := I →₀ ZMod p
abbrev Alg (p : ℕ) := Vec p (Op p)
variable {p : ℕ}

def basis {I : Type} (p : ℕ) (i : I) : Vec p I := Finsupp.single i 1
def oneOp (p : ℕ) : Op p := ⟨0, ([],[]), by simp⟩

/-- The coordinates of a composite are obtained by evaluating products of
dual generators by the Cartan rule. Concatenations determine the entire table. -/
structure Steenrod (p : ℕ) where
  mul : Alg p →ₗ[ZMod p] Alg p →ₗ[ZMod p] Alg p
  word : Word → Alg p
  pairing : ∀ w, (p = 2 → 0 ∉ w) → ∀ i : Op p, word w i = test p i.2.val w
  composite : ∀ u v, (p = 2 → 0 ∉ u ++ v) → mul (word u) (word v) = word (u ++ v)
  spans : Submodule.span (ZMod p) (word '' {w | p = 2 → 0 ∉ w}) = ⊤
  unit : ∀ x, mul (basis p (oneOp p)) x = x ∧ mul x (basis p (oneOp p)) = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  graded : ∀ i j k, mul (basis p i) (basis p j) k ≠ 0 → k.1 = i.1 + j.1

structure Representation (A : Steenrod p) where
  I : Type
  deg : I → ℤ
  act : Alg p →ₗ[ZMod p] Vec p I →ₗ[ZMod p] Vec p I
  unit : ∀ v, act (basis p (oneOp p)) v = v
  assoc : ∀ x y v, act (A.mul x y) v = act x (act y v)
  graded : ∀ i j k, act (basis p i) (basis p j) k ≠ 0 → deg k = i.1 + deg j

variable {A : Steenrod p}

def Margolis (M : Representation A) (d : ℕ) : Prop :=
  ∀ i : Op p, i.1 < d → ∀ r : ℕ,
    ((∃ s t : ℕ, s < t ∧ i.2.val = (List.replicate (p^s) t, []) ∧ r = p) ∨
     (p ≠ 2 ∧ (∃ t, i.2.val = ([],[t])) ∧ r = 2)) →
    LinearMap.ker (M.act (basis p i)) =
      LinearMap.range ((M.act (basis p i)) ^ (r-1))

/-- Finite sub-Hopf algebras in Milnor coordinates. Closure under factors
is the coalgebra condition, dual to multiplication of monomials. -/
def FiniteHopf (A : Steenrod p) (B : Set (Op p)) : Prop :=
  B.Finite ∧ oneOp p ∈ B ∧
  (∀ i ∈ B, ∀ j ∈ B, ∀ k, A.mul (basis p i) (basis p j) k ≠ 0 → k ∈ B) ∧
  ∀ i ∈ B, ∀ j : Op p, j.2.val.1.Sublist i.2.val.1 →
    j.2.val.2.Sublist i.2.val.2 → j ∈ B

def Covers (B : Set (Op p)) (k : ℕ) := ∀ i : Op p, i.1 < k → i ∈ B

abbrev V (M : Representation A) := Vec p M.I

structure Map (M N : Representation A) where
  f : V M →ₗ[ZMod p] V N
  equivariant : ∀ x v, f (M.act x v) = N.act x (f v)
  graded : ∀ j k, f (basis p j) k ≠ 0 → N.deg k = M.deg j

/-- Homogeneous free generators, with all their Milnor translates as the
specified vector space basis. -/
structure FreeTerm (A : Steenrod p) extends Representation A where
  G : Type
  idx : Op p × G ≃ I
  translate : ∀ i g, act (basis p i) (basis p (idx (oneOp p,g))) = basis p (idx (i,g))
  degree : ∀ i g, deg (idx (i,g)) = i.1 + deg (idx (oneOp p,g))

structure Minimal (M : Representation A) where
  P : ℕ → FreeTerm A
  aug : Map (P 0).toRepresentation M
  d : ∀ s, Map (P (s+1)).toRepresentation (P s).toRepresentation
  onto : Function.Surjective aug.f
  exact₀ : LinearMap.range (d 0).f = LinearMap.ker aug.f
  exact_s : ∀ s, LinearMap.range (d (s+1)).f = LinearMap.ker (d s).f
  minimal : ∀ s v g, (d s).f v ((P s).idx (oneOp p,g)) = 0

/-- Freeness for change of rings, as a graded left B-module. -/
def FreeOver (A : Steenrod p) (B : Set (Op p)) : Prop :=
  ∃ (J : Type) (x : J → Alg p) (w : J → ℕ)
    (e : Vec p (B × J) ≃ₗ[ZMod p] Alg p),
    (∀ j i, x j i ≠ 0 → i.1 = w j) ∧
    ∀ b j, e (basis p (b,j)) = A.mul (basis p b.val) (x j)

variable {M : Representation A}

/-- Hom into the trivial module concentrated in degree t. -/
def Cochain (P : FreeTerm A) (B : Set (Op p)) (t : ℤ)
    (f : V P.toRepresentation →ₗ[ZMod p] ZMod p) : Prop :=
  (∀ j, P.deg j ≠ t → f (basis p j) = 0) ∧
  ∀ i ∈ B, 0 < i.1 → ∀ v, f (P.act (basis p i) v) = 0

def Cycle (R : Minimal M) (B : Set (Op p)) (s : ℕ) (t : ℤ)
    (f : V (R.P s).toRepresentation →ₗ[ZMod p] ZMod p) : Prop :=
  Cochain (R.P s) B t f ∧ ∀ v, f ((R.d s).f v) = 0

def Boundary (R : Minimal M) (B : Set (Op p)) (t : ℤ) :
    ∀ s, (V (R.P s).toRepresentation →ₗ[ZMod p] ZMod p) → Prop
  | 0, f => f = 0
  | s+1, f => ∃ g, Cochain (R.P s) B t g ∧ f = g.comp (R.d s).f

def Vanishes (R : Minimal M) (s : ℕ) (t : ℤ) : Prop :=
  ∀ f, Cycle R Set.univ s t f → Boundary R Set.univ t s f

/-- Restriction includes the A-cochains into the B-cochains of the same
resolution. Injectivity and surjectivity modulo coboundaries. -/
def RestrictionIso (R : Minimal M) (B : Set (Op p)) (s : ℕ) (t : ℤ) : Prop :=
  (∀ f, Cycle R Set.univ s t f → Boundary R B t s f → Boundary R Set.univ t s f) ∧
  ∀ f, Cycle R B s t f → ∃ g, Cycle R Set.univ s t g ∧ Boundary R B t s (f-g)

/-- Write the region as t < ds + c with d = 2p^n - 1. Integer offsets
are cofinal in both directions since n is positive. -/
def result : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Steenrod p,
    (∀ k, ∃ B, FiniteHopf A B ∧ Covers B k) ∧
    ∀ n : ℕ, 0 < n → ∀ M : Representation A, Finite M.I →
      Margolis M (2*p^n-1) →
      ∃ R : Minimal M,
        (∃ c : ℤ, ∀ s : ℕ, ∀ t : ℤ, t < (2*(p:ℤ)^n-1)*s + c → Vanishes R s t) ∧
        ∀ c : ℤ, ∃ k : ℕ, ∀ B, FiniteHopf A B → Covers B k →
          FreeOver A B ∧ ∀ s : ℕ, ∀ t : ℤ,
            t < (2*(p:ℤ)^n-1)*s + c → RestrictionIso R B s t

end IndexGeometry.TOP05.MargolisLineSpec
