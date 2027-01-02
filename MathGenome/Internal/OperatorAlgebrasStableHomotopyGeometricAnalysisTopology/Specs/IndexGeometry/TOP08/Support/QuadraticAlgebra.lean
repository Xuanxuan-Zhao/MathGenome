import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Quadratic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_2
import Mathlib.GroupTheory.FreeAbelianGroup

noncomputable section
namespace IndexGeometry.TOP08.Quadratic
open KTheoryFoundations ElementaryBlockFactorization
open scoped Matrix
universe u
variable {G : Type u} [Group G] {k n m : ℕ}

def orthogonal (F : Form G k n) (H : Form G k m) : Form G k (n+m) where
  pairing x y := F.pairing (x ∘ Fin.castAdd m) (y ∘ Fin.castAdd m) +
    H.pairing (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd n)
  refinement x := F.refinement (x ∘ Fin.castAdd m) + H.refinement (x ∘ Fin.natAdd n)

def negative (F : Form G k n) : Form G k n where
  pairing x y := -F.pairing x y
  refinement x := -F.refinement x

abbrev Objects (G : Type u) [Group G] (k : ℕ) := Σ n, SimpleForm G k n
def generator (F : SimpleForm G k n) : FreeAbelianGroup (Objects G k) :=
  FreeAbelianGroup.of ⟨n,F⟩

inductive Relator (G : Type u) [Group G] (k : ℕ) :
    FreeAbelianGroup (Objects G k) → Prop
  | iso {n : ℕ} (F H : SimpleForm G k n) (A : FiniteGL (Lambda G) n)
      (h : SimpleIsometry F.val H.val A) : Relator G k (generator F - generator H)
  | sum {n m : ℕ} (F : SimpleForm G k n) (H : SimpleForm G k m)
      (D : SimpleForm G k (n+m)) (h : D.val = orthogonal F.val H.val) :
      Relator G k (generator D - (generator F + generator H))
  | hyp {n : ℕ} (D : SimpleForm G k (n+n)) (h : D.val = hyperbolic G k n) :
      Relator G k (generator D)

abbrev Even (G : Type u) [Group G] (k : ℕ) :=
  FreeAbelianGroup (Objects G k) ⧸ AddSubgroup.closure {x | Relator G k x}
def classOf (F : SimpleForm G k n) : Even G k := QuotientAddGroup.mk (generator F)

namespace AlgebraSpec
def descent : Prop := ∀ (G : Type u) [Group G] (k : ℕ) (a : Lambda G),
  ∃ c : Q G k →+ Q G k, ∀ b, c (project k b) = project k (bar a * b * a)

def orbits : Prop := ∀ (G : Type u) [Group G] (k : ℕ) (x y : Lambda G),
  project k x = project k y ↔ ∀ g : G,
    (g ≠ g⁻¹ → (x-y).coeff g + (-1 : ℤ)^k * (x-y).coeff g⁻¹ = 0) ∧
    (g = g⁻¹ → (1 - (-1 : ℤ)^k) ∣ (x-y).coeff g)

def symmetrize : Prop := ∀ (G : Type u) [Group G] (k : ℕ),
  ∃ s : Q G k →+ Lambda G, (∀ b, s (project k b) = b + epsilon G k * bar b) ∧
    (epsilon G k = 1 → Function.Injective s)

def correction : Prop := ∀ (G : Type u) [Group G] {k n : ℕ} (F : Form G k (n+n)),
  QuadraticLaws F → ∀ (e : Fin n → Columns G (n+n)),
  (∀ i j, F.pairing (e i) (e j) = 0) → (∀ i, F.refinement (e i) = 0) →
  ∀ B : FiniteGL (Lambda G) (n+n), Simple B →
  (∀ i r, B.val r (Fin.castAdd n i) = e i r) →
  (∀ i j : Fin n, F.pairing (e i) (fun r => B.val r (Fin.natAdd n j)) =
    if i = j then 1 else 0) →
  ∃ C : Matrix (Fin n) (Fin n) (Lambda G), (∀ i j, j < i → C i j = 0) ∧
    upperBlock C ∈ FiniteElementarySubgroup (Lambda G) (n+n) ∧
    SimpleIsometry (hyperbolic G k n) F (B * upperBlock C)

def groupLaws : Prop := ∀ (G : Type u) [Group G] (k : ℕ),
  (∀ n, ∃ D : SimpleForm G k (n+n), D.val = hyperbolic G k n ∧ classOf D = 0) ∧
  (∀ {n m} (F : SimpleForm G k n) (H : SimpleForm G k m),
    ∃ D : SimpleForm G k (n+m), D.val = orthogonal F.val H.val ∧
      classOf D = classOf F + classOf H) ∧
  (∀ {n} (F H : SimpleForm G k n) A, SimpleIsometry F.val H.val A → classOf F = classOf H) ∧
  (∀ {n} (F : SimpleForm G k n), ∃ N : SimpleForm G k n, N.val = negative F.val ∧
    BasedLagrangian (orthogonal F.val N.val)
      (fun i => Fin.append (unitColumn G i) (unitColumn G i)) ∧
    classOf N = -classOf F) ∧
  Function.Surjective (fun F : Objects G k => classOf F.2)

/-- Equality detects a single simple comparison after stabilization on both sides. -/
def classification : Prop := ∀ (G : Type u) [Group G] (k : ℕ)
    {n m : ℕ} (F : SimpleForm G k n) (H : SimpleForm G k m),
  classOf F = classOf H ↔
    ∃ (a b : ℕ) (h : n + (a+a) = m + (b+b)) (A : FiniteGL (Lambda G) (m + (b+b))),
      SimpleIsometry (h ▸ orthogonal F.val (hyperbolic G k a) : Form G k (m + (b+b)))
        (orthogonal H.val (hyperbolic G k b)) A

abbrev EvenType := ∀ (G : Type u) [Group G], ℕ → Type u
abbrev ClassType := ∀ {G : Type u} [Group G] {k n : ℕ}, SimpleForm G k n → Even G k
end AlgebraSpec
end IndexGeometry.TOP08.Quadratic
