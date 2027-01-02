import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Whitehead

noncomputable section
namespace IndexGeometry.TOP08.Quadratic
open KTheoryFoundations
open scoped MonoidAlgebra Matrix

universe u
abbrev Lambda (G : Type u) := ℤ[G]
variable {G : Type u} [Group G] {n k : ℕ}

/-- Inversion of labels, with integral coefficients unchanged. -/
def bar : Lambda G ≃+ Lambda G :=
  MonoidAlgebra.mapDomainAddEquiv ℤ (Equiv.inv G)

@[simp] theorem bar_single (g : G) (z : ℤ) :
    bar (MonoidAlgebra.single g z) = MonoidAlgebra.single g⁻¹ z :=
  MonoidAlgebra.mapDomainAddEquiv_single (Equiv.inv G) z g

@[simp] theorem bar_bar (x : Lambda G) : bar (bar x) = x := by
  change bar.symm (bar x) = x
  exact bar.symm_apply_apply x

theorem bar_mul (x y : Lambda G) : bar (x * y) = bar y * bar x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, mul_add]
  | single g z =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mul_add, map_add, ha, hb, add_mul]
    | single h w => simp [mul_comm z w]

def epsilon (G : Type u) [Group G] (k : ℕ) : Lambda G := (-1) ^ k

def relations (G : Type u) [Group G] (k : ℕ) : AddSubgroup (Lambda G) :=
  AddSubgroup.closure (Set.range fun a : Lambda G => a - epsilon G k * bar a)

abbrev Q (G : Type u) [Group G] (k : ℕ) := Lambda G ⧸ relations G k

def project (k : ℕ) : Lambda G →+ Q G k := QuotientAddGroup.mk' _

/-- Coordinates in a chosen ordered basis. The right module structure
is the left module structure over the opposite ring. -/
abbrev Columns (G : Type u) (n : ℕ) := Fin n → Lambda G

def rightMul (x : Columns G n) (a : Lambda G) : Columns G n :=
  MulOpposite.op a • x

def unitColumn (G : Type u) [Group G] {n : ℕ} (i : Fin n) : Columns G n :=
  Pi.single i 1

/-- Matrices have the new basis vectors as columns in the reference basis. -/
def Simple (A : FiniteGL (Lambda G) n) : Prop :=
  Wh.ofStable (StableGL.ofFinite n A) = 0

def SameSimpleBasis (A B : FiniteGL (Lambda G) n) : Prop := Simple (A⁻¹ * B)

structure Form (G : Type u) [Group G] (k n : ℕ) where
  pairing : Columns G n → Columns G n → Lambda G
  refinement : Columns G n → Q G k

/-- The conjugation and diagonal identities are given on all representatives. -/
structure QuadraticLaws (F : Form G k n) : Prop where
  add_right (x y z) : F.pairing x (y + z) = F.pairing x y + F.pairing x z
  mul_right (x y a) : F.pairing x (rightMul y a) = F.pairing x y * a
  add_left (x y z) : F.pairing (x + y) z = F.pairing x z + F.pairing y z
  mul_left (x y a) : F.pairing (rightMul x a) y = bar a * F.pairing x y
  hermitian (x y) : F.pairing y x = epsilon G k * bar (F.pairing x y)
  polar (x y) : F.refinement (x + y) =
    F.refinement x + F.refinement y + project k (F.pairing x y)
  conjugate (x a b) : project k b = F.refinement x →
    F.refinement (rightMul x a) = project k (bar a * b * a)
  diagonal (x b) : project k b = F.refinement x →
    F.pairing x x = b + epsilon G k * bar b

def gram (F : Form G k n) : Matrix (Fin n) (Fin n) (Lambda G) :=
  Matrix.of fun i j => F.pairing (unitColumn G i) (unitColumn G j)

def SimpleAdjoint (F : Form G k n) : Prop :=
  ∃ A : FiniteGL (Lambda G) n, A.val = gram F ∧ Simple A

abbrev SimpleForm (G : Type u) [Group G] (k n : ℕ) :=
  { F : Form G k n // QuadraticLaws F ∧ SimpleAdjoint F }

/-- First block meridians, second block longitudes. -/
def crossTerm (x y : Columns G (n+n)) : Lambda G :=
  ∑ i : Fin n, bar (x (Fin.castAdd n i)) * y (Fin.natAdd n i)

def hyperbolic (G : Type u) [Group G] (k n : ℕ) : Form G k (n+n) where
  pairing x y := crossTerm x y + epsilon G k * bar (crossTerm y x)
  refinement x := project k (crossTerm x x)

def meridian (G : Type u) [Group G] (n : ℕ) (i : Fin n) : Columns G (n+n) :=
  unitColumn G (Fin.castAdd n i)

def SimpleIsometry (F H : Form G k n) (A : FiniteGL (Lambda G) n) : Prop :=
  Simple A ∧ (∀ x y, H.pairing (A.val *ᵥ x) (A.val *ᵥ y) = F.pairing x y) ∧
    ∀ x, H.refinement (A.val *ᵥ x) = F.refinement x

/-- The ordered family specifies a basis of its span. The completion
certifies freeness and splitting, and its last columns lift the dual basis.
No isotropy is imposed on those lifts. -/
def BasedLagrangian (F : Form G k (n+n)) (e : Fin n → Columns G (n+n)) : Prop :=
  (∀ i j, F.pairing (e i) (e j) = 0) ∧ (∀ i, F.refinement (e i) = 0) ∧
  ∃ B : FiniteGL (Lambda G) (n+n), Simple B ∧
    (∀ i r, B.val r (Fin.castAdd n i) = e i r) ∧
    ∀ i j : Fin n, F.pairing (e i) (fun r => B.val r (Fin.natAdd n j)) =
      if i = j then 1 else 0

theorem rightMul_apply (x : Columns G n) (a : Lambda G) (i : Fin n) :
    rightMul x a i = x i * a := rfl

/-- Comparison on the lagrangian itself, independent of ambient simplicity. -/
def SameLagrangianBasis (e f : Fin n → Columns G (n+n)) : Prop :=
  ∃ P : FiniteGL (Lambda G) n, Simple P ∧
    ∀ j r, f j r = ∑ i, e i r * P.val i j

namespace Expected
abbrev LambdaType := Type u → Type u
abbrev barType := ∀ {G : Type u} [Group G], Lambda G ≃+ Lambda G
abbrev epsilonType := ∀ (G : Type u) [Group G], ℕ → Lambda G
abbrev relationsType := ∀ (G : Type u) [Group G], ℕ → AddSubgroup (Lambda G)
abbrev QType := ∀ (G : Type u) [Group G], ℕ → Type u
abbrev projectType := ∀ {G : Type u} [Group G], ∀ k : ℕ, Lambda G →+ Q G k
abbrev ColumnsType := Type u → ℕ → Type u
abbrev rightMulType := ∀ {G : Type u} [Group G] {n : ℕ}, Columns G n → Lambda G → Columns G n
abbrev unitColumnType := ∀ (G : Type u) [Group G], ∀ {n : ℕ}, Fin n → Columns G n
abbrev SimpleType := ∀ {G : Type u} [Group G] {n : ℕ}, FiniteGL (Lambda G) n → Prop
abbrev SameSimpleBasisType := ∀ {G : Type u} [Group G] {n : ℕ}, FiniteGL (Lambda G) n → FiniteGL (Lambda G) n → Prop
abbrev FormType := ∀ (G : Type u) [Group G], ℕ → ℕ → Type u
abbrev QuadraticLawsType := ∀ {G : Type u} [Group G] {n k : ℕ}, Form G k n → Prop
abbrev gramType := ∀ {G : Type u} [Group G] {n k : ℕ}, Form G k n → Matrix (Fin n) (Fin n) (Lambda G)
abbrev SimpleAdjointType := ∀ {G : Type u} [Group G] {n k : ℕ}, Form G k n → Prop
abbrev SimpleFormType := ∀ (G : Type u) [Group G], ℕ → ℕ → Type u
abbrev crossTermType := ∀ {G : Type u} [Group G] {n : ℕ}, Columns G (n+n) → Columns G (n+n) → Lambda G
abbrev hyperbolicType := ∀ (G : Type u) [Group G], ∀ k n : ℕ, Form G k (n+n)
abbrev meridianType := ∀ (G : Type u) [Group G], ∀ n : ℕ, Fin n → Columns G (n+n)
abbrev SimpleIsometryType := ∀ {G : Type u} [Group G] {n k : ℕ}, Form G k n → Form G k n → FiniteGL (Lambda G) n → Prop
abbrev BasedLagrangianType := ∀ {G : Type u} [Group G] {n k : ℕ}, Form G k (n+n) → (Fin n → Columns G (n+n)) → Prop
abbrev SameLagrangianBasisType := ∀ {G : Type u} [Group G] {n : ℕ}, (Fin n → Columns G (n+n)) → (Fin n → Columns G (n+n)) → Prop
abbrev FormValue : FormType.{u} := @Quadratic.Form.{u}
abbrev QuadraticLawsValue : QuadraticLawsType.{u} := @Quadratic.QuadraticLaws.{u}
end Expected
end IndexGeometry.TOP08.Quadratic
