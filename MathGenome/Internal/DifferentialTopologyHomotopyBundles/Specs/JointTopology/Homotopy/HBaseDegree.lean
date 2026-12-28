import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFreeAlgebra
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_1
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
open scoped TensorProduct
open JointTopology.Homotopy
universe u v w
namespace JointTopology.BaseDegree

structure Extension (A : CDGA.{u}) (V : ℕ → Type v) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ (V i)] (T : CDGA.{w}) where
  l : A →ₐ[ℚ] T
  r : Lambda V →ₐ[ℚ] T
  left : ∀ i a, a ∈ A.grade i → l a ∈ T.grade i
  right : ∀ i b, b ∈ lambdaGrade V i → r b ∈ T.grade i
  e : (A ⊗[ℚ] Lambda V) ≃ₗ[ℚ] T
  pure_eq : ∀ a b, e (a ⊗ₜ[ℚ] b) = l a * r b
  chain : ∀ a, T.d (l a) = l (A.d a)

variable {A : CDGA.{u}} {V : ℕ → Type v} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℚ (V i)] {T : CDGA.{w}} (X : Extension A V T)

def piece (T : CDGA) (n : ℤ) : Submodule ℚ T :=
  if n < 0 then ⊥ else T.grade n.toNat

def F (p n : ℤ) : Submodule ℚ T :=
  Submodule.span ℚ {z | ∃ i j : ℕ, p ≤ i ∧ n = (i:ℤ)+j ∧
    ∃ a ∈ A.grade i, ∃ b ∈ lambdaGrade V j, z = X.l a * X.r b}

def Z (r p n : ℤ) := F X p n ⊓ (F X (p+r) (n+1)).comap T.d

/-- Equivalent to the two Z terms since the derivative of the primitive
must lie in F^p. For page zero use just F^(p+1). -/
def B (r p n : ℤ) :=
  if r = 0 then F X (p+1) n else
  Z X (r-1) (p+1) n ⊔ (F X p n ⊓ (F X (p-r+1) (n-1)).map T.d)

def closed (p n : ℤ) := F X p n ⊓ LinearMap.ker T.d
def exacts (T : CDGA) (n : ℤ) := (piece T (n-1)).map T.d

/-- Compare quotient presentations by their representatives and equality
relations. The filtered subspaces in the quotient are images under π. -/
def Truncation (j N : ℤ) : Prop :=
  let K := F X (N+1)
  let π := fun n => (K n).mkQ
  ∃ d : ∀ n, (T ⧸ K n) →ₗ[ℚ] (T ⧸ K (n+1)),
    (∀ n x, d n (π n x) = π (n+1) (T.d x)) ∧
    (∀ n y, d (n+1) (d n y) = 0) ∧
    (∀ n, j-1 ≤ n → n ≤ j+1 → Function.Bijective (π n)) ∧
    (∀ p x, x ∈ closed X p j ↔
      π j x ∈ (F X p j).map (π j) ⊓ LinearMap.ker (d j)) ∧
    (∀ x, x ∈ exacts T j ↔ (∃ z ∈ piece T (j-1), π j (T.d z) = π j x)) ∧
    (∀ r p x, x ∈ Z X r p j ↔ π j x ∈
      (F X p j).map (π j) ⊓ ((F X (p+r) (j+1)).map (π (j+1))).comap (d j)) ∧
    (∀ r p x, x ∈ B X r p j ↔ (if r = 0 then π j x ∈ (F X (p+1) j).map (π j) else
      ∃ y z, π j y ∈ (F X (p+1) j).map (π j) ∧
        π (j+1) (T.d y) ∈ (F X (p+1+(r-1)) (j+1)).map (π (j+1)) ∧
        π (j-1) z ∈ (F X (p-r+1) (j-1)).map (π (j-1)) ∧
        π j (T.d z) ∈ (F X p j).map (π j) ∧ π j (y + T.d z) = π j x))

def Stable : Prop :=
  ∀ j : ℤ, 0 ≤ j → ∀ p r : ℤ, j+2 < r →
    (∀ x ∈ closed X p j, x ∈ Z X r p j) ∧
    (∀ x ∈ Z X r p j, ∃ y ∈ closed X p j, x-y ∈ B X r p j) ∧
    (∀ x ∈ closed X p j, x ∈ B X r p j ↔
      x ∈ closed X (p+1) j ⊔ exacts T j)

def Pages : Prop :=
  ∀ r : ℤ, 0 ≤ r → ∀ p n : ℤ,
    B X r p n ≤ Z X r p n ∧
    Z X r p n ≤ (Z X r (p+r) (n+1)).comap T.d ∧
    B X r p n ≤ (B X r (p+r) (n+1)).comap T.d ∧
    ∀ q m x y, x ∈ Z X r p n → y ∈ Z X r q m →
      x*y ∈ Z X r (p+q) (n+m) ∧
      (x ∈ B X r p n → x*y ∈ B X r (p+q) (n+m)) ∧
      (y ∈ B X r q m → x*y ∈ B X r (p+q) (n+m)) ∧
      T.d (x*y) = T.d x*y + ((-1 : ℚ)^n.toNat) • (x*T.d y)

def General : Prop :=
  (∀ p q n, p ≤ q → F X q n ≤ F X p n) ∧
  (∀ p n, F X p n ≤ piece T n ∧ (p ≤ 0 → F X p n = piece T n) ∧
    (n < p → F X p n = ⊥) ∧ F X p n ≤ (F X p (n+1)).comap T.d) ∧
  (∀ p q n m x y, x ∈ F X p n → y ∈ F X q m → x*y ∈ F X (p+q) (n+m)) ∧
  (∀ j N, 0 ≤ j → j+1 ≤ N → Truncation X j N) ∧ Stable X ∧ Pages X

def PureTwist : Prop :=
  Subsingleton (V 0) ∧ ∀ i x, ∃ a ∈ A.grade (i+1), A.d a = 0 ∧
    T.d (X.r (generator V i x)) = X.l a

def baseD : T →ₗ[ℚ] T :=
  X.e.toLinearMap.comp ((TensorProduct.map A.d LinearMap.id).comp X.e.symm.toLinearMap)

def tensorH (A : CDGA) (V : ℕ → Type v) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ (V i)] (p q : ℕ) : Submodule ℚ (A.Cohomology ⊗[ℚ] Lambda V) :=
  Submodule.span ℚ {z | ∃ a ∈ A.cohomologyGrade p, ∃ b ∈ lambdaGrade V q, z = a ⊗ₜ[ℚ] b}

abbrev cl (a : A.cycles) := Ideal.Quotient.mkₐ ℚ A.boundaries a

/-- Specify the isomorphism on spanning pure tensors and their products. -/
def Second : Prop :=
  (∀ p n x, x ∈ F X p n → T.d x - baseD X x ∈ F X (p+2) (n+1) ∧
    T.d x ∈ F X (p+1) (n+1)) ∧
  ∃ h : ℕ → T →ₗ[ℚ] (A.Cohomology ⊗[ℚ] Lambda V),
    (∀ p q : ℕ, (Z X 2 p (↑p+↑q)).map (h p) = tensorH A V p q ∧
      ∀ x ∈ Z X 2 p (↑p+↑q), h p x = 0 ↔ x ∈ B X 2 p (↑p+↑q)) ∧
    (∀ p q : ℕ, ∀ a : A.cycles, a.val ∈ A.grade p → ∀ b ∈ lambdaGrade V q,
      X.l a.val * X.r b ∈ Z X 2 p (↑p+↑q) ∧ h p (X.l a.val * X.r b) = cl a ⊗ₜ[ℚ] b) ∧
    (∀ p q i j : ℕ, ∀ a c : A.cycles, a.val ∈ A.grade p → c.val ∈ A.grade i →
      ∀ b ∈ lambdaGrade V q, ∀ d ∈ lambdaGrade V j,
      h (p+i) (X.l a.val * X.r b * (X.l c.val * X.r d)) =
        ((-1 : ℚ)^(q*i)) • ((cl a * cl c) ⊗ₜ[ℚ] (b*d)))

end JointTopology.BaseDegree
namespace Specs.JointTopology
open _root_.JointTopology.BaseDegree
def baseDegreeConvergence : Prop :=
  ∀ (A : CDGA.{u}) (V : ℕ → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (T : CDGA.{w}) (X : Extension A V T), General X
def baseDegreeSecondPage : Prop :=
  ∀ (A : CDGA.{u}) (V : ℕ → Type v) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (T : CDGA.{w}) (X : Extension A V T), PureTwist X → Second X
end Specs.JointTopology
