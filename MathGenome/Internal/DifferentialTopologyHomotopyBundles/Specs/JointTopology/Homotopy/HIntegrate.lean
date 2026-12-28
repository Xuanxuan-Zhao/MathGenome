import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimpCochain
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
open CategoryTheory Opposite Polynomial
open scoped Simplicial
namespace JointTopology.Homotopy.PL.Integration
open JointTopology.SimpCochain
universe u

def beta (a b : ℕ) : ℚ :=
  (a.factorial : ℚ) * b.factorial / (a+b+1).factorial

/-- Integrate x^a (R-x)^b, where R is the remaining barycentric mass. -/
def primitiveSpec : Prop := ∀ (a b : ℕ) (R : ℚ), ∃ p : ℚ[X],
  derivative p = X^a * (Polynomial.C R - X)^b ∧
  p.eval 0 = 0 ∧ p.eval R = beta a b * R^(a+b+1)

def iterate {m : ℕ} (e : Fin m → ℕ) (l : List (Fin m)) : ℕ → ℚ :=
  l.foldr (fun i rec b => beta (e i) b * rec (e i + b + 1)) (fun _ => 1)

def ordersSpec : Prop := ∀ (m b : ℕ) (e : Fin m → ℕ) (l : List (Fin m)),
  l.Perm (List.finRange m) →
  iterate e l b = (b.factorial : ℚ) * (∏ i, ((e i).factorial : ℚ)) /
    ((b + (∑ i, e i) + m).factorial : ℚ)

variable (S : SimplexSystem)
abbrev A (m : ℕ) := (S.form ⦋m⦌).A
def volume (m : ℕ) : A S m :=
  ((List.finRange m).map fun i => (A S m).d ((S.form ⦋m⦌).t i.succ)).prod

def term (m b : ℕ) (e : Fin m → ℕ) : A S m :=
  (S.form ⦋m⦌).t 0 ^ b *
    ((List.finRange m).map fun i => (S.form ⦋m⦌).t i.succ ^ e i).prod * volume S m

/-- Only the top degree of each functional is used. -/
abbrev Integral := (∀ m, A S m →ₗ[ℚ] ℚ)

def Laws (I : Integral S) : Prop :=
  (∀ m b e, I m (term S m b e) = iterate e (List.finRange m) b) ∧
  (∀ n (a : A S (n+1)), a ∈ (A S (n+1)).grade n →
    I (n+1) ((A S (n+1)).d a) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • I n ((S.pull (SimplexCategory.δ i)).toAlgHom a)) ∧
  ∀ m n, m < n → ∀ (f : ⦋n⦌ ⟶ ⦋m⦌) (a : A S m),
    a ∈ (A S m).grade n → I n ((S.pull f).toAlgHom a) = 0

def existenceSpec : Prop := ∀ T : SimplexSystem, ∃ I : Integral T, Laws T I

variable {S} (P : PolynomialForms.{u} S)
abbrev G (K : SSet.{u}) (n : ℕ) := (P.obj K).A.grade n
abbrev Cochains (K : SSet.{u}) (n : ℕ) := SimpCochain.C (X := K) ⊥ n

def cochainSpec : Prop := ∀ {T : SimplexSystem} (Q : PolynomialForms.{u} T)
  (I : Integral T), Laws T I →
  ∃ F : ∀ (K : SSet.{u}) (n : ℕ), G Q K n →ₗ[ℚ] Cochains K n,
    (∀ K n a x, (F K n a).val x = I n (((Q.obj K).ev ⦋n⦌ x).toAlgHom a.val)) ∧
    (∀ K n a, Normal (X := K) ⊥ (F K n a)) ∧
    (∀ K n a, F K (n+1) ⟨(Q.obj K).A.d a.val, (Q.obj K).A.degree a.property⟩ =
      (complex (X := K) ⊥).d n (n+1) (F K n a)) ∧
    ∀ {K L} (f : K ⟶ L) n (a : G Q L n) x,
      (F K n ⟨(Q.pull f).toAlgHom a.val, (Q.pull f).graded a.property⟩).val x =
        (F L n a).val (f.app (op ⦋n⦌) x)
end JointTopology.Homotopy.PL.Integration
