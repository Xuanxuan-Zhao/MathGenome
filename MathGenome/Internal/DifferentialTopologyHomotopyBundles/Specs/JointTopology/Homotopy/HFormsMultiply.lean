import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIntegrate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_12

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace JointTopology.Homotopy.PL.Integration.Product
open JointTopology.SimpCochain
universe u
variable {S : SimplexSystem}

/-- At output dimension n use the restriction to bidegree (p,n+1-p). -/
abbrev Local (T : SimplexSystem) (n : ℕ) :=
  ℕ → A T n →ₗ[ℚ] A T n →ₗ[ℚ] ℚ

variable (H : ∀ n, Local S n) (P : PolynomialForms.{u} S) (K : SSet.{u})

def eval (n p : ℕ) (a b : (P.obj K).A) (x : K _⦋n⦌) : ℚ :=
  H n p (((P.obj K).ev ⦋n⦌ x).toAlgHom a) (((P.obj K).ev ⦋n⦌ x).toAlgHom b)

def boundary (p : ℕ) (a b : (P.obj K).A) (n : ℕ) : K _⦋n⦌ → ℚ := by
  cases n with
  | zero => exact fun _ => 0
  | succ n => exact fun x => ∑ i : Fin (n+2), (-1 : ℤ)^i.val • eval H P K n p a b (K.δ i x)

def vanishes (L : K.Subcomplex) (a : (P.obj K).A) : Prop :=
  ∀ n (x : K _⦋n⦌), x ∈ L.obj (op ⦋n⦌) → ((P.obj K).ev ⦋n⦌ x).toAlgHom a = 0

def homotopySpec : Prop := ∀ {T : SimplexSystem} (I : Integral T), Laws T I →
  ∃ h : ∀ n, Local T n, ∀ (Q : PolynomialForms.{u} T) (X : SSet.{u}),
    (∀ p q (a b : (Q.obj X).A), a ∈ (Q.obj X).A.grade p → b ∈ (Q.obj X).A.grade q →
      ∀ x : X _⦋p+q⦌,
      I (p+q) (((Q.obj X).ev ⦋p+q⦌ x).toAlgHom (a*b)) -
        cup (X := X) (p := p) (q := q)
          (fun y => I p (((Q.obj X).ev ⦋p⦌ y).toAlgHom a))
          (fun y => I q (((Q.obj X).ev ⦋q⦌ y).toAlgHom b)) x =
      boundary h Q X p a b (p+q) x +
      eval h Q X (p+q) (p+1) ((Q.obj X).A.d a) b x +
      (-1 : ℚ)^p * eval h Q X (p+q) p a ((Q.obj X).A.d b) x) ∧
    ∀ (L : X.Subcomplex) n p a b, vanishes Q X L a ∨ vanishes Q X L b →
      eval h Q X n p a b ∈ rel L (op ⦋n⦌)
end JointTopology.Homotopy.PL.Integration.Product
