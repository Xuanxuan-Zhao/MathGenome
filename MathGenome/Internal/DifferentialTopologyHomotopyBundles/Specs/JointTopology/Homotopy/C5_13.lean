import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFormsCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFormsMultiply

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace JointTopology.Homotopy.DeRham
open PL PL.Integration Layers Compare SimpCochain
universe u
variable {S : SimplexSystem} (P : PolynomialForms.{u} S) (F : Transform P)
  {K : SSet.{u}} (L : K.Subcomplex)

abbrev δc (n : ℕ) : C L n →ₗ[ℚ] C L (n+1) :=
  ((complex L).d n (n+1)).hom

/-- Integration viewed as ordinary simplex values. -/
abbrev values (n : ℕ) (a : Forms P n K) := (F n K a).val.val

/-- Bijectivity on cycles modulo boundaries, split at degree zero.
The forward preservation of boundaries follows from the cochain identity.
Take L = ⊥ for absolute cohomology. -/
def ClassIso : Prop :=
  (∀ a : Forms P 0 K, fp P 0 L.ι a = 0 → df P 0 K a = 0 →
    values P F 0 a = 0 → a = 0) ∧
  (∀ y : C L 0, δc L 0 y = 0 → ∃ a, fp P 0 L.ι a = 0 ∧
    df P 0 K a = 0 ∧ values P F 0 a = y.val) ∧
  (∀ n (a : Forms P (n+1) K), fp P (n+1) L.ι a = 0 → df P (n+1) K a = 0 →
    ∀ b : C L n, values P F (n+1) a = (δc L n b).val →
      ∃ z, fp P n L.ι z = 0 ∧ df P n K z = a) ∧
  ∀ n (y : C L (n+1)), δc L (n+1) y = 0 →
    ∃ a, ∃ b : C L n, fp P (n+1) L.ι a = 0 ∧ df P (n+1) K a = 0 ∧
      values P F (n+1) a - y.val = (δc L n b).val

def Boundary (n : ℕ) (f : K _⦋n⦌ → ℚ) : Prop :=
  match n, f with
  | 0, f => f = 0
  | n+1, f => ∃ b : C L n, f = (δc L n b).val

abbrev wedge {p q} (a : Forms P p K) (b : Forms P q K) : Forms P (p+q) K :=
  ⟨a.val * b.val, SetLike.mul_mem_graded a.property b.property⟩

/-- Equality of product classes, including the two relative actions. -/
def Products : Prop := ∀ p q (a : Forms P p K) (b : Forms P q K),
  df P p K a = 0 → df P q K b = 0 →
  fp P p L.ι a = 0 ∨ fp P q L.ι b = 0 →
  Boundary L (p+q) (values P F (p+q) (wedge P a b) -
    cup (X := K) (p := p) (q := q) (values P F p a) (values P F q b))

def polynomialComparison : Prop :=
  ∀ {T : SimplexSystem} (Q : PolynomialForms.{u} T),
  (∃ I : Integral T, Laws T I) ∧
  ∀ I : Integral T, Laws T I →
  ∃ (G : Transform Q) (d : Differential.{u}),
    (∀ n (X : SSet.{u}) a x, values Q G n (K := X) a x = I n (((Q.obj X).ev ⦋n⦌ x).toAlgHom a.val)) ∧
    (∀ n X a, (G (n+1) X (df Q n X a)).val = δc (absSub X) n (G n X a).val) ∧
    (∀ {X Y} (i : X ⟶ Y) n a, G n X (fp Q n i a) = cp n i (G n Y a)) ∧
    (∀ n X a, (d n X a).val = δc (absSub X) n a.val) ∧
    (∀ X, ExactCone Q G d X (fun _ _ => True) (fun _ _ => True)) ∧
    (∀ {X Y} (i : X ⟶ Y) [Mono i], Function.Surjective (Q.pull i).toAlgHom ∧
      ExactCone Q G d Y (fun n a => fp Q n i a = 0) (fun n a => cp n i a = 0)) ∧
    (∀ (X : SSet.{u}) (x : X _⦋0⦌), values Q G 0 (K := X)
      ⟨1, SetLike.one_mem_graded (Q.obj X).A.grade⟩ x = 1) ∧
    ∀ (X : SSet.{u}) (B : X.Subcomplex), ClassIso Q G B ∧ Products Q G B
end JointTopology.Homotopy.DeRham
