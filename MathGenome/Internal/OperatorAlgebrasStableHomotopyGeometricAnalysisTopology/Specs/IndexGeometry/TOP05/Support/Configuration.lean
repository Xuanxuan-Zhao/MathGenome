import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Convolution
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section
open JointGeometry.Spectra.Specs
open scoped OnePoint TensorProduct ComplexConjugate
namespace IndexGeometry.TOP05.ConfigurationSpec
open OrthogonalSpec ConvolutionSpec
variable {m n : ℕ}

abbrev Sym (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Exps (n : ℕ) := Fin n →₀ ℕ

/-- In orthonormal coordinates the permutation sum counts the stabilizer
of the multiset of basis vectors. -/
def weight (d : Exps n) : ℂ := ∏ i, (Nat.factorial (d i) : ℂ)

def herm (p q : Sym n) : ℂ :=
  ∑ d ∈ p.support, conj (p.coeff d) * q.coeff d * weight d

def push (f : V m →ₗᵢ[ℝ] V n) : Sym m →ₐ[ℂ] Sym n :=
  MvPolynomial.aeval fun i =>
    ∑ j, MvPolynomial.C ((f (EuclideanSpace.single i 1) j : ℝ) : ℂ) * MvPolynomial.X j

def tensor (p : Sym m) (q : Sym n) : Sym (m+n) :=
  MvPolynomial.rename (Fin.castAdd n) p * MvPolynomial.rename (Fin.natAdd m) q

def Isometric : Prop :=
  (∀ n (p : Sym n), herm p p = 0 ↔ p = 0) ∧
  (∀ m n (f : V m →ₗᵢ[ℝ] V n) (p q : Sym m), herm (push f p) (push f q) = herm p q) ∧
  ∀ m n, (∃ e : Sym m ⊗[ℂ] Sym n ≃ₗ[ℂ] Sym (m+n),
    ∀ p q, e (p ⊗ₜ[ℂ] q) = tensor p q) ∧
    ∀ (p p' : Sym m) (q q' : Sym n),
      herm (tensor p q) (tensor p' q') = herm p p' * herm q q'

/-- Finite coordinate stages of the Stiefel spaces. Each vector has a
sphere label. Higher rank labels are represented by repeated points. -/
structure Frame (n k : ℕ) (s : Finset (Exps n)) where
  label : Fin k → OnePoint (V n)
  vec : Fin k → Sym n
  bound : ∀ i, (vec i).support ⊆ s
  orth : ∀ i j, herm (vec i) (vec j) = if i = j then 1 else 0

instance {k : ℕ} {s : Finset (Exps n)} : TopologicalSpace (Frame n k s) :=
  TopologicalSpace.induced (fun a => (a.label, fun i (d : s) => (a.vec i).coeff d.val))
    inferInstance

abbrev Raw (n : ℕ) := Σ k s, Frame n k s

def fiber (a : Raw n) (x : V n) : Submodule ℂ (Sym n) :=
  Submodule.span ℂ {p | ∃ i, a.2.2.label i = OnePoint.some x ∧ a.2.2.vec i = p}

def rel (n : ℕ) : Setoid (Raw n) := Setoid.ker fiber
abbrev Config (n : ℕ) := Quotient (rel n)
def project (a : Raw n) : Config n := Quotient.mk _ a
def atLabel (a : Config n) : V n → Submodule ℂ (Sym n) :=
  Quotient.lift fiber (fun _ _ h => h) a

def empty (n : ℕ) : Config n :=
  project ⟨0, ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

def single (x : OnePoint (V n)) : Raw n :=
  ⟨1, {0}, fun _ => x, fun _ => 1, by simp, by
    intro i j
    rw [Subsingleton.elim i j]
    simp [herm, weight]⟩

def eta (x : OnePoint (V n)) := project (single x)
def level (n : ℕ) := based (Config n) (empty n)
def ZeroLevel : Prop := ∃ e : OnePoint (V 0) ≃ₜ Config 0,
  (∀ x, e x = eta x) ∧ e ∞ = empty 0

def translate (p : Total m n) : OnePoint (V m) → OnePoint (V n)
  | .some x => OnePoint.some (p.vec + p.emb x)
  | .infty => ∞

def imageAt (p : Total m n) (a : Config m) (y : V n) : Submodule ℂ (Sym n) :=
  ⨆ x : V m, ⨆ (_ : p.vec + p.emb x = y), (atLabel a x).map (push p.emb).toLinearMap

def productAt (a : Config m) (b : Config n) (z : V (m+n)) : Submodule ℂ (Sym (m+n)) :=
  Submodule.span ℂ {r | ∃ p ∈ atLabel a (split m n z).ofLp.1,
    ∃ q ∈ atLabel b (split m n z).ofLp.2, tensor p q = r}

abbrev Action := ∀ {m n}, J m n → Config m → Config n

def diagram (act : Action) : Diagram.{0} where
  level := level
  act := act

/-- The commutative monoid laws on generators for Day convolution,
using the coordinate isometries of ConvolutionSpec.coherent. -/
def RingExists : Prop :=
  ∃ (act : Action) (valid : IsSpectrum (diagram act)),
    (∀ m n (p : Total m n) a, atLabel (act (OnePoint.some p) a) = imageAt p a) ∧
    (∀ n, Continuous (@eta n) ∧ eta (∞ : OnePoint (V n)) = empty n) ∧
    (∀ m n (p : Total m n) x, act (OnePoint.some p) (eta x) = eta (translate p x)) ∧
    ∃ mul : Pairing ⟨diagram act, valid⟩ ⟨diagram act, valid⟩ ⟨diagram act, valid⟩,
      (∀ a b (x : Config a) (y : Config b), atLabel (mul.pair a b x y) = productAt x y) ∧
      (∀ a b c, ∃ j : J (a+(b+c)) (a+b+c),
        (∀ x y z, realizes j (joinV x (joinV y z)) (joinV (joinV x y) z)) ∧
        ∀ x y z, mul.pair (a+b) c (mul.pair a b x y) z =
          act j (mul.pair a (b+c) x (mul.pair b c y z))) ∧
      (∀ a b, ∃ j : J (b+a) (a+b),
        (∀ x y, realizes j (joinV x y) (joinV y x)) ∧
        ∀ x y, mul.pair a b x y = act j (mul.pair b a y x)) ∧
      ∀ a, ∃ l : J a (0+a), ∃ r : J a (a+0),
        (∀ x, realizes l x (joinV (0 : V 0) x) ∧ realizes r x (joinV x (0 : V 0))) ∧
        ∀ x, mul.pair 0 a (eta (OnePoint.some 0)) x = act l x ∧
          mul.pair a 0 x (eta (OnePoint.some 0)) = act r x

end IndexGeometry.TOP05.ConfigurationSpec
