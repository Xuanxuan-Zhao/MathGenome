import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Instances.Real.Lemmas

open MvPolynomial Filter Topology
namespace Specs.A056.Geometry.PolynomialGrid

def coefficients : Prop :=
  ∀ {m n : ℕ} (S : Fin m → Finset ℝ), (∀ i, (S i).card = n + 1) →
    (∀ i, ∀ a ∈ S i, 0 ≤ a) →
    ∃ w : (Fin m →₀ ℕ) → ((i : Fin m) → ↥(S i)) → ℝ,
      ∀ p : MvPolynomial (Fin m) ℝ, p.IsHomogeneous n →
        ∀ d, p.coeff d = ∑ x : (i : Fin m) → ↥(S i), w d x * eval (fun i => (x i).val) p

def uniqueness : Prop :=
  ∀ {m n : ℕ} {p q : MvPolynomial (Fin m) ℝ}, p.IsHomogeneous n → q.IsHomogeneous n →
    (∀ x : Fin m → ℝ, (∀ i, 0 < x i) → eval x p = eval x q) → p = q

def convergence : Prop :=
  ∀ {m n : ℕ} (S : Fin m → Finset ℝ), (∀ i, (S i).card = n + 1) →
    (∀ i, ∀ a ∈ S i, 0 ≤ a) →
    ∀ {α : Type} {l : Filter α} [l.NeBot] (p : α → MvPolynomial (Fin m) ℝ),
    (∀ a, (p a).IsHomogeneous n) →
    ∀ g : ((i : Fin m) → ↥(S i)) → ℝ,
    (∀ x, Tendsto (fun a => eval (fun i => (x i).val) (p a)) l (𝓝 (g x))) →
    ∃ q : MvPolynomial (Fin m) ℝ, q.IsHomogeneous n ∧
      (∀ x : (i : Fin m) → ↥(S i), eval (fun i => (x i).val) q = g x) ∧
      (∀ d, Tendsto (fun a => (p a).coeff d) l (𝓝 (q.coeff d))) ∧
      (∀ x, Tendsto (fun a => eval x (p a)) l (𝓝 (eval x q)))

end Specs.A056.Geometry.PolynomialGrid
