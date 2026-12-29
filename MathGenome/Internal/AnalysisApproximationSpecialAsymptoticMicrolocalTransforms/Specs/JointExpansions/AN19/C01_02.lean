import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_01

noncomputable section
open scoped ContDiff
namespace JointExpansions.AN19
namespace Bookkeeping
variable {n : ℕ}
def degree (α : MI n) : ℕ := ∑ i, α i

/-- Pointwise form of a common upper bound on the finite set of weighted
derivative seminorms through total order N. -/
def Bound (N : ℕ) (M m : ℝ) (a : Sym n) (z : E n × E n) : Prop :=
  ∀ α β, degree α + degree β ≤ N →
    ‖mixed α β a z‖ ≤ M * rho z.2 ^ (m - degree β)

abbrev Mat (n p q : ℕ) := E n × E n → Matrix (Fin p) (Fin q) ℂ
end Bookkeeping
open Bookkeeping
namespace Expected

def weight_add : Prop :=
  ∀ {n : ℕ} (s : ℝ) (ξ η : E n),
    rho (ξ + η) ^ s ≤ (2 : ℝ) ^ (|s| / 2) * rho ξ ^ s * rho η ^ |s|

def finite_bounds : Prop :=
  ∀ {n : ℕ} {K : Set (E n)} {m : ℝ} {a : Sym n}, symbolBounds K m a →
    ∀ N, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ ξ, Bound N M m a (x,ξ)

def derivative_bounds : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m M : ℝ} {a : Sym n} {z : E n × E n},
    IsOpen U → z.1 ∈ U → ContDiffOn ℝ ∞ a (U ×ˢ Set.univ) →
    ∀ (α β : MI n) (N : ℕ), Bound (N + degree α + degree β) M m a z →
      Bound N M (m - degree β) (mixed α β a) z

def product_bounds : Prop :=
  ∀ (N : ℕ) (A B : ℝ), 0 ≤ A → 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n : ℕ} {U : Set (E n)} {m l : ℝ} {a b : Sym n} {z : E n × E n},
    IsOpen U → z.1 ∈ U → ContDiffOn ℝ ∞ a (U ×ˢ Set.univ) →
    ContDiffOn ℝ ∞ b (U ×ˢ Set.univ) →
    Bound N A m a z → Bound N B l b z → Bound N C (m+l) (a*b) z

def matrix_bounds : Prop :=
  ∀ (N q : ℕ) (A B : ℝ), 0 ≤ A → 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n p r : ℕ} {U : Set (E n)} {m l : ℝ} {a : Mat n p q} {b : Mat n q r}
      {z : E n × E n}, IsOpen U → z.1 ∈ U →
    EntrywiseSym (fun f => ContDiffOn ℝ ∞ f (U ×ˢ Set.univ) ∧ Bound N A m f z) a →
    EntrywiseSym (fun f => ContDiffOn ℝ ∞ f (U ×ˢ Set.univ) ∧ Bound N B l f z) b →
    EntrywiseSym (fun f => ContDiffOn ℝ ∞ f (U ×ˢ Set.univ) ∧ Bound N C (m+l) f z)
      (fun w => a w * b w)

def inverse_bounds : Prop :=
  ∀ (N : ℕ) (A c : ℝ), 0 ≤ A → 0 < c → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : Sym n} {z : E n × E n},
    IsOpen U → z.1 ∈ U → ContDiffOn ℝ ∞ a (U ×ˢ Set.univ) →
    Bound N A m a z → c * rho z.2 ^ m ≤ ‖a z‖ →
    ContDiffAt ℝ ∞ a⁻¹ z ∧ Bound N C (-m) a⁻¹ z

def symbol_rules : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : Sym n}, IsSymbol U m a →
    (∀ α β, IsSymbol U (m - degree β) (mixed α β a)) ∧
    (∀ {l : ℝ} {b : Sym n}, IsSymbol U l b → IsSymbol U (m+l) (a*b)) ∧
    (∀ K ⊆ U, IsCompact K → ∀ c : ℝ, 0 < c → ∀ α β, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ ξ, c * rho ξ ^ m ≤ ‖a (x,ξ)‖ →
      ‖mixed α β a⁻¹ (x,ξ)‖ ≤ C * rho ξ ^ (-m - degree β))

end Expected
end JointExpansions.AN19
