import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GValuationData

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace A056.Geometry.GCylinders

def box {n : ℕ} (w : Fin n → ℝ) : Set (E n) :=
  {x | ∀ i, x i ∈ Set.Icc 0 (w i)}

def cube (n : ℕ) := box (n := n) (fun _ => 1)

def slab {m : ℕ} (t : ℝ) (A : Set (E m)) : Set (E (m+1)) :=
  {x | x 0 ∈ Set.Icc 0 t ∧ (WithLp.toLp 2 (fun i : Fin m => x i.succ)) ∈ A}

def classification (m : ℕ) : Prop :=
  ∀ ψ : Set (E m) → ℝ, IsContinuousInvariantValuation ψ → IsSimpleValuation ψ →
    IsEvenValuation ψ → ∃ c : ℝ, ∀ K, IsCompact K → Convex ℝ K →
      ψ K = c * (volume K).toReal

def conclusion {m : ℕ} (φ : Set (E (m+1)) → ℝ) : Prop :=
  (∀ (a : E (m+1)) (g : O (m+1)) (w : Fin (m+1) → ℝ), (∀ i, 0 ≤ w i) →
    φ ((fun x => a + g x) '' box w) = 0) ∧
  (∀ (a : E (m+1)) (g : O (m+1)),
    let ψ := fun A : Set (E m) => φ ((fun x => a + g x) '' slab 1 A)
    IsContinuousInvariantValuation ψ ∧ IsSimpleValuation ψ ∧ IsEvenValuation ψ ∧
      ψ (cube m) = 0 ∧ ∀ A, IsCompact A → Convex ℝ A → ψ A = 0) ∧
  (∀ (e : E (m+1)), ‖e‖ = 1 → ∀ (b t : ℝ), 0 ≤ t →
    ∀ A : Set (E (m+1)), IsCompact A → Convex ℝ A →
      (∀ x ∈ A, ⟪e, x⟫ = b) → φ (A + segment ℝ 0 (t • e)) = 0)

def expected : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → classification m → ∀ φ : Set (E (m+1)) → ℝ,
    IsContinuousInvariantValuation φ → IsSimpleValuation φ → IsEvenValuation φ →
    φ (cube (m+1)) = 0 → conclusion φ

end A056.Geometry.GCylinders
