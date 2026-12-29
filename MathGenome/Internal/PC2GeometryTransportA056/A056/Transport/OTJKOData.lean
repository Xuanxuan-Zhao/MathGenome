import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData

noncomputable section
namespace A056.OT.OTJKOData

abbrev Law := JKO.Law

variable {n : ℕ}

abbrev Admissible (V : E n → ℝ) (τ : ℝ) (initial : Law n) :=
  JKO.Admissible V τ initial

abbrev penalty (τ : ℝ) (prev next : Law n) :=
  JKO.penalty τ prev next

abbrev objective (V : E n → ℝ) (τ : ℝ) (prev next : Law n) :=
  JKO.objective V τ prev next

abbrev Step (V : E n → ℝ) (τ : ℝ) (prev next : Law n) :=
  JKO.Step V τ prev next

abbrev IsSequence (V : E n → ℝ) (τ : ℝ) (initial : Law n) (μ : ℕ → Law n) :=
  JKO.IsSequence V τ initial μ

abbrev action (τ : ℝ) (μ : ℕ → Law n) (k : ℕ) :=
  JKO.action τ μ k

abbrev curve (τ : ℝ) (μ : ℕ → Law n) (t : ℝ) :=
  JKO.curve τ μ t

theorem curveOnStep : JKO.Spec.curveOnStep := by
  intro n τ hτ μ k t hlo hhi
  have ht : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hτ.le).trans hlo
  exact congrArg μ ((Nat.floor_eq_iff (div_nonneg ht hτ.le)).2
    ⟨(le_div_iff₀ hτ).2 hlo, (div_lt_iff₀ hτ).2 hhi⟩)

end A056.OT.OTJKOData
