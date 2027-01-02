import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LiftT

namespace PC2D1.FND04.TheoryT.C04_01
open Judgment LiftT

/-- Compare instances at the left classifier. -/
structure Replacement (Γ Δ : Ctx) (σ τ : Nat → Expr) : Prop where
  valid : T (valid Γ) → T (valid Δ)
  has : ∀ {e C}, T (has Γ e C) →
    T (equal Δ (subst σ e) (subst τ e) (C.map (subst σ)))
  equal : ∀ {e f C}, T (equal Γ e f C) →
    T (equal Δ (subst σ e) (subst τ f) (C.map (subst σ)))

namespace Expected
def weakening := LiftT.Expected.weaken
def substitution := LiftT.Expected.reindex

def replacement : Prop := ∀ {Γ Δ s t}, EqualSub base Δ Γ s t → ∀ Ξ : Ctx,
  Replacement (Ξ ++ Γ) (telescope (env 0 s) Ξ ++ Δ)
    (lifts Ξ.length (env 0 s)) (lifts Ξ.length (env 0 t))

def conversion : Prop := ∀ {Γ A B}, T (tyEq Γ A B) → ∀ Ξ : Ctx,
  Transport (Ξ ++ A :: Γ) (Ξ ++ B :: Γ) Expr.var ∧
  Transport (Ξ ++ B :: Γ) (Ξ ++ A :: Γ) Expr.var

def composition : Prop := ∀ {Γ Δ Θ s t}, TypedSub base Δ Γ s → TypedSub base Θ Δ t →
  TypedSub base Θ Γ (compose s t)

def unit : Prop := ∀ {Γ}, T (valid Γ) → TypedSub base Γ Γ (identity Γ)

def laws : Prop := ∀ {Γ Δ s}, TypedSub base Δ Γ s →
  compose (identity Γ) s = s ∧ compose s (identity Δ) = s ∧
  ∀ {Θ t}, TypedSub base Θ Δ t → ∀ {Φ u}, TypedSub base Φ Θ u →
    compose (compose s t) u = compose s (compose t u)
end Expected
end PC2D1.FND04.TheoryT.C04_01
