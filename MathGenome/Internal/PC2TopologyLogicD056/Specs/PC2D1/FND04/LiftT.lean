import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TheoryT

namespace PC2D1.FND04.TheoryT.LiftT
open Judgment Expr Syntax

def lifts (n : Nat) (σ : Nat → Expr) := Nat.repeat liftSub n σ

def telescope (σ : Nat → Expr) : Ctx → Ctx
  | [] => []
  | A :: Ξ => subst (lifts Ξ.length σ) A :: telescope σ Ξ

/-- Transport all five judgments, including the context itself. -/
structure Transport (Γ Δ : Ctx) (σ : Nat → Expr) : Prop where
  valid : T (.valid Γ) → T (.valid Δ)
  has : ∀ {e C}, T (.has Γ e C) → T (.has Δ (subst σ e) (C.map (subst σ)))
  equal : ∀ {e f C}, T (.equal Γ e f C) →
    T (.equal Δ (subst σ e) (subst σ f) (C.map (subst σ)))

namespace Expected
def weaken : Prop := ∀ {Γ A}, T (valid Γ) → T (ty Γ A) → ∀ Ξ : Ctx,
  let σ := fun i => var (i+1)
  Transport (Ξ ++ Γ) (telescope σ Ξ ++ A :: Γ) (lifts Ξ.length σ)

def reindex : Prop := ∀ {Γ Δ σ}, TypedSub base Δ Γ σ → ∀ Ξ : Ctx,
  Transport (Ξ ++ Γ) (telescope (env 0 σ) Ξ ++ Δ) (lifts Ξ.length (env 0 σ))

def liftTyped : Prop := ∀ {Γ Δ σ}, TypedSub base Δ Γ σ → ∀ Ξ : Ctx,
  T (valid (Ξ ++ Γ)) →
  TypedSub base (telescope (env 0 σ) Ξ ++ Δ) (Ξ ++ Γ) (Nat.repeat extendSub Ξ.length σ)

def exchange : Prop := ∀ (σ : Nat → Expr) (B : Expr) (args : List Expr),
  subst σ (inst B args) = inst (subst (lifts args.length σ) B) (args.map (subst σ))

def treeSection : Prop := ∀ (σ : Nat → Expr) (A B D d a f : Expr),
  subst σ (recursiveSection A B D d a f) =
    recursiveSection (subst σ A) (subst (liftSub σ) B) (subst (liftSub σ) D)
      (subst (lifts 3 σ) d) (subst σ a) (subst σ f)
end Expected
end PC2D1.FND04.TheoryT.LiftT
