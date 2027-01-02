import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCalc
import Mathlib.SetTheory.Ordinal.Family

namespace PC2D1.FND04.OmegaStructural.Expected
open OmegaCalc Arithmetic
universe u

def dual_dual : Prop := ∀ {d} (a : Form d), dual (dual a) = a
def rank_dual : Prop := ∀ {d} (a : Form d), rank (dual a) = rank a
def rank_sub : Prop := ∀ {d e} (σ : Fin d → Term e) (a : Form d),
    rank (subForm σ a) = rank a
def sub_dual : Prop := ∀ {d e} (σ : Fin d → Term e) (a : Form d),
    subForm σ (dual a) = dual (subForm σ a)
def rank_nnf : Prop := ∀ {d e} (ρ : Nat → Term d) (τ : Nat → Term e) (a : Fm [1]),
    rank (nnf ρ a) = rank (nnf τ a)
def alpha_nnf : Prop := ∀ {d} (ρ : Nat → Term d) (a b : Fm [1]),
    a.Alpha b → nnf ρ a = nnf ρ b
def norm_value : Prop := ∀ {d} (ρ : Nat → Nat) (t : Tm [1]),
    letI := standardExpansion [1] (fun _ _ => False)
    normTerm (d := d) (fun i => .inl (ρ i)) t = .inl (t.realize ρ)
def normalize_inst : Prop := ∀ (ρ : Nat → Nat) (a : Fm [1]) (x : Nat) (t : Tm [1]),
    letI := standardExpansion [1] (fun _ _ => False)
    normalize ρ (a.inst x t) = normalize (Function.update ρ x (t.realize ρ)) a ∧
    normalize ρ (a.inst x t) = inst (nnf (bindName (d := 0) (fun i => .inl (ρ i)) x) a)
      (t.realize ρ)
def nnf_inst : Prop := ∀ {d} (ρ : Nat → Term d) (a : Fm [1]) (x : Nat) (t : Tm [1]),
    nnf ρ (a.inst x t) = nnf (Function.update ρ x (normTerm ρ t)) a
def components : Prop := ∀ {s C I f}, Components s C I f →
    Components (!s) (dual C) I (fun i => dual (f i)) ∧ ∀ i, rank (f i) < rank C
def weaken : Prop := ∀ {P Q : Option Progression} {r t : Nat} {α β : Ordinal.{u}}
    {Γ Δ : Sequent}, Deriv P r α Γ → Γ ⊆ Δ → α ≤ β → r ≤ t →
    (∀ p, P = some p → Q = some p) → Deriv Q t β Δ
def family_bound : Prop := ∀ {I : Type} (β : I → Ordinal.{u}),
    (∀ i, β i < ⨆ j, β j + 1) ∧ ∀ α, (∀ i, β i < α) → (⨆ j, β j + 1) ≤ α
end PC2D1.FND04.OmegaStructural.Expected
