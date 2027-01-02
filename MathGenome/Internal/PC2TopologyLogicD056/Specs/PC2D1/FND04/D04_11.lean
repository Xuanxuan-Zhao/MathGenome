import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuSemantics

namespace PC2D1.FND04.Mu.Expected
universe u

def positiveBinders : Prop :=
  den_local.{u} ∧ den_mono.{u} ∧ body_mono.{u} ∧ mu_fixed.{u} ∧ nu_fixed.{u} ∧
    mu_le.{u} ∧ le_nu.{u}

def den_substMany : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (σ : Var → Formula) (ρ : Env M),
    den M (A.substMany σ) ρ = den M A (fun z => den M (σ z) ρ)

def den_subst : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (x : Var) (B : Formula) (ρ : Env M),
    den M (A.subst x B) ρ = den M A (update M ρ x (den M B ρ))

def mu_unfold : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (x : Var) (ρ : Env M),
    den M (.mu x A) ρ = den M (A.subst x (.mu x A)) ρ

def nu_unfold : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (x : Var) (ρ : Env M),
    den M (.nu x A) ρ = den M (A.subst x (.nu x A)) ρ

end PC2D1.FND04.Mu.Expected
