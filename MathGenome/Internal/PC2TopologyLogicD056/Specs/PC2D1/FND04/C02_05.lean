import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Poly

namespace PC2D1.FND04.Poly.C02_05
universe u

def Substitution : Prop :=
  ∀ {O : Type u} {s : Fragment} {Δ Δ' : Delta} {Γ Γ' : Gamma O} {M : Tm O} {A : Ty O}
    (θ : Nat → Ty O) (σ : Nat → Tm O),
    HasType s Δ Γ M A → Context s Δ' Γ' →
    (∀ X ∈ Δ, (θ X).Formed s Δ') →
    (∀ x B, (x,B) ∈ Γ → HasType s Δ' Γ' (σ x) (B.subst θ)) →
    HasType s Δ' Γ' (M.subst θ σ) (A.subst θ)

def Preservation : Prop :=
  ∀ {O : Type u} {s : Fragment} {Δ : Delta} {Γ : Gamma O} {M N : Tm O} {A : Ty O},
    HasType s Δ Γ M A → Step M N → HasType s Δ Γ N A

end PC2D1.FND04.Poly.C02_05
