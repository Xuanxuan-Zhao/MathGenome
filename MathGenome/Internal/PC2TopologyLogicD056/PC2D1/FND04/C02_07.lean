import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FundamentalF
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_05

namespace PC2D1.FND04.Poly.C02_07
open CandidateOps FundamentalF
universe u
variable {O : Type u} {s : Fragment} {Δ : Delta} {Γ : Gamma O} {M N : Tm O} {A : Ty O}

theorem strongNormalization (h : HasType s Δ Γ M A) : SN M := by
  let ρ : Env O := fun _ => {P | SN P}
  have hr : ∀ X, Candidate (ρ X) := fun _ => candidateSN
  have hi := fundamental h ρ C02_05.tv C02_05.mv hr
    (fun x B _ => variable_mem (candidate ρ hr B) x)
  rw [C02_05.mid] at hi
  exact (candidate ρ hr A).sn hi

theorem preservationMany (h : HasType s Δ Γ M A) (steps : Relation.ReflTransGen Step M N) :
    HasType s Δ Γ N A := by
  induction steps with
  | refl => exact h
  | tail _ step ih => exact C02_05.preservation ih step

theorem simpleNormalization (h : HasType .simple Δ Γ M A) :
    ¬ ∃ r : Nat → Tm O, r 0 = M ∧ ∀ i, SimpleStep (r i) (r (i+1)) := by
  rintro ⟨r, start, steps⟩
  exact strongNormalization h ⟨r, start, fun i => (steps i).2.2⟩

end PC2D1.FND04.Poly.C02_07
