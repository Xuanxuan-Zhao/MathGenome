import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LogicalRealizers
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.InductionRealizers
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.Realizability
open Arithmetic Deductions PairData Programs
open private agree total from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LogicalRealizers

/-- A coordinate outside the chosen order can be set to zero. -/
private theorem coordinate (xs : List Nat) (x : Nat) :
    ∃ f : Nat → Nat, Computable f ∧
      ∀ ρ : Nat → Nat, x ∈ xs → f (tupleT (xs.map ρ)) = ρ x := by
  induction xs with
  | nil => exact ⟨_, Computable.const 0, by simp⟩
  | cons y ys ih =>
    cases ys with
    | nil =>
      refine ⟨id, .id, ?_⟩
      intro ρ h
      rw [List.mem_singleton.mp h]
      rfl
    | cons z zs =>
      by_cases h : x = y
      · subst x
        exact ⟨_, Pair.fstT_pr.to_comp, fun ρ _ =>
          (Pair.projections (ρ y) (tupleT ((z :: zs).map ρ))).1⟩
      obtain ⟨f, hf, he⟩ := ih
      refine ⟨_, hf.comp Pair.sndT_pr.to_comp, ?_⟩
      intro ρ hx
      change f (sndT (pairT (ρ y) (tupleT ((z :: zs).map ρ)))) = _
      rw [(Pair.projections _ _).2]
      exact he ρ ((List.mem_cons.mp hx).resolve_left h)

theorem uniformArithmetic : uniformArithmeticExpected := by
  intro Γ C _ hd xs hc hg
  obtain ⟨Δ, hΔ, ⟨⟨d, td⟩⟩⟩ := hd
  choose f hf ef using coordinate xs
  let env := fun u x => f x (fstT u)
  let good := fun p u => ∃ ρ r : Nat → Nat,
    u = pairT (tupleT (xs.map ρ)) (tupleT ((Γ.map Prod.fst).map r)) ∧
    ∀ h ∈ Γ, realizes p ρ (r h.1) h.2
  have agreeOn (ρ : Nat → Nat) (w : Nat) (B : HA.Form []) (p : Bool) (v : Nat)
      (h : ∀ x ∈ B.fv, x ∈ xs) :
      realizes p (env (pairT (tupleT (xs.map ρ)) w)) v B ↔ realizes p ρ v B := by
    apply agree
    intro x hx
    unfold env
    rw [(Pair.projections _ _).1]
    exact ef x ρ (h x hx)
  have inputs : ∀ h ∈ Δ, Uniform env good h.2 := by
    intro h hh
    rcases hΔ h hh with ha | ⟨i, hi⟩
    · obtain ⟨a, ha'⟩ := InductionRealizers.axioms _ ha
      exact total (Computable.const a) (fun p u _ => ha' p (env u))
    · obtain ⟨g, cg, eg⟩ := coordinate (Γ.map Prod.fst) i
      apply total (cg.comp Pair.sndT_pr.to_comp)
      rintro p u ⟨ρ, r, rfl, hr⟩
      apply (agreeOn ρ _ h.2 p _ (hg (i, h.2) hi)).mpr
      change realizes p ρ (g (sndT (pairT _ _))) h.2
      rw [(Pair.projections _ _).2, eg r (List.mem_map.mpr ⟨_, hi, rfl⟩)]
      exact hr (i, h.2) hi
  obtain ⟨e, he⟩ := logicalRealizers td env
    (fun x => (hf x).comp Pair.fstT_pr.to_comp) good inputs
  refine ⟨e, fun p ρ r hr => ?_⟩
  obtain ⟨v, hv, rv⟩ := he p _ ⟨ρ, r, rfl, hr⟩
  exact ⟨v, hv, (agreeOn ρ _ C p v hc).mp rv⟩

end PC2D1.FND04.Realizability
