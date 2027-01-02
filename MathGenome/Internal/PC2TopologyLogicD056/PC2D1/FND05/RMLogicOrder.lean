import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMLogicOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

namespace PC2D1.FND05.RMLogic.Order
open PC2D1.FND04 TwoSort Function
universe w

theorem bounded : RMLogic.Expected.bounded := by
  intro d x s t a
  exact ⟨.cmp d s t, fun hx ha => ⟨.all d x t hx ha, .ex d x t hx ha⟩⟩

section
variable {M : Type w} [A : (Arithmetic.lang []).Structure M] [Nonempty M]
  (S : Set (Set M)) [Nonempty S]

private theorem realizeEx (x : Nat) (a : Formula) (ρ : Nat → M) (η : Nat → S) :
    (a.ex x).Realize S ρ η ↔ ∃ m, a.Realize S (update ρ x m) η := by
  simp [Formula.ex, Formula.Realize]

private theorem independent (t : Tm) (ρ : Nat → M) (x : Nat) (hx : x ∉ t.varFinset)
    (m : M) : t.realize (update ρ x m) = t.realize ρ := by
  apply FOL.SubProof.termDep
  intro i hi
  exact update_of_ne (show i ≠ x from fun e => hx (e ▸ hi)) _ _

private theorem realizeLe (s t : Tm) (ρ : Nat → M) (η : Nat → S) :
    (TwoSort.le s t).Realize S ρ η ↔ difference false (s.realize ρ) (t.realize ρ) := by
  let z := (s.varFinset ∪ t.varFinset).sup id + 1
  have hz : z ∉ s.varFinset ∪ t.varFinset := by
    intro h
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
  change (Formula.ex z (.equal (Arithmetic.add (.var z) s) t)).Realize S ρ η ↔ _
  rw [realizeEx]
  apply exists_congr
  intro m
  rw [Formula.Realize, independent t ρ z (fun h => hz (Finset.mem_union_right _ h))]
  have e : (Arithmetic.add (.var z) s).realize (update ρ z m) =
      A.funMap Arithmetic.Op.add (fun i => if i.val = 0 then m else s.realize ρ) := by
    rw [Arithmetic.add, FirstOrder.Language.Term.realize]
    congr 1
    funext i
    split
    · simp [FirstOrder.Language.Term.realize]
    · exact independent s ρ z (fun h => hz (Finset.mem_union_left _ h)) m
  rw [e]
  rfl
end

theorem order : RMLogic.Expected.order.{w} := by
  intro M A ne S ns d s t ρ η
  cases d
  · exact realizeLe S s t ρ η
  · exact realizeLe S (Arithmetic.succ s) t ρ η

theorem bounds : RMLogic.Expected.bounds.{w} := by
  intro M A ne S ns d x t a ρ η hx
  have guard (m : M) : (comparison d (.var x) t).Realize S (update ρ x m) η ↔
      difference d m (t.realize ρ) := by
    rw [order, independent t ρ x hx, FirstOrder.Language.Term.realize, update_self]
  constructor
  · simp only [boundedAll, Formula.Realize, guard]
  · simp only [boundedEx, realizeEx, Formula.conj, Formula.Realize, guard, not_imp,
      not_not]

theorem ordered : Expected.ordered.{w} := by
  intro M A ne lin add can succ top hadd hs S ns d s t x a ρ η
  have cut (m n : M) : difference d m n ↔ (if d then m < n else m ≤ n) := by
    cases d
    · simp only [difference, Bool.false_eq_true, ite_false, hadd, le_iff_exists_add']
      exact exists_congr fun _ => eq_comm
    · simp only [difference, ite_true, hs, hadd, ← _root_.Order.succ_le_iff,
        le_iff_exists_add']
      exact exists_congr fun _ => eq_comm
  constructor
  · exact (order S d s t ρ η).trans (cut _ _)
  · intro hx
    simpa only [cut] using bounds S d x t a ρ η hx

end PC2D1.FND05.RMLogic.Order
