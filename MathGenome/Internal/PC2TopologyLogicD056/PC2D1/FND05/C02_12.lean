import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_12
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DPRM
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02
import Mathlib.NumberTheory.SumFourSquares
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C02_12
open PolyCodes Enumeration
open private eval_subst from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PolyCodes

private theorem unary : CERelation (fun x : Fin 1 → ℕ => x 0 ∈ K) := by
  unfold CERelation
  suffices relationCode (fun x : Fin 1 → ℕ => x 0 ∈ K) = K by
    rw [this]
    exact C02_02.ceK
  ext a
  constructor
  · rintro ⟨x,h,rfl⟩
    simpa [List.ofFn_succ,FND04.PairData.tupleT] using h
  · exact fun h => ⟨fun _ => a,h,by simp [List.ofFn_succ,FND04.PairData.tupleT]⟩

theorem fixedPolynomial :
    ∃ (n : ℕ) (q : ZExpr (Fin (n+1))), ∀ a : ℕ,
      a ∈ K ↔ SolN (pack (plugExpr a q)) := by
  obtain ⟨n,p,hp⟩ := DPRM.of_ce unary
  let f : Fin 1 ⊕ Fin n → ZExpr (Fin (n+1)) :=
    Sum.elim (fun _ => .var 0) (fun i => .var i.succ)
  refine ⟨n,PolyCodes.subst f p,fun a => ?_⟩
  rw [show a ∈ K ↔ _ from hp (fun _ => a)]
  change _ ↔ ∃ x : Fin n → ℕ, val (evalN _ (List.ofFn x)) = 0
  apply exists_congr
  intro x
  rw [(evaluation _).2.1, (numeral _ _).2, eval_subst]
  apply iff_of_eq
  congr 2
  funext i
  cases i <;> simp [f,ZExpr.eval]

theorem noNaturalSolver : ¬ Solver SolN := by
  classical
  rintro ⟨d,hd,correct⟩
  obtain ⟨n,q,hq⟩ := fixedPolynomial
  apply C02_02.diagonal.2.1
  refine ⟨fun a => if a ∈ K then 1 else 0,?_,fun a => ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩⟩
  apply (hd.comp (prPlug.to_comp.comp .id (.const (pack q)))).of_eq_tot
  intro a
  rw [id_eq, (numeral a q).1]
  split
  · exact (correct _).1 ((hq a).mp ‹_›)
  · exact (correct _).2 (mt (hq a).mpr ‹_›)

private def blockSum {n} (z : Fin (4*n) → ℤ) (i : Fin n) :=
  z (idx i 0)^2 + z (idx i 1)^2 + z (idx i 2)^2 + z (idx i 3)^2

private theorem realize {n} (x : Fin n → ℕ) :
    ∃ z : Fin (4*n) → ℤ, blockSum z = fun i => (x i : ℤ) := by
  choose a b c d h using fun i => Nat.sum_four_squares (x i)
  let e : Fin n × Fin 4 → Fin (4*n) := fun u => idx u.1 u.2
  have he : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have hv := congrArg Fin.val eq
    change 4*i.val+j.val = 4*k.val+l.val at hv
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  let g : Fin n × Fin 4 → ℤ := fun u => (![a u.1,b u.1,c u.1,d u.1] u.2 : ℕ)
  let z := Function.extend e g (fun _ => 0)
  have hz (i j) : z (idx i j) = g (i,j) := he.extend_apply _ _ (i,j)
  refine ⟨z,?_⟩
  funext i
  simp only [blockSum,hz]
  change (a i : ℤ)^2 + (b i : ℤ)^2 + (c i : ℤ)^2 + (d i : ℤ)^2 = _
  exact_mod_cast h i

theorem fourSquaresReduction {n} (p : ZExpr (Fin n)) :
    SolN (pack p) ↔ SolZ (pack (squaresExpr p)) := by
  change (∃ x : Fin n → ℕ, val (evalN (pack p) (List.ofFn x)) = 0) ↔
    ∃ z : Fin (4*n) → ℤ, val (evalZ (pack (squaresExpr p)) (List.ofFn (reprZ ∘ z))) = 0
  simp only [(evaluation p).2.1,(evaluation (squaresExpr p)).2.2,(substitution p).2]
  change _ ↔ ∃ z : Fin (4*n) → ℤ, p.eval (blockSum z) = 0
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz⟩ := realize x
    exact ⟨z,by rw [hz]; exact hx⟩
  · rintro ⟨z,hz⟩
    refine ⟨fun i => (blockSum z i).toNat,?_⟩
    have h (i) : 0 ≤ blockSum z i := by unfold blockSum; positivity
    simpa only [Int.toNat_of_nonneg (h _)] using hz

theorem noIntegerSolver : ¬ Solver SolZ := by
  rintro ⟨d,hd,h⟩
  apply noNaturalSolver
  refine ⟨fun c => d (squares c),hd.comp prSquares.to_comp,?_⟩
  intro n p
  dsimp only
  rw [(substitution p).1, fourSquaresReduction]
  exact h _

theorem tenth : Spec.tenth := ⟨DPRM.iff_dioph,noNaturalSolver,noIntegerSolver⟩

end PC2D1.FND05.C02_12
