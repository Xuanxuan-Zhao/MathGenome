import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CutBound
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OneCut
import Mathlib.Computability.PartrecCode

namespace PC2D1.FND04.CutBound
open OneCut
universe u v

theorem equations : Expected.equations :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem heightStrict (r : Nat) : StrictMono (budget r) :=
  strictMono_nat_of_lt_succ (budget_step r)

theorem rankMono (s : Nat) : Monotone (fun r => budget r s) := by
  apply monotone_nat_of_le_succ
  intro r
  cases s with
  | zero => cases r <;> rfl
  | succ s =>
    rw [equations.2.2 r s]
    exact ((heightStrict r).monotone (by omega)).trans (Nat.le_add_left _ _)

theorem twoCuts : Expected.twoCuts := by
  intro r s t a b c ha hb hc
  have h := (heightStrict r).monotone (show a+b ≤ 2*t by omega)
  exact ⟨h, (heightStrict r).monotone (Nat.add_le_add hc h), Nat.le_add_left _ _⟩

theorem cutK : Expected.cutK.{u,v} := @OneCut.cutK.{u,v}
theorem cutJ : Expected.cutJ.{u,v} := @OneCut.cutJ.{u,v}

open Nat.Partrec Nat.Partrec.Code

-- Compile the next row from a program for the previous row. The step
-- receives the dummy parameter paired with (s, B(r+1,s)).
private def nextRow (addCode c : Code) : Code :=
  let plus := fun x y => Code.comp addCode (.pair x y)
  let t := plus (plus (.comp .right .right) (.comp .left .right)) (.const 2)
  .curry (.prec (.const 1) (plus t (.comp c (plus t (.comp c (plus t t)))))) 0

private def row (addCode : Code) : Nat → Code :=
  Nat.rec Code.succ (fun _ c => nextRow addCode c)

private theorem rowPrim (d : Code) : Primrec (row d) := by
  have h : Primrec (nextRow d) := by
    unfold nextRow
    dsimp only
    apply_rules [Primrec.const, Primrec.id, Code.primrec₂_curry.comp, Code.primrec₂_prec.comp, Code.primrec₂_comp.comp,
      Code.primrec₂_pair.comp]
  exact Primrec.nat_rec₁ _ (h.comp Primrec.snd).to₂

set_option backward.isDefEq.respectTransparency false in
private theorem evalRow (d : Code)
    (hd : ∀ a b, d.eval (Nat.pair a b) = Part.some (a+b)) (r s : Nat) :
    (row d r).eval s = Part.some (budget r s) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    change (nextRow d (row d r)).eval s = _
    induction s with
    | zero => simp [nextRow, budget]
    | succ s hs =>
      rw [equations.2.2 r s]
      simp only [nextRow, eval_curry] at hs ⊢
      rw [eval_prec_succ, hs]
      simp [Code.eval, Seq.seq, hd, ih, two_mul]

theorem recursive : Computable₂ budget := by
  obtain ⟨d, hd⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec Nat.Primrec.add)
  have addOk : ∀ a b, d.eval (Nat.pair a b) = Part.some (a+b) := by
    intro a b
    simp [hd, Nat.unpaired]
  apply _root_.Partrec.of_eq_tot
    (f := fun p : Nat × Nat => (row d p.1).eval p.2)
    (g := fun p : Nat × Nat => budget p.1 p.2)
  · change Partrec₂ (fun m n => (row d m).eval n)
    apply_rules only [Code.eval_part.comp₂, Computable.fst, Computable.snd,
      (rowPrim d).to_comp.comp]
  · simp [evalRow d addOk]

end PC2D1.FND04.CutBound
