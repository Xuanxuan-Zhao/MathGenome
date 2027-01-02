import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ArithLeafCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SyntaxCodes

namespace PC2D1.FND04.ArithCodes
open Arithmetic SyntaxCodes HilbertSyntax Pack
variable {P : List ℕ}

private theorem substVar (t : Tm P) (f : ℕ → ℕ) :
    t.subst (fun i => .var (f i)) = t.relabel f := by
  induction t with
  | var => rfl
  | func o ts ih =>
    simp only [FirstOrder.Language.Term.subst, FirstOrder.Language.Term.relabel, ih]

theorem distanceWalk (P : List ℕ) (a : Fm P) (g : List ℕ) :
    (walk (fun s i => .var (FOL.Formula.leafCode s i)) (fun _ => 0) a g).toFOL =
      a.toFOL.alphaCode g := by
  induction a generalizing g <;>
    simp only [walk, Formula.toFOL, FOL.Formula.neg, FOL.Formula.alphaCode, substVar, *]

-- Expansion recognizes an implication to bottom as a negation.
-- No translated right operand can itself be bottom.
private theorem expandImp (a b : Fm P) :
    Formula.expand (.imp a.toFOL b.toFOL) =
      .imp (Formula.expand a.toFOL) (Formula.expand b.toFOL) := by
  cases b <;> rfl

private theorem expandTranslation (a : Fm P) : Formula.expand a.toFOL = a := by
  induction a with
  | imp a b h k => rw [Formula.toFOL, expandImp, h, k]
  | _ => simp only [Formula.toFOL, FOL.Formula.neg, Formula.expand, *]

theorem toFOLInjective (P : List ℕ) : Function.Injective (Formula.toFOL (L := lang P)) :=
  Function.LeftInverse.injective (g := Formula.expand) expandTranslation

theorem distanceTest (P : List ℕ) (a b : Fm P) : a.Alpha b ↔
    form (walk (fun g i => .var (FOL.Formula.leafCode g i)) (fun _ => 0) a []) =
    form (walk (fun g i => .var (FOL.Formula.leafCode g i)) (fun _ => 0) b []) := by
  rw [form_injective.eq_iff, ← (toFOLInjective P).eq_iff, distanceWalk, distanceWalk]
  rfl

theorem distancePR : Primrec₂ FOL.Formula.leafCode := by
  unfold Primrec₂ FOL.Formula.leafCode
  exact Primrec.ite (memPR.comp .snd .fst)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
      (Primrec.list_idxOf.comp .snd .fst)) (.const 1))
    (Primrec.nat_mul.comp (.const 2) .snd)

theorem envPR (P : List ℕ) : Primrec₂ (fun (u : ((ℕ × ℕ) × ℕ) × List ℕ) i =>
    term (env u.1.1.1 (parse P u.1.1.2).1 u.1.2 u.2 i)) := by
  unfold Primrec₂
  simp only [env, FOL.single, Function.update_apply, apply_ite term, term]
  let X := (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ
  have g : Primrec (fun u : X => u.1.2) := Primrec.snd.comp .fst
  have xm : Primrec (fun u : X => u.1.1) := Primrec.fst.comp .fst
  have q := Primrec.fst.comp xm
  exact Primrec.ite (memPR.comp .snd g)
    (packPR.comp (.const 0) (Primrec.nat_add.comp (Primrec.snd.comp xm)
      (Primrec.nat_sub.comp (Primrec.list_length.comp g)
        (Primrec.nat_add.comp (Primrec.list_idxOf.comp .snd g) (.const 1)))))
    (Primrec.ite (Primrec.eq.comp .snd (Primrec.fst.comp q))
      ((Primrec.fst.comp (codePR P)).comp (Primrec.snd.comp q))
      (packPR.comp (.const 0) .snd))

end PC2D1.FND04.ArithCodes
