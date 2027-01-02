import Mathlib.ModelTheory.Encoding
import Mathlib.Tactic.DeriveCountable
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMRecords
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogic

namespace PC2D1.FND05.RMRecords
open PC2D1.FND04 TwoSort RM
open Arithmetic (zero succ add mul)

private theorem conjD {a b : Formula} (ha : Delta0 a) (hb : Delta0 b) :
    Delta0 (.conj a b) := .neg (.imp ha (.neg hb))

private theorem avoid {i : Nat} {s : Finset Nat} (hi : i ∈ s) : i < fresh s :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)

theorem divisionD (a b c d : Tm) : Delta0 (division a b c d) :=
  conjD (.equal _ _) (conjD (.cmp true _ _) (conjD (.cmp false _ _) (.cmp false _ _)))

theorem residueD (a b c : Tm) : Delta0 (residue a b c) :=
  .ex false _ _ (fun h => (lt_irrefl _) (avoid (Finset.mem_union_left _
    (Finset.mem_union_left _ h)))) (divisionD ..)

theorem readD (a b c d : Tm) : Delta0 (read a b c d) := residueD ..

theorem dividesD (a b : Tm) : Delta0 (divides a b) :=
  .ex false _ _ (fun h => (lt_irrefl _) (avoid (Finset.mem_union_right _ h))) (.equal _ _)

theorem coprimeD (a b : Tm) : Delta0 (coprime a b) :=
  .all false _ _ (fun h => (lt_irrefl _) (avoid (Finset.mem_union_right _ h)))
    (.imp (conjD (dividesD ..) (dividesD ..)) (.equal _ _))

theorem invertibleD (a b : Tm) : Delta0 (invertible a b) :=
  .ex true _ _ (fun h => (lt_irrefl _) (avoid (Finset.mem_union_right _ h))) (residueD ..)

theorem multipleD (a b : Tm) : Delta0 (multiple a b) :=
  .all true _ _ (fun h => (lt_irrefl _) (avoid (Finset.mem_union_right _ h))) (dividesD ..)

theorem agreesD (a b c d e : Tm) : Delta0 (agrees a b c d e) := by
  let s := a.varFinset ∪ b.varFinset ∪ c.varFinset ∪ d.varFinset ∪ e.varFinset
  have ha : fresh s ∉ a.varFinset := by
    intro h
    exact (lt_irrefl (fresh s)) (avoid (by simp only [s, Finset.mem_union]; tauto))
  have hb : fresh s + 1 ∉ b.varFinset := by
    intro h
    exact Nat.not_succ_lt_self (show fresh s + 1 < fresh s from avoid (by simp only [s, Finset.mem_union]; tauto))
  exact .all true _ _ ha (.all false _ _ hb (.imp (readD ..) (readD ..)))

theorem unpairD (a b c : Tm) : Delta0 (unpair a b c) := by
  have h : fresh a.varFinset ∉ a.varFinset := fun e => lt_irrefl _ (avoid e)
  have k : fresh a.varFinset + 1 ∉ a.varFinset := fun e => Nat.not_succ_lt_self (avoid e)
  have r : Delta0 (inPairRange a) := .ex false _ _ h (.ex false _ _ k (.equal _ _))
  exact .imp (.neg (.equal _ _)) (conjD (.neg r) (conjD (.equal _ _) (.equal _ _)))

theorem suitableD : Delta0 suitable := conjD (.cmp true _ _) (multipleD ..)

theorem simultaneousD : Delta0 simultaneous := by
  have f : Delta0 fitted :=
    .all true 8 (v 5) (by decide) (conjD
      (.imp (.cmp true _ _) (.all false 9 (v 1) (by decide) (.imp (readD ..) (readD ..))))
      (.imp (.equal _ _) (readD ..)))
  exact conjD f (conjD (.cmp true _ _) (conjD
    (.all true 8 (v 5) (by decide) (dividesD ..))
    (.all false 8 (v 0) (by decide) (.imp (.cmp false _ _) (invertibleD ..)))))

theorem tests : Expected.tests :=
  ⟨unpairD, divisionD, readD, agreesD, fun a b => ⟨coprimeD a b, invertibleD a b, multipleD a b⟩,
    suitableD, simultaneousD, ⟨[4], _, suitableD, rfl⟩, ⟨[6,7], _, simultaneousD, rfl⟩⟩


open HilbertSyntax (Pattern)
local notation "D" => Derives RCA0
local notation "X" => v 0
local notation "Y" => v 1
local notation "Z" => v 2
local infix:65 " ⊕ₜ " => Arithmetic.add
local infix:70 " ⊗ₜ " => Arithmetic.mul
local infix:50 " ≐ " => Formula.equal
local infixr:40 " ⟹ " => Formula.imp

variable {p a b : Formula}

theorem mp (h : D (a ⟹ b)) (k : D a) : D b := ⟨.mp h.some k.some⟩

theorem liftD (p : Formula) (h : D a) : D (p ⟹ a) :=
  mp (a := a) ⟨.taut (n := 2) (.imp (.letter 0) (.imp (.letter 1) (.letter 0)))
    ![a,p] (by intro u; simp only [Pattern.eval]; cases u 0 <;> simp)⟩ h

theorem assumeD (p : Formula) : D (p ⟹ p) :=
  ⟨.taut (n := 1) (.imp (.letter 0) (.letter 0)) (fun _ => p)
    (by intro u; simp only [Pattern.eval]; cases u 0 <;> simp)⟩

theorem applyD (h : D (p ⟹ a ⟹ b)) (k : D (p ⟹ a)) : D (p ⟹ b) := by
  refine mp (mp ?_ h) k
  exact ⟨.taut (n := 3)
    (.imp (.imp (.letter 0) (.imp (.letter 1) (.letter 2)))
      (.imp (.imp (.letter 0) (.letter 1)) (.imp (.letter 0) (.letter 2))))
    ![p,a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> cases u 2 <;> decide)⟩

theorem bothD (h : D a) (k : D b) : D (.conj a b) := by
  refine mp (mp ?_ h) k
  exact ⟨.taut (n := 2) (.imp (.letter 0) (.imp (.letter 1)
    (.neg (.imp (.letter 0) (.neg (.letter 1))))))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem inductD (i : Nat) (h : Sigma1 a) (base : D (a.inst i zero))
    (step : D (a ⟹ a.inst i (succ (v i)))) : D (.all i a) := by
  have mem : inductionInstance i a ∈ RCA0 := Or.inl (Or.inr ⟨i,a,h,rfl⟩)
  exact mp (RMLogic.specializeClosure ⟨.premise _ mem⟩)
    (bothD base ⟨.gen i step.some⟩)

open FirstOrder.Language (Term)
private theorem subZero (σ : Nat → Tm) : (zero : Tm).subst σ = zero := by
  simp only [zero, Term.subst]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem subAdd (x y : Tm) (σ : Nat → Tm) :
    (add x y).subst σ = add (x.subst σ) (y.subst σ) := by
  simp only [add, Term.subst]
  congr 1
  funext i
  split <;> rfl

private theorem subMul (x y : Tm) (σ : Nat → Tm) :
    (mul x y).subst σ = mul (x.subst σ) (y.subst σ) := by
  simp only [mul, Term.subst]
  congr 1
  funext i
  split <;> rfl

private theorem subSucc (x : Tm) (σ : Nat → Tm) :
    (succ x).subst σ = succ (x.subst σ) := rfl

private def env (x y z : Tm) : Nat → Tm
  | 0 => x
  | 1 => y
  | _ => z

private theorem subV (σ : Nat → Tm) (i : Nat) : (v i).subst σ = σ i := rfl

theorem addZero (x : Tm) : D (add x zero ≐ x) := by
  have h : D (add X zero ≐ X) := by
    apply RMLogic.specializeClosure
    exact ⟨.premise _ (Or.inl (Or.inl (Or.inl (by
      change _ ∈ List.map _ (Arithmetic.qBodies [])
      simp only [Arithmetic.qBodies, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
  simpa only [Formula.subst, subAdd, subV, subZero, env] using
    RMLogic.parameters (env x x x) id h

theorem injSucc (x y : Tm) : D (succ x ≐ succ y ⟹ x ≐ y) := by
  have h : D (succ X ≐ succ Y ⟹ X ≐ Y) := by
    apply RMLogic.specializeClosure
    exact ⟨.premise _ (Or.inl (Or.inl (Or.inl (by
      change _ ∈ List.map _ (Arithmetic.qBodies [])
      simp only [Arithmetic.qBodies, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inl rfl)))))⟩
  simpa only [Formula.subst, subAdd, subV, subZero, subMul, subSucc, env] using
    RMLogic.parameters (env x y x) id h


theorem addSucc (x y : Tm) : D (add x (succ y) ≐ succ (add x y)) := by
  have h : D (add X (succ Y) ≐ succ (add X Y)) := by
    apply RMLogic.specializeClosure
    exact ⟨.premise _ (Or.inl (Or.inl (Or.inl (by
      change _ ∈ List.map _ (Arithmetic.qBodies [])
      simp only [Arithmetic.qBodies, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩
  simpa only [Formula.subst, subAdd, subV, subZero, subMul, subSucc, env] using
    RMLogic.parameters (env x y x) id h


theorem mulZero (x : Tm) : D (mul x zero ≐ zero) := by
  have h : D (mul X zero ≐ zero) := by
    apply RMLogic.specializeClosure
    exact ⟨.premise _ (Or.inl (Or.inl (Or.inl (by
      change _ ∈ List.map _ (Arithmetic.qBodies [])
      simp only [Arithmetic.qBodies, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩
  simpa only [Formula.subst, subAdd, subV, subZero, subMul, subSucc, env] using
    RMLogic.parameters (env x x x) id h


theorem mulSucc (x y : Tm) : D (mul x (succ y) ≐ add (mul x y) x) := by
  have h : D (mul X (succ Y) ≐ add (mul X Y) X) := by
    apply RMLogic.specializeClosure
    exact ⟨.premise _ (Or.inl (Or.inl (Or.inl (by
      change _ ∈ List.map _ (Arithmetic.qBodies [])
      simp only [Arithmetic.qBodies, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))⟩
  simpa only [Formula.subst, subAdd, subV, subZero, subMul, subSucc, env] using
    RMLogic.parameters (env x y x) id h


theorem reverseEq (x y z : Tm) : D (x ≐ y ⟹ x ≐ x ⟹ y ≐ x) := by
  have h : D (X ≐ Y ⟹ X ≐ X ⟹ Y ≐ X) :=
    ⟨.replace 3 (v 3 ≐ X) X Y _ _ (by rfl) (by rfl)⟩
  simpa only [Formula.subst, subV, subAdd, subMul, subSucc, env] using
    RMLogic.parameters (env x y z) id h

theorem chainEq (x y z : Tm) : D (x ≐ y ⟹ z ≐ x ⟹ z ≐ y) := by
  have h : D (X ≐ Y ⟹ Z ≐ X ⟹ Z ≐ Y) :=
    ⟨.replace 3 (Z ≐ v 3) X Y _ _ (by rfl) (by rfl)⟩
  simpa only [Formula.subst, subV, subAdd, subMul, subSucc, env] using
    RMLogic.parameters (env x y z) id h

theorem succCong (x y z : Tm) : D (x ≐ y ⟹ succ x ≐ succ (x) ⟹ succ x ≐ succ (y)) := by
  have h : D (X ≐ Y ⟹ succ X ≐ succ (X) ⟹ succ X ≐ succ (Y)) :=
    ⟨.replace 3 (succ X ≐ succ (v 3)) X Y _ _ (by rfl) (by rfl)⟩
  simpa only [Formula.subst, subV, subAdd, subMul, subSucc, env] using
    RMLogic.parameters (env x y z) id h

theorem addLeft (x y z : Tm) : D (x ≐ y ⟹ add x z ≐ add (x) z ⟹ add x z ≐ add (y) z) := by
  have h : D (X ≐ Y ⟹ add X Z ≐ add (X) Z ⟹ add X Z ≐ add (Y) Z) :=
    ⟨.replace 3 (add X Z ≐ add (v 3) Z) X Y _ _ (by simp only [Formula.inst, Formula.subst, subAdd, subV]; rfl) (by simp only [Formula.inst, Formula.subst, subAdd, subV]; rfl)⟩
  simpa only [Formula.subst, subV, subAdd, subMul, subSucc, env] using
    RMLogic.parameters (env x y z) id h

theorem addRight (x y z : Tm) : D (x ≐ y ⟹ add z x ≐ add z (x) ⟹ add z x ≐ add z (y)) := by
  have h : D (X ≐ Y ⟹ add Z X ≐ add Z (X) ⟹ add Z X ≐ add Z (Y)) :=
    ⟨.replace 3 (add Z X ≐ add Z (v 3)) X Y _ _ (by simp only [Formula.inst, Formula.subst, subAdd, subV]; rfl) (by simp only [Formula.inst, Formula.subst, subAdd, subV]; rfl)⟩
  simpa only [Formula.subst, subV, subAdd, subMul, subSucc, env] using
    RMLogic.parameters (env x y z) id h

theorem mulLeft (x y z : Tm) : D (x ≐ y ⟹ mul x z ≐ mul (x) z ⟹ mul x z ≐ mul (y) z) := by
  have h : D (X ≐ Y ⟹ mul X Z ≐ mul (X) Z ⟹ mul X Z ≐ mul (Y) Z) :=
    ⟨.replace 3 (mul X Z ≐ mul (v 3) Z) X Y _ _ (by simp only [Formula.inst, Formula.subst, subMul, subV]; rfl) (by simp only [Formula.inst, Formula.subst, subMul, subV]; rfl)⟩
  simpa only [Formula.subst, subV, subAdd, subMul, subSucc, env] using
    RMLogic.parameters (env x y z) id h

theorem mulRight (x y z : Tm) : D (x ≐ y ⟹ mul z x ≐ mul z (x) ⟹ mul z x ≐ mul z (y)) := by
  have h : D (X ≐ Y ⟹ mul Z X ≐ mul Z (X) ⟹ mul Z X ≐ mul Z (Y)) :=
    ⟨.replace 3 (mul Z X ≐ mul Z (v 3)) X Y _ _ (by simp only [Formula.inst, Formula.subst, subMul, subV]; rfl) (by simp only [Formula.inst, Formula.subst, subMul, subV]; rfl)⟩
  simpa only [Formula.subst, subV, subAdd, subMul, subSucc, env] using
    RMLogic.parameters (env x y z) id h

def EqD (p : Formula) (x y : Tm) := D (p ⟹ x ≐ y)
variable {x y z : Tm}

theorem liftEq (h : D (x ≐ y)) : EqD p x y := liftD p h

theorem EqD.refl (x : Tm) : EqD p x x := liftEq ⟨.refl x⟩

theorem EqD.symm (h : EqD p x y) : EqD p y x :=
  applyD (applyD (liftD p (reverseEq x y x)) h) (EqD.refl x)

theorem EqD.trans (h : EqD p x y) (k : EqD p y z) : EqD p x z :=
  applyD (applyD (liftD p (chainEq y z x)) k) h

instance : Trans (EqD p) (EqD p) (EqD p) := ⟨EqD.trans⟩

theorem EqD.s (h : EqD p x y) : EqD p (succ x) (succ y) :=
  applyD (applyD (liftD p (succCong x y x)) h) (EqD.refl _)

theorem EqD.al (h : EqD p x y) (z : Tm) : EqD p (add x z) (add y z) :=
  applyD (applyD (liftD p (addLeft x y z)) h) (EqD.refl _)

theorem EqD.ar (h : EqD p x y) (z : Tm) : EqD p (add z x) (add z y) :=
  applyD (applyD (liftD p (addRight x y z)) h) (EqD.refl _)

theorem EqD.ml (h : EqD p x y) (z : Tm) : EqD p (mul x z) (mul y z) :=
  applyD (applyD (liftD p (mulLeft x y z)) h) (EqD.refl _)

theorem EqD.mr (h : EqD p x y) (z : Tm) : EqD p (mul z x) (mul z y) :=
  applyD (applyD (liftD p (mulRight x y z)) h) (EqD.refl _)

theorem inductOpen (a : Formula) (ha : Delta0 a)
    (base : D (a.inst 2 zero)) (step : D (a ⟹ a.inst 2 (succ Z)))
    (same : a.inst 2 Z = a) : D a := by
  apply RMLogic.instantiate 2 Z (inductD 2 ⟨[],a,ha,rfl⟩ base step)
  change (a.inst 2 Z).Alpha a
  rw [same]
  rfl

theorem discharge (h : EqD (zero ≐ zero) x y) : D (x ≐ y) :=
  mp h ⟨.refl _⟩

private theorem atTwo (t : Tm) : FOL.single 2 t 2 = t := rfl
private theorem atOne (t : Tm) : FOL.single 2 t 1 = Y := rfl
private theorem atZero (t : Tm) : FOL.single 2 t 0 = X := rfl

theorem zeroAdd (z : Tm) : D (add zero z ≐ z) := by
  have h : D (add zero Z ≐ Z) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subAdd, subV, subZero, atTwo]
    · exact addZero _
    · exact (liftEq (addSucc zero Z)).trans (EqD.s (assumeD _))
  simpa only [Formula.subst, subAdd, subV, subZero, env] using RMLogic.parameters (env z z z) id h

theorem succAdd (x z : Tm) : D ((add (succ x) z) ≐ (succ (add x z))) := by
  have h : D ((add (succ X) Z) ≐ (succ (add X Z))) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subAdd, subSucc, subV, atZero, atTwo]
    · exact discharge ((liftEq (addZero _)).trans (liftEq (addZero X)).s.symm)
    · have ih : EqD ((add (succ X) Z) ≐ (succ (add X Z))) (add (succ X) Z) (succ (add X Z)) := assumeD _
      exact (liftEq (addSucc _ _)).trans (ih.s.trans (liftEq (addSucc X Z)).s.symm)
  simpa only [Formula.subst, subAdd, subSucc, subV, env] using RMLogic.parameters (env x z z) id h

theorem addComm (x z : Tm) : D ((add x z) ≐ (add z x)) := by
  have h : D ((add X Z) ≐ (add Z X)) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subAdd, subV, atZero, atTwo]
    · exact discharge ((liftEq (addZero _)).trans (liftEq (zeroAdd _)).symm)
    · have ih : EqD ((add X Z) ≐ (add Z X)) (add X Z) (add Z X) := assumeD _
      exact (liftEq (addSucc _ _)).trans (ih.s.trans (liftEq (succAdd Z X)).symm)
  simpa only [Formula.subst, subAdd, subV, env] using RMLogic.parameters (env x z z) id h

theorem addAssoc (x y z : Tm) : D ((add (add x y) z) ≐ (add x (add y z))) := by
  have h : D ((add (add X Y) Z) ≐ (add X (add Y Z))) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subAdd, subV, atZero, atOne, atTwo]
    · exact discharge ((liftEq (addZero _)).trans ((liftEq (addZero Y)).ar X).symm)
    · have ih : EqD ((add (add X Y) Z) ≐ (add X (add Y Z))) (add (add X Y) Z) (add X (add Y Z)) := assumeD _
      exact (liftEq (addSucc _ _)).trans (ih.s.trans
        ((liftEq (addSucc X (add Y Z))).symm.trans ((liftEq (addSucc Y Z)).ar X).symm))
  simpa only [Formula.subst, subAdd, subV, env] using RMLogic.parameters (env x y z) id h

theorem zeroMul (z : Tm) : D ((mul zero z) ≐ (zero)) := by
  have h : D ((mul zero Z) ≐ (zero)) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subMul, subZero, subV, atTwo]
    · exact discharge (liftEq (mulZero _))
    · have ih : EqD ((mul zero Z) ≐ (zero)) (mul zero Z) (zero) := assumeD _
      exact (liftEq (mulSucc _ _)).trans ((liftEq (addZero _)).trans ih)
  simpa only [Formula.subst, subMul, subZero, subV, env] using RMLogic.parameters (env z z z) id h

theorem succMul (x z : Tm) : D ((mul (succ x) z) ≐ (add (mul x z) z)) := by
  have h : D ((mul (succ X) Z) ≐ (add (mul X Z) Z)) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subAdd, subMul, subSucc, subV, atZero, atTwo]
    · exact discharge ((liftEq (mulZero _)).trans
        ((liftEq (mulZero X)).symm.trans (liftEq (addZero _)).symm))
    · have ih : EqD ((mul (succ X) Z) ≐ (add (mul X Z) Z)) (mul (succ X) Z) (add (mul X Z) Z) := assumeD _
      exact (liftEq (mulSucc _ _)).trans ((ih.al _).trans
        ((liftEq (addSucc _ X)).trans
          (((liftEq (addAssoc _ Z X)).trans
            (((liftEq (addComm Z X)).ar _).trans (liftEq (addAssoc _ X Z)).symm)).s.trans
          (((liftEq (mulSucc X Z)).al Z).s.symm.trans (liftEq (addSucc _ Z)).symm))))
  simpa only [Formula.subst, subAdd, subMul, subSucc, subV, env] using RMLogic.parameters (env x z z) id h

theorem mulComm (x z : Tm) : D ((mul x z) ≐ (mul z x)) := by
  have h : D ((mul X Z) ≐ (mul Z X)) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subMul, subV, atZero, atTwo]
    · exact discharge ((liftEq (mulZero _)).trans (liftEq (zeroMul _)).symm)
    · have ih : EqD ((mul X Z) ≐ (mul Z X)) (mul X Z) (mul Z X) := assumeD _
      exact (liftEq (mulSucc _ _)).trans ((ih.al _).trans (liftEq (succMul _ _)).symm)
  simpa only [Formula.subst, subMul, subV, env] using RMLogic.parameters (env x z z) id h

theorem mulAdd (x y z : Tm) : D ((mul x (add y z)) ≐ (add (mul x y) (mul x z))) := by
  have h : D ((mul X (add Y Z)) ≐ (add (mul X Y) (mul X Z))) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subAdd, subMul, subV, atZero, atOne, atTwo]
    · exact discharge (((liftEq (addZero Y)).mr X).trans
        ((liftEq (addZero _)).symm.trans ((liftEq (mulZero X)).ar _).symm))
    · have ih : EqD ((mul X (add Y Z)) ≐ (add (mul X Y) (mul X Z))) (mul X (add Y Z)) (add (mul X Y) (mul X Z)) := assumeD _
      exact ((liftEq (addSucc Y Z)).mr X).trans
        ((liftEq (mulSucc _ _)).trans ((ih.al X).trans
          ((liftEq (addAssoc _ _ _)).trans ((liftEq (mulSucc X Z)).ar _).symm)))
  simpa only [Formula.subst, subAdd, subMul, subV, env] using RMLogic.parameters (env x y z) id h

theorem mulAssoc (x y z : Tm) : D ((mul (mul x y) z) ≐ (mul x (mul y z))) := by
  have h : D ((mul (mul X Y) Z) ≐ (mul X (mul Y Z))) := by
    apply inductOpen _ (.equal _ _) <;>
      simp only [Formula.inst, Formula.subst, subMul, subV, atZero, atOne, atTwo]
    · exact discharge ((liftEq (mulZero _)).trans
        ((liftEq (mulZero X)).symm.trans ((liftEq (mulZero Y)).mr X).symm))
    · have ih : EqD ((mul (mul X Y) Z) ≐ (mul X (mul Y Z))) (mul (mul X Y) Z) (mul X (mul Y Z)) := assumeD _
      exact (liftEq (mulSucc _ _)).trans ((ih.al _).trans
        ((liftEq (mulAdd _ _ _)).symm.trans ((liftEq (mulSucc Y Z)).mr X).symm))
  simpa only [Formula.subst, subMul, subV, env] using RMLogic.parameters (env x y z) id h

theorem mulOne (x : Tm) : D (mul x one ≐ x) :=
  discharge ((liftEq (mulSucc x zero)).trans
    (((liftEq (mulZero x)).al x).trans (liftEq (zeroAdd x))))

theorem addOne (x : Tm) : D (add x one ≐ succ x) :=
  discharge ((liftEq (addSucc x zero)).trans (liftEq (addZero x)).s)


theorem composeD (h : D (b ⟹ a)) (k : D (p ⟹ b)) : D (p ⟹ a) :=
  applyD (liftD p h) k

theorem flipD (h : D (a ⟹ b ⟹ p)) : D (b ⟹ a ⟹ p) := by
  refine mp ?_ h
  exact ⟨.taut (n := 3)
    (.imp (.imp (.letter 0) (.imp (.letter 1) (.letter 2)))
      (.imp (.letter 1) (.imp (.letter 0) (.letter 2))))
    ![a,b,p] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> cases u 2 <;> decide)⟩

theorem addCancel (x y z : Tm) : D (add x z ≐ add y z ⟹ x ≐ y) := by
  have h : D (add X Z ≐ add Y Z ⟹ X ≐ Y) := by
    apply inductOpen _ (.imp (.equal _ _) (.equal _ _)) <;>
      simp only [Formula.inst, Formula.subst, subAdd, subV, atZero, atOne, atTwo]
    · have e : EqD (add X zero ≐ add Y zero) (add X zero) (add Y zero) := assumeD _
      exact (liftEq (addZero X)).symm.trans (e.trans (liftEq (addZero Y)))
    · let p := add X (succ Z) ≐ add Y (succ Z)
      have e : EqD p (add X (succ Z)) (add Y (succ Z)) := assumeD _
      have k : EqD p (add X Z) (add Y Z) :=
        composeD (injSucc _ _) ((liftEq (addSucc X Z)).symm.trans
          (e.trans (liftEq (addSucc Y Z))))
      exact flipD (composeD (flipD (assumeD (add X Z ≐ add Y Z ⟹ X ≐ Y))) k)
  simpa only [Formula.subst, subAdd, subV, env] using RMLogic.parameters (env x y z) id h

theorem semiring : Expected.semiring :=
  ⟨addAssoc .., addComm .., addCancel .., mulAssoc .., mulComm .., mulAdd .., mulOne _, addOne _⟩


open RMLogic.Derivation FOL.SubProof
open private idleTerm alphaDerives from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private relCons from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

theorem contraposeD (h : D (a ⟹ b)) : D (b.neg ⟹ a.neg) := by
  refine mp ?_ h
  exact ⟨.taut (n := 2) (.imp (.imp (.letter 0) (.letter 1))
    (.imp (.neg (.letter 1)) (.neg (.letter 0))))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem uncontraD (h : D (a.neg ⟹ b.neg)) : D (b ⟹ a) := by
  refine mp ?_ h
  exact ⟨.taut (n := 2) (.imp (.imp (.neg (.letter 0)) (.neg (.letter 1)))
    (.imp (.letter 1) (.letter 0)))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem existsIntroD (i : Nat) (t : Tm) (a : Formula) :
    D (a.inst i t ⟹ .ex i a) := by
  have h : D (Formula.all i a.neg ⟹ (a.inst i t).neg) := ⟨.inst i a.neg t _ rfl⟩
  exact mp (a := Formula.all i a.neg ⟹ (a.inst i t).neg)
    ⟨.taut (n := 2) (.imp (.imp (.letter 0) (.neg (.letter 1)))
      (.imp (.letter 1) (.neg (.letter 0))))
      ![Formula.all i a.neg,a.inst i t]
      (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩ h

theorem existsElimD (i : Nat) (hi : i ∉ b.fv) (h : D (a ⟹ b)) :
    D (Formula.ex i a ⟹ b) := by
  have k : D (b.neg ⟹ .all i a.neg) :=
    ⟨.mp (.dist i b.neg a.neg hi) (.gen i (contraposeD h).some)⟩
  exact mp (a := b.neg ⟹ .all i a.neg)
    ⟨.taut (n := 2) (.imp (.imp (.neg (.letter 0)) (.letter 1))
      (.imp (.neg (.letter 1)) (.letter 0)))
      ![b,Formula.all i a.neg]
      (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩ k

theorem leIntro (x y t : Tm) : D (add t x ≐ y ⟹ le x y) := by
  let i := fresh (x.varFinset ∪ y.varFinset)
  have hx : i ∉ x.varFinset := fun h => lt_irrefl i (avoid (Finset.mem_union_left _ h))
  have hy : i ∉ y.varFinset := fun h => lt_irrefl i (avoid (Finset.mem_union_right _ h))
  have h := existsIntroD i t (add (v i) x ≐ y)
  rw [Formula.inst, Formula.subst, subAdd, subV, idleTerm x i t hx, idleTerm y i t hy,
      FOL.single, Function.update_self] at h
  exact h

private theorem relAdd (x y : Tm) (f : Nat → Nat) :
    (add x y).relabel f = add (x.relabel f) (y.relabel f) := by
  simp only [add, Term.relabel]
  congr 1
  funext i
  split <;> rfl

theorem leElim (x y : Tm) (h : ∀ t : Tm, D (add t x ≐ y ⟹ b)) :
    D (le x y ⟹ b) := by
  let i := fresh (x.varFinset ∪ y.varFinset)
  let j := fresh (x.varFinset ∪ y.varFinset ∪ b.fv)
  have hi : i ∉ x.varFinset ∪ y.varFinset := fun e => lt_irrefl i (avoid e)
  have hj : j ∉ x.varFinset ∪ y.varFinset ∪ b.fv := fun e => lt_irrefl j (avoid e)
  simp only [Finset.mem_union, not_or] at hi hj
  refine alphaDerives (existsElimD j hj.2 (h (v j))) ?_
  change Formula.Alpha _ (Formula.ex i (add (v i) x ≐ y) ⟹ b)
  simp only [Formula.Alpha, Formula.ex, Formula.alphaCode, relAdd,
    relCons x [] i hi.1, relCons y [] i hi.2, relCons x [] j hj.1.1, relCons y [] j hj.1.2]
  simp [v, FOL.Formula.leafCode]

theorem zeroLe (x : Tm) : D (le zero x) := mp (leIntro _ _ x) (addZero x)
theorem leRefl (x : Tm) : D (le x x) := mp (leIntro _ _ zero) (zeroAdd x)


theorem leftD (a b : Formula) : D (Formula.conj a b ⟹ a) :=
  ⟨.taut (n := 2) (.imp (.neg (.imp (.letter 0) (.neg (.letter 1)))) (.letter 0))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem rightD (a b : Formula) : D (Formula.conj a b ⟹ b) :=
  ⟨.taut (n := 2) (.imp (.neg (.imp (.letter 0) (.neg (.letter 1)))) (.letter 1))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem curryD (h : D (Formula.conj a b ⟹ p)) : D (a ⟹ b ⟹ p) := by
  refine mp ?_ h
  exact ⟨.taut (n := 3)
    (.imp (.imp (.neg (.imp (.letter 0) (.neg (.letter 1)))) (.letter 2))
      (.imp (.letter 0) (.imp (.letter 1) (.letter 2))))
    ![a,b,p] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> cases u 2 <;> decide)⟩

theorem leTrans (x y z : Tm) : D (le x y ⟹ le y z ⟹ le x z) := by
  apply leElim
  intro t
  apply flipD
  apply leElim
  intro u
  apply curryD
  let c := Formula.conj (add u y ≐ z) (add t x ≐ y)
  have e : EqD c (add u y) z := leftD ..
  have f : EqD c (add t x) y := rightD ..
  exact composeD (leIntro x z (add u t)) ((liftEq (addAssoc u t x)).trans ((f.ar u).trans e))

theorem leAdd (x y z : Tm) : D (le x y ⟹ le (add x z) (add y z)) := by
  apply leElim
  intro t
  have e : EqD (add t x ≐ y) (add t x) y := assumeD _
  exact composeD (leIntro _ _ t) ((liftEq (addAssoc _ _ _)).symm.trans (e.al z))

theorem leCancel (x y z : Tm) : D (le (add x z) (add y z) ⟹ le x y) := by
  apply leElim
  intro t
  have e : EqD (add t (add x z) ≐ add y z) (add t (add x z)) (add y z) := assumeD _
  exact composeD (leIntro _ _ t) (composeD (addCancel _ _ z) ((liftEq (addAssoc _ _ _)).trans e))

theorem addMul (x y z : Tm) : D (mul (add x y) z ≐ add (mul x z) (mul y z)) :=
  discharge ((liftEq (mulComm _ _)).trans ((liftEq (mulAdd _ _ _)).trans
    (((liftEq (mulComm z x)).al _).trans ((liftEq (mulComm z y)).ar _))))

theorem leMul (x y z : Tm) : D (le x y ⟹ le (mul x z) (mul y z)) := by
  apply leElim
  intro t
  have e : EqD (add t x ≐ y) (add t x) y := assumeD _
  exact composeD (leIntro _ _ (mul t z)) ((liftEq (addMul _ _ _)).symm.trans (e.ml z))

theorem neSucc (x : Tm) : D (succ x ≐ zero).neg := by
  have h : D (succ X ≐ zero).neg := by
    apply RMLogic.specializeClosure
    exact ⟨.premise _ (Or.inl (Or.inl (Or.inl (List.mem_cons_self ..))))⟩
  simpa only [Formula.subst, subV, subSucc, subZero, env] using RMLogic.parameters (env x x x) id h

theorem explodeD (h : D a.neg) : D (a ⟹ b) := by
  refine mp ?_ h
  exact ⟨.taut (n := 2) (.imp (.neg (.letter 0)) (.imp (.letter 0) (.letter 1)))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem casesD (h : D (a ⟹ b)) (k : D (a.neg ⟹ b)) : D b := by
  refine mp (mp ?_ h) k
  exact ⟨.taut (n := 2) (.imp (.imp (.letter 0) (.letter 1))
    (.imp (.imp (.neg (.letter 0)) (.letter 1)) (.letter 1)))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩


theorem sumZero (x z : Tm) : D (add x z ≐ zero ⟹ z ≐ zero) := by
  have h : D (add X Z ≐ zero ⟹ Z ≐ zero) := by
    apply inductOpen _ (.imp (.equal _ _) (.equal _ _)) <;>
      simp only [Formula.inst, Formula.subst, subAdd, subZero, subV, atZero, atTwo]
    · exact liftD _ ⟨.refl _⟩
    · apply liftD
      have e : EqD (add X (succ Z) ≐ zero) (add X (succ Z)) zero := assumeD _
      exact composeD (explodeD (neSucc _)) ((liftEq (addSucc X Z)).symm.trans e)
  simpa only [Formula.subst, subAdd, subZero, subV, env] using RMLogic.parameters (env x x z) id h

theorem leAntisymm (x y : Tm) : D (le x y ⟹ le y x ⟹ x ≐ y) := by
  apply leElim
  intro t
  apply flipD
  apply leElim
  intro u
  apply curryD
  let c := Formula.conj (add u y ≐ x) (add t x ≐ y)
  have e : EqD c (add u y) x := leftD ..
  have f : EqD c (add t x) y := rightD ..
  have k : EqD c (add (add u t) x) (add zero x) :=
    (liftEq (addAssoc u t x)).trans ((f.ar u).trans (e.trans (liftEq (zeroAdd x)).symm))
  have ht : EqD c t zero := composeD (sumZero u t) (composeD (addCancel _ _ _) k)
  exact (liftEq (zeroAdd x)).symm.trans ((ht.symm.al x).trans f)

theorem numCases (x : Tm) (base : D (x ≐ zero ⟹ b))
    (step : ∀ u : Tm, D (x ≐ succ u ⟹ b)) : D b := by
  let j := fresh (x.varFinset ∪ b.fv ∪ {0})
  have hj : j ∉ x.varFinset ∪ b.fv ∪ {0} := fun e => lt_irrefl j (avoid e)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hj
  have q : D ((X ≐ zero).neg ⟹ .ex 1 (X ≐ succ Y)) := by
    apply RMLogic.specializeClosure
    exact ⟨.premise _ (Or.inl (Or.inl (Or.inl (by
      change _ ∈ List.map _ (Arithmetic.qBodies [])
      simp only [Arithmetic.qBodies, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inl rfl))))))⟩
  have r : D ((X ≐ zero).neg ⟹ .ex j (X ≐ succ (v j))) := by
    apply alphaDerives q
    simp [Formula.Alpha, Formula.alphaCode, Formula.ex, v, succ, Term.relabel,
      FOL.Formula.leafCode, Ne.symm hj.2]
  apply casesD base
  refine composeD (existsElimD j hj.1.2 (step (v j))) ?_
  have k := RMLogic.parameters (fun _ => x) id r
  have fv : (X ≐ succ (v j)).neg.fv.erase j = {0} := by
    ext i
    simp [Formula.fv, succ, Term.varFinset, v]
    grind
  simp only [Formula.ex, Formula.subst, fv, Finset.singleton_biUnion, Formula.binder,
    ite_eq_right hj.1.1, subV, subZero, subSucc, Function.update_self,
    Function.update_of_ne (Ne.symm hj.2)] at k
  exact k


open private standard graft from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private liftSub shift termCode evenLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
open FOL.Formula (leafCode)

private theorem leCode (x y : Tm) :
    (le x y).alphaCode [] [] =
    Formula.neg (.all 0 (.neg (add (v 1) (x.relabel (leafCode [])) ≐
      y.relabel (leafCode [])))) := by
  let i := fresh (x.varFinset ∪ y.varFinset)
  have hi : i ∉ x.varFinset ∪ y.varFinset := fun e => lt_irrefl i (avoid e)
  simp only [Finset.mem_union, not_or] at hi
  have hh : shift ∘ leafCode [] = leafCode [] := by
    funext u
    simp [shift, leafCode]
  change (Formula.ex i (add (v i) x ≐ y)).alphaCode [] [] = _
  simp only [Formula.ex, Formula.alphaCode, relAdd, relCons x [] i hi.1,
    relCons y [] i hi.2, Term.relabel_relabel, hh]
  simp [v, Term.relabel, leafCode]

theorem substLe (x y : Tm) (σ : Nat → Tm) :
    ((le x y).subst σ id).Alpha (le (x.subst σ) (y.subst σ)) := by
  have t (u : Tm) := termCode u σ σ [] [] (fun z _ => (evenLift σ z).symm)
  unfold Formula.Alpha
  rw [standard, leCode, leCode, t x, t y]
  simp only [graft, subAdd, subV]
  rfl

theorem disjL (a b : Formula) : D (a ⟹ .disj a b) :=
  ⟨.taut (n := 2) (.imp (.letter 0) (.imp (.neg (.letter 0)) (.letter 1)))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem disjCases (h : D (a ⟹ p)) (k : D (b ⟹ p)) : D (Formula.disj a b ⟹ p) := by
  refine mp (mp ?_ h) k
  exact ⟨.taut (n := 3)
    (.imp (.imp (.letter 0) (.letter 2)) (.imp (.imp (.letter 1) (.letter 2))
      (.imp (.imp (.neg (.letter 0)) (.letter 1)) (.letter 2))))
    ![a,b,p] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> cases u 2 <;> decide)⟩

theorem leSplit (x y : Tm) : D (le x y ⟹ .disj (le y x) (le (succ x) y)) := by
  apply leElim
  intro t
  apply numCases t
  · apply curryD
    let c := Formula.conj (t ≐ zero) (add t x ≐ y)
    have e : EqD c t zero := leftD ..
    have f : EqD c (add t x) y := rightD ..
    exact composeD (disjL ..) (composeD (leIntro y x zero)
      ((liftEq (zeroAdd y)).trans (f.symm.trans ((e.al x).trans (liftEq (zeroAdd x))))))
  · intro u
    apply curryD
    let c := Formula.conj (t ≐ succ u) (add t x ≐ y)
    have e : EqD c t (succ u) := leftD ..
    have f : EqD c (add t x) y := rightD ..
    exact composeD (show D (le (succ x) y ⟹ .disj (le y x) (le (succ x) y)) from
      flipD (liftD _ (assumeD _))) (composeD (leIntro _ _ u)
        ((liftEq (addSucc u x)).trans ((liftEq (succAdd u x)).symm.trans
          ((e.symm.al x).trans f))))


theorem disjR (a b : Formula) : D (b ⟹ .disj a b) := flipD (liftD _ (assumeD _))

theorem leSucc (x : Tm) : D (le x (succ x)) :=
  mp (leIntro _ _ one) (discharge ((liftEq (succAdd zero x)).trans (liftEq (zeroAdd x)).s))

theorem totalStep (x y : Tm) :
    D (Formula.disj (le x y) (le y x) ⟹ .disj (le x (succ y)) (le (succ y) x)) := by
  have h := composeD (disjL (le x (succ y)) (le (succ y) x))
    (mp (flipD (leTrans x y (succ y))) (leSucc y))
  exact disjCases h (composeD (disjCases h (disjR ..)) (leSplit y x))

private def total (x y : Tm) := Formula.disj (le x y) (le y x)

private theorem substTotal (x y : Tm) (σ : Nat → Tm) :
    ((total x y).subst σ id).Alpha (total (x.subst σ) (y.subst σ)) := by
  have h := substLe x y σ
  have k := substLe y x σ
  unfold Formula.Alpha at *
  simp only [total, Formula.disj, Formula.subst, Formula.alphaCode, h, k]

open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation

theorem leTotal (x y : Tm) : D (Formula.disj (le x y) (le y x)) := by
  have ht : D (total X Z) := by
    apply inductOpen _ (.imp (.neg (.cmp false _ _)) (.cmp false _ _))
    · apply alphaDerives (mp (disjR (le X zero) _) (zeroLe X))
      exact Eq.symm (substTotal X Z (FOL.single 2 zero))
    · apply alphaDerives (totalStep X Z)
      change Formula.Alpha (total X Z ⟹ total X (succ Z)) (total X Z ⟹ (total X Z).inst 2 (succ Z))
      have e : (total X Z).inst 2 (succ Z) |>.Alpha (total X (succ Z)) :=
        substTotal X Z (FOL.single 2 (succ Z))
      unfold Formula.Alpha at *
      simp only [Formula.alphaCode, e]
    · simp [Formula.inst, FOL.single, v, unchanged]
  exact alphaDerives (RMLogic.parameters (env x y y) id ht) (substTotal X Z (env x y y))

theorem ltIrrefl (x : Tm) : D (lt x x).neg := by
  have h : D (le (succ x) x ⟹ succ zero ≐ zero) := by
    apply leElim
    intro t
    have e : EqD (add t (succ x) ≐ x) (add t (succ x)) x := assumeD _
    have k : EqD (add t (succ x) ≐ x) (succ t) zero :=
      composeD (addCancel _ _ x) ((liftEq (succAdd t x)).trans
        ((liftEq (addSucc t x)).symm.trans (e.trans (liftEq (zeroAdd x)).symm)))
    exact composeD (explodeD (neSucc t)) k
  exact mp (contraposeD h) (neSucc zero)

theorem ltNotLe (x y : Tm) : D (lt x y ⟹ (le y x).neg) :=
  mp (flipD (show D (lt x y ⟹ (lt x x).neg ⟹ (le y x).neg) from by
    have t : D (lt x y ⟹ le y x ⟹ lt x x) := leTrans (succ x) y x
    refine mp ?_ t
    exact ⟨.taut (n := 3)
      (.imp (.imp (.letter 0) (.imp (.letter 1) (.letter 2)))
        (.imp (.letter 0) (.imp (.neg (.letter 2)) (.neg (.letter 1)))))
      ![lt x y,le y x,lt x x]
      (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> cases u 2 <;> decide)⟩))
    (ltIrrefl x)

theorem notLeLt (x y : Tm) : D ((le y x).neg ⟹ lt x y) :=
  mp (disjCases (leSplit x y) (disjL ..)) (leTotal x y)


theorem mulStep (x z : Tm) : D (lt zero z ⟹ lt (mul x z) (mul (succ x) z)) := by
  change D (le one z ⟹ le (succ (mul x z)) (mul (succ x) z))
  apply leElim
  intro t
  have h : EqD (add t one ≐ z) (add t one) z := assumeD _
  let u := mul x z
  apply composeD (leIntro _ _ t)
  exact ((liftEq (addOne u)).symm.ar t).trans
    ((liftEq (addAssoc t u one)).symm.trans
      (((liftEq (addComm t u)).al one).trans
        ((liftEq (addAssoc u t one)).trans
          ((h.ar u).trans (liftEq (succMul x z)).symm))))

theorem ltMul (x y z : Tm) : D (lt zero z ⟹ lt x y ⟹ lt (mul x z) (mul y z)) := by
  apply flipD
  exact composeD (flipD (composeD (flipD (leTrans (succ (mul x z)) (mul (succ x) z) (mul y z)))
    (leMul (succ x) y z))) (mulStep x z) |> flipD

theorem ltOfMul (x y z : Tm) : D (lt (mul x z) (mul y z) ⟹ lt x y) :=
  composeD (notLeLt x y) (composeD (contraposeD (leMul y x z)) (ltNotLe _ _))

theorem conjIntro (h : D (p ⟹ a)) (k : D (p ⟹ b)) : D (p ⟹ .conj a b) := by
  refine applyD (applyD (liftD p ?_) h) k
  exact ⟨.taut (n := 2) (.imp (.letter 0) (.imp (.letter 1)
    (.neg (.imp (.letter 0) (.neg (.letter 1))))))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem ordered : Expected.ordered :=
  ⟨zeroLe _, leRefl _, leTotal .., leAntisymm .., leTrans ..,
    bothD (ltNotLe ..) (notLeLt ..), bothD (leCancel ..) (leAdd ..),
    conjIntro (liftD _ (ltOfMul ..)) (ltMul ..), leMul ..⟩


def LeD (p : Formula) (x y : Tm) := D (p ⟹ le x y)

theorem EqD.le (h : EqD p x y) : LeD p x y :=
  composeD (leIntro _ _ zero) ((liftEq (zeroAdd x)).trans h)

theorem LeD.trans (h : LeD p x y) (k : LeD p y z) : LeD p x z :=
  applyD (composeD (leTrans x y z) h) k

theorem LeD.antisymm (h : LeD p x y) (k : LeD p y x) : EqD p x y :=
  applyD (composeD (leAntisymm x y) h) k

theorem LeD.al (h : LeD p x y) (z : Tm) : LeD p (add x z) (add y z) :=
  composeD (leAdd ..) h

theorem LeD.ar (h : LeD p x y) (z : Tm) : LeD p (add z x) (add z y) :=
  (liftEq (addComm z x)).le.trans ((h.al z).trans (liftEq (addComm y z)).le)

theorem LeD.s (h : LeD p x y) : LeD p (succ x) (succ y) :=
  (liftEq (addOne x)).symm.le.trans ((h.al one).trans (liftEq (addOne y)).le)

theorem LeD.unsucc (h : LeD p (succ x) (succ y)) : LeD p x y :=
  composeD (leCancel x y one) ((liftEq (addOne x)).le.trans
    (h.trans (liftEq (addOne y)).symm.le))

theorem LeD.addRight (x y : Tm) : LeD p x (add x y) :=
  liftD p (mp (leIntro _ _ y) (addComm y x))

theorem LeD.addLeft (x y : Tm) : LeD p y (add x y) :=
  liftD p (mp (leIntro _ _ x) ⟨.refl _⟩)

variable {u m q r q' r' : Tm}

theorem divEq (h : D (p ⟹ division u m q r)) : EqD p u (add (mul q m) r) :=
  composeD (leftD ..) h

theorem divLt (h : D (p ⟹ division u m q r)) : LeD p (succ r) m :=
  composeD (leftD ..) (composeD (rightD ..) h)

theorem divUpper (h : D (p ⟹ division u m q r)) : LeD p (succ u) (mul (succ q) m) :=
  (divEq h).s.le.trans ((liftEq (addSucc (mul q m) r)).symm.le.trans
    (((divLt h).ar _).trans (liftEq (succMul q m)).symm.le))

theorem quotientLe (h : D (p ⟹ division u m q r)) (k : D (p ⟹ division u m q' r')) :
    LeD p q q' := by
  have low : LeD p (mul q m) u := (LeD.addRight _ _).trans (divEq h).symm.le
  exact LeD.unsucc (composeD (ltOfMul q (succ q') m) (low.s.trans (divUpper k)))

theorem divisionUnique (u m q r q' r' : Tm) :
    D (division u m q r ⟹ division u m q' r' ⟹ .conj (q ≐ q') (r ≐ r')) := by
  apply curryD
  let c := Formula.conj (division u m q r) (division u m q' r')
  have h : D (c ⟹ division u m q r) := leftD ..
  have k : D (c ⟹ division u m q' r') := rightD ..
  have e := (quotientLe h k).antisymm (quotientLe k h)
  apply conjIntro e
  apply composeD (addCancel r r' (mul q m))
  exact (liftEq (addComm _ _)).trans ((divEq h).symm.trans
    ((divEq k).trans (((e.symm.ml m).al r').trans (liftEq (addComm _ _)))))


theorem LeD.ml (h : LeD p x y) (z : Tm) : LeD p (mul x z) (mul y z) :=
  composeD (leMul ..) h

theorem LeD.mr (h : LeD p x y) (z : Tm) : LeD p (mul z x) (mul z y) :=
  (liftEq (mulComm z x)).le.trans ((h.ml z).trans (liftEq (mulComm y z)).le)

theorem LeD.square (h : LeD p x y) : LeD p (mul x x) (mul y y) :=
  (h.ml x).trans (h.mr y)

theorem leSquare (x : Tm) : D (le x (mul x x)) := by
  apply numCases x
  · have e : EqD (x ≐ zero) x zero := assumeD _
    exact e.le.trans (liftD _ (zeroLe _))
  · intro t
    have e : EqD (x ≐ succ t) x (succ t) := assumeD _
    have k : LeD (x ≐ succ t) zero t := liftD _ (zeroLe _)
    exact (liftEq (mulOne x)).symm.le.trans ((k.s.trans e.symm.le).mr x)

theorem pairBound (x y : Tm) : D (.conj (le x (pair x y)) (le y (pair x y))) := by
  let t := add x y
  have h : D (le t (pair x y)) := by
    have a : LeD (le t t) t (mul t t) := liftD _ (leSquare t)
    exact mp (a.trans ((LeD.addRight _ x).trans (liftD _ (leSucc _)))) (leRefl t)
  exact bothD (mp (mp (leTrans x t _) (mp (leIntro _ _ y) (addComm y x))) h)
    (mp (mp (leTrans y t _) (mp (leIntro _ _ x) ⟨.refl _⟩)) h)

theorem pairGap (x y z w : Tm) :
    D (lt (add x y) (add z w) ⟹ lt (pair x y) (pair z w)) := by
  let t := add x y
  let u := add z w
  let c := lt t u
  have h : LeD c (succ t) u := assumeD _
  have a : LeD c x t := LeD.addRight x y
  have b : LeD c (pair x y) (mul (succ t) (succ t)) := by
    have k : LeD c (succ x) (succ t) := a.s
    have j : LeD c (mul t t) (mul t (succ t)) := LeD.mr (liftD c (leSucc t)) t
    exact (liftEq (addSucc (mul t t) x)).symm.le.trans
      ((k.ar _).trans ((j.al _).trans (liftEq (succMul t (succ t))).symm.le))
  exact (b.trans (h.square.trans (LeD.addRight _ z))).s

theorem pairSumLe (x y z w : Tm) :
    D (pair x y ≐ pair z w ⟹ le (add x y) (add z w)) := by
  have e : EqD (pair x y ≐ pair z w) (pair x y) (pair z w) := assumeD _
  exact composeD (uncontraD (composeD (ltNotLe _ _) (pairGap z w x y) |>
    fun h => composeD h (notLeLt _ _))) e.le

theorem pairInjective (x y z w : Tm) :
    D (pair x y ≐ pair z w ⟹ .conj (x ≐ z) (y ≐ w)) := by
  let c := pair x y ≐ pair z w
  let t := add x y
  let u := add z w
  have e : EqD c (pair x y) (pair z w) := assumeD _
  have a : LeD c t u := pairSumLe ..
  have b : LeD c u t := composeD (pairSumLe ..) e.symm
  have f := a.antisymm b
  have g : EqD c (mul t t) (mul u u) := (f.ml t).trans (f.mr u)
  have k : EqD c (add (mul t t) x) (add (mul u u) z) := composeD (injSucc ..) e
  have ex : EqD c x z :=
    composeD (addCancel x z (mul t t)) ((liftEq (addComm ..)).trans
      (k.trans ((g.symm.al z).trans (liftEq (addComm ..)))))
  exact conjIntro ex (composeD (addCancel y w x) ((liftEq (addComm ..)).trans
    (f.trans ((ex.symm.al w).trans (liftEq (addComm ..))))))


theorem exSelf (i : Nat) (a : Formula) : D (a ⟹ .ex i a) := by
  simpa [Formula.inst, v, FOL.single, unchanged] using existsIntroD i (v i) a

theorem exMono (i : Nat) (h : D (a ⟹ b)) : D (Formula.ex i a ⟹ .ex i b) :=
  existsElimD i (by simp [Formula.ex, Formula.fv]) (composeD (exSelf i b) h)

theorem beMono (d : Bool) (i : Nat) (t : Tm) (h : D (a ⟹ b)) :
    D (boundedEx d i t a ⟹ boundedEx d i t b) :=
  exMono i (conjIntro (leftD ..) (composeD h (rightD ..)))

private def two (i j : Nat) (s t : Tm) (k : Nat) :=
  if k = i then s else if k = j then t else v k

private theorem exTwo (i j : Nat) (s t : Tm) (a : Formula) (hne : i ≠ j)
    (hs : j ∉ s.varFinset) :
    D (a.subst (two i j s t) id ⟹ .ex i (.ex j a)) := by
  let σ := FOL.single i s
  have e : (Formula.ex j a).inst i s = .ex j (a.inst i s) := by
    have h : j ∉ (a.neg.fv.erase j).biUnion (fun k => (σ k).varFinset) := by
      intro m
      obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp m
      by_cases he : k = i
      · subst k
        exact hs (by simpa [σ, FOL.single] using hk')
      · have g := (Finset.mem_erase.mp hk).1
        simp [σ, FOL.single, he, Ne.symm g] at hk'
    have h' : Function.update σ j (v j) = σ := by
      have e : σ j = v j := Function.update_of_ne (Ne.symm hne) _ _
      rw [← e, Function.update_eq_self]
    change (Formula.ex j a).subst σ id = .ex j (a.subst σ id)
    simp only [Formula.ex, Formula.subst, Formula.binder, ite_eq_right h, v] at h' ⊢
    rw [h']
  have k := existsIntroD i s (Formula.ex j a)
  rw [e] at k
  have r := composeD k (existsIntroD j t (a.inst i s))
  refine alphaDerives r ?_
  have g := substComp a σ id (FOL.single j t) id
  have eq : (fun x => (σ x).subst (FOL.single j t)) = two i j s t := by
    funext x
    by_cases hx : x = i
    · subst x
      simp [σ, FOL.single, two]
      exact idleTerm s j t hs
    · by_cases hj : x = j <;> simp [σ, FOL.single, hx, Ne.symm hne, hj, two, v, Term.subst]
  rw [eq, Function.comp_id] at g
  exact congrArg (fun u => u ⟹ (Formula.ex i (.ex j a)).alphaCode [] []) g

private theorem rangeShape :
    inPairRange X = boundedEx false 1 X (boundedEx false 2 X (X ≐ pair Y Z)) := by
  have e : ((v 0).varFinset.sup id + 1) = 1 := by decide
  unfold inPairRange
  rw [e]
  rfl

private theorem rangeFixed (σ : Nat → Tm) (h : σ 0 = X) :
    ((inPairRange X).subst σ id).Alpha (inPairRange X) := by
  have hf : (inPairRange X).fv ⊆ {0} := by
    rw [rangeShape]
    decide
  have g := substCongr (inPairRange X) (inPairRange X) σ v id id rfl
    (fun k hk => by obtain rfl := Finset.mem_singleton.mp (hf hk); exact h) (fun _ _ => rfl)
  rw [show v = (Term.var : Nat → Tm) from rfl, unchanged] at g
  exact g


private theorem pullEx (i : Nat) (hi : i ∉ a.fv) :
    D (Formula.ex i (.conj a b) ⟹ .conj a (.ex i b)) :=
  existsElimD i (by simp [Formula.conj, Formula.ex, Formula.fv, hi])
    (conjIntro (leftD ..) (composeD (exSelf i b) (rightD ..)))

private theorem pairWitness (s t : Tm) (a : Formula) (hs : 2 ∉ s.varFinset)
    (h : D (p ⟹ le s X)) (k : D (p ⟹ le t X))
    (d : D (p ⟹ a.subst (two 1 2 s t) id)) :
    D (p ⟹ boundedEx false 1 X (boundedEx false 2 X a)) := by
  let σ := two 1 2 s t
  have e : D (p ⟹ (le Y X).subst σ id) := by
    apply alphaDerives h
    exact congrArg (fun u => p.alphaCode [] [] ⟹ u) (Eq.symm (substLe Y X σ))
  have f : D (p ⟹ (le Z X).subst σ id) := by
    apply alphaDerives k
    exact congrArg (fun u => p.alphaCode [] [] ⟹ u) (Eq.symm (substLe Z X σ))
  have r := exTwo 1 2 s t (.conj (le Y X) (.conj (le Z X) a)) (by decide) hs
  exact composeD (exMono 1 (pullEx (a := le Y X) 2 (by decide)))
    (composeD r (conjIntro e (conjIntro f d)))

private theorem subPair (s t : Tm) (σ : Nat → Tm) :
    (pair s t).subst σ = pair (s.subst σ) (t.subst σ) := by
  simp only [pair, subSucc, subAdd, subMul]

theorem pairInRange (s t : Tm) (hs : 2 ∉ s.varFinset) :
    D (X ≐ pair s t ⟹ inPairRange X) := by
  rw [rangeShape]
  let c := X ≐ pair s t
  have e : EqD c X (pair s t) := assumeD _
  have h : LeD c s (pair s t) := liftD c (mp (leftD ..) (pairBound s t))
  have k : LeD c t (pair s t) := liftD c (mp (rightD ..) (pairBound s t))
  apply pairWitness s t _ hs (h.trans e.symm.le) (k.trans e.symm.le)
  rw [Formula.subst, subPair, subV, subV, subV]
  exact e

theorem unpairTotal : D (boundedEx false 1 X (boundedEx false 2 X (unpair X Y Z))) := by
  apply casesD (a := inPairRange X)
  · rw [rangeShape]
    exact beMono _ _ _ (beMono _ _ _ (disjL ..))
  · apply pairWitness zero zero _ (by decide) (liftD _ (zeroLe _)) (liftD _ (zeroLe _))
    let σ := two 1 2 zero zero
    have e : D ((inPairRange X).neg ⟹ ((inPairRange X).subst σ id).neg) := by
      apply alphaDerives (assumeD (inPairRange X).neg)
      have h := rangeFixed σ rfl
      unfold Formula.Alpha at *
      simp only [Formula.alphaCode,h]
    have f (i : Nat) (h : σ i = zero) : D (((v i) ≐ zero).subst σ id) := by
      rw [Formula.subst, subV, subZero, h]
      exact ⟨.refl _⟩
    exact composeD (disjR ..) (conjIntro e (liftD _ (bothD (f 1 rfl) (f 2 rfl))))


theorem contradictionD (h : D (p ⟹ a)) (k : D (p ⟹ a.neg)) : D (p ⟹ b) := by
  refine applyD (applyD (liftD p ?_) h) k
  exact ⟨.taut (n := 2) (.imp (.letter 0) (.imp (.neg (.letter 0)) (.letter 1)))
    ![a,b] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

theorem unpairUnique (x y z w : Tm) (hx : 2 ∉ x.varFinset) (hz : 2 ∉ z.varFinset) :
    D (unpair X x y ⟹ unpair X z w ⟹ .conj (x ≐ z) (y ≐ w)) := by
  apply disjCases
  · apply flipD
    apply disjCases
    · apply curryD
      let c := Formula.conj (X ≐ pair z w) (X ≐ pair x y)
      have e : EqD c X (pair z w) := leftD ..
      have f : EqD c X (pair x y) := rightD ..
      exact composeD (pairInjective ..) (f.symm.trans e)
    · apply curryD
      exact contradictionD (composeD (pairInRange x y hx) (rightD ..))
        (composeD (leftD ..) (leftD ..))
  · apply flipD
    apply disjCases
    · apply curryD
      exact contradictionD (composeD (pairInRange z w hz) (leftD ..))
        (composeD (leftD ..) (rightD ..))
    · apply curryD
      let c := Formula.conj
        (.conj (inPairRange X).neg (.conj (z ≐ zero) (w ≐ zero)))
        (.conj (inPairRange X).neg (.conj (x ≐ zero) (y ≐ zero)))
      have e : D (c ⟹ .conj (z ≐ zero) (w ≐ zero)) := composeD (rightD ..) (leftD ..)
      have f : D (c ⟹ .conj (x ≐ zero) (y ≐ zero)) := composeD (rightD ..) (rightD ..)
      exact conjIntro
        (EqD.trans (composeD (leftD ..) f) (EqD.symm (composeD (leftD ..) e)))
        (EqD.trans (composeD (rightD ..) f) (EqD.symm (composeD (rightD ..) e)))

theorem pairing : Expected.pairing :=
  ⟨pairGap .., pairBound .., pairInjective .., unpairTotal, unpairUnique _ _ _ _ (by decide) (by decide)⟩


theorem substDivision (u m q r : Tm) (σ : Nat → Tm) :
    ((division u m q r).subst σ id).Alpha
      (division (u.subst σ) (m.subst σ) (q.subst σ) (r.subst σ)) := by
  have h := substLe (succ r) m σ
  have k := substLe q u σ
  have l := substLe r u σ
  unfold Formula.Alpha at *
  rw [subSucc] at h
  change ((lt r m).subst σ id).alphaCode [] [] = (lt (r.subst σ) (m.subst σ)).alphaCode [] [] at h
  simp only [division, Formula.conj, Formula.subst, Formula.alphaCode, subAdd, subMul, h, k, l]

private def divExists (u m : Tm) :=
  boundedEx false 2 u (boundedEx false 3 u (division u m Z (v 3)))

private theorem divWitness (u q r : Tm) (hu : ∀ σ : Nat → Tm, σ 0 = X → u.subst σ = u)
    (hq : 3 ∉ q.varFinset) (hf : 3 ∉ (le Z u).fv)
    (h : D (p ⟹ division u Y q r)) : D (p ⟹ divExists u Y) := by
  let σ := two 2 3 q r
  have eu := hu σ rfl
  have ez : (v 2).subst σ = q := rfl
  have ew : (v 3).subst σ = r := rfl
  have ey : (v 1).subst σ = Y := rfl
  have k : D (p ⟹ .conj (le q u) (le r u)) := composeD (rightD ..) (composeD (rightD ..) h)
  have a : D (p ⟹ (le Z u).subst σ id) := by
    have g := substLe Z u σ
    rw [eu,ez] at g
    exact alphaDerives (composeD (leftD ..) k) (congrArg (fun t => p.alphaCode [] [] ⟹ t) (Eq.symm g))
  have b : D (p ⟹ (le (v 3) u).subst σ id) := by
    have g := substLe (v 3) u σ
    rw [eu,ew] at g
    exact alphaDerives (composeD (rightD ..) k) (congrArg (fun t => p.alphaCode [] [] ⟹ t) (Eq.symm g))
  have d : D (p ⟹ (division u Y Z (v 3)).subst σ id) := by
    have g := substDivision u Y Z (v 3) σ
    rw [eu,ey,ez,ew] at g
    exact alphaDerives h (congrArg (fun t => p.alphaCode [] [] ⟹ t) (Eq.symm g))
  have j := exTwo 2 3 q r (.conj (le Z u) (.conj (le (v 3) u) (division u Y Z (v 3))))
    (by decide) hq
  exact composeD (exMono 2 (pullEx 3 hf)) (composeD j (conjIntro a (conjIntro b d)))

theorem makeDivision (h : EqD p u (add (mul q m) r)) (k : LeD p (succ r) m)
    (l : LeD p q u) (j : LeD p r u) : D (p ⟹ division u m q r) :=
  conjIntro h (conjIntro k (conjIntro l j))

theorem divZero (m : Tm) : D (lt zero m ⟹ division zero m zero zero) :=
  makeDivision ((liftEq (zeroMul m)).symm.trans (liftEq (addZero _)).symm)
    (assumeD _) (liftD _ (leRefl _)) (liftD _ (leRefl _))

theorem divNoCarry (h : D (p ⟹ division u m q r)) (k : LeD p (succ (succ r)) m) :
    D (p ⟹ division (succ u) m q (succ r)) := by
  have b : D (p ⟹ .conj (le q u) (le r u)) := composeD (rightD ..) (composeD (rightD ..) h)
  have a : LeD p q u := composeD (leftD ..) b
  have c : LeD p r u := composeD (rightD ..) b
  exact makeDivision ((divEq h).s.trans (liftEq (addSucc ..)).symm) k
    (a.trans (liftD _ (leSucc _))) c.s

theorem divCarry (h : D (p ⟹ division u m q r)) (k : LeD p m (succ r)) :
    D (p ⟹ division (succ u) m (succ q) zero) := by
  have b : D (p ⟹ .conj (le q u) (le r u)) := composeD (rightD ..) (composeD (rightD ..) h)
  have a : LeD p q u := composeD (leftD ..) b
  have c : LeD p zero r := liftD _ (zeroLe _)
  have e := (divLt h).antisymm k
  exact makeDivision ((divEq h).s.trans ((liftEq (addSucc ..)).symm.trans
    ((e.ar _).trans ((liftEq (succMul ..)).symm.trans (liftEq (addZero _)).symm))))
    (c.s.trans (divLt h)) a.s (liftD _ (zeroLe _))

private theorem divStepBody :
    D (division X Y Z (v 3) ⟹ divExists (succ X) Y) := by
  have hu (σ : Nat → Tm) (e : σ 0 = X) : (succ X).subst σ = succ X := by
    rw [subSucc,subV,e]
  have hf : 3 ∉ (le Z (succ X)).fv := by decide
  apply casesD (a := le Y (succ (v 3)))
  · apply curryD
    exact divWitness _ (succ Z) zero hu (by decide) hf
      (divCarry (rightD ..) (leftD ..))
  · apply curryD
    exact divWitness _ Z (succ (v 3)) hu (by decide) hf
      (divNoCarry (rightD ..) (composeD (notLeLt ..) (leftD ..)))


theorem alphaImp {a b : Formula} (h : a.Alpha b) : D (a ⟹ b) :=
  alphaDerives (assumeD a) (congrArg (fun t => a.alphaCode [] [] ⟹ t) h)

theorem substExFix (a : Formula) (i : Nat) (σ : Nat → Tm)
    (h : σ i = v i) (k : ∀ j, j ≠ i → i ∉ (σ j).varFinset) :
    (Formula.ex i a).subst σ id = Formula.ex i (a.subst σ id) := by
  have e : i ∉ (a.neg.fv.erase i).biUnion (fun j => (σ j).varFinset) := by
    intro u
    obtain ⟨j,hj,t⟩ := Finset.mem_biUnion.mp u
    exact k j (Finset.mem_erase.mp hj).1 t
  have f : Function.update σ i (v i) = σ := by rw [← h,Function.update_eq_self]
  simp only [Formula.ex, Formula.subst, Formula.binder, ite_eq_right e, v] at f ⊢
  rw [f]

private theorem instBE (a : Formula) (i : Nat) (t : Tm) (hi : i ≠ 0)
    (ht : i ∉ t.varFinset) (h : D (b ⟹ a.inst 0 t)) :
    D (boundedEx false i t b ⟹ (boundedEx false i X a).inst 0 t) := by
  let σ := FOL.single 0 t
  have e : σ i = v i := Function.update_of_ne hi _ _
  have f (j : Nat) (hj : j ≠ i) : i ∉ (σ j).varFinset := by
    by_cases g : j = 0
    · subst j
      simpa [σ,FOL.single] using ht
    · simp [σ,FOL.single,g,Ne.symm hj]
  have k := substLe (v i) X σ
  rw [subV, subV, e, show σ 0 = t from rfl] at k
  change D (boundedEx false i t b ⟹ (Formula.ex i (.conj (le (v i) X) a)).subst σ id)
  rw [substExFix _ i σ e f]
  exact exMono i (conjIntro (composeD (alphaImp (Eq.symm k)) (leftD ..))
    (composeD h (rightD ..)))

private theorem divInst (t : Tm) (h : 2 ∉ t.varFinset) (k : 3 ∉ t.varFinset) :
    D (divExists t Y ⟹ (divExists X Y).inst 0 t) := by
  apply instBE _ 2 t (by decide) h
  apply instBE _ 3 t (by decide) k
  exact alphaImp (Eq.symm (substDivision X Y Z (v 3) (FOL.single 0 t)))

private theorem divNext : D (divExists X Y ⟹ divExists (succ X) Y) := by
  apply existsElimD 2 (by decide)
  apply composeD _ (rightD ..)
  apply existsElimD 3 (by decide)
  exact composeD divStepBody (rightD ..)

private theorem posInst (t : Tm) : D ((lt zero Y).inst 0 t ⟹ lt zero Y) := by
  have h := substLe one Y (FOL.single 0 t)
  rw [one,subSucc,subZero] at h
  exact alphaImp h

theorem divisionExists : D (lt zero Y ⟹ divExists X Y) := by
  let a := lt zero Y ⟹ divExists X Y
  have d : Delta0 a := .imp (.cmp true _ _)
    (.ex false 2 X (by decide) (.ex false 3 X (by decide) (divisionD ..)))
  have b : D (a.inst 0 zero) := by
    have e : D (lt zero Y ⟹ divExists zero Y) :=
      divWitness zero zero zero (fun σ _ => subZero σ) (by decide) (by decide) (divZero Y)
    exact composeD (divInst zero (by decide) (by decide)) (composeD e (posInst zero))
  have step : D (a ⟹ a.inst 0 (succ X)) := by
    apply flipD
    have h : D ((lt zero Y).inst 0 (succ X) ⟹ a ⟹ divExists X Y) :=
      composeD (flipD (assumeD a)) (posInst _)
    exact curryD (composeD (composeD (divInst (succ X) (by decide) (by decide)) divNext)
      (applyD (composeD h (leftD ..)) (rightD ..)))
  apply RMLogic.instantiate 0 X (inductD 0 (a := a) ⟨[],a,d,rfl⟩ b step)
  simp [Formula.inst, FOL.single, v, unchanged, Formula.Alpha, a]

theorem divide : Expected.divide := ⟨divisionExists, divisionUnique ..⟩


private def modTerm := modulus Z Y

private theorem altDivision :
    D (lt zero Y ⟹ .ex 4 (.ex 3 (division X Y (v 4) (v 3)))) := by
  apply composeD _ divisionExists
  apply existsElimD 2 (by decide)
  apply composeD _ (rightD ..)
  apply existsElimD 3 (by decide)
  apply composeD _ (rightD ..)
  have k := exTwo 4 3 Z (v 3) (division X Y (v 4) (v 3)) (by decide) (by decide)
  exact composeD k (alphaImp (Eq.symm (substDivision X Y (v 4) (v 3) (two 4 3 Z (v 3)))))

private theorem modPositive : D (lt zero modTerm) :=
  mp (leIntro one _ (mul (succ Z) Y)) (addComm _ _)

private theorem modDivision : D (.ex 4 (.ex 3 (division X modTerm (v 4) (v 3)))) := by
  let σ := FOL.single 1 modTerm
  have g (i : Nat) (hi : i ≠ 1) (h : i ∉ modTerm.varFinset) (j : Nat) (hj : j ≠ i) :
      i ∉ (σ j).varFinset := by
    by_cases e : j = 1
    · subst j
      simpa [σ,FOL.single] using h
    · simp [σ,FOL.single,e,Ne.symm hj]
  have pos : D ((lt zero Y).subst σ id) := by
    have h := substLe one Y σ
    rw [one,subSucc,subZero] at h
    exact alphaDerives modPositive (Eq.symm h)
  have k : D ((Formula.ex 4 (.ex 3 (division X Y (v 4) (v 3)))).subst σ id) :=
    mp (RMLogic.parameters σ id altDivision) pos
  rw [substExFix _ 4 σ rfl (g 4 (by decide) (by decide)),
    substExFix _ 3 σ rfl (g 3 (by decide) (by decide))] at k
  exact mp (exMono 4 (exMono 3 (alphaImp (substDivision X Y (v 4) (v 3) σ)))) k

private theorem readThree : read X Y Z (v 3) =
    boundedEx false 4 X (division X modTerm (v 4) (v 3)) := by
  have e : fresh ((v 0).varFinset ∪ modTerm.varFinset ∪ (v 3).varFinset) = 4 := by decide
  change boundedEx false (fresh _) X (division X modTerm _ _) = _
  unfold modTerm at e
  rw [e]

private theorem readFour : read X Y Z (v 4) =
    boundedEx false 5 X (division X modTerm (v 5) (v 4)) := by
  have e : fresh ((v 0).varFinset ∪ modTerm.varFinset ∪ (v 4).varFinset) = 5 := by decide
  unfold read residue
  change boundedEx false (fresh ((v 0).varFinset ∪ modTerm.varFinset ∪ (v 4).varFinset)) X
    (division X modTerm (v (fresh ((v 0).varFinset ∪ modTerm.varFinset ∪ (v 4).varFinset))) (v 4)) = _
  rw [e]

theorem readExists : D (boundedEx false 3 X (read X Y Z (v 3))) := by
  rw [readThree]
  apply mp _ modDivision
  apply existsElimD 4 (by decide)
  apply exMono
  let c := division X modTerm (v 4) (v 3)
  have h : D (c ⟹ .conj (le (v 4) X) (le (v 3) X)) := composeD (rightD ..) (rightD ..)
  exact conjIntro (composeD (rightD ..) h)
    (composeD (exSelf 4 _) (conjIntro (composeD (leftD ..) h) (assumeD c)))

private theorem readRebind :
    D (read X Y Z (v 3) ⟹ .ex 6 (division X modTerm (v 6) (v 3))) := by
  rw [readThree]
  apply existsElimD 4 (by decide)
  apply composeD _ (rightD ..)
  apply composeD (existsIntroD 6 (v 4) _)
  have h := substDivision X modTerm (v 6) (v 3) (FOL.single 6 (v 4))
  rw [idleTerm modTerm 6 (v 4) (by decide)] at h
  exact alphaImp (Eq.symm h)

theorem readUnique :
    D (read X Y Z (v 3) ⟹ read X Y Z (v 4) ⟹ v 3 ≐ v 4) := by
  apply composeD _ readRebind
  rw [readFour]
  apply existsElimD 6 (by decide)
  apply flipD
  apply existsElimD 5 (by decide)
  apply composeD _ (rightD ..)
  apply curryD
  have d := divisionUnique X modTerm (v 6) (v 3) (v 5) (v 4)
  exact composeD (rightD ..) (applyD (composeD d (rightD ..)) (leftD ..))

theorem reading : Expected.reading := ⟨readExists, readUnique⟩


/- A countable Henkin construction for number quantifiers. The sets of
formulas below are closed under all actual RCA₀ derivations. No standard
number domain or induction on arbitrary external predicates is used. -/
namespace Henkin
open private code liftSet from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation

private theorem ren (a : Formula) (i j : Nat) (hj : j ∉ a.fv) :
    (Formula.all j (a.inst i (v j))).Alpha (.all i a) := by
  have left := code a (FOL.single i (v j)) v id id [i] [j] [] []
  have right := code a v v id id [i] [i] [] []
  have f (z : Nat) : (v z).relabel (leafCode [i]) = liftSub v (leafCode [i] z) := by
    by_cases h : z = i <;> simp [v,Term.relabel,leafCode,h,liftSub]
  have g (z : Nat) (_ : z ∈ a.fs) : leafCode [] (id z) = liftSet id (leafCode [] z) := by
    simp [leafCode,liftSet]
  have r := right (fun z _ => f z) g
  rw [show v = (Term.var : Nat → Tm) from rfl, unchanged] at r
  unfold Formula.Alpha
  simp only [Formula.alphaCode,Formula.inst]
  congr 1
  refine (left ?_ g).trans r.symm
  intro z hz
  rw [← f]
  have h : z ≠ j := fun e => hj (e ▸ hz)
  by_cases e : z = i
  · subst z
    simp [FOL.single,v,Term.relabel,leafCode]
  · simp [FOL.single,e,v,Term.relabel,leafCode,h]

private def opCode : (Σ n, Arithmetic.Op n) → Nat
  | ⟨_, .zero⟩ => 0
  | ⟨_, .succ⟩ => 1
  | ⟨_, .add⟩ => 2
  | ⟨_, .mul⟩ => 3

local instance : Countable (Σ n, (Arithmetic.lang []).Functions n) :=
  Function.Injective.countable (f := opCode) (by
    rintro ⟨_,a⟩ ⟨_,b⟩
    cases a <;> cases b <;> simp [opCode])

deriving instance Countable for PC2D1.FND04.TwoSort.Formula
private theorem refute (h : D (p ⟹ a)) (k : D (p ⟹ a.neg)) : D p.neg := by
  refine mp (mp ?_ h) k
  exact ⟨.taut (n := 2) (.imp (.imp (.letter 0) (.letter 1))
    (.imp (.imp (.letter 0) (.neg (.letter 1))) (.neg (.letter 0))))
    ![p,a] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

private theorem extend (h : ¬ D (p ⟹ a)) : ¬ D (Formula.conj p a.neg).neg := by
  intro e
  apply h
  refine mp ?_ e
  exact ⟨.taut (n := 2) (.imp (.neg (.neg (.imp (.letter 0) (.neg (.neg (.letter 1))))))
    (.imp (.letter 0) (.letter 1)))
    ![p,a] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩

private def Cond := {p : Formula // ¬ D p.neg}

private def Witness (a q : Formula) : Prop :=
  ∀ i b, a = Formula.all i b → D (q ⟹ a) ∨ ∃ t, D (q ⟹ (b.inst i t).neg)

private theorem refineOne (p : Cond) (a : Formula) :
    ∃ q : Cond, D (q.val ⟹ p.val) ∧ (D (q.val ⟹ a) ∨ D (q.val ⟹ a.neg)) ∧ Witness a q.val := by
  by_cases h : D (p.val ⟹ a)
  · exact ⟨p,assumeD _,Or.inl h,fun _ _ _ => Or.inl h⟩
  by_cases u : ∃ i b, a = Formula.all i b
  · obtain ⟨i,b,rfl⟩ := u
    let j := fresh (p.val.fv ∪ b.fv)
    have hj : j ∉ p.val.fv ∪ b.fv := fun e => lt_irrefl j (avoid e)
    simp only [Finset.mem_union,not_or] at hj
    have k : ¬ D (p.val ⟹ b.inst i (v j)) := by
      intro d
      apply h
      have r : D (p.val ⟹ .all j (b.inst i (v j))) :=
        ⟨.mp (.dist j _ _ hj.1) (.gen j d.some)⟩
      exact composeD (alphaImp (ren b i j hj.2)) r
    have inst : D (Formula.all i b ⟹ b.inst i (v j)) := ⟨.inst i b _ _ rfl⟩
    refine ⟨⟨_,extend k⟩, leftD .., Or.inr (composeD (contraposeD inst) (rightD ..)), ?_⟩
    rintro _ _ e
    cases e
    exact Or.inr ⟨v j,rightD ..⟩
  exact ⟨⟨_,extend h⟩,leftD ..,Or.inr (rightD ..),fun i b e => (u ⟨i,b,e⟩).elim⟩

structure World where
  holds : Formula → Prop
  sound : ∀ {a}, D a → holds a
  neg : ∀ a, holds a.neg ↔ ¬ holds a
  imp : ∀ a b, holds (a ⟹ b) ↔ (holds a → holds b)
  all : ∀ i a, holds (Formula.all i a) ↔ ∀ t, holds (a.inst i t)

theorem complete (a : Formula) (h : ∀ w : World, w.holds a) : D a := by
  classical
  by_contra bad
  have h0 : ¬ D a.neg.neg := by
    intro e
    apply bad
    refine mp ?_ e
    exact ⟨.taut (n := 1) (.imp (.neg (.neg (.letter 0))) (.letter 0)) (fun _ => a)
      (by intro u; simp only [Pattern.eval]; cases u 0 <;> decide)⟩
  have : Nonempty Formula := ⟨a⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Formula
  let c : Nat → Cond := Nat.rec ⟨a.neg,h0⟩ (fun n p => (refineOne p (f n)).choose)
  have step (n : Nat) : D ((c (n+1)).val ⟹ (c n).val) ∧
      (D ((c (n+1)).val ⟹ f n) ∨ D ((c (n+1)).val ⟹ (f n).neg)) ∧
      Witness (f n) (c (n+1)).val := (refineOne (c n) (f n)).choose_spec
  have up {n m : Nat} (l : n ≤ m) : D ((c m).val ⟹ (c n).val) := by
    induction l with
    | refl => exact assumeD _
    | step _ ih => exact composeD ih (step _).1
  let H := fun b => ∃ n, D ((c n).val ⟹ b)
  have hn (b : Formula) : H b.neg ↔ ¬ H b := by
    constructor
    · rintro ⟨n,k⟩ ⟨m,e⟩
      exact (c (max n m)).property (refute (composeD e (up (le_max_right ..)))
        (composeD k (up (le_max_left ..))))
    · intro g
      obtain ⟨n,rfl⟩ := hf b
      exact ⟨n+1,(step n).2.1.resolve_left (fun e => g ⟨n+1,e⟩)⟩
  have hs : ∀ {b}, D b → H b := fun {_} e => ⟨0,liftD _ e⟩
  have hm : ∀ {b d}, H (b ⟹ d) → H b → H d := by
    rintro b d ⟨n,e⟩ ⟨m,k⟩
    exact ⟨max n m,applyD (composeD e (up (le_max_left ..))) (composeD k (up (le_max_right ..)))⟩
  have hi (b d : Formula) : H (b ⟹ d) ↔ (H b → H d) := by
    refine ⟨hm,fun e => ?_⟩
    by_cases g : H b
    · obtain ⟨n,k⟩ := e g
      exact ⟨n,flipD (liftD _ k)⟩
    · obtain ⟨n,k⟩ := (hn b).mpr g
      refine ⟨n,composeD ?_ k⟩
      exact ⟨.taut (n := 2) (.imp (.neg (.letter 0)) (.imp (.letter 0) (.letter 1)))
        ![b,d] (by intro u; simp only [Pattern.eval]; cases u 0 <;> cases u 1 <;> decide)⟩
  have ha (i : Nat) (b : Formula) : H (.all i b) ↔ ∀ t, H (b.inst i t) := by
    refine ⟨fun e t => hm (hs ⟨.inst i b t _ rfl⟩) e,fun e => ?_⟩
    obtain ⟨n,he⟩ := hf (.all i b)
    rcases (step n).2.2 i b he with k|⟨t,k⟩
    · exact ⟨n+1,he ▸ k⟩
    · exact ((hn _).mp ⟨n+1,k⟩ (e t)).elim
  exact (hn a).mp ⟨0,assumeD _⟩ (h ⟨H,hs,hn,hi,ha⟩)

namespace World
variable (w : World)

theorem elim (d : D (a ⟹ b)) : w.holds a → w.holds b :=
  (w.imp _ _).mp (w.sound d)

theorem elim₂ (d : D (p ⟹ a ⟹ b)) (e : w.holds p) : w.holds a → w.holds b :=
  (w.imp _ _).mp (w.elim d e)

theorem conj (a b : Formula) : w.holds (a.conj b) ↔ w.holds a ∧ w.holds b := by
  simp [Formula.conj,w.neg,w.imp]

theorem disj (a b : Formula) : w.holds (a.disj b) ↔ w.holds a ∨ w.holds b := by
  simp [Formula.disj,w.neg,w.imp,imp_iff_not_or]

theorem ex (i : Nat) (a : Formula) : w.holds (.ex i a) ↔ ∃ t, w.holds (a.inst i t) := by
  simp [Formula.ex,w.neg,w.all,Formula.inst,Formula.subst]

theorem alpha {a b : Formula} (h : a.Alpha b) : w.holds a ↔ w.holds b :=
  ⟨w.elim (alphaImp h),w.elim (alphaImp (Eq.symm h))⟩

theorem refl (t : Tm) : w.holds (t ≐ t) := w.sound ⟨.refl _⟩

def rel : Setoid Tm where
  r x y := w.holds (x ≐ y)
  iseqv := ⟨w.refl,fun {x y} e => w.elim₂ (reverseEq x y x) e (w.refl _),
    fun {_ _ _} e f => w.elim₂ (chainEq ..) f e⟩

def Num := Quotient w.rel
def val (t : Tm) : w.Num := Quotient.mk w.rel t

theorem eq (x y : Tm) : w.holds (x ≐ y) ↔ w.val x = w.val y :=
  ⟨@Quotient.sound _ w.rel x y,@Quotient.exact _ w.rel x y⟩

theorem onto : Function.Surjective w.val := fun x => Quotient.exists_rep x

instance : Zero w.Num := ⟨w.val zero⟩
instance : One w.Num := ⟨w.val one⟩
instance : Add w.Num where
  add := Quotient.lift₂ (fun x y => w.val (add x y)) (by
    intro x y s t e f
    exact ((w.eq ..).mp (w.elim₂ (addLeft x s y) e (w.refl _))).trans
      ((w.eq ..).mp (w.elim₂ (addRight y t s) f (w.refl _))))
instance : Mul w.Num where
  mul := Quotient.lift₂ (fun x y => w.val (mul x y)) (by
    intro x y s t e f
    exact ((w.eq ..).mp (w.elim₂ (mulLeft x s y) e (w.refl _))).trans
      ((w.eq ..).mp (w.elim₂ (mulRight y t s) f (w.refl _))))

@[simp] theorem valZero : w.val zero = 0 := rfl
@[simp] theorem valOne : w.val one = 1 := rfl
@[simp] theorem valAdd (x y : Tm) : w.val (add x y) = w.val x + w.val y := rfl
@[simp] theorem valMul (x y : Tm) : w.val (mul x y) = w.val x * w.val y := rfl
@[simp] theorem valSucc (x : Tm) : w.val (succ x) = w.val x + 1 :=
  ((w.eq ..).mp (w.sound (addOne x))).symm

instance : CommSemiring w.Num where
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact (w.eq ..).mp (w.sound (addAssoc x y z))
  add_comm := by rintro ⟨x⟩ ⟨y⟩; exact (w.eq ..).mp (w.sound (addComm x y))
  add_zero := by rintro ⟨x⟩; exact (w.eq ..).mp (w.sound (addZero x))
  zero_add := by rintro ⟨x⟩; exact (w.eq ..).mp (w.sound (zeroAdd x))
  mul_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact (w.eq ..).mp (w.sound (mulAssoc x y z))
  mul_comm := by rintro ⟨x⟩ ⟨y⟩; exact (w.eq ..).mp (w.sound (mulComm x y))
  mul_zero := by rintro ⟨x⟩; exact (w.eq ..).mp (w.sound (mulZero x))
  zero_mul := by rintro ⟨x⟩; exact (w.eq ..).mp (w.sound (zeroMul x))
  mul_one := by rintro ⟨x⟩; exact (w.eq ..).mp (w.sound (mulOne x))
  one_mul := by
    rintro ⟨x⟩
    exact ((w.eq ..).mp (w.sound (mulComm one x))).trans ((w.eq ..).mp (w.sound (mulOne x)))
  left_distrib := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact (w.eq ..).mp (w.sound (mulAdd x y z))
  right_distrib := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact (w.eq ..).mp (w.sound (addMul x y z))
  nsmul := nsmulRec
instance : LE w.Num := ⟨fun x y => ∃ t, t+x=y⟩

theorem leVal (x y : Tm) : w.holds (le x y) ↔ w.val x ≤ w.val y := by
  let i := fresh (x.varFinset ∪ y.varFinset)
  have hx : i ∉ x.varFinset := fun h => lt_irrefl i (avoid (Finset.mem_union_left _ h))
  have hy : i ∉ y.varFinset := fun h => lt_irrefl i (avoid (Finset.mem_union_right _ h))
  constructor
  · intro h
    obtain ⟨t,e⟩ := (w.ex i (add (v i) x ≐ y)).mp h
    rw [Formula.inst, Formula.subst, subAdd, subV, idleTerm x i t hx, idleTerm y i t hy,
      FOL.single, Function.update_self] at e
    exact ⟨w.val t,(w.eq ..).mp e⟩
  · rintro ⟨⟨t⟩,e⟩
    exact w.elim (leIntro x y t) ((w.eq ..).mpr e)

open Classical in
noncomputable instance : LinearOrder w.Num where
  le_refl := by rintro ⟨x⟩; exact (w.leVal ..).mp (w.sound (leRefl x))
  le_trans := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ h k
    exact (w.leVal x z).mp (w.elim₂ (leTrans x y z) ((w.leVal ..).mpr h) ((w.leVal ..).mpr k))
  le_antisymm := by
    rintro ⟨x⟩ ⟨y⟩ h k
    exact (w.eq x y).mp (w.elim₂ (leAntisymm x y) ((w.leVal ..).mpr h) ((w.leVal ..).mpr k))
  le_total := by
    rintro ⟨x⟩ ⟨y⟩
    exact ((w.disj ..).mp (w.sound (leTotal x y))).imp (w.leVal ..).mp (w.leVal ..).mp
  toDecidableLE := Classical.decRel _

theorem ltVal (x y : Tm) : w.holds (lt x y) ↔ w.val x < w.val y := by
  rw [← not_le,← w.leVal,← w.neg]
  exact ⟨w.elim (ltNotLe ..), w.elim (notLeLt ..)⟩

theorem positiveMul {a b c : w.Num} (h : 0 < c) (k : a < b) : a*c < b*c := by
  obtain ⟨x,rfl⟩ := w.onto a
  obtain ⟨y,rfl⟩ := w.onto b
  obtain ⟨z,rfl⟩ := w.onto c
  exact (w.ltVal (mul x z) (mul y z)).mp
    (w.elim₂ (ltMul x y z) ((w.ltVal zero z).mpr h) ((w.ltVal ..).mpr k))

instance : IsStrictOrderedRing w.Num where
  add_le_add_left := by
    rintro ⟨x⟩ ⟨y⟩ h ⟨z⟩
    exact (w.leVal ..).mp (w.elim (leAdd x y z) ((w.leVal ..).mpr h))
  le_of_add_le_add_left := by
    rintro a b c h
    rw [add_comm a,add_comm a] at h
    obtain ⟨x,rfl⟩ := w.onto b
    obtain ⟨y,rfl⟩ := w.onto c
    obtain ⟨z,rfl⟩ := w.onto a
    exact (w.leVal ..).mp (w.elim (leCancel x y z) ((w.leVal ..).mpr h))
  zero_le_one := (w.leVal ..).mp (w.sound (zeroLe one))
  exists_pair_ne := ⟨w.val one,w.val zero,fun e => (w.neg _).mp (w.sound (neSucc zero)) ((w.eq ..).mpr e)⟩
  mul_lt_mul_of_pos_right _ h _ _ k := w.positiveMul h k
  mul_lt_mul_of_pos_left a h b c k := by rw [mul_comm a b,mul_comm a c]; exact w.positiveMul h k

theorem nn (a : w.Num) : 0 ≤ a := ⟨a,add_zero _⟩

theorem discrete (a b : w.Num) : a + 1 ≤ b ↔ a < b := by
  obtain ⟨x,rfl⟩ := w.onto a
  obtain ⟨y,rfl⟩ := w.onto b
  rw [← w.valSucc,← w.leVal,← w.ltVal]
  rfl

theorem diff {a b : w.Num} (h : a ≤ b) : ∃ t, a+t=b := by
  obtain ⟨t,e⟩ := h
  exact ⟨t,(add_comm ..).trans e⟩


open Function
def Sat (σ : Nat → Tm) (a : Formula) := w.holds (a.subst σ id)
def E (σ : Nat → Tm) (x : Tm) := w.val (x.subst σ)

theorem satId (a : Formula) : w.Sat v a ↔ w.holds a := by
  unfold Sat
  rw [show v = (Term.var : Nat → Tm) from rfl, unchanged]

variable (σ : Nat → Tm)

theorem satProof (d : D a) : w.Sat σ a := w.sound (RMLogic.parameters σ id d)

theorem satImp (a b : Formula) : w.Sat σ (a ⟹ b) ↔ (w.Sat σ a → w.Sat σ b) :=
  w.imp ..
theorem satNeg (a : Formula) : w.Sat σ a.neg ↔ ¬ w.Sat σ a := w.neg _
theorem satConj (a b : Formula) : w.Sat σ (a.conj b) ↔ w.Sat σ a ∧ w.Sat σ b := w.conj ..
theorem satEq (x y : Tm) : w.Sat σ (x ≐ y) ↔ w.E σ x = w.E σ y := w.eq ..
theorem satLe (x y : Tm) : w.Sat σ (le x y) ↔ w.E σ x ≤ w.E σ y :=
  (w.alpha (substLe x y σ)).trans (w.leVal ..)
theorem satLt (x y : Tm) : w.Sat σ (lt x y) ↔ w.E σ x < w.E σ y := by
  have h := substLe (succ x) y σ
  rw [subSucc] at h
  exact (w.alpha h).trans (w.ltVal ..)

theorem satInst (i : Nat) (t : Tm) (a : Formula) :
    w.Sat σ (a.inst i t) ↔ w.Sat (update σ i (t.subst σ)) a := by
  unfold Sat Formula.inst
  refine (w.alpha (substComp a (FOL.single i t) id σ id)).trans (w.alpha ?_)
  apply substCongr _ _ _ _ _ _ rfl _ (by intros; rfl)
  intro j _
  by_cases e : j = i <;> simp [FOL.single,e,Term.subst]

theorem satAll (i : Nat) (a : Formula) :
    w.Sat σ (.all i a) ↔ ∀ t, w.Sat (update σ i t) a := by
  let s := (a.fv.erase i).biUnion fun j => (σ j).varFinset
  let k := Formula.binder i s
  have hk : k ∉ s := by
    unfold k Formula.binder
    split
    · exact fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
    · assumption
  let f := update σ i (v k)
  change w.holds (.all k (a.subst f id)) ↔ _
  rw [w.all]
  apply forall_congr'
  intro t
  refine (w.alpha (substComp a f id (FOL.single k t) id)).trans (w.alpha ?_)
  apply substCongr _ _ _ _ _ _ rfl _ (by intros; rfl)
  intro j hj
  by_cases e : j = i
  · subst j
    simp [f,v,Term.subst,FOL.single]
  · have u : k ∉ (σ j).varFinset := fun h =>
      hk (Finset.mem_biUnion.mpr ⟨_,Finset.mem_erase.mpr ⟨e,hj⟩,h⟩)
    simp only [f,update_of_ne e,idleTerm _ _ t u]

theorem satEx (i : Nat) (a : Formula) :
    w.Sat σ (.ex i a) ↔ ∃ t, w.Sat (update σ i t) a := by
  simp [Formula.ex,w.satNeg,w.satAll]

theorem satInd (i : Nat) (a : Formula) (ha : Sigma1 a) (P : w.Num → Prop)
    (rep : ∀ t, w.Sat (update σ i t) a ↔ P (w.val t))
    (base : P 0) (step : ∀ n, P n → P (n+1)) (n : w.Num) : P n := by
  have mem : inductionInstance i a ∈ RCA0 := Or.inl (Or.inr ⟨i,a,ha,rfl⟩)
  have d : D (Formula.conj (a.inst i zero) (.all i (a ⟹ a.inst i (succ (v i)))) ⟹ .all i a) :=
    RMLogic.specializeClosure ⟨.premise _ mem⟩
  have h := w.satProof σ d
  rw [w.satImp,w.satConj,w.satAll,w.satAll,w.satInst,subZero,rep,w.valZero] at h
  obtain ⟨t,rfl⟩ := w.onto n
  apply (rep t).mp
  refine h ⟨base,?_⟩ t
  intro u
  rw [w.satImp,w.satInst,subSucc,subV,update_self,update_idem,rep,rep,w.valSucc]
  exact step _


open private tcong from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

theorem eUpd (x : Tm) (i : Nat) (t : Tm) (h : i ∉ x.varFinset) :
    w.E (update σ i t) x = w.E σ x := by
  unfold E
  exact congrArg w.val (tcong x (fun j hj => update_of_ne (fun (e : j = i) => h (e ▸ hj)) _ _))

theorem eV (i : Nat) : w.E σ (v i) = w.val (σ i) := rfl
theorem eZero : w.E σ zero = 0 := congrArg w.val (subZero σ)
theorem eOne : w.E σ one = 1 := congrArg w.val (congrArg succ (subZero σ))
theorem eAdd (x y : Tm) : w.E σ (add x y) = w.E σ x + w.E σ y := congrArg w.val (subAdd x y σ)
theorem eMul (x y : Tm) : w.E σ (mul x y) = w.E σ x * w.E σ y := congrArg w.val (subMul x y σ)
theorem eSucc (x : Tm) : w.E σ (succ x) = w.E σ x + 1 := w.valSucc _

theorem satBE (i : Nat) (t : Tm) (a : Formula) :
    w.Sat σ (boundedEx false i t a) ↔ ∃ u, w.val u ≤ w.E (update σ i u) t ∧
      w.Sat (update σ i u) a := by
  change w.Sat σ (.ex i (.conj (le (v i) t) a)) ↔ _
  simp only [w.satEx,w.satConj,w.satLe,w.eV,update_self]

theorem satBL (i : Nat) (t : Tm) (a : Formula) :
    w.Sat σ (boundedEx true i t a) ↔ ∃ u, w.val u < w.E (update σ i u) t ∧
      w.Sat (update σ i u) a := by
  change w.Sat σ (.ex i (.conj (lt (v i) t) a)) ↔ _
  simp only [w.satEx,w.satConj,w.satLt,w.eV,update_self]

theorem satBA (i : Nat) (t : Tm) (a : Formula) :
    w.Sat σ (boundedAll false i t a) ↔ ∀ u, w.val u ≤ w.E (update σ i u) t →
      w.Sat (update σ i u) a := by
  change w.Sat σ (.all i (le (v i) t ⟹ a)) ↔ _
  simp only [w.satAll,w.satImp,w.satLe,w.eV,update_self]

theorem satAL (i : Nat) (t : Tm) (a : Formula) :
    w.Sat σ (boundedAll true i t a) ↔ ∀ u, w.val u < w.E (update σ i u) t →
      w.Sat (update σ i u) a := by
  change w.Sat σ (.all i (lt (v i) t ⟹ a)) ↔ _
  simp only [w.satAll,w.satImp,w.satLt,w.eV,update_self]

theorem satDiv (u m q r : Tm) : w.Sat σ (division u m q r) ↔
    w.E σ u = w.E σ q * w.E σ m + w.E σ r ∧ w.E σ r < w.E σ m ∧
    w.E σ q ≤ w.E σ u ∧ w.E σ r ≤ w.E σ u := by
  simp only [division,w.satConj,w.satEq,w.satLe,w.satLt,w.eAdd,w.eMul]

def Rem (u m r : w.Num) : Prop := ∃ q, u = q*m+r ∧ r < m

theorem divRem (a m : w.Num) (hm : 0 < m) : ∃ r, w.Rem a m r := by
  obtain ⟨x,rfl⟩ := w.onto a
  obtain ⟨y,rfl⟩ := w.onto m
  have h := w.satProof (env x y y) divisionExists
  simp [divExists,w.satImp,w.satLt,w.satBE,w.satDiv,w.eV,w.eZero,env] at h
  obtain ⟨q,_,r,_,e,k,_⟩ := h hm
  exact ⟨_,w.val q,e,k⟩

theorem oneLe {a : w.Num} (h : 0 < a) : 1 ≤ a := by
  simpa using (w.discrete 0 a).mpr h

theorem leProd (a : w.Num) {m : w.Num} (hm : 0 < m) : a ≤ a*m := by
  simpa using mul_le_mul_of_nonneg_left (w.oneLe hm) (w.nn a)

theorem satRem (u m r : Tm) : w.Sat σ (residue u m r) ↔ w.Rem (w.E σ u) (w.E σ m) (w.E σ r) := by
  let i := fresh (u.varFinset ∪ m.varFinset ∪ r.varFinset)
  have hi : i ∉ u.varFinset ∪ m.varFinset ∪ r.varFinset := fun e => lt_irrefl i (avoid e)
  simp only [Finset.mem_union,not_or] at hi
  change w.Sat σ (boundedEx false i u (division u m (v i) r)) ↔ _
  simp only [w.satBE,w.satDiv,w.eV,update_self,w.eUpd σ u i _ hi.1.1,
    w.eUpd σ m i _ hi.1.2,w.eUpd σ r i _ hi.2]
  constructor
  · rintro ⟨q,_,e,k,_⟩
    exact ⟨_,e,k⟩
  · rintro ⟨q,e,k⟩
    obtain ⟨s,rfl⟩ := w.onto q
    have b := w.leProd (w.val s) (lt_of_le_of_lt (w.nn _) k)
    rw [e]
    have l := b.trans (le_add_of_nonneg_right (w.nn (w.E σ r)))
    exact ⟨s,l,rfl,k,l,le_add_of_nonneg_left (w.nn _)⟩

theorem satDvd (a m : Tm) : w.Sat σ (divides a m) ↔ w.E σ a ∣ w.E σ m := by
  let i := fresh (a.varFinset ∪ m.varFinset)
  have hi : i ∉ a.varFinset ∪ m.varFinset := fun e => lt_irrefl i (avoid e)
  simp only [Finset.mem_union,not_or] at hi
  change w.Sat σ (boundedEx false i m (mul a (v i) ≐ m)) ↔ _
  simp only [w.satBE,w.satEq,w.eMul,w.eV,update_self,w.eUpd σ a i _ hi.1,w.eUpd σ m i _ hi.2]
  constructor
  · rintro ⟨q,_,e⟩
    exact ⟨_,e.symm⟩
  · rintro ⟨q,e⟩
    rw [e]
    rcases (w.nn (w.E σ a)).eq_or_lt with h|h
    · exact ⟨zero,w.nn _,by rw [← h,zero_mul,zero_mul]⟩
    obtain ⟨s,rfl⟩ := w.onto q
    exact ⟨s,by rw [mul_comm]; exact w.leProd _ h,rfl⟩


def Cop (a m : w.Num) := ∀ g, g ≤ m → g ∣ a ∧ g ∣ m → g = 1
def Inv (a m : w.Num) := ∃ t, t < m ∧ w.Rem (t*a) m 1
def Mult (d n : w.Num) := ∀ i, i < n → i+1 ∣ d

theorem satCop (a m : Tm) : w.Sat σ (coprime a m) ↔ w.Cop (w.E σ a) (w.E σ m) := by
  let i := fresh (a.varFinset ∪ m.varFinset)
  have hi : i ∉ a.varFinset ∪ m.varFinset := fun e => lt_irrefl i (avoid e)
  simp only [Finset.mem_union,not_or] at hi
  change w.Sat σ (boundedAll false i m (.imp (.conj (divides (v i) a) (divides (v i) m)) (v i ≐ one))) ↔ _
  simp only [w.satBA,w.satImp,w.satConj,w.satDvd,w.satEq,w.eV,w.eOne,update_self,
    w.eUpd σ a i _ hi.1,w.eUpd σ m i _ hi.2]
  unfold Cop; rw [w.onto.forall]

theorem satInv (a m : Tm) : w.Sat σ (invertible a m) ↔ w.Inv (w.E σ a) (w.E σ m) := by
  let i := fresh (a.varFinset ∪ m.varFinset)
  have hi : i ∉ a.varFinset ∪ m.varFinset := fun e => lt_irrefl i (avoid e)
  simp only [Finset.mem_union,not_or] at hi
  change w.Sat σ (boundedEx true i m (residue (mul (v i) a) m one)) ↔ _
  simp only [w.satBL,w.satRem,w.eMul,w.eV,w.eOne,update_self,
    w.eUpd σ a i _ hi.1,w.eUpd σ m i _ hi.2]
  unfold Inv; rw [w.onto.exists]

theorem satMult (d n : Tm) : w.Sat σ (multiple d n) ↔ w.Mult (w.E σ d) (w.E σ n) := by
  let i := fresh (d.varFinset ∪ n.varFinset)
  have hi : i ∉ d.varFinset ∪ n.varFinset := fun e => lt_irrefl i (avoid e)
  simp only [Finset.mem_union,not_or] at hi
  change w.Sat σ (boundedAll true i n (divides (succ (v i)) d)) ↔ _
  simp only [w.satAL,w.satDvd,w.eSucc,w.eV,update_self,
    w.eUpd σ d i _ hi.1,w.eUpd σ n i _ hi.2]
  unfold Mult; rw [w.onto.forall]

def C (m a b : w.Num) := ∃ p q, a+p*m=b+q*m

section
variable {w : World} {a b c d m r : w.Num}

theorem C.refl (a : w.Num) : w.C m a a := ⟨0,0,rfl⟩
theorem C.symm (h : w.C m a b) : w.C m b a := by
  obtain ⟨p,q,e⟩ := h
  exact ⟨q,p,e.symm⟩

theorem C.trans (h : w.C m a b) (k : w.C m b c) : w.C m a c := by
  obtain ⟨p,q,e⟩ := h
  obtain ⟨s,t,f⟩ := k
  refine ⟨p+s,t+q,?_⟩
  rw [add_mul,add_mul,← add_assoc,e,add_right_comm,f,add_assoc]

theorem C.add (h : w.C m a b) (k : w.C m c d) : w.C m (a+c) (b+d) := by
  obtain ⟨p,q,e⟩ := h
  obtain ⟨s,t,f⟩ := k
  refine ⟨p+s,q+t,?_⟩
  rw [add_mul,add_mul,add_add_add_comm a, e,f,add_add_add_comm]

theorem C.scale (h : w.C m a b) (c : w.Num) : w.C m (c*a) (c*b) := by
  obtain ⟨p,q,e⟩ := h
  exact ⟨c*p,c*q,by rw [mul_assoc,mul_assoc,← mul_add,e,mul_add]⟩

theorem C.mul (h : w.C m a b) (k : w.C m c d) : w.C m (a*c) (b*d) :=
  (k.scale a).trans (by rw [mul_comm a,mul_comm b]; exact h.scale d)

theorem C.cancel (h : w.C m (a+c) (b+c)) : w.C m a b := by
  obtain ⟨p,q,e⟩ := h
  rw [add_right_comm a,add_right_comm b] at e
  exact ⟨p,q,add_right_cancel e⟩

theorem Rem.cong (h : w.Rem a m r) : w.C m a r := by
  obtain ⟨q,rfl,_⟩ := h
  exact ⟨0,q,by ring⟩

theorem Rem.lt (h : w.Rem a m r) : r < m := by
  obtain ⟨_,_,k⟩ := h
  exact k

theorem Rem.le (h : w.Rem a m r) : r ≤ a := by
  obtain ⟨_,rfl,_⟩ := h
  exact le_add_of_nonneg_left (w.nn _)

theorem C.small (h : w.C m a b) (ha : a < m) (hb : b < m) : a = b := by
  obtain ⟨p,q,e⟩ := h
  have pos := lt_of_le_of_lt (w.nn _) ha
  have aux (x y s t : w.Num) (hx : x < m) (f : x+s*m = y+t*m) : t ≤ s := by
    by_contra! g
    have k := mul_le_mul_of_nonneg_right ((w.discrete s t).mpr g) pos.le
    rw [add_mul,one_mul,add_comm] at k
    exact (not_lt_of_ge (k.trans (le_add_of_nonneg_left (w.nn y)))) (by
      rw [← f]; exact add_lt_add_left hx _)
  have he := le_antisymm (aux _ _ _ _ hb e.symm) (aux _ _ _ _ ha e)
  subst q
  exact add_right_cancel e

theorem C.rem (h : w.C m a r) (hr : r < m) : w.Rem a m r := by
  obtain ⟨s,k⟩ := w.divRem a m ((w.nn _).trans_lt hr)
  rwa [← (k.cong.symm.trans h).small k.lt hr]

theorem C.dvd (h : w.C m a 0) (hm : 0 < m) : m ∣ a := by
  obtain ⟨q,e,_⟩ := h.rem hm
  exact ⟨q,by rw [e,add_zero,mul_comm]⟩

theorem dvdC (h : m ∣ a) : w.C m a 0 := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨0,q,by ring⟩
end


def Att (a m r : w.Num) := ∃ t, t < m ∧ w.Rem (t*a) m r

private def test := Formula.conj (lt zero Z)
  (boundedEx true 3 Y (residue (mul (v 3) X) Y Z))

private def noneBelow := boundedAll true 2 (v 4) test.neg

private theorem noneD : Delta0 noneBelow :=
  .all true 2 (v 4) (by decide) (.neg (conjD (.cmp true _ _)
    (.ex true 3 Y (by decide) (residueD ..))))

private theorem satNone (t : Tm) :
    w.Sat (update σ 4 t) noneBelow ↔
    ∀ r, r < w.val t → ¬ (0 < r ∧ w.Att (w.val (σ 0)) (w.val (σ 1)) r) := by
  simp [noneBelow,test,w.satAL,w.satNeg,w.satConj,w.satLt,w.satBL,w.satRem,
    w.eMul,w.eZero,w.eV]
  simp [Att,w.onto.forall,w.onto.exists]

theorem least (a m : w.Num) (h : ∃ r, 0 < r ∧ w.Att a m r) :
    ∃ r, (0 < r ∧ w.Att a m r) ∧ ∀ s, s < r → ¬ (0 < s ∧ w.Att a m s) := by
  obtain ⟨x,rfl⟩ := w.onto a
  obtain ⟨y,rfl⟩ := w.onto m
  let P := fun r => 0 < r ∧ w.Att (w.val x) (w.val y) r
  let Q := fun n => ∀ r, r < n → ¬ P r
  by_contra bad
  have base : Q 0 := fun r hr => ((w.nn _).not_gt hr).elim
  have step (n : w.Num) (hn : Q n) : Q (n+1) := by
    intro r hr hp
    rcases (le_of_add_le_add_right ((w.discrete ..).mpr hr)).eq_or_lt with e|e
    · subst r
      exact bad ⟨n,hp,hn⟩
    exact hn r e hp
  obtain ⟨r,hp⟩ := h
  exact w.satInd (env x y y) 4 noneBelow ⟨[],_,noneD,rfl⟩ Q
    (w.satNone (env x y y)) base step (r+1) r ((w.discrete ..).mp le_rfl) hp

section
variable {w : World} {a b c d m r : w.Num}

theorem attOf (t : w.Num) (h : w.C m (t*a) r) (hr : r < m) : w.Att a m r := by
  obtain ⟨s,k⟩ := w.divRem t m ((w.nn _).trans_lt hr)
  exact ⟨s,k.lt,((k.cong.symm.mul (.refl a)).trans h).rem hr⟩

theorem subtractMultiple {s : w.Num} (h : w.Att a m r) (k : w.C m (c*a) b)
    (d : w.Num) (e : b = d*r + s) (l : s < m) : w.Att a m s := by
  obtain ⟨t,ht,ht'⟩ := h
  obtain ⟨u,hu⟩ := w.diff (w.oneLe ((w.nn _).trans_lt ht))
  apply attOf (c+u*d*t)
  rw [add_mul,mul_assoc (u*d)]
  refine (k.add (ht'.cong.scale (u*d))).trans ?_
  rw [e,show d*r+s+u*d*r = s+(d*r)*(1+u) by ring,hu]
  exact ⟨0,d*r,by ring⟩
  exact l
end


theorem invOfCop (a m : w.Num) (hm : 1 < m) (co : w.Cop a m) : w.Inv a m := by
  have pos := zero_lt_one.trans hm
  obtain ⟨s,k⟩ := w.divRem a m pos
  have hs : 0 < s := by
    rcases (w.nn s).eq_or_lt with e|e
    · subst s
      exact (hm.ne (co m le_rfl ⟨k.cong.dvd pos,dvd_refl _⟩).symm).elim
    exact e
  obtain ⟨r,⟨hr,att⟩,minimal⟩ := w.least a m
    ⟨s,hs,1,hm,by simpa using k⟩
  have ltR : r < m := by
    obtain ⟨_,_,e⟩ := att
    exact e.lt
  have aux (c b : w.Num) (h : w.C m (c*a) b) : r ∣ b := by
    obtain ⟨z,⟨d,e,l⟩⟩ := w.divRem b r hr
    rcases (w.nn z).eq_or_lt with u|u
    · exact ⟨d,by rw [e,← u,add_zero,mul_comm]⟩
    exact (minimal z l ⟨u,subtractMultiple att h d e (l.trans ltR)⟩).elim
  have eq := co r ltR.le ⟨aux 1 a (by rw [one_mul]; exact .refl _),
    aux 0 m (by rw [zero_mul]; exact (dvdC (dvd_refl _)).symm)⟩
  subst r
  exact att

private def large (n : Tm) : Formula :=
  .ex 4 (.conj (lt (succ (add Y (v 3))) (v 4)) (multiple (v 4) n))

private theorem satLarge (n : Tm) (h : 4 ∉ n.varFinset) :
    w.Sat σ (large n) ↔ ∃ d, w.val (σ 1) + w.val (σ 3) + 1 < d ∧ w.Mult d (w.E σ n) := by
  simp only [large,w.satEx,w.satConj,w.satLt,w.satMult,w.eSucc,w.eAdd,w.eV,
    update_self,w.eUpd σ n 4 _ h]
  simp [w.onto.exists]

theorem common (b x : w.Num) : ∃ d, b < d ∧ w.Mult d x := by
  -- first produce a bound of b+0+1
  obtain ⟨t,rfl⟩ := w.onto b
  let f := fun i : Nat => if i = 1 then t else (zero : Tm)
  let P := fun n => ∃ d, w.val t + 0 + 1 < d ∧ w.Mult d n
  have d : Sigma1 (large X) :=
    ⟨[4],_,conjD (.cmp true _ _) (multipleD (v 4) X),rfl⟩
  have rep (u : Tm) : w.Sat (update f 0 u) (large X) ↔ P (w.val u) := by
    rw [w.satLarge _ X (by decide)]
    simp [w.eV,P,f]
  have base : P 0 :=
    ⟨_,(w.discrete _ _).mp le_rfl,fun i h => ((w.nn i).not_gt h).elim⟩
  have step (n : w.Num) (h : P n) : P (n+1) := by
    obtain ⟨d,hd,k⟩ := h
    refine ⟨d*(n+1),hd.trans_le (w.leProd _ (add_pos_of_nonneg_of_pos (w.nn n) zero_lt_one)),?_⟩
    intro i hi
    rcases (le_of_add_le_add_right ((w.discrete ..).mpr hi)).eq_or_lt with e|e
    · subst i; exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (k i e) _
  obtain ⟨d,hd,k⟩ := w.satInd f 0 (large X) d P rep base step x
  exact ⟨d,(by simpa using (w.discrete (w.val t + 0) _).mp hd.le),k⟩

theorem satSuitable : w.Sat σ suitable ↔
    w.val (σ 1)+w.val (σ 3)+1 < w.val (σ 4) ∧ w.Mult (w.val (σ 4)) (w.val (σ 0)+1) := by
  simp only [suitable,w.satConj,w.satLt,w.satMult,w.eV,w.eAdd,w.eSucc]

end World
end Henkin

open Henkin

theorem inverse : Expected.inverse := by
  apply complete
  intro w
  rw [← w.satId]
  simp only [w.satImp,w.satLt,w.eZero,w.eOne,w.satCop,w.satInv]
  exact fun _ => w.invOfCop _ _

theorem suitableExists : D (.ex 4 suitable) := by
  apply complete
  intro w
  rw [← w.satId,w.satEx]
  simp [w.satSuitable]
  obtain ⟨d,h,k⟩ := w.common (w.val Y + w.val (v 3) + 1) (w.val X + 1)
  obtain ⟨s,rfl⟩ := w.onto d
  exact ⟨s,h,k⟩


namespace Henkin.World

variable (w : World)

def md (i d : w.Num) := 1+(i+1)*d
def Good (l b x d : w.Num) := b+x+1 < d ∧ w.Mult d (l+1)

section
variable {w : World} {l b x d i j g m a : w.Num}

theorem Good.pos (h : w.Good l b x d) : 1 < d :=
  (le_add_of_nonneg_left (w.nn _)).trans_lt h.1

theorem mdPos (i d : w.Num) : 0 < w.md i d :=
  add_pos_of_pos_of_nonneg zero_lt_one (w.nn _)

theorem mdLarge (i d : w.Num) : d < w.md i d := by
  unfold md
  rw [← w.discrete, add_comm 1]
  have k : d ≤ (i+1)*d := by
    rw [mul_comm]
    exact w.leProd d (add_pos_of_nonneg_of_pos (w.nn i) zero_lt_one)
  exact add_le_add_left k 1

theorem dvdPos (h : g ∣ a) (ha : 0 < a) : 0 < g := by
  rcases (w.nn g).eq_or_lt with e|e
  · rw [← e,zero_dvd_iff] at h
    exact (ha.ne h.symm).elim
  exact e

theorem mdCoprime (h : g ∣ w.md i d) (k : g ∣ d) : g = 1 := by
  have pos := dvdPos h (mdPos ..)
  rcases (w.oneLe pos).eq_or_lt with e|e
  · exact e.symm
  have f : w.C g (1+(i+1)*d) (0+(i+1)*d) := by
    rw [zero_add]
    exact (dvdC h).trans (dvdC (dvd_mul_of_dvd_right k _)).symm
  exact (one_ne_zero (f.cancel.small e pos)).elim

theorem Good.coprime (h : w.Good l b x d) (hij : i < j) (hj : j ≤ l) :
    w.Cop (w.md i d) (w.md j d) := by
  intro g _ hg
  have pos := dvdPos hg.1 (mdPos ..)
  obtain ⟨s,hs⟩ := w.diff ((w.discrete ..).mpr hij)
  have dj : s < l+1 := by
    have sl : s ≤ l := (le_add_of_nonneg_left (w.nn (i+1))).trans (hs.le.trans hj)
    exact sl.trans_lt ((w.discrete ..).mp le_rfl)
  have eq : w.md j d = (s+1)*d + w.md i d := by
    rw [← hs]; unfold md; ring
  have f : w.C g ((s+1)*d + w.md i d) (0 + w.md i d) := by
    rw [← eq,zero_add]
    exact (dvdC hg.2).trans (dvdC hg.1).symm
  have gg : g ∣ d*d := dvd_trans (f.cancel.dvd pos) (mul_dvd_mul_right (h.2 s dj) d)
  have k : g ∣ d+(i+1)*(d*d) := by
    rw [show d+(i+1)*(d*d) = d*w.md i d by unfold md; ring]
    exact dvd_mul_of_dvd_right hg.1 _
  have e : w.C g (d+(i+1)*(d*d)) (0+(i+1)*(d*d)) := by
    rw [zero_add]
    exact (dvdC k).trans (dvdC (dvd_mul_of_dvd_right gg _)).symm
  exact mdCoprime hg.1 (e.cancel.dvd pos)

theorem Inv.mul {b : w.Num} (h : w.Inv a m) (k : w.Inv b m) : w.Inv (a*b) m := by
  obtain ⟨s,_,hs⟩ := h
  obtain ⟨t,_,ht⟩ := k
  apply attOf (s*t) _ hs.lt
  rw [show s*t*(a*b) = s*a*(t*b) by ring]
  simpa using hs.cong.mul ht.cong

theorem adjust (h : w.Inv a m) (b : w.Num) (hx : x < m) :
    ∃ t, w.Rem (b+a*t) m x := by
  obtain ⟨s,_,hs⟩ := h
  obtain ⟨u,e⟩ := w.diff (w.oneLe ((w.nn _).trans_lt hx))
  refine ⟨s*(x+u*b),C.rem ?_ hx⟩
  have k := (C.refl b).add (hs.cong.scale (x+u*b))
  rw [show b+a*(s*(x+u*b)) = b+(x+u*b)*(s*a) by ring]
  apply k.trans
  rw [show b+(x+u*b)*1 = x+b*(1+u) by ring,e]
  exact ⟨0,b,by ring⟩
end

theorem eMod (σ : Nat → Tm) (i d : Tm) :
    w.E σ (modulus i d) = w.md (w.E σ i) (w.E σ d) := by
  simp only [modulus,w.eAdd,w.eMul,w.eSucc,w.eOne,md]

end Henkin.World

theorem moduli : Expected.moduli := by
  refine ⟨suitableExists,complete _ ?_⟩
  intro w
  rw [← w.satId]
  simp only [w.satImp,w.satSuitable,w.satLt,w.satLe,w.satCop,w.eMod,w.eV]
  exact fun h => World.Good.coprime h


namespace Henkin.World
variable (w : World)

def Fit (l b d x D' B i : w.Num) :=
  (i < l → ∀ r, r ≤ b → w.Rem b (w.md i d) r → w.Rem B (w.md i D') r) ∧
  (i = l → w.Rem B (w.md i D') x)

def State (l b d x D' j B M : w.Num) :=
  (∀ i, i < j → w.Fit l b d x D' B i) ∧ 0 < M ∧
  (∀ i, i < j → w.md i D' ∣ M) ∧
  (∀ i, i ≤ l → j ≤ i → w.Inv M (w.md i D'))

theorem satState (σ : Nat → Tm) : w.Sat σ simultaneous ↔
    w.State (w.val (σ 0)) (w.val (σ 1)) (w.val (σ 2)) (w.val (σ 3))
      (w.val (σ 4)) (w.val (σ 5)) (w.val (σ 6)) (w.val (σ 7)) := by
  simp [simultaneous,fitted,read,w.satConj,w.satAL,w.satBA,w.satImp,w.satLt,w.satLe,
    w.satEq,w.satRem,w.satInv,w.satDvd,w.eMod,w.eV,w.eZero,State,Fit,w.onto.forall]

private def stages := Formula.ex 6 (.ex 7 (le (v 5) (succ X) ⟹ simultaneous))

private theorem stageSigma : Sigma1 stages :=
  ⟨[6,7],_,.imp (.cmp false (v 5) (succ X)) simultaneousD,rfl⟩

def Stage (l b d x D' j : w.Num) :=
  ∃ B M, j ≤ l+1 → w.State l b d x D' j B M

private theorem satStage (σ : Nat → Tm) (t : Tm) : w.Sat (Function.update σ 5 t) stages ↔
    w.Stage (w.val (σ 0)) (w.val (σ 1)) (w.val (σ 2)) (w.val (σ 3)) (w.val (σ 4)) (w.val t) := by
  simp [stages,w.satEx,w.satImp,w.satLe,w.satState,w.eSucc,w.eV,Stage,w.onto.exists]

section
variable {w : World} {l b d x D' j B M i m a r : w.Num}

theorem Rem.preserve (h : w.Rem a m r) (e : m ∣ M) (t : w.Num) : w.Rem (a+M*t) m r := by
  have k := h.cong.add (dvdC (dvd_mul_of_dvd_left e t))
  rw [add_zero] at k
  exact k.rem h.lt

theorem Fit.preserve (h : w.Fit l b d x D' B i) (e : w.md i D' ∣ M) (t : w.Num) :
    w.Fit l b d x D' (B+M*t) i :=
  ⟨fun hi _ k u => (h.1 hi _ k u).preserve e t, fun hi => (h.2 hi).preserve e t⟩

theorem Good.initial (h : w.Good l b x D') (d : w.Num) : w.Stage l b d x D' 0 := by
  refine ⟨0,1,fun _ => ⟨fun i k => ((w.nn i).not_gt k).elim,zero_lt_one,
    fun i k => ((w.nn i).not_gt k).elim,?_⟩⟩
  intro i _ _
  have k := h.pos.trans (mdLarge i D')
  exact ⟨1,k,0,by simp,k⟩

theorem Good.fit (h : w.Good l b x D') (hj : j ≤ l) (k : w.Inv M (w.md j D')) (B d : w.Num) :
    ∃ t, w.Fit l b d x D' (B+M*t) j := by
  have bnd : b+x < w.md j D' :=
    (lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) h.1).trans (mdLarge ..)
  rcases hj.eq_or_lt with e|e
  · obtain ⟨t,f⟩ := adjust k B ((le_add_of_nonneg_left (w.nn b)).trans_lt bnd)
    exact ⟨t,fun u => (u.ne e).elim,fun _ => f⟩
  obtain ⟨r,hr⟩ := w.divRem b (w.md j d) (mdPos ..)
  obtain ⟨t,f⟩ := adjust k B (hr.le.trans_lt ((le_add_of_nonneg_right (w.nn x)).trans_lt bnd))
  refine ⟨t,fun _ s _ hs => ?_,fun u => (e.ne u).elim⟩
  rwa [(hs.cong.symm.trans hr.cong).small hs.lt hr.lt]

theorem Good.next (h : w.Good l b x D') (k : w.Stage l b d x D' j) : w.Stage l b d x D' (j+1) := by
  by_cases e : j+1 ≤ l+1
  · have hj : j ≤ l := le_of_add_le_add_right e
    obtain ⟨B,M,s⟩ := k
    obtain ⟨fit,pos,dvd,inv⟩ := s (hj.trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨t,ht⟩ := h.fit hj (inv j hj le_rfl) B d
    refine ⟨B+M*t,M*w.md j D',fun _ => ⟨?_,mul_pos pos (mdPos ..),?_,?_⟩⟩
    · intro i hi
      rcases (le_of_add_le_add_right ((w.discrete ..).mpr hi)).eq_or_lt with f|f
      · rwa [f]
      exact (fit i f).preserve (dvd i f) t
    · intro i hi
      rcases (le_of_add_le_add_right ((w.discrete ..).mpr hi)).eq_or_lt with f|f
      · rw [f]; exact dvd_mul_left ..
      exact dvd_mul_of_dvd_left (dvd i f) _
    · intro i hi g
      have ltji := (w.discrete ..).mp g
      exact (inv i hi ltji.le).mul (w.invOfCop _ _ (h.pos.trans (mdLarge ..)) (h.coprime ltji hi))
  exact ⟨0,0,fun f => (e f).elim⟩
end


theorem allStages (σ : Nat → Tm)
    (h : w.Good (w.val (σ 0)) (w.val (σ 1)) (w.val (σ 3)) (w.val (σ 4))) (j : w.Num) :
    w.Stage (w.val (σ 0)) (w.val (σ 1)) (w.val (σ 2)) (w.val (σ 3)) (w.val (σ 4)) j :=
  w.satInd σ 5 stages stageSigma _ (w.satStage σ) (h.initial _) (fun _ => h.next) j

theorem satAgrees (σ : Nat → Tm) :
    w.Sat σ (agrees X Y Z (v 6) (v 4)) ↔
    ∀ i, i < w.val (σ 0) → ∀ r, r ≤ w.val (σ 1) →
      w.Rem (w.val (σ 1)) (w.md i (w.val (σ 2))) r →
      w.Rem (w.val (σ 6)) (w.md i (w.val (σ 4))) r := by
  have h : fresh ((v 0).varFinset ∪ (v 1).varFinset ∪ (v 2).varFinset ∪
    (v 6).varFinset ∪ (v 4).varFinset) = 7 := by decide
  unfold agrees
  rw [h]
  simp [w.satAL,w.satBA,w.satImp,read,w.satRem,w.eMod,w.eV,w.onto.forall]

end Henkin.World

theorem residues : Expected.residues := by
  apply complete
  intro w
  rw [← w.satId]
  simp [w.satImp,w.satSuitable,w.satLe,w.eV,w.eSucc,w.satEx,w.satState]
  intro h g k
  obtain ⟨B,M,f⟩ := w.allStages v ⟨h,g⟩ (w.val (v 5))
  obtain ⟨s,rfl⟩ := w.onto B
  obtain ⟨t,rfl⟩ := w.onto M
  exact ⟨s,t,f k⟩

theorem append : Expected.append := by
  apply complete
  intro w
  rw [← w.satId]
  simp [w.satEx,w.satConj,w.satSuitable,w.satAgrees,read,w.satRem,w.eMod,w.eV]
  obtain ⟨d,h,k⟩ := w.common (w.val Y + w.val (v 3) + 1) (w.val X + 1)
  obtain ⟨s,rfl⟩ := w.onto d
  let σ := Function.update v 4 s
  have good : w.Good (w.val (σ 0)) (w.val (σ 1)) (w.val (σ 3)) (w.val (σ 4)) := ⟨h,k⟩
  obtain ⟨B,M,f⟩ := w.allStages σ good (w.val X + 1)
  obtain ⟨t,rfl⟩ := w.onto B
  have fit := (f le_rfl).1
  have l : w.val X < w.val X + 1 := (w.discrete ..).mp le_rfl
  refine ⟨s,⟨h,k⟩,t,?_,(fit _ l).2 rfl⟩
  intro i hi
  exact (fit _ (hi.trans l)).1 hi

end PC2D1.FND05.RMRecords
