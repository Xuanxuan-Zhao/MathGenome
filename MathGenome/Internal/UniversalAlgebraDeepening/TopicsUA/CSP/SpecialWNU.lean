import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.OperationIdentities

/-! A regular tree of copies of a WNU term yields a special WNU term on a
finite carrier. -/

namespace TopicsUA.CSP

open UniversalAlgebra Function

universe s u

variable {A : Type u} {S : Signature.{s}} {n : Nat}

/-- The factorial iterate of a finite endomap fixes every point in its image. -/
private theorem factorialIterate_idempotent [Fintype A] (f : A → A) (x : A) :
    let N := (Fintype.card A).factorial
    f^[N] (f^[N] x) = f^[N] x := by
  let c := Fintype.card A
  let N := c.factorial
  change f^[N] (f^[N] x) = f^[N] x
  obtain ⟨i, j, hij, heq⟩ :
      ∃ i j : Fin (c + 1), i < j ∧ f^[i.val] x = f^[j.val] x := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (c + 1) => f^[i.val] x) (by simp [c])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hgt, heq.symm⟩
  have hij' : i.val < j.val := hij
  have hj : j.val ≤ c := Nat.lt_succ_iff.mp j.isLt
  have hi : i.val ≤ N := (hij'.le.trans hj).trans (Nat.self_le_factorial c)
  have hp : IsPeriodicPt f (j.val - i.val) (f^[i.val] x) := by
    change f^[j.val - i.val] (f^[i.val] x) = f^[i.val] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hij'.le]
    exact heq.symm
  have hd : j.val - i.val ∣ N := Nat.dvd_factorial (by omega) (by omega)
  have h := (hp.trans_dvd hd).apply_iterate (N - i.val)
  rwa [← iterate_add_apply, Nat.sub_add_cancel hi] at h

/-- At a successor depth, label each variable by its branch and its slot within
that branch. -/
private def treeSlots (n k : Nat) : Fin n × Fin (n ^ k) ≃ Fin (n ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr Nat.pow_succ'.symm)

private def treeTerm (t : Term S (Fin n)) : (k : Nat) → Term S (Fin (n ^ k))
  | 0 => .var 0
  | k + 1 => t.subst (fun i => (treeTerm t k).rename (fun j => treeSlots n k (i, j)))

private theorem eval_treeTerm_succ (M : Algebra S A) (t : Term S (Fin n)) (k : Nat)
    (a : Fin (n ^ (k + 1)) → A) :
    (treeTerm t (k + 1)).eval M a =
      t.eval M (fun i => (treeTerm t k).eval M (fun j => a (treeSlots n k (i, j)))) := by
  rw [treeTerm, Term.eval_subst]
  change t.eval M (fun i => ((treeTerm t k).rename (fun j => treeSlots n k (i, j))).eval M a) = _
  simp only [Term.eval_rename, Function.comp_def]

private theorem eval_treeTerm_diag (M : Algebra S A) (t : Term S (Fin n))
    (ht : IsWNU (fun a => t.eval M a)) (k : Nat) (x : A) :
    (treeTerm t k).eval M (fun _ => x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [eval_treeTerm_succ, ih] using ht.2.1.2 x

private theorem oneException_same (i : Fin n) (x y : A) :
    oneException i x y i = y := ite_eq_left rfl

private theorem oneException_ne (i j : Fin n) (x y : A) (h : j ≠ i) :
    oneException i x y j = x := ite_eq_right h

private theorem eval_treeTerm_oneException (M : Algebra S A) (t : Term S (Fin n))
    (ht : IsWNU (fun a => t.eval M a)) (base : Fin n) (k : Nat) (i : Fin (n ^ k))
    (x y : A) :
    (treeTerm t k).eval M (oneException i x y) =
      (fun z => t.eval M (oneException base x z))^[k] y := by
  induction k with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact oneException_same (0 : Fin (n ^ 0)) x y
  | succ k ih =>
    obtain ⟨⟨branch, slot⟩, rfl⟩ := (treeSlots n k).surjective i
    let phi (z : A) := t.eval M (oneException base x z)
    change _ = phi^[k + 1] y
    rw [eval_treeTerm_succ, iterate_succ_apply']
    have hargs :
        (fun j => (treeTerm t k).eval M
          (fun l => oneException (treeSlots n k (branch, slot)) x y (treeSlots n k (j, l)))) =
        oneException branch x (phi^[k] y) := by
      funext j
      by_cases hj : j = branch
      · subst j
        have hslot : (fun l => oneException (treeSlots n k (branch, slot)) x y
            (treeSlots n k (branch, l))) = oneException slot x y := by
          funext l
          by_cases hl : l = slot
          · subst l
            rw [oneException_same, oneException_same]
          · have hne : treeSlots n k (branch, l) ≠ treeSlots n k (branch, slot) :=
              fun h => hl (congrArg Prod.snd ((treeSlots n k).injective h))
            rw [oneException_ne _ _ _ _ hne, oneException_ne _ _ _ _ hl]
        rw [hslot, oneException_same]
        exact ih slot
      · have hconstant : (fun l => oneException (treeSlots n k (branch, slot)) x y
            (treeSlots n k (j, l))) = fun _ => x := by
          funext l
          apply oneException_ne
          exact fun h => hj (congrArg Prod.fst ((treeSlots n k).injective h))
        rw [hconstant, oneException_ne _ _ _ _ hj]
        exact eval_treeTerm_diag M t ht k x
    rw [hargs]
    exact ht.2.2 x _ branch base

/-- In a finite idempotent algebra, a WNU term gives a special WNU term
of at least the same arity, with odd arity preserved. The WNU hypothesis
supplies the diagonal idempotence used in the construction. -/
theorem exists_specialWNUTerm {A : Type u} [Finite A] [Nonempty A]
    {S : Signature.{s}} (M : Algebra S A) {n : Nat} (t : Term S (Fin n))
    (_hM : ∀ (σ : S.Symbol) (x : A), M.op σ (fun _ => x) = x)
    (ht : IsWNU (fun a => t.eval M a)) :
    ∃ (m : Nat) (w : Term S (Fin m)),
      n ≤ m ∧ (Odd n → Odd m) ∧ IsSpecialWNU (fun a => w.eval M a) := by
  classical
  let _ := Fintype.ofFinite A
  let N := (Fintype.card A).factorial
  let base : Fin n := ⟨0, ht.2.1.1⟩
  have hle : n ≤ n ^ N := by
    simpa only [pow_one] using Nat.pow_le_pow_right ht.2.1.1 (Nat.factorial_pos _)
  let w := treeTerm t N
  have heval (i : Fin (n ^ N)) (x y : A) :
      w.eval M (oneException i x y) =
        (fun z => t.eval M (oneException base x z))^[N] y :=
    eval_treeTerm_oneException M t ht base N i x y
  refine ⟨n ^ N, w, hle, fun h => h.pow, ?_, ?_⟩
  · exact ⟨ht.1.trans hle, ⟨ht.2.1.1.trans_le hle, eval_treeTerm_diag M t ht N⟩,
      fun x y i j => (heval i x y).trans (heval j x y).symm⟩
  · intro i x y
    change w.eval M (oneException i x (w.eval M (oneException i x y))) =
      w.eval M (oneException i x y)
    simp only [heval]
    exact factorialIterate_idempotent (fun z => t.eval M (oneException base x z)) y

/-- Normalize a WNU operation using a term over that operation alone. -/
theorem exists_specialWNUTerm_oneOperation {A : Type u} [Finite A] [Nonempty A]
    {n : Nat} (f : (Fin n → A) → A) (hf : IsWNU f) :
    ∃ (m : Nat) (w : Term (oneOperationSignature n) (Fin m)),
      n ≤ m ∧ (Odd n → Odd m) ∧ IsSpecialWNU (fun a => w.eval (oneOperationAlgebra f) a) := by
  let t : Term (oneOperationSignature n) (Fin n) := .app () .var
  have heval (a : Fin n → A) : t.eval (oneOperationAlgebra f) a = f a := rfl
  exact exists_specialWNUTerm (oneOperationAlgebra f) t (fun _ x => hf.2.1.2 x)
    (by simpa only [heval] using hf)

end TopicsUA.CSP
