import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Absorption

/-! Normalizing binary terms while preserving absorption (SA10). -/

namespace TopicsUA.CSP

open UniversalAlgebra
open Function

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v}

/-- The two identities of a normalized binary term. -/
def IsNormalizedBinaryTerm (M : Algebra S A) (t : Term S (Fin 2)) : Prop :=
  ∀ x y : A, let z := t.eval M ![x, y]
    t.eval M ![x, z] = z ∧ t.eval M ![z, x] = z

/-- A finite family of self-maps of a finite set has a common positive idempotent power. -/
private theorem exists_idempotent_iterate [Finite A] (f : A → A → A) :
    ∃ n : ℕ, 0 < n ∧ ∀ x y, (f x)^[n] ((f x)^[n] y) = (f x)^[n] y := by
  let powers : ℕ → A → A → A := fun k x => (f x)^[k]
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ powers i = powers j := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite powers
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hlt, heq.symm⟩
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hid : i + d = j := Nat.add_sub_of_le hij.le
  have hstep (x y : A) (n : ℕ) (hn : i ≤ n) :
      (f x)^[n + d] y = (f x)^[n] y := by
    let k := n - i
    have hnk : n = k + i := (Nat.sub_add_cancel hn).symm
    rw [hnk, Nat.add_assoc, hid, iterate_add_apply, iterate_add_apply]
    exact congrArg (fun p : A → A → A => (f x)^[k] (p x y)) heq.symm
  let n := (i + 1) * d
  have hin : i + 1 ≤ n := Nat.le_mul_of_pos_right _ hd
  have hperiod (x y : A) (k : ℕ) : (f x)^[n + k * d] y = (f x)^[n] y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hstep x y _ (by omega), ih]
  refine ⟨n, by omega, fun x y => ?_⟩
  rw [← iterate_add_apply]
  exact hperiod x y (i + 1)

private def substituteBinaryTerm (t p q : Term S (Fin 2)) : Term S (Fin 2) :=
  t.subst ![p, q]

@[simp] private theorem eval_substituteBinaryTerm (M : Algebra S B)
    (t p q : Term S (Fin 2)) (x y : B) :
    (substituteBinaryTerm t p q).eval M ![x, y] =
      t.eval M ![p.eval M ![x, y], q.eval M ![x, y]] := by
  rw [substituteBinaryTerm, Term.eval_subst]
  congr 1
  exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

private def iterateBinaryTerm (t : Term S (Fin 2)) : ℕ → Term S (Fin 2)
  | 0 => .var 1
  | n + 1 => substituteBinaryTerm t (.var 0) (iterateBinaryTerm t n)

@[simp] private theorem eval_iterateBinaryTerm (M : Algebra S B)
    (t : Term S (Fin 2)) (n : ℕ) (x y : B) :
    (iterateBinaryTerm t n).eval M ![x, y] = (fun a => t.eval M ![x, a])^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateBinaryTerm, eval_substituteBinaryTerm, iterate_succ_apply', ih]
    rfl

private def nestedBinaryTerm (t : Term S (Fin 2)) : Term S (Fin 2) :=
  substituteBinaryTerm t (.var 0) (substituteBinaryTerm t (.var 1) (.var 0))

@[simp] private theorem eval_nestedBinaryTerm (M : Algebra S B)
    (t : Term S (Fin 2)) (x y : B) :
    (nestedBinaryTerm t).eval M ![x, y] = t.eval M ![x, t.eval M ![y, x]] := by
  rw [nestedBinaryTerm, eval_substituteBinaryTerm, eval_substituteBinaryTerm]
  rfl

private theorem absorbsWith_iff_binary {M : Algebra S B} {K : Set B} {t : Term S (Fin 2)} :
    AbsorbsWith M K t ↔ ∀ x y, x ∈ K ∨ y ∈ K → t.eval M ![x, y] ∈ K := by
  constructor
  · intro h x y hmem
    rcases hmem with hx | hy
    · exact h.2 1 ![x, y] (by simpa [Fin.forall_fin_two] using hx)
    · exact h.2 0 ![x, y] (by simpa [Fin.forall_fin_two] using hy)
  · intro h
    refine ⟨by decide, fun i a ha => ?_⟩
    have ha' : ![a 0, a 1] = a := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [← ha']
    apply h
    by_cases hi : i = 0
    · exact Or.inr (ha 1 (by simp [hi]))
    · exact Or.inl (ha 0 (Ne.symm hi))

private theorem absorbsWith_iterateBinaryTerm {M : Algebra S B} {K : Set B}
    {t : Term S (Fin 2)} (ht : AbsorbsWith M K t) {n : ℕ} (hn : 0 < n) :
    AbsorbsWith M K (iterateBinaryTerm t n) := by
  have h := absorbsWith_iff_binary.mp ht
  apply absorbsWith_iff_binary.mpr
  intro x y hmem
  rw [eval_iterateBinaryTerm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => exact h x y hmem
  | succ m ih =>
    rw [iterate_succ_apply']
    exact h _ _ (.inr ih)

private theorem absorbsWith_nestedBinaryTerm {M : Algebra S B} {K : Set B}
    {t : Term S (Fin 2)} (ht : AbsorbsWith M K t) :
    AbsorbsWith M K (nestedBinaryTerm t) := by
  have h := absorbsWith_iff_binary.mp ht
  apply absorbsWith_iff_binary.mpr
  intro x y hmem
  rw [eval_nestedBinaryTerm]
  exact h _ _ (.inr (h y x hmem.symm))

private theorem eval_diagonal_of_op_diagonal {M : Algebra S A}
    (hM : ∀ (σ : S.Symbol) (a : A), M.op σ (fun _ => a) = a)
    (t : Term S (Fin 2)) (a : A) : t.eval M (fun _ => a) = a := by
  induction t with
  | var i => rfl
  | app σ children ih =>
    rw [Term.eval_app, funext ih]
    exact hM σ a

/-- A single normalized term preserves all absorptions witnessed by the original term,
both on the ambient algebra and on any of its induced subalgebras. -/
theorem normalize_binary_term [Finite A] {M : Algebra S A}
    (hM : ∀ (σ : S.Symbol) (a : A), M.op σ (fun _ => a) = a) (t : Term S (Fin 2)) :
    ∃ p : Term S (Fin 2),
      IsNormalizedBinaryTerm M p ∧
      (∀ K : Set A, AbsorbsWith M K t → AbsorbsWith M K p) ∧
      ∀ (H : Set A) (hH : IsSubuniverse M H) (K : Set H),
        AbsorbsWith hH.algebra K t → AbsorbsWith hH.algebra K p := by
  obtain ⟨n, hn, hnIdem⟩ := exists_idempotent_iterate (fun x y => t.eval M ![x, y])
  let f := iterateBinaryTerm t n
  let g := nestedBinaryTerm f
  have hf (x y : A) : f.eval M ![x, f.eval M ![x, y]] = f.eval M ![x, y] := by
    simpa only [f, eval_iterateBinaryTerm] using hnIdem x y
  have hdiag (q : Term S (Fin 2)) (a : A) : q.eval M ![a, a] = a := by
    have he : ![a, a] = (fun _ : Fin 2 => a) :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [he, eval_diagonal_of_op_diagonal hM]
  have hg (x y : A) : g.eval M ![g.eval M ![x, y], x] = g.eval M ![x, y] := by
    simp only [g, eval_nestedBinaryTerm, hf, hdiag]
  obtain ⟨m, hm, hmIdem⟩ := exists_idempotent_iterate (fun x y => g.eval M ![x, y])
  let p := iterateBinaryTerm g m
  have hp (x y : A) : p.eval M ![x, y] = (fun a => g.eval M ![x, a])^[m] y :=
    eval_iterateBinaryTerm M g m x y
  have hpreserve {C : Type u} {N : Algebra S C} {K : Set C} (ht : AbsorbsWith N K t) :
      AbsorbsWith N K p :=
    absorbsWith_iterateBinaryTerm
      (absorbsWith_nestedBinaryTerm (absorbsWith_iterateBinaryTerm ht hn)) hm
  refine ⟨p, ?_, fun _ ht => hpreserve ht, fun _ _ _ ht => hpreserve ht⟩
  intro x y
  dsimp only
  simp only [hp]
  refine ⟨hmIdem x y, ?_⟩
  let z := (fun a => g.eval M ![x, a])^[m] y
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hz : g.eval M ![z, x] = z := by
    have hz' : z = g.eval M ![x, (fun a => g.eval M ![x, a])^[k] y] := by
      simp only [z, hk, iterate_succ_apply']
    rw [hz']
    exact hg x _
  change (fun a => g.eval M ![z, a])^[m] x = z
  rw [hk, iterate_succ_apply]
  rw [hz]
  exact iterate_fixed (f := fun a => g.eval M ![z, a]) (hdiag g z) k

end TopicsUA.CSP
