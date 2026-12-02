import Mathlib.Data.Fintype.Card
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.FullBridgePolynomialContext
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.OperationIdentities
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.LocalPolynomials

/-! Polynomial context independence and bijective translations for V201. -/

namespace TopicsUA.CSP.Bridges

open UniversalAlgebra
open Tame (IsPolynomial)

universe s u v x

variable {A : Type u} {m n : Nat} {w : (Fin m → A) → A}
  {R : Set ((A × A) × (A × A))}

/-- A compatible quaternary relation containing both prescribed families of tuples
and testing equality of the two pairs equivalently. -/
def IsFullBridgeRelation (w : (Fin m → A) → A) (R : Set ((A × A) × (A × A))) : Prop :=
  let M := oneOperationAlgebra w
  IsCompatibleRelation (M.prod M) (M.prod M) R ∧
    (∀ a b, ((a, b), (a, b)) ∈ R) ∧
    HasFullDiagonal R ∧
    ∀ a b c d, ((a, b), (c, d)) ∈ R → (a = b ↔ c = d)

private theorem diagonalPair_mem (hR : IsFullBridgeRelation w R) (a b : A) :
    ((a, a), (b, b)) ∈ R := by
  change (a, b) ∈ diagonal R
  have h : diagonal R = Set.univ := hR.2.2.1
  rw [h]
  exact Set.mem_univ _

private theorem eval_prod {S : Signature.{s}} {B : Type v} {X : Type x}
    (M : Algebra S A) (N : Algebra S B) (t : Term S X) (q : X → A × B) :
    t.eval (M.prod N) q = (t.eval M (fun i => (q i).1), t.eval N (fun i => (q i).2)) := by
  exact Prod.ext ((Hom.prodFst M N).map_eval q t) ((Hom.prodSnd M N).map_eval q t)

/-- The constant parameters of any polynomial can be used diagonally in the relation,
so compatibility extends from the basic operation to all polynomials. -/
theorem fullBridge_polynomial_mem (hR : IsFullBridgeRelation w R)
    {p : (Fin n → A) → A} (hp : IsPolynomial (oneOperationAlgebra w) p)
    (a b c d : Fin n → A)
    (h : ∀ i, ((a i, b i), (c i, d i)) ∈ R) : ((p a, p b), (p c, p d)) ∈ R := by
  obtain ⟨k, t, params, heval⟩ := hp
  let M := oneOperationAlgebra w
  let q := fun i => ((Sum.elim a params i, Sum.elim b params i),
    (Sum.elim c params i, Sum.elim d params i))
  have qmem : ∀ i, q i ∈ R := by
    intro i
    cases i with
    | inl i => exact h i
    | inr i => exact diagonalPair_mem hR (params i) (params i)
  have hmem : t.eval ((M.prod M).prod (M.prod M)) q ∈ R :=
    IsSubuniverse.eval_mem hR.1 t q qmem
  rw [eval_prod (M.prod M) (M.prod M), eval_prod M M, eval_prod M M] at hmem
  rw [heval a, heval b, heval c, heval d]
  exact hmem

/-- Equality of the two polynomial values is independent of the common inputs. -/
theorem fullBridge_polynomial_context_iff {A : Type u} {m k n : Nat}
    {w : (Fin m → A) → A} {R : Set ((A × A) × (A × A))} (hR : IsFullBridgeRelation w R)
    {p : (Fin (k + n) → A) → A} (hp : IsPolynomial (oneOperationAlgebra w) p)
    (u v : Fin k → A) (x y : Fin n → A) :
    p (Fin.append u x) = p (Fin.append u y) ↔ p (Fin.append v x) = p (Fin.append v y) := by
  apply hR.2.2.2
  apply fullBridge_polynomial_mem hR hp
  intro i
  cases i using Fin.addCases with
  | left j => simpa only [Fin.append_left] using diagonalPair_mem hR (u j) (v j)
  | right j => simpa only [Fin.append_right] using hR.2.1 (x j) (y j)

private theorem section_eq_iff (hR : IsFullBridgeRelation w R)
    (i : Fin m) (c d : Fin m → A) (a b : A) :
    w (Function.update c i a) = w (Function.update c i b) ↔
      w (Function.update d i a) = w (Function.update d i b) := by
  have hw : IsPolynomial (oneOperationAlgebra w) w :=
    IsPolynomial.op (oneOperationAlgebra w) ()
  apply hR.2.2.2
  apply fullBridge_polynomial_mem hR hw
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using hR.2.1 a b
  · simpa only [Function.update_of_ne hj] using diagonalPair_mem hR (c j) (d j)

/-- Every unary section in every slot of the WNU operation is a permutation. -/
theorem fullBridge_section_bijective {A : Type u} [Finite A] [Nonempty A]
    {m : Nat} {w : (Fin m → A) → A} {R : Set ((A × A) × (A × A))} (_hm : 3 ≤ m)
    (hw : IsSpecialWNU w) (hR : IsFullBridgeRelation w R) (i : Fin m) (c : Fin m → A) :
    Function.Bijective (fun a => w (Function.update c i a)) := by
  apply Finite.injective_iff_bijective.mp
  intro a b hab
  have exception (j : Fin m) (x y : A) :
      Function.update (fun _ => x) j y = oneException j x y := by
    funext k
    change Function.update (fun _ => x) j y k = if k = j then y else x
    by_cases h : k = j <;> simp [h]
  have hi := (section_eq_iff hR i c (fun _ => a) a b).mp hab
  have hexception (j : Fin m) : w (oneException j a a) = w (oneException j a b) :=
    calc
      _ = w (oneException i a a) := hw.1.2.2 a a j i
      _ = w (oneException i a b) := by simpa only [exception] using hi
      _ = _ := hw.1.2.2 a b i j
  have hall (j : Fin m) (d : Fin m → A) :
      w (Function.update d j a) = w (Function.update d j b) :=
    (section_eq_iff hR j (fun _ => a) d a b).mp (by simpa only [exception] using hexception j)

  -- Replace the inputs one at a time, in their order in Fin m.
  let fill (k : Nat) (j : Fin m) := if j.val < k then b else a
  have hstep (k : Nat) (hk : k < m) : w (fill k) = w (fill (k + 1)) := by
    let j : Fin m := ⟨k, hk⟩
    have ha : Function.update (fill k) j a = fill k := by
      apply Function.update_eq_self_iff.mpr
      simp [fill, j]
    have hb : Function.update (fill k) j b = fill (k + 1) := by
      funext l
      by_cases hl : l = j
      · subst l
        simp [fill, j]
      · have hne : l.val ≠ k := fun h => hl (Fin.ext h)
        have hlt : l.val < k + 1 ↔ l.val < k := by omega
        simp [fill, hl, hlt]
    simpa only [ha, hb] using hall j (fill k)
  have hreplace (k : Nat) (hk : k ≤ m) : w (fill 0) = w (fill k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hstep k (by omega))
  have hstart : fill 0 = fun _ => a := funext fun j => by simp [fill]
  have hstop : fill m = fun _ => b := funext fun j => by simp [fill, j.isLt]
  simpa only [hstart, hstop, hw.1.2.1.2] using hreplace m le_rfl

/-- Freezing every slot except two distinct slots leaves a binary polynomial
whose translations in both arguments are bijective. -/
theorem fullBridge_freeze_two {A : Type u} [Finite A] [Nonempty A]
    {m : Nat} {w : (Fin m → A) → A} {R : Set ((A × A) × (A × A))} (hm : 3 ≤ m)
    (hw : IsSpecialWNU w) (hR : IsFullBridgeRelation w R)
    (i j : Fin m) (hij : i ≠ j) (c : Fin m → A) :
    let f := fun x : Fin 2 → A => w (Function.update (Function.update c i (x 0)) j (x 1))
    IsPolynomial (oneOperationAlgebra w) f ∧
      ∀ a : A, Function.Bijective (fun b => f ![a, b]) ∧
        Function.Bijective (fun b => f ![b, a]) := by
  constructor
  · let M := oneOperationAlgebra w
    have hwPoly : IsPolynomial M w := IsPolynomial.op M ()
    refine hwPoly.comp (fun k => ?_)
    by_cases hkj : k = j
    · subst k
      simpa only [Function.update_self] using IsPolynomial.proj M (1 : Fin 2)
    · by_cases hki : k = i
      · subst k
        simpa only [Function.update_of_ne hkj, Function.update_self] using
          IsPolynomial.proj M (0 : Fin 2)
      · simpa only [Function.update_of_ne hkj, Function.update_of_ne hki] using
          IsPolynomial.const (n := 2) M (c k)
  · intro a
    constructor
    · exact fullBridge_section_bijective hm hw hR j (Function.update c i a)
    · change Function.Bijective (fun b => w (Function.update (Function.update c i b) j a))
      simpa only [Function.update_comm hij] using
        fullBridge_section_bijective hm hw hR i (Function.update c j a)

/-- The nonempty carrier supplies the parameters for a binary polynomial with
bijective rows and columns. -/
theorem fullBridge_exists_binary_polynomial {A : Type u} [Finite A] [Nonempty A]
    {m : Nat} {w : (Fin m → A) → A} {R : Set ((A × A) × (A × A))} (hm : 3 ≤ m)
    (hw : IsSpecialWNU w) (hR : IsFullBridgeRelation w R) :
    ∃ f : (Fin 2 → A) → A, IsPolynomial (oneOperationAlgebra w) f ∧
      ∀ a : A, Function.Bijective (fun b => f ![a, b]) ∧
        Function.Bijective (fun b => f ![b, a]) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    simpa [i, j] using congrArg Fin.val h
  exact ⟨_, fullBridge_freeze_two hm hw hR i j hij (fun _ => a)⟩

end TopicsUA.CSP.Bridges
