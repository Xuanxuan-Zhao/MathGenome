import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.JonssonNecessity
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeExtension

universe s w

namespace UniversalAlgebra

/-- Replace each edge by a pair of edges of the prescribed types, using a
reflexive edge for the missing type. The resulting chain has positive length
even when the given chain is reflexive. -/
private theorem alternating_chain {A : Type*} {R T : A → A → Prop}
    (rR : ∀ a, R a a) (rT : ∀ a, T a a) {a b : A}
    (h : Relation.ReflTransGen (fun x y => R x y ∨ T x y) a b) :
    ∃ (n : ℕ) (_ : 0 < n) (c : Fin (n + 1) → A), c 0 = a ∧ c (Fin.last n) = b ∧
      ∀ i : Fin n, if Even i.val then R (c i.castSucc) (c i.succ)
        else T (c i.castSucc) (c i.succ) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨2, by decide, fun _ => b, rfl, rfl, fun i => ?_⟩
    split
    · exact rR b
    · exact rT b
  | @head x y edge _ ih =>
    obtain ⟨n, _, c, first, last, steps⟩ := ih
    obtain ⟨m, hxm, hmy⟩ : ∃ m, R x m ∧ T m y :=
      edge.elim (fun h => ⟨y, h, rT y⟩) (fun h => ⟨x, rR x, h⟩)
    let d : Fin (n + 2 + 1) → A := Fin.cons x (Fin.cons m c)
    refine ⟨n + 2, by omega, d, rfl, ?_, fun i => ?_⟩
    · change d (Fin.last n).succ.succ = b
      simpa only [d, Fin.cons_succ] using last
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · change (if Even (0 : ℕ) then R x m else T x m)
        simpa using hxm
      · change (if Even (1 : ℕ) then R m (c 0) else T m (c 0))
        simpa [first] using hmy
      · change (if Even (k.val + 2) then R (c k.castSucc) (c k.succ)
          else T (c k.castSucc) (c k.succ))
        simpa only [Nat.even_add', (show ¬ Odd (2 : ℕ) by decide), iff_false,
          Nat.not_odd_iff_even] using steps k

namespace SetAlgClass

open SetRelativeFree (algebra extension extension_comp_quotientMap extension_generator
  generator quotientMap quotientMap_surjective)

/-- Distributivity on the free algebra on three names yields one Jónsson
sequence that works in every member of the variety. -/
theorem hasJonssonTerms_of_free_congruenceDistributive {S : Signature.{s}}
    [Small.{w} S.Symbol] (K : SetAlgClass.{s, w} S) (_hK : K.IsVariety)
    (h : (algebra K (Fin 3)).CongruenceDistributive) : K.HasJonssonTerms := by
  classical
  let g (i : Fin 3) : SetRelativeFree K (Fin 3) := generator K i
  let principal (i j : Fin 3) : Congruence (algebra K (Fin 3)) :=
    Congruence.generated (algebra K (Fin 3)) (fun a b => a = g i ∧ b = g j)
  have principal_rel (i j : Fin 3) : principal i j (g i) (g j) :=
    Congruence.rel_le_generated (algebra K (Fin 3)) _ ⟨rfl, rfl⟩
  let α := principal 0 2
  let β := principal 0 1
  let γ := principal 1 2
  have hJoin : (α ⊓ (β ⊔ γ)) (g 0) (g 2) :=
    (Congruence.inf_rel_iff _ _ _ _).2
      ⟨principal_rel 0 2, (β ⊔ γ).toSetoid.trans'
        (show (β ⊔ γ) (g 0) (g 1) from (le_sup_left : β ≤ β ⊔ γ) (principal_rel 0 1))
        (show (β ⊔ γ) (g 1) (g 2) from (le_sup_right : γ ≤ β ⊔ γ) (principal_rel 1 2))⟩
  rw [h α β γ] at hJoin
  have path := (Congruence.sup_rel_iff _ _ _ _).1 hJoin
  obtain ⟨n, hn, c, first, last, steps⟩ :=
    alternating_chain (α ⊓ β).toSetoid.refl' (α ⊓ γ).toSetoid.refl' path
  have stays (i : Fin (n + 1)) : α (g 0) (c i) := by
    induction i using Fin.induction with
    | zero => rw [first]
    | succ j ih =>
      have edge := steps j
      apply α.toSetoid.trans' ih
      split at edge
      · exact (Congruence.inf_rel_iff _ _ _ _ |>.1 edge).1
      · exact (Congruence.inf_rel_iff _ _ _ _ |>.1 edge).1

  let toFree := quotientMap K (Fin 3)
  have toFree_var (i : Fin 3) : toFree (.var i) = g i := rfl
  choose p hp using fun i => quotientMap_surjective K (Fin 3) (c i)
  have endpoints_ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro he
    exact (Nat.ne_of_gt hn) (congrArg Fin.val he).symm
  let t := Function.update (Function.update p 0 (.var 0)) (Fin.last n) (.var 2)
  have t_first : t 0 = .var 0 := by simp [t, endpoints_ne]
  have t_last : t (Fin.last n) = .var 2 := by simp [t]
  have repr (i) : toFree (t i) = c i := by
    by_cases hlast : i = Fin.last n
    · subst i
      rw [t_last, toFree_var, last]
    by_cases hfirst : i = 0
    · subst i
      rw [t_first, toFree_var, first]
    simpa only [t, Function.update_of_ne hlast, Function.update_of_ne hfirst] using hp i

  refine ⟨n, t, fun B hB => ?_⟩
  -- An assignment identifying two generators kills their principal congruence.
  have eval_eq (v : Fin 3 → B.Carrier) (i j : Fin 3) (hv : v i = v j)
      (p q : Term S (Fin 3)) (hpq : principal i j (toFree p) (toFree q)) :
      p.eval B.algebra v = q.eval B.algebra v := by
    let f := extension K B hB v
    have on_generators (k : Fin 3) : f (g k) = v k :=
      extension_generator K B hB v k
    have eval_comp : f.comp toFree = Term.evalHom B.algebra v :=
      extension_comp_quotientMap K B hB v
    have hle : principal i j ≤ f.ker :=
      (Congruence.generated_le_iff _ _ _).2 (by
        rintro _ _ ⟨rfl, rfl⟩
        exact (on_generators i).trans (hv.trans (on_generators j).symm))
    exact (DFunLike.congr_fun eval_comp p).symm.trans
      ((f.ker_iff _ _ |>.1 (hle hpq)).trans (DFunLike.congr_fun eval_comp q))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    rw [t_first]
    rfl
  · intro x y z
    rw [t_last]
    rfl
  · intro i x y
    change (t i).eval B.algebra ![x, y, x] =
      (Term.var (0 : Fin 3)).eval B.algebra ![x, y, x]
    apply eval_eq ![x, y, x] 0 2 rfl
    rw [repr, toFree_var]
    exact α.toSetoid.symm' (stays i)
  · intro i he x y
    apply eval_eq ![x, x, y] 0 1 rfl
    rw [repr, repr]
    have edge : (α ⊓ β) (c i.castSucc) (c i.succ) := by
      simpa only [ite_eq_left he] using steps i
    exact (Congruence.inf_rel_iff _ _ _ _ |>.1 edge).2
  · intro i ho x y
    apply eval_eq ![x, y, y] 1 2 rfl
    rw [repr, repr]
    have edge : (α ⊓ γ) (c i.castSucc) (c i.succ) := by
      simpa only [ite_eq_right (Nat.not_even_iff_odd.2 ho)] using steps i
    exact (Congruence.inf_rel_iff _ _ _ _ |>.1 edge).2

end SetAlgClass
end UniversalAlgebra
