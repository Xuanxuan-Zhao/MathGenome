import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.DayNecessity
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.TermConditions
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeExtension

universe s w v a b

namespace UniversalAlgebra

open DayNecessitySpec (principal modularLaw modularLawOn)

section AlternatingChains

variable {A : Type v} {r s : A → A → Prop}

/-- Pad each edge by a reflexive edge to produce an even-then-odd pair.
The initial two reflexive edges give distinct endpoint positions even for a zero-length chain. -/
private theorem exists_alternating_chain
    (hr : ∀ a, r a a) (hs : ∀ a, s a a) {a b : A}
    (h : Relation.ReflTransGen (fun x y => r x y ∨ s x y) a b) :
    ∃ k : ℕ, 0 < k ∧ ∃ path : ℕ → A, path 0 = a ∧ path (2 * k) = b ∧
      ∀ i < 2 * k, if Even i then r (path i) (path (i + 1)) else s (path i) (path (i + 1)) := by
  induction h with
  | refl =>
      exact ⟨1, Nat.zero_lt_one, fun _ => a, rfl, rfl,
        fun i _ => by split <;> first | exact hr a | exact hs a⟩
  | @tail b c _ hbc ih =>
      obtain ⟨k, _, path, hfirst, hlast, hsteps⟩ := ih
      obtain ⟨middle, hleft, hright⟩ : ∃ d, r b d ∧ s d c := by
        rcases hbc with h | h
        · exact ⟨c, h, hs c⟩
        · exact ⟨b, hr b, h⟩
      let next (i : ℕ) := if i ≤ 2 * k then path i else if i = 2 * k + 1 then middle else c
      have atOld (i : ℕ) (hi : i ≤ 2 * k) : next i = path i := ite_eq_left hi
      have atMiddle : next (2 * k + 1) = middle :=
        by simp [next, show ¬ 2 * k + 1 ≤ 2 * k by omega]
      have atEnd : next (2 * (k + 1)) = c :=
        by simp [next, show ¬ 2 * (k + 1) ≤ 2 * k by omega,
          show 2 * (k + 1) ≠ 2 * k + 1 by omega]
      refine ⟨k + 1, by omega, next, (atOld 0 (Nat.zero_le _)).trans hfirst, atEnd, ?_⟩
      intro i hi
      rcases lt_trichotomy i (2 * k) with hlt | rfl | hgt
      · rw [atOld i hlt.le, atOld (i + 1) (by omega)]
        exact hsteps i hlt
      · rwa [ite_eq_left (even_two_mul k), atOld (2 * k) le_rfl, hlast, atMiddle]
      · have hi' : i = 2 * k + 1 := by omega
        subst i
        rw [ite_eq_right (Nat.not_even_two_mul_add_one k), atMiddle,
          show 2 * k + 1 + 1 = 2 * (k + 1) by omega, atEnd]
        exact hright

end AlternatingChains

section PrincipalCongruences

attribute [local instance] CongruenceLatticeSpec.latticeValue

variable {S : Signature.{s}} {A : Type a} {B : Type b} {M : Algebra S A} {N : Algebra S B}

private theorem principal_le_iff (x y : A) (θ : Congruence M) :
    principal M x y ≤ θ ↔ θ x y := by
  refine (Congruence.generated_le_iff _ _ θ).trans ⟨fun h => h ⟨rfl, rfl⟩, ?_⟩
  rintro h _ _ ⟨rfl, rfl⟩
  exact h

private theorem principal_rel (x y : A) : principal M x y x y :=
  (principal_le_iff x y (principal M x y)).mp le_rfl

private theorem congruenceOrderIso_principal (e : AlgIso M N) (x y : A) :
    e.congruenceOrderIso (principal N (e.toEquiv x) (e.toEquiv y)) = principal M x y := by
  let f := e.congruenceOrderIso
  have h (θ : Congruence N) :
      principal M x y ≤ f θ ↔ principal N (e.toEquiv x) (e.toEquiv y) ≤ θ := by
    rw [principal_le_iff, principal_le_iff]
    exact e.congruenceOrderIso_apply θ x y
  apply le_antisymm
  · have hle := (h (f.symm (principal M x y))).mp (by simp)
    simpa only [OrderIso.apply_symm_apply] using f.monotone hle
  · exact (h _).mpr le_rfl

/-- Transport the designated modular equation along an isomorphism carrying all four marks. -/
theorem AlgIso.dayModularLaw_iff (e : AlgIso M N) (g : Fin 4 → A) :
    modularLawOn M g ↔ modularLawOn N (e.toEquiv ∘ g) := by
  simp only [modularLawOn, Function.comp_apply]
  conv_rhs => rw [← e.congruenceOrderIso.injective.eq_iff]
  simp only [OrderIso.map_inf, OrderIso.map_sup, congruenceOrderIso_principal]

end PrincipalCongruences

namespace SetAlgClass

variable {S : Signature.{s}} (K : SetAlgClass.{s, w} S)

private abbrev mark (i : Fin 4) : SetRelativeFree K (Fin 4) :=
  SetRelativeFree.generator K i

private abbrev markedPrincipal (i j : Fin 4) :
    Congruence (SetRelativeFree.algebra K (Fin 4)) :=
  principal (SetRelativeFree.algebra K (Fin 4)) (mark K i) (mark K j)

private theorem choose_representatives {n : ℕ} (hn : 0 < n)
    (path : ℕ → SetRelativeFree K (Fin 4)) (hfirst : path 0 = mark K 0)
    (hlast : path n = mark K 3) :
    ∃ t : Fin (n + 1) → Term S (Fin 4),
      t 0 = .var 0 ∧ t (Fin.last n) = .var 3 ∧
      ∀ i, SetRelativeFree.quotientMap K (Fin 4) (t i) = path i.val := by
  choose rep hrep using fun i : Fin (n + 1) =>
    SetRelativeFree.quotientMap_surjective K (Fin 4) (path i.val)
  let t (i : Fin (n + 1)) :=
    if i.val = 0 then Term.var 0 else if i.val = n then Term.var 3 else rep i
  refine ⟨t, by simp [t], by simp [t, Nat.ne_of_gt hn], ?_⟩
  intro i
  by_cases h0 : i.val = 0
  · simp only [t, ite_eq_left h0, h0]
    exact hfirst.symm
  by_cases hN : i.val = n
  · simp only [t, ite_eq_right h0, hN, ite_true]
    exact hlast.symm
  · simpa only [t, ite_eq_right h0, ite_eq_right hN] using hrep i

/-- A single instance of the modular law in the four-generator free algebra yields
one Day sequence valid in every member of the variety. -/
theorem hasDayTerms_of_free_modular_law (_hK : K.IsVariety) (hMod : modularLaw K) :
    K.HasDayTerms := by
  let γ : Congruence (SetRelativeFree.algebra K (Fin 4)) := markedPrincipal K 1 2
  let α : Congruence (SetRelativeFree.algebra K (Fin 4)) := markedPrincipal K 0 3 ⊔ γ
  let β : Congruence (SetRelativeFree.algebra K (Fin 4)) :=
    markedPrincipal K 0 1 ⊔ markedPrincipal K 2 3
  have hγα : γ ≤ α := le_sup_right
  have h03 : α (mark K 0) (mark K 3) :=
    Congruence.le_iff.mp (show markedPrincipal K 0 3 ≤ α from le_sup_left)
      (principal_rel (mark K 0) (mark K 3))
  have h01 : β (mark K 0) (mark K 1) :=
    Congruence.le_iff.mp (show markedPrincipal K 0 1 ≤ β from le_sup_left)
      (principal_rel (mark K 0) (mark K 1))
  have h12 : γ (mark K 1) (mark K 2) := principal_rel (mark K 1) (mark K 2)
  have h23 : β (mark K 2) (mark K 3) :=
    Congruence.le_iff.mp (show markedPrincipal K 2 3 ≤ β from le_sup_right)
      (principal_rel (mark K 2) (mark K 3))
  have hJoin : (β ⊔ γ) (mark K 0) (mark K 3) :=
    (Congruence.sup_rel_iff β γ _ _).mpr
      (.tail (.tail (.single (Or.inl h01)) (Or.inr h12)) (Or.inl h23))
  have hChain : ((α ⊓ β) ⊔ γ) (mark K 0) (mark K 3) := by
    change α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ γ at hMod
    rw [← hMod]
    exact (Congruence.inf_rel_iff α (β ⊔ γ) _ _).mpr ⟨h03, hJoin⟩
  obtain ⟨k, hk, path, hfirst, hlast, hstep⟩ := exists_alternating_chain
    ((α ⊓ β).toSetoid.refl') (γ.toSetoid.refl')
    ((Congruence.sup_rel_iff _ _ _ _).mp hChain)
  have hVertex (i : ℕ) : i ≤ 2 * k → α (mark K 0) (path i) := by
    induction i with
    | zero =>
        intro _
        rw [hfirst]
    | succ i ih =>
        intro hi
        apply α.toSetoid.trans' (ih (by omega))
        have edge := hstep i (by omega)
        by_cases he : Even i
        · rw [ite_eq_left he] at edge
          exact (Congruence.inf_rel_iff α β _ _).mp edge |>.1
        · rw [ite_eq_right he] at edge
          exact hγα edge
  obtain ⟨t, ht0, htLast, ht⟩ :=
    choose_representatives K (n := 2 * k) (by omega) path hfirst hlast
  refine ⟨2 * k, t, ?_⟩
  intro A hA
  have evaluate (v : Fin 4 → A.Carrier) (i : Fin (2 * k + 1)) :
      (t i).eval A.algebra v =
        SetRelativeFree.extension K A hA v (path i.val) := by
    rw [← ht i]
    exact (DFunLike.congr_fun (SetRelativeFree.extension_comp_quotientMap K A hA v) (t i)).symm
  -- Every assignment equating the marked pair kills its principal congruence.
  have identifies (v : Fin 4 → A.Carrier) (i j : Fin 4) (hv : v i = v j) :
      markedPrincipal K i j ≤ (SetRelativeFree.extension K A hA v).ker := by
    apply (principal_le_iff _ _ _).mpr
    change SetRelativeFree.extension K A hA v (mark K i) =
      SetRelativeFree.extension K A hA v (mark K j)
    simpa only [mark, SetRelativeFree.extension_generator] using hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d
    exact congrArg (Term.eval A.algebra ![a, b, c, d]) ht0
  · intro a b c d
    exact congrArg (Term.eval A.algebra ![a, b, c, d]) htLast
  · intro i a b
    let v : Fin 4 → A.Carrier := ![a, b, b, a]
    have hker : α ≤ (SetRelativeFree.extension K A hA v).ker :=
      sup_le (identifies v 0 3 rfl) (identifies v 1 2 rfl)
    calc
      (t i).eval A.algebra v = _ := evaluate v i
      _ = SetRelativeFree.extension K A hA v (mark K 0) :=
        (Hom.ker_iff _ _ _).mp (hker (hVertex i.val (by omega))) |>.symm
      _ = a := SetRelativeFree.extension_generator K A hA _ _
  · intro i he a b
    let v : Fin 4 → A.Carrier := ![a, a, b, b]
    have hker : β ≤ (SetRelativeFree.extension K A hA v).ker :=
      sup_le (identifies v 0 1 rfl) (identifies v 2 3 rfl)
    rw [evaluate, evaluate]
    apply (Hom.ker_iff _ _ _).mp
    apply hker
    have edge := hstep i.val i.isLt
    rw [ite_eq_left he] at edge
    exact (Congruence.inf_rel_iff α β _ _).mp edge |>.2
  · intro i ho a b c
    let v : Fin 4 → A.Carrier := ![a, b, b, c]
    have hker := identifies v 1 2 rfl
    rw [evaluate, evaluate]
    apply (Hom.ker_iff _ _ _).mp
    apply hker
    have edge := hstep i.val i.isLt
    rwa [ite_eq_right (Nat.not_even_iff_odd.mpr ho)] at edge

/-- Modularity of the congruence lattice of the four-generator free algebra suffices. -/
theorem hasDayTerms_of_free_modular (hK : K.IsVariety)
    (h : (SetRelativeFree.algebra K (Fin 4)).CongruenceModular) : K.HasDayTerms :=
  hasDayTerms_of_free_modular_law K hK
    (h (markedPrincipal K 0 3 ⊔ markedPrincipal K 1 2)
      (markedPrincipal K 0 1 ⊔ markedPrincipal K 2 3) (markedPrincipal K 1 2) le_sup_right)

end SetAlgClass
end UniversalAlgebra
