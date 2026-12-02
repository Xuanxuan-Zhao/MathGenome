import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.CloneSections
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.LocalPolynomials
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-! Essential coordinates and constant sections of polynomial clones. -/

universe s u

namespace TopicsUA.Tame

open Function

variable {X : Type u} {C : (n : Nat) → ((Fin n → X) → X) → Prop}

def IsCloneWithConstants (C : (n : Nat) → ((Fin n → X) → X) → Prop) : Prop :=
  CloneSectionsSpec.isCloneWithConstantsValue C

def EssentialCoordinate {n : Nat} (f : (Fin n → X) → X) (i : Fin n) : Prop :=
  CloneSectionsSpec.essentialCoordinateValue f i

noncomputable def constantSection {n k : Nat} (f : (Fin n → X) → X)
    (slots : Fin k ↪ Fin n) (a : Fin n → X) : (Fin k → X) → X :=
  CloneSectionsSpec.constantSectionValue f slots a

theorem IsPolynomial.isCloneWithConstants {S : UniversalAlgebra.Signature.{s}}
    {X : Type u} (M : UniversalAlgebra.Algebra S X) :
    IsCloneWithConstants (fun _ f => IsPolynomial M f) :=
  ⟨IsPolynomial.proj M, fun _ a => IsPolynomial.const M a, IsPolynomial.comp⟩

/-- Freezing inputs is composition with a tuple of projections and constants. -/
theorem IsCloneWithConstants.constantSection (hC : IsCloneWithConstants C)
    {n k : Nat} {f : (Fin n → X) → X} (hf : C n f)
    (slots : Fin k ↪ Fin n) (a : Fin n → X) : C k (constantSection f slots a) := by
  classical
  change C k (fun x => f (fun i => if h : ∃ j, slots j = i then x (Classical.choose h) else a i))
  refine hC.2.2 hf (fun i => ?_)
  by_cases hi : ∃ j, slots j = i
  · simpa only [dite_eq_left hi] using hC.1 (Classical.choose hi)
  · simpa only [dite_eq_right hi] using hC.2.1 k (a i)

private theorem constantSection_eq_of_tuple {n k : Nat} (f : (Fin n → X) → X)
    (slots : Fin k ↪ Fin n) (a : Fin n → X) (x : Fin k → X) (y : Fin n → X)
    (hfree : ∀ j, y (slots j) = x j)
    (hfixed : ∀ i, (∀ j, slots j ≠ i) → y i = a i) :
    constantSection f slots a x = f y := by
  unfold constantSection CloneSectionsSpec.constantSectionValue
  congr 1
  funext i
  split
  next h =>
    exact (hfree (Classical.choose h)).symm.trans (congrArg y (Classical.choose_spec h))
  next h =>
    exact (hfixed i (fun j hj => h ⟨j, hj⟩)).symm

private def twoSlots {n : Nat} {i j : Fin n} (hij : i ≠ j) : Fin 2 ↪ Fin n where
  toFun := ![i, j]
  inj' := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all

private theorem constantSection_twoSlots {n : Nat} (f : (Fin n → X) → X)
    (a : Fin n → X) {i j : Fin n} (hij : i ≠ j) (x : Fin 2 → X) :
    constantSection f (twoSlots hij) a x = f (update (update a j (x 1)) i (x 0)) := by
  apply constantSection_eq_of_tuple
  · intro p
    fin_cases p
    · change update (update a j (x 1)) i (x 0) i = x 0
      simp
    · change update (update a j (x 1)) i (x 0) j = x 1
      simp [Ne.symm hij]
  · intro p hp
    have hpi : p ≠ i := (hp 0).symm
    have hpj : p ≠ j := (hp 1).symm
    simp [update_of_ne hpi, update_of_ne hpj]

/-- Induction from one tuple to another by replacing the entries in a finite set. -/
private theorem tuple_induction {n : Nat} (P : (Fin n → X) → Prop) (a b : Fin n → X)
    (ha : P a) (step : ∀ x i z, P x → P (update x i z)) : P b := by
  let mix (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then b i else a i
  have hmix : ∀ s, P (mix s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [mix] using ha
    | @insert i s hi ih =>
      have h : mix (insert i s) = update (mix s) i (b i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [mix]
        · simp [mix, hji]
      rw [h]
      exact step _ i (b i) ih
  simpa [mix] using hmix Finset.univ

/-- An operation with two essential coordinates has an essentially binary constant section. -/
theorem exists_essentially_binary_section (hC : IsCloneWithConstants C)
    {n : Nat} {f : (Fin n → X) → X} (hf : C n f)
    (hess : ∃ i j : Fin n, i ≠ j ∧ EssentialCoordinate f i ∧ EssentialCoordinate f j) :
    ∃ (slots : Fin 2 ↪ Fin n) (a : Fin n → X),
      C 2 (constantSection f slots a) ∧
        EssentialCoordinate (constantSection f slots a) 0 ∧
        EssentialCoordinate (constantSection f slots a) 1 := by
  classical
  by_contra hnone
  obtain ⟨i, j, hij, ⟨a₀, c, d, hcd⟩, hj⟩ := hess
  let row (a : Fin n → X) (x : X) := f (update a i x)
  have row_eq (a : Fin n → X) : row a = row a₀ := by
    refine tuple_induction (fun a => row a = row a₀) a₀ a rfl ?_
    intro b k z hb
    by_cases hik : i = k
    · subst k
      simpa [row] using hb
    · have hdiff : row b c ≠ row b d := by rwa [hb]
      have hfirst : EssentialCoordinate (constantSection f (twoSlots hik) b) 0 := by
        refine ⟨![c, b k], c, d, ?_⟩
        simpa [constantSection_twoSlots, update_eq_self, row] using hdiff
      have hsecond : ¬ EssentialCoordinate (constantSection f (twoSlots hik) b) 1 := by
        intro h
        exact hnone ⟨_, _, hC.constantSection hf _ _, hfirst, h⟩
      rw [← hb]
      funext x
      have heq : constantSection f (twoSlots hik) b (update ![x, b k] 1 z) =
          constantSection f (twoSlots hik) b (update ![x, b k] 1 (b k)) :=
        not_not.mp (fun hne => hsecond ⟨_, _, _, hne⟩)
      simpa [constantSection_twoSlots, update_eq_self, row] using heq
  obtain ⟨a, e, g, heg⟩ := hj
  have rowAt (z : X) : row (update a j z) (a i) = f (update a j z) := by
    have h := update_eq_self i (update a j z)
    rw [update_of_ne hij] at h
    exact congrArg f h
  apply heg
  rw [← rowAt e, ← rowAt g, row_eq (update a j e), row_eq (update a j g)]

private theorem binary_comp_mem (hC : IsCloneWithConstants C)
    {f : (Fin 2 → X) → X} (hf : C 2 f)
    {n : Nat} {g h : (Fin n → X) → X} (hg : C n g) (hh : C n h) :
    C n (fun x => f ![g x, h x]) := by
  have hcomp := hC.2.2 (g := ![g, h]) hf (by
    intro i
    fin_cases i
    · exact hg
    · exact hh)
  have heq : (fun (x : Fin n → X) => f (fun i => (![g, h] : Fin 2 → _) i x)) =
      (fun x => f ![g x, h x]) := by
    funext x
    apply congrArg f
    funext i
    fin_cases i <;> rfl
  rwa [heq] at hcomp

private theorem exists_third [Finite X] (hcard : 3 ≤ Nat.card X) (a b : X) :
    ∃ z, z ≠ a ∧ z ≠ b := by
  classical
  let := Fintype.ofFinite X
  have h : ({a, b} : Finset X).card < (Finset.univ : Finset X).card := calc
    _ ≤ 2 := Finset.card_le_two
    _ < 3 := by decide
    _ ≤ _ := by simpa [← Nat.card_eq_fintype_card] using hcard
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨z, by simpa using hz⟩

section BinaryRows

variable (hC : IsCloneWithConstants C)
  (hunary : ∀ g : X → X, C 1 (fun x => g (x 0)) →
    (∀ c d, g c = g d) ∨ Bijective g)

include hC hunary

private theorem binary_row_class {f : (Fin 2 → X) → X} (hf : C 2 f) (a : X) :
    (∀ c d, f ![a, c] = f ![a, d]) ∨ Bijective (fun y => f ![a, y]) :=
  hunary _ (binary_comp_mem hC hf (hC.2.1 1 a) (hC.1 0))

/-- Iterating rows to the factorial power rules out mixed constant and permutation rows. -/
private theorem no_mixed_binary_rows [Finite X] (hcard : 3 ≤ Nat.card X)
    {f : (Fin 2 → X) → X} (hf : C 2 f) {a b : X}
    (hca : ∀ c d, f ![a, c] = f ![a, d]) (hpb : Bijective (fun y => f ![b, y])) :
    False := by
  let row (x y : X) := f ![x, y]
  let m := (Nat.card X).factorial
  let h (t : Fin 2 → X) := (row (t 0))^[m] (t 1)
  have hmem : C 2 h := by
    change C 2 (fun t => (row (t 0))^[m] (t 1))
    induction m with
    | zero => exact hC.1 1
    | succ k ih =>
      simpa only [iterate_succ_apply', row] using binary_comp_mem hC hf (hC.1 0) ih
  have raised_const (x : X) (hx : ∀ y z, row x y = row x z) (y : X) :
      h ![x, y] = row x y := by
    change (row x)^[m] y = row x y
    have hm : 0 < m := Nat.factorial_pos _
    rw [← Nat.succ_pred_eq_of_pos hm, iterate_succ_apply']
    exact hx _ _
  have raised_perm (x : X) (hx : Bijective (row x)) (y : X) : h ![x, y] = y := by
    let p : Equiv.Perm X := Equiv.ofBijective (row x) hx
    have hp : p ^ m = 1 := by
      change p ^ (Nat.card X).factorial = 1
      rw [← Nat.card_perm]
      exact pow_card_eq_one'
    change (p : X → X)^[m] y = y
    rw [p.iterate_eq_pow, hp]
    rfl
  let e := row a a
  have ha (y : X) : h ![a, y] = e := (raised_const a hca y).trans (hca y a)
  have hb (y : X) : h ![b, y] = y := raised_perm b hpb y
  obtain ⟨c, hce, _⟩ := exists_third hcard e e
  have hab : a ≠ b := by
    intro hab
    subst b
    exact hce ((hb c).symm.trans (ha c))
  have column_class (y : X) :
      (∀ x z, h ![x, y] = h ![z, y]) ∨ Bijective (fun x => h ![x, y]) :=
    hunary _ (binary_comp_mem hC hmem (hC.1 0) (hC.2.1 1 y))
  have at_e (x : X) : h ![x, e] = e := by
    have hconst := (column_class e).resolve_right
      (fun hp => hab (hp.1 ((ha e).trans (hb e).symm)))
    exact (hconst x a).trans (ha e)
  have col_injective : Injective (fun x => h ![x, c]) :=
    ((column_class c).resolve_left (fun hc => hce ((hb c).symm.trans
      ((hc b a).trans (ha c))))).1
  obtain ⟨d, hda, hdb⟩ := exists_third hcard a b
  have hdc : h ![d, c] ≠ e := fun he => hda (col_injective (he.trans (ha c).symm))
  rcases binary_row_class hC hunary hf d with hd | hd
  · exact hdc (calc
      h ![d, c] = row d c := raised_const d hd c
      _ = row d e := hd c e
      _ = h ![d, e] := (raised_const d hd e).symm
      _ = e := at_e d)
  · exact hdb (col_injective ((raised_perm d hd c).trans (hb c).symm))

private theorem binary_rows_eq_iff [Finite X] (hcard : 3 ≤ Nat.card X)
    {f : (Fin 2 → X) → X} (hf : C 2 f) (a b c d : X) :
    f ![a, c] = f ![a, d] ↔ f ![b, c] = f ![b, d] := by
  have step (a b : X) (ha : f ![a, c] = f ![a, d]) : f ![b, c] = f ![b, d] := by
    by_contra hb
    have hcd : c ≠ d := fun h => hb (by rw [h])
    have hca := (binary_row_class hC hunary hf a).resolve_right (fun hp => hcd (hp.1 ha))
    have hpb := (binary_row_class hC hunary hf b).resolve_left (fun hc => hb (hc c d))
    exact no_mixed_binary_rows hC hunary hcard hf hca hpb
  exact ⟨step a b, step b a⟩

end BinaryRows

/-- Equality in a unary section at two fixed arguments is independent of the fixed inputs. -/
theorem section_eq_iff {X : Type u} [Finite X] {C : (n : Nat) → ((Fin n → X) → X) → Prop}
    (hC : IsCloneWithConstants C) (hcard : 3 ≤ Nat.card X)
    (hunary : ∀ g : X → X, C 1 (fun x => g (x 0)) →
      (∀ c d, g c = g d) ∨ Bijective g)
    {n : Nat} {f : (Fin n → X) → X} (hf : C n f)
    (i : Fin n) (c d : X) (a b : Fin n → X) :
    f (update a i c) = f (update a i d) ↔ f (update b i c) = f (update b i d) := by
  let P (x : Fin n → X) := f (update x i c) = f (update x i d)
  have step (x : Fin n → X) (j : Fin n) (z : X) : P x ↔ P (update x j z) := by
    by_cases hij : i = j
    · subst j
      simp [P]
    · have hg := hC.constantSection hf (twoSlots (Ne.symm hij)) x
      have heq := binary_rows_eq_iff hC hunary hcard hg (x j) z c d
      simpa [constantSection_twoSlots, update_comm hij, update_eq_self, P] using heq
  exact ⟨fun ha => tuple_induction P a b ha fun x j z => (step x j z).mp,
    fun hb => tuple_induction P b a hb fun x j z => (step x j z).mp⟩

end TopicsUA.Tame
