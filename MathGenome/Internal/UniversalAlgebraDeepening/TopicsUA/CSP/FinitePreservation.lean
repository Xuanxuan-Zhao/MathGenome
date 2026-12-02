import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Polymorphisms
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PrimitivePositive
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Choose

namespace TopicsUA.CSP

universe u v

variable {L : Signature.{u}} {D : Template.{u, v} L} {r n : Nat}

/-- A polymorphism acts on full witness assignments, preserving each conjunct. -/
theorem PPDefinable.preserves {R : Set (Fin r → D.Carrier)}
    {f : (Fin n → D.Carrier) → D.Carrier} (hR : PPDefinable D R)
    (hf : D.IsPolymorphism f) : Preserves f R := by
  obtain ⟨φ, hφ⟩ := hR
  intro rows hrows
  choose a hfree hatoms using fun i => (hφ (rows i)).2 (hrows i)
  apply (hφ _).1
  refine ⟨fun j => f (fun i => a i j), ?_, ?_⟩
  · funext j
    exact congrArg f (funext fun i => congrFun (hfree i) j)
  · intro atom hatom
    cases atom with
    | relation c =>
      exact hf.2 c.1 (fun i j => a i (c.2 j)) (fun i => hatoms i _ hatom)
    | equal x y =>
      exact congrArg f (funext fun i => hatoms i _ hatom)

/-- The positive atomic diagram of the power defines the outputs of polymorphisms
on the given rows. Each existential slot is an entry of the operation table. -/
private theorem exists_diagram_formula (D : Template.{u, v} L)
    (rows : Fin n → Fin r → D.Carrier) (hn : 0 < n) :
    ∃ φ : PPFormula L r, ∀ t : Fin r → D.Carrier, φ.Satisfies D t ↔
      ∃ f : (Fin n → D.Carrier) → D.Carrier, D.IsPolymorphism f ∧
        ∀ j, t j = f (fun i => rows i j) := by
  classical
  let table := Fintype.equivFin (Fin n → D.Carrier)
  let slot (v : Fin n → D.Carrier) := Fin.natAdd r (table v)
  let column (j : Fin r) (i : Fin n) := rows i j
  let relationAtom (c : Σ s : L.Symbol, {x : Fin (L.arity s) → Fin n → D.Carrier //
      x ∈ (D.toRelStructure.power n).Rel s}) :
      PPAtom L (r + Fintype.card (Fin n → D.Carrier)) :=
    .relation ⟨c.1, slot ∘ c.2.val⟩
  let equalAtom (j : Fin r) : PPAtom L (r + Fintype.card (Fin n → D.Carrier)) :=
    .equal (Fin.castAdd _ j) (slot (column j))
  let diagram := Finset.univ.toList.map relationAtom
  let equations := List.ofFn equalAtom
  refine ⟨⟨_, diagram ++ equations⟩, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨a, hfree, hatoms⟩
    let f (v : Fin n → D.Carrier) := a (slot v)
    refine ⟨f, (D.isPolymorphism_iff_isHom f).2 ⟨hn, ?_⟩, ?_⟩
    · intro s x hx
      have hmem : relationAtom ⟨s, x, hx⟩ ∈ diagram :=
        List.mem_map.mpr ⟨⟨s, x, hx⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      exact hatoms _ (List.mem_append_left _ hmem)
    · intro j
      have hmem : equalAtom j ∈ equations := List.mem_ofFn.mpr ⟨j, rfl⟩
      have heq : a (Fin.castAdd _ j) = f (column j) :=
        hatoms _ (List.mem_append_right _ hmem)
      exact (congrFun hfree j).symm.trans heq
  · rintro ⟨f, hf, ht⟩
    have hHom := ((D.isPolymorphism_iff_isHom f).1 hf).2
    let a := Fin.append t (f ∘ table.symm)
    have hvalue (v : Fin n → D.Carrier) : a (slot v) = f v := by
      change Fin.append t (f ∘ table.symm) (Fin.natAdd r (table v)) = f v
      rw [Fin.append_right, Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨a, funext (Fin.append_left _ _), ?_⟩
    intro atom hatom
    rcases List.mem_append.mp hatom with hrel | heq
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hrel
      change (fun j => a (slot (c.2.val j))) ∈ D.Rel c.1
      have hscope : (fun j => a (slot (c.2.val j))) = f ∘ c.2.val :=
        funext fun j => hvalue (c.2.val j)
      rw [hscope]
      exact hHom c.1 c.2.val c.2.property
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp heq
      change a (Fin.castAdd _ j) = a (slot (column j))
      exact (Fin.append_left _ _ j).trans ((ht j).trans (hvalue (column j)).symm)

/-- Enumerating a nonempty relation as rows makes the diagram formula define
the relation itself. Preservation gives inclusion, and projections recover the rows. -/
theorem ppDefinable_of_nonempty_of_preserves {R : Set (Fin r → D.Carrier)}
    (hR : R.Nonempty)
    (hpres : ∀ {n : Nat} (f : (Fin n → D.Carrier) → D.Carrier),
      D.IsPolymorphism f → Preserves f R) : PPDefinable D R := by
  classical
  let : Nonempty R := hR.to_subtype
  let index := Fintype.equivFin R
  obtain ⟨φ, hφ⟩ := exists_diagram_formula D (fun i => (index.symm i).val)
    (Fintype.card_pos (α := R))
  refine ⟨φ, fun t => (hφ t).trans ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, ht⟩
    rw [funext ht]
    exact hpres f hf (fun i => (index.symm i).val) (fun i => (index.symm i).property)
  · intro ht
    let i := index ⟨t, ht⟩
    exact ⟨fun x => x i, D.isPolymorphism_projection i, fun j => by
      change t j = (index.symm (index ⟨t, ht⟩)).val j
      rw [Equiv.symm_apply_apply]⟩

/-- A positive-arity family of input tuples cannot lie in the empty relation. -/
theorem Preserves.empty {A : Type v} {r n : Nat} (hn : 0 < n) (f : (Fin n → A) → A) :
    Preserves f (∅ : Set (Fin r → A)) := by
  intro rows hrows
  exact (hrows ⟨0, hn⟩).elim

/-- Shift all variable indices past the unused free slots. -/
private def shiftAtom {n : Nat} (r : Nat) : PPAtom L n → PPAtom L (r + n)
  | .relation ⟨s, scope⟩ => .relation ⟨s, Fin.natAdd r ∘ scope⟩
  | .equal x y => .equal (Fin.natAdd r x) (Fin.natAdd r y)

private theorem holds_shiftAtom (D : Template.{u, v} L) (atom : PPAtom L n)
    (a : Fin (r + n) → D.Carrier) :
    (shiftAtom r atom).Holds D a ↔ atom.Holds D (a ∘ Fin.natAdd r) := by
  cases atom <;> rfl

/-- The atoms can be imposed on existential variables alone, independently of the free tuple. -/
private theorem exists_formula_ignoring_free (D : Template.{u, v} L)
    (atoms : List (PPAtom L n)) :
    ∃ φ : PPFormula L r, ∀ t : Fin r → D.Carrier, φ.Satisfies D t ↔
      ∃ a : Fin n → D.Carrier, ∀ atom ∈ atoms, atom.Holds D a := by
  refine ⟨⟨n, atoms.map (shiftAtom r)⟩, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨a, _, ha⟩
    exact ⟨a ∘ Fin.natAdd r, fun atom h =>
      (holds_shiftAtom D atom a).1 (ha _ (List.mem_map.mpr ⟨atom, h, rfl⟩))⟩
  · rintro ⟨a, ha⟩
    refine ⟨Fin.append t a, funext (Fin.append_left t a), ?_⟩
    intro atom h
    obtain ⟨original, hmem, rfl⟩ := List.mem_map.mp h
    apply (holds_shiftAtom D original (Fin.append t a)).2
    have hright : Fin.append t a ∘ Fin.natAdd r = a := funext (Fin.append_right t a)
    rw [hright]
    exact ha original hmem

/-- Closing a formula defining the empty relation gives an unsatisfiable sentence.
Conversely, the sentence defines an empty relation with any number of unused free slots. -/
theorem ppDefinable_empty_iff_exists_unsatisfiable (D : Template.{u, v} L) (r : Nat) :
    PPDefinable D (∅ : Set (Fin r → D.Carrier)) ↔
      ∃ φ : PPFormula L 0, ∀ t : Fin 0 → D.Carrier, ¬ φ.Satisfies D t := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ψ, hψ⟩ := exists_formula_ignoring_free (r := 0) D φ.atoms
    refine ⟨ψ, fun t ht => ?_⟩
    obtain ⟨a, ha⟩ := (hψ t).1 ht
    exact (hφ (a ∘ Fin.castAdd φ.numExists)).1 ⟨a, rfl, ha⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨ψ, hψ⟩ := exists_formula_ignoring_free (r := r) D φ.atoms
    refine ⟨ψ, fun t => ⟨?_, False.elim⟩⟩
    intro ht
    obtain ⟨a, ha⟩ := (hψ t).1 ht
    exact hφ (a ∘ Fin.castAdd φ.numExists) ⟨a, rfl, ha⟩

end TopicsUA.CSP
