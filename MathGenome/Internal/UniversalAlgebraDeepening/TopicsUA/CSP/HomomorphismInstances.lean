import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.HomomorphismInstances
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

namespace TopicsUA.CSP

universe u v w

/-- Give the listed variables the relations determined by the listed scopes. -/
abbrev Instance.toRelStructure := @HomomorphismInstancesSpec.structureOfInstance

/-- Preserve the variable count and every listed constraint occurrence. -/
abbrev StructureTable.ofInstance := @HomomorphismInstancesSpec.tableOfInstance

/-- Use each row as one constraint occurrence. -/
abbrev StructureTable.toInstance := @HomomorphismInstancesSpec.instanceOfTable

/-- Interpret each relation as the set of scopes in its tagged rows. -/
abbrev StructureTable.toRelStructure := @HomomorphismInstancesSpec.structureOfTable

/-- The table represents a structure if the numbering identifies all relation tuples. -/
abbrev StructureTable.Represents := @HomomorphismInstancesSpec.represents

abbrev StructureTable.encode := @HomomorphismInstancesSpec.encodeTable
abbrev StructureTable.decode := @HomomorphismInstancesSpec.decodeTable
abbrev exchangeInstanceTableHeader := HomomorphismInstancesSpec.exchangeHeader

theorem Instance.satisfies_iff_isHom {L : Signature.{u}} (I : Instance L)
    (D : Template.{u, v} L) (a : I.Assignment D) :
    I.Satisfies D a ↔ I.toRelStructure.IsHom D.toRelStructure a := by
  constructor
  · intro h s x hx
    exact h ⟨s, x⟩ hx
  · intro h c hc
    exact h c.1 c.2 hc

theorem Instance.satisfiable_iff_nonempty_hom {L : Signature.{u}} (I : Instance L)
    (D : Template.{u, v} L) :
    I.Satisfiable D ↔ Nonempty (I.toRelStructure.Hom D.toRelStructure) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, (I.satisfies_iff_isHom D a).mp ha⟩⟩
  · rintro ⟨⟨a, ha⟩⟩
    exact ⟨a, (I.satisfies_iff_isHom D a).mpr ha⟩

theorem StructureTable.toInstance_toRelStructure {L : Signature.{u}} (T : StructureTable L) :
    T.toInstance.toRelStructure = T.toRelStructure := rfl

theorem StructureTable.ofInstance_toRelStructure {L : Signature.{u}} (I : Instance L) :
    (ofInstance I).toRelStructure = I.toRelStructure := rfl

/-- Every finite structure has an explicit table after numbering its carrier. -/
theorem StructureTable.exists_representation {L : Signature.{u}} (A : RelStructure.{u, v} L)
    [Finite A.Carrier] : ∃ T : StructureTable L, T.Represents A := by
  classical
  let _ := Fintype.ofFinite A.Carrier
  let n := Fintype.card A.Carrier
  let e : Fin n ≃ A.Carrier := (Fintype.equivFin A.Carrier).symm
  let rows : Finset (Constraint L n) :=
    Finset.univ.filter (fun c : Constraint L n => (e ∘ c.2) ∈ A.Rel c.1)
  refine ⟨⟨n, rows.toList⟩, e, ?_⟩
  intro s x
  change (⟨s, x⟩ : Constraint L n) ∈ rows.toList ↔ (fun j => e (x j)) ∈ A.Rel s
  simp [rows, Function.comp_def]

theorem StructureTable.satisfiable_iff_nonempty_hom {L : Signature.{u}}
    (T : StructureTable L) (A : RelStructure.{u, v} L) (D : Template.{u, w} L)
    (hT : T.Represents A) :
    T.toInstance.Satisfiable D ↔ Nonempty (A.Hom D.toRelStructure) := by
  obtain ⟨e, he⟩ := hT
  rw [Instance.satisfiable_iff_nonempty_hom, toInstance_toRelStructure]
  constructor
  · rintro ⟨⟨f, hf⟩⟩
    refine ⟨⟨f ∘ e.symm, ?_⟩⟩
    intro s x hx
    have hrow : e.symm ∘ x ∈ T.toRelStructure.Rel s :=
      (he s (e.symm ∘ x)).mpr (by simpa [Function.comp_def] using hx)
    exact hf s (e.symm ∘ x) hrow
  · rintro ⟨⟨f, hf⟩⟩
    refine ⟨⟨f ∘ e, ?_⟩⟩
    intro s x hx
    exact hf s (e ∘ x) ((he s x).mp hx)

theorem StructureTable.exchangeHeader_encodeInstance {L : Signature.{u}}
    (e : SymbolEnumeration L) (I : Instance L) :
    exchangeInstanceTableHeader (encodeInstance e I) = (ofInstance I).encode e := rfl

theorem StructureTable.exchangeHeader_encode {L : Signature.{u}}
    (e : SymbolEnumeration L) (T : StructureTable L) :
    exchangeInstanceTableHeader (T.encode e) = encodeInstance e T.toInstance := rfl

private theorem exchangeHeader_exchangeHeader (w : Word) :
    exchangeInstanceTableHeader (exchangeInstanceTableHeader w) = w := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem StructureTable.decode_exact {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word)
    (T : StructureTable L) :
    decode e w = some T ↔ T.encode e = w := by
  have hI : (decodeInstance e (exchangeInstanceTableHeader w)).map ofInstance = some T ↔
      decodeInstance e (exchangeInstanceTableHeader w) = some T.toInstance := by
    cases h : decodeInstance e (exchangeInstanceTableHeader w) with
    | none => simp
    | some I =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro h
        exact congrArg toInstance h
      · intro h
        exact congrArg ofInstance h
  change (decodeInstance e (exchangeInstanceTableHeader w)).map ofInstance = some T ↔ _
  rw [hI, decodeInstance_exact, ← exchangeHeader_encode]
  constructor
  · intro h
    simpa only [exchangeHeader_exchangeHeader] using congrArg exchangeInstanceTableHeader h
  · exact congrArg exchangeInstanceTableHeader

theorem exchangeInstanceTableHeader_length (w : Word) :
    (exchangeInstanceTableHeader w).length = w.length := by
  cases w <;> rfl

open Turing.TM2.Stmt in
private def exchangeHeaderMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := pop () (fun _ b => b) <|
    branch Option.isSome
      (push () (fun b => !(b.getD false)) (load (fun _ => none) halt))
      halt

private theorem exchangeHeaderMachine_step (w : Word) :
    exchangeHeaderMachine.step (Turing.initList exchangeHeaderMachine w) =
      some (Turing.haltList exchangeHeaderMachine (exchangeInstanceTableHeader w)) := by
  cases w <;> rfl

@[instance_reducible] private def exchangeHeaderMachineFinite (k : exchangeHeaderMachine.K) :
    Fintype (exchangeHeaderMachine.Γ k) :=
  inferInstanceAs (Fintype Bool)

/-- On either explicit encoding the tuple data are already in the required
format. The machine exchanges the header on its input/output stack. -/
theorem exchangeInstanceTableHeader_polyTime : PolyTime id id exchangeInstanceTableHeader := by
  let m : Turing.TM2ComputableInPolyTime id id exchangeInstanceTableHeader := {
    tm := exchangeHeaderMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun w => by
      change StateTransition.EvalsToInTime exchangeHeaderMachine.step
        (Turing.initList exchangeHeaderMachine (w.map id))
        (some (Turing.haltList exchangeHeaderMachine ((exchangeInstanceTableHeader w).map id)))
        ((1 : Polynomial Nat).eval w.length)
      simp only [List.map_id_fun, Polynomial.eval_one]
      exact ⟨⟨1, exchangeHeaderMachine_step w⟩, le_rfl⟩
  }
  exact ⟨m, ⟨exchangeHeaderMachineFinite⟩⟩

end TopicsUA.CSP
