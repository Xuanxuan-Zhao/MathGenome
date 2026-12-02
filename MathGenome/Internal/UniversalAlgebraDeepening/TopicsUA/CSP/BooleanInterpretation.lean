import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.BooleanInterpretation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ProjectionRealization
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FinitePreservation

namespace TopicsUA.CSP

open UniversalAlgebra

universe u v w x

private theorem pullback_nonempty {L : Signature.{u}} {M : Signature.{w}}
    {A : Template.{u, v} L} {B : Template.{w, x} M} (I : InterpretationData A B)
    (hsurj : Function.Surjective I.map) {r : Nat} {R : Set (Fin r → B.Carrier)}
    (hR : R.Nonempty) : (I.pullback R).Nonempty := by
  obtain ⟨b, hb⟩ := hR
  choose reps hreps using fun i => hsurj (b i)
  let t (k : Fin (r * I.dimension)) :=
    (reps (finProdFinEquiv.symm k).1).val (finProdFinEquiv.symm k).2
  have hblock (i : Fin r) :
      (fun j => t (finProdFinEquiv (i, j))) = (reps i).val := by
    funext j
    simp only [t, Equiv.symm_apply_apply]
  have hdom (i : Fin r) : (fun j => t (finProdFinEquiv (i, j))) ∈ I.domain := by
    rw [hblock]
    exact (reps i).property
  refine ⟨t, hdom, ?_⟩
  have himage : (fun i => I.map ⟨_, hdom i⟩) = b := by
    funext i
    exact (congrArg I.map (Subtype.ext (hblock i))).trans (hreps i)
  exact himage ▸ hb

private theorem pullback_preserved {L : Signature.{u}} {M : Signature.{w}}
    {A : Template.{u, v} L} {B : Template.{w, x} M} (I : InterpretationData A B)
    {n : Nat} {f : (Fin n → A.Carrier) → A.Carrier}
    (hclosed : Preserves f I.domain) (selected : Fin n)
    (hselect : ∀ rows : Fin n → I.domain,
      I.map ⟨_, hclosed (fun i => (rows i).val) (fun i => (rows i).property)⟩ =
        I.map (rows selected))
    {r : Nat} (R : Set (Fin r → B.Carrier)) : Preserves f (I.pullback R) := by
  intro rows hrows
  choose hdom hmem using hrows
  have houtput (i : Fin r) :
      (fun j => f (fun k => rows k (finProdFinEquiv (i, j)))) ∈ I.domain :=
    hclosed (fun k j => rows k (finProdFinEquiv (i, j))) (fun k => hdom k i)
  refine ⟨houtput, ?_⟩
  have himage : (fun i => I.map ⟨_, houtput i⟩) =
      (fun i => I.map ⟨_, hdom selected i⟩) := by
    funext i
    exact hselect (fun k => ⟨_, hdom k i⟩)
  exact himage ▸ hmem selected

namespace Template

/-- The singleton expansion with no Taylor polymorphism pp-interprets every
Boolean template whose basic relation tables are nonempty. -/
theorem booleanInterpretation {L : Signature.{u}} (D : Template.{u, v} L)
    {M : Signature.{w}} (R : (s : M.Symbol) → Set (Fin (M.arity s) → Bool))
    (noTaylor : ¬ ∃ (n : Nat) (f : (Fin n → D.pinExpansion.Carrier) → D.pinExpansion.Carrier),
      D.pinExpansion.IsPolymorphism f ∧ IsTaylor f)
    (hne : ∀ s, (R s).Nonempty) :
    Nonempty (PPInterpretation D.pinExpansion (BooleanInterpretationSpec.booleanTemplate R)) := by
  classical
  let A := D.pinExpansion
  let B := BooleanInterpretationSpec.booleanTemplate R
  let S := A.polymorphismSignature
  -- Number the coordinates of the binary term tables for the pp formulas.
  let index := Fintype.equivFin (Fin 2 → A.Carrier)
  let table (t : Term S (Fin 2)) := fun j => t.eval A.polymorphismAlgebra (index.symm j)
  let F := Set.range table

  obtain ⟨pick, hidentities⟩ := D.projectionRealization noTaylor
  let P : Algebra S Bool := ⟨fun s a => a (pick s)⟩
  let bits : Fin 2 → Bool := fun i => i == 1

  -- Coinciding tables give a two-variable identity, which also holds on Bool.
  have eval_eq_of_table_eq {p q : Term S (Fin 2)} (h : table p = table q) :
      p.eval P bits = q.eval P bits := by
    apply hidentities ⟨2, (p, q)⟩ _ bits
    intro a
    simpa only [table, Equiv.symm_apply_apply] using congrFun h (index a)

  let map : F → Bool := fun a => (Classical.choose a.property).eval P bits
  have map_table (t : Term S (Fin 2)) : map ⟨table t, ⟨t, rfl⟩⟩ = t.eval P bits := by
    exact eval_eq_of_table_eq (Classical.choose_spec (show table t ∈ F from ⟨t, rfl⟩))

  let I : InterpretationData A B :=
    { dimension := Fintype.card (Fin 2 → A.Carrier), domain := F, map := map }
  have hsurj : Function.Surjective I.map := by
    intro b
    cases b
    · exact ⟨⟨table (.var 0), ⟨.var 0, rfl⟩⟩, map_table (.var 0)⟩
    · exact ⟨⟨table (.var 1), ⟨.var 1, rfl⟩⟩, map_table (.var 1)⟩

  have hclosed (s : S.Symbol) : Preserves (A.polymorphismAlgebra.op s) I.domain := by
    intro rows hrows
    choose terms hterms using hrows
    refine ⟨.app s terms, funext fun j => ?_⟩
    change A.polymorphismAlgebra.op s (fun k => table (terms k) j) =
      A.polymorphismAlgebra.op s (fun k => rows k j)
    exact congrArg (A.polymorphismAlgebra.op s) (funext fun k => congrFun (hterms k) j)

  have hselect (s : S.Symbol) (rows : Fin (S.arity s) → I.domain) :
      I.map ⟨_, hclosed s (fun i => (rows i).val) (fun i => (rows i).property)⟩ =
        I.map (rows (pick s)) := by
    let terms (i : Fin (S.arity s)) := Classical.choose (rows i).property
    have hterms (i : Fin (S.arity s)) : table (terms i) = (rows i).val :=
      Classical.choose_spec (rows i).property
    have htable : table (.app s terms) =
        (fun j => A.polymorphismAlgebra.op s (fun k => (rows k).val j)) := by
      funext j
      exact congrArg (A.polymorphismAlgebra.op s) (funext fun k => congrFun (hterms k) j)
    let output : I.domain :=
      ⟨_, hclosed s (fun i => (rows i).val) (fun i => (rows i).property)⟩
    change I.map output = I.map (rows (pick s))
    have houtput : output = (⟨table (.app s terms), ⟨.app s terms, rfl⟩⟩ : I.domain) :=
      Subtype.ext htable.symm
    rw [houtput]
    exact map_table (.app s terms)

  have hpullback {r : Nat} {Q : Set (Fin r → B.Carrier)} (hQ : Q.Nonempty) :
      PPDefinable A (I.pullback Q) :=
    ppDefinable_of_nonempty_of_preserves (pullback_nonempty I hsurj hQ) (fun {n} f hf =>
      let s : S.Symbol := ⟨n, ⟨f, hf⟩⟩
      pullback_preserved I (hclosed s) (pick s) (hselect s) Q)

  -- The single surjection defines equality and every relation on the quotient.
  refine ⟨⟨I, ?_, hsurj, ?_, fun s => hpullback (hne s)⟩⟩
  · apply ppDefinable_of_nonempty_of_preserves
    · exact ⟨table (.var 0), .var 0, rfl⟩
    · intro n f hf
      exact hclosed ⟨n, ⟨f, hf⟩⟩
  · exact hpullback ⟨fun _ => false, rfl⟩

end Template
end TopicsUA.CSP
