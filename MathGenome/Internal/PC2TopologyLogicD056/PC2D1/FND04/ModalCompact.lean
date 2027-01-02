import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalCompact
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ModalFO
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Compactness

namespace PC2D1.FND04.ModalCompact
open FirstOrder FirstOrder.Language ModalFO
universe u v w

theorem namedSat : Expected.namedSat.{u,v,w} := by
  intro L Γ
  constructor
  · rintro ⟨X, ne, I, x, hx⟩
    let := constantsOn.structure (fun _ : Unit => x)
    have : X ⊨ (Formula.equivSentence '' Γ : L[[Unit]].Theory) := by
      apply (Theory.model_iff _).mpr
      rintro _ ⟨φ,hφ,rfl⟩
      exact (Formula.realize_equivSentence X φ).mpr (hx φ hφ)
    exact Theory.Model.isSatisfiable X
  · rintro ⟨M⟩
    let N : Theory.ModelType.{u,v,max u v w} (Formula.equivSentence '' Γ) := M.ulift
    let := (L.lhomWithConstants Unit).reduct N
    refine ⟨N, inferInstance, inferInstance, (L.con () : N), ?_⟩
    intro φ hφ
    exact (Formula.realize_equivSentence N φ).mp
      ((Theory.model_iff _).mp N.is_model _ ⟨φ,hφ,rfl⟩)

theorem compact : Expected.compact.{u,v,w} := by
  intro L Γ
  constructor
  · rintro ⟨X, ne, I, x, hx⟩ Δ hs
    exact ⟨X, ne, I, x, fun φ h => hx φ (hs h)⟩
  intro h
  apply (namedSat.{u,v,w} L Γ).mpr
  apply (JointFoundations.FND03.compactness _).mpr
  intro U hs hf
  let e : L.Formula Unit ≃ L[[Unit]].Sentence := Formula.equivSentence
  have sub : e.symm '' U ⊆ Γ := by
    rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨φ,hφ,rfl⟩ := hs hσ
    exact (e.symm_apply_apply φ).symm ▸ hφ
  have fin := hf.image e.symm
  have sat := h fin.toFinset (by rwa [fin.coe_toFinset])
  rw [fin.coe_toFinset] at sat
  apply ((namedSat.{u,v,w} L _).mp sat).mono
  exact fun σ hσ => ⟨e.symm σ, ⟨σ,hσ,rfl⟩, e.apply_symm_apply σ⟩

theorem reduct : Expected.reduct.{w} := by
  intro S T h X I x φ
  let := (inclusion h).reduct X
  exact (inclusion h).realize_onFormula φ

private theorem inj {S T : Set Modal.Atom} (h : S ⊆ T) : (inclusion h).Injective := by
  constructor
  · intro n f
    exact Empty.elim f
  · intro n a b
    change Symbol S n at a b
    cases a <;> cases b
    · exact fun _ => rfl
    · rename_i p q
      intro he
      change Symbol.pred (S := T) ⟨p.val,h p.property⟩ = Symbol.pred ⟨q.val,h q.property⟩ at he
      exact congrArg (Symbol.pred (S := S)) (Subtype.ext (congrArg (fun r : T => r.val) (Symbol.pred.inj he)))

theorem changeLanguage : Expected.changeLanguage.{w} := by
  classical
  intro S T h Γ
  constructor
  · rintro ⟨X, ne, I, x, hx⟩
    exact ⟨X, ne, (inclusion h).reduct X, x,
      fun φ hφ => (reduct S T h X x φ).mp (hx _ ⟨φ,hφ,rfl⟩)⟩
  · rintro ⟨X, ne, I, x, hx⟩
    let : Inhabited X := ⟨x⟩
    let := (inclusion h).defaultExpansion X
    let := (inj h).isExpansionOn_default X
    refine ⟨X, ne, inferInstance, x, ?_⟩
    rintro _ ⟨φ,hφ,rfl⟩
    exact ((inclusion h).realize_onFormula φ).mpr (hx φ hφ)

theorem finiteConjunction : Expected.finiteConjunction.{u,v,w} := by
  classical
  intro L Γ ψ
  constructor
  · intro ent
    by_contra noFinite
    have sat : PointSat.{u,v,max u v w} L (insert ψ.not Γ) := by
      apply (compact.{u,v,w} L _).mpr
      intro Δ sub
      let D := Δ.erase ψ.not
      have ds : (D : Set (L.Formula Unit)) ⊆ Γ := by
        intro φ hφ
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hφ
        exact (Set.mem_insert_iff.mp (sub hm)).resolve_left hne
      by_contra unsat
      apply noFinite
      refine ⟨D,ds,?_⟩
      intro X ne I x hx
      have allD := Formula.realize_iInf.mp (hx _ (Set.mem_singleton _))
      by_contra hn
      apply unsat
      refine ⟨X,ne,I,x,?_⟩
      intro φ hφ
      by_cases eq : φ = ψ.not
      · subst φ
        exact Formula.realize_not.mpr hn
      exact allD ⟨φ, Finset.mem_erase.mpr ⟨eq,hφ⟩⟩
    obtain ⟨X,ne,I,x,hx⟩ := sat
    exact Formula.realize_not.mp (hx _ (Set.mem_insert _ _))
      (ent X x fun φ hφ => hx φ (Set.mem_insert_of_mem _ hφ))
  · rintro ⟨Δ,sub,ent⟩ X ne I x hx
    apply ent X x
    rintro φ hφ
    rw [Set.mem_singleton_iff] at hφ
    subst φ
    exact Formula.realize_iInf.mpr fun f => hx f.val (sub f.property)

end PC2D1.FND04.ModalCompact
