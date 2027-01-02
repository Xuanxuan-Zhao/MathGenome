import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetProof
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.SetProof
open JointFoundations.FND02 PC2D1.FND04 HilbertSyntax FirstOrder
universe w

namespace API
abbrev Represents := @PC2D1.FND06.SetProof.Represents
abbrev presents := @PC2D1.FND06.SetProof.presents
abbrev premises := @PC2D1.FND06.SetProof.premises
abbrev proves := @PC2D1.FND06.SetProof.proves
end API

open PC2D1.FND04.Hilbert
open private expEquiv jRender sameRender compose transfer from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert
open private avoids from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Deduction

theorem total : Expected.total := by
  constructor
  · intro p
    obtain ⟨b,h,e⟩ := onto p
    exact ⟨_,b,h,e,rfl⟩
  · intro a
    exact ⟨_,basicLocal a,rfl,expandLocal a⟩

theorem roundTrip : Expected.roundTrip := by
  rintro _ _ ⟨b,h,rfl,rfl⟩
  have e : translate (∅ : Theory L) = ∅ := by ext; simp [translate]
  have j := jRender (T := ∅) h
  have d := forward (expEquiv (T := ∅) h).1
  have c := forward (expEquiv (T := ∅) h).2
  rw [← e]
  exact ⟨JointFoundations.FND03.Derives.compose j.2 d,
    JointFoundations.FND03.Derives.compose c j.1⟩

theorem uniqueUpToProof : Expected.uniqueUpToProof := by
  rintro p _ _ ⟨x,hx,ex,rfl⟩ ⟨y,hy,ey,rfl⟩
  exact ⟨compose (expEquiv hx).2 (compose (transfer (sameRender hx hy (ex.trans ey.symm)))
      (expEquiv hy).1),
    compose (expEquiv hy).2 (compose (transfer (sameRender hy hx (ey.trans ex.symm)))
      (expEquiv hx).1)⟩

theorem assignments : Expected.assignments.{w} := by
  rintro α i p _ ⟨b,h,e,rfl⟩ M _ E v
  refine ⟨⟨Function.extend i v (fun _ => Classical.arbitrary M), ?_⟩, ?_⟩
  · funext x
    exact i.injective.extend_apply v _ x
  · intro ρ he
    let _ := Core.interpret E
    have t := truth b ρ
    rw [e,Language.Formula.realize_relabel,he] at t
    exact t.1.trans t.2.symm

private theorem expandFV {b : FOL.WithEq L} (h : Basic b) :
    (Formula.expand b).fv = b.fv := by
  unfold Formula.fv
  induction h with
  | @imp a b ha hb ih jh =>
    cases b <;> simp only [Formula.expand,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv] at jh ⊢ <;>
      simp [ih,jh]
  | _ => simp [Formula.expand, Formula.toFOL, Formula.falsum, FOL.Formula.neg, FOL.Formula.fv, *]

theorem sentences : Expected.sentences := by
  constructor
  · intro s
    obtain ⟨b,h,e⟩ := onto (JointFoundations.FND03.asNamed s)
    refine ⟨⟨Formula.expand b,?_⟩,b,h,e,rfl⟩
    rw [expandFV h, ← free,e]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun x =>
      avoids (m := 0) x (Sum.inl ∘ Empty.elim) (fun y => y.elim) s
  · intro a
    obtain ⟨s,e⟩ := closed a
    exact ⟨s,_,basicLocal a.val,e.symm,expandLocal _⟩

theorem instances : Expected.instances := by
  intro T s hs
  obtain ⟨a,h⟩ := sentences.1 s
  have ha : a ∈ premises T := ⟨s,hs,h⟩
  exact ⟨a,ha,h,⟨.premise a ha⟩⟩

private theorem restrictTerm {n k : ℕ} (t : L.Term (ℕ ⊕ Fin k))
    (f : t.varFinsetLeft → Fin n) (h : ∀ x, (f x).val = x.val) :
    (t.restrictVarLeft f).relabel (Language.BoundedFormula.relabelAux
      (Sum.inl ∘ Fin.val : Fin n → ℕ ⊕ Fin 0) k) =
    t.relabel (Language.BoundedFormula.relabelAux (Sum.inl : ℕ → ℕ ⊕ Fin 0) k) := by
  cases t with
  | func r => exact r.elim
  | var z =>
    cases z with
    | inr => rfl
    | inl x =>
      exact congrArg (fun z : ℕ => (Language.Term.var (Sum.inl z) : L.Term (ℕ ⊕ Fin (0+k)))) (h ⟨x,by simp⟩)

private theorem restrictFormula {n k : ℕ} (p : L.BoundedFormula ℕ k)
    (f : p.freeVarFinset → Fin n) (h : ∀ x, (f x).val = x.val) :
    (p.restrictFreeVar f).relabel (n := 0) (Sum.inl ∘ Fin.val) =
      p.relabel (n := 0) Sum.inl := by
  induction p with
  | falsum => rfl
  | equal =>
    simp only [Language.BoundedFormula.restrictFreeVar, Language.BoundedFormula.relabel,
      Language.BoundedFormula.mapTermRel]
    congr 1 <;> apply restrictTerm <;> exact fun _ => h _
  | rel =>
    simp only [Language.BoundedFormula.restrictFreeVar, Language.BoundedFormula.relabel,
      Language.BoundedFormula.mapTermRel]
    congr 1
    funext i
    apply restrictTerm
    exact fun _ => h _
  | imp a b ih jh =>
    rw [Language.BoundedFormula.restrictFreeVar,Language.BoundedFormula.relabel_imp,
      Language.BoundedFormula.relabel_imp]
    exact congrArg₂ Language.BoundedFormula.imp (ih _ fun _ => h _) (jh _ fun _ => h _)
  | all a ih =>
    rw [Language.BoundedFormula.restrictFreeVar,Language.BoundedFormula.relabel_all,
      Language.BoundedFormula.relabel_all]
    exact congrArg Language.BoundedFormula.all (ih _ h)

theorem finiteContext : Expected.finiteContext := by
  intro a
  let p := encode a.toFOL
  let f : p.freeVarFinset → Fin (p.freeVarFinset.sup id + 1) :=
    fun x => ⟨x.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) x.property)⟩
  refine ⟨_,p.restrictFreeVar f,?_⟩
  simpa [Language.Formula.relabel,p] using restrictFormula p f (fun _ => rfl)

open scoped FirstOrder
private theorem sentenceTruth {s : L.Sentence} {a : Sentence L} (h : presents s a)
    {M : Type w} [L.Structure M] [Nonempty M] (ρ : ℕ → M) :
    a.val.toFOL.Realize ρ ↔ M ⊨ s := by
  obtain ⟨b,_,e,ea⟩ := h
  rw [← ea, ← JointFoundations.FND03.realizeAsNamed s ρ, ← e]
  exact (truth b ρ).2.trans (truth b ρ).1.symm

private theorem modelEquiv (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] :
    Models (premises T) M ↔ M ⊨ T := by
  constructor
  · intro h
    constructor
    intro s hs
    obtain ⟨a,ha,hsa,_⟩ := instances T s hs
    exact (sentenceTruth hsa (fun _ => Classical.arbitrary M)).mp (h a ha _)
  · rintro h a ⟨s,hs,e⟩ ρ
    exact (sentenceTruth e ρ).mpr (T.realize_sentence_of_mem hs)

theorem models : Expected.models.{w} := by
  intro T M _ E
  let _ := Core.interpret E
  exact (modelEquiv T M).trans ⟨fun h s hs => T.realize_sentence_of_mem hs,fun h => ⟨h⟩⟩

private theorem compareProof (T : L.Theory) (s : L.Sentence) (a : Sentence L)
    (h : presents s a) :
    Proves (premises T) a ↔ JointFoundations.FND03.Hilbert.Proves T s := by
  rw [complete]
  refine Iff.trans ?_ (JointFoundations.FND03.strongCompleteness T s).symm
  constructor
  · intro d
    apply Language.Theory.models_sentence_iff.mpr
    intro M
    exact (sentenceTruth h (fun _ => Classical.arbitrary M)).mp
      (d M ((modelEquiv T M).mpr inferInstance) _)
  · intro d M str ne hm ρ
    have := (modelEquiv T M).mp hm
    exact (sentenceTruth h ρ).mpr
      (Language.Theory.models_sentence_iff.mp d (Language.Theory.ModelType.of T M))

theorem proofBridge : Expected.proofBridge := by
  intro T s a h
  have e : proves T s ↔ JointFoundations.FND03.Hilbert.Proves T s := by
    constructor
    · rintro ⟨b,hb,d⟩
      exact (compareProof T s b hb).mp d
    · exact fun d => ⟨a,h,(compareProof T s a h).mpr d⟩
  exact ⟨(compareProof T s a h).trans e.symm,e⟩

/-- An arbitrary interpretation of the signature has exactly one binary
relation and no functions, so no models are lost by quantifying over E. -/
private theorem recover {M : Type w} (S : L.Structure M) :
    ∃ E : M → M → Prop, S = Core.interpret E := by
  obtain ⟨f,r⟩ := S
  refine ⟨fun x y => r symbol ![x,y], ?_⟩
  unfold Core.interpret
  congr 1
  · funext n t
    exact t.elim
  · funext n t v
    obtain ⟨e⟩ := t
    subst n
    change r symbol v = r symbol ![v 0,v 1]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => Fin.elim0 k) j

theorem consequence : Expected.consequence.{w} := by
  intro T s
  obtain ⟨a,h⟩ := sentences.1 s
  constructor
  · intro d M ne E hm
    let _ := Core.interpret E
    exact (sentenceTruth h (fun _ => Classical.arbitrary M)).mp
      (sound ((proofBridge T s a h).1.mpr d) M ((models T E).mpr hm) _)
  · intro hsem
    apply (proofBridge T s a h).2.mpr
    apply (JointFoundations.FND03.strongCompleteness T s).mpr
    apply Language.Theory.models_sentence_iff.mpr
    intro M
    have allModels (N : Type w) [S : L.Structure N] [Nonempty N] [hm : N ⊨ T] :
        N ⊨ s := by
      obtain ⟨E,rfl⟩ := recover S
      let _ := Core.interpret E
      exact hsem N E (fun _ ht => T.realize_sentence_of_mem ht)
    let e : M ≃ ULift.{w} M := Equiv.ulift.symm
    let _ : L.Structure (ULift.{w} M) := e.inducedStructure
    have : ULift.{w} M ⊨ T := Language.StrongHomClass.theory_model e.inducedStructureEquiv
    exact (Language.StrongHomClass.realize_sentence e.inducedStructureEquiv s).mpr
      (allModels (ULift.{w} M))

end PC2D1.FND06.SetProof
