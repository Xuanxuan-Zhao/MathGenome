import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Monadic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C06_03

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C06_04
open FND04 Arithmetic EffectiveSyntax C06_01 GraphTags
universe u

private abbrev A := lang []

private theorem finiteA : Finite A.Symbols := by
  let f : Fin 4 → A.Symbols := ![.inl ⟨0,Op.zero⟩,.inl ⟨1,Op.succ⟩,
    .inl ⟨2,Op.add⟩,.inl ⟨2,Op.mul⟩]
  apply Finite.of_surjective f
  rintro (⟨n,g⟩|⟨n,r⟩)
  · change Op n at g
    cases g
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · exact Fin.elim0 r.val

private abbrev B := Hilbert.translate (Q [])

private theorem listed (S : Signature A) :
    ∃ l : List A.Sentence, ∀ p, p ∈ l ↔ p ∈ B := by
  choose f hf using fun a : HilbertSyntax.Sentence A => Hilbert.closed a
  refine ⟨((qBodies []).map close).map f, fun p => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,hf a⟩
  · rintro ⟨a,ha,hp⟩
    refine ⟨a,ha,(coding S).2.2.1 ?_⟩
    have h := (coding S).2.2.2.1
    rw [← h, ← h p, hf, hp]

private def query (l : List A.Sentence) (p : A.Sentence) :=
  l.foldr (· ⊓ ·) p.not

private theorem meaning (l : List A.Sentence) (p : A.Sentence)
    (M : Type u) [A.Structure M] :
    M ⊨ query l p ↔ (∀ a ∈ l, M ⊨ a) ∧ ¬ M ⊨ p := by
  induction l with
  | nil => simp [query, Sentence.realize_not]
  | cons a l ih =>
    change M ⊨ (a ⊓ query l p) ↔ _
    simp [Sentence.realize_inf,ih,and_assoc]

private theorem consequence (l : List A.Sentence) (hl : ∀ p, p ∈ l ↔ p ∈ B)
    (p : A.Sentence) :
    p ∈ cn B ↔ ¬ RemoveEquality.Sat.{0,0,u} (query l p) := by
  constructor
  · rintro h ⟨M,ne,I,hq⟩
    obtain ⟨ha,hn⟩ := (meaning l p M).mp hq
    haveI : M ⊨ B := ⟨fun a h => ha a ((hl a).mpr h)⟩
    exact hn (Theory.ModelsBoundedFormula.realize_sentence h M)
  · intro h
    apply (Theory.models_iff_not_satisfiable p).mpr
    rintro ⟨N⟩
    let M := Theory.ModelType.ulift.{0,0,0,u} N
    refine h ⟨M,inferInstance,inferInstance,(meaning l p M).mpr ⟨?_,?_⟩⟩
    · exact fun a ha => Theory.realize_sentence_of_mem (B ∪ {p.not})
        (Or.inl ((hl a).mp ha))
    · exact (Sentence.realize_not M).mp
        (Theory.realize_sentence_of_mem (B ∪ {p.not}) (Or.inr rfl))

private theorem queryCode (S : Signature A) (l : List A.Sentence) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ p, f (sent S p) = sent S (query l p) := by
  have step (k : ℕ) {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun n => node k (f n) (g n)) :=
    (coding S).2.2.2.2.1.comp ((Computable.const k).pair (hf.pair hg))
  have neg {f : ℕ → ℕ} (hf : Computable f) :
      Computable (fun n => node 7 (f n) (node 4 0 0)) := step 7 hf (.const _)
  induction l with
  | nil => exact ⟨_,neg Computable.id,fun p => rfl⟩
  | cons a l ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨_,neg (step 7 (.const (sent S a)) (neg hf)),fun p => ?_⟩
    rw [he]
    rfl

private theorem undecidable (S : Signature A) :
    ¬ Enumeration.DecidableSet (sent S '' cn B) := by
  have cl : cn B = cn (cn B) := by
    apply Set.Subset.antisymm (fun _ h => Theory.models_sentence_of_mem h)
    intro p hp
    apply Theory.models_sentence_iff.mpr
    intro M
    haveI : M ⊨ cn B := ⟨fun _ h => Theory.models_sentence_iff.mp h M⟩
    exact Theory.ModelsBoundedFormula.realize_sentence hp M
  have hi : (LHom.id A).onTheory B ⊆ cn B := by
    rintro _ ⟨s,hs,rfl⟩
    apply Theory.models_sentence_of_mem
    simpa [LHom.onSentence,LHom.onFormula] using hs
  refine (C06_02.extensions S _ _ cl hi ?_).1
  letI := standard
  haveI : ℕ ⊨ B := ⟨fun _ h => C06_02.trueArithmetic.2.1 h⟩
  intro p hp hn
  exact (Sentence.realize_not ℕ).mp (Theory.ModelsBoundedFormula.realize_sentence hn ℕ)
    (Theory.ModelsBoundedFormula.realize_sentence hp ℕ)

theorem boundary : boundarySpec.{u} := by
  letI : Finite A.Symbols := finiteA
  obtain ⟨⟨S⟩,inj,tr,eff,sem⟩ := C06_03.reduction.{0,0,u} A
  refine ⟨Monadic.small,Monadic.injective,Monadic.computableTest,Monadic.algorithm,inj,?_⟩
  rintro ⟨b,hb,correct⟩
  obtain ⟨f,hf,ef⟩ := eff S
  obtain ⟨l,hl⟩ := listed S
  obtain ⟨g,hg,eg⟩ := queryCode S l
  obtain ⟨_,_,valid,_,_,hv,_,_,ev⟩ := tests S
  let check := fun n => b (f (g n))
  have hc : Computable check := hb.comp (hf.comp hg)
  have eqn (p : A.Sentence) : p ∈ cn B ↔ ¬ check (sent S p) = true := by
    unfold check
    rw [eg, ef, correct _ (sem _).1, ← (sem _).2, consequence.{u} l hl]
  apply undecidable S
  refine ⟨_,Computable.cond hv (Computable.cond hc (.const 0) (.const 1)) (.const 0),
    fun n => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,rfl⟩
    simp [(ev _).mpr ⟨p,rfl⟩,Bool.eq_false_iff.mpr ((eqn p).mp hp)]
  · intro hn
    by_cases h : valid n = true
    · obtain ⟨p,rfl⟩ := (ev n).mp h
      have ht : check (sent S p) = true := by
        by_contra he
        exact hn ⟨p,(eqn p).mpr he,rfl⟩
      simp [h,ht]
    · simp [Bool.eq_false_iff.mpr h]

end PC2D1.FND05.C06_04
