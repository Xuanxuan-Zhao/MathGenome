import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.QSeparation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EffectiveSyntax
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PABase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Hilbert

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C06_02
open FND04 Arithmetic Enumeration EffectiveSyntax C06_01
universe u v
variable {L : Language.{u,v}} (S : Signature L) (j : lang [] →ᴸ L)

theorem separation : Spec.separation := QSeparation.separation

open JointFoundations.FND03 (asNamed substName realizeAsNamed)

private theorem mapRel {α β : Type} (f : α → β) (t : (lang []).Term α) :
    j.onTerm (t.relabel f) = (j.onTerm t).relabel f := by
  induction t <;> simp [Term.relabel,LHom.onTerm, *]

private theorem mapNamedAux {m n} (f : Empty → ℕ ⊕ Fin m)
    (p : (lang []).BoundedFormula Empty n) :
    j.onBoundedFormula (p.relabel f) = (j.onBoundedFormula p).relabel f := by
  induction p with
  | rel r => exact Fin.elim0 r.val
  | _ => simp_all [BoundedFormula.relabel,BoundedFormula.mapTermRel,
      Term.bdEqual,mapRel]

private theorem mapSubT {α β : Type} (f : α → (lang []).Term β) (g : α → L.Term β)
    (h : ∀ x, j.onTerm (f x) = g x) (t : (lang []).Term α) :
    j.onTerm (t.subst f) = (j.onTerm t).subst g := by
  induction t <;> simp [Term.subst,LHom.onTerm, *]

private theorem mapSub (t : Tm []) {n} (p : (lang []).BoundedFormula ℕ n) :
    j.onBoundedFormula (p.subst (FOL.single 1 t)) =
      (j.onBoundedFormula p).subst (Function.update Term.var 1 (j.onTerm t)) := by
  have ht (k : ℕ) := mapSubT j
    (Sum.elim (Term.relabel (Sum.inl : ℕ → ℕ ⊕ Fin k) ∘ FOL.single 1 t)
      (Term.var ∘ Sum.inr))
    (Sum.elim (Term.relabel Sum.inl ∘ Function.update Term.var 1 (j.onTerm t))
      (Term.var ∘ Sum.inr)) (by
        rintro (i|i)
        · by_cases hi : i = 1 <;> simp [FOL.single,hi,mapRel,LHom.onTerm,Term.relabel]
        · rfl)
  induction p with
  | rel r => exact Fin.elim0 r.val
  | _ => simp_all only [BoundedFormula.subst,BoundedFormula.mapTermRel,
      LHom.onBoundedFormula,Term.bdEqual,id_eq]

private theorem numeralComp :
    Computable (fun n => term S (j.onTerm (numeral n))) := by
  let step (x : ℕ) := node 3 (S.fn.num (j.onFunction Op.succ)) (node 0 x 0)
  have hn (k : ℕ) : Primrec₂ (node k) :=
    (Primrec.succ.comp (Primrec₂.natPair.comp (.const k)
      (Primrec₂.natPair.comp .fst .snd))).to₂
  have hs : Primrec step :=
    (hn 3).comp (.const _) ((hn 0).comp .id (.const _))
  refine ((Primrec.nat_iterate (h := fun _ : ℕ => step) .id
    (.const (term S (j.onTerm (numeral 0)))) (hs.comp Primrec.snd).to₂).to_comp).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply',ih]
    simp [numeral,succ,LHom.onTerm,term,tc,pack,List.ofFn_succ,step]

private theorem instances (a : Fm []) (ha : ∀ i ∈ a.fv, i = 1) :
    ∃ p : ℕ → (lang []).Sentence,
      (∀ n, asNamed (p n) = Hilbert.encode (a.inst 1 (numeral n)).toFOL) ∧
      Computable (fun n => sent S (j.onSentence (p n))) := by
  have hv (n : ℕ) : (numeral (P := []) n).varFinset = ∅ := by
    induction n <;> simp [numeral,zero,succ,Term.varFinset, *]
  have hc (n : ℕ) : (a.inst 1 (numeral n)).fv = ∅ := by
    ext i
    rw [HilbertSyntax.Formula.fv,HilbertSyntax.Formula.inst,Hilbert.toSub,FOL.SubProof.free]
    simp only [Finset.notMem_empty,iff_false]
    rintro ⟨x,hx,hi⟩
    rw [ha x hx,FOL.single,Function.update_self,hv] at hi
    exact Finset.notMem_empty _ hi
  choose p hp using fun n => Hilbert.closed ⟨_,hc n⟩
  refine ⟨p,hp,?_⟩
  obtain ⟨sub,hs,_,hsf,_⟩ := ops S
  let b := j.onFormula (Hilbert.encode a.toFOL)
  refine (hs.comp ((Computable.const (form S b)).pair
    ((Computable.const 1).pair (numeralComp S j)))).of_eq ?_
  intro n
  have he : asNamed (p n) = Hilbert.encode (a.inst 1 (numeral n)).toFOL := hp n
  rw [HilbertSyntax.Formula.inst,Hilbert.toSub,Hilbert.substitution] at he
  have hm : asNamed (j.onSentence (p n)) = j.onFormula (asNamed (p n)) :=
    (mapNamedAux j (m := 0) (Sum.inl ∘ Empty.elim) (p n)).symm
  rw [hsf,← (coding S).2.2.2.1,hm,he]
  exact congrArg (form S) (mapSub j (numeral n) (Hilbert.encode a.toFOL)).symm

private theorem transfer (T : L.Theory) (hc : T = cn T)
    (hq : j.onTheory (Hilbert.translate (Q [])) ⊆ T)
    (a : Fm []) (p : (lang []).Sentence) (hp : asNamed p = Hilbert.encode a.toFOL)
    (hd : HilbertSyntax.Derives (Q []) a) : j.onSentence p ∈ T := by
  rw [hc]
  apply Theory.models_sentence_iff.mpr
  intro M
  letI := j.reduct M
  apply (j.realize_onSentence M p).mpr
  let ρ : ℕ → M := fun _ => Classical.arbitrary M
  apply (realizeAsNamed p ρ).mp
  rw [hp]
  apply (Hilbert.truth _ ρ).1.mpr
  refine Hilbert.sound hd M ?_ ρ
  intro s hs η
  obtain ⟨q,hq'⟩ := Hilbert.closed s
  apply (Hilbert.truth _ η).1.mp
  rw [← hq']
  exact (realizeAsNamed q η).mpr ((j.realize_onSentence M q).mp
    (T.realize_sentence_of_mem (hq ⟨q,⟨s,hs,hq'⟩,rfl⟩)))

theorem extensions : Spec.extensions := by
  intro L S j T hc hq hcon
  have hu : ¬ DecidableSet (sent S '' T) := by
    obtain ⟨ha,hb,hd⟩ := C02_06.diagonal
    obtain ⟨a,hv,h⟩ := separation A₀ A₁ ha hb hd
    obtain ⟨p,hp,hcomp⟩ := instances S j a hv
    let C := {n | j.onSentence (p n) ∈ T}
    have sep : Separator A₀ A₁ C := by
      refine ⟨fun n hn => transfer j T hc hq _ _ (hp n) ((h n).1 hn),
        Set.disjoint_left.mpr ?_⟩
      intro n hn hb'
      apply hcon _ hn
      have he : asNamed (p n).not =
          Hilbert.encode (a.inst 1 (numeral n)).neg.toFOL := by
        change (asNamed (p n)).not = (Hilbert.encode (a.inst 1 (numeral n)).toFOL).not
        rw [hp]
      exact transfer j T hc hq _ _ he ((h n).2 hb')
    rintro ⟨b,hb',hk⟩
    apply C02_06.inseparable C sep
    refine ⟨_,hb'.comp hcomp,fun n => ⟨fun hn => (hk _).1 ⟨_,hn,rfl⟩,fun hn =>
      (hk _).2 ?_⟩⟩
    rintro ⟨s,hs,he⟩
    exact hn ((coding S).2.2.1 he ▸ hs : j.onSentence (p n) ∈ T)
  exact ⟨hu,fun hce hfull => hu ((craig S T hc).2.2 hcon hfull
    ((craig S T hc).1.mpr hce))⟩

private def opNum : ∀ {n}, Op n → ℕ
  | _, .zero => 0
  | _, .succ => 1
  | _, .add => 2
  | _, .mul => 3

private def arithmeticSignature : Signature (lang []) where
  fn := {
    num := opNum
    inj := by
      intro n x y h
      cases x <;> cases y <;> simp_all [opNum]
    test := fun c => if c = 0 then 1 else if c = 1 then 2 else if c < 4 then 3 else 0
    comp := (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const 1)
      (Primrec.ite (Primrec.eq.comp .id (.const 1)) (.const 2)
        (Primrec.ite (Primrec.nat_lt.comp .id (.const 4)) (.const 3) (.const 0)))).to_comp
    exactArity := by
      intro c n
      constructor
      · intro h
        have : (c = 0 ∧ n = 0) ∨ (c = 1 ∧ n = 1) ∨ (c = 2 ∧ n = 2) ∨
            (c = 3 ∧ n = 2) := by split_ifs at h <;> omega
        rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨Op.zero,rfl⟩
        · exact ⟨Op.succ,rfl⟩
        · exact ⟨Op.add,rfl⟩
        · exact ⟨Op.mul,rfl⟩
      · rintro ⟨x,rfl⟩
        cases x <;> rfl }
  rel := {
    num := fun r => Fin.elim0 r.val
    inj := fun _ r => Fin.elim0 r.val
    test := fun _ => 0
    comp := .const _
    exactArity := fun _ _ => ⟨fun h => by omega,fun ⟨r,_⟩ => Fin.elim0 r.val⟩ }

theorem trueArithmetic : Spec.trueArithmetic := by
  letI := standard
  let T := (lang []).completeTheory ℕ
  have hq : Hilbert.translate (Q []) ⊆ T := by
    rintro p ⟨s,hs,hp⟩
    apply (realizeAsNamed p (fun _ => 0 : ℕ → ℕ)).mp
    rw [hp]
    exact (Hilbert.truth _ _).1.mpr (PABase.standardPA s (Or.inl hs) _)
  have hc : cn T = T := by
    exact Set.Subset.antisymm (fun _ h =>
      Theory.models_sentence_iff.mp h (Theory.ModelType.of T ℕ))
      (fun _ h => Theory.models_sentence_of_mem h)
  have hcon : ∀ s ∈ T, s.not ∉ T :=
    fun _ hs hneg => (Sentence.realize_not ℕ).mp hneg hs
  have hfull := completeTheory.mem_or_not_mem (lang []) ℕ
  refine ⟨⟨arithmeticSignature⟩,hq,hc,hcon,hfull,?_⟩
  intro S
  have hi : (LHom.id (lang [])).onTheory (Hilbert.translate (Q [])) ⊆ T := by
    rintro _ ⟨s,hs,rfl⟩
    simpa [LHom.onSentence,LHom.onFormula] using hq hs
  have h := (extensions S _ T hc.symm hi hcon).2
  have hn : ¬ ∃ B : (lang []).Theory, CE (sent S '' B) ∧ cn B = T := by
    rintro ⟨B,hb,he⟩
    exact h ⟨B,hb,he.symm⟩ hfull
  exact ⟨hn,fun ht => hn ⟨T,ht,hc⟩⟩

end PC2D1.FND05.C06_02
