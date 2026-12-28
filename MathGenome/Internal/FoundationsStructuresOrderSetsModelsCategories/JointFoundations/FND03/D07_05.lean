import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D07_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LfpEval
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LfpRun
import Mathlib.Data.Fintype.Sort

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03 Specs.JointFoundations.FND03.PolyInput
universe u v w
namespace JointFoundations.FND03
open LfpRun
open scoped Classical

private lemma increasingLabel {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {O : L.Relations 2} (h : orderedInput_value M O) {n} (e : Fin n ≃ M) :
    ∃ f : Fin n ≃ M, Ordered O f := by
  let : Fintype M := Fintype.ofEquiv _ e
  let : IsStrictTotalOrder M (fun x y => RelMap O ![x,y]) := h
  let : LinearOrder M := linearOrderOfSTO (fun x y => RelMap O ![x,y])
  let f := monoEquivOfFin M ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
  exact ⟨f.toEquiv, fun _ _ => f.lt_iff_lt⟩

private lemma liftSentence {L : Language.{u,v}} [L.IsRelational] (φ : L.Sentence) :
    ∃ ψ : LfpSentence L, ∀ (M : Type w) [L.Structure M], lfpHolds_value M ψ ↔ M ⊨ φ := by
  refine ⟨fo φ Empty.elim, fun M _ => ?_⟩
  unfold lfpHolds_value
  rw [fo_ok, Subsingleton.elim (Fin.elim0 ∘ (Empty.elim : Empty → Fin 0)) (default : Empty → M)]
  rfl

theorem orderedCapture : orderedCapture_type.{u,v,w} := by
  intro L rel fin d s O P
  constructor
  · rintro ⟨σ,hσ⟩
    obtain ⟨T,det,pt,_,_,ev⟩ := evalLfp.{u,v,w} L s σ
    refine ⟨fun h _ e f => (hσ h e).symm.trans (hσ h f),T,det,pt,?_⟩
    intro M str fm ne h n e
    apply Iff.trans _ (hσ h e)
    simpa [lfpHolds_value] using (ev e Fin.elim0 (fun i => Fin.elim0 i)).1
  · rintro ⟨inv,T,det,pt,dec⟩
    obtain ⟨N,_,_,_,_,_,σ,_,_,_,_,sim⟩ := LfpRun.run.{u,v,w} s O T det pt
    -- The diagrams test all tables, including O, even for unsorted labels.
    obtain ⟨A,hA⟩ := PolyInput.exceptions.{u,v,w} s N P
    obtain ⟨B,hB⟩ := PolyInput.exceptions.{u,v,w} s N (fun _ => True)
    obtain ⟨α,ha⟩ := liftSentence.{u,v,w} A
    obtain ⟨β,hb⟩ := liftSentence.{u,v,w} B.not
    refine ⟨either α (.conj β σ),?_⟩
    intro M str fm ne h n e
    have card {m} (g : Fin m ≃ M) : m = n :=
      Fin.equiv_iff_eq.mp ⟨g.trans e.symm⟩
    have small : M ⊨ A ↔ n < N ∧ P (relationCode_value L s e) := by
      rw [hA]
      constructor
      · rintro ⟨m,hm,g,hg⟩
        obtain rfl := card g
        exact ⟨hm,(inv h g e).mp hg⟩
      · exact fun ⟨hn,hp⟩ => ⟨n,hn,e,hp⟩
    have size : M ⊨ B ↔ n < N := by
      rw [hB]
      constructor
      · rintro ⟨m,hm,g,_⟩
        exact card g ▸ hm
      · exact fun hn => ⟨n,hn,e,trivial⟩
    have large : lfpHolds_value M β ↔ ¬ n < N := by
      rw [hb]
      exact (show M ⊨ B.not ↔ ¬ M ⊨ B from by
        unfold Sentence.Realize
        rw [Formula.realize_not]).trans (not_congr size)
    change lfpSat_value (either α (.conj β σ)) (emptyT M) Fin.elim0 ↔ _
    rw [either_ok,lfpSat_value]
    change lfpHolds_value M α ∨ lfpHolds_value M β ∧ lfpHolds_value M σ ↔ _
    rw [ha,small,large]
    by_cases hn : n < N
    · simp [hn]
    simp only [hn,false_and,false_or,not_false_eq_true,true_and]
    obtain ⟨f,hf⟩ := increasingLabel h e
    have pos : 0 < n := Nat.zero_lt_of_lt (f.symm (Classical.arbitrary M)).isLt
    let b : Data s n := fun i t => decide (RelMap (s i).2 (f ∘ t))
    have ht : ∀ i t, b i t = true ↔ RelMap (s i).2 (f ∘ t) :=
      fun _ _ => decide_eq_true_iff
    have hc : structureCode_value s n pos b = relationCode_value L s f :=
      structureCode_eq s pos f b ht
    rw [(sim pos (le_of_not_gt hn) f hf b ht).1,hc,dec h f]
    exact inv h f e

theorem d07_05 : d07_05_type.{u,v,w} :=
  ⟨@lfpUpdate_mono, orderedCapture⟩

end JointFoundations.FND03
