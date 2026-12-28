import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D07_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.EsoEval
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PolyInput
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Tableau

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03 Specs.JointFoundations.FND03.PolyInput
open Specs.JointFoundations.FND03.Tableau
universe u v w
namespace JointFoundations.FND03
namespace Fagin
open scoped Classical
noncomputable section

variable {L : Language.{u,v}} {K : Language.{0,0}} {d n k m : ℕ}

lemma quantify [K.IsRelational] (s : Fin d ≃ (Σ l, K.Relations l)) (φ : (L.sum K).Sentence) :
    ∃ ψ : EsoSentence L, ∀ (M : Type) [L.Structure M],
      esoHolds_value M ψ ↔ ∃ _ : K.Structure M, M ⊨ φ := by
  let a := fun i => (s i).1
  let f : K →ᴸ prefixLanguage a := {
    onFunction := fun _ => isEmptyElim
    onRelation := fun l R => ⟨s.symm ⟨l,R⟩,congrArg Sigma.fst (s.apply_symm_apply ⟨l,R⟩)⟩ }
  let g := (LHom.id L).sumMap f
  refine ⟨⟨d,a,g.onSentence φ⟩,?_⟩
  intro M inst
  constructor
  · rintro ⟨b,h⟩
    let := tableStructure (a := a) b
    let := f.reduct M
    exact ⟨inferInstance,(g.realize_onSentence M φ).mp h⟩
  · rintro ⟨S,h⟩
    let b : Tables M a := fun i => {x | RelMap (s i).2 x}
    let := tableStructure b
    have : f.IsExpansionOn M := by
      refine { map_onRelation := ?_ }
      intro l R x
      have aux (z : Σ l, K.Relations l) (y : Fin z.1 → M) :
          RelMap (f.onRelation z.2) y = RelMap z.2 y := by
        obtain ⟨j,rfl⟩ := s.surjective z
        have eq : f.onRelation (s j).2 = (⟨j,rfl⟩ : {i // a i = (s j).1}) :=
          Subtype.ext (s.symm_apply_apply j)
        rw [eq]
        rfl
      exact aux ⟨l,R⟩ x
    exact ⟨b,(g.realize_onSentence M φ).mpr h⟩

lemma lexAddr {M : Type} {R : M → M → Prop} (e : Fin n ≃ M)
    (he : ∀ i j, R (e i) (e j) ↔ i < j) (x y : Fin k → Fin n) :
    Pi.Lex (· < ·) R (e ∘ x) (e ∘ y) ↔ addr x < addr y := by
  induction k with
  | zero => simp [Pi.Lex,addr]
  | succ k ih =>
    rw [addr,addr,PolyInput.digit_lt (PolyInput.addr_lt _) (PolyInput.addr_lt _),
      ← ih, Fin.val_inj]
    constructor
    · rintro ⟨i,h,l⟩
      cases i using Fin.cases with
      | zero => exact Or.inl ((he _ _).mp l)
      | succ i =>
        exact Or.inr ⟨e.injective (h 0 (Fin.succ_pos _)),i,
          fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj),l⟩
    · rintro (l|⟨h,i,H,l⟩)
      · exact ⟨0,fun j hj => (Fin.not_lt_zero j hj).elim,(he _ _).mpr l⟩
      · refine ⟨i.succ,?_,l⟩
        intro j hj
        cases j using Fin.cases with
        | zero => exact congrArg e h
        | succ j => exact H j (Fin.succ_lt_succ_iff.mp hj)

lemma addresses (e : Fin n ≃ (Fin n)) (h : n^k = m+1) :
    ∃ E : Index m ≃ (Fin k → Fin n), ∀ i, addr (e.symm ∘ E i) = i.val := by
  obtain ⟨f,hf⟩ := PolyInput.numbering n k
  let g := (finCongr h.symm).trans f.symm
  refine ⟨g.trans (Equiv.arrowCongr (Equiv.refl _) e),fun i => ?_⟩
  change addr (e.symm ∘ e ∘ g i) = _
  rw [← Function.comp_assoc,Equiv.symm_comp_self,Function.id_comp,← hf]
  simp [g]


variable {T : Machine}

lemma sorted {e : Fin n ≃ Fin n} {R : Fin n → Fin n → Prop}
    (he : ∀ i j, R (e i) (e j) ↔ i < j)
    {E : Index m ≃ (Fin k → Fin n)} (h : ∀ i, addr (e.symm ∘ E i) = i.val) :
    ∀ i j, Pi.Lex (· < ·) R (E i) (E j) ↔ i < j := by
  intro i j
  have H := lexAddr e he (e.symm ∘ E i) (e.symm ∘ E j)
  rw [← Function.comp_assoc,← Function.comp_assoc,Equiv.self_comp_symm,
    Function.id_comp,Function.id_comp,h,h] at H
  exact H

lemma pathLoaded (read : Option Cell → Letter T.a) (l : List Cell)
    (r : Index m → Config T) (hr : Path T (fun i => read l[i]?) r) :
    ∃ p, loaded T read l p ∧ (p m).state = 0 := by
  let f (i : ℕ) : Index m := ⟨min i m,by omega⟩
  have last (i) (hi : m ≤ i) : f i = Fin.last m := Fin.ext (min_eq_right hi)
  refine ⟨fun i => r (f i),⟨?_,?_⟩,?_⟩
  · change r (f 0) = _
    rw [show f 0 = 0 from Fin.ext (Nat.zero_min m)]
    exact hr.1
  · intro i
    change step_value T (r (f i)) (r (f (i+1)))
    by_cases hi : i < m
    · let j : Fin m := ⟨i,hi⟩
      rw [show f i = j.castSucc from Fin.ext (min_eq_left hi.le),
        show f (i+1) = j.succ from Fin.ext (min_eq_left hi)]
      exact hr.2.2.2 j
    · rw [last i (by omega),last (i+1) (by omega)]
      exact Tableau.acceptStay _ hr.2.1
  · change (r (f m)).state = 0
    rw [last m le_rfl]
    exact hr.2.1

abbrev SumLang (L : Language.{u,v}) (T : Machine) (k : ℕ) := L.sum (lang T k)
def extra (L : Language.{u,v}) {l} (R : Sym T k l) : (SumLang L T k).Relations l :=
  Sum.inr R

def init (read : Option Cell → Letter T.a)
    (φ : Option Cell → (SumLang L T k).Formula (Fin k)) : (SumLang L T k).Sentence :=
  Formula.iAlls (Fin k) (Formula.relabel Sum.inr
    (Formula.iInf fun c : Option Cell => (φ c).imp (Formula.iInf fun a : Letter T.a =>
      ((extra L (Sym.input (T := T) (k := k) a)).formula Term.var).iff
        (PolyInput.test (read c = a)))))

lemma init_ok [L.Structure (Fin n)] [(lang T k).Structure (Fin n)]
    (read : Option Cell → Letter T.a)
    (φ : Option Cell → (SumLang L T k).Formula (Fin k))
    (E : Index m ≃ (Fin k → Fin n)) (l : List Cell)
    (h : ∀ i c, (φ c).Realize (E i) ↔ l[i.val]? = c) :
    Fin n ⊨ init read φ ↔ Prescribed (T := T) false E (fun i => read l[i]?) := by
  unfold Sentence.Realize
  simp only [init, Formula.realize_iAlls, Formula.realize_relabel,
    Sum.elim_comp_inr, Formula.realize_iInf, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_rel,Term.realize_var,PolyInput.test_ok]
  constructor
  · intro H i a
    exact H (E i) _ ((h i _).mpr rfl) a
  · intro H x c hc a
    obtain ⟨i,rfl⟩ := E.surjective x
    rw [← (h i c).mp hc]
    exact H i a


lemma orderLabel {M : Type} [Fintype M] (R : M → M → Prop)
    (h : IsStrictTotalOrder M R) (hn : Fintype.card M = n) :
    ∃ e : Fin n ≃ M, ∀ i j, R (e i) (e j) ↔ i < j := by
  let := linearOrderOfSTO R
  let e := Fintype.orderIsoFinOfCardEq M hn
  exact ⟨e.toEquiv,fun i j => e.lt_iff_lt⟩

variable [L.IsRelational] [Finite (Σ l, L.Relations l)]
abbrev Symbols (L : Language.{u,v}) (d : ℕ) := Fin d ≃ (Σ l, L.Relations l)

def bits (s : Symbols L d) [L.Structure (Fin n)] (e : Fin n ≃ Fin n) : Data s n :=
  fun i t => decide (RelMap (s i).2 (e ∘ t))

lemma code (s : Symbols L d) [L.Structure (Fin n)] [Nonempty (Fin n)]
    (hn : 0 < n) (e : Fin n ≃ Fin n) :
    structureCode_value s n hn (bits s e) = relationCode_value L s e :=
  structureCode_eq s hn e _ (fun _ _ => decide_eq_true_iff)

omit [L.IsRelational] [Finite (Σ l, L.Relations l)] in
lemma initSentence (s : Symbols L d) {r : ℕ} (hr : Ample s r) (hk : r+1 < k)
    (read : Option Cell → Letter T.a) :
    ∃ χ : (SumLang L T k).Sentence,
    ∀ {n m : ℕ} [L.Structure (Fin n)] [(lang T k).Structure (Fin n)],
    d+3 ≤ n → ∀ (e : Fin n ≃ Fin n), (∀ i j, before T k (e i) (e j) ↔ i < j) →
    ∀ E : Index m ≃ (Fin k → Fin n), (∀ i, addr (e.symm ∘ E i) = i.val) →
    (Fin n ⊨ χ ↔ Prescribed (T := T) false E
      (fun i => read (padded s r n (bits s e))[i]?)) := by
  obtain ⟨φ,hφ⟩ := PolyInput.wordFO.{u,v,u,v,0} s
    (LHom.sumInl : L →ᴸ SumLang L T k) (extra L (.lt (T := T) (k := k))) r k hr hk
  refine ⟨init read φ,?_⟩
  intro n m S D hn e he E hE
  apply init_ok
  intro i c
  have H := hφ hn e he (bits s e) (fun _ _ => decide_eq_true_iff) (e.symm ∘ E i) c
  rw [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp,hE] at H
  exact H

def Agrees (s : Symbols L d) (P : Word → Prop) (A : Machine) :=
  ∀ {n : ℕ} [L.Structure (Fin n)] [Nonempty (Fin n)] (e : Fin n ≃ Fin n),
    accepts_value A (relationCode_value L s e) ↔ P (relationCode_value L s e)

set_option maxHeartbeats 800000 in
lemma large (s : Symbols L d) (P : Word → Prop) (hi : invariantClass_value s P)
    (A : Machine) (hp : polyTime_value A) (ha : Agrees s P A) :
    ∃ (N : ℕ) (T : Machine) (k : ℕ) (χ : (SumLang L T k).Sentence),
    ∀ {n : ℕ} [L.Structure (Fin n)] [Nonempty (Fin n)], N ≤ n →
      ((∃ _ : (lang T k).Structure (Fin n), Fin n ⊨ χ) ↔
        P (relationCode_value L s (Equiv.refl (Fin n)))) := by
  obtain ⟨r,k,N,T,read,hr,hk,hN,_,_,sim⟩ := PolyInput.simulation s A hp
  obtain ⟨χ,hχ⟩ := initSentence (T := T) s hr hk read
  let f : lang T k →ᴸ SumLang L T k := LHom.sumInr
  refine ⟨N,T,k,f.onSentence (Tableau.sentence T k false) ⊓ χ,?_⟩
  intro n S ne hn
  have pos : 0 < n := by omega
  let m := n^k-1
  have hm : n^k = m+1 := (Nat.sub_add_cancel (pow_pos pos k)).symm
  have run (e : Fin n ≃ Fin n) := (sim n pos hn (bits s e)).2.2
  constructor
  · rintro ⟨D,H⟩
    rw [Sentence.realize_inf,f.realize_onSentence (Fin n)] at H
    have ho := (Tableau.correct (T := T) (k := k) false).1 (Fin n) H.1
    obtain ⟨e,he⟩ := orderLabel (before T k) ho (Fintype.card_fin n)
    obtain ⟨E,hE⟩ := addresses e hm
    have hw := (hχ (hN.trans hn) e he E hE).mp H.2
    obtain ⟨q,hq,_⟩ := (Tableau.fixedTape ho E (sorted he hE) false _ hw).mp H.1
    have Hacc := (run e).mpr (pathLoaded read _ q hq)
    rw [code] at Hacc
    exact (hi (Fin n) e _).mp ((ha e).mp Hacc)
  · intro H
    let e := Equiv.refl (Fin n)
    have Hacc := (ha e).mpr H
    rw [← code s pos e] at Hacc
    obtain ⟨p,hp,hl⟩ := (run e).mp Hacc
    have hb := ((sim n pos hn (bits s e)).2.1 p hp).2
    obtain ⟨E,hE⟩ := addresses e hm
    have he : ∀ i j, e i < e j ↔ i < j := fun _ _ => Iff.rfl
    let w := fun i : ℕ => read (padded s r n (bits s e))[i]?
    let q := fun i : Index m => p i.val
    have hq : Path T w q := ⟨hp.1,hl,fun i => Nat.le_of_lt_succ (lt_of_lt_of_eq (hb i.val) hm),
      fun i => hp.2 i.val⟩
    let D := Tableau.model E q
    obtain ⟨hw,ht⟩ := Tableau.inputModel E (sorted he hE) w q hq
    refine ⟨D,?_⟩
    rw [Sentence.realize_inf,f.realize_onSentence (Fin n)]
    exact ⟨ht,(hχ (hN.trans hn) e he E hE).mpr hw⟩


lemma small (s : Symbols L d) (P : Word → Prop) (hi : invariantClass_value s P)
    (N : ℕ) :
    ∃ φ : L.Sentence, ∀ {n} [L.Structure (Fin n)] [Nonempty (Fin n)],
      Fin n ⊨ φ ↔ n < N ∧ P (relationCode_value L s (Equiv.refl (Fin n))) := by
  obtain ⟨φ,hφ⟩ := PolyInput.exceptions.{u,v,0} s N P
  refine ⟨φ,?_⟩
  intro n S ne
  rw [hφ]
  constructor
  · rintro ⟨m,hm,e,h⟩
    have eq : m = n := by simpa using Fintype.card_congr e
    subst m
    exact ⟨hm,(hi (Fin n) e _).mp h⟩
  · rintro ⟨hn,h⟩
    exact ⟨n,hn,Equiv.refl _,h⟩

lemma onFin (s : Symbols L d) (P : Word → Prop) (hi : invariantClass_value s P)
    (A : Machine) (hp : polyTime_value A) (ha : Agrees s P A) :
    ∃ ψ : EsoSentence L, ∀ {n} [L.Structure (Fin n)] [Nonempty (Fin n)],
      esoHolds_value (Fin n) ψ ↔ P (relationCode_value L s (Equiv.refl (Fin n))) := by
  obtain ⟨N,T,k,χ,hχ⟩ := large s P hi A hp ha
  obtain ⟨φ,hφ⟩ := small s P hi N
  obtain ⟨δ,hδ⟩ := small s (fun _ => True) (fun _ _ _ _ _ _ _ => Iff.rfl) N
  let f : L →ᴸ SumLang L T k := LHom.sumInl
  obtain ⟨ψ,hψ⟩ := quantify (Tableau.listing T k)
    (f.onSentence φ ⊔ (f.onSentence δ).not ⊓ χ)
  refine ⟨ψ,?_⟩
  intro n S ne
  rw [hψ]
  simp only [Sentence.realize_sup,Sentence.realize_inf,Sentence.realize_not,
    LHom.realize_onSentence,hφ,hδ,and_true,not_lt]
  by_cases hn : N ≤ n
  · simpa [hn,Nat.not_lt.mpr hn] using (hχ hn)
  · have : Nonempty ((lang T k).Structure (Fin n)) :=
      ⟨{ RelMap := fun _ _ => False }⟩
    simp [hn,lt_of_not_ge hn]


/-- A label can be realized on any carrier of the same size, with identical
bits even for relations of arity zero. -/
lemma relabelCode {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {B : Type*} [Finite B] [Nonempty B] (s : Symbols L d)
    (e : Fin n ≃ M) (b : Fin n ≃ B) :
    ∃ _ : L.Structure B, relationCode_value L s b = relationCode_value L s e := by
  let S : L.Structure B := { RelMap := fun R t => RelMap R (e ∘ b.symm ∘ t) }
  refine ⟨S,?_⟩
  have hn : 0 < n := Nat.zero_lt_of_lt (e.symm (Classical.arbitrary M)).isLt
  let data : Data s n := fun i t => decide (RelMap (s i).2 (e ∘ t))
  refine Eq.trans ?_ (structureCode_eq s hn e data (fun _ _ => decide_eq_true_iff))
  symm
  apply structureCode_eq
  intro i t
  change decide (RelMap (s i).2 (e ∘ t)) = true ↔ RelMap (s i).2 (e ∘ b.symm ∘ b ∘ t)
  rw [← Function.comp_assoc b.symm,Equiv.symm_comp_self,Function.id_comp,decide_eq_true_iff]

end
end Fagin

open Fagin in
theorem fagin : fagin_type.{u,v,w} := by
  intro L rel fin d s P hi
  constructor
  · rintro ⟨A,hp,ha⟩
    have hag : Agrees s P A := by
      intro n S ne e
      let b : Fin n ≃ ULift.{w} (Fin n) := Equiv.ulift.symm
      obtain ⟨D,hD⟩ := relabelCode s e b
      rw [← hD]
      exact ha b
    obtain ⟨ψ,hψ⟩ := onFin s P hi A hp hag
    refine ⟨ψ,?_⟩
    intro M S mf ne n e
    have : Nonempty (Fin n) := ne.map e.symm
    obtain ⟨D,hD⟩ := relabelCode s e (Equiv.refl (Fin n))
    rw [← ESO.correct s e,← hD,ESO.correct]
    exact hψ
  · rintro ⟨ψ,hψ⟩
    obtain ⟨T,hp,_,_,_,h⟩ := esoEval.{u,v,w} L s ψ
    exact ⟨T,hp,fun e => ((h e).1).trans (hψ e)⟩

end JointFoundations.FND03

