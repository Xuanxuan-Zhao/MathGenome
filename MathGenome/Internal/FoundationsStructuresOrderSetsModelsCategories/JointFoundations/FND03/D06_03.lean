import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.AngularRetraction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LargePrime
import Batteries.Tactic.OpenPrivate

namespace JointFoundations.FND03.AKE
open JointFoundations.FND03.Valued hiding threeSorted denefPas signature divStructure divLanguage
open ValuedSyntax Interpret RingTranslation FirstOrder FirstOrder.Language Sorted
universe u v

theorem primeTransfer : primeTransferType := by
  intro φ
  obtain ⟨N,hN⟩ := (largePrime φ).bddAbove
  refine ⟨N,?_⟩
  intro p hp h
  refine ⟨(PAdic.angularLaw p).1,Laurent.component _,?_⟩
  by_contra e
  exact h.not_ge (hN (a := p) ⟨hp,(PAdic.angularLaw p).1,Laurent.component _,e⟩)

theorem divTransfer : divTransferType := by
  intro φ
  obtain ⟨N,h⟩ := primeTransfer (Pas.divSentence φ)
  refine ⟨N,?_⟩
  intro p hp hn
  obtain ⟨a,b,e⟩ := h p hn
  exact (Pas.divSentence_iff (PAdic.integers p) ⟨_,a⟩ φ).symm.trans
    (e.trans (Pas.divSentence_iff (Laurent.ringOfIntegers (ZMod p)) ⟨_,b⟩ φ))

open private divSat divTr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Pas

private def liftDiv {n : ℕ} (φ : divLanguage.Formula (Fin n)) :
    Sorted.Formula (signature true) (fun _ : Fin n => VFSort.field) :=
  divTr (a := fun _ : Fin n => VFSort.field) (G := []) φ (Sum.elim (fun i => .var (Sum.inl i)) Fin.elim0)

private lemma liftDiv_iff {K : Type u} [Field K] (A : ValuationSubring K)
    (c : Angular A) {n : ℕ} (φ : divLanguage.Formula (Fin n)) (x : Fin n → K) :
    letI := divStructure A
    Holds (denefPas A c) (liftDiv φ) x ↔ φ.Realize x := by
  let := divStructure A
  unfold Holds liftDiv Language.Formula.Realize
  apply divSat
  rintro (i|i)
  · rfl
  · exact i.elim0

private lemma extendFacts {K : Type u} {L : Type v} [Field K] [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} [CharZero (Residue A)]
    {f : K →+* L} (h : AngularRetraction.Elementary A B f) (ha : Henselian A) :
    letI := divStructure A
    letI := divStructure B
    (K ≅[divLanguage] L) ∧ Henselian B ∧ CharZero (Residue B) := by
  let := divStructure A
  let := divStructure B
  let e : K ↪ₑ[divLanguage] L := ⟨f,fun {_} p x => (h.2 _ p x).symm⟩
  refine ⟨e.elementarilyEquivalent,?_,?_⟩
  · intro p
    apply (HenselScheme.ax_iff B p.natDegree).mp _ p le_rfl
    exact (e.map_sentence _).mp ((HenselScheme.ax_iff A _).mpr (fun q _ => ha q))
  · constructor
    intro m n he
    apply Nat.cast_injective (R := Residue A)
    apply (residueMap h.1).injective
    rw [map_natCast,map_natCast,he]

theorem inclusion : inclusionType.{u,v} := by
  intro K L _ _ A B _ _ ha hb f h
  let := divStructure A
  let := divStructure B
  refine ⟨(Interpret.transfer A B).2 f h,?_⟩
  intro hs
  obtain ⟨E,F,_,_,C,D,i,j,g,k,_,_,comm,hi,hj,_,_,sk,c,d,cd⟩ := AngularRetraction.pair h hs
  obtain ⟨_,hc,hz⟩ := extendFacts hi ha
  obtain ⟨_,hd,hw⟩ := extendFacts hj hb
  let := divStructure C
  let := divStructure D
  have eg := Pas.sidesElementary C D hc hd c d g k cd sk.1 sk.2
  intro n p x
  refine (hi.2 n p x).trans (Iff.trans ?_ (hj.2 n p (f ∘ x)).symm)
  have eq : j ∘ (f ∘ x) = g ∘ (i ∘ x) := funext fun t => DFunLike.congr_fun comm.symm (x t)
  rw [eq, ← liftDiv_iff C c, ← liftDiv_iff D d]
  exact Sorted.elementary_apply (L := signature true) (τ := fun _ : Fin n => VFSort.field) _ eg (i ∘ x) (liftDiv p)

private lemma expandField {K : Type u} [Field K] (A : ValuationSubring K)
    [CharZero (Residue A)] (ha : Henselian A) :
    ∃ (E : Type u) (_ : Field E) (C : ValuationSubring E) (_ : Angular C),
      letI := divStructure A
      letI := divStructure C
      (K ≅[divLanguage] E) ∧ Henselian C ∧ CharZero (Residue C) := by
  let := divStructure A
  have hs := (Interpret.transfer A A).2 _ (embedding_id A) (fun _ _ _ => Iff.rfl)
  obtain ⟨E,F,_,_,C,D,i,j,g,k,_,_,_,hi,_,_,_,_,c,_⟩ :=
    AngularRetraction.pair (embedding_id A) hs
  exact ⟨E,_,C,c,extendFacts hi ha⟩

theorem equivalence : equivalenceType.{u} := by
  intro K L _ _ A B _ _ ha hb
  let := divStructure A
  let := divStructure B
  let := orderedModel (Gamma A)
  let := orderedModel (Gamma B)
  let := pureModel (Residue A)
  let := pureModel (Residue B)
  refine ⟨(Interpret.transfer A B).1,?_⟩
  rintro ⟨hg,hr⟩
  obtain ⟨E,_,C,c,e,hc,hz⟩ := expandField A ha
  obtain ⟨F,_,D,d,f,hd,hw⟩ := expandField B hb
  let := divStructure C
  let := divStructure D
  obtain ⟨eg,er⟩ := (Interpret.transfer A C).1 e
  obtain ⟨fg,fr⟩ := (Interpret.transfer B D).1 f
  have hs := Pas.sidesEquiv C D hc hd c d
    (Eq.trans (Eq.symm eg) (Eq.trans hg fg))
    (Eq.trans (Eq.symm er) (Eq.trans hr fr))
  apply elementarilyEquivalent_iff.mpr
  intro p
  exact (elementarilyEquivalent_iff.mp e p).trans
    ((Pas.divSentence_iff C c p).symm.trans ((hs (Pas.divSentence p)).trans
      ((Pas.divSentence_iff D d p).trans (elementarilyEquivalent_iff.mp f p).symm)))

namespace Reduct
local notation "VF" => signature false
local notation "DP" => signature true
variable {V : Type} {a : V → VFSort}

def symbol : ∀ {n b s}, Func false n b s → Func true n b s
  | _, _, _, .vf f => .vf f
  | _, _, _, .rf f => .rf f
  | _, _, _, .zero => .zero
  | _, _, _, .infinity => .infinity
  | _, _, _, .add => .add
  | _, _, _, .neg => .neg
  | _, _, _, .val => .val
  | _, _, _, .res => .res
  | _, _, _, .ac h => nomatch h

def term : ∀ {s}, Sorted.Term VF a s → Sorted.Term DP a s
  | _, .var i => .var i
  | _, .app f t => .app (symbol f) (fun j => term (t j))

def formula : ∀ {Γ}, BFormula VF a Γ → BFormula DP a Γ
  | _, .bot => .bot
  | _, .eq t r => .eq (term t) (term r)
  | _, .rel R t => .rel R (fun j => term (t j))
  | _, .imp p q => .imp (formula p) (formula q)
  | _, .ex s p => .ex s (formula p)

variable {K : Type u} [Field K] (A : ValuationSubring K) (c : Angular A)

lemma eval_term (x : Assignment (threeSorted A) a) {s} (t : Sorted.Term VF a s) :
    eval (denefPas A c) x (term t) = eval (threeSorted A) x t := by
  induction t with
  | var => rfl
  | app f t ih =>
    simp only [term,eval,ih]
    change Func false _ _ _ at f
    cases f <;> first | rfl | contradiction

lemma env_eq {Γ} (x : Assignment (threeSorted A) a) (e : Bound (threeSorted A) Γ) :
    env (denefPas A c) x e = env (threeSorted A) x e := by
  funext j
  cases j <;> rfl

lemma sat (x : Assignment (threeSorted A) a) {Γ} (p : BFormula VF a Γ)
    (e : Bound (threeSorted A) Γ) :
    Satisfies (denefPas A c) x (formula p) e ↔ Satisfies (threeSorted A) x p e := by
  induction p with
  | bot => rfl
  | eq t r =>
    simp only [formula,Satisfies,env_eq A c x e]
    exact iff_of_eq (congrArg₂ Eq (eval_term A c (env _ x e) t) (eval_term A c (env _ x e) r))
  | rel R t =>
    simp only [formula,Satisfies,env_eq A c x e]
    exact iff_of_eq (congrArg ((threeSorted A).rel R)
      (funext fun j => eval_term A c (env _ x e) (t j)))
  | imp _ _ ih ik => exact imp_congr (ih e) (ik e)
  | ex _ _ ih => exact exists_congr fun b => ih (cons _ b e)

lemma truth (p : Sorted.Sentence VF) :
    Holds (denefPas A c) (formula p) (fun j => j.elim) ↔
    Holds (threeSorted A) p (fun j => j.elim) :=
  sat A c (fun j : Empty => j.elim) p (fun j => j.elim0)
end Reduct

theorem threeTransfer : threeTransferType := by
  intro φ
  obtain ⟨N,h⟩ := primeTransfer (Reduct.formula φ)
  refine ⟨N,?_⟩
  intro p hp hn
  obtain ⟨a,b,e⟩ := h p hn
  exact (Reduct.truth (PAdic.integers p) ⟨_,a⟩ φ).symm.trans
    (e.trans (Reduct.truth (Laurent.ringOfIntegers (ZMod p)) ⟨_,b⟩ φ))

end JointFoundations.FND03.AKE
