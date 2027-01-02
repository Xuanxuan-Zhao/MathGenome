import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_04

namespace PC2D1.FND04.Negative
open FirstOrder FOL Deductions
universe u v
variable {L : Language.{u,v}} {e k : Bool} {Γ : Context L e}
  {A B C : Formula L e} {p : Tree L e}

private def P (Γ : Context L e) (A : Formula L e) :=
  {p : Tree L e // Checks false Γ p A}

private def freshName (Γ : Context L e) (s : Finset Nat) :=
  (Γ.foldr (fun h r => insert h.1 (h.2.fv ∪ r)) s).sup id + 1

private theorem avoids (Γ : Context L e) (s : Finset Nat) :
    Available (freshName Γ s) Γ ∧ Fresh (freshName Γ s) Γ ∧ freshName Γ s ∉ s := by
  let n := freshName Γ s
  have hn : n ∉ Γ.foldr (fun h r => insert h.1 (h.2.fv ∪ r)) s := by
    intro h
    have h' := Finset.le_sup (f := id) h
    exact Nat.not_succ_le_self _ h'
  change Available n Γ ∧ Fresh n Γ ∧ n ∉ s
  clear_value n
  induction Γ with
  | nil => exact ⟨by simp [Available], by simp [Fresh], hn⟩
  | cons h Γ ih =>
    simp only [List.foldr_cons, Finset.mem_insert, Finset.mem_union, not_or] at hn
    obtain ⟨ha,hf,hs⟩ := ih hn.2.2
    exact ⟨by simp [Available, hn.1, show n ∉ Γ.map Prod.fst from ha],
      by simpa [Fresh] using And.intro hn.2.1 hf, hs⟩

private def lam (f : ∀ i : Nat, P ((i,A)::Γ) B) : P Γ (A.imp B) :=
  ⟨_, .lam (avoids Γ ∅).1 (f _).2⟩

private def ap (f : P Γ (A.imp B)) (a : P Γ A) : P Γ B :=
  ⟨_, .app f.2 a.2⟩

private def doubleIntro (a : P Γ A) : P Γ A.neg.neg :=
  ap (lam fun _ => lam fun _ =>
    ⟨_, .app (.hyp (.head _)) (.hyp (.tail _ (.head _)))⟩) a

private def negElim (Γ : Context L e) (A : Formula L e) : P Γ (A.neg.neg.neg.imp A.neg) :=
  lam fun _ => lam fun _ =>
    ⟨_, .app (.hyp (.tail _ (.head _)))
      (.lam (avoids _ ∅).1 (.app (.hyp (.head _)) (.hyp (.tail _ (.head _)))))⟩

private theorem instTr (A : Formula L e) (x : Nat) (t : Term L) :
    translate (A.inst x t) = (translate A).inst x t := substitution _ _

private def stable (Γ : Context L e) (A : Formula L e) :
    P Γ ((translate A).neg.neg.imp (translate A)) := by
  cases A with
  | atom | equal | ex | disj => exact negElim Γ _
  | bot =>
    exact lam fun _ => ⟨_, .app (.hyp (.head _)) (.lam (avoids _ ∅).1 (.hyp (.head _)))⟩
  | conj U V =>
    refine lam fun i => ?_
    let Δ := (i,(translate (U.conj V)).neg.neg)::Γ
    let u := ap (stable Δ U) (lam fun _ =>
      ⟨_, .app (.hyp (.tail _ (.head _))) (.lam (avoids _ ∅).1
        (.app (.hyp (.tail _ (.head _))) (.fst (.hyp (.head _)))))⟩)
    let v := ap (stable Δ V) (lam fun _ =>
      ⟨_, .app (.hyp (.tail _ (.head _))) (.lam (avoids _ ∅).1
        (.app (.hyp (.tail _ (.head _))) (.snd (.hyp (.head _)))))⟩)
    exact ⟨_, .pair u.2 v.2⟩
  | imp U V =>
    exact lam fun _ => lam fun _ => ap (stable _ V) (lam fun _ =>
      ⟨_, .app (.hyp (.tail _ (.tail _ (.head _)))) (.lam (avoids _ ∅).1
        (.app (.hyp (.tail _ (.head _)))
          (.app (.hyp (.head _)) (.hyp (.tail _ (.tail _ (.head _)))))))⟩)
  | all x U =>
    refine lam fun i => ?_
    let Δ := (i,(translate (Formula.all x U)).neg.neg)::Γ
    let a := freshName Δ (Formula.all x (translate U)).fv
    have ha := avoids Δ (Formula.all x (translate U)).fv
    let s : P Δ (((translate U).inst x (.var a)).neg.neg.imp ((translate U).inst x (.var a))) := by
      rw [← instTr]
      exact stable Δ (U.inst x (.var a))
    let body := ap s (lam fun _ =>
      ⟨_, .app (.hyp (.tail _ (.head _))) (.lam (avoids _ ∅).1
        (.app (.hyp (.tail _ (.head _))) (.spec (.var a) (.hyp (.head _)))))⟩)
    exact ⟨_, .gen ha.2.1 ha.2.2 body.2⟩
termination_by A.rank
decreasing_by
  all_goals simp [Formula.rank, Formula.inst, SubProof.rank]
  all_goals omega

private def eliminate (C : Formula L e) (d : P Γ A.neg.neg)
    (f : P Γ (A.imp (translate C))) : P Γ (translate C) :=
  ap (stable Γ C) (ap (ap (lam fun _ => lam fun _ => lam fun _ =>
    ⟨_, .app (.hyp (.tail _ (.head _))) (.lam (avoids _ ∅).1
      (.app (.hyp (.tail _ (.head _)))
        (.app (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _)))))⟩) f) d)

private def casesArrow (f : P Γ (A.imp C)) (g : P Γ (B.imp C)) :
    P Γ ((A.disj B).imp C) :=
  ap (ap (lam fun _ => lam fun _ => lam fun _ =>
    ⟨_, .split (.hyp (.head _)) (avoids _ ∅).1
      (.app (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _)))
      (avoids _ ∅).1 (.app (.hyp (.tail _ (.tail _ (.head _)))) (.hyp (.head _)))⟩) f) g

private theorem self (A : Formula L e) (x : Nat) : A.inst x (.var x) = A := by
  unfold Formula.inst single
  rw [Function.update_eq_self, SubProof.identity]

/-- Generalize the discharged minor first. This keeps its local proof
outside the scope of every auxiliary assumption of the elimination. -/
private def existsArrow (B : Formula L e) (x a : Nat)
    (hf : Fresh a Γ) (hb : a ∉ (Formula.ex x B).fv) (hc : a ∉ C.fv)
    (f : P Γ ((B.inst x (.var a)).imp C)) : P Γ ((Formula.ex x B).imp C) := by
  let D := (B.inst x (.var a)).imp C
  let g : P Γ (.all a D) :=
    ⟨_, .gen hf (by simp [Formula.fv]) (by rw [self]; exact f.2)⟩
  refine ap (lam fun i => lam fun j => ?_) g
  let Δ := (j,Formula.ex x B)::(i,Formula.all a D)::Γ
  have fr : Fresh a Δ := by
    simp only [Δ, Fresh, List.mem_cons, forall_eq_or_imp]
    exact ⟨hb, by simp [Formula.fv], hf⟩
  let m := freshName Δ ∅
  have u : Checks false ((m,B.inst x (.var a))::Δ) (.spec (.hyp i) (.var a)) D := by
    rw [← self D a]
    exact .spec _ (.hyp (.tail _ (.tail _ (.head _))))
  exact ⟨_, .unpack (.hyp (.head _)) fr hb hc (avoids Δ ∅).1 (.app u (.hyp (.head _)))⟩

private def eqArrow (h : e = true) (B : Formula L e) (x : Nat) (t s : Term L)
    (f : P Γ (B.inst x t)) : P Γ ((Formula.equal h t s).imp (B.inst x s)) :=
  ap (lam fun _ => lam fun _ =>
    ⟨_, .replace h (.hyp (.head _)) (.hyp (.tail _ (.head _)))⟩) f

private theorem av {i : Nat} : Available i (translated Γ) ↔ Available i Γ := by
  simp [Available, translated, List.map_map, Function.comp_def]

private theorem fr {a : Nat} (h : Fresh a Γ) : Fresh a (translated Γ) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  simpa only [free] using (show a ∉ (translate v.2).fv by rw [free]; exact h v hv)

private def convertTrace {Γ : Context L e} {p A} (t : Trace true Γ p A) : P (translated Γ) (translate A) := by
  match t with
  | .hyp h => exact ⟨_, .hyp (List.mem_map.mpr ⟨_,h,rfl⟩)⟩
  | .pair f₀ g₀ =>
    let f := convertTrace f₀
    let g := convertTrace g₀
    exact ⟨_, .pair f.2 g.2⟩
  | .fst f₀ =>
    let f := convertTrace f₀
    exact ⟨_, .fst f.2⟩
  | .snd f₀ =>
    let f := convertTrace f₀
    exact ⟨_, .snd f.2⟩
  | .inl f₀ =>
    let f := convertTrace f₀
    exact doubleIntro ⟨_, .inl f.2⟩
  | .inr f₀ =>
    let f := convertTrace f₀
    exact doubleIntro ⟨_, .inr f.2⟩
  | @Trace.split _ _ _ Γ d i p j q A B C u₀ hi f₀ hj g₀ =>
    let u := convertTrace u₀
    let f := convertTrace f₀
    let g := convertTrace g₀
    exact eliminate C (A := (translate A).disj (translate B)) u
      (casesArrow ⟨_, .lam (av.mpr hi) f.2⟩ ⟨_, .lam (av.mpr hj) g.2⟩)
  | .lam hi f₀ =>
    let f := convertTrace f₀
    exact ⟨_, .lam (av.mpr hi) f.2⟩
  | .app f₀ g₀ =>
    let f := convertTrace f₀
    let g := convertTrace g₀
    exact ap f g
  | .abort f₀ =>
    let f := convertTrace f₀
    exact ⟨_, .abort f.2⟩
  | .gen hf hb f₀ =>
    let f := convertTrace f₀
    rw [instTr] at f
    exact ⟨_, .gen (fr hf) (by simpa only [Formula.fv, free] using hb) f.2⟩
  | .spec t f₀ =>
    let f := convertTrace f₀
    rw [instTr]
    exact ⟨_, .spec t f.2⟩
  | .pack f₀ =>
    let f := convertTrace f₀
    rw [instTr] at f
    exact doubleIntro ⟨_, .pack f.2⟩
  | @Trace.unpack _ _ _ Γ d x B a i p C u₀ hf hb hc hi f₀ =>
    let u := convertTrace u₀
    let f := convertTrace f₀
    have g : P (translated Γ) (((translate B).inst x (.var a)).imp (translate C)) := by
      rw [← instTr]
      exact ⟨_, .lam (av.mpr hi) f.2⟩
    exact eliminate C u (existsArrow (translate B) x a (fr hf)
      (by simpa only [Formula.fv, free] using hb) (by rwa [free]) g)
  | @Trace.raa _ _ _ Γ i A p he hi f₀ =>
    let f := convertTrace f₀
    exact ap (stable _ A) ⟨_, .lam (av.mpr hi) f.2⟩
  | .refl h t => exact doubleIntro ⟨_, .refl h t⟩
  | @Trace.replace _ _ _ Γ x B d p t s h u₀ f₀ =>
    let u := convertTrace u₀
    let f := convertTrace f₀
    rw [instTr] at f
    refine eliminate (B.inst x s) (A := .equal h t s) u ?_
    rw [instTr]
    exact eqArrow h (translate B) x t s f
  | .alpha f₀ h =>
    let f := convertTrace f₀
    exact ⟨_, .alpha f.2 (alpha h)⟩

def convert (hd : Distinct Γ) (t : Trace true Γ p A) :
    Deduction false (translated Γ) (translate A) :=
  ⟨_, by unfold Distinct translated; rw [List.map_map]; exact hd, (convertTrace t).2⟩

theorem effective {L : Language.{u,v}} {e : Bool} :
    Nonempty (∀ {Γ : Context L e} {p A}, Distinct Γ → Trace true Γ p A →
      Deduction false (translated Γ) (translate A)) := ⟨fun hd t => convert hd t⟩


theorem annotations {L : Language.{u,v}} {e k : Bool}
    {Γ : Context L e} {p A} : Checks k Γ p A ↔ Nonempty (Trace k Γ p A) := by
  constructor
  · intro h
    induction h with
    | hyp h => exact ⟨.hyp h⟩
    | pair _ _ f g =>
      obtain ⟨f⟩ := f
      obtain ⟨g⟩ := g
      exact ⟨.pair f g⟩
    | fst _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.fst f⟩
    | snd _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.snd f⟩
    | inl _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.inl f⟩
    | inr _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.inr f⟩
    | split _ hi _ hj _ u f g =>
      obtain ⟨u⟩ := u
      obtain ⟨f⟩ := f
      obtain ⟨g⟩ := g
      exact ⟨.split u hi f hj g⟩
    | lam hi _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.lam hi f⟩
    | app _ _ f g =>
      obtain ⟨f⟩ := f
      obtain ⟨g⟩ := g
      exact ⟨.app f g⟩
    | abort _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.abort f⟩
    | gen hf hb _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.gen hf hb f⟩
    | spec t _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.spec t f⟩
    | pack _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.pack f⟩
    | unpack _ hf hb hc hi _ u f =>
      obtain ⟨u⟩ := u
      obtain ⟨f⟩ := f
      exact ⟨.unpack u hf hb hc hi f⟩
    | raa he hi _ f =>
      obtain ⟨f⟩ := f
      exact ⟨.raa he hi f⟩
    | refl h t => exact ⟨.refl h t⟩
    | replace h _ _ u f =>
      obtain ⟨u⟩ := u
      obtain ⟨f⟩ := f
      exact ⟨.replace h u f⟩
    | alpha _ h f =>
      obtain ⟨f⟩ := f
      exact ⟨.alpha f h⟩
  · rintro ⟨h⟩
    induction h with
    | hyp h => exact .hyp h
    | pair _ _ f g => exact .pair f g
    | fst _ f => exact .fst f
    | snd _ f => exact .snd f
    | inl _ f => exact .inl f
    | inr _ f => exact .inr f
    | split _ hi _ hj _ u f g => exact .split u hi f hj g
    | lam hi _ f => exact .lam hi f
    | app _ _ f g => exact .app f g
    | abort _ f => exact .abort f
    | gen hf hb _ f => exact .gen hf hb f
    | spec t _ f => exact .spec t f
    | pack _ f => exact .pack f
    | unpack _ hf hb hc hi _ u f => exact .unpack u hf hb hc hi f
    | raa he hi _ f => exact .raa he hi f
    | refl h t => exact .refl h t
    | replace h _ _ u f => exact .replace h u f
    | alpha _ h f => exact .alpha f h

private theorem classicalRules (h : Checks false Γ p A) : Checks true Γ p A := by
  induction h with
  | hyp h => exact .hyp h
  | pair _ _ f g => exact .pair f g
  | fst _ f => exact .fst f
  | snd _ f => exact .snd f
  | inl _ f => exact .inl f
  | inr _ f => exact .inr f
  | split _ hi _ hj _ u f g => exact .split u hi f hj g
  | lam hi _ f => exact .lam hi f
  | app _ _ f g => exact .app f g
  | abort _ f => exact .abort f
  | gen hf hb _ f => exact .gen hf hb f
  | spec t _ f => exact .spec t f
  | pack _ f => exact .pack f
  | unpack _ hf hb hc hi _ u f => exact .unpack u hf hb hc hi f
  | raa he hi _ f => cases he
  | refl h t => exact .refl h t
  | replace h _ _ u f => exact .replace h u f
  | alpha _ h f => exact .alpha f h

private theorem back (Γ : Context L e) (A : Formula L e) :
    Nonempty (Deduction false (translated Γ) (translate A)) →
    Nonempty (Deduction true Γ A) := by
  induction Γ generalizing A with
  | nil =>
    rintro ⟨⟨p,_,hp⟩⟩
    obtain ⟨⟨q,_,hq⟩⟩ := (recovery A).2
    exact ⟨⟨_,List.nodup_nil,.app hq (classicalRules hp)⟩⟩
  | cons h Γ ih =>
    obtain ⟨i,B⟩ := h
    rintro ⟨⟨p,hd,hp⟩⟩
    have distinct : Distinct ((i,B)::Γ) := by
      unfold Distinct translated at hd
      rw [List.map_map] at hd
      exact hd
    change (i :: (translated Γ).map Prod.fst).Nodup at hd
    obtain ⟨hi,hΓ⟩ := List.nodup_cons.mp hd
    obtain ⟨⟨q,hq⟩⟩ := ih (B.imp A) ⟨⟨_,hΓ,.lam hi hp⟩⟩
    obtain ⟨_,_,hw⟩ := Insertion.weakening hq distinct (fun _ hh => .tail _ hh) 0
    exact ⟨⟨_,distinct,.app hw.2 (.hyp (.head _))⟩⟩

theorem labelled {L : Language.{u,v}} {e : Bool} (Γ : Context L e) (A : Formula L e) :
    Nonempty (Deduction true Γ A) ↔ Nonempty (Deduction false (translated Γ) (translate A)) := by
  refine ⟨?_, back Γ A⟩
  rintro ⟨⟨p,hd,hp⟩⟩
  obtain ⟨t⟩ := annotations.mp hp
  exact ⟨convert hd t⟩

private theorem preimageContext (S : Set (Formula L e)) (Δ : Context L e)
    (h : ∀ u ∈ Δ, u.2 ∈ translate '' S) :
    ∃ Γ : Context L e, (∀ u ∈ Γ, u.2 ∈ S) ∧ translated Γ = Δ := by
  induction Δ with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons u Δ ih =>
    obtain ⟨i,B⟩ := u
    obtain ⟨A,ha,rfl⟩ := show B ∈ translate '' S from h _ (.head _)
    obtain ⟨Γ,hΓ,rfl⟩ := ih (fun _ hu => h _ (.tail _ hu))
    refine ⟨(i,A)::Γ, ?_, rfl⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact hΓ _ hv

theorem consequence {L : Language.{u,v}} {e : Bool} (S : Set (Formula L e)) (A : Formula L e) :
    Derives true S A ↔ Derives false (translate '' S) (translate A) := by
  constructor
  · rintro ⟨Γ,hΓ,d⟩
    refine ⟨translated Γ, ?_, (labelled Γ A).mp d⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ⟨_,hΓ v hv,rfl⟩
  · rintro ⟨Δ,hΔ,d⟩
    obtain ⟨Γ,hΓ,rfl⟩ := preimageContext S Δ hΔ
    exact ⟨Γ,hΓ,(labelled Γ A).mpr d⟩

end PC2D1.FND04.Negative
