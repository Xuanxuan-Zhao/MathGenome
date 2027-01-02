import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PrimeWorld
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

namespace PC2D1.FND04.Intuitionistic.PrimeWorld
universe u
variable {P : Type u} {F S : Set (Formula P)} {A B E : Formula P}

private def Has (Γ : Context P) (A : Formula P) := ∃ i, (i,A) ∈ Γ

private theorem fresh (Γ : Context P) : ∃ i, Deductions.Available i (embedContext Γ) := by
  obtain ⟨i, hi⟩ := ((embedContext Γ).map Prod.fst).toFinset.exists_notMem
  exact ⟨i, fun h => hi (List.mem_toFinset.mpr h)⟩

private theorem push {Γ Δ : Context P} {i j : Nat}
    (h : ∀ a ∈ Γ, Has Δ a.2) :
    ∀ a ∈ (i,A)::Γ, Has ((j,A)::Δ) a.2 := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨j, .head _⟩
  · obtain ⟨k,hk⟩ := h a ha
    exact ⟨k, .tail _ hk⟩

private theorem transfer {Γ : Context P} {p : Tree P} (hp : Checks Γ p A) :
    ∀ Δ : Context P, (∀ a ∈ Γ, Has Δ a.2) → ∃ q, Checks Δ q A := by
  induction hp with
  | hyp hm =>
    intro Δ h
    obtain ⟨i,hi⟩ := h _ hm
    exact ⟨_, .hyp hi⟩
  | pair _ _ l r =>
    intro Δ h
    exact (l Δ h).elim fun _ hl => (r Δ h).elim fun _ hr => ⟨_, .pair hl hr⟩
  | fst _ ih => exact fun Δ h => (ih Δ h).elim fun _ e => ⟨_, .fst e⟩
  | snd _ ih => exact fun Δ h => (ih Δ h).elim fun _ e => ⟨_, .snd e⟩
  | inl _ ih => exact fun Δ h => (ih Δ h).elim fun _ e => ⟨_, .inl e⟩
  | inr _ ih => exact fun Δ h => (ih Δ h).elim fun _ e => ⟨_, .inr e⟩
  | abort _ ih => exact fun Δ h => (ih Δ h).elim fun _ e => ⟨_, .abort e⟩
  | app _ _ l r =>
    intro Δ h
    exact (l Δ h).elim fun _ hl => (r Δ h).elim fun _ hr => ⟨_, .app hl hr⟩
  | lam _ _ ih =>
    intro Δ h
    obtain ⟨j,hj⟩ := fresh Δ
    obtain ⟨_,e⟩ := ih _ (push (j := j) h)
    exact ⟨_, .lam hj e⟩
  | split _ _ _ _ _ d l r =>
    intro Δ h
    obtain ⟨j,hj⟩ := fresh Δ
    obtain ⟨_,hd⟩ := d Δ h
    obtain ⟨_,hl⟩ := l _ (push (j := j) h)
    obtain ⟨_,hr⟩ := r _ (push (j := j) h)
    exact ⟨_, .split hd hj hl hj hr⟩

private def Proves (S : Set (Formula P)) (A : Formula P) :=
  ∀ Γ : Context P, (∀ B ∈ S, Has Γ B) → ∃ p, Checks Γ p A

private theorem liftProof (h : Derives S A) : Proves S A := by
  obtain ⟨Δ, hs, _, p, hp⟩ := h
  exact fun Γ hg => transfer hp Γ fun a ha => hg _ (hs a ha)

private theorem contextOf (hf : S.Finite) :
    ∃ Γ : Context P, (∀ h ∈ Γ, h.2 ∈ S) ∧ Deductions.Distinct (embedContext Γ) ∧
      ∀ B ∈ S, Has Γ B := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨[], by simp, List.nodup_nil, by simp⟩
  | @insert A T _ _ ih =>
    obtain ⟨Γ, hs, hd, hg⟩ := ih
    obtain ⟨i,hi⟩ := fresh Γ
    refine ⟨(i,A)::Γ, ?_, List.nodup_cons.mpr ⟨hi,hd⟩, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr (hs a ha)
    · intro B hb
      rcases hb with rfl | hb
      · exact ⟨i,.head _⟩
      · obtain ⟨k,hk⟩ := hg _ hb
        exact ⟨k,.tail _ hk⟩

private theorem derive (hf : S.Finite) (h : Proves S A) : Derives S A := by
  obtain ⟨Γ, hs, hd, hg⟩ := contextOf hf
  exact ⟨Γ,hs,hd,h Γ hg⟩

private theorem hyp (h : A ∈ S) : Proves S A := by
  intro Γ g
  obtain ⟨i,hi⟩ := g A h
  exact ⟨_,.hyp hi⟩

private theorem under {Γ : Context P} (g : ∀ B ∈ S, Has Γ B) (i : Nat) :
    ∀ B ∈ insert A S, Has ((i,A)::Γ) B := by
  intro B hb
  rcases hb with rfl | hb
  · exact ⟨i,.head _⟩
  · obtain ⟨j,hj⟩ := g _ hb
    exact ⟨j,.tail _ hj⟩

private theorem discharge (h : Derives (insert A S) B) : Proves S (.imp A B) := by
  intro Γ g
  obtain ⟨i,hi⟩ := fresh Γ
  obtain ⟨_,hp⟩ := liftProof h _ (under g i)
  exact ⟨_,.lam hi hp⟩

private theorem applyImp (h : Proves S (.imp A B)) (a : Proves S A) : Proves S B := by
  intro Γ g
  obtain ⟨_,hp⟩ := h Γ g
  obtain ⟨_,hq⟩ := a Γ g
  exact ⟨_,.app hp hq⟩

theorem extension (hf : F.Finite) (hc : SubformulaClosed F) (hs : S ⊆ F)
    (_he : E ∈ F) (hn : ¬ Derives S E) :
    ∃ w : World F, S ⊆ w.val ∧ ¬ Derives w.val E := by
  let T := {w : Set (Formula P) | S ⊆ w ∧ w ⊆ F ∧ ¬ Derives w E}
  have ft : T.Finite := hf.powerset.subset fun _ h => h.2.1
  obtain ⟨w, ⟨sw,wf,ne⟩, maxw⟩ := ft.exists_maximal ⟨S, Set.Subset.rfl,hs,hn⟩
  have fw := hf.subset wf
  have add : ∀ A ∈ F, A ∉ w → Derives (insert A w) E := by
    intro A ha na
    by_contra h
    exact na (maxw (y := insert A w)
      ⟨sw.trans (Set.subset_insert _ _), Set.insert_subset ha wf, h⟩
      (Set.subset_insert _ _) (Set.mem_insert _ _))
  suffices hw : IsWorld F w from ⟨⟨w,hw⟩,sw,ne⟩
  refine ⟨wf, ?_, ?_, ?_⟩
  · intro h
    apply ne
    apply derive fw
    intro Γ g
    obtain ⟨_,hp⟩ := liftProof h Γ g
    exact ⟨_,.abort hp⟩
  · intro A ha h
    by_contra na
    exact ne (derive fw (applyImp (discharge (add A ha na)) (liftProof h)))
  · intro A B h
    obtain ⟨ha,hb⟩ := hc A B (.inr (.inl (wf h)))
    by_contra no
    apply ne
    apply derive fw
    intro Γ g
    obtain ⟨i,hi⟩ := fresh Γ
    obtain ⟨_,hd⟩ := hyp h Γ g
    obtain ⟨_,hl⟩ := liftProof (add A ha (fun a => no (.inl a))) _ (under g i)
    obtain ⟨_,hr⟩ := liftProof (add B hb (fun b => no (.inr b))) _ (under g i)
    exact ⟨_,.split hd hi hl hi hr⟩

private theorem close (hf : F.Finite) (w : World F) (ha : A ∈ F)
    (h : Proves w.val A) : A ∈ w.val :=
  w.property.2.2.1 A ha (derive (hf.subset w.property.1) h)

private theorem successor (hf : F.Finite) (hc : SubformulaClosed F)
    (hab : A.imp B ∈ F) (w : World F) (hn : A.imp B ∉ w.val) :
    ∃ v : World F, w ≤ v ∧ A ∈ v.val ∧ B ∉ v.val := by
  obtain ⟨ha,hb⟩ := hc A B (.inr (.inr hab))
  obtain ⟨v, sub, nd⟩ := extension hf hc (Set.insert_subset ha w.property.1) hb
    (fun d => hn (close hf w hab (discharge d)))
  exact ⟨v, fun _ h => sub (.inr h), sub (.inl rfl),
    fun b => nd (derive (hf.subset v.property.1) (hyp b))⟩

variable [Nonempty (World F)]

theorem truth (hf : F.Finite) (hc : SubformulaClosed F) (C : Formula P) (hC : C ∈ F)
    (w : World F) : w ∈ forcing (valuation F) C ↔ C ∈ w.val := by
  induction C generalizing w with
  | atom p => rfl
  | bot =>
    exact ⟨False.elim, fun h => w.property.2.1 (derive (hf.subset w.property.1) (hyp h))⟩
  | conj A B ia ib =>
    obtain ⟨ha,hb⟩ := hc A B (.inl hC)
    rw [forcing, Set.mem_inter_iff, ia ha, ib hb]
    constructor
    · rintro ⟨a,b⟩
      apply close hf w hC
      intro Γ g
      obtain ⟨_,hp⟩ := hyp a Γ g
      obtain ⟨_,hq⟩ := hyp b Γ g
      exact ⟨_,.pair hp hq⟩
    · intro h
      constructor
      · apply close hf w ha
        intro Γ g
        obtain ⟨_,hp⟩ := hyp h Γ g
        exact ⟨_,.fst hp⟩
      · apply close hf w hb
        intro Γ g
        obtain ⟨_,hp⟩ := hyp h Γ g
        exact ⟨_,.snd hp⟩
  | disj A B ia ib =>
    obtain ⟨ha,hb⟩ := hc A B (.inr (.inl hC))
    rw [forcing, Set.mem_union, ia ha, ib hb]
    refine ⟨?_, w.property.2.2.2 A B⟩
    intro h
    apply close hf w hC
    intro Γ g
    rcases h with a | b
    · obtain ⟨_,hp⟩ := hyp a Γ g
      exact ⟨_,.inl hp⟩
    · obtain ⟨_,hp⟩ := hyp b Γ g
      exact ⟨_,.inr hp⟩
  | imp A B ia ib =>
    obtain ⟨ha,hb⟩ := hc A B (.inr (.inr hC))
    constructor
    · intro h
      by_contra hn
      obtain ⟨v, le, a, nb⟩ := successor hf hc hC w hn
      exact nb ((ib hb v).mp (h v le ((ia ha v).mpr a)))
    · intro h v le a
      exact (ib hb v).mpr (close hf v hb (applyImp (hyp (le h)) (hyp ((ia ha v).mp a))))

theorem witness (hf : F.Finite) (hc : SubformulaClosed F) (A B : Formula P)
    (hab : A.imp B ∈ F) (w : World F) (hn : A.imp B ∉ w.val) :
    ∃ v : World F, w ≤ v ∧ v ∈ forcing (valuation F) A ∧ v ∉ forcing (valuation F) B := by
  obtain ⟨ha,hb⟩ := hc A B (.inr (.inr hab))
  obtain ⟨v, le, a, nb⟩ := successor hf hc hab w hn
  exact ⟨v, le, (truth hf hc A ha v).mpr a, fun b => nb ((truth hf hc B hb v).mp b)⟩

end PC2D1.FND04.Intuitionistic.PrimeWorld
