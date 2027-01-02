import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Frames

namespace PC2D1.FND04.Frames
open FirstOrder Function PC2D1.FND04.FOL PC2D1.FND04.Deductions SubProof Filter
open PC2D1.FND04.Deductions.Insertion
open private Low Low.av Low.fr Low.mono Small Small.form Env Env.mk Env.bind Env.change
  Env.shrink Env.push Env.step Env.low Env.small Env.use Env.room eigen renameProof supply instanceLow cap
  from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
open private ordinary eigenBranch pushed bounded lowEventually instChange unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Frames
universe u v
variable {L : Language.{u,v}}
local notation "V" => Language.Term.var
local notation "T" => Tree L false
local notation "G" => Context L false
local notation "F" => Formula L false
local notation "J" => @Checks L false false
variable {Γ Δ : Context L false} {p q d : Tree L false} {A B C D : Formula L false}
  {a i x n r : Nat} {E : Frame L}

-- A strategy may choose any sufficiently large supply at each move.
inductive Strategy (Γ : G) (C : F) (P : T → Prop) : T → Prop
  | done {p : T} : J Γ p C → P p → Strategy Γ C P p
  | more {p : T} {f : Nat → T} {b : Nat} : Move Γ p C f → (∀ n ≥ b, Strategy Γ C P (f n)) → Strategy Γ C P p

variable {P Q : Tree L false → Prop}
theorem Strategy.check (s : Strategy Γ A P p) : J Γ p A := by
  cases s with
  | done h _ => exact h
  | more h _ => exact h.checks.1

theorem Strategy.lift (s : Strategy Γ A P p) (K : T → T)
    (liftMove : ∀ {t f}, Move Γ t A f → Move Δ (K t) B (fun n => K (f n)))
    (finish : ∀ {t}, J Γ t A → P t → Strategy Δ B Q (K t)) :
    Strategy Δ B Q (K p) := by
  induction s with
  | done h a => exact finish h a
  | more h _ ih => exact .more (liftMove h) ih

theorem Strategy.conv (s : Strategy Γ A P p) (e : A.Alpha B) : Strategy Γ B P p :=
  s.lift id (fun h => .alpha h e) (fun h a => .done (.alpha h e) a)

theorem Strategy.reduct (s : Strategy Γ A Normal p) (hd : Distinct Γ) :
    NormalReduct Γ A p := by
  refine ⟨⟨hd,s.check⟩,?_⟩
  induction s with
  | done h a => exact ⟨_,.refl,⟨hd,h⟩,a⟩
  | @more _ _ c h _ ih =>
    obtain ⟨b,hb⟩ := (preservation hd h).2
    obtain ⟨m,hm,t,u,v,w⟩ := ((eventually_ge_atTop b).and (eventually_atTop.mpr ⟨c,ih⟩)).exists
    exact ⟨t,u.head (hb m hm).2,v,w⟩

theorem Strategy.next {f : Nat → T} (h : Move Γ p C f)
    (s : ∀ᶠ n in atTop, Strategy Γ C P (f n)) : Strategy Γ C P p := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp s
  exact .more h hb

open private shift consCode relCons trel tcomp tcong tfree from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
open Formula

private def up (τ : Nat → Term L) (n : Nat) : Term L :=
  if n = 1 then V 1 else (τ (if n % 2 = 0 then n else n-2)).relabel shift

private theorem upShift (τ : Nat → Term L) (n : Nat) :
    up τ (shift n) = (τ n).relabel shift := by
  unfold up shift
  split_ifs <;> first | rfl | omega

private def decode (τ : Nat → Term L) : F → F
  | .atom r ts => .atom r (fun i => (ts i).subst τ)
  | .bot => .bot
  | .conj a b => .conj (decode τ a) (decode τ b)
  | .disj a b => .disj (decode τ a) (decode τ b)
  | .imp a b => .imp (decode τ a) (decode τ b)
  | .all x a => .all x (decode (up τ) a)
  | .ex x a => .ex x (decode (up τ) a)

private theorem decodeCode (A : F) (σ τ : Nat → Term L) (l k : List Nat)
    (h : ∀ z ∈ A.fv, (σ z).relabel (leafCode k) = τ (leafCode l z)) :
    (A.subst σ).alphaCode k = decode τ (A.alphaCode l) := by
  induction A generalizing σ τ l k with
  | bot => rfl
  | equal e => cases e
  | atom r ts =>
    simp only [subst,alphaCode,decode]
    congr 1
    funext i
    rw [trel,tcomp,trel,tcomp]
    apply tcong
    intro z hz
    rw [← trel]
    exact h z (by simp [fv]; exact ⟨i,hz⟩)
  | conj a b ia ib | disj a b ia ib | imp a b ia ib =>
    simp only [subst, alphaCode, decode]
    rw [ia σ τ l k (fun z hz => h z (Finset.mem_union_left _ hz)),
        ib σ τ l k (fun z hz => h z (Finset.mem_union_right _ hz))]
  | all x a ih | ex x a ih =>
    simp only [subst,alphaCode,decode]
    congr 1
    apply ih
    intro z hz
    by_cases ne : z = x
    · simp [ne,leafCode,up]
    have hm := Finset.mem_erase.mpr ⟨ne,hz⟩
    rw [update_of_ne ne, relCons _ _ _ (fresh a x σ z hm), h z hm, consCode l ne, upShift]

private theorem instAlpha {y} (h : A.alphaCode [x] = B.alphaCode [y]) (t : Term L) :
    (A.inst x t).Alpha (B.inst y t) := by
  let τ := update V 1 (t.relabel (leafCode []))
  have f (D : F) (j : Nat) : (D.inst j t).alphaCode [] = decode τ (D.alphaCode [j]) := by
    apply decodeCode
    intro z _
    by_cases he : z = j
    · simp [he,single,τ,leafCode]
    simp [he,single,τ,leafCode,show 2*z ≠ 1 by omega]
  exact (f A x).trans ((congrArg (decode τ) h).trans (f B y).symm)

private def occurs (z : Nat) : F → Prop
  | .atom _ ts => ∃ i, z ∈ (ts i).varFinset
  | .bot => False
  | .conj a b | .disj a b | .imp a b => occurs z a ∨ occurs z b
  | .all _ a | .ex _ a => occurs z a

private theorem occ (A : F) (z : Nat) (l : List Nat) :
    occurs (2*z) (A.alphaCode l) ↔ z ∈ A.fv ∧ z ∉ l := by
  induction A generalizing l with
  | equal e => cases e
  | atom r ts =>
    simp only [alphaCode,occurs,trel,tfree,fv,Finset.mem_biUnion,Finset.mem_univ,true_and]
    simp only [Language.Term.varFinset,Finset.mem_singleton,leafCode]
    constructor
    · rintro ⟨i,x,hx,e⟩
      split at e
      · omega
      · obtain rfl : z = x := by omega
        exact ⟨⟨i,hx⟩,by assumption⟩
    · rintro ⟨⟨i,hi⟩,hz⟩
      exact ⟨i,z,hi,by simp [hz]⟩
  | _ => simp_all [alphaCode,occurs,fv] <;> grind

private theorem freeAlpha (h : A.Alpha B) : A.fv = B.fv := by
  ext z
  simpa only [occ,List.not_mem_nil,not_false_eq_true,and_true] using
    (iff_of_eq (congrArg (occurs (2*z)) h))


private def Same (Γ Δ : G) :=
  Γ.map Prod.fst = Δ.map Prod.fst ∧
  (∀ i A, (i,A) ∈ Γ → ∃ B, (i,B) ∈ Δ ∧ B.Alpha A) ∧
  ∀ a, Fresh a Γ → Fresh a Δ

private theorem extend (h : Same Γ Δ) (i : Nat) (e : B.Alpha A) :
    Same ((i,A)::Γ) ((i,B)::Δ) := by
  refine ⟨by simp [h.1],?_,?_⟩
  · intro j C hj
    rcases List.mem_cons.mp hj with eq|hj
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨_,.head _,e⟩
    obtain ⟨D,u,v⟩ := h.2.1 j C hj
    exact ⟨D,.tail _ u,v⟩
  · intro a ha j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · change a ∉ B.fv
      rw [freeAlpha e]
      exact ha _ (.head _)
    exact h.2.2 a (fun k hk => ha _ (.tail _ hk)) j hj

private theorem av (h : Same Γ Δ) (u : Available i Γ) : Available i Δ :=
  fun e => u (h.1.symm ▸ e : i ∈ Γ.map Prod.fst)

private theorem transport (hp : J Γ p A) (h : Same Γ Δ) : J Δ p A := by
  induction hp generalizing Δ with
  | hyp u =>
    obtain ⟨_,v,w⟩ := h.2.1 _ _ u
    exact .alpha (.hyp v) w
  | pair _ _ f g => exact .pair (f h) (g h)
  | fst _ f => exact .fst (f h)
  | snd _ f => exact .snd (f h)
  | inl _ f => exact .inl (f h)
  | inr _ f => exact .inr (f h)
  | split _ u _ v _ f g l =>
    exact .split (f h) (av h u) (g (extend h _ rfl)) (av h v) (l (extend h _ rfl))
  | lam u _ f => exact .lam (av h u) (f (extend h _ rfl))
  | app _ _ f g => exact .app (f h) (g h)
  | abort _ f => exact .abort (f h)
  | gen u v _ f => exact .gen (h.2.2 _ u) v (f h)
  | spec t _ f => exact .spec t (f h)
  | pack _ f => exact .pack (f h)
  | unpack _ u v w z _ f g =>
    exact .unpack (f h) (h.2.2 _ u) v w (av h z) (g (extend h _ rfl))
  | alpha _ e f => exact .alpha (f h) e
  | raa e | refl e | replace e => cases e

private theorem changeHead (hp : J ((i,A)::Γ) p C) (e : B.Alpha A) : J ((i,B)::Γ) p C :=
  transport hp (extend ⟨rfl,fun _ _ h => ⟨_,h,rfl⟩,fun _ h => h⟩ i e)

private abbrev N (Γ : G) (A : F) := Strategy Γ A Normal

private def Elim (L : Language.{u,v}) (r : Nat) :=
  ∀ {Γ : Context L false} {p : Tree L false} {A C : Pure L} {E : Frame L}, A.rank ≤ r →
    Checks false Γ p A → Normal p → Fits Γ E A C → NormalMinors E → N Γ C (plug E p)

private def Result (r : Nat) (k : Bool) (A : F) (p : T) :=
  Normal p ∧ (k = true → Neutral p ∨ A.rank ≤ r)

private abbrev S (Γ : G) (r : Nat) (k : Bool) (A : F) :=
  Strategy Γ A (Result r k A)

private theorem asN {k} (h : S Γ r k A p) : N Γ A p :=
  h.lift id (fun m => m) (fun {_} u v => .done u v.1)

private theorem toS (h : N Γ A p) : S Γ r false A p :=
  h.lift id (fun m => m) (fun {_} u v => .done u ⟨v,by simp⟩)

private theorem convertS {k} (h : S Γ r k A p) (e : A.Alpha B) : S Γ r k B p := by
  refine h.lift id (fun m => .alpha m e) (fun {_} u v => .done (.alpha u e) ⟨v.1,?_⟩)
  rw [← rankAlpha _ _ e]
  exact v.2

private theorem spine (elim : Elim L r) {k} (s : S Γ r true A p) (hf : Fits Γ E A B)
    (hm : NormalMinors E) (hn : ∀ {t : T}, Neutral t → Result r k B (plug E t))
    (le : k = true → B.rank ≤ A.rank) : S Γ r k B (plug E p) := by
  refine s.lift (plug E) (fun m => .major m hf) ?_
  intro t u v
  rcases v.2 rfl with h|h
  · exact .done (hf.apply u) (hn h)
  exact (elim h u v.1 hf hm).lift id (fun m => m)
    (fun {_} a b => .done a ⟨b,fun e => .inr ((le e).trans h)⟩)

private theorem splitN {j} (hd : J Γ d (.disj A B)) (nd : Neutral d)
    (hi : Available i Γ) (hp : N ((i,A)::Γ) C p)
    (hj : Available j Γ) (hq : N ((j,B)::Γ) C q) :
    N Γ C (.split d i p j q) :=
  hp.lift (fun t => .split d i t j q) (fun m => .splitL hd hi m hj hq.check)
    fun {_} u v => hq.lift (fun t => .split d i _ j t) (fun m => .splitR hd hi u hj m)
      fun {_} w z => .done (.split hd hi u hj w) (.split nd v z)

private theorem unpackN (hd : J Γ d (.ex x B)) (nd : Neutral d)
    (ha : Fresh a Γ) (hb : a ∉ (Formula.ex x B).fv) (hc : a ∉ C.fv)
    (hi : Available i Γ) (hp : N ((i,B.inst x (V a))::Γ) C p) :
    N Γ C (.unpack d a i p) :=
  hp.lift (fun t => .unpack d a i t) (fun m => .unpackBody hd ha hb hc hi m)
    fun {_} u v => .done (.unpack hd ha hb hc hi u) (.unpack nd v)


private def View (k : Bool) : T → Prop
  | .hyp _ => True
  | .fst p | .snd p | .spec p _ => Neutral p
  | .app p q => Neutral p ∧ Normal q
  | .pair p q => k = false ∧ Normal p ∧ Normal q
  | .inl p _ | .inr _ p | .lam _ _ p | .gen _ _ _ p | .pack _ _ _ p => k = false ∧ Normal p
  | .split d _ p _ q => k = false ∧ Neutral d ∧ Normal p ∧ Normal q
  | .unpack d _ _ p => k = false ∧ Neutral d ∧ Normal p
  | .abort _ p => k = false ∧ Neutral p
  | _ => False

private theorem view {k} (h : Shape k p) : View k p := by
  cases h with
  | neutral h => cases h <;> simp [View, Neutral, Normal, *]
  | _ => simp [View, Neutral, Normal, *]

private def Good (r : Nat) (Γ : G) (ρ : Nat → T) :=
  ∀ j A, (j,A) ∈ Γ → Result r true A (ρ j)

private theorem Good.bind {ρ} (h : Good r Γ ρ) (i n : Nat) (A : F) :
    Good r ((i,A)::Γ) (update ρ i (.hyp n)) := by
  intro j B hj
  by_cases he : j = i
  · rw [he,update_self]
    exact ⟨.neutral .hyp,fun _ => .inl .hyp⟩
  rw [update_of_ne he]
  exact h j B ((List.mem_cons.mp hj).resolve_left fun eq => he (Prod.mk.inj eq).1)


private theorem appS {k} (e : Elim L r) (h : S Γ r true (.imp A B) p) (g : N Γ A q) :
    S Γ r k B (.app p q) := by
  refine g.lift (.app p) (fun m => .minor h.check m) ?_
  intro t u v
  exact spine e h (.app u) v (fun z => ⟨.neutral (.app z v),fun _ => .inl (.app z v)⟩)
    (by simp only [Formula.rank]; omega)

private theorem splitS {j} (e : Elim L r) (h : S Γ r true (.disj A B) d)
    (hi : Available i Γ) (hp : N ((i,A)::Γ) C p)
    (hj : Available j Γ) (hq : N ((j,B)::Γ) C q) :
    S Γ r false C (.split d i p j q) := by
  refine hp.lift (fun t => .split d i t j q) (fun m => .splitL h.check hi m hj hq.check) ?_
  intro t u v
  refine hq.lift (fun s => .split d i t j s) (fun m => .splitR h.check hi u hj m) ?_
  intro s w z
  exact spine e h (.split hi u hj w) ⟨v,z⟩ (fun l => ⟨.split l v z,by simp⟩) (by simp)

private theorem unpackS (e : Elim L r) (h : S Γ r true (.ex x B) d)
    (ha : Fresh a Γ) (hb : a ∉ (Formula.ex x B).fv) (hc : a ∉ C.fv)
    (hi : Available i Γ) (hp : N ((i,B.inst x (V a))::Γ) C p) :
    S Γ r false C (.unpack d a i p) := by
  refine hp.lift (fun t => .unpack d a i t) (fun m => .unpackBody h.check ha hb hc hi m) ?_
  intro t u v
  exact spine e h (.unpack ha hb hc hi u) v (fun l => ⟨.unpack l v,by simp⟩) (by simp)

set_option maxHeartbeats 1600000 in
private theorem normalizeSplice (e : Elim L r) (hp : J Γ p A) {k} (sh : Shape k p) :
    ∃ b : Nat, ∀ {Δ : G} {ρ σ n m}, Env false Γ Δ ρ σ n m b → Good r Γ ρ →
      S Δ r k (A.subst σ) (p.splice ρ σ n) := by
  induction hp generalizing k with
  | hyp h =>
    refine ⟨0,?_⟩
    intro Δ ρ σ n m H g
    refine .done (Env.use H _ _ h Δ (fun _ h => h) (Low.mono (Env.low H) (by have := Env.room H; omega)))
      ⟨(g _ _ h).1,fun _ => ?_⟩
    rw [SubProof.rank]
    exact (g _ _ h).2 rfl
  | alpha _ he ih =>
    obtain ⟨b,f⟩ := ih sh
    exact ⟨b,fun H g => convertS (f H g) (congruence _ _ _ _ he (fun _ _ => rfl))⟩
  | pair _ _ ih jh =>
    obtain ⟨rfl,u,v⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    obtain ⟨c,l⟩ := jh v
    refine ⟨b+c,?_⟩
    intro Δ ρ σ n m H g
    have hp := asN (f (Env.shrink H (by omega)) g)
    have hq := asN (l (Env.shrink H (by omega)) g)
    apply toS
    exact hp.lift (fun t => .pair t _) (fun m => .pairL m hq.check) fun {_} a b =>
      hq.lift (.pair _) (fun m => .pairR a m) fun {_} c d => .done (.pair a c) (.pair b d)
  | fst _ ih =>
    obtain ⟨b,f⟩ := ih (show Neutral _ from view sh)
    exact ⟨b,fun H g => spine e (f H g) .fst trivial
      (fun z => ⟨.neutral (.fst z),fun _ => .inl (.fst z)⟩) (by simp only [Formula.subst, Formula.rank]; omega)⟩
  | snd _ ih =>
    obtain ⟨b,f⟩ := ih (show Neutral _ from view sh)
    exact ⟨b,fun H g => spine e (f H g) .snd trivial
      (fun z => ⟨.neutral (.snd z),fun _ => .inl (.snd z)⟩) (by simp only [Formula.subst, Formula.rank]; omega)⟩
  | inl _ ih =>
    obtain ⟨rfl,u⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    exact ⟨b,fun H g => toS ((asN (f H g)).lift (fun t => .inl t _) (fun m => .inl m)
      fun {_} a z => .done (.inl a) (.inl z))⟩
  | inr _ ih =>
    obtain ⟨rfl,u⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    exact ⟨b,fun H g => toS ((asN (f H g)).lift (.inr _) (fun m => .inr m)
      fun {_} a z => .done (.inr a) (.inr z))⟩
  | @split Γ d i p j q A B C _ hi _ hj _ ih jh kh =>
    obtain ⟨rfl,u,v,w⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    obtain ⟨c,l⟩ := jh v
    obtain ⟨s,t⟩ := kh w
    refine ⟨b+c+s+1+cap A.fv+cap B.fv,?_⟩
    intro Δ ρ σ n m H g
    exact splitS e (f (Env.shrink H (by omega)) g) (Low.av (Env.low H))
      (asN (l (Env.push H hi (by omega) (by omega)) (g.bind _ _ _))) (Low.av (Env.low H))
      (asN (t (Env.push H hj (by omega) (by omega)) (g.bind _ _ _)))
  | @lam Γ i A p B hi _ ih =>
    obtain ⟨rfl,u⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    refine ⟨b+1+cap A.fv,?_⟩
    intro Δ ρ σ n m H g
    have h := asN (f (Env.push H hi (by omega) (by omega)) (g.bind _ _ _))
    exact toS (h.lift (.lam n _) (fun z => .lam (Low.av (Env.low H)) z)
      fun {_} a z => .done (.lam (Low.av (Env.low H)) a) (.lam z))
  | app _ _ ih jh =>
    obtain ⟨u,v⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    obtain ⟨c,l⟩ := jh v
    refine ⟨b+c,?_⟩
    intro Δ ρ σ n m H g
    exact appS e (f (Env.shrink H (by omega)) g) (asN (l (Env.shrink H (by omega)) g))
  | abort _ ih =>
    obtain ⟨rfl,u⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    exact ⟨b,fun H g => spine e (f H g) .abort trivial
      (fun z => ⟨.abort z,by simp⟩) (by simp)⟩
  | @gen Γ x B a p ha hb _ ih =>
    obtain ⟨rfl,u⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    refine ⟨b+1+cap (Formula.all x B).fv,?_⟩
    intro Δ ρ σ n m H g
    have lo := Small.form (Env.small H) (A := Formula.all x B) (by omega)
    have hn : n ∉ ((Formula.all x B).subst σ).fv := fun he => (lt_irrefl _) (lo _ he)
    have h := (asN (f (Env.change (Env.step (Env.shrink H (r := b+1) (by omega))) ha (Nat.lt_succ_self n)) g)).conv
      (eigen B x a n σ hb)
    exact toS (h.lift (.gen _ _ n) (fun z => .gen (Low.fr (Env.low H)) hn z)
      fun {_} a z => .done (.gen (Low.fr (Env.low H)) hn a) (.gen z))
  | @spec Γ p x B t _ ih =>
    obtain ⟨b,f⟩ := ih (show Neutral _ from view sh)
    refine ⟨b,?_⟩
    intro Δ ρ σ n m H g
    refine convertS (spine e (f H g) (.spec (t.subst σ)) trivial
      (fun z => ⟨.neutral (.spec z),fun _ => .inl (.spec z)⟩) ?_)
      (Eq.symm (commute B x _ t σ (fresh B x σ)))
    simp only [Formula.rank,Formula.inst,SubProof.rank]
    omega
  | @pack Γ x B t p _ ih =>
    obtain ⟨rfl,u⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    refine ⟨b,?_⟩
    intro Δ ρ σ n m H g
    have h := (asN (f H g)).conv (commute B x _ t σ (fresh B x σ))
    exact toS (h.lift (.pack _ _ _) (fun z => .pack z) fun {_} a z => .done (.pack a) (.pack z))
  | @unpack Γ d x B a i p C _ ha hb hc hi _ ih jh =>
    obtain ⟨rfl,u,v⟩ := view sh
    obtain ⟨b,f⟩ := ih u
    obtain ⟨c,l⟩ := jh v
    refine ⟨b+c+1+cap C.fv+cap (Formula.ex x B).fv,?_⟩
    intro Δ ρ σ n m H g
    have lo := Small.form (Env.small H) (A := Formula.ex x B) (by omega)
    have lc := Small.form (Env.small H) (A := C) (by omega)
    have h := Env.change (Env.step (Env.shrink H (r := c+1) (by omega))) ha (Nat.lt_succ_self n)
    let y := B.binderName x σ
    let D := B.subst (update σ x (V y))
    have lt : ∀ z ∈ (Formula.ex y D).fv, z < n := lo
    have body := asN (l (Env.bind h hi (instanceLow lt) (Eq.symm (eigen B x a n σ hb))) (g.bind _ _ _))
    refine unpackS e (f (Env.shrink H (by omega)) g) (Low.fr (Env.low H)) (fun he => (lt_irrefl _) (lo _ he))
      (fun he => (lt_irrefl _) (lc _ he)) (Low.av (Env.low H)) (body.conv ?_)
    apply congruence _ _ _ _ rfl
    intro z hz
    exact update_of_ne (show z ≠ a from fun he => hc (he ▸ hz)) _ _
  | raa he | refl he | replace he => cases he


private theorem spliceOne {Θ : G} {σ : Nat → Term L}
    (e : Elim L A.rank) (hp : J Γ p C) (np : Normal p)
    (hi : ∀ B, (i,B) ∈ Γ → B = A) (hq : J Θ q (A.subst σ)) (nq : Normal q)
    (f g : Nat → Nat)
    (hf : ∀ j B, (j,B) ∈ Γ → j ≠ i → ∃ D, (f j,D) ∈ Δ ∧ D.Alpha (B.subst σ))
    (hg : ∀ j B, (j,B) ∈ Θ → (g j,B) ∈ Δ) :
    ∃ b : Nat, ∀ᶠ n in atTop, ∀ m ≥ n+b,
      N Δ (C.subst σ) (p.splice (update (Tree.hyp ∘ f) i
        (q.splice (Tree.hyp ∘ g) V m)) σ n) := by
  obtain ⟨d,t⟩ := normalizeSplice e hp np
  obtain ⟨s,u⟩ := renameProof hq g
  obtain ⟨b,_,lo,sm⟩ := supply Δ σ d 0
  refine ⟨d+s,?_⟩
  filter_upwards [eventually_ge_atTop b] with n hn
  intro m hm
  let ρ := update (Tree.hyp ∘ f) i (q.splice (Tree.hyp ∘ g) V m)
  have env : Env false Γ Δ ρ σ n m d := by
    refine Env.mk (Low.mono lo hn) (fun z hz y hy => lt_of_lt_of_le (sm z hz y hy) hn)
      (by omega) ?_
    intro j B hj Ξ sub l
    unfold ρ
    by_cases he : j = i
    · subst j
      rw [update_self,hi B hj]
      exact u (by omega) l (fun _ _ h => sub _ (hg _ _ h))
    obtain ⟨D,hD,a⟩ := hf j B hj he
    rw [update_of_ne he]
    exact .alpha (.hyp (sub _ hD)) a
  refine asN (t env ?_)
  intro j B hj
  by_cases he : j = i
  · subst j
    rw [update_self,hi B hj]
    exact ⟨shapeRename nq g V m,fun _ => .inr le_rfl⟩
  rw [update_of_ne he]
  exact ⟨.neutral .hyp,fun _ => .inl .hyp⟩

private theorem contract {σ : Nat → Term L} (e : Elim L A.rank)
    (hi : Available i Γ) (hp : J ((i,A)::Γ) p C) (np : Normal p)
    (hq : J Γ q (A.subst σ)) (nq : Normal q)
    (fixΓ : ∀ h ∈ Γ, (h.2.subst σ).Alpha h.2) (fixC : (C.subst σ).Alpha C) :
    ∀ᶠ n in atTop, N Γ C (insertProof p i q σ n) := by
  have uniq : ∀ B, (i,B) ∈ (i,A)::Γ → B = A := by
    intro B h
    rcases List.mem_cons.mp h with he|he
    · exact (Prod.mk.inj he).2
    exact False.elim (hi (List.mem_map.mpr ⟨_,he,rfl⟩))
  have rest : ∀ j B, (j,B) ∈ (i,A)::Γ → j ≠ i → ∃ D, (id j,D) ∈ Γ ∧ D.Alpha (B.subst σ) := by
    intro j B hj ne
    have h := (List.mem_cons.mp hj).resolve_left (fun eq => ne (Prod.mk.inj eq).1)
    exact ⟨_,h,Eq.symm (fixΓ _ h)⟩
  obtain ⟨b,h⟩ := spliceOne e hp np uniq hq nq id id rest (fun _ _ h => h)
  filter_upwards [h,eventually_ge_atTop b] with n f hn
  exact (f (n+n) (by omega)).conv fixC

private theorem betaN (e : Elim L A.rank)
    (hi : Available i Γ) (hp : J ((i,A)::Γ) p C) (np : Normal p)
    (hq : J Γ q A) (nq : Normal q) :
    ∀ᶠ n in atTop, N Γ C (insertProof p i q V n) :=
  contract e hi hp np (by rw [identity]; exact hq) nq
    (by intros; rw [identity]; rfl) (by rw [identity]; rfl)

private inductive Intro : G → T → F → Prop
  | pair {Γ p q A B : _} : J Γ p A → Normal p → J Γ q B → Normal q →
      Intro Γ (.pair p q) (.conj A B)
  | inl {Γ p A B : _} : J Γ p A → Normal p → Intro Γ (.inl p B) (.disj A B)
  | inr {Γ p A B : _} : J Γ p B → Normal p → Intro Γ (.inr A p) (.disj A B)
  | lam {Γ i A p B : _} : Available i Γ → J ((i,A)::Γ) p B → Normal p →
      Intro Γ (.lam i A p) (.imp A B)
  | gen {Γ x B a p : _} : Fresh a Γ → a ∉ (Formula.all x B).fv →
      J Γ p (B.inst x (.var a)) → Normal p → Intro Γ (.gen x B a p) (.all x B)
  | pack {Γ x B t p : _} : J Γ p (Formula.inst B x t) → Normal p →
      Intro Γ (.pack x B t p) (.ex x B)


private theorem principal (smaller : ∀ j < r, Elim L j) (h : Intro Γ p A)
    (bound : A.rank ≤ r) (hf : Fits Γ E B C) (eq : A.Alpha B) (hm : NormalMinors E) :
    N Γ C (plug E p) := by
  induction hf with
  | conv _ a b ih => exact (ih (Eq.trans eq a) hm).conv b
  | fst =>
    cases h <;> simp [Alpha,alphaCode] at eq
    rename_i hp np hq nq
    exact (Strategy.next (.fstPair hp hq) (Eventually.of_forall fun _ => .done hp np)).conv eq.1
  | snd =>
    cases h <;> simp [Alpha,alphaCode] at eq
    rename_i hp np hq nq
    exact (Strategy.next (.sndPair hp hq) (Eventually.of_forall fun _ => .done hq nq)).conv eq.2
  | app hq =>
    cases h <;> simp [Alpha,alphaCode] at eq
    rename_i hi hp np
    have u := Checks.alpha hq (Eq.symm eq.1)
    exact (Strategy.next (.beta hi hp u)
      (betaN (smaller _ (by simp only [Formula.rank] at bound; omega)) hi hp np u hm)).conv eq.2
  | spec t =>
    cases h <;> simp [Alpha,alphaCode] at eq
    rename_i ha hb hp np
    have m := Move.universal t ha hb hp
    refine Strategy.conv (Strategy.next m ?_) (instAlpha eq t)
    filter_upwards [m.checks.2] with n hn
    exact .done hn (substitution np _ _)
  | split hi hp hj hq =>
    cases h <;> simp [Alpha,alphaCode] at eq
    · rename_i hd nd
      have u := changeHead hp eq.1
      have v := changeHead hq eq.2
      exact .next (.left hd hi u hj v)
        (betaN (smaller _ (by simp only [Formula.rank] at bound; omega)) hi u hm.1 hd nd)
    · rename_i hd nd
      have u := changeHead hp eq.1
      have v := changeHead hq eq.2
      exact .next (.right hd hi u hj v)
        (betaN (smaller _ (by simp only [Formula.rank] at bound; omega)) hj v hm.2 hd nd)
  | @unpack a i p x B C ha hb hc hi hp =>
    have fe := freeAlpha eq
    cases h <;> simp [Alpha,alphaCode] at eq
    rename_i y D t d hd nd
    have freshD : a ∉ (Formula.ex y D).fv := by rw [fe]; exact hb
    have u := changeHead hp (instAlpha eq (V a))
    refine Strategy.next (.existential hd ha freshD hc hi u) ?_
    refine contract (smaller _ ?_) hi u hm (.alpha hd (Eq.symm (instChange freshD t))) nd
      (fun j hj => unchanged (ha j hj) t) (unchanged hc t)
    simp only [Formula.rank,inst,SubProof.rank] at *
    omega
  | abort => cases h <;> simp [Alpha,alphaCode] at eq

private theorem neutralFrame (h : Neutral p) (m : NormalMinors E) : Normal (plug E p) := by
  cases E with
  | fst => exact .neutral (.fst h)
  | snd => exact .neutral (.snd h)
  | app => exact .neutral (.app h m)
  | spec => exact .neutral (.spec h)
  | split => exact .split h m.1 m.2
  | unpack => exact .unpack h m
  | abort => exact .abort h

private theorem branchNormal (h : Normal p) (i : Nat) (σ : Nat → Term L) (n : Nat) :
    Normal (branch p i σ n) := by
  have eq : update (Tree.hyp (L := L) (e := false)) i (.hyp n) = Tree.hyp ∘ update id i n := by
    funext z
    by_cases he : z = i <;> simp [he]
  unfold branch
  rw [eq]
  exact shapeRename h _ _ _

private theorem refreshNormal (h : NormalMinors E) (n : Nat) : NormalMinors (refresh n E) := by
  cases E with
  | app => exact substitution h _ _
  | split => exact ⟨branchNormal h.1 _ _ _,branchNormal h.2 _ _ _⟩
  | unpack => exact branchNormal h _ _ _
  | _ => trivial

private def depth : T → Nat
  | .split _ _ p _ q => depth p + depth q + 1
  | .unpack _ _ _ p => depth p + 1
  | _ => 0

private theorem depthRename (p : T) (ρ : Nat → T) (σ : Nat → Term L) (n : Nat)
    (h : ∀ i, depth (ρ i) = 0) : depth (p.splice ρ σ n) = depth p := by
  have upd {ρ : Nat → T} {n : Nat} (h : ∀ i, depth (ρ i) = 0) (j : Nat) : ∀ i, depth (update ρ j (.hyp n) i) = 0 := by
    intro i
    by_cases he : i = j <;> simp [he,depth,h]
  induction p generalizing ρ σ n with
  | split d i p j q _ f g =>
    simp only [Tree.splice,depth,f _ _ _ (upd (n := n) h i),g _ _ _ (upd (n := n) h j)]
  | unpack d a i p _ f =>
    simp only [Tree.splice,depth,f _ _ _ (upd (n := n) h i)]
  | _ => simp [Tree.splice,depth,h]

private theorem depthBranch (p : T) (i : Nat) (σ : Nat → Term L) (n : Nat) :
    depth (branch p i σ n) = depth p := by
  apply depthRename
  intro j
  by_cases he : j = i <;> simp [he,depth]


private def AtDepth (L : Language.{u,v}) (r b : Nat) :=
  ∀ {Γ : Context L false} {p : Tree L false} {A C : Pure L} {E : Frame L},
    Checks false Γ p A → depth p = b → A.rank ≤ r → Normal p →
    Fits Γ E A C → NormalMinors E → N Γ C (plug E p)

private theorem atDepth (smaller : ∀ j < r, Elim L j) (b : Nat) : AtDepth L r b := by
  induction b using Nat.strong_induction_on with
  | h b rec =>
    intro Γ p A D E hp dep bound np hf hm
    induction hp generalizing E D with
    | hyp h => exact .done (hf.apply (.hyp h)) (neutralFrame .hyp hm)
    | fst h _ => exact .done (hf.apply (.fst h)) (neutralFrame (.fst (view np)) hm)
    | snd h _ => exact .done (hf.apply (.snd h)) (neutralFrame (.snd (view np)) hm)
    | app h g _ _ =>
      obtain ⟨u,v⟩ := view np
      exact .done (hf.apply (.app h g)) (neutralFrame (.app u v) hm)
    | spec t h _ => exact .done (hf.apply (.spec t h)) (neutralFrame (.spec (view np)) hm)
    | pair h g _ _ =>
      obtain ⟨_,u,v⟩ := view np
      exact principal smaller (.pair h u g v) bound hf rfl hm
    | inl h _ =>
      obtain ⟨_,u⟩ := view np
      exact principal smaller (.inl h u) bound hf rfl hm
    | inr h _ =>
      obtain ⟨_,u⟩ := view np
      exact principal smaller (.inr h u) bound hf rfl hm
    | lam hi h _ =>
      obtain ⟨_,u⟩ := view np
      exact principal smaller (.lam hi h u) bound hf rfl hm
    | gen ha hb h _ =>
      obtain ⟨_,u⟩ := view np
      exact principal smaller (.gen ha hb h u) bound hf rfl hm
    | pack h _ =>
      obtain ⟨_,u⟩ := view np
      exact principal smaller (.pack h u) bound hf rfl hm
    | abort hd _ =>
      obtain ⟨_,u⟩ := view np
      exact .next (.collapse hd hf) (Eventually.of_forall fun _ => .done (.abort hd) (.abort u))
    | alpha _ he ih =>
      rw [← rankAlpha _ _ he] at bound
      exact ih dep bound np (.conv hf he rfl) hm
    | @split Γ d i p j q A B C hd hi hp hj hq _ _ _ =>
      obtain ⟨_,nd,u,v⟩ := view np
      refine .next (.casesThrough hd hi hp hj hq hf) ?_
      filter_upwards [ordinary hi hp,ordinary hj hq,lowEventually Γ,pushed hf,
        bounded A.fv,bounded B.fv] with n l t lo f ha hb
      simp only [depth] at dep
      exact splitN hd nd (Low.av lo)
        (rec (depth p) (by omega) (l Γ (fun _ h => h) lo) (depthBranch ..) bound
          (branchNormal u _ _ _) (f A (fun z hz => Nat.lt_succ_of_lt (ha z hz))) (refreshNormal hm _))
        (Low.av lo)
        (rec (depth q) (by omega) (t Γ (fun _ h => h) lo) (depthBranch ..) bound
          (branchNormal v _ _ _) (f B (fun z hz => Nat.lt_succ_of_lt (hb z hz))) (refreshNormal hm _))
    | @unpack Γ d x B a i p C hd ha hb hc hi hp _ _ =>
      obtain ⟨_,nd,u⟩ := view np
      refine .next (.unpackThrough hd ha hb hc hi hp hf) ?_
      filter_upwards [eigenBranch ha hb hc hi hp,lowEventually Γ,pushed hf,
        bounded (Formula.ex x B).fv,bounded D.fv] with n l lo f v w
      simp only [depth] at dep
      exact unpackN hd nd (Low.fr lo) (fun h => (lt_irrefl _) (v _ h))
        (fun h => (lt_irrefl _) (w _ h)) (Low.av lo)
        (rec (depth p) (by omega) (l Γ (fun _ h => h) lo) (depthBranch ..) bound
          (branchNormal u _ _ _) (f _ (instanceLow v)) (refreshNormal hm _))
    | raa he | refl he | replace he => cases he

private theorem allRanks (L : Language.{u,v}) (r : Nat) : Elim L r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro Γ p A C E h hp np hf hm
    exact atDepth ih (depth p) hp rfl h np hf hm

theorem elimination {L : Language.{u,v}} {Γ : Context L false} {p A E C}
    (hp : Typed false Γ p A) (np : Normal p) (hf : Fits Γ E A C) (hm : NormalMinors E) :
    NormalReduct Γ C (plug E p) :=
  (allRanks L A.rank le_rfl hp.2 np hf hm).reduct hp.1

theorem normalInsertion {L : Language.{u,v}} {Γ Θ Δ : Context L false} {p q A C i}
    (hp : Typed false Γ p C) (np : Normal p) (hi : (i,A) ∈ Γ) (hq : Typed false Θ q A)
    (nq : Normal q) (hd : Distinct Δ) (f g : Nat → Nat)
    (hf : ∀ j B, (j,B) ∈ Γ → j ≠ i → (f j,B) ∈ Δ)
    (hg : ∀ j B, (j,B) ∈ Θ → (g j,B) ∈ Δ)
    (b : Nat) : ∃ n ≥ b, ∃ r : Nat, ∀ m ≥ r,
      NormalReduct Δ C (p.splice (update (Tree.hyp ∘ f) i
        (q.splice (Tree.hyp ∘ g) V m)) V n) := by
  have uniq (B) (h : (i,B) ∈ Γ) : B = A :=
    (Prod.mk.inj (List.inj_on_of_nodup_map hp.1 h hi rfl)).2
  obtain ⟨c,u⟩ := spliceOne (σ := V) (allRanks L A.rank) hp.2 np uniq
    (by rw [identity]; exact hq.2) nq f g
    (fun j B h ne => ⟨_,hf j B h ne,by rw [identity]; rfl⟩) hg
  obtain ⟨n,hn,t⟩ := ((eventually_ge_atTop b).and u).exists
  exact ⟨n,hn,n+c,fun m hm => by simpa only [identity] using (t m hm).reduct hd⟩

end PC2D1.FND04.Frames

