import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakRanks
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SetProof

namespace PC2D1.FND06.WeakRanks
open JointFoundations.FND02 FirstOrder.Language
open JointFoundations.FND02.Core (kuratowski graphValue graphOn twoSet)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
variable {α : Type} {M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Sat" => Core.satisfies
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base

theorem extWeak (H : Weak E) {a b : M} (h : ∀ z, E z a ↔ E z b) : a = b :=
  (extensionalitySemantics E).mp (H _ (by simp [WeakTheory.base, SetTheory.weakTheory])) a b h

theorem pairWeak (H : Weak E) (x y : M) : ∃! z, kuratowski E x y z := by
  have two : ∀ a b, ∃ c, twoSet E a b c :=
    (pairingSemantics E).mp (H _ (by simp [WeakTheory.base, SetTheory.weakTheory]))
  have uniq {a b c d : M} (h : twoSet E a b c) (k : twoSet E a b d) : c = d :=
    extWeak H fun z => (h z).trans (k z).symm
  obtain ⟨s,hs⟩ := two x x
  obtain ⟨t,ht⟩ := two x y
  obtain ⟨p,hp⟩ := two s t
  refine ⟨p, ⟨s,hs,t,ht,hp⟩, ?_⟩
  rintro q ⟨a,ha,b,hb,hq⟩
  rw [uniq ha hs, uniq hb ht] at hq
  exact uniq hq hp

def boundedTwo (x y z : α) : Form α :=
  Core.mem x z ⊓ (Core.mem y z ⊓ Core.ball z (Core.eq v0 (u1 x) ⊔ Core.eq v0 (u1 y)))

def boundedPair (x y z : α) : Form α :=
  Core.bex z (boundedTwo (u1 x) (u1 x) v0 ⊓
    Core.bex (u1 z) (boundedTwo (u2 x) (u2 y) v0 ⊓ boundedTwo v1 v0 (u2 z)))

theorem dAnd {p q : Form α} (h : DeltaZero p) (k : DeltaZero q) : DeltaZero (p ⊓ q) :=
  .imp (.imp h (.imp k .bot)) .bot

theorem dTwo (x y z : α) : DeltaZero (boundedTwo x y z) :=
  dAnd (.mem ..) (dAnd (.mem ..) (.ball _ (.imp (.imp (.eq ..) .bot) (.eq ..))))

theorem dPair (x y z : α) : DeltaZero (boundedPair x y z) :=
  .bex _ (dAnd (dTwo ..) (.bex _ (dAnd (dTwo ..) (dTwo ..))))

private theorem satAnd (p q : Form α) (s : α → M) :
    Sat E (p ⊓ q) s ↔ Sat E p s ∧ Sat E q s :=
  by let _ := Core.interpret E; exact Formula.realize_inf

private theorem satAll (p : Form (Option α)) (s : α → M) :
    Sat E (Core.univ p) s ↔ ∀ x, Sat E p (fun i => i.elim x s) := by
  let _ := Core.interpret E
  exact univClause s p

private theorem satEx (p : Form (Option α)) (s : α → M) :
    Sat E (Core.exist p) s ↔ ∃ x, Sat E p (fun i => i.elim x s) := by
  let _ := Core.interpret E
  exact existClause s p

private theorem satBall (b : α) (p : Form (Option α)) (s : α → M) :
    Sat E (Core.ball b p) s ↔ ∀ x, E x (s b) → Sat E p (fun i => i.elim x s) :=
  (graphLogic E s id ⊥ ⊥ ⊥ b p p).2.2.2.2.2.2.2.2.1

private theorem satBex (b : α) (p : Form (Option α)) (s : α → M) :
    Sat E (Core.bex b p) s ↔ ∃ x, E x (s b) ∧ Sat E p (fun i => i.elim x s) :=
  (graphLogic E s id ⊥ ⊥ ⊥ b p p).2.2.2.2.2.2.2.2.2.1

private theorem satTwo (x y z : α) (s : α → M) :
    Sat E (boundedTwo x y z) s ↔ twoSet E (s x) (s y) (s z) := by
  let _ := Core.interpret E
  simp only [boundedTwo,satAnd,satBall]
  simp only [Core.satisfies,Formula.realize_sup]
  change E (s x) (s z) ∧ E (s y) (s z) ∧ (∀ t, E t (s z) → t = s x ∨ t = s y) ↔ _
  constructor
  · exact fun ⟨h,k,l⟩ t => ⟨l t, by rintro (rfl|rfl) <;> assumption⟩
  · exact fun h => ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl),fun t => (h t).mp⟩

theorem satPair (x y z : α) (s : α → M) :
    Sat E (boundedPair x y z) s ↔ kuratowski E (s x) (s y) (s z) := by
  simp only [boundedPair,satBex,satAnd,satTwo,Option.elim]
  constructor
  · exact fun ⟨a,_,ha,b,_,hb,h⟩ => ⟨a,ha,b,hb,h⟩
  · exact fun ⟨a,ha,b,hb,h⟩ => ⟨a,(h _).mpr (.inl rfl),ha,b,(h _).mpr (.inr rfl),hb,h⟩

theorem imageWeak (H : Weak E) {n : ℕ} (p : BinaryForm (Fin n)) (hp : SetTheory.SigmaOne p)
    (v : Fin n → M) (a : M) (R : M → M → Prop)
    (hr : ∀ x y, Sat E p (fun i => i.elim y (fun j => j.elim x v)) ↔ R x y)
    (hu : ∀ x, E x a → ∃! y, R x y) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ R x y := by
  have h := (replacementSemantics E p).mp (H _ (Or.inr ⟨n,p,hp,rfl⟩)) a v
  simp only [hr] at h
  exact h hu

def pairRow (x b r : α) : Form α :=
  Core.ball r (Core.bex (u1 b) (boundedPair (u2 x) v0 v1)) ⊓
  Core.ball b (Core.bex (u1 r) (boundedPair (u2 x) v1 v0))

theorem productWeak (H : Weak E) (a b : M) : ∃ p, Core.isProduct E a b p := by
  let R := fun x r => ∀ z, E z r ↔ ∃ y, E y b ∧ kuratowski E x y z
  have rows (x : M) : ∃! r, R x r := by
    obtain ⟨r,hr⟩ := imageWeak H (boundedPair (u2 (0 : Fin 1)) v1 v0)
      (.bounded (dPair ..)) (fun _ => x) b (kuratowski E x)
      (fun _ _ => satPair ..) (fun y _ => pairWeak H x y)
    exact ⟨r,hr,fun s hs => extWeak H fun z => (hs z).trans (hr z).symm⟩
  have eqv (x r : M) :
      Sat E (pairRow v1 (u2 (0 : Fin 1)) v0)
        (fun i => i.elim r (fun j => j.elim x (fun _ => b))) ↔ R x r := by
    simp only [pairRow,satAnd,satBall,satBex,satPair,Option.elim]
    constructor
    · rintro ⟨h,k⟩ z
      refine ⟨h z, ?_⟩
      rintro ⟨y,hy,hz⟩
      obtain ⟨w,hw,he⟩ := k y hy
      rwa [(pairWeak H x y).unique hz he]
    · exact fun h => ⟨fun z => (h z).mp, fun y hy => by
        obtain ⟨z,hz,_⟩ := pairWeak H x y
        exact ⟨z,(h z).mpr ⟨y,hy,hz⟩,hz⟩⟩
  obtain ⟨c,hc⟩ := imageWeak H _ (.bounded (dAnd (.ball _ (.bex _ (dPair ..)))
    (.ball _ (.bex _ (dPair ..))))) (fun _ => b) a R eqv (fun x _ => rows x)
  obtain ⟨p,hp⟩ := (unionSemantics E).mp
    (H _ (by simp [WeakTheory.base, SetTheory.weakTheory])) c
  refine ⟨p, fun z => (hp z).trans ?_⟩
  constructor
  · rintro ⟨r,hr,hz⟩
    obtain ⟨x,hx,h⟩ := (hc r).mp hr
    exact ⟨x,hx,(h z).mp hz⟩
  · rintro ⟨x,hx,hz⟩
    obtain ⟨r,h,_⟩ := rows x
    exact ⟨r,(hc r).mpr ⟨x,hx,h⟩,(h z).mpr hz⟩

private theorem satExact (b : α) (p : Form (Option α)) (s : α → M) :
    Sat E (Core.exactSet p b) s ↔ ∀ x, E x (s b) ↔ Sat E p (fun i => i.elim x s) :=
  (graphLogic E s id ⊥ ⊥ ⊥ b p p).2.2.2.2.2.2.2.2.2.2.1

private theorem satK (x y z : α) (s : α → M) :
    Sat E (Core.pair x y z) s ↔ kuratowski E (s x) (s y) (s z) :=
  (graphFormulas E s x y z).1

theorem products : Expected.products := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [productSentence,satAll,satEx,satExact,Core.productEntry,satBex,satK,Option.elim]
  exact productWeak H

theorem subsetWeak (H : Weak E) [Fintype α] (p : Form (Option α)) (v : α → M)
    (a : M) (R : M → Prop) (hr : ∀ x, Sat E p (fun i => i.elim x v) ↔ R x) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ R x := by
  let e := Fintype.equivFin α
  let q := Formula.relabel (Option.map e) p
  obtain ⟨b,hb⟩ := (separationSemantics E q).mp
    (H _ (Or.inl (Or.inr ⟨_,q,rfl⟩))) a (v ∘ e.symm)
  refine ⟨b,fun x => (hb x).trans (and_congr_right fun _ => ?_)⟩
  rw [← hr]
  let _ := Core.interpret E
  simp only [q,Core.satisfies,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> simp [Function.comp_def]
theorem satApply {n : ℕ} (p : BinaryForm (Fin n)) (x y : α) (v : Fin n → α) (s : α → M) :
    Sat E (Core.applyReplacement p x y v) s ↔
      Sat E p (fun i => i.elim (s y) (fun j => j.elim (s x) (s ∘ v))) := by
  let _ := Core.interpret E
  simp only [Core.applyReplacement,Core.satisfies,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|j) <;> rfl


theorem relations : Expected.relations := by
  intro n p
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  apply (closeInputSemantics E _).mpr
  intro a v
  simp only [satAll,satEx,satExact]
  intro b
  obtain ⟨c,hc⟩ := productWeak H a b
  let q : Form (Option (Option (Option (Option (Fin n))))) :=
    Core.bex v3 (Core.bex v3 (Core.pair v1 v0 v2 ⊓
      Core.applyReplacement p v1 v0 (fun j => some (some (some (some (some (some j))))))))
  let s : Option (Option (Option (Fin n))) → M :=
    fun i => i.elim a (fun j => j.elim b (fun k => k.elim a v))
  obtain ⟨r,hr⟩ := subsetWeak H q s c _ (fun _ => Iff.rfl)
  refine ⟨r,fun z => (hr z).trans ?_⟩
  simp only [q,s,satBex,satAnd,satK,satApply,Function.comp_def,Option.elim]
  constructor
  · exact And.right
  · intro h
    refine ⟨(hc z).mpr ?_,h⟩
    obtain ⟨x,hx,y,hy,hz,_⟩ := h
    exact ⟨x,hx,y,hy,hz⟩

private theorem satMem (x y : α) (s : α → M) :
    Sat E (Core.mem x y) s ↔ E (s x) (s y) := Iff.rfl

private theorem satEval (f x y : α) (s : α → M) :
    Sat E (Core.eval f x y) s ↔ graphValue E (s f) (s x) (s y) :=
  (graphFormulas E s f x y).2.1

private theorem satGraph (f d : α) (s : α → M) :
    Sat E (Core.functionGraph f d) s ↔ graphOn E (s f) (s d) :=
  (graphFormulas E s f d d).2.2.1

def bEval (f x y : α) : Form α := Core.bex f (boundedPair (u1 x) (u1 y) v0)

theorem satBEval (f x y : α) (s : α → M) :
    Sat E (bEval f x y) s ↔ graphValue E (s f) (s x) (s y) := by
  simp only [bEval,satBex,satPair,Option.elim,graphValue]

def rowCheck (r b x t : α) : Form α :=
  Core.ball t (Core.mem v0 (u1 b) ⊓ bEval (u1 r) (u1 x) v0) ⊓
  Core.ball b ((bEval (u1 r) (u1 x) v0).imp (Core.mem v0 (u1 t)))

def IsRow (E : M → M → Prop) (r b x t : M) :=
  ∀ y, E y t ↔ E y b ∧ graphValue E r x y

private theorem satImp (p q : Form α) (s : α → M) :
    Sat E (p.imp q) s ↔ (Sat E p s → Sat E q s) := Iff.rfl

theorem satRow (r b x t : α) (s : α → M) :
    Sat E (rowCheck r b x t) s ↔ IsRow E (s r) (s b) (s x) (s t) := by
  simp only [rowCheck,satAnd,satBall,satImp,satMem,satBEval,Option.elim]
  exact ⟨fun ⟨h,k⟩ y => ⟨h y,fun ⟨a,c⟩ => k y a c⟩,
    fun h => ⟨fun y => (h y).mp,fun y a c => (h y).mpr ⟨a,c⟩⟩⟩

theorem rowsWeak (H : Weak E) (r b d : M) :
    ∃ c, ∀ t, E t c ↔ ∃ x, E x d ∧ IsRow E r b x t := by
  apply imageWeak H (rowCheck (u2 (0 : Fin 2)) (u2 (1 : Fin 2)) v1 v0)
    (.bounded (dAnd (.ball _ (dAnd (.mem ..) (.bex _ (dPair ..))))
      (.ball _ (.imp (.bex _ (dPair ..)) (.mem ..))))) ![r,b] d _ (fun _ _ => satRow ..)
  intro x _
  obtain ⟨t,ht⟩ := subsetWeak H (Core.eval (some (0 : Fin 2)) (some 1) v0) ![r,x]
    b (graphValue E r x) (fun _ => satEval ..)
  exact ⟨t,ht,fun u hu => extWeak H fun y => (hu y).trans (ht y).symm⟩

theorem pickWeak (H : Weak E) (c : M) (hc : ∀ t, E t c → ∃ y, E y t) :
    ∃ g, graphOn E g c ∧ ∀ t, E t c → ∃ y, E y t ∧ graphValue E g t y := by
  have h := H SetTheory.setChoice (by simp [WeakTheory.base,SetTheory.weakTheory])
  have neg {β : Type} (p : Form β) (s : β → M) : Sat E p.not s ↔ ¬ Sat E p s := Iff.rfl
  simp only [SetTheory.setChoice,satAll,satImp,satBall,neg,Core.empty,satMem,
    satEx,satAnd,satGraph,satBex,satEval,Option.elim] at h
  apply h c
  intro t ht k
  obtain ⟨y,hy⟩ := hc t ht
  exact k y hy

omit [Nonempty M] in
theorem pairCoords {x y a b z : M} (h : kuratowski E x y z) (k : kuratowski E a b z) :
    x = a ∧ y = b := by
  obtain ⟨s,hs,t,ht,hz⟩ := h
  obtain ⟨u,hu,v,hv,kz⟩ := k
  have ha : E a s := by
    rcases (kz s).mp ((hz s).mpr (.inl rfl)) with rfl|rfl
    · exact (hu _).mpr (.inl rfl)
    · exact (hv _).mpr (.inl rfl)
  have ax := or_self_iff.mp ((hs a).mp ha)
  subst a
  refine ⟨rfl,?_⟩
  rcases (kz t).mp ((hz t).mpr (.inr rfl)) with e|e
  · have yx := or_self_iff.mp ((hu y).mp (e ▸ (ht y).mpr (.inr rfl)))
    subst y
    have hb := (hv b).mpr (.inr rfl)
    rcases (hz v).mp ((kz v).mpr (.inr rfl)) with rfl|rfl
    · exact (or_self_iff.mp ((hs _).mp hb)).symm
    · exact (or_self_iff.mp ((ht _).mp hb)).symm
  · subst v
    rcases (hv y).mp ((ht y).mpr (.inr rfl)) with rfl|e'
    · exact (or_self_iff.mp ((ht b).mp ((hv b).mpr (.inr rfl)))).symm
    · exact e'

theorem graphWeak (H : Weak E) {n : ℕ} (p : BinaryForm (Fin n)) (v : Fin n → M)
    (d b : M) (R : M → M → Prop)
    (hr : ∀ x y, Sat E p (fun i => i.elim y (fun j => j.elim x v)) ↔ R x y)
    (hu : ∀ x, E x d → ∃! y, E y b ∧ R x y) :
    ∃ f, graphOn E f d ∧ ∀ x, E x d → ∃ y, E y b ∧ graphValue E f x y ∧ R x y := by
  have h := (SetProof.consequence.{0} _ _).mp (relations p) M E H
  have k := (closeInputSemantics E _).mp h d v
  simp only [satAll,satEx,satExact,satBex,satAnd,satK,satApply,Function.comp_def,Option.elim] at k
  obtain ⟨f,hf⟩ := k b
  have spec (z : M) : E z f ↔ ∃ x, E x d ∧ ∃ y, E y b ∧ kuratowski E x y z ∧ R x y := by
    simp only [← hr]
    exact hf z
  have val (x y : M) : graphValue E f x y ↔ E x d ∧ E y b ∧ R x y := by
    constructor
    · rintro ⟨z,hz,hp⟩
      obtain ⟨a,ha,c,hc,hq,hr'⟩ := (spec z).mp hz
      obtain ⟨rfl,rfl⟩ := pairCoords hp hq
      exact ⟨ha,hc,hr'⟩
    · rintro ⟨hx,hy,hr'⟩
      obtain ⟨z,hz,_⟩ := pairWeak H x y
      exact ⟨z,(spec z).mpr ⟨x,hx,y,hy,hz,hr'⟩,hz⟩
  have pick (x : M) (hx : E x d) : ∃ y, E y b ∧ graphValue E f x y ∧ R x y := by
    obtain ⟨y,⟨hy,h⟩,_⟩ := hu x hx
    exact ⟨y,hy,(val x y).mpr ⟨hx,hy,h⟩,h⟩
  refine ⟨f,⟨⟨fun x => ⟨?_,?_⟩,?_⟩,?_⟩,pick⟩
  · intro hx
    obtain ⟨y,_,hy,_⟩ := pick x hx
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    exact ((val x y).mp hy).1
  · intro x hx
    simp only [val,hx,true_and]
    exact hu x hx
  · intro z hz
    obtain ⟨x,hx,y,_,hp,_⟩ := (spec z).mp hz
    exact ⟨x,hx,y,hp⟩

theorem choice : Expected.choice := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [choiceSentence,satAll,satEx,satAnd,satExact,satMem,satBex,satEval,
    satGraph,satBall,Option.elim]
  intro a b r
  obtain ⟨d,hd⟩ := subsetWeak H
    (Core.bex (u1 (0 : Fin 2)) (Core.eval (u2 1) v1 v0)) ![b,r] a
    (fun x => ∃ y, E y b ∧ graphValue E r x y) (by
      intro x
      simp only [satBex,satEval,Option.elim]
      rfl)
  refine ⟨d,hd,?_⟩
  obtain ⟨c,hc⟩ := rowsWeak H r b d
  obtain ⟨g,hg,pick⟩ := pickWeak H c (by
    intro t ht
    obtain ⟨x,hx,he⟩ := (hc t).mp ht
    obtain ⟨y,hy⟩ := ((hd x).mp hx).2
    exact ⟨y,(he y).mpr hy⟩)
  let R := fun x y => ∃ t, E t c ∧ IsRow E r b x t ∧ graphValue E g t y
  have hu (x : M) (hx : E x d) : ∃! y, E y b ∧ R x y := by
    obtain ⟨t,ht⟩ := subsetWeak H (Core.eval (some (0 : Fin 2)) (some 1) v0) ![r,x]
      b (graphValue E r x) (fun _ => satEval ..)
    have tc := (hc t).mpr ⟨x,hx,ht⟩
    obtain ⟨y,hy,gy⟩ := pick t tc
    refine ⟨y,⟨((ht y).mp hy).1,t,tc,ht,gy⟩,?_⟩
    rintro z ⟨_,u,_,he,gz⟩
    have e : u = t := extWeak H fun w => (he w).trans (ht w).symm
    subst u
    exact (hg.1.2 t tc).unique gz gy
  obtain ⟨f,hf,k⟩ := graphWeak H
    (Core.bex (u2 (0 : Fin 4)) (rowCheck (some (u2 1)) (some (u2 2)) v2 v0 ⊓
      Core.eval (some (u2 3)) v0 v1)) ![c,r,b,g] d b R (by
        intro x y
        simp only [satBex,satAnd,satRow,satEval,Option.elim]
        rfl) hu
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨y,hy,fy,t,ht,he,gy⟩ := k x hx
  obtain ⟨z,hz,gz⟩ := pick t ht
  have e := (hg.1.2 t ht).unique gz gy
  subst z
  exact ⟨y,hy,fy,((he y).mp hz).2⟩

def Empty (E : M → M → Prop) (z : M) := ∀ x, ¬ E x z
def Succ (E : M → M → Prop) (n k : M) := ∀ x, E x k ↔ E x n ∨ x = n
def Ind (E : M → M → Prop) (w : M) :=
  (∃ z, E z w ∧ Empty E z) ∧ ∀ n, E n w → ∃ k, E k w ∧ Succ E n k
def Omega (E : M → M → Prop) (w : M) :=
  Ind E w ∧ ∀ u, Ind E u → ∀ n, E n w → E n u

private theorem satNeg (p : Form α) (s : α → M) : Sat E p.not s ↔ ¬ Sat E p s := Iff.rfl
private theorem satOr (p q : Form α) (s : α → M) :
    Sat E (p ⊔ q) s ↔ Sat E p s ∨ Sat E q s := by
  let _ := Core.interpret E
  exact Formula.realize_sup
private theorem satIff (p q : Form α) (s : α → M) :
    Sat E (p.iff q) s ↔ (Sat E p s ↔ Sat E q s) := by
  let _ := Core.interpret E
  exact Formula.realize_iff
private theorem satEq (x y : α) (s : α → M) :
    Sat E (Core.eq x y) s ↔ s x = s y := Iff.rfl

theorem satOmega (w : α) (s : α → M) : Sat E (WeakTheory.omega w) s ↔ Omega E (s w) := by
  simp only [WeakTheory.omega,Core.Choice.leastInductive,Core.Choice.inductiveSet,Core.empty,
    Core.successor,Core.subset,satAnd,satAll,satBall,satBex,satNeg,satImp,satIff,satOr,
    satMem,satEq,Option.elim,Omega,Ind,Empty,Succ]

theorem inductionWeak (H : Weak E) {w : M} (hw : Omega E w) [Fintype α]
    (p : Form (Option α)) (v : α → M) (P : M → Prop)
    (hp : ∀ x, Sat E p (fun i => i.elim x v) ↔ P x)
    (hz : ∀ z, Empty E z → P z)
    (hs : ∀ n k, E n w → Succ E n k → P n → P k) :
    ∀ n, E n w → P n := by
  obtain ⟨u,hu⟩ := subsetWeak H p v w P hp
  have hi : Ind E u := by
    constructor
    · obtain ⟨z,h,e⟩ := hw.1.1
      exact ⟨z,(hu z).mpr ⟨h,hz z e⟩,e⟩
    · intro n hn
      obtain ⟨h,k⟩ := (hu n).mp hn
      obtain ⟨m,hm,s⟩ := hw.1.2 n h
      exact ⟨m,(hu m).mpr ⟨hm, hs n m h s k⟩,s⟩
  exact fun n hn => ((hu n).mp (hw.2 u hi n hn)).2

theorem unionWeak (H : Weak E) (a b : M) : ∃ c, ∀ z, E z c ↔ E z a ∨ E z b := by
  obtain ⟨p,hp⟩ := (pairingSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) a b
  obtain ⟨c,hc⟩ := (unionSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) p
  exact ⟨c,by intro z; simp only [hc,hp,or_and_right,exists_or,exists_eq_left]⟩

def Added (E : M → M → Prop) (f n y g : M) :=
  ∀ z, E z g ↔ E z f ∨ kuratowski E n y z

theorem addWeak (H : Weak E) (f n y : M) : ∃! g, Added E f n y g := by
  obtain ⟨p,hp,_⟩ := pairWeak H n y
  obtain ⟨s,hs⟩ := (pairingSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) p p
  obtain ⟨g,hg⟩ := unionWeak H f s
  have h : Added E f n y g := by
    intro z
    rw [hg,hs,or_self]
    exact or_congr_right ⟨fun e => e.symm ▸ hp,fun k => (pairWeak H n y).unique k hp⟩
  exact ⟨g,h,fun t ht => extWeak H fun z => (ht z).trans (h z).symm⟩

def addCheck (f n y g : α) : Form α :=
  Core.subset f g ⊓ (Core.bex g (boundedPair (u1 n) (u1 y) v0) ⊓
    Core.ball g (Core.mem v0 (u1 f) ⊔ boundedPair (u1 n) (u1 y) v0))

theorem dAdd (f n y g : α) : DeltaZero (addCheck f n y g) :=
  dAnd (.ball _ (.mem ..)) (dAnd (.bex _ (dPair ..))
    (.ball _ (.imp (.imp (.mem ..) .bot) (dPair ..))))

theorem satAdd (H : Weak E) (f n y g : α) (s : α → M) :
    Sat E (addCheck f n y g) s ↔ Added E (s f) (s n) (s y) (s g) := by
  simp only [addCheck,Core.subset,satAnd,satBall,satBex,satMem,satPair,satOr,Option.elim]
  constructor
  · rintro ⟨h,⟨p,hp,k⟩,l⟩ z
    exact ⟨l z,fun e => e.elim (h z) (fun hz => (pairWeak H _ _).unique k hz ▸ hp)⟩
  · intro h
    obtain ⟨p,k,_⟩ := pairWeak H (s n) (s y)
    exact ⟨fun z hz => (h z).mpr (.inl hz),⟨p,(h p).mpr (.inr k),k⟩,fun z => (h z).mp⟩

theorem noCycle (H : Weak E) (a b : M) (h : E a b) : ¬ E b a := by
  intro k
  obtain ⟨p,hp⟩ := (pairingSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) a b
  have ha := (hp a).mpr (.inl rfl)
  have hb := (hp b).mpr (.inr rfl)
  obtain ⟨x,hx,hmin⟩ := (foundationSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) p ⟨a,ha⟩
  rcases (hp x).mp hx with rfl|rfl
  · exact hmin _ k hb
  · exact hmin _ h ha

theorem extensions (H : Weak E) (u n a : M) :
    ∃ c, ∀ g, E g c ↔ ∃ f, E f u ∧ ∃ y, E y a ∧ Added E f n y g := by
  obtain ⟨p,hp⟩ := productWeak H u a
  let R := fun z g => ∃ f, E f u ∧ ∃ y, E y a ∧ kuratowski E f y z ∧ Added E f n y g
  have hu (z : M) (hz : E z p) : ∃! g, R z g := by
    obtain ⟨f,hf,y,hy,k⟩ := (hp z).mp hz
    obtain ⟨g,hg,uniq⟩ := addWeak H f n y
    refine ⟨g,⟨f,hf,y,hy,k,hg⟩,?_⟩
    rintro t ⟨b,_,w,_,l,e⟩
    obtain ⟨rfl,rfl⟩ := pairCoords k l
    exact uniq t e
  obtain ⟨c,hc⟩ := imageWeak H (Core.bex (u2 (0 : Fin 3)) (Core.bex (u1 (u2 1))
    (boundedPair v1 v0 v3 ⊓ addCheck v1 (u2 (u2 2)) v0 v2)))
    (.bounded (.bex _ (.bex _ (dAnd (dPair ..) (dAdd ..))))) ![u,a,n] p R
    (by intro z g; simp only [satBex,satAnd,satPair,satAdd H,Option.elim]; rfl) hu
  refine ⟨c,fun g => (hc g).trans ?_⟩
  constructor
  · exact fun ⟨_,_,f,hf,y,hy,_,h⟩ => ⟨f,hf,y,hy,h⟩
  · rintro ⟨f,hf,y,hy,h⟩
    obtain ⟨z,hz,_⟩ := pairWeak H f y
    exact ⟨z,(hp z).mpr ⟨f,hf,y,hy,hz⟩,f,hf,y,hy,hz,h⟩

def Entries (E : M → M → Prop) (a n f : M) :=
  ∀ z, E z f → ∃ i, E i n ∧ ∃ y, E y a ∧ kuratowski E i y z

def entriesCheck (a n f : α) : Form α :=
  Core.ball f (Core.bex (u1 n) (Core.bex (u2 a) (boundedPair v1 v0 v2)))

theorem satEntries (a n f : α) (s : α → M) :
    Sat E (entriesCheck a n f) s ↔ Entries E (s a) (s n) (s f) := by
  simp only [entriesCheck,satBall,satBex,satPair,Option.elim,Entries]

def ClosedUpTo (E : M → M → Prop) (a n u : M) :=
  (∃ z, E z u ∧ Empty E z) ∧ ∀ i, E i n → ∀ f, E f u → Entries E a i f →
    ∀ y, E y a → ∃ g, E g u ∧ Added E f i y g

def closedCheck (a n u : α) : Form α :=
  Core.bex u (Core.ball v0 ⊥) ⊓ Core.ball n (Core.ball (u1 u)
    ((entriesCheck (u2 a) v1 v0).imp (Core.ball (u2 a)
      (Core.bex (u1 (u2 u)) (addCheck v2 v3 v1 v0)))))

theorem satClosed (H : Weak E) (a n u : α) (s : α → M) :
    Sat E (closedCheck a n u) s ↔ ClosedUpTo E (s a) (s n) (s u) := by
  simp only [closedCheck,satAnd,satBex,satBall,satImp,satEntries,satAdd H,Option.elim]
  rfl

theorem closedExists (H : Weak E) {w : M} (hw : Omega E w) (a : M) :
    ∀ n, E n w → ∃ u, ClosedUpTo E a n u := by
  apply inductionWeak H hw (Core.exist (closedCheck (u2 (0 : Fin 1)) v1 v0)) (fun _ => a)
    (fun n => ∃ u, ClosedUpTo E a n u) (by intro x; simp only [satEx,satClosed H,Option.elim])
  · intro z hz
    obtain ⟨s,hs⟩ := (pairingSemantics E).mp
      (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) z z
    exact ⟨s,⟨z,(hs z).mpr (.inl rfl),hz⟩,fun i hi => (hz i hi).elim⟩
  · rintro n k _ sk ⟨u,⟨z,hz,e⟩,h⟩
    obtain ⟨c,hc⟩ := extensions H u n a
    obtain ⟨v,hv⟩ := unionWeak H u c
    refine ⟨v,⟨z,(hv z).mpr (.inl hz),e⟩,?_⟩
    intro i hi f hf he y hy
    have fu : E f u := by
      rcases (hv f).mp hf with l|l
      · exact l
      obtain ⟨t,_,b,_,hf'⟩ := (hc f).mp l
      obtain ⟨p,hp,_⟩ := pairWeak H n b
      obtain ⟨j,hj,d,_,hq⟩ := he p ((hf' p).mpr (.inr hp))
      obtain ⟨rfl,rfl⟩ := pairCoords hp hq
      rcases (sk i).mp hi with m|rfl
      · exact (noCycle H _ _ m hj).elim
      · exact (noCycle H _ _ hj hj).elim
    rcases (sk i).mp hi with m|rfl
    · obtain ⟨g,hg,hg'⟩ := h i m f fu he y hy
      exact ⟨g,(hv g).mpr (.inl hg),hg'⟩
    · obtain ⟨g,hg,_⟩ := addWeak H f i y
      exact ⟨g,(hv g).mpr (.inr ((hc g).mpr ⟨f,fu,y,hy,hg⟩)),hg⟩

def Seq (E : M → M → Prop) (a n f : M) :=
  Entries E a n f ∧ ∀ i, E i n → ∃! y, E y a ∧ graphValue E f i y

def seqCheck (a n f : α) : Form α :=
  entriesCheck a n f ⊓ Core.ball n (Core.bex (u1 a)
    (bEval (u2 f) v1 v0 ⊓ Core.ball (u2 a)
      ((bEval (u1 (u2 f)) v2 v0).imp (Core.eq v0 v1))))

theorem satSeq (a n f : α) (s : α → M) :
    Sat E (seqCheck a n f) s ↔ Seq E (s a) (s n) (s f) := by
  simp only [seqCheck,satAnd,satEntries,satBall,satBex,satBEval,satImp,satEq,Option.elim,
    Seq,ExistsUnique,and_imp,and_assoc]

omit [Nonempty M] in
theorem entryBound {a n f i y : M} (he : Entries E a n f) (h : graphValue E f i y) :
    E i n ∧ E y a := by
  obtain ⟨z,hz,hp⟩ := h
  obtain ⟨j,hj,b,hb,hq⟩ := he z hz
  obtain ⟨rfl,rfl⟩ := pairCoords hp hq
  exact ⟨hj,hb⟩

theorem satSequence (a n f : α) (s : α → M) :
    Sat E (WeakTheory.sequence a n f) s ↔ Seq E (s a) (s n) (s f) := by
  simp only [WeakTheory.sequence,satAnd,satGraph,satBall,satBex,satEval,Option.elim]
  constructor
  · rintro ⟨⟨⟨_,u⟩,e⟩,k⟩
    constructor
    · intro z hz
      obtain ⟨i,hi,y,hp⟩ := e z hz
      obtain ⟨b,hb,hq⟩ := k i hi
      have h := (u i hi).unique hq ⟨z,hz,hp⟩
      exact ⟨i,hi,y,h ▸ hb,hp⟩
    · intro i hi
      obtain ⟨b,hb,hq⟩ := k i hi
      exact ⟨b,⟨hb,hq⟩,fun _ h => (u i hi).unique h.2 hq⟩
  · rintro ⟨he,hu⟩
    refine ⟨⟨⟨fun i => ⟨?_,?_⟩,?_⟩,?_⟩,fun i hi => (hu i hi).exists⟩
    · intro hi
      obtain ⟨y,_,h⟩ := (hu i hi).exists
      exact ⟨y,h⟩
    · rintro ⟨y,h⟩
      exact (entryBound he h).1
    · intro i hi
      obtain ⟨y,⟨_,h⟩,k⟩ := hu i hi
      exact ⟨y,h,fun b hb => k b ⟨(entryBound he hb).2,hb⟩⟩
    · intro z hz
      obtain ⟨i,hi,y,_,hp⟩ := he z hz
      exact ⟨i,hi,y,hp⟩

theorem splitSeq (H : Weak E) {a n k g : M} (sk : Succ E n k) (hg : Seq E a k g) :
    ∃ f, Seq E a n f ∧ ∃ y, E y a ∧ Added E f n y g := by
  obtain ⟨f,hf⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 2))
    (Core.bex (u2 1) (boundedPair v1 v0 v2))) ![n,a] g
    (fun z => ∃ i, E i n ∧ ∃ y, E y a ∧ kuratowski E i y z)
    (by intro z; simp only [satBex,satPair,Option.elim]; rfl)
  have sub {i b : M} (h : graphValue E f i b) : graphValue E g i b := by
    obtain ⟨z,hz,hp⟩ := h
    exact ⟨z,((hf z).mp hz).1,hp⟩
  refine ⟨f,⟨fun z hz => ((hf z).mp hz).2,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,⟨hy,⟨z,hz,hp⟩⟩,uniq⟩ := hg.2 i ((sk i).mpr (.inl hi))
    exact ⟨y,⟨hy,z,(hf z).mpr ⟨hz,i,hi,y,hy,hp⟩,hp⟩,fun b hb => uniq b ⟨hb.1,sub hb.2⟩⟩
  · obtain ⟨y,⟨hy,⟨p,hp,kp⟩⟩,uniq⟩ := hg.2 n ((sk n).mpr (.inr rfl))
    refine ⟨y,hy,fun z => ⟨?_,?_⟩⟩
    · intro hz
      obtain ⟨i,hi,b,hb,hq⟩ := hg.1 z hz
      rcases (sk i).mp hi with h|rfl
      · exact .inl ((hf z).mpr ⟨hz,i,h,b,hb,hq⟩)
      · exact .inr (uniq b ⟨hb,z,hz,hq⟩ ▸ hq)
    · exact fun h => h.elim (fun e => ((hf z).mp e).1)
        (fun e => (pairWeak H _ _).unique kp e ▸ hp)

theorem closedContains (H : Weak E) {w : M} (hw : Omega E w) (a : M) :
    ∀ n, E n w → ∀ u, ClosedUpTo E a n u → ∀ f, Seq E a n f → E f u := by
  apply inductionWeak H hw (Core.univ ((closedCheck (u2 (0 : Fin 1)) v1 v0).imp
    (Core.univ ((seqCheck (u1 (u2 0)) v2 v0).imp (Core.mem v0 v1))))) (fun _ => a)
    (fun n => ∀ u, ClosedUpTo E a n u → ∀ f, Seq E a n f → E f u)
    (by intro x; simp only [satAll,satImp,satClosed H,satSeq,satMem,Option.elim])
  · rintro z e u ⟨⟨b,hb,h⟩,_⟩ f hf
    have eq : b = f := extWeak H fun t =>
      ⟨fun ht => (h t ht).elim,fun ht => by
        obtain ⟨i,hi,_⟩ := hf.1 t ht
        exact (e i hi).elim⟩
    exact eq ▸ hb
  · intro n k _ sk ih u hu g hg
    obtain ⟨f,hf,y,hy,he⟩ := splitSeq H sk hg
    have fu := ih u ⟨hu.1,fun i hi => hu.2 i ((sk i).mpr (.inl hi))⟩ f hf
    obtain ⟨t,ht,h⟩ := hu.2 n ((sk n).mpr (.inr rfl)) f fu hf.1 y hy
    exact (addWeak H f n y).unique h he ▸ ht

theorem dEntries (a n f : α) : DeltaZero (entriesCheck a n f) :=
  .ball _ (.bex _ (.bex _ (dPair ..)))

theorem dSeq (a n f : α) : DeltaZero (seqCheck a n f) :=
  dAnd (dEntries ..) (.ball _ (.bex _ (dAnd (.bex _ (dPair ..))
    (.ball _ (.imp (.bex _ (dPair ..)) (.eq ..))))))

theorem dClosed (a n u : α) : DeltaZero (closedCheck a n u) :=
  dAnd (.bex _ (.ball _ .bot)) (.ball _ (.ball _ (.imp (dEntries ..)
    (.ball _ (.bex _ (dAdd ..))))))

def levelCheck (a n l : α) : Form α :=
  Core.exist (closedCheck (u1 a) (u1 n) v0 ⊓
    (Core.ball (u1 l) (seqCheck (u2 a) (u2 n) v0) ⊓
     Core.ball v0 ((seqCheck (u2 a) (u2 n) v0).imp (Core.mem v0 (u2 l)))))

theorem satLevel (H : Weak E) {w : M} (hw : Omega E w) (a n l : α) (s : α → M)
    (hn : E (s n) w) :
    Sat E (levelCheck a n l) s ↔ ∀ f, E f (s l) ↔ Seq E (s a) (s n) f := by
  simp only [levelCheck,satEx,satAnd,satBall,satImp,satClosed H,satSeq,satMem,Option.elim]
  constructor
  · rintro ⟨u,h,hf,k⟩ f
    exact ⟨hf f,fun e => k f (closedContains H hw _ _ hn u h f e) e⟩
  · intro h
    obtain ⟨u,k⟩ := closedExists H hw (s a) _ hn
    exact ⟨u,k,fun f => (h f).mp,fun f _ => (h f).mpr⟩

theorem stringsWeak (H : Weak E) {w : M} (hw : Omega E w) (a : M) :
    ∃ t, ∀ f, E f t ↔ ∃ n, E n w ∧ Seq E a n f := by
  let p := levelCheck (u2 (0 : Fin 1)) v1 v0
  have hp : SetTheory.SigmaOne p := .witness (.bounded (dAnd (dClosed ..)
    (dAnd (.ball _ (dSeq ..)) (.ball _ (.imp (dSeq ..) (.mem ..))))))
  let v : Fin 1 → M := fun _ => a
  let R := fun n l => Sat E p (fun i => i.elim l (fun j => j.elim n v))
  have eqv (n : M) (hn : E n w) (l : M) : R n l ↔ ∀ f, E f l ↔ Seq E a n f :=
    satLevel H hw (u2 (0 : Fin 1)) v1 v0 (fun i => i.elim l (fun j => j.elim n v)) hn
  have hu (n : M) (hn : E n w) : ∃! l, R n l := by
    obtain ⟨u,h⟩ := closedExists H hw a n hn
    obtain ⟨l,hl⟩ := subsetWeak H (seqCheck (u1 (0 : Fin 2)) (u1 1) v0)
      ![a,n] u (Seq E a n) (fun _ => satSeq ..)
    have hh (f : M) : E f l ↔ Seq E a n f :=
      (hl f).trans ⟨And.right,fun k => ⟨closedContains H hw _ n hn u h f k,k⟩⟩
    exact ⟨l,(eqv n hn l).mpr hh,fun b hb =>
      extWeak H fun f => ((eqv n hn b).mp hb f).trans (hh f).symm⟩
  obtain ⟨c,hc⟩ := imageWeak H p hp v w R (fun _ _ => Iff.rfl) hu
  obtain ⟨t,ht⟩ := (unionSemantics E).mp
    (H _ (by simp [WeakTheory.base, SetTheory.weakTheory])) c
  refine ⟨t,fun f => (ht f).trans ?_⟩
  constructor
  · rintro ⟨l,hl,hf⟩
    obtain ⟨n,hn,h⟩ := (hc l).mp hl
    exact ⟨n,hn,((eqv n hn l).mp h f).mp hf⟩
  · rintro ⟨n,hn,hf⟩
    obtain ⟨l,h,_⟩ := hu n hn
    exact ⟨l,(hc l).mpr ⟨n,hn,h⟩,((eqv n hn l).mp h f).mpr hf⟩

theorem strings : Expected.strings := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [stringsSentence,satAll,satImp,satOmega,satEx,satExact,satBex,satSequence,Option.elim]
  exact fun _ a hw => stringsWeak H hw a

open JointFoundations.FND02.Core (isOrdSet transSet)
local notation "u3" x:max => some (some (some x))
local notation "u4" x:max => some (some (some (some x)))
local notation "u5" x:max => some (some (some (some (some x))))
local notation "v5" => some (some (some (some (some none))))
local notation "v6" => some (some (some (some (some (some none)))))

theorem minimalWeak (H : Weak E) (a : M) (h : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x := by
  obtain ⟨x,hx,k⟩ := (foundationSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) a h
  exact ⟨x,hx,fun y hy e => k y e hy⟩

theorem ordWeak (H : Weak E) {a : M} (h : transSet E a)
    (ht : ∀ x, E x a → transSet E x)
    (hc : ∀ x, E x a → ∀ y, E y a → x = y ∨ E x y ∨ E y x) : isOrdSet E a :=
  ⟨h,fun b _ => minimalWeak H b,fun x _ e => noCycle H x x e e,hc,
    fun x _ y _ z hz e => ht z hz y e.2 x e.1⟩

theorem ordCompare (H : Weak E) {a b : M} (ha : isOrdSet E a) (hb : isOrdSet E b) :
    a = b ∨ E a b ∨ E b a := by
  have least {u v : M} (hu : isOrdSet E u) (hv : isOrdSet E v)
      (h : ¬ Core.setIncl E u v) :
      ∃ x, E x u ∧ ∀ t, E t x ↔ E t u ∧ E t v := by
    obtain ⟨d,hd⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))).not (fun _ => v) u
      (fun t => ¬ E t v) (fun _ => Iff.rfl)
    obtain ⟨x,hx,k⟩ := minimalWeak H d (by
      by_contra he
      exact h fun t ht => Classical.byContradiction fun e => he ⟨t,(hd t).mpr ⟨ht,e⟩⟩)
    obtain ⟨xu,xv⟩ := (hd x).mp hx
    refine ⟨x,xu,fun t => ⟨fun e => ⟨hu.1 x xu t e,?_⟩,?_⟩⟩
    · by_contra tv
      exact k t ((hd t).mpr ⟨hu.1 x xu t e,tv⟩) e
    · rintro ⟨tu,tv⟩
      rcases hu.2.2.2.1 t tu x xu with rfl|lt|gt
      · contradiction
      · exact lt
      · exact (xv (hv.1 t tv x gt)).elim
  by_cases ab : Core.setIncl E a b
  · by_cases ba : Core.setIncl E b a
    · exact .inl (extWeak H fun t => ⟨ab t,ba t⟩)
    obtain ⟨x,hx,k⟩ := least hb ha ba
    have e : x = a := extWeak H fun t => (k t).trans ⟨And.right,fun h => ⟨ab t h,h⟩⟩
    exact .inr (.inl (e ▸ hx))
  obtain ⟨x,hx,k⟩ := least ha hb ab
  by_cases ba : Core.setIncl E b a
  · have e : x = b := extWeak H fun t => (k t).trans ⟨And.right,fun h => ⟨ba t h,h⟩⟩
    exact .inr (.inr (e ▸ hx))
  obtain ⟨y,hy,l⟩ := least hb ha ba
  have e : x = y := extWeak H fun t => (k t).trans (and_comm.trans (l t).symm)
  have h := (k x).mpr ⟨hx,e.symm ▸ hy⟩
  exact (noCycle H x x h h).elim

def ordCheck (a : α) : Form α :=
  Core.boundedOrdinal a ⊓ Core.ball a (Core.ball (u1 a)
    (Core.eq v1 v0 ⊔ (Core.mem v1 v0 ⊔ Core.mem v0 v1)))

theorem dOrd (a : α) : DeltaZero (ordCheck a) :=
  dAnd (dAnd (.ball _ (.ball _ (.mem ..))) (.ball _ (.ball _ (.ball _ (.mem ..)))))
    (.ball _ (.ball _ (.imp (.imp (.eq ..) .bot) (.imp (.imp (.mem ..) .bot) (.mem ..)))))

private theorem satBO (x : α) (s : α → M) :
    Sat E (Core.boundedOrdinal x) s ↔ transSet E (s x) ∧ ∀ y, E y (s x) → transSet E y :=
  (ordinalRealize E s x).2.2

theorem satOrd (H : Weak E) (a : α) (s : α → M) :
    Sat E (ordCheck a) s ↔ isOrdSet E (s a) := by
  simp only [ordCheck,satAnd,satBO,satBall,satOr,satMem,satEq,Option.elim]
  exact ⟨fun ⟨⟨h,k⟩,l⟩ => ordWeak H h k l,fun h =>
    ⟨⟨h.1,fun _ e => (ordMember h e).1⟩,h.2.2.2.1⟩⟩

/-- Internal minimality, without assuming external well-foundedness. -/
def MinimalOn (E : M → M → Prop) (t r : M) :=
  ∀ d, (∀ x, E x d → E x t) → (∃ x, E x d) →
    ∃ x, E x d ∧ ∀ y, E y d → ¬ graphValue E r x y

def LocalRank (E : M → M → Prop) (t r v f x a : M) :=
  isOrdSet E a ∧
  (∀ y, E y t → graphValue E r x y →
    ∃ b, E b v ∧ graphValue E f y b ∧ E b a) ∧
  ∀ z, E z a → ∃ y, E y t ∧ graphValue E r x y ∧
    ∃ b, E b v ∧ graphValue E f y b ∧ (z = b ∨ E z b)

def localCheck (t r v f x a : α) : Form α :=
  ordCheck a ⊓
  (Core.ball t ((bEval (u1 r) (u1 x) v0).imp (Core.bex (u1 v)
    (bEval (u2 f) v1 v0 ⊓ Core.mem v0 (u2 a)))) ⊓
  Core.ball a (Core.bex (u1 t) (bEval (u2 r) (u2 x) v0 ⊓
    Core.bex (u2 v) (bEval (u3 f) v1 v0 ⊓ (Core.eq v2 v0 ⊔ Core.mem v2 v0)))))

theorem dEval (f x y : α) : DeltaZero (bEval f x y) := .bex _ (dPair ..)
theorem dLocal (t r v f x a : α) : DeltaZero (localCheck t r v f x a) :=
  dAnd (dOrd _) (dAnd (.ball _ (.imp (dEval ..) (.bex _ (dAnd (dEval ..) (.mem ..)))))
    (.ball _ (.bex _ (dAnd (dEval ..) (.bex _ (dAnd (dEval ..)
      (.imp (.imp (.eq ..) .bot) (.mem ..))))))))

theorem satLocal (H : Weak E) (t r v f x a : α) (s : α → M) :
    Sat E (localCheck t r v f x a) s ↔ LocalRank E (s t) (s r) (s v) (s f) (s x) (s a) := by
  simp only [localCheck,satAnd,satOrd H,satBall,satImp,satBEval,satBex,satMem,satOr,satEq,
    Option.elim,LocalRank]

def PartialRank (E : M → M → Prop) (t r v f : M) :=
  ∀ x, E x t → ∀ a, E a v → graphValue E f x a → LocalRank E t r v f x a

def partialCheck (t r v f : α) : Form α :=
  Core.ball t (Core.ball (u1 v) ((bEval (u2 f) v1 v0).imp
    (localCheck (u2 t) (u2 r) (u2 v) (u2 f) v1 v0)))

def HasRank (E : M → M → Prop) (t r x a : M) :=
  ∃ v f, E a v ∧ graphValue E f x a ∧ PartialRank E t r v f

def hasCheck (t r x a : α) : Form α :=
  Core.exist (Core.exist (Core.mem (u2 a) v1 ⊓
    (bEval v0 (u2 x) (u2 a) ⊓ partialCheck (u2 t) (u2 r) v1 v0)))

theorem sigmaHas (t r x a : α) : SetTheory.SigmaOne (hasCheck t r x a) :=
  .witness (.witness (.bounded (dAnd (.mem ..) (dAnd (dEval ..)
    (.ball _ (.ball _ (.imp (dEval ..) (dLocal ..))))))))

theorem satHas (H : Weak E) (t r x a : α) (s : α → M) :
    Sat E (hasCheck t r x a) s ↔ HasRank E (s t) (s r) (s x) (s a) := by
  simp only [hasCheck,partialCheck,satEx,satAnd,satMem,satBEval,satBall,satImp,satLocal H,
    Option.elim,HasRank,PartialRank]

omit [Nonempty M] in
theorem rankLower {t r x a : M} (hx : E x t) (h : HasRank E t r x a) :
    isOrdSet E a ∧
    (∀ y, E y t → graphValue E r x y → ∃ b, HasRank E t r y b ∧ E b a) ∧
    ∀ z, E z a → ∃ y, E y t ∧ graphValue E r x y ∧ ∃ b, HasRank E t r y b ∧ (z = b ∨ E z b) := by
  obtain ⟨v,f,ha,hf,k⟩ := h
  obtain ⟨o,l,u⟩ := k x hx a ha hf
  refine ⟨o,?_,?_⟩
  · intro y hy e
    obtain ⟨b,hb,hg,lt⟩ := l y hy e
    exact ⟨b,⟨v,f,hb,hg,k⟩,lt⟩
  · intro z hz
    obtain ⟨y,hy,e,b,hb,hg,lt⟩ := u z hz
    exact ⟨y,hy,e,b,⟨v,f,hb,hg,k⟩,lt⟩

theorem rankUnique (H : Weak E) {t r : M} (wf : MinimalOn E t r) :
    ∀ x, E x t → ∀ a b, HasRank E t r x a → HasRank E t r x b → a = b := by
  let Bad := fun x => ∃ a b, HasRank E t r x a ∧ HasRank E t r x b ∧ a ≠ b
  obtain ⟨d,hd⟩ := subsetWeak H (Core.exist (Core.exist
    (hasCheck (u3 (0 : Fin 2)) (u3 1) v2 v1 ⊓
    (hasCheck (u3 0) (u3 1) v2 v0 ⊓ (Core.eq v1 v0).not)))) ![t,r] t Bad
    (by intro x; simp only [satEx,satAnd,satHas H,satNeg,satEq,Option.elim]; rfl)
  intro x hx a b ha hb
  by_contra ne
  obtain ⟨y,hy,k⟩ := wf d (fun z hz => ((hd z).mp hz).1)
    ⟨x,(hd x).mpr ⟨hx,a,b,ha,hb,ne⟩⟩
  obtain ⟨yt,u,v,hu,hv,e⟩ := (hd y).mp hy
  have incl {p q : M} (hp : HasRank E t r y p) (hq : HasRank E t r y q) :
      ∀ z, E z p → E z q := by
    intro z hz
    obtain ⟨w,hw,edge,i,hi,lt⟩ := (rankLower yt hp).2.2 z hz
    obtain ⟨j,hj,jq⟩ := (rankLower yt hq).2.1 w hw edge
    have eq : i = j := by
      by_contra h
      exact k w ((hd w).mpr ⟨hw,i,j,hi,hj,h⟩) edge
    subst j
    exact lt.elim (fun h => h.symm ▸ jq) ((rankLower yt hq).1.1 i jq z)
  exact e (extWeak H fun z => ⟨incl hu hv z,incl hv hu z⟩)

theorem rankPool (H : Weak E) {t r : M} (wf : MinimalOn E t r) :
    ∃ v f, PartialRank E t r v f ∧ (∀ x a, graphValue E f x a → E a v) ∧ ∀ x, E x t → ∀ a, HasRank E t r x a →
      E a v ∧ graphValue E f x a := by
  obtain ⟨d,hd⟩ := subsetWeak H (Core.exist (hasCheck (u2 (0 : Fin 2)) (u2 1) v1 v0))
    ![t,r] t (fun x => ∃ a, HasRank E t r x a)
    (by intro x; simp only [satEx,satHas H,Option.elim]; rfl)
  have hu (x : M) (hx : E x d) : ∃! a, HasRank E t r x a := by
    obtain ⟨h,a,ha⟩ := (hd x).mp hx
    exact ⟨a,ha,fun b hb => rankUnique H wf x h b a hb ha⟩
  let p := hasCheck (u2 (0 : Fin 2)) (u2 1) v1 v0
  obtain ⟨v,hv⟩ := imageWeak H p (sigmaHas ..) ![t,r] d (HasRank E t r)
    (fun _ _ => satHas H ..) hu
  obtain ⟨f,hf,k⟩ := graphWeak H p ![t,r] d v (HasRank E t r) (fun _ _ => satHas H ..)
    (by
      intro x hx
      obtain ⟨a,ha,uniq⟩ := hu x hx
      exact ⟨a,⟨(hv a).mpr ⟨x,hx,ha⟩,ha⟩,fun b hb => uniq b hb.2⟩)
  have pool (x : M) (hx : E x t) (a : M) (ha : HasRank E t r x a) :
      E a v ∧ graphValue E f x a := by
    have xd := (hd x).mpr ⟨hx,a,ha⟩
    obtain ⟨b,hb,g,h⟩ := k x xd
    exact (hu x xd).unique h ha ▸ And.intro hb g
  refine ⟨v,f,?_,?_,pool⟩
  case refine_2 =>
    intro x a g
    have xd := (hf.1.1 x).mpr ⟨a,g⟩
    obtain ⟨b,hb,h,_⟩ := k x xd
    exact (hf.1.2 x xd).unique h g ▸ hb
  intro x hx a _ g
  have xd := (hf.1.1 x).mpr ⟨a,g⟩
  obtain ⟨b,_,h,hb⟩ := k x xd
  have e := (hf.1.2 x xd).unique h g
  subst b
  obtain ⟨o,l,u⟩ := rankLower hx hb
  refine ⟨o,?_,?_⟩
  · intro y hy edge
    obtain ⟨j,hj,lt⟩ := l y hy edge
    exact ⟨j,(pool y hy j hj).1,(pool y hy j hj).2,lt⟩
  · intro z hz
    obtain ⟨y,hy,edge,j,hj,lt⟩ := u z hz
    exact ⟨y,hy,edge,j,(pool y hy j hj).1,(pool y hy j hj).2,lt⟩

theorem nextRank (H : Weak E) {t r v f x : M} (h : PartialRank E t r v f)
    (k : ∀ y, E y t → graphValue E r x y → ∃ b, E b v ∧ graphValue E f y b) :
    ∃ a, LocalRank E t r v f x a := by
  obtain ⟨u,hu⟩ := (unionSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) v
  obtain ⟨c,hc⟩ := unionWeak H v u
  let P := fun z => ∃ y, E y t ∧ graphValue E r x y ∧
    ∃ b, E b v ∧ graphValue E f y b ∧ (z = b ∨ E z b)
  obtain ⟨a,ha⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 5))
    (bEval (u2 1) (u2 2) v0 ⊓ Core.bex (u2 3) (bEval (u3 4) v1 v0 ⊓
      (Core.eq v2 v0 ⊔ Core.mem v2 v0)))) ![t,r,x,v,f] c P
    (by intro z; simp only [satBex,satAnd,satBEval,satOr,satMem,satEq,Option.elim]; rfl)
  have mem (z : M) : E z a ↔ P z := by
    refine (ha z).trans ⟨And.right,fun e => ⟨(hc z).mpr ?_,e⟩⟩
    obtain ⟨_,_,_,b,hb,_,lt⟩ := e
    exact lt.elim (fun eq => .inl (eq.symm ▸ hb)) (fun l => .inr ((hu z).mpr ⟨b,hb,l⟩))
  have o (z : M) (hz : E z a) : isOrdSet E z := by
    obtain ⟨y,hy,_,b,hb,g,lt⟩ := (mem z).mp hz
    have ob := (h y hy b hb g).1
    exact lt.elim (fun eq => eq.symm ▸ ob) (ordMember ob)
  refine ⟨a,ordWeak H ?_ (fun z hz => (o z hz).1)
    (fun z hz w hw => ordCompare H (o z hz) (o w hw)),?_,fun z => (mem z).mp⟩
  · intro z hz w hw
    obtain ⟨y,hy,e,b,hb,g,lt⟩ := (mem z).mp hz
    exact (mem w).mpr ⟨y,hy,e,b,hb,g,.inr (lt.elim (fun eq => eq ▸ hw)
      (fun l => (h y hy b hb g).1.1 z l w hw))⟩
  · intro y hy e
    obtain ⟨b,hb,g⟩ := k y hy e
    exact ⟨b,hb,g,(mem b).mpr ⟨y,hy,e,b,hb,g,.inl rfl⟩⟩

theorem rankTotal (H : Weak E) {t r : M} (wf : MinimalOn E t r) :
    ∀ x, E x t → ∃ a, HasRank E t r x a := by
  obtain ⟨v,f,h,bound,pool⟩ := rankPool H wf
  obtain ⟨d,hd⟩ := subsetWeak H (Core.exist (hasCheck (u2 (0 : Fin 2)) (u2 1) v1 v0)).not
    ![t,r] t (fun x => ¬ ∃ a, HasRank E t r x a)
    (by intro x; simp only [satNeg,satEx,satHas H,Option.elim]; rfl)
  intro z hz
  by_contra ne
  obtain ⟨x,hx,k⟩ := wf d (fun y hy => ((hd y).mp hy).1) ⟨z,(hd z).mpr ⟨hz,ne⟩⟩
  obtain ⟨a,ha⟩ := nextRank H (x := x) h (by
    intro y hy e
    by_contra m
    exact k y ((hd y).mpr ⟨hy,fun ⟨b,hb⟩ => m ⟨b,pool y hy b hb⟩⟩) e)
  obtain ⟨s,hs⟩ := (pairingSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) a a
  obtain ⟨w,hw⟩ := unionWeak H v s
  obtain ⟨g,hg,_⟩ := addWeak H f x a
  have inc (b : M) (hb : E b v) := (hw b).mpr (.inl hb)
  have sub {y b : M} (e : graphValue E f y b) : graphValue E g y b := by
    obtain ⟨p,hp,q⟩ := e
    exact ⟨p,(hg p).mpr (.inl hp),q⟩
  have liftRank {y b : M} (l : LocalRank E t r v f y b) : LocalRank E t r w g y b := by
    refine ⟨l.1,?_,?_⟩
    · intro i hi e
      obtain ⟨j,hj,hf,lt⟩ := l.2.1 i hi e
      exact ⟨j,inc j hj,sub hf,lt⟩
    · intro i hi
      obtain ⟨j,hj,e,c,hc,hf,lt⟩ := l.2.2 i hi
      exact ⟨j,hj,e,c,inc c hc,sub hf,lt⟩
  obtain ⟨p,hp,_⟩ := pairWeak H x a
  refine ((hd x).mp hx).2 ⟨a,w,g,(hw a).mpr (.inr ((hs a).mpr (.inl rfl))),
    ⟨p,(hg p).mpr (.inr hp),hp⟩,?_⟩
  rintro y hy b _ ⟨q,hq,l⟩
  apply liftRank
  rcases (hg q).mp hq with hf|e
  · exact h y hy b (bound y b ⟨q,hf,l⟩) ⟨q,hf,l⟩
  · obtain ⟨rfl,rfl⟩ := pairCoords e l
    exact ha

theorem rankGraph (H : Weak E) {t r : M} (wf : MinimalOn E t r) :
    ∃ f, graphOn E f t ∧ ∀ x, E x t → ∃ a, (graphValue E f x a ∧ isOrdSet E a) ∧
      ∀ y, E y t → graphValue E r x y → ∃ b, E b a ∧ graphValue E f y b := by
  obtain ⟨v,_,_,_,pool⟩ := rankPool H wf
  obtain ⟨f,hf,k⟩ := graphWeak H (hasCheck (u2 (0 : Fin 2)) (u2 1) v1 v0)
    ![t,r] t v (HasRank E t r) (fun _ _ => satHas H ..) (by
      intro x hx
      obtain ⟨a,ha⟩ := rankTotal H wf x hx
      exact ⟨a,⟨(pool x hx a ha).1,ha⟩,fun b hb => rankUnique H wf x hx b a hb.2 ha⟩)
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨a,_,g,ha⟩ := k x hx
  refine ⟨a,⟨g,(rankLower hx ha).1⟩,?_⟩
  intro y hy e
  obtain ⟨b,hb,lt⟩ := (rankLower hx ha).2.1 y hy e
  obtain ⟨c,_,gc,hc⟩ := k y hy
  exact ⟨b,lt,rankUnique H wf y hy c b hc hb ▸ gc⟩

open JointFoundations.FND02.Core (setIncl)
def Stable (E : M → M → Prop) (d g u : M) :=
  ∀ x, E x d → E x u → ∀ y, graphValue E g x y → E y u

def Reach (E : M → M → Prop) (d g x y : M) :=
  ∀ u, Stable E d g u → E x u → E y u

def reachForm (d g x y : α) : Form α :=
  Core.univ ((Core.ball (u1 d) ((Core.mem v0 v1).imp
    (Core.univ ((Core.eval (u3 g) v1 v0).imp (Core.mem v0 v2))))).imp
    ((Core.mem (u1 x) v0).imp (Core.mem (u1 y) v0)))

theorem satReach (d g x y : α) (s : α → M) :
    Sat E (reachForm d g x y) s ↔ Reach E (s d) (s g) (s x) (s y) := by
  simp only [reachForm,satAll,satBall,satImp,satMem,satEval,Option.elim,Stable,Reach]

theorem orbit (H : Weak E) {d g x : M} (_hx : E x d) :
    ∃ c, ∀ y, E y c ↔ E y d ∧ Reach E d g x y :=
  subsetWeak H (reachForm (u1 (0 : Fin 3)) (u1 1) (u1 2) v0) ![d,g,x]
    d (Reach E d g x) (fun _ => satReach ..)

theorem chainWeak (H : Weak E) {d g x : M} (hx : E x d) (hg : graphOn E g d)
    (step : ∀ i, E i d → ∀ j, graphValue E g i j → E j d ∧ setIncl E i j) :
    ∃ c, (∃ i, E i c) ∧ (∀ i, E i c → E i d) ∧ Stable E d g c ∧
      ∀ i, E i c → ∀ j, E j c → setIncl E i j ∨ setIncl E j i := by
  obtain ⟨c,hc⟩ := orbit H hx
  have xc := (hc x).mpr ⟨hx,fun _ _ e => e⟩
  have sub (i : M) (hi : E i c) := ((hc i).mp hi).1
  have cl : Stable E d g c := by
    intro i hi ci j e
    exact (hc j).mpr ⟨(step i hi j e).1,fun u h k =>
      h i hi (((hc i).mp ci).2 u h k) j e⟩
  have inc {i j : M} (hi : E i d) (h : Reach E d g i j) : setIncl E i j := by
    obtain ⟨b,hb⟩ := subsetWeak H (Core.subset (u1 (0 : Fin 1)) v0) (fun _ => i)
      d (setIncl E i) (by intro z; simp only [Core.subset,satBall,satMem,Option.elim]; rfl)
    exact ((hb j).mp (h b (fun z hz zb w e => (hb w).mpr
      ⟨(step z hz w e).1,fun t ht => (step z hz w e).2 t (((hb z).mp zb).2 t ht)⟩)
      ((hb i).mpr ⟨hi,fun _ h => h⟩))).2
  let P := fun i => ∀ j, E j c → Reach E d g i j ∨ Reach E d g j i
  obtain ⟨b,hb⟩ := subsetWeak H (Core.ball (u1 (0 : Fin 3))
    (reachForm (u2 1) (u2 2) v1 v0 ⊔ reachForm (u2 1) (u2 2) v0 v1)) ![c,d,g] c P
    (by intro z; simp only [satBall,satOr,satReach,Option.elim]; rfl)
  have xb := (hb x).mpr ⟨xc,fun j hj => .inl ((hc j).mp hj).2⟩
  have sb : Stable E d g b := by
    intro i hi ib y e
    obtain ⟨ic,k⟩ := (hb i).mp ib
    refine (hb y).mpr ⟨cl i hi ic y e,?_⟩
    intro j hj
    rcases k j hj with h|h
    · obtain ⟨u,hu⟩ := orbit H (step i hi y e).1
      obtain ⟨v,hv⟩ := subsetWeak H (Core.eq v0 (u1 (0 : Fin 2)) ⊔ Core.mem v0 (u1 1))
        ![i,u] d (fun z => z = i ∨ E z u)
        (by intro z; simp only [satOr,satEq,satMem,Option.elim]; rfl)
      have sv : Stable E d g v := by
        intro z hz zv w l
        refine (hv w).mpr ⟨(step z hz w l).1,.inr ((hu w).mpr ⟨(step z hz w l).1,?_⟩)⟩
        rcases ((hv z).mp zv).2 with rfl|zu
        · have eq := (hg.1.2 _ hz).unique l e
          exact fun _ _ h' => eq.symm ▸ h'
        · exact fun a sa ya => sa z hz (((hu z).mp zu).2 a sa ya) w l
      rcases ((hv j).mp (h v sv ((hv i).mpr ⟨hi,.inl rfl⟩))).2 with rfl|ju
      · exact .inr fun a sa ia => sa _ hi ia y e
      · exact .inl ((hu j).mp ju).2
    · exact .inr fun a sa ja => sa i hi (h a sa ja) y e
  refine ⟨c,⟨x,xc⟩,sub,cl,?_⟩
  intro i hi j hj
  exact ((((hb i).mp (((hc i).mp hi).2 b sb xb)).2 j hj)).imp (inc (sub i hi)) (inc (sub j hj))

def Dom (E : M → M → Prop) (f n : M) := ∀ i, E i n ↔ ∃ y, graphValue E f i y
def Step (E : M → M → Prop) (s t : M) :=
  setIncl E s t ∧ ∃ n, Dom E s n ∧ ∃ k, Dom E t k ∧ Succ E n k
def Restr (E : M → M → Prop) (f n s : M) :=
  ∀ z, E z s ↔ E z f ∧ ∃ i, E i n ∧ ∃ y, kuratowski E i y z
def Tree (E : M → M → Prop) (w a t : M) :=
  ∀ s, E s t → ∃ n, E n w ∧ Seq E a n s ∧ ∀ i, E i n → ∃ b, E b t ∧ Restr E s i b
def Play (E : M → M → Prop) (w a t x : M) :=
  Seq E a w x ∧ ∀ i, E i w → ∃ b, E b t ∧ Restr E x i b

theorem satDom (f n : α) (s : α → M) :
    Sat E (Core.domain f n) s ↔ Dom E (s f) (s n) := by
  simp only [Core.domain,satAll,satIff,satMem,satEx,satEval,Option.elim,Dom]

theorem satStep (x y : α) (s : α → M) :
    Sat E (WeakTheory.step x y) s ↔ Step E (s x) (s y) := by
  simp only [WeakTheory.step,Core.subset,Core.successor,satAnd,satBall,satMem,satEx,
    satDom,satAll,satIff,satOr,satEq,Option.elim,Step,setIncl,Succ]

theorem satRestr (f n b : α) (s : α → M) :
    Sat E (Core.restriction f n b) s ↔ Restr E (s f) (s n) (s b) := by
  simp only [Core.restriction,satAll,satIff,satMem,satAnd,satBex,satEx,satK,Option.elim,Restr]

theorem satTree (w a t : α) (s : α → M) :
    Sat E (WeakTheory.tree w a t) s ↔ Tree E (s w) (s a) (s t) := by
  simp only [WeakTheory.tree,satBall,satBex,satAnd,satSequence,satRestr,Option.elim,Tree]

theorem satPlay (w a t x : α) (s : α → M) :
    Sat E (WeakTheory.play w a t x) s ↔ Play E (s w) (s a) (s t) (s x) := by
  simp only [WeakTheory.play,satAnd,satSequence,satBall,satBex,satRestr,Option.elim,Play]

omit [Nonempty M] in
theorem seqDom {a n f : M} (h : Seq E a n f) : Dom E f n := by
  intro i
  constructor
  · intro hi
    obtain ⟨y,_,hy⟩ := (h.2 i hi).exists
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    exact (entryBound h.1 hy).1

theorem natFacts (H : Weak E) {w : M} (hw : Omega E w) :
    ∀ n, E n w → isOrdSet E n ∧ setIncl E n w := by
  apply inductionWeak H hw (ordCheck v0 ⊓ Core.subset v0 (u1 (0 : Fin 1))) (fun _ => w)
    (fun n => isOrdSet E n ∧ setIncl E n w)
    (by intro n; simp only [satAnd,satOrd H,Core.subset,satBall,satMem,Option.elim]; rfl)
  · intro z hz
    exact ⟨ordWeak H (fun x h => (hz x h).elim) (fun x h => (hz x h).elim)
      (fun x h => (hz x h).elim),fun x h => (hz x h).elim⟩
  · rintro n k hn sk ⟨o,sub⟩
    have ord (x : M) (hx : E x k) : isOrdSet E x :=
      ((sk x).mp hx).elim (ordMember o) (fun e => e.symm ▸ o)
    refine ⟨ordWeak H ?_ (fun x hx => (ord x hx).1)
      (fun x hx y hy => ordCompare H (ord x hx) (ord y hy)),?_⟩
    · intro x hx y hy
      exact (sk y).mpr (.inl (((sk x).mp hx).elim (fun h => o.1 x h y hy) (fun e => e ▸ hy)))
    · exact fun x hx => ((sk x).mp hx).elim (sub x) (fun e => e.symm ▸ hn)

theorem cofinal (H : Weak E) {w a t c : M} (hw : Omega E w) (ht : Tree E w a t)
    (ne : ∃ s, E s c) (sub : setIncl E c t)
    (next : ∀ s, E s c → ∃ u, E u c ∧ Step E s u) :
    ∀ i, E i w → ∃ s, E s c ∧ ∃ n, Dom E s n ∧ E i n := by
  have up (s n : M) (hs : E s c) (ds : Dom E s n) :
      ∃ u, E u c ∧ ∃ m, Dom E u m ∧ E n m := by
    obtain ⟨u,hu,_,k,dk,m,dm,sk⟩ := next s hs
    have eq : n = k := extWeak H fun i => (ds i).trans (dk i).symm
    exact ⟨u,hu,m,dm,(sk n).mpr (.inr eq)⟩
  apply inductionWeak H hw (Core.bex (u1 (0 : Fin 1))
    (Core.exist (Core.domain v1 v0 ⊓ Core.mem v2 v0))) (fun _ => c)
    (fun i => ∃ s, E s c ∧ ∃ n, Dom E s n ∧ E i n)
    (by intro i; simp only [satBex,satEx,satAnd,satDom,satMem,Option.elim])
  · intro z hz
    obtain ⟨s,hs⟩ := ne
    obtain ⟨n,hn,f,_⟩ := ht s (sub s hs)
    have oz : isOrdSet E z := ordWeak H (fun x h => (hz x h).elim)
      (fun x h => (hz x h).elim) (fun x h => (hz x h).elim)
    rcases ordCompare H oz (natFacts H hw n hn).1 with rfl|lt|gt
    · exact up s _ hs (seqDom f)
    · exact ⟨s,hs,n,seqDom f,lt⟩
    · exact (hz _ gt).elim
  · rintro i k hi sk ⟨s,hs,n,ds,h⟩
    obtain ⟨m,hm,f,_⟩ := ht s (sub s hs)
    have eq : n = m := extWeak H fun j => (ds j).trans ((seqDom f) j).symm
    subst m
    obtain ⟨l,hl,sl⟩ := hw.1.2 i hi
    have eq : l = k := extWeak H fun j => (sl j).trans (sk j).symm
    subst l
    rcases ordCompare H (natFacts H hw k hl).1 (natFacts H hw n hm).1 with e|lt|gt
    · subst k
      exact up s n hs ds
    · exact ⟨s,hs,n,ds,lt⟩
    · rcases (sk n).mp gt with lt|rfl
      · exact (noCycle H _ _ h lt).elim
      · exact (noCycle H _ _ h h).elim

theorem chainPlay (H : Weak E) {w a t c : M} (hw : Omega E w) (ht : Tree E w a t)
    (ne : ∃ s, E s c) (sub : setIncl E c t)
    (next : ∀ s, E s c → ∃ u, E u c ∧ Step E s u)
    (lin : ∀ i, E i c → ∀ j, E j c → setIncl E i j ∨ setIncl E j i) :
    ∃ x, Play E w a t x := by
  obtain ⟨x,hx⟩ := (unionSemantics E).mp
    (H _ (by simp [WeakTheory.base,SetTheory.weakTheory])) c
  have inc {s i y : M} (h : setIncl E s x) (g : graphValue E s i y) : graphValue E x i y := by
    obtain ⟨z,hz,p⟩ := g
    exact ⟨z,h z hz,p⟩
  have sx (s : M) (hs : E s c) : setIncl E s x := fun z hz => (hx z).mpr ⟨s,hs,hz⟩
  have uniq {s i j b : M} (hs : E s c) (g : graphValue E s i j) (e : graphValue E s i b) :
      j = b := by
    obtain ⟨n,_,f,_⟩ := ht s (sub s hs)
    obtain ⟨hi,hj⟩ := entryBound f.1 g
    exact (f.2 i hi).unique ⟨hj,g⟩ ⟨(entryBound f.1 e).2,e⟩
  have ux {i j b : M} (g : graphValue E x i j) (e : graphValue E x i b) : j = b := by
    obtain ⟨p,hp,k⟩ := g
    obtain ⟨q,hq,l⟩ := e
    obtain ⟨s,hs,ps⟩ := (hx p).mp hp
    obtain ⟨u,hu,qu⟩ := (hx q).mp hq
    rcases lin s hs u hu with h|h
    · exact uniq hu ⟨p,h p ps,k⟩ ⟨q,qu,l⟩
    · exact uniq hs ⟨p,ps,k⟩ ⟨q,h q qu,l⟩
  have cover (i : M) (hi : E i w) : ∃ s, E s c ∧ ∃ n, E i n ∧ Seq E a n s ∧
      ∀ j, E j n → ∃ b, E b t ∧ Restr E s j b := by
    obtain ⟨s,hs,n,d,h⟩ := cofinal H hw ht ne sub next i hi
    obtain ⟨m,_,f,k⟩ := ht s (sub s hs)
    exact ⟨s,hs,m,((seqDom f) i).mpr ((d i).mp h),f,k⟩
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨s,hs,h⟩ := (hx z).mp hz
    obtain ⟨n,hn,f,_⟩ := ht s (sub s hs)
    obtain ⟨i,hi,k⟩ := f.1 z h
    exact ⟨i,(natFacts H hw n hn).2 i hi,k⟩
  · intro i hi
    obtain ⟨s,hs,n,h,f,_⟩ := cover i hi
    obtain ⟨b,hb,g⟩ := (f.2 i h).exists
    exact ⟨b,⟨hb,inc (sx s hs) g⟩,fun _ e => ux e.2 (inc (sx s hs) g)⟩
  · intro i hi
    obtain ⟨s,hs,n,h,f,k⟩ := cover i hi
    obtain ⟨b,hb,hb'⟩ := k i h
    refine ⟨b,hb,fun z => (hb' z).trans ⟨fun e => ⟨sx s hs z e.1,e.2⟩,?_⟩⟩
    rintro ⟨hz,j,hj,y,hp⟩
    obtain ⟨m,hm,fm,_⟩ := ht s (sub s hs)
    have nm : n = m := extWeak H fun l => (seqDom f l).trans (seqDom fm l).symm
    subst m
    obtain ⟨u,_,g⟩ := (f.2 j ((natFacts H hw n hm).1.1 i h j hj)).exists
    have e := ux (inc (sx s hs) g) ⟨z,hz,hp⟩
    subst u
    obtain ⟨q,hq,hq'⟩ := g
    exact ⟨(pairWeak H j y).unique hq' hp ▸ hq,j,hj,y,hp⟩

theorem edges (H : Weak E) (t : M) :
    ∃ r, ∀ x, E x t → ∀ y, E y t → (graphValue E r x y ↔ Step E x y) := by
  let p : BinaryForm (Fin 0) := WeakTheory.step v1 v0
  have h := (SetProof.consequence.{0} _ _).mp (relations p) M E H
  have k := (closeInputSemantics E _).mp h t Fin.elim0
  simp only [satAll,satEx,satExact,satBex,satAnd,satK,satApply,p,satStep,Option.elim] at k
  obtain ⟨r,hr⟩ := k t
  refine ⟨r,?_⟩
  intro x hx y hy
  constructor
  · rintro ⟨z,hz,hp⟩
    obtain ⟨i,_,j,_,hq,e⟩ := (hr z).mp hz
    obtain ⟨rfl,rfl⟩ := pairCoords hp hq
    exact e
  · intro e
    obtain ⟨z,hz,_⟩ := pairWeak H x y
    exact ⟨z,(hr z).mpr ⟨x,hx,y,hy,hz,e⟩,hz⟩

theorem treeMinimal (H : Weak E) {w a t r : M} (hw : Omega E w) (ht : Tree E w a t)
    (np : ¬ ∃ x, Play E w a t x)
    (hr : ∀ x, E x t → ∀ y, E y t → (graphValue E r x y ↔ Step E x y)) :
    MinimalOn E t r := by
  rintro d sub ⟨x,hx⟩
  by_contra h
  have serial (i : M) (hi : E i d) : ∃ j, E j d ∧ graphValue E r i j := by
    by_contra k
    exact h ⟨i,hi,fun j hj e => k ⟨j,hj,e⟩⟩
  have k := (SetProof.consequence.{0} _ _).mp choice M E H
  simp only [choiceSentence,satAll,satEx,satAnd,satExact,satMem,satBex,satEval,
    satGraph,satBall,Option.elim] at k
  obtain ⟨b,hb,g,hg,pick⟩ := k d d r
  have eq : b = d := extWeak H fun i => (hb i).trans ⟨And.left,fun e => ⟨e,serial i e⟩⟩
  subst b
  have step (i : M) (hi : E i d) (j : M) (e : graphValue E g i j) :
      E j d ∧ Step E i j := by
    obtain ⟨l,hl,gl,edge⟩ := pick i hi
    have el := (hg.1.2 i hi).unique gl e
    subst l
    exact ⟨hl,(hr i (sub i hi) j (sub j hl)).mp edge⟩
  obtain ⟨c,ne,cd,cl,lin⟩ := chainWeak H hx hg (fun i hi j e =>
    ⟨(step i hi j e).1,(step i hi j e).2.1⟩)
  apply np
  apply chainPlay H hw ht ne (fun i hi => sub i (cd i hi)) _ lin
  intro i hi
  obtain ⟨j,e⟩ := (hg.1.1 i).mp (cd i hi)
  exact ⟨j,cl i (cd i hi) hi j e,(step i (cd i hi) j e).2⟩

private theorem satOrdinal (a : α) (s : α → M) :
    Sat E (Core.ordinal a) s ↔ isOrdSet E (s a) := (ordinalRealize E s a).2.1

theorem ranks : Expected.ranks := by
  apply (SetProof.consequence.{0} _ _).mpr
  intro M ne E H
  simp only [ranksSentence,labelling,satAll,satImp,satAnd,satOmega,satTree,satNeg,
    satEx,satPlay,satGraph,satBall,satEval,satOrdinal,satStep,satBex,Option.elim]
  rintro w a t ⟨⟨hw,ht⟩,np⟩
  obtain ⟨r,hr⟩ := edges H t
  obtain ⟨f,hf,k⟩ := rankGraph H (treeMinimal H hw ht np hr)
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨b,hb,l⟩ := k x hx
  exact ⟨b,hb,fun y hy e => l y hy ((hr x hx y hy).mpr e)⟩

end PC2D1.FND06.WeakRanks
