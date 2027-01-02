import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakOpen
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakOpen
open JointFoundations.FND02 FirstOrder.Language WeakRanks
open JointFoundations.FND02.Core (graphValue graphOn setIncl kuratowski)
open GameRules (Player)
open private satAnd satAll satEx satBall satBex satExact satK satMem satEval satGraph
  satImp satNeg satOr satIff satEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks

set_option linter.unusedSectionVars false
variable {α M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Sat" => Core.satisfies
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))

theorem endpoints {a r x y : M} (o : WO E a r) (h : graphValue E r x y) :
    E x a ∧ E y a := by
  obtain ⟨z,hz,k⟩ := h
  obtain ⟨u,hu,v,hv,k'⟩ := o.1 z hz
  obtain ⟨rfl,rfl⟩ := pairCoords k k'
  exact ⟨hu,hv⟩

theorem satTurn (P : Player) (w x : α) (s : α → M) :
    Sat E (WeakTheory.turn P w x) s ↔ Turn E P (s w) (s x) := by
  cases P <;> simp only [Turn,WeakTheory.turn,WeakTheory.evenLevels,Core.subset,Core.empty,
    Core.successor,satEx,satAnd,satBex,satDom,satNeg,satBall,satMem,satAll,satImp,satIff,
    satOr,satEq,Option.elim,id]

theorem satChild (x y : α) (s : α → M) :
    Sat E (WeakTheory.step x y) s ↔ Child E (s x) (s y) := by
  simp only [Child,satStep,id]

theorem satHits (u x : α) (s : α → M) :
    Sat E (WeakTheory.hit u x) s ↔ Hits E (s u) (s x) := by
  simp only [Hits,WeakTheory.hit,Core.subset,satBex,satBall,satMem,Option.elim,id]

def earlierForm (l g i x : α) : Form α :=
  Core.exist (Core.exist (Core.eval (u2 l) (u2 i) v1 ⊓ Core.eval (u2 g) v1 v0 ⊓
    Core.mem (u2 x) v0))

theorem satEarlier (l g i x : α) (s : α → M) :
    Sat E (earlierForm l g i x) s ↔ Earlier E (s l) (s g) (s i) (s x) := by
  simp only [earlierForm,satEx,satAnd,satEval,satMem,Option.elim,Earlier,and_assoc]

def addForm (P : Player) (w t u l g i x : α) : Form α :=
  WeakTheory.hit u x ⊔ earlierForm l g i x ⊔
    (WeakTheory.turn P w x ⊓ Core.bex t (WeakTheory.step (u1 x) v0 ⊓
      earlierForm (u1 l) (u1 g) (u1 i) v0)) ⊔
    ((WeakTheory.turn P w x).not ⊓ Core.ball t ((WeakTheory.step (u1 x) v0).imp
      (earlierForm (u1 l) (u1 g) (u1 i) v0)))

theorem satAddForm (P : Player) (w t u l g i x : α) (s : α → M) :
    Sat E (addForm P w t u l g i x) s ↔
      Add E P (s w) (s t) (s u) (Earlier E (s l) (s g) (s i)) (s x) := by
  simp only [addForm,satOr,satHits,satEarlier,satAnd,satTurn,satBex,satChild,satNeg,
    satBall,satImp,Option.elim,Add,or_assoc]

def Run (E : M → M → Prop) (P : Player) (w t u h l g : M) :=
  ∀ i d, graphValue E g i d → E i h ∧
    (∀ j, graphValue E l i j → ∃ b, graphValue E g j b) ∧
    ∀ x, E x d ↔ E x t ∧ Add E P w t u (Earlier E l g i) x

def runForm (P : Player) (w t u h l g : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (u2 g) v1 v0).imp
    (Core.mem v1 (u2 h) ⊓ Core.univ ((Core.eval (u3 l) v2 v0).imp
      (Core.exist (Core.eval (some (u3 g)) v1 v0))) ⊓
    Core.exactSet (Core.mem v0 (u3 t) ⊓ addForm P (u3 w) (u3 t) (u3 u) (u3 l) (u3 g) v2 v0) v0)))

theorem satRun (P : Player) (w t u h l g : α) (s : α → M) :
    Sat E (runForm P w t u h l g) s ↔ Run E P (s w) (s t) (s u) (s h) (s l) (s g) := by
  simp only [runForm,satAll,satImp,satEval,satAnd,satMem,satEx,satExact,satAddForm,
    Option.elim,Run,and_assoc]

def Entry (E : M → M → Prop) (P : Player) (w t u h l i d : M) :=
  ∃ g, Run E P w t u h l g ∧ graphValue E g i d

def entryForm (P : Player) (w t u h l i d : α) : Form α :=
  Core.exist (runForm P (u1 w) (u1 t) (u1 u) (u1 h) (u1 l) v0 ⊓ Core.eval v0 (u1 i) (u1 d))

theorem satEntry (P : Player) (w t u h l i d : α) (s : α → M) :
    Sat E (entryForm P w t u h l i d) s ↔ Entry E P (s w) (s t) (s u) (s h) (s l) (s i) (s d) := by
  simp only [entryForm,satEx,satAnd,satRun,satEval,Option.elim,Entry]

variable {P : Player} {w t u h l g i d : M}

theorem entryUnique (H : Weak E) (o : WO E h l) :
    ∀ i d e, Entry E P w t u h l i d → Entry E P w t u h l i e → d = e := by
  let Bad := fun i => ∃ d e, Entry E P w t u h l i d ∧ Entry E P w t u h l i e ∧ d ≠ e
  obtain ⟨c,hc⟩ := subsetWeak H (Core.exist (Core.exist
    (entryForm P (u3 (0 : Fin 5)) (u3 1) (u3 2) (u3 3) (u3 4) v2 v1 ⊓
     entryForm P (u3 0) (u3 1) (u3 2) (u3 3) (u3 4) v2 v0 ⊓ (Core.eq v1 v0).not)))
    ![w,t,u,h,l] h Bad (by
      intro x
      simp only [satEx,satAnd,satEntry,satNeg,satEq,Option.elim,and_assoc]
      rfl)
  intro i d e hd he
  by_contra ne
  obtain ⟨f,hf,fi⟩ := hd
  obtain ⟨j,hj,mn⟩ := o.2.2.2.2 c (fun x hx => ((hc x).mp hx).1)
    ⟨i,(hc i).mpr ⟨(hf i d fi).1,d,e,⟨f,hf,fi⟩,he,ne⟩⟩
  obtain ⟨_,a,b,⟨r,hr,ra⟩,⟨s,hs,sb⟩,ab⟩ := (hc j).mp hj
  have same (k : M) (jk : graphValue E l j k) (x y : M)
      (rx : graphValue E r k x) (sy : graphValue E s k y) : x = y := by
    by_contra xy
    exact mn k ((hc k).mpr ⟨(hr k x rx).1,x,y,⟨r,hr,rx⟩,⟨s,hs,sy⟩,xy⟩) jk
  have eq : Earlier E l r j = Earlier E l s j := by
    funext z
    apply propext
    constructor
    · rintro ⟨k,x,jk,rx,zx⟩
      obtain ⟨y,sy⟩ := (hs j b sb).2.1 k jk
      exact ⟨k,y,jk,sy,same k jk x y rx sy ▸ zx⟩
    · rintro ⟨k,y,jk,sy,zy⟩
      obtain ⟨x,rx⟩ := (hr j a ra).2.1 k jk
      exact ⟨k,x,jk,rx,(same k jk x y rx sy).symm ▸ zy⟩
  apply ab
  apply extWeak H
  intro z
  rw [(hr j a ra).2.2 z,(hs j b sb).2.2 z,eq]

theorem joined (H : Weak E) (o : WO E h l) {p : M}
    (hp : ∀ d, setIncl E d t → E d p) (P : Player) (w u : M) :
    ∃ c g, graphOn E g c ∧ Run E P w t u h l g ∧
      (∀ i d, graphValue E g i d ↔ Entry E P w t u h l i d) := by
  obtain ⟨c,hc⟩ := subsetWeak H (Core.exist
    (entryForm P (u2 (0 : Fin 5)) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0))
    ![w,t,u,h,l] h (fun i => ∃ d, Entry E P w t u h l i d)
    (by intro x; simp only [satEx,satEntry,Option.elim]; rfl)
  obtain ⟨g,hg,pick⟩ := graphWeak H
    (entryForm P (u2 (0 : Fin 5)) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0)
    ![w,t,u,h,l] c p (Entry E P w t u h l) (fun _ _ => satEntry ..) (by
      intro i hi
      obtain ⟨_,d,r,hr,rd⟩ := (hc i).mp hi
      exact ⟨d,⟨hp d (fun x hx => (((hr i d rd).2.2 x).mp hx).1),r,hr,rd⟩,
        fun e he => entryUnique H o i e d he.2 ⟨r,hr,rd⟩⟩)
  have spec (i d : M) : graphValue E g i d ↔ Entry E P w t u h l i d := by
    constructor
    · intro gd
      have hi := (hg.1.1 i).mpr ⟨d,gd⟩
      obtain ⟨e,_,ge,he⟩ := pick i hi
      exact (hg.1.2 i hi).unique ge gd ▸ he
    · rintro ⟨r,hr,rd⟩
      obtain ⟨e,_,ge,he⟩ := pick i ((hc i).mpr ⟨(hr i d rd).1,d,r,hr,rd⟩)
      exact entryUnique H o i e d he ⟨r,hr,rd⟩ ▸ ge
  refine ⟨c,g,hg,?_,spec⟩
  intro i d gd
  obtain ⟨r,hr,rd⟩ := (spec i d).mp gd
  obtain ⟨hi,down,row⟩ := hr i d rd
  refine ⟨hi,fun j ij => ?_,?_⟩
  · obtain ⟨b,rb⟩ := down j ij
    exact ⟨b,(spec j b).mpr ⟨r,hr,rb⟩⟩
  have eq : Earlier E l g i = Earlier E l r i := by
    funext z
    apply propext
    constructor
    · rintro ⟨j,b,ij,gb,zb⟩
      obtain ⟨a,ra⟩ := down j ij
      exact ⟨j,a,ij,ra,entryUnique H o j b a ((spec j b).mp gb) ⟨r,hr,ra⟩ ▸ zb⟩
    · rintro ⟨j,b,ij,rb,zb⟩
      exact ⟨j,b,ij,(spec j b).mpr ⟨r,hr,rb⟩,zb⟩
  rw [eq]
  exact row

theorem extendRun (H : Weak E) (r : Run E P w t u h l g)
    (hi : E i h) (miss : ¬ ∃ d, graphValue E g i d)
    (down : ∀ j, graphValue E l i j → ∃ b, graphValue E g j b) :
    ∃ d, Entry E P w t u h l i d := by
  obtain ⟨d,hd⟩ := subsetWeak H
    (addForm P (u1 (0 : Fin 6)) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) v0)
    ![w,t,u,l,g,i] t (Add E P w t u (Earlier E l g i)) (fun _ => satAddForm ..)
  obtain ⟨f,hf,_⟩ := addWeak H g i d
  have keep {j b} (gb : graphValue E g j b) : graphValue E f j b := by
    obtain ⟨z,hz,k⟩ := gb
    exact ⟨z,(hf z).mpr (.inl hz),k⟩
  have casesF {j b} (fb : graphValue E f j b) :
      graphValue E g j b ∨ j = i ∧ b = d := by
    obtain ⟨z,hz,k⟩ := fb
    rcases (hf z).mp hz with gz|p
    · exact .inl ⟨z,gz,k⟩
    · exact .inr (pairCoords k p)
  have same {j} (dj : ∀ k, graphValue E l j k → ∃ b, graphValue E g k b) :
      Earlier E l f j = Earlier E l g j := by
    funext x
    apply propext
    constructor
    · rintro ⟨k,b,jk,fb,xb⟩
      rcases casesF fb with gb|⟨rfl,rfl⟩
      · exact ⟨k,b,jk,gb,xb⟩
      · exact (miss (dj k jk)).elim
    · rintro ⟨k,b,jk,gb,xb⟩
      exact ⟨k,b,jk,keep gb,xb⟩
  obtain ⟨z,hz,_⟩ := pairWeak H i d
  refine ⟨d,f,?_,z,(hf z).mpr (.inr hz),hz⟩
  intro j b fb
  have old : E j h ∧ (∀ k, graphValue E l j k → ∃ a, graphValue E g k a) ∧
      ∀ x, E x b ↔ E x t ∧ Add E P w t u (Earlier E l g j) x := by
    rcases casesF fb with gb|⟨rfl,rfl⟩
    · exact r j b gb
    · exact ⟨hi,down,hd⟩
  rw [same old.2.1]
  refine ⟨old.1,fun k jk => ?_,old.2.2⟩
  obtain ⟨a,ga⟩ := old.2.1 k jk
  exact ⟨a,keep ga⟩

theorem totalRun (H : Weak E) (o : WO E h l) {p : M}
    (hp : ∀ d, setIncl E d t → E d p) (P : Player) (w u : M) :
    ∃ g, graphOn E g h ∧ Run E P w t u h l g := by
  obtain ⟨c,g,hg,r,spec⟩ := joined H o hp P w u
  suffices c = h from ⟨g,this ▸ hg,r⟩
  apply extWeak H
  intro x
  constructor
  · intro xc
    obtain ⟨d,gd⟩ := (hg.1.1 x).mp xc
    exact (r x d gd).1
  intro xh
  by_contra xc
  obtain ⟨a,ha⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))).not ![c] h
    (fun y => ¬ E y c) (fun y => Iff.rfl)
  obtain ⟨i,ia,mn⟩ := o.2.2.2.2 a (fun y hy => ((ha y).mp hy).1) ⟨x,(ha x).mpr ⟨xh,xc⟩⟩
  obtain ⟨ih,ic⟩ := (ha i).mp ia
  have miss := mt (hg.1.1 i).mpr ic
  obtain ⟨d,hd⟩ := extendRun H r ih miss (by
    intro j ij
    apply (hg.1.1 j).mp
    by_contra jc
    exact mn j ((ha j).mpr ⟨(endpoints o ij).2,jc⟩) ij)
  exact miss ⟨d,(spec i d).mpr hd⟩

/-- Make a relation by bounded separation and choose on its nonempty rows. -/
theorem selectRows (H : Weak E) {n : ℕ} (q : BinaryForm (Fin n)) (v : Fin n → M)
    (a b : M) (R : M → M → Prop)
    (hr : ∀ x y, Sat E q (fun i => i.elim y (fun j => j.elim x v)) ↔ R x y)
    (total : ∀ x, E x a → ∃ y, E y b ∧ R x y) :
    ∃ f, graphOn E f a ∧ ∀ x, E x a → ∃ y, E y b ∧ graphValue E f x y ∧ R x y := by
  have rel := (SetProof.consequence.{0} _ _).mp (WeakRanks.relations q) M E H
  have k := (closeInputSemantics E _).mp rel a v
  simp only [satAll,satEx,satExact,satBex,satAnd,satK,satApply,Function.comp_def,Option.elim] at k
  obtain ⟨r,kr⟩ := k b
  have spec (z : M) : E z r ↔ ∃ x, E x a ∧ ∃ y, E y b ∧ kuratowski E x y z ∧ R x y := by
    simp only [← hr]
    exact kr z
  have ch := (SetProof.consequence.{0} _ _).mp WeakRanks.choice M E H
  simp only [WeakRanks.choiceSentence,satAll,satEx,satAnd,satExact,satMem,satBex,satEval,
    satGraph,satBall,Option.elim] at ch
  obtain ⟨d,hd,f,hf,pick⟩ := ch a b r
  have eq : d = a := by
    apply extWeak H
    intro x
    rw [hd]
    refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
    obtain ⟨y,hy,hxy⟩ := total x hx
    obtain ⟨z,hz,_⟩ := pairWeak H x y
    exact ⟨y,hy,z,(spec z).mpr ⟨x,hx,y,hy,hz,hxy⟩,hz⟩
  subst d
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨y,hy,fy,z,hz,p⟩ := pick x hx
  obtain ⟨i,_,j,_,p',hij⟩ := (spec z).mp hz
  obtain ⟨rfl,rfl⟩ := pairCoords p p'
  exact ⟨y,hy,fy,hij⟩

def Fresh (E : M → M → Prop) (l g i x : M) :=
  (∃ d, graphValue E g i d ∧ E x d) ∧ ¬ Earlier E l g i x

theorem stabilizes (H : Weak E) (o : WO E h l) (large : ¬ ∃ f, Inj E h t f)
    (hg : graphOn E g h) (r : Run E P w t u h l g) :
    ∃ b, Marking E P w t u h l g b := by
  have stop : ∃ i, E i h ∧ ¬ ∃ x, E x t ∧ Fresh E l g i x := by
    by_contra! go
    obtain ⟨f,hf,pick⟩ := selectRows H
      (Core.exist (Core.eval (u3 (0 : Fin 2)) v2 v0 ⊓ Core.mem v1 v0) ⊓
        (earlierForm (u2 1) (u2 0) v1 v0).not) ![g,l] h t (Fresh E l g)
      (by intro i x; simp only [satAnd,satEx,satEval,satMem,satNeg,satEarlier,Option.elim]; rfl) go
    apply large
    refine ⟨f,hf,fun i hi => ?_,?_⟩
    · obtain ⟨x,hx,fx,_⟩ := pick i hi
      exact ⟨x,hx,fx⟩
    have fresh {i x} (fx : graphValue E f i x) : Fresh E l g i x := by
      have hi := (hf.1.1 i).mpr ⟨x,fx⟩
      obtain ⟨y,_,fy,hy⟩ := pick i hi
      exact (hf.1.2 i hi).unique fy fx ▸ hy
    intro i j x fi fj
    obtain ⟨⟨b,gb,xb⟩,ni⟩ := fresh fi
    obtain ⟨⟨c,gc,xc⟩,nj⟩ := fresh fj
    rcases o.2.2.1 i (r i b gb).1 j (r j c gc).1 with e|ij|ji
    · exact e
    · exact (ni ⟨j,c,ij,gc,xc⟩).elim
    · exact (nj ⟨i,b,ji,gb,xb⟩).elim
  obtain ⟨i,hi,stop⟩ := stop
  obtain ⟨b,gb⟩ := (hg.1.1 i).mp hi
  have eq (x : M) : E x b ↔ Earlier E l g i x := by
    constructor
    · intro xb
      by_contra nx
      exact stop ⟨x,(((r i b gb).2.2 x).mp xb).1,⟨b,gb,xb⟩,nx⟩
    · rintro ⟨j,d,ij,gd,xd⟩
      exact ((r i b gb).2.2 x).mpr
        ⟨(((r j d gd).2.2 x).mp xd).1,.inr (.inl ⟨j,d,ij,gd,xd⟩)⟩
  refine ⟨b,hg,?_,⟨i,hi,gb,eq⟩,?_⟩
  · intro j hj
    obtain ⟨d,gd⟩ := (hg.1.1 j).mp hj
    exact ⟨d,gd,(r j d gd).2.2⟩
  · have same : (fun y => E y b) = Earlier E l g i := funext fun y => propext (eq y)
    exact fun x => ((r i b gb).2.2 x).trans (by rw [same])

theorem marking (H : Weak E) (s : Supply E 12 t) (ord : Hartogs E t h l)
    (P : Player) (w u : M) : ∃ g b, Marking E P w t u h l g b := by
  obtain ⟨p,hp,_⟩ := s
  obtain ⟨g,hg,r⟩ := totalRun H ord.1 (t := t) (p := p)
    (fun d hd => (hp d).mpr (.inr hd)) P w u
  exact ⟨g,stabilizes H ord.1 ord.2.1 hg r⟩

variable {b x y z a s : M}

def AtStage (E : M → M → Prop) (g i x : M) := ∃ d, graphValue E g i d ∧ E x d

def atForm (g i x : α) : Form α :=
  Core.exist (Core.eval (u1 g) (u1 i) v0 ⊓ Core.mem (u1 x) v0)

theorem satAt (g i x : α) (s : α → M) :
    Sat E (atForm g i x) s ↔ AtStage E (s g) (s i) (s x) := by
  simp only [atForm,satEx,satAnd,satEval,satMem,Option.elim,AtStage]

theorem leastStage (H : Weak E) (o : WO E h l) (hg : graphOn E g h)
    (hx : ∃ i, AtStage E g i x) : ∃ i, E i h ∧ Fresh E l g i x := by
  obtain ⟨c,hc⟩ := subsetWeak H (atForm (u1 (0 : Fin 2)) v0 (u1 1)) ![g,x] h
    (fun i => AtStage E g i x) (fun _ => satAt ..)
  obtain ⟨i,d,gd,xd⟩ := hx
  obtain ⟨j,hj,mn⟩ := o.2.2.2.2 c (fun k hk => ((hc k).mp hk).1)
    ⟨i,(hc i).mpr ⟨(hg.1.1 i).mpr ⟨d,gd⟩,d,gd,xd⟩⟩
  obtain ⟨jh,xj⟩ := (hc j).mp hj
  refine ⟨j,jh,xj,?_⟩
  rintro ⟨k,e,jk,ge,xe⟩
  exact mn k ((hc k).mpr ⟨(endpoints o jk).2,e,ge,xe⟩) jk

def Descends (E : M → M → Prop) (u h l g x y : M) :=
  ¬ Hits E u x → ∀ i, E i h → AtStage E g i x → Earlier E l g i y

def descForm (u h l g x y : α) : Form α :=
  (WeakTheory.hit u x).not.imp (Core.ball h ((atForm (u1 g) v0 (u1 x)).imp
    (earlierForm (u1 l) (u1 g) v0 (u1 y))))

theorem satDesc (u h l g x y : α) (s : α → M) :
    Sat E (descForm u h l g x y) s ↔
      Descends E (s u) (s h) (s l) (s g) (s x) (s y) := by
  simp only [descForm,satImp,satNeg,satHits,satBall,satAt,satEarlier,Option.elim,Descends]

theorem attackChoice (H : Weak E) (o : WO E h l) (m : Marking E P w t u h l g b)
    (pr : ∀ x, E x t → ∃ y, E y t ∧ Child E x y) (xt : E x t) :
    ∃ y, E y t ∧ Child E x y ∧ (Turn E P w x → Descends E u h l g x y) ∧
      (¬ Turn E P w x → ∀ z, E z t → Child E x z → Descends E u h l g x z) := by
  obtain ⟨y,yt,xy⟩ := pr x xt
  by_cases hit : Hits E u x
  · exact ⟨y,yt,xy,fun _ nh => (nh hit).elim,fun _ _ _ _ nh => (nh hit).elim⟩
  by_cases any : ∃ i, AtStage E g i x
  · obtain ⟨i,ih,⟨d,gd,xd⟩,first⟩ := leastStage H o m.1 any
    have lower {z} (hz : Earlier E l g i z) : Descends E u h l g x z := by
      intro _ j jh xj
      rcases o.2.2.1 i ih j jh with rfl|ij|ji
      · exact hz
      · obtain ⟨e,ge,xe⟩ := xj
        exact (first ⟨j,e,ij,ge,xe⟩).elim
      · obtain ⟨k,e,ik,ge,ze⟩ := hz
        exact ⟨k,e,o.2.2.2.1 j i k ji ik,ge,ze⟩
    obtain ⟨e,ge,row⟩ := m.2.1 i ih
    have ed := (m.1.1.2 i ih).unique ge gd
    subst e
    rcases ((row x).mp xd).2 with hx|hx|⟨tx,z,zt,xz,hz⟩|⟨nt,all⟩
    · exact (hit hx).elim
    · exact (first hx).elim
    · exact ⟨z,zt,xz,fun _ => lower hz,fun n => (n tx).elim⟩
    · exact ⟨y,yt,xy,fun h => (nt h).elim,fun _ z zt xz => lower (all z zt xz)⟩
  · have desc (z) : Descends E u h l g x z := fun _ i _ xi => (any ⟨i,xi⟩).elim
    exact ⟨y,yt,xy,fun _ => desc y,fun _ z _ _ => desc z⟩

theorem defendChoice (m : Marking E P w t u h l g b)
    (pr : ∀ x, E x t → ∃ y, E y t ∧ Child E x y) (xt : E x t) (nx : ¬ E x b) :
    ¬ Hits E u x ∧ (∃ y, E y t ∧ Child E x y ∧ ¬ E y b) ∧
    (Turn E P w x → ∀ y, E y t → Child E x y → ¬ E y b) := by
  have no := mt (m.2.2.2 x).mpr nx
  have all : Turn E P w x → ∀ y, E y t → Child E x y → ¬ E y b :=
    fun tx y yt xy yb => no ⟨xt,.inr (.inr (.inl ⟨tx,y,yt,xy,yb⟩))⟩
  refine ⟨fun hit => no ⟨xt,.inl hit⟩,?_,all⟩
  by_cases tx : Turn E P w x
  · obtain ⟨y,yt,xy⟩ := pr x xt
    exact ⟨y,yt,xy,all tx y yt xy⟩
  by_contra! fail
  exact no ⟨xt,.inr (.inr (.inr ⟨tx,fail⟩))⟩

local infix:50 " ≼ " => setIncl E

theorem subRefl (x : M) : x ≼ x := fun _ h => h
theorem subTrans {x y z : M} (h : x ≼ y) (k : y ≼ z) : x ≼ z := fun i hi => k i (h i hi)
theorem subEq (H : Weak E) (h : x ≼ y) (k : y ≼ x) : x = y :=
  extWeak H fun i => ⟨h i,k i⟩

theorem satSub (x y : α) (s : α → M) :
    Sat E (Core.subset x y) s ↔ setIncl E (s x) (s y) := by
  simp only [Core.subset,satBall,satMem,Option.elim,setIncl]

theorem edge (c : Child E x y) : Step E x y :=
  (satStep x y id).mp c

theorem strictEdge (H : Weak E) (c : Child E x y) : ¬ y ≼ x := by
  obtain ⟨_,n,dn,k,dk,sk⟩ := edge c
  intro yx
  obtain ⟨v,p,hp,pv⟩ := (dk n).mp ((sk n).mpr (.inr rfl))
  have nn := (dn n).mpr ⟨v,p,yx p hp,pv⟩
  exact noCycle H n n nn nn

theorem domSub {n k : M} (dx : Dom E x n) (dy : Dom E y k) (xy : x ≼ y) : n ≼ k := by
  intro i hi
  obtain ⟨v,p,hp,pv⟩ := (dx i).mp hi
  exact (dy i).mpr ⟨v,p,xy p hp,pv⟩

theorem commonSub (H : Weak E) {n k m : M} (fx : Seq E a n x) (fy : Seq E a k y)
    (fz : Seq E a m z) (xz : x ≼ z) (yz : y ≼ z) (nk : n ≼ k) : x ≼ y := by
  intro p hp
  obtain ⟨i,hi,v,hv,pv⟩ := fx.1 p hp
  obtain ⟨u,hu,q,hq,qu⟩ := (fy.2 i (nk i hi)).exists
  have im := domSub (seqDom fx) (seqDom fz) xz i hi
  have vu := (fz.2 i im).unique ⟨hv,p,xz p hp,pv⟩ ⟨hu,q,yz q hq,qu⟩
  subst u
  rwa [(pairWeak H i v).unique pv qu]

structure Arena (E : M → M → Prop) (w a t : M) : Prop where
  model : Weak E
  nat : Omega E w
  tree : Tree E w a t
  root : ∃ x, E x t ∧ Empty E x
  next : ∀ x, E x t → ∃ y, E y t ∧ Child E x y

theorem satPruned (w a t : M) :
    Sat E (WeakTheory.pruned w a t) id ↔ Tree E w a t ∧
    (∃ x, E x t ∧ Empty E x) ∧ ∀ x, E x t → ∃ y, E y t ∧ Child E x y := by
  simp only [WeakTheory.pruned,satAnd,satTree,satBex,Core.empty,satAll,satNeg,satMem,
    satBall,satChild,Option.elim,id,WeakRanks.Empty,and_assoc]

namespace Arena
variable (A : Arena E w a t)
include A

theorem compare (xt : E x t) (yt : E y t) {m : M} (fz : Seq E a m z)
    (xz : x ≼ z) (yz : y ≼ z) : x ≼ y ∨ y ≼ x := by
  obtain ⟨n,hn,fx,_⟩ := A.tree x xt
  obtain ⟨k,hk,fy,_⟩ := A.tree y yt
  have on := (natFacts A.model A.nat n hn).1
  have ok := (natFacts A.model A.nat k hk).1
  rcases ordCompare A.model on ok with rfl|lt|gt
  · exact .inl (commonSub A.model fx fy fz xz yz (subRefl _))
  · exact .inl (commonSub A.model fx fy fz xz yz (ok.1 _ lt))
  · exact .inr (commonSub A.model fy fx fz yz xz (on.1 _ gt))

theorem comparable (xt : E x t) (yt : E y t) (zt : E z t)
    (xz : x ≼ z) (yz : y ≼ z) : x ≼ y ∨ y ≼ x := by
  obtain ⟨_,_,fz,_⟩ := A.tree z zt
  exact A.compare xt yt fz xz yz

theorem before (xt : E x t) (yt : E y t) (zt : E z t) (c : Child E x y)
    (zy : z ≼ y) : z ≼ x ∨ z = y := by
  obtain ⟨n,_,fx,_⟩ := A.tree x xt
  obtain ⟨m,_,fy,_⟩ := A.tree y yt
  obtain ⟨k,hk,fz,_⟩ := A.tree z zt
  obtain ⟨xy,n',dn,m',dm,sk⟩ := edge c
  have en := extWeak A.model fun j => (dn j).trans ((seqDom fx) j).symm
  have em := extWeak A.model fun j => (dm j).trans ((seqDom fy) j).symm
  subst n'
  subst m'
  by_cases nk : E n k
  · have mk : m ≼ k := by
      intro j hj
      rcases (sk j).mp hj with h|rfl
      · exact (natFacts A.model A.nat k hk).1.1 n nk j h
      · exact nk
    exact .inr (subEq A.model zy (commonSub A.model fy fz fy (subRefl _) zy mk))
  left
  apply commonSub A.model fz fx fy zy xy
  intro j hj
  exact ((sk j).mp (domSub (seqDom fz) (seqDom fy) zy j hj)).resolve_right
    (fun e => nk (e ▸ hj))

theorem toward (xt : E x t) (yt : E y t) (xy : x ≼ y) (ne : x ≠ y) :
    ∃ z, E z t ∧ Child E x z ∧ z ≼ y := by
  obtain ⟨n,hn,fx,_⟩ := A.tree x xt
  obtain ⟨m,hm,fy,rest⟩ := A.tree y yt
  have on := (natFacts A.model A.nat n hn).1
  have om := (natFacts A.model A.nat m hm).1
  have nm : E n m := by
    rcases ordCompare A.model on om with rfl|lt|gt
    · exact (ne (subEq A.model xy (commonSub A.model fy fx fy (subRefl _) xy (subRefl _)))).elim
    · exact lt
    · exact (ne (subEq A.model xy (commonSub A.model fy fx fy (subRefl _) xy (on.1 m gt)))).elim
  obtain ⟨k,hk,sk⟩ := A.nat.1.2 n hn
  have km : k ≼ m := fun j hj =>
    ((sk j).mp hj).elim (om.1 n nm j) (fun e => e.symm ▸ nm)
  have get : ∃ z, E z t ∧ z ≼ y ∧ Dom E z k := by
    rcases ordCompare A.model (natFacts A.model A.nat k hk).1 om with rfl|lt|gt
    · exact ⟨y,yt,subRefl _,seqDom fy⟩
    · obtain ⟨z,zt,rz⟩ := rest k lt
      refine ⟨z,zt,fun j hj => ((rz j).mp hj).1,?_⟩
      intro j
      constructor
      · intro hj
        obtain ⟨v,p,hp,pv⟩ := (seqDom fy j).mp (km j hj)
        exact ⟨v,p,(rz p).mpr ⟨hp,j,hj,v,pv⟩,pv⟩
      · rintro ⟨v,p,hp,pv⟩
        obtain ⟨_,i,hi,u,pu⟩ := (rz p).mp hp
        exact (pairCoords pv pu).1.symm ▸ hi
    · exact (noCycle A.model m m (km m gt) (km m gt)).elim
  obtain ⟨z,zt,zy,dz⟩ := get
  obtain ⟨k',_,fz,_⟩ := A.tree z zt
  have ek := extWeak A.model fun j => (seqDom fz j).trans (dz j).symm
  subst k'
  have xz := commonSub A.model fx fz fy xy zy (fun j hj => (sk j).mpr (.inl hj))
  exact ⟨z,zt,(satStep x z id).mpr ⟨xz,n,seqDom fx,k,dz,sk⟩,zy⟩

theorem subArena (sub : setIncl E s t) (ne : E x s)
    (closed : ∀ y, E y s → ∀ z, E z t → z ≼ y → E z s)
    (pr : ∀ y, E y s → ∃ z, E z s ∧ Child E y z) :
    Sat E (WeakTheory.pruned w a s) id := by
  obtain ⟨r,rt,er⟩ := A.root
  apply (satPruned ..).mpr
  refine ⟨?_,⟨r,closed x ne r rt (fun j hj => (er j hj).elim),er⟩,pr⟩
  intro y ys
  obtain ⟨n,hn,fy,rs⟩ := A.tree y (sub y ys)
  refine ⟨n,hn,fy,?_⟩
  intro i hi
  obtain ⟨z,zt,rz⟩ := rs i hi
  exact ⟨z,closed y ys z zt (fun j hj => ((rz j).mp hj).1),rz⟩

theorem passes {p : M} (sub : s ≼ t) (xs : E x s)
    (comp : ∀ y, E y s → y ≼ x ∨ x ≼ y) (br : Branch E w a s p) : x ≼ p := by
  obtain ⟨n,hn,fx,_⟩ := A.tree x (sub x xs)
  obtain ⟨_,rs⟩ := (satPlay w a s p id).mp br
  obtain ⟨y,ys,ry⟩ := rs n hn
  have yp : y ≼ p := fun j hj => ((ry j).mp hj).1
  rcases comp y ys with yx|xy
  · obtain ⟨m,_,fy,_⟩ := A.tree y (sub y ys)
    apply subTrans _ yp
    apply commonSub A.model fx fy fx (subRefl _) yx
    intro i hi
    obtain ⟨v,q,hq,pv⟩ := (seqDom ((satPlay w a s p id).mp br).1 i).mp
      ((natFacts A.model A.nat n hn).2 i hi)
    exact (seqDom fy i).mpr ⟨v,q,(ry q).mpr ⟨hq,i,hi,v,pv⟩,pv⟩
  · exact subTrans xy yp

theorem along {p : M} (sub : s ≼ t) (xt : E x t) (xp : x ≼ p)
    (br : Branch E w a s p) : ∃ y, E y s ∧ Child E x y ∧ y ≼ p := by
  obtain ⟨n,hn,fx,_⟩ := A.tree x xt
  obtain ⟨fp,rs⟩ := (satPlay w a s p id).mp br
  obtain ⟨k,hk,sk⟩ := A.nat.1.2 n hn
  obtain ⟨y,ys,ry⟩ := rs k hk
  obtain ⟨m,_,fy,_⟩ := A.tree y (sub y ys)
  have yp : y ≼ p := fun j hj => ((ry j).mp hj).1
  have dk : Dom E y k := by
    intro i
    constructor
    · intro hi
      obtain ⟨v,q,hq,pv⟩ := (seqDom fp i).mp ((natFacts A.model A.nat k hk).2 i hi)
      exact ⟨v,q,(ry q).mpr ⟨hq,i,hi,v,pv⟩,pv⟩
    · rintro ⟨v,q,hq,pv⟩
      obtain ⟨_,j,hj,u,pu⟩ := (ry q).mp hq
      exact (pairCoords pv pu).1.symm ▸ hj
  have em := extWeak A.model fun j => (seqDom fy j).trans (dk j).symm
  subst m
  have xy := commonSub A.model fx fy fp xp yp (fun i hi => (sk i).mpr (.inl hi))
  exact ⟨y,ys,(satStep x y id).mpr ⟨xy,n,seqDom fx,k,dk,sk⟩,yp⟩
end Arena

def Follows (E : M → M → Prop) (P : Player) (w t x f y : M) :=
  ∀ z, E z t → setIncl E x z → Turn E P w z → ∀ v, E v t → Child E z v → setIncl E v y → graphValue E f z v

def followForm (P : Player) (w t x f y : α) : Form α :=
  Core.ball t ((Core.subset (u1 x) v0).imp ((WeakTheory.turn P (u1 w) v0).imp
    (Core.ball (u1 t) ((WeakTheory.step v1 v0).imp
      ((Core.subset v0 (u2 y)).imp (Core.eval (u2 f) v1 v0))))))

theorem satFollow (P : Player) (w t x f y : α) (s : α → M) :
    Sat E (followForm P w t x f y) s ↔ Follows E P (s w) (s t) (s x) (s f) (s y) := by
  simp only [followForm,satBall,satImp,satSub,satTurn,satChild,satEval,Option.elim,Follows]

theorem thin (A : Arena E w a t) (xt : E x t) (P : Player) {f : M}
    (hf : graphOn E f t) (legal : ∀ y, E y t → ∃ z, E z t ∧ graphValue E f y z ∧ Child E y z)
    (goal : M → Prop)
    (win : ∀ s, s ≼ t → E x s → (∀ y, E y s → y ≼ x ∨ x ≼ y) →
      (∀ y, E y s → Follows E P w t x f y) → ∀ p, Branch E w a s p → goal p) :
    WinsFrom E P w a t x goal := by
  obtain ⟨s,hs⟩ := subsetWeak A.model
    ((Core.subset v0 (u1 (0 : Fin 4)) ⊔ Core.subset (u1 0) v0) ⊓
      followForm P (u1 1) (u1 2) (u1 0) (u1 3) v0) ![x,w,t,f] t
    (fun y => (y ≼ x ∨ x ≼ y) ∧ Follows E P w t x f y)
    (by intro y; simp only [satAnd,satOr,satSub,satFollow,Option.elim]; rfl)
  have sub : s ≼ t := fun y hy => ((hs y).mp hy).1
  have comp := fun y hy => ((hs y).mp hy).2.1
  have follow := fun y hy => ((hs y).mp hy).2.2
  have xs : E x s := (hs x).mpr ⟨xt,.inl (subRefl _),fun z _ xz _ v _ zv vx =>
    (strictEdge A.model zv (subTrans vx xz)).elim⟩
  have closed (y) (ys : E y s) (z) (zt : E z t) (zy : z ≼ y) : E z s := by
    refine (hs z).mpr ⟨zt,?_,fun u ut xu tu v vt uv vz =>
      follow y ys u ut xu tu v vt uv (subTrans vz zy)⟩
    rcases comp y ys with yx|xy
    · exact .inl (subTrans zy yx)
    · exact A.comparable zt xt (sub y ys) zy xy
  have extend (y) (ys : E y s) (xy : x ≼ y) (z) (zt : E z t) (yz : Child E y z)
      (ok : Turn E P w y → graphValue E f y z) : E z s := by
    refine (hs z).mpr ⟨zt,.inr (subTrans xy (edge yz).1),?_⟩
    intro u ut xu tu v vt uv vz
    rcases A.before (sub y ys) zt vt yz vz with vy|e
    · exact follow y ys u ut xu tu v vt uv vy
    subst v
    have uy := (A.before (sub y ys) zt ut yz (edge uv).1).resolve_right
      (fun e => strictEdge A.model uv (e ▸ subRefl _))
    have yu := (A.before ut zt (sub y ys) uv (edge yz).1).resolve_right
      (fun e => strictEdge A.model yz (e ▸ subRefl _))
    have e := subEq A.model uy yu
    subst u
    exact ok tu
  refine ⟨s,xs,sub,A.subArena sub xs closed ?_,?_,comp,win s sub xs comp follow⟩
  · intro y ys
    by_cases xy : x ≼ y
    · obtain ⟨z,zt,fz,yz⟩ := legal y (sub y ys)
      exact ⟨z,extend y ys xy z zt yz (fun _ => fz),yz⟩
    · obtain ⟨z,zt,yz,zx⟩ := A.toward (sub y ys) xt ((comp y ys).resolve_right xy)
        (fun e => xy (e ▸ subRefl _))
      exact ⟨z,closed x xs z zt zx,yz⟩
  · intro y ys xy
    refine ⟨?_,fun nt z zt yz => extend y ys xy z zt yz (fun ty => (nt ty).elim)⟩
    intro ty z zs yz v vs yv
    exact (hf.1.2 y (sub y ys)).unique
      (follow z zs y (sub y ys) xy ty z (sub z zs) yz (subRefl _))
      (follow v vs y (sub y ys) xy ty v (sub v vs) yv (subRefl _))

theorem hitIff {p : M} : Hits E u p ↔ ∃ z, E z u ∧ z ≼ p := by
  simp only [Hits,WeakTheory.hit,satBex,satSub,Option.elim,id]

theorem attacker (A : Arena E w a t) (o : WO E h l) (m : Marking E P w t u h l g b)
    (xt : E x t) (xb : E x b) : WinsFrom E P w a t x (Hits E u) := by
  obtain ⟨f,hf,pick⟩ := selectRows A.model
    (WeakTheory.step v1 v0 ⊓ ((WeakTheory.turn P (u2 (0 : Fin 5)) v1).imp
      (descForm (u2 1) (u2 2) (u2 3) (u2 4) v1 v0))) ![w,u,h,l,g] t t
    (fun y z => Child E y z ∧ (Turn E P w y → Descends E u h l g y z))
    (by intro y z; simp only [satAnd,satChild,satImp,satTurn,satDesc,Option.elim]; rfl)
    (by
      intro y yt
      obtain ⟨z,zt,yz,ok,_⟩ := attackChoice A.model o m A.next yt
      exact ⟨z,zt,yz,ok⟩)
  apply thin A xt P hf (fun y yt => by
    obtain ⟨z,zt,fz,yz,_⟩ := pick y yt
    exact ⟨z,zt,fz,yz⟩)
  intro s sub xs comp follows p br
  have xp := A.passes sub xs comp br
  obtain ⟨c,hc⟩ := subsetWeak A.model
    (Core.bex (u1 (0 : Fin 4)) (Core.subset (u2 1) v0 ⊓ Core.subset v0 (u2 2) ⊓
      atForm (u2 3) v1 v0)) ![s,x,p,g] h
    (fun i => ∃ y, E y s ∧ x ≼ y ∧ y ≼ p ∧ AtStage E g i y)
    (by intro i; simp only [satBex,satAnd,satSub,satAt,Option.elim,and_assoc]; rfl)
  obtain ⟨k,kh,gb,_⟩ := m.2.2.1
  obtain ⟨i,ic,mn⟩ := o.2.2.2.2 c (fun j hj => ((hc j).mp hj).1)
    ⟨k,(hc k).mpr ⟨kh,x,xs,subRefl _,xp,b,gb,xb⟩⟩
  obtain ⟨ih,y,ys,xy,yp,yi⟩ := (hc i).mp ic
  obtain ⟨z,zs,yz,zp⟩ := A.along sub (sub y ys) yp br
  have desc : Descends E u h l g y z := by
    by_cases ty : Turn E P w y
    · obtain ⟨v,_,fv,_,good⟩ := pick y (sub y ys)
      have fz := follows z zs y (sub y ys) xy ty z (sub z zs) yz (subRefl _)
      exact (hf.1.2 y (sub y ys)).unique fv fz ▸ good ty
    · obtain ⟨_,_,_,_,all⟩ := attackChoice A.model o m A.next (sub y ys)
      exact all ty z (sub z zs) yz
  by_contra fail
  have ny : ¬ Hits E u y := by
    intro hit
    obtain ⟨v,vu,vy⟩ := hitIff.mp hit
    exact fail (hitIff.mpr ⟨v,vu,subTrans vy yp⟩)
  obtain ⟨j,d,ij,gd,zd⟩ := desc ny i ih yi
  exact mn j ((hc j).mpr ⟨(endpoints o ij).2,z,zs,subTrans xy (edge yz).1,zp,d,gd,zd⟩) ij

theorem safeTree (A : Arena E w a t) (o : WO E h l) (m : Marking E P w t u h l g b)
    (ut : u ≼ t) (xt : E x t) (nx : ¬ E x b) : Safe E P w a t u b x := by
  obtain ⟨s,hs⟩ := subsetWeak A.model
    (Core.subset v0 (u1 (0 : Fin 3)) ⊔
      (Core.subset (u1 0) v0 ⊓ Core.ball (u1 1) ((Core.subset (u2 0) v0).imp
        ((Core.subset v0 v1).imp (Core.mem v0 (u2 2)).not)))) ![x,t,b] t
    (fun y => y ≼ x ∨ (x ≼ y ∧ ∀ z, E z t → x ≼ z → z ≼ y → ¬ E z b))
    (by intro y; simp only [satOr,satAnd,satSub,satBall,satImp,satNeg,satMem,Option.elim]; rfl)
  have sub : s ≼ t := fun y hy => ((hs y).mp hy).1
  have xs : E x s := (hs x).mpr ⟨xt,.inl (subRefl _)⟩
  have comp (y) (ys : E y s) : y ≼ x ∨ x ≼ y :=
    (((hs y).mp ys).2).imp_right And.left
  have clear (y) (ys : E y s) (z) (zt : E z t) (xz : x ≼ z) (zy : z ≼ y) : ¬ E z b := by
    rcases ((hs y).mp ys).2 with yx|⟨_,all⟩
    · exact subEq A.model xz (subTrans zy yx) ▸ nx
    · exact all z zt xz zy
  have closed (y) (ys : E y s) (z) (zt : E z t) (zy : z ≼ y) : E z s := by
    apply (hs z).mpr
    refine ⟨zt,?_⟩
    rcases comp y ys with yx|xy
    · exact .inl (subTrans zy yx)
    rcases A.comparable zt xt (sub y ys) zy xy with zx|xz
    · exact .inl zx
    exact .inr ⟨xz,fun v vt xv vz => clear y ys v vt xv (subTrans vz zy)⟩
  have keep (y) (ys : E y s) (xy : x ≼ y) (z) (zt : E z t) (yz : Child E y z) :
      E z s ↔ ¬ E z b := by
    have xz := subTrans xy (edge yz).1
    refine ⟨fun zs => clear z zs z zt xz (subRefl _),fun nz =>
      (hs z).mpr ⟨zt,.inr ⟨xz,?_⟩⟩⟩
    intro v vt xv vz
    rcases A.before (sub y ys) zt vt yz vz with vy|rfl
    · exact clear y ys v vt xv vy
    · exact nz
  refine ⟨s,hs,A.subArena sub xs closed ?_,?_,?_⟩
  · intro y ys
    by_cases xy : x ≼ y
    · obtain ⟨z,zt,yz,nz⟩ := (defendChoice m A.next (sub y ys)
        (clear y ys y (sub y ys) xy (subRefl _))).2.1
      exact ⟨z,(keep y ys xy z zt yz).mpr nz,yz⟩
    obtain ⟨z,zt,yz,zx⟩ := A.toward (sub y ys) xt ((comp y ys).resolve_right xy)
      (fun e => xy (e ▸ subRefl _))
    exact ⟨z,closed x xs z zt zx,yz⟩
  · intro p br hit
    obtain ⟨v,vu,vp⟩ := hitIff.mp hit
    obtain ⟨y,ys,vy,_⟩ := A.along sub (ut v vu) vp br
    have vs := closed y ys v (ut v vu) (edge vy).1
    rcases comp v vs with vx|xv
    · exact (defendChoice m A.next xt nx).1 (hitIff.mpr ⟨v,vu,vx⟩)
    exact (defendChoice m A.next (ut v vu) (clear v vs v (ut v vu) xv (subRefl _))).1
      (hitIff.mpr ⟨v,vu,subRefl _⟩)
  · intro y ys xy z zt yz
    have k := keep y ys xy z zt yz
    refine ⟨k,fun ty => k.mpr ?_,fun ns => attacker A o m zt (Classical.byContradiction fun nz => ns (k.mpr nz))⟩
    exact (defendChoice m A.next (sub y ys) (clear y ys y (sub y ys) xy (subRefl _))).2.2
      ty z zt yz

theorem defender (A : Arena E w a t) (xt : E x t) (safe : Safe E P w a t u b x) :
    WinsFrom E (other P) w a t x (fun p => ¬ Hits E u p) := by
  obtain ⟨s,hs,pr,win,keep⟩ := safe
  have xs : E x s := (hs x).mpr ⟨xt,.inl (subRefl _)⟩
  have st : s ≼ t := fun y ys => ((hs y).mp ys).1
  obtain ⟨tr,root,next⟩ := (satPruned ..).mp pr
  have B : Arena E w a s := ⟨A.model,A.nat,tr,root,next⟩
  obtain ⟨f,hf,pick⟩ := selectRows A.model (WeakTheory.step (some none) (none :
    Option (Option (Fin 0)))) (Fin.elim0) s s (Child E) (fun _ _ => satChild ..) next
  have res := thin B xs (other P) hf pick (fun p => ¬ Hits E u p) (by
    intro r rs _ _ _ p br
    apply win p
    apply (satPlay w a s p id).mpr
    obtain ⟨fp,rest⟩ := (satPlay w a r p id).mp br
    refine ⟨fp,?_⟩
    intro i hi
    obtain ⟨v,vr,rv⟩ := rest i hi
    exact ⟨v,rs v vr,rv⟩)
  obtain ⟨r,xr,rs,rp,moves,comp,rwin⟩ := res
  refine ⟨r,xr,subTrans rs st,rp,?_,comp,rwin⟩
  intro y yr xy
  refine ⟨(moves y yr xy).1,?_⟩
  intro nt z zt yz
  have ty : Turn E P w y := by
    cases P
    · exact Classical.byContradiction nt
    · exact nt
  exact (moves y yr xy).2 nt z ((keep y (rs y yr) xy z zt yz).2.1 ty) yz

theorem fromHartogs (ha : Expected.hartogs) : Expected.openGame := by
  intro M ne E H P w a t u supply hw pr ut
  obtain ⟨h,l,ord⟩ := ha M E H t supply
  obtain ⟨g,b,m⟩ := marking H supply ord P w u
  obtain ⟨tr,root,next⟩ := (satPruned ..).mp pr
  have A : Arena E w a t := ⟨H,(satOmega w id).mp hw,tr,root,next⟩
  refine ⟨h,l,g,b,ord,m,fun x xt => ⟨attacker A ord.1 m xt,fun nx => ?_⟩⟩
  have safe := safeTree A ord.1 m ut xt nx
  exact ⟨defender A xt safe,safe⟩

open JointFoundations.FND02.Core (isOrdSet)
variable {r v f k q c : M}

/-- Only the part of f in a × v matters. Bounded checks suffice for the
collapse witnesses, including totality in both directions. -/
structure Chart (E : M → M → Prop) (a r v f : M) : Prop where
  ord : isOrdSet E v
  clean : ∀ z, E z r → ∃ x, E x a ∧ ∃ y, E y a ∧ kuratowski E x y z
  total : ∀ x, E x a → ∃ i, E i v ∧ graphValue E f x i
  onto : ∀ i, E i v → ∃ x, E x a ∧ graphValue E f x i
  corr : ∀ x, E x a → ∀ i, E i v → graphValue E f x i →
    ∀ y, E y a → ∀ j, E j v → graphValue E f y j →
    (x = y ↔ i = j) ∧ (graphValue E r x y ↔ E j i)

namespace Chart
variable (C : Chart E a r v f)
include C

theorem rank (_xa : E x a) (iv : E i v) (fx : graphValue E f x i) :
    HasRank E a r x i := by
  refine ⟨v,f,iv,fx,?_⟩
  intro y ya j jv fy
  refine ⟨ordMember C.ord jv,?_,?_⟩
  · intro z za yz
    obtain ⟨k,kv,fz⟩ := C.total z za
    exact ⟨k,kv,fz,(C.corr y ya j jv fy z za k kv fz).2.mp yz⟩
  · intro k kj
    have kv := C.ord.1 j jv k kj
    obtain ⟨z,za,fz⟩ := C.onto k kv
    exact ⟨z,za,(C.corr y ya j jv fy z za k kv fz).2.mpr kj,k,kv,fz,.inl rfl⟩

theorem wo (H : Weak E) : WO E a r := by
  have ends {x y} (xy : graphValue E r x y) : E x a ∧ E y a := by
    obtain ⟨z,zr,p⟩ := xy
    obtain ⟨u,ua,v',va,q⟩ := C.clean z zr
    obtain ⟨rfl,rfl⟩ := pairCoords p q
    exact ⟨ua,va⟩
  refine ⟨C.clean,?_,?_,?_,?_⟩
  · intro x xa xx
    obtain ⟨i,iv,fx⟩ := C.total x xa
    have ii := (C.corr x xa i iv fx x xa i iv fx).2.mp xx
    exact noCycle H i i ii ii
  · intro x xa y ya
    obtain ⟨i,iv,fx⟩ := C.total x xa
    obtain ⟨j,jv,fy⟩ := C.total y ya
    rcases ordCompare H (ordMember C.ord iv) (ordMember C.ord jv) with e|ij|ji
    · exact .inl ((C.corr x xa i iv fx y ya j jv fy).1.mpr e)
    · exact .inr (.inr ((C.corr y ya j jv fy x xa i iv fx).2.mpr ij))
    · exact .inr (.inl ((C.corr x xa i iv fx y ya j jv fy).2.mpr ji))
  · intro x y z xy yz
    obtain ⟨xa,ya⟩ := ends xy
    have za := (ends yz).2
    obtain ⟨i,iv,fx⟩ := C.total x xa
    obtain ⟨j,jv,fy⟩ := C.total y ya
    obtain ⟨k,kv,fz⟩ := C.total z za
    exact (C.corr x xa i iv fx z za k kv fz).2.mpr ((ordMember C.ord iv).1 j
      ((C.corr x xa i iv fx y ya j jv fy).2.mp xy) k ((C.corr y ya j jv fy z za k kv fz).2.mp yz))
  · rintro d da ⟨z,zd⟩
    obtain ⟨c,hc⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 2)) (bEval (u2 1) v0 v1))
      ![d,f] v (fun i => ∃ x, E x d ∧ graphValue E f x i)
      (by intro i; simp only [satBex,satBEval,Option.elim]; rfl)
    obtain ⟨k,kv,fz⟩ := C.total z (da z zd)
    obtain ⟨i,ic,mn⟩ := minimalWeak H c ⟨k,(hc k).mpr ⟨kv,z,zd,fz⟩⟩
    obtain ⟨iv,x,xd,fx⟩ := (hc i).mp ic
    refine ⟨x,xd,?_⟩
    intro y yd xy
    obtain ⟨j,jv,fy⟩ := C.total y (da y yd)
    exact mn j ((hc j).mpr ⟨jv,y,yd,fy⟩)
      ((C.corr x (da x xd) i iv fx y (da y yd) j jv fy).2.mp xy)

theorem unique (H : Weak E) (D : Chart E a r u g) : v = u := by
  have eq (x) (xa : E x a) (i j) (iv : E i v) (ju : E j u)
      (fx : graphValue E f x i) (gx : graphValue E g x j) :=
    rankUnique H (C.wo H).2.2.2.2 x xa i j (C.rank xa iv fx) (D.rank xa ju gx)
  apply extWeak H
  intro i
  constructor
  · intro iv
    obtain ⟨x,xa,fx⟩ := C.onto i iv
    obtain ⟨j,ju,gx⟩ := D.total x xa
    exact (eq x xa i j iv ju fx gx).symm ▸ ju
  · intro iu
    obtain ⟨x,xa,gx⟩ := D.onto i iu
    obtain ⟨j,jv,fx⟩ := C.total x xa
    exact eq x xa j i jv iu fx gx ▸ jv
end Chart

theorem collapse (H : Weak E) (o : WO E a r) : ∃ v f, Chart E a r v f := by
  have wf : MinimalOn E a r := o.2.2.2.2
  obtain ⟨v,hv⟩ := imageWeak H (hasCheck (u2 (0 : Fin 2)) (u2 1) v1 v0)
    (sigmaHas ..) ![a,r] a (HasRank E a r) (fun _ _ => satHas H ..) (by
      intro x xa
      obtain ⟨i,hi⟩ := rankTotal H wf x xa
      exact ⟨i,hi,fun j hj => rankUnique H wf x xa j i hj hi⟩)
  have ord (i) (iv : E i v) : isOrdSet E i := by
    obtain ⟨x,xa,xi⟩ := (hv i).mp iv
    exact (rankLower xa xi).1
  have trans : Core.transSet E v := by
    intro i iv j ji
    by_contra jv
    obtain ⟨d,hd⟩ := subsetWeak H (Core.mem (u1 (0 : Fin 1)) v0) ![j] v (E j)
      (fun _ => Iff.rfl)
    obtain ⟨k,kd,mn⟩ := minimalWeak H d ⟨i,(hd i).mpr ⟨iv,ji⟩⟩
    obtain ⟨kv,jk⟩ := (hd k).mp kd
    obtain ⟨x,xa,xk⟩ := (hv k).mp kv
    obtain ⟨y,ya,xy,b,yb,lt⟩ := (rankLower xa xk).2.2 j jk
    have bv := (hv b).mpr ⟨y,ya,yb⟩
    rcases lt with rfl|jb
    · exact jv bv
    obtain ⟨c,yc,ck⟩ := (rankLower xa xk).2.1 y ya xy
    exact mn b ((hd b).mpr ⟨bv,jb⟩) ((rankUnique H wf y ya c b yc yb) ▸ ck)
  have ov := ordWeak H trans (fun i hi => (ord i hi).1)
    (fun i hi j hj => ordCompare H (ord i hi) (ord j hj))
  obtain ⟨g,hg,pick⟩ := graphWeak H (hasCheck (u2 (0 : Fin 2)) (u2 1) v1 v0)
    ![a,r] a v (HasRank E a r) (fun _ _ => satHas H ..) (by
      intro x xa
      obtain ⟨i,hi⟩ := rankTotal H wf x xa
      exact ⟨i,⟨(hv i).mpr ⟨x,xa,hi⟩,hi⟩,fun j hj => rankUnique H wf x xa j i hj.2 hi⟩)
  have rank {x i} (xa : E x a) (gx : graphValue E g x i) : HasRank E a r x i := by
    obtain ⟨j,_,gj,hj⟩ := pick x xa
    exact (hg.1.2 x xa).unique gj gx ▸ hj
  have lt {x y i j} (xa : E x a) (ya : E y a) (gx : graphValue E g x i)
      (gy : graphValue E g y j) (xy : graphValue E r x y) : E j i := by
    obtain ⟨k,yk,ki⟩ := (rankLower xa (rank xa gx)).2.1 y ya xy
    exact rankUnique H wf y ya k j yk (rank ya gy) ▸ ki
  refine ⟨v,g,ov,o.1,?_,?_,?_⟩
  · intro x xa
    obtain ⟨i,iv,gi,_⟩ := pick x xa
    exact ⟨i,iv,gi⟩
  · intro i iv
    obtain ⟨x,xa,xi⟩ := (hv i).mp iv
    obtain ⟨j,_,gj,xj⟩ := pick x xa
    exact ⟨x,xa,rankUnique H wf x xa j i xj xi ▸ gj⟩
  · intro x xa i _ gx y ya j _ gy
    refine ⟨⟨?_,?_⟩,lt xa ya gx gy,?_⟩
    · rintro rfl
      exact (hg.1.2 x xa).unique gx gy
    · rintro rfl
      rcases o.2.2.1 x xa y ya with e|xy|yx
      · exact e
      · exact (noCycle H i i (lt xa ya gx gy xy) (lt xa ya gx gy xy)).elim
      · exact (noCycle H i i (lt ya xa gy gx yx) (lt ya xa gy gx yx)).elim
    · intro ji
      rcases o.2.2.1 x xa y ya with rfl|xy|yx
      · have e := (hg.1.2 x xa).unique gx gy
        subst j
        exact (noCycle H i i ji ji).elim
      · exact xy
      · exact (noCycle H j i ji (lt ya xa gy gx yx)).elim

theorem Chart.iso (C : Chart E a r v f) (D : Chart E b s v g) (H : Weak E) :
    Iso E a r b s := by
  obtain ⟨q,hq,pick⟩ := selectRows H
    (Core.bex (u2 (0 : Fin 3)) (bEval (u3 1) v2 v0 ⊓ bEval (u3 2) v1 v0))
    ![v,f,g] a b (fun x y => ∃ i, E i v ∧ graphValue E f x i ∧ graphValue E g y i)
    (by intro x y; simp only [satBex,satAnd,satBEval,Option.elim]; rfl) (by
      intro x xa
      obtain ⟨i,iv,fx⟩ := C.total x xa
      obtain ⟨y,yb,gy⟩ := D.onto i iv
      exact ⟨y,yb,i,iv,fx,gy⟩)
  have val {x y} (xy : graphValue E q x y) :
      E x a ∧ E y b ∧ ∃ i, E i v ∧ graphValue E f x i ∧ graphValue E g y i := by
    have xa := (hq.1.1 x).mpr ⟨y,xy⟩
    obtain ⟨z,zb,xz,ok⟩ := pick x xa
    have e := (hq.1.2 x xa).unique xz xy
    subst z
    exact ⟨xa,zb,ok⟩
  refine ⟨q,⟨hq,?_,?_⟩,?_,?_⟩
  · intro x xa
    obtain ⟨y,yb,xy,_⟩ := pick x xa
    exact ⟨y,yb,xy⟩
  · intro x y z xz yz
    obtain ⟨xa,zb,i,iv,fx,gz⟩ := val xz
    obtain ⟨ya,_,j,jv,fy,gz'⟩ := val yz
    exact (C.corr x xa i iv fx y ya j jv fy).1.mpr
      ((D.corr z zb i iv gz z zb j jv gz').1.mp rfl)
  · intro y yb
    obtain ⟨i,iv,gy⟩ := D.total y yb
    obtain ⟨x,xa,fx⟩ := C.onto i iv
    obtain ⟨z,zb,xz,j,jv,fx',gz⟩ := pick x xa
    have e := (D.corr y yb i iv gy z zb j jv gz).1.mpr
      ((C.corr x xa i iv fx x xa j jv fx').1.mp rfl)
    exact ⟨x,xa,e.symm ▸ xz⟩
  · intro x y z w xz yw
    obtain ⟨xa,zb,i,iv,fx,gz⟩ := val xz
    obtain ⟨ya,wb,j,jv,fy,gw⟩ := val yw
    exact (C.corr x xa i iv fx y ya j jv fy).2.trans (D.corr z zb i iv gz w wb j jv gw).2.symm

theorem Chart.isoType (C : Chart E a r v f) (D : Chart E b s u g) (H : Weak E)
    (iso : Iso E a r b s) : v = u := by
  obtain ⟨q,hq,onto,corr⟩ := iso
  obtain ⟨p,hp,pick⟩ := selectRows H
    (Core.bex (u2 (0 : Fin 3)) (bEval (u3 1) v2 v0 ⊓ bEval (u3 2) v0 v1))
    ![b,q,g] a u (fun x i => ∃ y, E y b ∧ graphValue E q x y ∧ graphValue E g y i)
    (by intro x y; simp only [satBex,satAnd,satBEval,Option.elim]; rfl) (by
      intro x xa
      obtain ⟨y,yb,xy⟩ := hq.2.1 x xa
      obtain ⟨i,iu,gy⟩ := D.total y yb
      exact ⟨i,iu,y,yb,xy,gy⟩)
  have val {x i} (xa : E x a) (px : graphValue E p x i) :
      ∃ y, E y b ∧ graphValue E q x y ∧ graphValue E g y i := by
    obtain ⟨j,_,pj,ok⟩ := pick x xa
    exact (hp.1.2 x xa).unique pj px ▸ ok
  apply C.unique H (g := p)
  refine ⟨D.ord,C.clean,?_,?_,?_⟩
  · intro x xa
    obtain ⟨i,iu,pi,_⟩ := pick x xa
    exact ⟨i,iu,pi⟩
  · intro i iu
    obtain ⟨y,yb,gy⟩ := D.onto i iu
    obtain ⟨x,xa,xy⟩ := onto y yb
    obtain ⟨j,ju,pj,z,_,xz,gz⟩ := pick x xa
    have e := (hq.1.1.2 x xa).unique xz xy
    subst z
    exact ⟨x,xa,(D.corr y yb j ju gz y yb i iu gy).1.mp rfl ▸ pj⟩
  · intro x xa i iu px y ya j ju py
    obtain ⟨z,zb,xz,gz⟩ := val xa px
    obtain ⟨w,wb,yw,gw⟩ := val ya py
    obtain ⟨eq,lt⟩ := D.corr z zb i iu gz w wb j ju gw
    refine ⟨Iff.trans ?_ eq,(corr x y z w xz yw).trans lt⟩
    constructor
    · rintro rfl
      exact (hq.1.1.2 x xa).unique xz yw
    · rintro rfl
      exact hq.2.2 x y z xz yw

local notation "u4" x:max => some (some (some (some x)))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))

def chartForm (a r v f : α) : Form α :=
  ordCheck v ⊓
  Core.ball r (Core.bex (u1 a) (Core.bex (u2 a) (boundedPair v1 v0 v2))) ⊓
  Core.ball a (Core.bex (u1 v) (bEval (u2 f) v1 v0)) ⊓
  Core.ball v (Core.bex (u1 a) (bEval (u2 f) v0 v1)) ⊓
  Core.ball a (Core.ball (u1 v) ((bEval (u2 f) v1 v0).imp
    (Core.ball (u2 a) (Core.ball (u3 v) ((bEval (u4 f) v1 v0).imp
      (((Core.eq v3 v1).iff (Core.eq v2 v0)) ⊓
        ((bEval (u4 r) v3 v1).iff (Core.mem v0 v2))))))))

theorem dIff {p q : Form α} (h : DeltaZero p) (k : DeltaZero q) : DeltaZero (p.iff q) :=
  dAnd (.imp h k) (.imp k h)

theorem dChart (a r v f : α) : DeltaZero (chartForm a r v f) :=
  dAnd (dAnd (dAnd (dAnd (dOrd _) (.ball _ (.bex _ (.bex _ (dPair ..)))))
    (.ball _ (.bex _ (dEval ..)))) (.ball _ (.bex _ (dEval ..))))
    (.ball _ (.ball _ (.imp (dEval ..) (.ball _ (.ball _ (.imp (dEval ..)
      (dAnd (dIff (.eq ..) (.eq ..)) (dIff (dEval ..) (.mem ..)))))))))

theorem satChart (H : Weak E) (a r v f : α) (s : α → M) :
    Sat E (chartForm a r v f) s ↔ Chart E (s a) (s r) (s v) (s f) := by
  simp only [chartForm,satAnd,satOrd H,satBall,satBex,satPair,satBEval,satImp,satIff,
    satEq,satMem,Option.elim,and_assoc]
  exact ⟨fun ⟨o,c,t,b,k⟩ => ⟨o,c,t,b,k⟩,fun C => ⟨C.ord,C.clean,C.total,C.onto,C.corr⟩⟩

def Code (E : M → M → Prop) (t v z : M) :=
  ∃ a r f, kuratowski E a r z ∧ setIncl E a t ∧ Chart E a r v f

def ClassAt (E : M → M → Prop) (t v c : M) :=
  (∃ z, E z c) ∧ ∀ z, E z c ↔ Code E t v z

def codeForm (t v z : α) : Form α :=
  Core.exist (Core.exist (Core.exist (boundedPair v2 v1 (u3 z) ⊓
    Core.subset v2 (u3 t) ⊓ chartForm v2 v1 (u3 v) v0)))

def classForm (t v c : α) : Form α :=
  Core.bex c (Core.eq v0 v0) ⊓ Core.exactSet (codeForm (u1 t) (u1 v) v0) c

theorem satCode (H : Weak E) (t v z : α) (s : α → M) :
    Sat E (codeForm t v z) s ↔ Code E (s t) (s v) (s z) := by
  simp only [codeForm,satEx,satPair,satSub,satChart H,satAnd,Option.elim,Code,and_assoc]

theorem satClass (H : Weak E) (t v c : α) (s : α → M) :
    Sat E (classForm t v c) s ↔ ClassAt E (s t) (s v) (s c) := by
  simp only [classForm,satAnd,satBex,satEq,satExact,satCode H,Option.elim,and_true,ClassAt]

theorem classIff (H : Weak E) (at' : a ≼ t) (C : Chart E a r v f) :
    OrderClass E t a r c ↔ ClassAt E t v c := by
  constructor
  · intro oc
    obtain ⟨z,p,_⟩ := pairWeak H a r
    refine ⟨⟨z,(oc z).mpr ⟨a,r,p,at',C.wo H,C.iso C H⟩⟩,?_⟩
    intro y
    rw [oc]
    constructor
    · rintro ⟨b,s,k,bt,o,iso⟩
      obtain ⟨u,g,D⟩ := collapse H o
      have e := C.isoType D H iso
      subst u
      exact ⟨b,s,g,k,bt,D⟩
    · rintro ⟨b,s,g,k,bt,D⟩
      exact ⟨b,s,k,bt,D.wo H,C.iso D H⟩
  · intro cl y
    rw [cl.2]
    constructor
    · rintro ⟨b,s,g,k,bt,D⟩
      exact ⟨b,s,k,bt,D.wo H,C.iso D H⟩
    · rintro ⟨b,s,k,bt,o,iso⟩
      obtain ⟨u,g,D⟩ := collapse H o
      have e := C.isoType D H iso
      subst u
      exact ⟨b,s,g,k,bt,D⟩

theorem ClassAt.unpack (cl : ClassAt E t v c) (hz : ∃ z, E z c ∧ kuratowski E a r z) :
    a ≼ t ∧ ∃ f, Chart E a r v f := by
  obtain ⟨z,zc,p⟩ := hz
  obtain ⟨b,s,g,q,bt,D⟩ := (cl.2 z).mp zc
  obtain ⟨rfl,rfl⟩ := pairCoords p q
  exact ⟨bt,g,D⟩

theorem ClassAt.rep (cl : ClassAt E t v c) :
    ∃ a r f, (∃ z, E z c ∧ kuratowski E a r z) ∧ a ≼ t ∧ Chart E a r v f := by
  obtain ⟨z,zc⟩ := cl.1
  obtain ⟨a,r,f,p,at',C⟩ := (cl.2 z).mp zc
  exact ⟨a,r,f,⟨z,zc,p⟩,at',C⟩

def Level (E : M → M → Prop) (a b : M) := ∀ x, E x b ↔ E x a ∨ setIncl E x a

theorem Level.up (p : Level E a b) : a ≼ b := fun x hx => (p x).mpr (.inl hx)
theorem Level.pow (p : Level E a b) (hx : x ≼ a) : E x b := (p x).mpr (.inr hx)

theorem Level.pair (p : Level E a b) (q : Level E b c) (hx : E x a) (hy : E y a)
    (k : kuratowski E x y z) : E z c := by
  obtain ⟨m,hm,n,hn,hz⟩ := k
  apply q.pow
  intro i hi
  rcases (hz i).mp hi with rfl|rfl
  · exact p.pow (fun j hj => (or_self_iff.mp ((hm j).mp hj)).symm ▸ hx)
  · apply p.pow
    intro j hj
    rcases (hn j).mp hj with rfl|rfl <;> assumption

structure Family (E : M → M → Prop) (t h : M) : Prop where
  mem : ∀ c, E c h ↔ ∃ v, ClassAt E t v c
  full : ∀ a r v f, setIncl E a t → Chart E a r v f → ∃ c, E c h ∧ ClassAt E t v c

theorem family (H : Weak E) (supply : Supply E 12 t) : ∃ h, Family E t h := by
  obtain ⟨p1,h1,p2,h2,p3,h3,p4,h4,p5,h5,p6,h6,_⟩ := supply
  change Level E t p1 at h1
  change Level E p1 p2 at h2
  change Level E p2 p3 at h3
  change Level E p3 p4 at h4
  change Level E p4 p5 at h5
  change Level E p5 p6 at h6
  have bound {v z} (k : Code E t v z) : E z p5 := by
    obtain ⟨a,r,f,p,at',C⟩ := k
    apply h4.pair h5 (h3.up a (h2.up a (h1.pow at'))) _ p
    apply h3.pow
    intro i ir
    obtain ⟨x,xa,y,ya,xy⟩ := C.clean i ir
    exact h1.pair h2 (at' x xa) (at' y ya) xy
  obtain ⟨h,hh⟩ := subsetWeak H (Core.exist (classForm (u2 (0 : Fin 1)) v0 v1))
    ![t] p6 (fun c => ∃ v, ClassAt E t v c)
    (by intro c; simp only [satEx,satClass H,Option.elim]; rfl)
  have mem (c) : E c h ↔ ∃ v, ClassAt E t v c := by
    rw [hh]
    refine ⟨And.right,?_⟩
    rintro ⟨v,cl⟩
    exact ⟨h6.pow (fun z zc => bound ((cl.2 z).mp zc)),v,cl⟩
  refine ⟨h,mem,?_⟩
  intro a r v f at' C
  obtain ⟨c,hc⟩ := subsetWeak H (codeForm (u1 (0 : Fin 2)) (u1 1) v0) ![t,v] p5
    (Code E t v) (fun _ => satCode H ..)
  obtain ⟨z,p,_⟩ := pairWeak H a r
  have k : Code E t v z := ⟨a,r,f,p,at',C⟩
  have cl : ClassAt E t v c :=
    ⟨⟨z,(hc z).mpr ⟨bound k,k⟩⟩,fun y => (hc y).trans ⟨And.right,fun hy => ⟨bound hy,hy⟩⟩⟩
  exact ⟨c,(mem c).mpr ⟨v,cl⟩,cl⟩

def Witness (E : M → M → Prop) (c v : M) :=
  ∃ a r f, (∃ z, E z c ∧ kuratowski E a r z) ∧ Chart E a r v f

def witnessForm (c v : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.bex (u3 c) (boundedPair v3 v2 v0) ⊓
    chartForm v2 v1 (u3 v) v0)))

theorem satWitness (H : Weak E) (c v : α) (s : α → M) :
    Sat E (witnessForm c v) s ↔ Witness E (s c) (s v) := by
  simp only [witnessForm,satEx,satAnd,satBex,satPair,satChart H,Option.elim,Witness]

theorem ClassAt.agrees (cl : ClassAt E t v c) (H : Weak E) (wit : Witness E c u) : v = u := by
  obtain ⟨a,r,f,hz,C⟩ := wit
  obtain ⟨_,g,D⟩ := cl.unpack hz
  exact D.unique H C

theorem ClassAt.wit (cl : ClassAt E t v c) : Witness E c v := by
  obtain ⟨a,r,f,hz,_,C⟩ := cl.rep
  exact ⟨a,r,f,hz,C⟩

def Cut (E : M → M → Prop) (a r x p q : M) :=
  (∀ y, E y p ↔ E y a ∧ graphValue E r x y) ∧
  (∀ z, E z q ↔ E z r ∧ ∃ u, E u p ∧ ∃ v, E v p ∧ kuratowski E u v z)

theorem cutExists (H : Weak E) (a r x : M) : ∃ p q, Cut E a r x p q := by
  obtain ⟨p,hp⟩ := subsetWeak H (bEval (u1 (0 : Fin 2)) (u1 1) v0)
    ![r,x] a (graphValue E r x) (fun _ => satBEval ..)
  obtain ⟨q,hq⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 1)) (Core.bex (u2 0)
    (boundedPair v1 v0 v2))) ![p] r
    (fun z => ∃ u, E u p ∧ ∃ v, E v p ∧ kuratowski E u v z)
    (by intro z; simp only [satBex,satPair,Option.elim]; rfl)
  exact ⟨p,q,hp,hq⟩

theorem Chart.cut {p : M} (C : Chart E a r v f) (xa : E x a) (iv : E i v)
    (fx : graphValue E f x i) (cut : Cut E a r x p q) : Chart E p q i f := by
  have pa : p ≼ a := fun y yp => ((cut.1 y).mp yp).1
  refine ⟨ordMember C.ord iv,fun z zq => ((cut.2 z).mp zq).2,?_,?_,?_⟩
  · intro y yp
    obtain ⟨j,jv,fy⟩ := C.total y (pa y yp)
    exact ⟨j,(C.corr x xa i iv fx y (pa y yp) j jv fy).2.mp ((cut.1 y).mp yp).2,fy⟩
  · intro j ji
    have jv := C.ord.1 i iv j ji
    obtain ⟨y,ya,fy⟩ := C.onto j jv
    exact ⟨y,(cut.1 y).mpr ⟨ya,(C.corr x xa i iv fx y ya j jv fy).2.mpr ji⟩,fy⟩
  · intro y yp j ji fy z zp k ki fz
    obtain ⟨eq,lt⟩ := C.corr y (pa y yp) j (C.ord.1 i iv j ji) fy
      z (pa z zp) k (C.ord.1 i iv k ki) fz
    refine ⟨eq,Iff.trans ?_ lt⟩
    constructor
    · rintro ⟨w,wq,k⟩
      exact ⟨w,((cut.2 w).mp wq).1,k⟩
    · rintro ⟨w,wr,k⟩
      exact ⟨w,(cut.2 w).mpr ⟨wr,y,yp,z,zp,k⟩,k⟩

theorem types (H : Weak E) (F : Family E t h) :
    ∃ k, isOrdSet E k ∧ ∀ v, E v k ↔ ∃ c, E c h ∧ ClassAt E t v c := by
  have agrees {c v} (ch : E c h) : Witness E c v ↔ ClassAt E t v c := by
    obtain ⟨u,cu⟩ := (F.mem c).mp ch
    exact ⟨fun cv => cu.agrees H cv ▸ cu,ClassAt.wit⟩
  obtain ⟨k,hk⟩ := imageWeak H (witnessForm (v1 : Option (Option (Fin 0))) v0)
    (.witness (.witness (.witness (.bounded (dAnd (.bex _ (dPair ..)) (dChart ..))))))
    Fin.elim0 h (Witness E) (fun _ _ => satWitness H ..) (by
      intro c ch
      obtain ⟨v,cv⟩ := (F.mem c).mp ch
      exact ⟨v,cv.wit,fun u cu => (cv.agrees H cu).symm⟩)
  have mem (v) : E v k ↔ ∃ c, E c h ∧ ClassAt E t v c := by
    rw [hk]
    exact exists_congr fun c => and_congr_right fun ch => agrees ch
  have ord (v) (vk : E v k) : isOrdSet E v := by
    obtain ⟨_,_,_,_,_,_,C⟩ := (hk v).mp vk
    exact C.ord
  refine ⟨k,ordWeak H ?_ (fun v vk => (ord v vk).1)
    (fun v vk u uk => ordCompare H (ord v vk) (ord u uk)),mem⟩
  intro v vk i iv
  obtain ⟨c,_,cv⟩ := (mem v).mp vk
  obtain ⟨a,r,f,_,at',C⟩ := cv.rep
  obtain ⟨x,xa,fx⟩ := C.onto i iv
  obtain ⟨p,q,cut⟩ := cutExists H a r x
  exact (mem i).mpr (F.full p q i f (fun y yp => at' y ((cut.1 y).mp yp).1)
    (C.cut xa iv fx cut))

/-- Pull the membership order back along a bounded bijection. -/
theorem pullOrder (H : Weak E) (ok : isOrdSet E k)
    (total : ∀ x, E x a → ∃ i, E i k ∧ graphValue E f x i)
    (onto : ∀ i, E i k → ∃ x, E x a ∧ graphValue E f x i)
    (eq : ∀ x, E x a → ∀ i, E i k → graphValue E f x i →
      ∀ y, E y a → ∀ j, E j k → graphValue E f y j → (x = y ↔ i = j)) :
    ∃ r, Chart E a r k f := by
  obtain ⟨p,hp⟩ := productWeak H a a
  obtain ⟨r,hr⟩ := subsetWeak H
    (Core.bex (u1 (0 : Fin 3)) (Core.bex (u2 0) (boundedPair v1 v0 v2 ⊓
      Core.bex (u3 1) (Core.bex (u4 1)
        (bEval (some (u4 2)) v3 v1 ⊓ bEval (some (u4 2)) v2 v0 ⊓ Core.mem v0 v1)))))
    ![a,k,f] p (fun z => ∃ x, E x a ∧ ∃ y, E y a ∧ kuratowski E x y z ∧
      ∃ i, E i k ∧ ∃ j, E j k ∧ graphValue E f x i ∧ graphValue E f y j ∧ E j i)
    (by intro z; simp only [satBex,satPair,satAnd,satBEval,satMem,Option.elim,and_assoc]; rfl)
  refine ⟨r,ok,fun z zr => (hp z).mp ((hr z).mp zr).1,total,onto,?_⟩
  intro x xa i ik fx y ya j jk fy
  refine ⟨eq x xa i ik fx y ya j jk fy,?_,?_⟩
  · rintro ⟨z,zr,xy⟩
    obtain ⟨_,u,_,v,_,uv,b,bk,c,ck,fu,fv,cb⟩ := (hr z).mp zr
    obtain ⟨rfl,rfl⟩ := pairCoords xy uv
    have e := (eq x xa i ik fx x xa b bk fu).mp rfl
    have e' := (eq y ya j jk fy y ya c ck fv).mp rfl
    subst b
    subst c
    exact cb
  · intro ji
    obtain ⟨z,xy,_⟩ := pairWeak H x y
    exact ⟨z,(hr z).mpr ⟨(hp z).mpr ⟨x,xa,y,ya,xy⟩,x,xa,y,ya,xy,i,ik,j,jk,fx,fy,ji⟩,xy⟩

theorem classOrder (H : Weak E) (F : Family E t h) (ok : isOrdSet E k)
    (mem : ∀ v, E v k ↔ ∃ c, E c h ∧ ClassAt E t v c) :
    ∃ l f, Chart E h l k f ∧ ∀ c, E c h → ∃ v, E v k ∧ graphValue E f c v ∧ ClassAt E t v c := by
  obtain ⟨f,hf,pick⟩ := selectRows H (classForm (u2 (0 : Fin 1)) v0 v1)
    ![t] h k (fun c v => ClassAt E t v c) (fun _ _ => satClass H ..)
    (by
      intro c ch
      obtain ⟨v,cv⟩ := (F.mem c).mp ch
      exact ⟨v,(mem v).mpr ⟨c,ch,cv⟩,cv⟩)
  have cl {c v} (ch : E c h) (cv : graphValue E f c v) : ClassAt E t v c := by
    obtain ⟨u,_,cu,cls⟩ := pick c ch
    exact (hf.1.2 c ch).unique cu cv ▸ cls
  obtain ⟨l,C⟩ := pullOrder H ok (a := h) (f := f) (by
      intro c ch
      obtain ⟨v,vk,cv,_⟩ := pick c ch
      exact ⟨v,vk,cv⟩)
    (by
      intro v vk
      obtain ⟨c,ch,cls⟩ := (mem v).mp vk
      obtain ⟨u,_,cu,cs⟩ := pick c ch
      exact ⟨c,ch,cs.agrees H cls.wit ▸ cu⟩)
    (by
      intro c ch v _ cv d dh u _ du
      constructor
      · rintro rfl
        exact (hf.1.2 c ch).unique cv du
      · rintro rfl
        exact extWeak H fun z => ((cl ch cv).2 z).trans ((cl dh du).2 z).symm)
  exact ⟨l,f,C,pick⟩

theorem noInjection (H : Weak E) (F : Family E t h) (C : Chart E h l k f)
    (mem : ∀ v, E v k ↔ ∃ c, E c h ∧ ClassAt E t v c) :
    ¬ ∃ g, Inj E h t g := by
  rintro ⟨g,hg,total,inj⟩
  obtain ⟨a,ha⟩ := subsetWeak H (Core.bex (u1 (0 : Fin 2)) (bEval (u2 1) v0 v1))
    ![h,g] t (fun x => ∃ c, E c h ∧ graphValue E g c x)
    (by intro x; simp only [satBex,satBEval,Option.elim]; rfl)
  obtain ⟨p,hp,pick⟩ := selectRows H
    (Core.bex (u2 (0 : Fin 3)) (bEval (u3 1) v0 v2 ⊓ bEval (u3 2) v0 v1))
    ![h,g,f] a k (fun x i => ∃ c, E c h ∧ graphValue E g c x ∧ graphValue E f c i)
    (by intro x i; simp only [satBex,satAnd,satBEval,Option.elim]; rfl)
    (by
      intro x xa
      obtain ⟨_,c,ch,gx⟩ := (ha x).mp xa
      obtain ⟨i,ik,fi⟩ := C.total c ch
      exact ⟨i,ik,c,ch,gx,fi⟩)
  have val {x i} (xa : E x a) (px : graphValue E p x i) :
      ∃ c, E c h ∧ graphValue E g c x ∧ graphValue E f c i := by
    obtain ⟨j,_,pj,ok⟩ := pick x xa
    exact (hp.1.2 x xa).unique pj px ▸ ok
  obtain ⟨r,D⟩ := pullOrder H C.ord (a := a) (f := p) (by
      intro x xa
      obtain ⟨i,ik,pi,_⟩ := pick x xa
      exact ⟨i,ik,pi⟩)
    (by
      intro i ik
      obtain ⟨c,ch,fi⟩ := C.onto i ik
      obtain ⟨x,xt,gx⟩ := total c ch
      have xa := (ha x).mpr ⟨xt,c,ch,gx⟩
      obtain ⟨j,jk,pj,d,dh,dx,fj⟩ := pick x xa
      have eq := (C.corr d dh j jk fj c ch i ik fi).1.mp (inj d c x dx gx)
      exact ⟨x,xa,eq ▸ pj⟩)
    (by
      intro x xa i ik px y ya j jk py
      obtain ⟨c,ch,gx,fi⟩ := val xa px
      obtain ⟨d,dh,gy,fj⟩ := val ya py
      rw [← (C.corr c ch i ik fi d dh j jk fj).1]
      constructor
      · rintro rfl
        exact inj c d x gx gy
      · rintro rfl
        exact (hg.1.2 c ch).unique gx gy)
  have kk := (mem k).mpr (F.full a r k p (fun x xa => ((ha x).mp xa).1) D)
  exact noCycle H k k kk kk

theorem hartogs : Expected.hartogs := by
  intro M ne E H t supply
  obtain ⟨h,F⟩ := family H supply
  obtain ⟨k,ok,mem⟩ := types H F
  obtain ⟨l,f,C,pick⟩ := classOrder H F ok mem
  refine ⟨h,l,C.wo H,noInjection H F C mem,?_,?_⟩
  · intro c
    rw [F.mem]
    constructor
    · rintro ⟨v,cv⟩
      obtain ⟨a,r,g,_,at',D⟩ := cv.rep
      exact ⟨a,r,at',D.wo H,(classIff H at' D).mpr cv⟩
    · rintro ⟨a,r,at',o,oc⟩
      obtain ⟨v,g,D⟩ := collapse H o
      exact ⟨v,(classIff H at' D).mp oc⟩
  · intro c ch d dh
    obtain ⟨v,vk,fc,cv⟩ := pick c ch
    obtain ⟨u,uk,fd,du⟩ := pick d dh
    rw [(C.corr c ch v vk fc d dh u uk fd).2]
    constructor
    · intro uv
      obtain ⟨a,r,g,hc,_,D⟩ := cv.rep
      obtain ⟨b,s,j,hd,_,B⟩ := du.rep
      obtain ⟨x,xa,gx⟩ := D.onto u uv
      obtain ⟨p,q,cut⟩ := cutExists H a r x
      exact ⟨a,r,b,s,x,p,q,hc,hd,xa,cut.1,cut.2,B.iso (D.cut xa uv gx cut) H⟩
    · rintro ⟨a,r,b,s,x,p,q,hc,hd,xa,hp,hq,iso⟩
      obtain ⟨_,g,D⟩ := cv.unpack hc
      obtain ⟨_,j,B⟩ := du.unpack hd
      obtain ⟨i,iv,gx⟩ := D.total x xa
      exact (B.isoType (D.cut xa iv gx ⟨hp,hq⟩) H iso).symm ▸ iv

theorem openGame : Expected.openGame := fromHartogs hartogs

end PC2D1.FND06.WeakOpen
