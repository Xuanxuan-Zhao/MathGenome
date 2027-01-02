import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.InternalPlays.Meaning
open private satEx satAll satVal satMem satAnd satOr satImp satNot satEq satPair satRestr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
open private cut valSub restrOn restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Enumeration.wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
universe u
namespace PC2D1.FND06.C06_03
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {w t s p x y z n i j k R r f g h : M}
open Recode
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))

theorem realIff (H : modelsZF E) (re : isMaps E w w R) (x : M) :
    E x R ↔ seqOn E w w x := by
  rw [re]
  constructor
  · rintro ⟨gx,b⟩
    refine ⟨gx,?_⟩
    rintro i j ⟨z,hz,kz⟩
    obtain ⟨a,_,c,hc,k⟩ := b z hz
    rwa [((pairEquality E H i j a c z z kz k).mp rfl).2]
  · rintro ⟨gx,b⟩
    refine ⟨gx,?_⟩
    intro z hz
    obtain ⟨a,ha,c,k⟩ := gx.2 z hz
    exact ⟨a,ha,c,b a c ⟨z,hz,k⟩,k⟩

theorem continuum (H : modelsZF E) (wo : wellOrdersSet E R r) :
    ∃ k, isCardOf E R k := by
  obtain ⟨_,wf,irr,tot,tr⟩ := wo
  obtain ⟨b,f,ob,⟨g,_,_,_,ran,j,_⟩,_⟩ := ordinalOrderType E H R r wf irr tot tr
  have size : sameSize E R b := ⟨f,g,ran,j⟩
  obtain ⟨d,hd⟩ := cut H b (sameSize E R) (Core.equipotent (some (0 : Fin 1)) v0)
    (fun _ => R) (fun _ => (sizeRealize E _ (some 0) none).1)
  by_cases ne : ∃ x, E x d
  · obtain ⟨k,hk,m⟩ := ob.2.1 d (fun x hx => ((hd x).mp hx).1) ne
    obtain ⟨lt,e⟩ := (hd k).mp hk
    exact ⟨k,(ordinalSegments E H b k ob).2 lt,e,fun t ht u =>
      m t ((hd t).mpr ⟨ob.1 k lt t ht,u⟩) ht⟩
  · exact ⟨b,ob,size,fun t ht u => ne ⟨t,(hd t).mpr ⟨ht,u⟩⟩⟩

/-- At free positions announce the code of the corresponding prefix of y. -/
def records (E : M → M → Prop) (f p y x : M) :=
  ∀ i b, graphValue E x i b → ¬ E i p → ∃ a, isRestriction E y i a ∧ graphValue E f a b

def recordsF {α : Type} (f p y x : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (↑₂ x) v1 v0).imp
    ((Core.mem v1 (↑₂ p)).not.imp (Core.exist
      (Core.restriction (↑₃ y) v2 v0 ⊓ Core.eval (↑₃ f) v0 v1)))))

theorem recordsReal {α : Type} (ρ : α → M) (f p y x : α) :
    Core.satisfies E (recordsF f p y x) ρ ↔ records E (ρ f) (ρ p) (ρ y) (ρ x) := by
  simp only [recordsF,records,satAll,satImp,satVal,satNot,satMem,satEx,satAnd,satRestr,Option.elim]

theorem recordRun (H : modelsZF E) (hw : leastInductive E w) (F : fullTree E w w t)
    (S : strategy E w w t p s) (en : finiteSeq E w t f) (gy : seqOn E w w y) :
    ∃ x, branch E w w s x ∧ records E f p y x := by
  obtain ⟨d,hd⟩ := cut H s (records E f p y)
    (recordsF (some 0) (some 1) (some 2) none) (![f,p,y] : Fin 3 → M)
    (fun _ => recordsReal _ _ _ _ _)
  have T := S.1.2.1
  obtain ⟨z,hz,h0⟩ := T.1
  have zd := (hd z).mpr ⟨hz,by rintro _ _ ⟨u,hu,_⟩; exact (h0 u hu).elim⟩
  have ord := omegaOrder E H w hw
  have D : treeCode E w w d := by
    refine ⟨⟨z,zd,h0⟩,?_⟩
    intro a ha
    obtain ⟨hs,recA⟩ := (hd a).mp ha
    obtain ⟨n,ga,below,b,hb,ch⟩ := T.2 a hs
    refine ⟨n,ga,?_,?_⟩
    · intro i hi
      obtain ⟨u,hu,ru⟩ := below i hi
      exact ⟨u,(hd u).mpr ⟨hu,fun l c v => recA l c (valSub (subRestr ru) v)⟩,ru⟩
    by_cases own : E n p
    · refine ⟨b,(hd b).mpr ⟨hb,?_⟩,ch⟩
      obtain ⟨m,_,sn,gb,rb⟩ := ch
      intro i c v free
      have hi := ((sn i).mp ((gb.1.1 i).mpr ⟨c,v⟩)).resolve_right (fun e => free (e.symm ▸ own))
      exact recA i c (atRestr rb hi v) free
    obtain ⟨l,rl,_⟩ := existsRestriction E H y n
    have lt := (F l).mpr ⟨n,ga.1,restrictSeq H gy (ord.1 n ga.1) rl⟩
    obtain ⟨c,vc,_⟩ := en.1.1.2 l lt
    obtain ⟨m,hm,sn⟩ := hw.1.2 n ga.1
    obtain ⟨u,⟨app,gu⟩,_⟩ := (((finiteSequences E H w hw w).2 n ga.1).2 a ga.2).2.2
      c (en.2 l c vc) m sn
    have cu : child E w n a u := ⟨m,hm,sn,gu.1,restrOfSub H gu.1 ga.2.1
      (fun q hq => (app q).mpr (.inl hq))⟩
    have us := S.1.2.2.2 a n ⟨hs,ga,own⟩ u ⟨(F u).mpr ⟨m,hm,gu⟩,cu⟩
    refine ⟨u,(hd u).mpr ⟨us,?_⟩,cu⟩
    rintro i j ⟨q,hq,kq⟩ free
    rcases (app q).mp hq with old|new
    · exact recA i j ⟨q,old,kq⟩ free
    · obtain ⟨rfl,rfl⟩ := (pairEquality E H i j n c q q kq new).mp rfl
      exact ⟨l,rl,vc⟩
  obtain ⟨n,gn,_⟩ := D.2 z zd
  obtain ⟨x,bx,_⟩ := RunExtension.runThrough H hw D zd gn
  refine ⟨x,Opening.branchSub (fun u hu => ((hd u).mp hu).1) bx,?_⟩
  intro i b v
  obtain ⟨j,hj,sj⟩ := hw.1.2 i ((bx.1.1.1.1 i).mpr ⟨b,v⟩)
  obtain ⟨u,hu,ru⟩ := bx.2 j hj
  exact ((hd u).mp hu).2 i b (atRestr ru ((sj i).mpr (.inr rfl)) v)

theorem recordUnique (H : modelsZF E) (hw : leastInductive E w)
    (alt : alternates E w p) (inj : ∀ a b c, graphValue E f a c → graphValue E f b c → a = b)
    (gx : seqOn E w w x) (gy : seqOn E w w y) (gz : seqOn E w w z)
    (hy : records E f p y x) (hz : records E f p z x) : y = z := by
  apply graphSame H gy.1 gz.1
  intro i c v
  have hi := (gy.1.1.1 i).mpr ⟨c,v⟩
  obtain ⟨j,hj,sj⟩ := hw.1.2 i hi
  have ij := (sj i).mpr (.inr rfl)
  have later : ∃ k, E k w ∧ E i k ∧ ¬ E k p := by
    by_cases hjp : E j p
    · obtain ⟨k,hk,sk⟩ := hw.1.2 j hj
      exact ⟨k,hk,(sk i).mpr (.inl ij),(alt.2 j k ⟨hj,hk,sk⟩).mp hjp⟩
    exact ⟨j,hj,ij,hjp⟩
  obtain ⟨k,hk,ik,free⟩ := later
  obtain ⟨d,vd,_⟩ := gx.1.1.2 k hk
  obtain ⟨a,ra,va⟩ := hy k d vd free
  obtain ⟨b,rb,vb⟩ := hz k d vd free
  rw [inj a b d va vb] at ra
  exact valSub (subRestr rb) (atRestr ra ik v)

def hit (E : M → M → Prop) (w f p s g y j : M) :=
  ∃ x, graphValue E g j x ∧ branch E w w s x ∧ records E f p y x

def hitF {α : Type} (w f p s g y j : α) : Form α :=
  Core.exist (Core.eval (some g) (some j) v0 ⊓
    (InternalPlays.branch (some w) (some w) (some s) v0 ⊓
      recordsF (some f) (some p) (some y) v0))

theorem hitReal {α : Type} (ρ : α → M) (w f p s g y j : α) :
    Core.satisfies E (hitF w f p s g y j) ρ ↔ hit E (ρ w) (ρ f) (ρ p) (ρ s) (ρ g) (ρ y) (ρ j) := by
  simp only [hitF,hit,satEx,satAnd,satVal,InternalPlays.branchReal,recordsReal,Option.elim]

theorem fresh (H : modelsZF E) (hw : leastInductive E w) (re : isMaps E w w R)
    (card : isCardOf E R k) (hi : E i k) (gg : graphOn E g i)
    (F : fullTree E w w t) (S : strategy E w w t p s) :
    ∃ x, branch E w w s x ∧ ¬ ∃ j, graphValue E g j x := by
  obtain ⟨P,z,C⟩ := History.setupExists H hw
  obtain ⟨f,en,inj⟩ := History.enumerate C F
  have oi := (ordinalSegments E H k i card.1).2 hi
  by_contra bad
  let A := hit E w f p s g
  let B := fun y j => A y j ∧ ∀ l, A y l → ¬ E l j
  have total (y) (hy : E y R) : ∃! j, B y j := by
    obtain ⟨x,bx,recX⟩ := recordRun H hw F S en ((realIff H re y).mp hy)
    have used : ∃ j, graphValue E g j x := Classical.byContradiction fun h => bad ⟨x,bx,h⟩
    obtain ⟨j,vj⟩ := used
    obtain ⟨d,hd⟩ := cut H i (A y)
      (hitF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) none)
      (![w,f,p,s,g,y] : Fin 6 → M) (fun _ => hitReal _ _ _ _ _ _ _ _)
    have inside (l) (hl : A y l) : E l i := by
      obtain ⟨a,v,_⟩ := hl
      exact (gg.1.1 l).mpr ⟨a,v⟩
    have dj := (hd j).mpr ⟨(gg.1.1 j).mpr ⟨x,vj⟩,x,vj,bx,recX⟩
    obtain ⟨a,ha,least⟩ := oi.2.1 d (fun l h => ((hd l).mp h).1) ⟨j,dj⟩
    obtain ⟨ai,aa⟩ := (hd a).mp ha
    have minA (l) (hl : A y l) := least l ((hd l).mpr ⟨inside l hl,hl⟩)
    refine ⟨a,⟨aa,minA⟩,?_⟩
    rintro b ⟨ab,mb⟩
    exact ((oi.2.2.2.1 b (inside b ab) a ai).resolve_right
      (fun h => h.elim (minA b ab) (mb a aa)))
  let q : Form (Option (Option (Fin 5))) :=
    hitF (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) (↑₂ 4) v1 v0 ⊓
      Core.univ ((hitF (↑₃ 0) (↑₃ 1) (↑₃ 2) (↑₃ 3) (↑₃ 4) v2 v0).imp
        (Core.mem v0 v1).not)
  obtain ⟨a,ga,ha⟩ := graphOfFormula H R B q ![w,f,p,s,g] (by
    intro y j
    simp only [instanceRel,q,satAnd,hitReal,satAll,satImp,satNot,satMem,Option.elim]
    rfl) total
  have into : injectsInto E R i := by
    refine ⟨a,ga,?_,?_⟩
    · intro y j v
      obtain ⟨x,vx,_⟩ := ((ha y j).mp v).2.1
      exact (gg.1.1 j).mpr ⟨x,vx⟩
    intro y b j vy vb
    obtain ⟨yr,⟨x,vx,bx,ry⟩,_⟩ := (ha y j).mp vy
    obtain ⟨br,⟨u,vu,_,rb⟩,_⟩ := (ha b j).mp vb
    rw [single gg vu vx] at rb
    exact recordUnique H hw S.1.1 inj bx.1 ((realIff H re y).mp yr) ((realIff H re b).mp br) ry rb
  exact card.2.2 i hi (cantorBernstein E H R i into
    (injectionTrans H (inclusionInjection H (card.1.1 i hi)) (sizeInjections H card.2.1).2))


variable {a b q u v : M}

def listed (E : M → M → Prop) (f a i p s : M) :=
  ∃ z y, kuratowski E p s z ∧ graphValue E f z y ∧ graphValue E a y i

def listedF {α : Type} (f a i p s : α) : Form α :=
  Core.exist (Core.exist (Core.pair (↑₂ p) (↑₂ s) v1 ⊓
    (Core.eval (↑₂ f) v1 v0 ⊓ Core.eval (↑₂ a) v0 (↑₂ i))))

theorem listedReal {α : Type} (ρ : α → M) (f a i p s : α) :
    Core.satisfies E (listedF f a i p s) ρ ↔ listed E (ρ f) (ρ a) (ρ i) (ρ p) (ρ s) := by
  simp only [listedF,listed,satEx,satAnd,satPair,satVal,Option.elim]

theorem listedUnique (H : modelsZF E) (hf : oneOne E f) (ha : oneOne E a)
    (l : listed E f a i p s) (m : listed E f a i q u) : p = q ∧ s = u := by
  obtain ⟨z,y,kz,vz,vy⟩ := l
  obtain ⟨b,c,kb,vb,vc⟩ := m
  rw [ha y c i ⟨vy,vc⟩] at vz
  exact (pairEquality E H p s q u z b kz kb).mp (hf z b c ⟨vz,vb⟩)

def available (E : M → M → Prop) (R w f a i g x : M) :=
  E x R ∧ (¬ ∃ j, graphValue E g j x) ∧
    ∃ p s, listed E f a i p s ∧ branch E w w s x

def availableF {α : Type} (R w f a i g x : α) : Form α :=
  Core.mem x R ⊓ ((Core.exist (Core.eval (some g) v0 (some x))).not ⊓
    Core.exist (Core.exist (listedF (↑₂ f) (↑₂ a) (↑₂ i) v1 v0 ⊓
      InternalPlays.branch (↑₂ w) (↑₂ w) v0 (↑₂ x))))

theorem availableReal {α : Type} (ρ : α → M) (R w f a i g x : α) :
    Core.satisfies E (availableF R w f a i g x) ρ ↔
      available E (ρ R) (ρ w) (ρ f) (ρ a) (ρ i) (ρ g) (ρ x) := by
  simp only [availableF,available,satMem,satAnd,satNot,satEx,satVal,listedReal,
    InternalPlays.branchReal,Option.elim]

/-- Skip gaps in the list, returning R as a dummy value. -/
def pick (E : M → M → Prop) (R r w f a i g x : M) :=
  (available E R w f a i g x ∧ ∀ y, available E R w f a i g y → ¬ graphValue E r y x) ∨
  ((¬ ∃ y, available E R w f a i g y) ∧ x = R)

def rule : Recursion.Rule 5 :=
  let here := availableF (↑₃ 0) (↑₃ 2) (↑₃ 3) (↑₃ 4) v2 v1 v0
  let other := availableF (↑₄ 0) (↑₄ 2) (↑₄ 3) (↑₄ 4) (some v2) v2 v0
  (here ⊓ Core.univ (other.imp (Core.eval (↑₄ 1) v0 v1).not)) ⊔
    ((Core.exist other).not ⊓ Core.eq v0 (↑₃ 0))

theorem ruleReal (R r w f a i g x : M) :
    Recursion.ruleValue E rule ![R,r,w,f,a] i g x ↔ pick E R r w f a i g x := by
  simp only [rule,Recursion.ruleValue,pick,satOr,satAnd,availableReal,satAll,satImp,
    satNot,satVal,satEx,satEq,Option.elim]
  rfl

theorem pickUnique (H : modelsZF E) (wo : wellOrdersSet E R r) (w f a i g : M) :
    ∃! x, pick E R r w f a i g x := by
  by_cases ne : ∃ x, available E R w f a i g x
  · obtain ⟨d,hd⟩ := cut H R (available E R w f a i g)
      (availableF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) none)
      (![R,w,f,a,i,g] : Fin 6 → M) (fun _ => availableReal _ _ _ _ _ _ _ _)
    have mem (x) (hx : available E R w f a i g x) := (hd x).mpr ⟨hx.1,hx⟩
    obtain ⟨y,hy⟩ := ne
    obtain ⟨x,hx,m⟩ := wo.2.1 d (fun z hz => ((hd z).mp hz).1) ⟨y,mem y hy⟩
    have ax := ((hd x).mp hx).2
    refine ⟨x,.inl ⟨ax,fun z hz => m z (mem z hz)⟩,?_⟩
    rintro z (⟨az,mz⟩|⟨no,_⟩)
    · exact (wo.2.2.2.1 z az.1 x ax.1).resolve_right
        (fun h => h.elim (m z (mem z az)) (mz x ax))
    exact (no ⟨y,hy⟩).elim
  refine ⟨R,.inr ⟨ne,rfl⟩,?_⟩
  rintro z (⟨az,_⟩|⟨_,e⟩)
  · exact (ne ⟨z,az⟩).elim
  exact e

theorem reserve (H : modelsZF E) (hw : leastInductive E w) (re : isMaps E w w R)
    (wo : wellOrdersSet E R r) (card : isCardOf E R k) (F : fullTree E w w t)
    (hf : oneOne E f) (ha : oneOne E a) :
    ∃ b, graphOn E b k ∧ ∀ i, E i k → ∀ p s, listed E f a i p s →
      strategy E w w t p s → ∃ x, graphValue E b i x ∧ branch E w w s x ∧
        ∀ j, E j i → ¬ graphValue E b j x := by
  have total : OrdinalRec.total E rule ![R,r,w,f,a] := by
    intro i _ g _
    simp only [ExistsUnique,ruleReal]
    exact pickUnique H wo w f a i g
  obtain ⟨_,recThm⟩ := transfiniteRecursion.{u} rule
  obtain ⟨b,hb,_⟩ := (recThm E H _ total).2.1 k card.1
  refine ⟨b,hb.1,?_⟩
  intro i hi p s ls S
  obtain ⟨g,rg,x,vx,step⟩ := hb.2 i hi
  obtain ⟨y,byS,free⟩ := fresh H hw re card hi (restrOn H hb.1 (card.1.1 i hi) rg) F S
  have ay : available E R w f a i g y := ⟨(realIff H re y).mpr byS.1,free,p,s,ls,byS⟩
  have sel := (ruleReal _ _ _ _ _ _ _ _).mp step
  obtain ⟨_,new,q,u,lu,bx⟩ := (sel.resolve_right (fun h => h.1 ⟨y,ay⟩)).1
  rw [(listedUnique H hf ha lu ls).2] at bx
  exact ⟨x,vx,bx,fun j hj v => new ⟨j,atRestr rg hj v⟩⟩


theorem codesIn (H : modelsZF E) (hw : leastInductive E w) : codingLaw E w := by
  have h := (SetProof.consequence.{u} Core.ZF
    (InternalPlays.closeLaw (InternalPlays.codingLaw none))).mp InternalPlays.coding M E H
  exact (InternalPlays.codingLawReal E (fun i : Option Empty => i.elim w default) none).mp
    ((satImp _ _ _ _).mp ((satAll _ _ _).mp h w)
      ((InternalPlays.naturalsReal _ _ _).mpr hw))

/-- Separate the runs assigned to second-player strategies. -/
theorem payoff (H : modelsZF E) (R w t f a b : M) :
    ∃ d, ∀ x, E x d ↔ E x R ∧ ∃ i p s, graphValue E b i x ∧ listed E f a i p s ∧
      strategy E w w t p s ∧ ¬ starts E p := by
  let form : Form (Option (Fin 5)) :=
    Core.exist (Core.exist (Core.exist
      (Core.eval (↑₄ 4) v2 (some v2) ⊓
        (listedF (↑₄ 2) (↑₄ 3) v2 v1 v0 ⊓
          (InternalPlays.strategy (↑₄ 0) (↑₄ 0) (↑₄ 1) v1 v0 ⊓
            (InternalPlays.starts v1).not)))))
  apply cut H R _ form ![w,t,f,a,b]
  intro x
  simp only [form,satEx,satAnd,satVal,listedReal,InternalPlays.strategyReal,
    satNot,InternalPlays.startsReal,Option.elim]
  rfl

theorem defeat : Expected.defeat.{u} := by
  intro M _ E H w hw R re r wo
  obtain ⟨t,h,f,F,allS,gf,hf,into⟩ := codesIn H hw
  obtain ⟨k,card⟩ := continuum H wo
  obtain ⟨a,ga,ran,inj⟩ := card.2.1
  have ha : oneOne E a := fun x y z v => inj x y z v.1 v.2
  obtain ⟨b,gb,res⟩ := reserve H hw re wo card F hf ha
  obtain ⟨d,hd⟩ := payoff H R w t f a b
  refine ⟨t,d,F,⟨hw,Fault.fullValid H hw F,fun x hx =>
    Fault.fullBranch H hw F ((realIff H re x).mp ((hd x).mp hx).1)⟩,?_⟩
  rintro ⟨p,s,S,win⟩
  obtain ⟨z,kz,_⟩ := pairExists E H p s
  obtain ⟨y,vy,_⟩ := gf.1.2 z ((allS z).mpr ⟨p,s,S,kz⟩)
  obtain ⟨i,vi,_⟩ := ga.1.2 y ((realIff H re y).mpr (into z y vy))
  have hi := (ran i).mpr ⟨y,vi⟩
  have ls : listed E f a i p s := ⟨z,y,kz,vy,vi⟩
  obtain ⟨x,vx,bx,new⟩ := res i hi p s ls S
  have test := win x bx
  by_cases first : starts E p
  · obtain ⟨_,j,q,u,vj,lu,U,second⟩ := (hd x).mp (test.mpr first)
    have hj := (gb.1.1 j).mpr ⟨x,vj⟩
    rcases card.1.2.2.2.1 i hi j hj with eq|ij|ji
    · subst j
      exact second ((listedUnique H hf ha ls lu).1 ▸ first)
    · obtain ⟨l,vl,_,freshJ⟩ := res j hj q u lu U
      rw [single gb vl vj] at freshJ
      exact freshJ i ij vx
    · exact new j ji vj
  exact first (test.mp ((hd x).mpr ⟨(realIff H re x).mpr bx.1,i,p,s,vx,ls,S,first⟩))

theorem incompatible : Expected.incompatible.{u} := by
  intro M _ E H w hw ad ac
  obtain ⟨R,re,_⟩ := existsMaps E H w w
  obtain ⟨r,wo⟩ := Enumeration.wellIff.mp (choiceWellOrdering E H ac) R
  obtain ⟨t,b,F,G,no⟩ := defeat E H w hw R re r wo
  exact no (ad t b F G)

end PC2D1.FND06.C06_03
