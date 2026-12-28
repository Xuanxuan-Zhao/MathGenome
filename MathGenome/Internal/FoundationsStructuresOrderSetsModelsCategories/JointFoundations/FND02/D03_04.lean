import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D01_01
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccSuccessor
open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.FiniteSupport
open Core Core.Forcing Core.Names Core.Iterations Core.Successor
open NameProof Iterations Iterations.Verification Iterations.Construction
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realRestr indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private Delta.cover Delta.small Delta.ri Delta.injF from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D01_01
open private stageF stageReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations

theorem localTests : Specs.JointFoundations.FND02.FiniteSupport.local_type.{u} :=
  Iterations.localTests

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
variable {a Q S T F i j k P R B U V D p q o X Y f n : A} {C : Atomic.Codes}
local notation "v0" => none
local notation "v1" => (some none)
local notation "v2" => (some (some none))
local notation "v3" => (some (some (some none)))
local notation "v4" => (some (some (some (some none))))
local notation "v5" => (some (some (some (some (some none)))))
local notation "up2" x:max => (some (some x))
local notation "up3" x:max => (some (some (some x)))
local notation "up4" x:max => (some (some (some (some x))))
local notation "up5" x:max => (some (some (some (some (some x)))))
local notation "up6" x:max => (some (some (some (some (some (some x))))))

private theorem count (H : modelsZF E) (ho : Omega.leastInductive E o) :
    atMostCountable E X ↔ injectsInto E X o := by
  refine ⟨?_,fun h => ⟨o,ho,h⟩⟩
  rintro ⟨b,hb,h⟩
  have e : b = o := extSet H fun x => ⟨hb.2 o ho.1 x,ho.2 b hb.1 x⟩
  exact e ▸ h

-- An indexed family whose distinct indices give incompatible conditions.
private theorem indexed (H : modelsZF E) (ho : Omega.leastInductive E o)
    (pre : isPreorder E P R) (cc : ccc E P R) (hf : graphOn E f X)
    (into : ∀ x y, graphValue E f x y → E y P)
    (bad : ∀ x y b c, graphValue E f x b → graphValue E f y c →
      compatible E P R b c → x = y) : injectsInto E X o := by
  obtain ⟨Y,hY,_⟩ := existsRange E H f
  refine injectionTrans H ⟨f,hf,fun x y h => (hY y).mpr ⟨x,h⟩,?_⟩
    ((count H ho).mp (cc Y ⟨?_,?_⟩))
  · intro x y b l m
    have hb := into x b l
    have r := pre.2.2.1 b hb
    exact bad x y b b l m ⟨b,hb,r,r⟩
  · intro b hb
    obtain ⟨x,l⟩ := (hY b).mp hb
    exact into x b l
  intro b c hb hc ne h
  obtain ⟨x,l⟩ := (hY b).mp hb
  obtain ⟨y,m⟩ := (hY c).mp hc
  obtain rfl := bad x y b c l m h
  exact ne ((hf.1.2 x ((hf.1.1 x).mpr ⟨b,l⟩)).unique l m)

private def compF (P R p q : α) : Form α :=
  exist (Core.mem v0 (some P) ⊓ (Core.eval (some R) v0 (some p) ⊓ Core.eval (some R) v0 (some q)))

private theorem compReal (P R p q : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (compF P R p q) s ↔
      compatible E (s P) (s R) (s p) (s q) := by
  let _ := interpret E
  simp only [compF,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
  rfl

private def antiCode (P R X : α) : Form α :=
  Core.subset X P ⊓ Core.ball X (Core.ball (some X)
    ((Core.eq v1 v0).not.imp (compF (up2 P) (up2 R) v1 v0).not))

private theorem antiReal (P R X : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (antiCode P R X) s ↔
      antichain E (s P) (s R) (s X) := by
  let _ := interpret E
  simp only [antiCode,Core.subset,Core.ball,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,memReal,eqReal,compReal,Option.elim]
  refine and_congr Iff.rfl ⟨fun h x y hx hy => h x hx y hy,fun h x hx y hy => h x y hx hy⟩

private def ccCode (P R o : α) : Form α :=
  univ ((antiCode (some P) (some R) v0).imp (Delta.injF v0 (some o)))

private theorem ccReal (H : modelsZF E) (P R o : α) (s : α → A)
    (ho : Omega.leastInductive E (s o)) :
    @Formula.Realize L A (interpret E) α (ccCode P R o) s ↔ ccc E (s P) (s R) := by
  let _ := interpret E
  simp only [ccCode,univClause,Formula.realize_imp,antiReal,Delta.ri,Option.elim,
    ccc,count H ho]

private theorem finiteSize (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (ho : Omega.leastInductive E o) (hn : E n o) (h : injectsInto E X n) :
    ∃ m, E m o ∧ sameSize E X m := by
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists E H ac X
  have tr := omegaOrder E H o ho
  have on' := ordOfTransitiveMembers H (tr.2 n hn).1
    (fun x hx => (tr.2 x (tr.1 n hn x hx)).1)
  refine ⟨m,?_,cm.2.1⟩
  rcases (ordinalComparison E H m n cm.1 on').1 with u|u|u
  · exact tr.1 n hn m u
  · exact u.symm ▸ hn
  exact (cm.2.2 n u (cantorBernstein E H X n h
    (injectionTrans H (inclusionInjection H (cm.1.1 n u)) (sizeInjections H cm.2.1).2))).elim

private def NoLast (E : A → A → Prop) (j : A) :=
  ∀ k, E k j → ∃ l, E l j ∧ E k l

omit [Nonempty A] in
private theorem upper (oj : isOrdSet E j) (hi : E i j) (hk : E k j) :
    ∃ l, E l j ∧ (E i l ∨ i = l) ∧ setIncl E k l := by
  rcases oj.2.2.2.1 i hi k hk with e|e|e
  · exact ⟨k,hk,.inr e,fun _ h => h⟩
  · exact ⟨k,hk,.inl e,fun _ h => h⟩
  exact ⟨i,hi,.inr rfl,(ordMember oj hi).1 k e⟩

-- Internal induction matters here since the model need not be omega-standard.
private theorem bound (H : modelsZF E) (oj : isOrdSet E j) (nl : NoLast E j)
    (hi : E i j) (ho : Omega.leastInductive E o) (hn : E n o)
    (h : injectsInto E X n) (sub : setIncl E X j) :
    ∃ l, E l j ∧ (E i l ∨ i = l) ∧ setIncl E X l := by
  obtain ⟨g,hg,into,inj⟩ := h
  let D := fun m => ∃ b, E b j ∧ ∀ x y, graphValue E g x y → E y m → E x b
  have ind : ∀ m, E m o → D m := by
    refine indBy H ho D (k := 2)
      (exist (Core.mem v0 (up2 0) ⊓ univ (univ ((Core.eval (up4 1) v1 v0).imp
        ((Core.mem v0 v3).imp (Core.mem v1 v2)))))) ![j,g] ?_ ?_ ?_
    · intro m
      let _ := interpret E
      simp only [Core.satisfies,existClause,univClause,Formula.realize_inf,
        Formula.realize_imp,memReal,realEval,Option.elim]
      rfl
    · exact fun _ z => ⟨i,hi,fun _ y _ e => (z y e).elim⟩
    rintro m r _ next ⟨b,hb,h⟩
    by_cases ex : ∃ x, graphValue E g x m
    · obtain ⟨x,hx⟩ := ex
      obtain ⟨c,hc,xc⟩ := nl x (sub x ((hg.1.1 x).mpr ⟨m,hx⟩))
      obtain ⟨l,hl,cl,bl⟩ := upper oj hc hb
      refine ⟨l,hl,?_⟩
      intro z y hz hy
      rcases (next y).mp hy with e|rfl
      · exact bl _ (h z y hz e)
      rw [inj z x _ hz hx]
      rcases cl with e|rfl
      · exact (ordMember oj hl).1 _ e x xc
      exact xc
    refine ⟨b,hb,?_⟩
    intro x y hx hy
    rcases (next y).mp hy with e|rfl
    · exact h x y hx e
    exact (ex ⟨x,hx⟩).elim
  obtain ⟨b,hb,h⟩ := ind n hn
  obtain ⟨l,hl,il,bl⟩ := upper oj hi hb
  refine ⟨l,hl,il,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := (hg.1.1 x).mp hx
  exact bl _ (h x y hy (into x y hy))

omit [Nonempty A] in
private theorem last (oj : isOrdSet E j) (nl : ¬ NoLast E j) :
    ∃ k, E k j ∧ Omega.nextSet E k j := by
  unfold NoLast at nl
  push Not at nl
  obtain ⟨k,hk,h⟩ := nl
  refine ⟨k,hk,fun x => ⟨?_,?_⟩⟩
  · intro hx
    rcases oj.2.2.2.1 x hx k hk with e|e|e
    · exact .inr e
    · exact .inl e
    exact (h x hx e).elim
  rintro (e|rfl)
  · exact oj.1 k hk x e
  exact hk
set_option maxHeartbeats 1000000

variable (d : Context E C false a Q S T F)
include d

private theorem liftCompatible (si : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j) (hp : E p U) (hq : E q U)
    (rp : isRestriction E p i X) (rq : isRestriction E q i Y)
    (c : compatible E P R X Y)
    (quiet : ∀ k, E k j → ¬ E k i → ¬ Support.off E T q k) :
    compatible E U V p q := by
  obtain ⟨v,hv,l,m⟩ := c
  obtain ⟨b,hb,bp,r,_⟩ := d.amalgamate si sj (.inl ij) hp hv rp l
  refine ⟨b,hb,bp,(d.adjunction si sj (.inl ij) hb hq r ⟨rq,?_⟩).mp m⟩
  intro k kj ki x
  have sub (y) (hy : graphValue E q k y) : graphValue E T k y := by
    by_contra e
    exact quiet k kj ki ⟨y,hy,e⟩
  refine ⟨sub x,?_⟩
  intro h
  obtain ⟨y,hy⟩ := ((d.fn sj hq).1.1 k).mp kj
  exact (d.data.2.2.1.2 k (d.incl sj k kj)).unique (sub y hy) h ▸ hy


private def Together (E : A → A → Prop) (F p q k : A) :=
  ∃ P R B x y, stage E F k P R B ∧ isRestriction E p k x ∧
    isRestriction E q k y ∧ compatible E P R x y

private theorem fromTogether (sj : stage E F j U V D) (hp : E p U) (hq : E q U)
    (h : Together E F p q j) : compatible E U V p q := by
  obtain ⟨_,_,_,x,y,s,r,t,c⟩ := h
  obtain ⟨rfl,rfl,_⟩ := stageUnique d.H d.sys sj s
  have e : x = p := (existsRestriction E d.H p j).unique r
    (fun z => ⟨fun hz => ⟨hz,(d.fn sj hp).2 z hz⟩,And.left⟩)
  have g : y = q := (existsRestriction E d.H q j).unique t
    (fun z => ⟨fun hz => ⟨hz,(d.fn sj hq).2 z hz⟩,And.left⟩)
  subst x y
  exact c

private theorem togetherStep (sj : stage E F j U V D) (hp : E p U) (hq : E q U)
    (dis : ∀ k, E k j → ¬ E k i → Support.off E T p k → ¬ Support.off E T q k)
    {L M N : A} (sk : stage E F k L M N) (kj : E k j ∨ k = j) (ik : E i k)
    (ih : ∀ l, E l k → E i l ∨ i = l → Together E F p q l) :
    Together E F p q k := by
  obtain ⟨x,rx,_⟩ := existsRestriction E d.H p k
  obtain ⟨y,ry,_⟩ := existsRestriction E d.H q k
  have hx := stageRestrict d.H d.sys sk sj kj hp rx
  have hy := stageRestrict d.H d.sys sk sj kj hq ry
  refine ⟨L,M,N,x,y,sk,rx,ry,?_⟩
  suffices ∃ l, E l k ∧ (E i l ∨ i = l) ∧
      ((∀ u, E u k → ¬ E u l → ¬ Support.off E T y u) ∨
       (∀ u, E u k → ¬ E u l → ¬ Support.off E T x u)) by
    obtain ⟨l,lk,il,h⟩ := this
    obtain ⟨P',R',B',b,c,sl,r,t,co⟩ := ih l lk il
    have r' := nested d.H ((d.ordinal sk).1 l lk) rx r
    have t' := nested d.H ((d.ordinal sk).1 l lk) ry t
    rcases h with h|h
    · exact liftCompatible d sl sk lk hx hy r' t' co h
    obtain ⟨v,hv,vb,vc⟩ := co
    obtain ⟨z,hz,zy,zx⟩ := liftCompatible d sl sk lk hy hx t' r' ⟨v,hv,vc,vb⟩ h
    exact ⟨z,hz,zx,zy⟩
  by_cases nl : NoLast E k
  · obtain ⟨Z,w,m,g,hZ,hw,hm,hg⟩ := ((d.sys.carrier _ _ _ _ sk y).mp hy).2.1
    have sub : setIncl E Z k := by
      intro u hu
      obtain ⟨b,hb,_⟩ := (hZ u).mp hu
      exact ((d.fn sk hy).1.1 u).mpr ⟨b,hb⟩
    obtain ⟨l,lk,il,b⟩ := bound d.H (d.ordinal sk) nl ik hw (n := m) hm ⟨g,hg⟩ sub
    exact ⟨l,lk,il,.inl fun u _ nu h => nu (b u ((hZ u).mpr h))⟩
  obtain ⟨l,lk,n⟩ := last (d.ordinal sk) nl
  refine ⟨l,lk,(n i).mp ik,?_⟩
  by_cases e : Support.off E T x l
  · left
    intro u uk nu
    obtain rfl := ((n u).mp uk).resolve_left nu
    have uj := ((ordinalComparison E d.H k j (d.ordinal sk) (d.ordinal sj)).2.2.2.1.mpr kj) u uk
    have ni : ¬ E u i := by
      rcases (n i).mp ik with h|h
      · exact ((ordinalComparison E d.H i u (ordMember (d.ordinal sk) ik)
          (ordMember (d.ordinal sk) uk)).2.1 h).2
      subst i
      exact (d.ordinal sk).2.2.1 u uk
    obtain ⟨b,hb,t⟩ := e
    rintro ⟨c,hc,s⟩
    exact dis u uj ni ⟨b,((subValue d.H rx).mp hb).2,t⟩ ⟨c,((subValue d.H ry).mp hc).2,s⟩
  right
  intro u uk nu
  exact ((n u).mp uk).resolve_left nu ▸ e

private theorem compatibleTails (sj : stage E F j U V D) (hp : E p U) (hq : E q U)
    (ij : E i j) (base : Together E F p q i)
    (dis : ∀ k, E k j → ¬ E k i → Support.off E T p k → ¬ Support.off E T q k) :
    compatible E U V p q := by
  apply fromTogether d sj hp hq
  apply togetherStep d sj hp hq dis sj (.inr rfl) ij
  obtain ⟨bad,h⟩ := cut d.H j (fun k => E i k ∧ ¬ Together E F p q k) (k := 4)
    (Core.mem (some 0) v0 ⊓ (exist (exist (exist (exist (exist
      (stageF (up6 1) v5 v4 v3 v2 ⊓ (Core.restriction (up6 2) v5 v1 ⊓
        (Core.restriction (up6 3) v5 v0 ⊓ compF v4 v3 v1 v0)))))))).not)
    ![i,F,p,q] (by
      intro k
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_not,existClause,Formula.realize_inf,
        stageReal,realRestr,memReal,compReal,Option.elim]
      rfl)
  intro l hl il
  rcases il with il|rfl
  · by_contra e
    obtain ⟨k,hk,minimal⟩ := (d.ordinal sj).2.1 bad (fun x hx => ((h x).mp hx).1)
      ⟨l,(h l).mpr ⟨hl,il,e⟩⟩
    obtain ⟨kj,ik,n⟩ := (h k).mp hk
    obtain ⟨L,M,N,sk⟩ := d.sys.full k (.inl (d.incl sj k kj))
    apply n (togetherStep d sj hp hq dis sk (.inl kj) ik ?_)
    intro u uk iu
    rcases iu with iu|rfl
    · by_contra t
      exact minimal u ((h u).mpr ⟨(d.ordinal sj).1 k kj u uk,iu,t⟩) uk
    exact base
  exact base

private theorem countSeparated (sj : stage E F j U V D) (ho : Omega.leastInductive E o)
    (anti : antichain E U V X) (sub : setIncl E Y X)
    (si : stage E F i P R B) (ij : E i j) (cc : ccc E P R)
    (sep : ∀ p q, E p Y → E q Y → p ≠ q → ∀ k, E k j → ¬ E k i →
      Support.off E T p k → ¬ Support.off E T q k) : injectsInto E Y o := by
  obtain ⟨f,⟨hf,h⟩,_⟩ := exactGraph E d.H (n := 1)
    (Core.restriction v1 (up2 0) v0) ![i] Y (by
      intro x _
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,realRestr,Option.elim]
      exact existsRestriction E d.H x i)
  have law (p x) (l : graphValue E f p x) : E p Y ∧ isRestriction E p i x := by
    have m := (h p x).mp l
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,realRestr,Option.elim] at m
    exact m
  have into (p) (hp : E p Y) := anti.1 p (sub p hp)
  apply indexed d.H ho (d.good si).1 cc hf
  · intro p x l
    exact stageRestrict d.H d.sys si sj (.inl ij) (into p (law p x l).1) (law p x l).2
  intro p q x y l m c
  obtain ⟨hp,r⟩ := law p x l
  obtain ⟨hq,t⟩ := law q y m
  by_contra ne
  exact anti.2 p q (sub p hp) (sub q hq) ne
    (compatibleTails d sj (into p hp) (into q hq) ij ⟨P,R,B,x,y,si,r,t,c⟩ (sep p q hp hq ne))

private def Prior (E : A → A → Prop) (F j : A) :=
  ∀ i, E i j → ∀ P R B, stage E F i P R B → ccc E P R

private theorem limitStage (sj : stage E F j U V D) (ho : Omega.leastInductive E o)
    (hi : E i j) (nl : NoLast E j) (ih : Prior E F j) : ccc E U V := by
  intro X anti
  apply (count d.H ho).mpr
  let supp := fun p Z => ∀ k, E k Z ↔ Support.off E T p k
  have total (p) (hp : E p X) : ∃! Z, supp p Z := by
    obtain ⟨Z,hZ⟩ := Support.supportSet d.H (d.fn sj (anti.1 p hp)) T
    exact ⟨Z,hZ,fun Y hY => extSet d.H fun k => (hY k).trans (hZ k).symm⟩
  let φ : Form (Option (Option (Fin 1))) :=
    univ ((Core.mem v0 v1).iff (exist (Core.eval v3 v1 v0 ⊓ (Core.eval (up4 0) v1 v0).not)))
  have spec (p Z) : instanceRel E φ ![T] p Z ↔ supp p Z := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,univClause,Formula.realize_iff,
      existClause,Formula.realize_inf,Formula.realize_not,memReal,realEval,Option.elim]
    rfl
  obtain ⟨f,⟨hf,law⟩,_⟩ := exactGraph E d.H φ ![T] X (by simp only [spec]; exact total)
  simp only [spec] at law
  obtain ⟨W,hW,_⟩ := existsRange E d.H f
  have fin (Z) (hz : E Z W) : ∃ n, E n o ∧ sameSize E Z n := by
    obtain ⟨p,hp⟩ := (hW Z).mp hz
    obtain ⟨px,s⟩ := (law p Z).mp hp
    obtain ⟨Y,w,n,g,hY,hw,hn,hg⟩ := ((d.sys.carrier _ _ _ _ sj p).mp (anti.1 p px)).2.1
    have e := (total p px).unique s (y₂ := Y) hY
    subst Y
    exact finiteSize d.H d.ac ho (n := n) (hw.2 o ho.1 n hn) ⟨g,hg⟩
  have inside (Z) (hz : E Z W) : setIncl E Z j := by
    obtain ⟨p,hp⟩ := (hW Z).mp hz
    obtain ⟨px,s⟩ := (law p Z).mp hp
    intro k hk
    obtain ⟨x,hx,_⟩ := (s k).mp hk
    exact ((d.fn sj (anti.1 p px)).1.1 k).mpr ⟨x,hx⟩
  have bounded (Y r : A) (sub : setIncl E Y X) (rj : setIncl E r j)
      (fr : ∃ n, E n o ∧ sameSize E r n)
      (inter : ∀ p q, E p Y → E q Y → p ≠ q → ∀ k,
        Support.off E T p k → Support.off E T q k → E k r) : injectsInto E Y o := by
    obtain ⟨m,hm,em⟩ := fr
    obtain ⟨l,lj,_,rl⟩ := bound d.H (d.ordinal sj) nl hi ho hm (sizeInjections d.H em).1 rj
    obtain ⟨L,M,N,sl⟩ := d.sys.full l (.inl (d.incl sj l lj))
    exact countSeparated d sj ho anti sub sl lj (ih l lj L M N sl)
      fun p q hp hq ne k _ nk h g => nk (rl k (inter p q hp hq ne k h g))
  by_cases small : injectsInto E W o
  · let fiber := fun Z Y => ∀ p, E p Y ↔ E p X ∧ graphValue E f p Z
    have fn (Z) : ∃! Y, fiber Z Y := by
      obtain ⟨Y,hY⟩ := cut d.H X (fun p => graphValue E f p Z)
        (Core.eval (some (0 : Fin 2)) v0 (some 1)) ![f,Z] (by
          intro p
          let _ := interpret E
          simp only [Core.satisfies,realEval,Option.elim]
          rfl)
      exact ⟨Y,hY,fun U hU => extSet d.H fun p => (hU p).trans (hY p).symm⟩
    refine Delta.cover d.H d.ac ho small fiber (k := 2)
      (univ ((Core.mem v0 v1).iff (Core.mem v0 (up3 0) ⊓ Core.eval (up3 1) v0 v2)))
      ![X,f] ?_ (fun Z _ => fn Z) ?_ ?_
    · intro Z Y
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,
        Formula.realize_inf,memReal,realEval,Option.elim]
      rfl
    · intro Z Y hz e
      exact bounded Y Z (fun p h => ((e p).mp h).1) (inside Z hz) (fin Z hz)
        fun p _ hp _ _ k h _ => (((law p Z).mp ((e p).mp hp).2).2 k).mpr h
    intro p hp
    obtain ⟨Z,hz⟩ := (hf.1.1 p).mp hp
    exact ⟨Z,(hW Z).mpr ⟨p,hz⟩,fun Y e => (e p).mpr ⟨hp,hz⟩⟩
  obtain ⟨Z,r,sub,unc,fr,root⟩ := uncountableDeltaSystem E d.H d.ac o ho W small fin
  obtain ⟨g,hg,sel⟩ := Arithmetic.uniform d.H d.ac Z X (fun z p => graphValue E f p z)
    (Core.eval (up2 (0 : Fin 1)) v0 v1) ![f] (by
      intro z p
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,realEval,Option.elim]
      rfl) (by
        intro z hz
        obtain ⟨p,hp⟩ := (hW z).mp (sub z hz)
        exact ⟨p,((law p z).mp hp).1,hp⟩)
  obtain ⟨Y,hY,_⟩ := existsRange E d.H g
  have into (p) (hp : E p Y) : E p X := by
    obtain ⟨z,hz⟩ := (hY p).mp hp
    exact (sel z p hz).1
  have rj : setIncl E r j := by
    by_contra e
    apply unc
    apply Delta.small d.H ho
    intro z w hz hw
    by_contra ne
    exact e fun k hk => inside z (sub z hz) k (((root z w hz hw ne k).mp hk).1)
  exfalso
  apply unc
  refine injectionTrans d.H ⟨g,hg,fun z p h => (hY p).mpr ⟨z,h⟩,?_⟩
    (bounded Y r into rj fr ?_)
  · intro z w p h l
    exact (hf.1.2 p (sel z p h).1).unique (sel z p h).2 (sel w p l).2
  intro p q hp hq ne k m n
  obtain ⟨z,hz⟩ := (hY p).mp hp
  obtain ⟨w,hw⟩ := (hY q).mp hq
  have a' := (hg.1.1 z).mpr ⟨p,hz⟩
  have b' := (hg.1.1 w).mpr ⟨q,hw⟩
  have zw : z ≠ w := by
    rintro rfl
    exact ne ((hg.1.2 z a').unique hz hw)
  exact (root z w a' b' zw k).mpr
    ⟨(((law p z).mp (sel z p hz).2).2 k).mpr m,(((law q w).mp (sel w q hw).2).2 k).mpr n⟩

private theorem successorStage
    {N : Names.Codes} (law : laws E N) (ho : Omega.leastInductive E o)
    (forced : ∀ i P R B q s, E i a → stage E F i P R B → graphValue E Q i q → graphValue E S i s →
      ∃ t cw, greatest E P R t ∧ check E N t o cw ∧ forcedCcc E C P R q s cw)
    (sj : stage E F j U V D) (ij : E i j) (next : Omega.nextSet E i j)
    (ih : Prior E F j) : ccc E U V := by
  obtain ⟨P,R,B,q,s,t,si,hq,hs,_,_,fac,_⟩ := d.get sj (d.earlier sj) ij
  obtain ⟨b,cw,top,ch,force⟩ := forced i P R B q s (d.incl sj i ij) si hq hs
  obtain ⟨I,J,it,iso⟩ := d.step si sj next hq hs
  dsimp only at iso
  obtain ⟨forward,backward,order⟩ := iso
  have pre := (d.good si).1
  have cc := JointFoundations.FND02.Successor.ground.{w} E d.H d.ac C N P R b q s t B I J o cw pre top
    (d.valid P R pre) law ho ch fac it (ih i ij P R B si) force
  intro X anti
  apply (count d.H ho).mpr
  let link := fun y z => ∃ p x, kuratowski E p x z ∧ Omega.appended E p i x y
  obtain ⟨g,hg,h⟩ := Arithmetic.uniform d.H d.ac X I link (n := 1)
    (exist (exist (Core.pair v1 v0 v2 ⊓ univ ((Core.mem v0 v4).iff
      (Core.mem v0 v2 ⊔ Core.pair (up5 0) v1 v0))))) ![i] (by
        intro y z
        let _ := interpret E
        simp only [instanceRel,Core.satisfies,existClause,univClause,Formula.realize_inf,
          Formula.realize_iff,Formula.realize_sup,memReal,pairReal,Option.elim]
        rfl) (fun y hy => (backward y (anti.1 y hy)).exists)
  refine indexed d.H ho it.pre cc hg (fun y z l => (h y z l).1) ?_
  rintro x y u v xu yv ⟨r,hr,ru,rv⟩
  have hx := (hg.1.1 x).mpr ⟨u,xu⟩
  have hy := (hg.1.1 y).mpr ⟨v,yv⟩
  obtain ⟨z,⟨hz,l⟩,_⟩ := forward r hr
  obtain ⟨hu,m⟩ := h x u xu
  obtain ⟨hv,n⟩ := h y v yv
  by_contra ne
  exact anti.2 x y hx hy ne ⟨z,hz,
    (order r z u x hr hz hu (anti.1 x hx) l m).mp ru,
    (order r z v y hr hz hv (anti.1 y hy) l n).mp rv⟩

omit d in
theorem preservation :
    Specs.JointFoundations.FND02.FiniteSupport.preservation_type.{w} := by
  intro A _ E H ac C N valid law a Q S T F o ord inputs sys fac ho forced j U V D sj
  have ctx : Context E C false a Q S T F := ⟨H,ac,valid,ord,inputs,sys,fac⟩
  have advance (k P R B) (sk : stage E F k P R B) (ih : Prior E F k) : ccc E P R := by
    by_cases existsMem : ∃ i, E i k
    · obtain ⟨i,hi⟩ := existsMem
      by_cases nl : NoLast E k
      · exact limitStage ctx sk ho hi nl ih
      obtain ⟨l,hl,n⟩ := last (ctx.ordinal sk) nl
      exact successorStage ctx law ho forced sk hl n ih
    have start := trivialStart H sys sk (fun x hx => existsMem ⟨x,hx⟩)
    intro X anti
    exact (count H ho).mpr (Delta.small H ho fun p q hp hq =>
      ((start p).mp (anti.1 p hp)).trans ((start q).mp (anti.1 q hq)).symm)
  apply advance j U V D sj
  let fails := fun k => ∃ P R B, stage E F k P R B ∧ ¬ ccc E P R
  obtain ⟨bad,h⟩ := cut H j fails (k := 2)
    (exist (exist (exist (stageF (up4 0) v3 v2 v1 v0 ⊓ (ccCode v2 v1 (up4 1)).not))))
    ![F,o] (by
      intro k
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,Formula.realize_not,stageReal,
        Option.elim]
      refine exists_congr fun P => exists_congr fun R => exists_congr fun B =>
        and_congr Iff.rfl (not_congr (ccReal H _ _ _ _ ho)))
  intro i hi P R B si
  by_contra ne
  obtain ⟨k,hk,minimal⟩ := (ctx.ordinal sj).2.1 bad (fun x hx => ((h x).mp hx).1)
    ⟨i,(h i).mpr ⟨hi,P,R,B,si,ne⟩⟩
  obtain ⟨kj,L,M,Z,sk,n⟩ := (h k).mp hk
  apply n (advance k L M Z sk ?_)
  intro l lk X Y W sl
  by_contra e
  exact minimal l ((h l).mpr ⟨(ctx.ordinal sj).1 k kj l lk,X,Y,W,sl,e⟩) lk

end JointFoundations.FND02.FiniteSupport
