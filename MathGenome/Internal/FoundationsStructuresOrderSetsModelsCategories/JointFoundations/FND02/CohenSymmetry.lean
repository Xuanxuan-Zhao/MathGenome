import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CohenSymmetry
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricTruth
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.CohenSymmetry
open Core Core.ClassRec Core.Names Core.Forcing Core.Reduction Core.Symmetry Core.CohenSymmetry
open NameProof Reduction Symmetry
open private extSet memReal eqReal power two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private realSize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private mapF mapReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private nameExt fixedTop src dst uniq identityAct from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricNames
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {o z a b X B P R D F i j r f p q x y : A} {c : Rel 1} {N : Names.Codes}
set_option maxHeartbeats 1500000

theorem segment (H : modelsZF E) (ho : Omega.leastInductive E o) (hi : E i o) :
    finitePart E o i := by
  have h := inclusionInjection H (a := i) (b := i) (fun _ => id)
  exact ⟨(omegaOrder E H o ho).1 i hi,i,hi,cantorBernstein E H i i h h⟩

section
variable (H : modelsZF E) (S : System E P R z D F)
  (T : ∀ f, E f D → translates E P P (graphValue E f) (trName E c f))
include H S T

theorem supportedName (gd : groupSet E o P D) (fl : filterSet E o P D F)
    (nx : isName E P x) {s} (fs : finitePart E o s)
    (fixX : ∀ r, perm E o r → (∀ i, E i s → graphValue E r i i) →
      ∀ f, liftPerm E P r f → trName E c f x x) : symmetric E c D F x := by
  obtain ⟨U,hU⟩ := cut H D (fun f => trName E c f x x)
    (mapF c v0 (some (0 : Fin 1)) (some 0)) (fun _ => x) (fun _ => mapReal _ _ _ _ _)
  refine ⟨U,(fl U).mpr ⟨fun f h => ((hU f).mp h).1,?_,s,fs,?_⟩,hU⟩
  · refine ⟨?_,?_,?_⟩
    · obtain ⟨f,hf⟩ := S.group.1
      obtain ⟨g,hg,iv⟩ := S.group.2.1 f hf
      obtain ⟨e,he,l⟩ := S.group.2.2 g hg f hf
      refine ⟨e,(hU e).mpr ⟨he,identityAct H (toPreSystem S) T he ?_ x nx⟩⟩
      intro p hp
      obtain ⟨q,k,_⟩ := (S.auto f hf).fn.1.2 p hp
      exact l p q p k (iv p q k)
    · intro f hf
      obtain ⟨d,u⟩ := (hU f).mp hf
      obtain ⟨g,hg,k⟩ := S.group.2.1 f d
      exact ⟨g,(hU g).mpr ⟨hg,undo H S T d hg k nx u⟩,k⟩
    · intro f hf g hg
      obtain ⟨d,u⟩ := (hU f).mp hf
      obtain ⟨e,v⟩ := (hU g).mp hg
      obtain ⟨h,hh,k⟩ := S.group.2.2 f d g e
      exact ⟨h,(hU h).mpr ⟨hh,composition H S T d e hh k x nx x x v u⟩,k⟩
  · intro r hr fixr f hf
    exact (hU f).mpr ⟨(gd f).mpr ⟨r,hr,hf⟩,fixX r hr fixr f hf⟩
end

def entry (E : A → A → Prop) (N : Names.Codes) (o z a P i t : A) :=
  ∃ n, E n o ∧ ∃ s, check E N z n s ∧ ∃ p, E p P ∧ hasBit E p i n a ∧ kuratowski E s p t

def entryF (N : Names.Codes) (o z a P i t : α) :=
  Core.bex o (exist (mapF N.checkF (↑₂ z) v1 v0 ⊓ Core.bex (↑₂ P)
    (Cohen.bitF v0 (↑₃ i) v2 (↑₃ a) ⊓ Core.pair v1 v0 (↑₃ t))))

theorem entryReal (N : Names.Codes) (o z a P i t : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (entryF N o z a P i t) s ↔
      entry E N (s o) (s z) (s a) (s P) (s i) (s t) := by
  let _ := interpret E
  simp only [entryF,Core.bex,existClause,Formula.realize_inf,memReal,mapReal,Cohen.rb,
    Hartogs.rp,Option.elim,entry,check,trName,Cohen.bit,hasBit]

def columnF (N : Names.Codes) (o z a P i x : α) :=
  univ ((Core.mem v0 (some x)).iff (entryF N (some o) (some z) (some a) (some P) (some i) v0))

theorem columnReal (N : Names.Codes) (o z a P i x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (columnF N o z a P i x) s ↔
      column E N (s o) (s z) (s a) (s P) (s i) (s x) := by
  let _ := interpret E
  simp only [columnF,univClause,Formula.realize_iff,memReal,entryReal,Option.elim,column,entry]

theorem makeColumn (H : modelsZF E) (Lw : laws E N) (o z a P i : A) :
    ∃! x, column E N o z a P i x := by
  obtain ⟨C,hC,_⟩ := exactImage E H N.checkF (fun _ => z) o (fun n _ => (Lw.2.2.1 z).1 n)
  obtain ⟨U,hU,_⟩ := existsProduct E H C P
  obtain ⟨x,hx⟩ := cut H U (entry E N o z a P i)
    (entryF N (some (0 : Fin 5)) (some 1) (some 2) (some 3) (some 4) v0)
    ![o,z,a,P,i] (fun _ => entryReal _ _ _ _ _ _ _ _)
  have l : column E N o z a P i x := by
    intro t
    rw [hx]
    refine and_iff_right_of_imp ?_
    rintro ⟨n,hn,s,k,p,hp,_,e⟩
    exact (hU t).mpr ⟨s,(hC s).mpr ⟨n,hn,k⟩,p,hp,e⟩
  exact ⟨x,l,fun _ m => extSet H fun t => (m t).trans (l t).symm⟩

theorem makeFamily (H : modelsZF E) (Lw : laws E N) (o z a P : A) :
    ∃ y, family E N o z a P y := by
  let φ : Form (Option (Option (Fin 4))) := exist
    (columnF N (↑₃ 0) (↑₃ 1) (↑₃ 2) (↑₃ 3) v2 v0 ⊓ Core.pair v0 (↑₃ 1) v1)
  have spec (i t) : instanceRel E φ ![o,z,a,P] i t ↔
      ∃ x, column E N o z a P i x ∧ kuratowski E x z t := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,existClause,Formula.realize_inf,columnReal,Hartogs.rp,Option.elim]
    rfl
  obtain ⟨y,hy,_⟩ := exactImage E H φ ![o,z,a,P] o (by
    intro i _
    obtain ⟨x,hx,u⟩ := makeColumn H Lw o z a P i
    obtain ⟨t,ht,v⟩ := pairExists E H x z
    refine ⟨t,(spec i t).mpr ⟨x,hx,ht⟩,?_⟩
    intro w hw
    obtain ⟨b,k,l⟩ := (spec i w).mp hw
    exact v w (u b k ▸ l))
  exact ⟨y,fun t => by rw [hy]; simp only [spec]⟩

theorem columnGraph (H : modelsZF E) (hx : column E N o z a P i x) (s p : A) :
    graphValue E x s p ↔ E p P ∧ ∃ n, E n o ∧ check E N z n s ∧ hasBit E p i n a := by
  constructor
  · rintro ⟨t,ht,k⟩
    obtain ⟨n,hn,b,hb,q,hq,l,m⟩ := (hx t).mp ht
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k m).mp rfl
    exact ⟨hq,n,hn,hb,l⟩
  rintro ⟨hp,n,hn,l,m⟩
  obtain ⟨t,k,_⟩ := pairExists E H s p
  exact ⟨t,(hx t).mpr ⟨n,hn,s,l,p,hp,m,k⟩,k⟩

theorem familyGraph (H : modelsZF E) (hy : family E N o z a P y) (s p : A) :
    graphValue E y s p ↔ p = z ∧ ∃ i, E i o ∧ column E N o z a P i s := by
  constructor
  · rintro ⟨t,ht,k⟩
    obtain ⟨i,hi,b,hb,m⟩ := (hy t).mp ht
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k m).mp rfl
    exact ⟨rfl,i,hi,hb⟩
  rintro ⟨rfl,i,hi,l⟩
  obtain ⟨t,k,_⟩ := pairExists E H s p
  exact ⟨t,(hy t).mpr ⟨i,hi,s,l,k⟩,k⟩

section
variable (H : modelsZF E) (Lw : laws E N) (S : System E P R z D F)
  (T : ∀ f, E f D → translates E P P (graphValue E f) (trName E c f))
include H Lw S T

theorem columnNamed (hx : column E N o z a P i x) : isName E P x := by
  apply (unfoldName H P x).mpr
  intro t ht
  obtain ⟨n,_,s,hs,p,hp,_,e⟩ := (hx t).mp ht
  exact ⟨s,(checkFixed H S T Lw n s hs).1.1,p,hp,e⟩

theorem moveColumn (hf : E f D) (lift : liftPerm E P r f)
    (ij : graphValue E r i j) (hx : column E N o z a P i x)
    (hy : column E N o z a P j y) : trName E c f x y := by
  obtain ⟨b,k,_⟩ := (T f hf).1 x
  obtain ⟨nb,l⟩ := (T f hf).2 x b (columnNamed H Lw S T hx) k
  suffices b = y by exact this ▸ k
  apply nameExt H nb (columnNamed H Lw S T hy)
  intro s q
  rw [l,columnGraph H hy]
  constructor
  · rintro ⟨u,p,h,u',v⟩
    obtain ⟨_,n,hn,d,e⟩ := (columnGraph H hx u p).mp h
    obtain rfl := ((T f hf).1 u).unique u' ((checkFixed H S T Lw n u d).2 f hf)
    exact ⟨dst (S.auto f hf) v,n,hn,d,((lift.2 p q v).2 i j ij n a).mp e⟩
  rintro ⟨hq,n,hn,d,e⟩
  obtain ⟨p,v⟩ := ((S.auto f hf).onto q).mp hq
  exact ⟨s,p,(columnGraph H hx s p).mpr ⟨src (S.auto f hf) v,n,hn,d,
    ((lift.2 p q v).2 i j ij n a).mpr e⟩,(checkFixed H S T Lw n s d).2 f hf,v⟩

variable (ho : Omega.leastInductive E o) (gd : groupSet E o P D) (fl : filterSet E o P D F)
include ho gd fl

theorem columnHS (hi : E i o) (hx : column E N o z a P i x) : HS E c P D F x := by
  have nx := columnNamed H Lw S T hx
  obtain ⟨s,hs,k⟩ := ho.1.2 i hi
  refine (unfoldHS H c P D F x).mpr ⟨nx,supportedName H S T gd fl nx (segment H ho hs) ?_,?_⟩
  · intro r hr fixr f hf
    exact moveColumn H Lw S T ((gd f).mpr ⟨r,hr,hf⟩) hf (fixr i ((k i).mpr (.inr rfl))) hx hx
  intro u p h
  obtain ⟨_,n,_,d,_⟩ := (columnGraph H hx u p).mp h
  exact (checkFixed H S T Lw n u d).1

theorem familyHS (hy : family E N o z a P y) : HS E c P D F y := by
  have ny : isName E P y := by
    apply (unfoldName H P y).mpr
    intro t ht
    obtain ⟨i,_,x,hx,k⟩ := (hy t).mp ht
    exact ⟨x,columnNamed H Lw S T hx,z,S.pos.2.1,k⟩
  obtain ⟨s,hs,_⟩ := ho.1.1
  refine (unfoldHS H c P D F y).mpr ⟨ny,supportedName H S T gd fl ny (segment H ho hs) ?_,?_⟩
  · intro r hr _ f hf
    have d := (gd f).mpr ⟨r,hr,hf⟩
    obtain ⟨b,k,_⟩ := (T f d).1 y
    obtain ⟨nb,l⟩ := (T f d).2 y b ny k
    suffices b = y by exact this ▸ k
    apply nameExt H nb ny
    intro u q
    rw [l,familyGraph H hy]
    constructor
    · rintro ⟨x,p,h,m,v⟩
      obtain ⟨e,i,hi,hx⟩ := (familyGraph H hy x p).mp h
      subst p
      obtain ⟨j,ij,_⟩ := hr.1.1.2 i hi
      obtain ⟨w,hw,_⟩ := makeColumn H Lw o z a P j
      obtain rfl := ((T f d).1 x).unique m (moveColumn H Lw S T d hf ij hx hw)
      exact ⟨uniq (S.auto f d) v (fixedTop S d),j,(hr.2.1 j).mpr ⟨i,ij⟩,hw⟩
    rintro ⟨e,j,hj,hu⟩
    subst q
    obtain ⟨i,ij⟩ := (hr.2.1 j).mp hj
    obtain ⟨x,hx,_⟩ := makeColumn H Lw o z a P i
    exact ⟨x,z,(familyGraph H hy x z).mpr ⟨rfl,i,(hr.1.1.1 i).mpr ⟨j,ij⟩,hx⟩,
      moveColumn H Lw S T d hf ij hx hu,fixedTop S d⟩
  intro x p h
  obtain ⟨_,i,hi,hx⟩ := (familyGraph H hy x p).mp h
  exact columnHS H Lw S T ho gd fl hi hx
end

theorem names : Specs.JointFoundations.FND02.CohenSymmetry.names_type.{w} := by
  intro A _ E H N Lw c o z a b X B P R D F d gd fl S T
  constructor
  · intro i hi
    obtain ⟨x,hx,_⟩ := makeColumn H Lw o z a P i
    exact ⟨x,hx,columnHS H Lw S T d.1.1 gd fl hi hx⟩
  obtain ⟨y,hy⟩ := makeFamily H Lw o z a P
  exact ⟨y,hy,familyHS H Lw S T d.1.1 gd fl hy⟩


open Arithmetic
open private graphExt unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01

def shift (E : A → A → Prop) (r t u : A) :=
  ∃ i j n, graphValue E r i j ∧ kuratowski E i n t ∧ kuratowski E j n u

def shiftF (r t u : α) := exist (exist (exist
  (Core.eval (↑₃ r) v2 v1 ⊓ (Core.pair v2 v0 (↑₃ t) ⊓ Core.pair v1 v0 (↑₃ u)))))

theorem shiftReal (r t u : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (shiftF r t u) s ↔ shift E (s r) (s t) (s u) := by
  let _ := interpret E
  simp only [shiftF,shift,existClause,Formula.realize_inf,realEval,Hartogs.rp,Option.elim]

omit [Nonempty A] in
theorem single {d} (g : graphOn E f d) (k : graphValue E f x p) (l : graphValue E f x q) :
    p = q := (g.1.2 x ((g.1.1 x).mpr ⟨p,k⟩)).unique k l

theorem shiftInj (H : modelsZF E) (hr : perm E o r) (k : shift E r x p)
    (l : shift E r y p) : x = y := by
  obtain ⟨i,j,n,h,u,v⟩ := k
  obtain ⟨a,b,m,g,s,t⟩ := l
  obtain ⟨rfl,rfl⟩ := coords H v t
  obtain rfl := hr.2.2.1 i a j h g
  exact peq H u s

theorem shiftFn (H : modelsZF E) (hr : perm E o r) (k : shift E r x p)
    (l : shift E r x q) : p = q := by
  obtain ⟨i,j,n,h,u,v⟩ := k
  obtain ⟨a,b,m,g,s,t⟩ := l
  obtain ⟨rfl,rfl⟩ := coords H u s
  obtain rfl := single hr.1 h g
  exact peq H v t

def moves (E : A → A → Prop) (r p q : A) :=
  ∀ i j, graphValue E r i j → ∀ n y, hasBit E p i n y ↔ hasBit E q j n y

theorem shiftCondition (H : modelsZF E) (hr : perm E o r) (hx : isProduct E o o X)
    (hp : Core.Cohen.condition E X b o p) :
    ∃ q, Core.Cohen.condition E X b o q ∧ moves E r p q := by
  obtain ⟨d,⟨k,hk,fd⟩,sd,g,v⟩ := hp
  let φ : Form (Option (Option (Fin 1))) := shiftF (↑₂ 0) v1 v0
  have sp (x y) : instanceRel E φ (fun _ => r) x y ↔ shift E r x y :=
    shiftReal _ _ _ _
  obtain ⟨h,⟨gh,e⟩,_⟩ := exactGraph E H φ (fun _ => r) d (by
    simp only [sp]
    intro x h
    obtain ⟨i,hi,n,_,u⟩ := (hx x).mp (sd x h)
    obtain ⟨j,l,_⟩ := hr.1.1.2 i hi
    obtain ⟨y,t,_⟩ := pairExists E H j n
    have m : shift E r x y := ⟨i,j,n,l,u,t⟩
    exact ⟨y,m,fun _ a => shiftFn H hr a m⟩)
  simp only [sp] at e
  obtain ⟨a,ra,_⟩ := existsRange E H h
  have da : sameSize E d a := ⟨h,gh,ra,fun x y z l m =>
    shiftInj H hr ((e x z).mp l).2 ((e y z).mp m).2⟩
  have rev := cantorBernstein E H a d (sizeInjections H da).2 (sizeInjections H da).1
  have sub : setIncl E a X := by
    intro y hy
    obtain ⟨x,h⟩ := (ra y).mp hy
    obtain ⟨hd,i,j,n,l,u,t⟩ := (e x y).mp h
    obtain ⟨_,_,_,hn,w⟩ := (hx x).mp (sd x hd)
    obtain ⟨rfl,rfl⟩ := coords H u w
    exact (hx y).mpr ⟨j,(hr.2.1 j).mpr ⟨i,l⟩,n,hn,t⟩
  let ψ : Form (Option (Option (Fin 2))) := exist (Core.eval (↑₃ 0) v0 v2 ⊓ Core.eval (↑₃ 1) v0 v1)
  have rv (y z) : instanceRel E ψ ![h,p] y z ↔ ∃ x, graphValue E h x y ∧ graphValue E p x z := by
    let _ := interpret E
    simp only [ψ,instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
    rfl
  obtain ⟨q,⟨gq,w⟩,_⟩ := exactGraph E H ψ ![h,p] a (by
    simp only [rv]
    intro y hy
    obtain ⟨x,hx⟩ := (ra y).mp hy
    obtain ⟨z,l,_⟩ := g.1.2 x ((e x y).mp hx).1
    refine ⟨z,⟨x,hx,l⟩,?_⟩
    rintro t ⟨u,m,n⟩
    obtain rfl := shiftInj H hr ((e x y).mp hx).2 ((e u y).mp m).2
    exact single g n l)
  simp only [rv] at w
  refine ⟨q,⟨a,⟨k,hk,sizeTrans H rev fd⟩,sub,gq,?_⟩,?_⟩
  · intro y z h
    obtain ⟨_,x,_,l⟩ := (w y z).mp h
    exact v x z l
  intro i j ij n y
  obtain ⟨t,ht,_⟩ := pairExists E H i n
  obtain ⟨u,hu,_⟩ := pairExists E H j n
  have m : shift E r t u := ⟨i,j,n,ij,ht,hu⟩
  constructor
  · rintro ⟨x,k,l⟩
    obtain rfl := peq H ht k
    have htu := (e t u).mpr ⟨(g.1.1 t).mpr ⟨y,l⟩,m⟩
    exact ⟨u,hu,(w u y).mpr ⟨(ra u).mpr ⟨t,htu⟩,t,htu,l⟩⟩
  rintro ⟨x,k,l⟩
  obtain rfl := peq H hu k
  obtain ⟨_,s,hs,z⟩ := (w u y).mp l
  exact ⟨t,ht,shiftInj H hr ((e s u).mp hs).2 m ▸ z⟩


theorem inversePerm (H : modelsZF E) (hr : perm E o r) :
    ∃ s, perm E o s ∧ ∀ i j, graphValue E s j i ↔ graphValue E r i j := by
  obtain ⟨s,g,k⟩ := Hartogs.inverse H hr.2.1 hr.2.2.1
  obtain ⟨u,hu,fixr⟩ := hr.2.2.2
  exact ⟨s,⟨g,fun i => by simp only [k,hr.1.1.1],fun i j l x y =>
    single hr.1 ((k i l).mp x) ((k j l).mp y),u,hu,
    fun i hi h => (k i i).mpr (fixr i hi h)⟩,fun _ _ => k _ _⟩

def movesF (r p q : α) := univ (univ ((Core.eval (↑₂ r) v1 v0).imp (univ (univ
  ((Cohen.bitF (↑₄ p) v3 v1 v0).iff (Cohen.bitF (↑₄ q) v2 v1 v0))))))

theorem movesReal (r p q : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (movesF r p q) s ↔ moves E (s r) (s p) (s q) := by
  let _ := interpret E
  simp only [movesF,moves,univClause,Formula.realize_imp,Formula.realize_iff,realEval,Cohen.rb,
    Option.elim,hasBit,Cohen.bit]

section
variable (H : modelsZF E) (d : setup E o z a b X B P R)
include H d

theorem bitsIncl (hp : E p P) (q : A) :
    setIncl E p q ↔ ∀ i, E i o → ∀ n y, hasBit E p i n y → hasBit E q i n y := by
  constructor
  · rintro h i _ n y ⟨t,k,u,l,m⟩
    exact ⟨t,k,u,h u l,m⟩
  intro h t ht
  obtain ⟨u,_,sub,g,_⟩ := (d.1.2.2.2.2.2.1 p).mp hp
  obtain ⟨x,hx,y,k⟩ := g.2 t ht
  obtain ⟨i,hi,n,_,l⟩ := (d.1.2.2.2.1 x).mp (sub x hx)
  obtain ⟨w,m,v,hv,s⟩ := h i hi n y ⟨x,l,t,ht,k⟩
  obtain rfl := peq H l m
  exact peq H s k ▸ hv

theorem bitsEq (hp : E p P) (hq : E q P)
    (h : ∀ i, E i o → ∀ n y, hasBit E p i n y ↔ hasBit E q i n y) : p = q :=
  extSet H fun t => ⟨(bitsIncl H d hp q).mpr (fun i hi n y => (h i hi n y).mp) t,
    (bitsIncl H d hq p).mpr (fun i hi n y => (h i hi n y).mpr) t⟩

theorem uniqueMove (hr : perm E o r) (hx : E x P) (hy : E y P)
    (k : moves E r p x) (l : moves E r p y) : x = y := by
  apply bitsEq H d hx hy
  intro j hj n u
  obtain ⟨i,ij⟩ := (hr.2.1 j).mp hj
  exact (k i j ij n u).symm.trans (l i j ij n u)

theorem makeLift (hr : perm E o r) : ∃ f, liftPerm E P r f := by
  let φ : Form (Option (Option (Fin 2))) := Core.mem v0 (↑₂ 0) ⊓ movesF (↑₂ 1) v1 v0
  have sp (p q) : instanceRel E φ ![P,r] p q ↔ E q P ∧ moves E r p q := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,Formula.realize_inf,memReal,movesReal,Option.elim]
    rfl
  obtain ⟨f,⟨g,k⟩,_⟩ := exactGraph E H φ ![P,r] P (by
    simp only [sp]
    intro p hp
    have cond := d.1.2.2.2.2.2.1
    obtain ⟨q,hq,l⟩ := shiftCondition H hr d.1.2.2.2.1 ((cond p).mp hp)
    exact ⟨q,⟨(cond q).mpr hq,l⟩,fun _ h => uniqueMove H d hr h.1 ((cond q).mpr hq) h.2 l⟩)
  exact ⟨f,g,fun p q h => (sp p q).mp ((k p q).mp h).2⟩

theorem liftAuto (hr : perm E o r) (hf : liftPerm E P r f) : Auto E P R f := by
  have dom {p q} (u : graphValue E f p q) := (hf.1.1.1 p).mpr ⟨q,u⟩
  refine ⟨hf.1,?_,?_,?_⟩
  · intro y
    refine ⟨?_,fun ⟨x,h⟩ => (hf.2 x y h).1⟩
    intro hy
    obtain ⟨s,hs,k⟩ := inversePerm H hr
    obtain ⟨g,hg⟩ := makeLift H d hs
    obtain ⟨x,l,_⟩ := hg.1.1.2 y hy
    obtain ⟨w,m,_⟩ := hf.1.1.2 x (hg.2 y x l).1
    have e := uniqueMove H d hr (hf.2 x w m).1 hy (p := x) (hf.2 x w m).2
      (fun i j ij n v => ((hg.2 y x l).2 j i ((k i j).mpr ij) n v).symm)
    exact ⟨x,e ▸ m⟩
  · intro p q u h l
    apply bitsEq H d (dom h) (dom l)
    intro i hi n y
    obtain ⟨j,ij,_⟩ := hr.1.1.2 i hi
    exact ((hf.2 p u h).2 i j ij n y).trans ((hf.2 q u l).2 i j ij n y).symm
  intro p q x y h l
  obtain ⟨hx,k⟩ := hf.2 p x h
  obtain ⟨hy,m⟩ := hf.2 q y l
  have ord := d.1.2.2.2.2.2.2
  rw [Cohen.le_iff H ord (dom h) (dom l),Cohen.le_iff H ord hx hy,
    bitsIncl H d (dom l),bitsIncl H d hy]
  constructor
  · intro sub j hj n v t
    obtain ⟨i,ij⟩ := (hr.2.1 j).mp hj
    exact (k i j ij n v).mp (sub i ((hr.1.1.1 i).mpr ⟨j,ij⟩) n v ((m i j ij n v).mpr t))
  intro sub i hi n v t
  obtain ⟨j,ij,_⟩ := hr.1.1.2 i hi
  exact (k i j ij n v).mpr (sub j ((hr.2.1 j).mpr ⟨i,ij⟩) n v ((m i j ij n v).mp t))
end


def partF (o s : α) := Core.subset s o ⊓ Core.bex o (equipotent (some s) v0)
def permF (o r : α) := functionGraph r o ⊓ (Cohen.rangeF r o ⊓
  (univ (univ (univ ((Core.eval (↑₃ r) v2 v0).imp
    ((Core.eval (↑₃ r) v1 v0).imp (Core.eq v2 v1))))) ⊓
  exist (partF (some o) v0 ⊓ Core.ball (some o)
    ((Core.mem v0 v1).not.imp (Core.eval (↑₂ r) v0 v0)))))
def liftF (P r f : α) := functionGraph f P ⊓ univ (univ
  ((Core.eval (↑₂ f) v1 v0).imp (Core.mem v0 (↑₂ P) ⊓ movesF (↑₂ r) v1 v0)))

theorem partReal (o s : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (partF o s) v ↔ finitePart E (v o) (v s) := by
  let _ := interpret E
  simp only [partF,Core.subset,Core.ball,Core.bex,finitePart,setIncl,Formula.realize_inf,
    Formula.realize_imp,univClause,existClause,memReal,realSize,Option.elim]

theorem permReal (o r : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (permF o r) v ↔ perm E (v o) (v r) := by
  let _ := interpret E
  simp only [permF,perm,Core.ball,Formula.realize_inf,Formula.realize_not,Formula.realize_imp,
    univClause,existClause,memReal,eqReal,realGraph,realEval,Cohen.rr,partReal,Option.elim]

theorem liftReal (P r f : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (liftF P r f) v ↔ liftPerm E (v P) (v r) (v f) := by
  let _ := interpret E
  simp only [liftF,liftPerm,Formula.realize_inf,Formula.realize_imp,univClause,memReal,
    realGraph,realEval,movesReal,moves,Option.elim]

theorem makeGroup (H : modelsZF E) (o P : A) : ∃ D, groupSet E o P D := by
  obtain ⟨U,hU,_⟩ := existsMaps E H P P
  obtain ⟨D,hD⟩ := cut H U (fun f => ∃ r, perm E o r ∧ liftPerm E P r f)
    (exist (permF (↑₂ (0 : Fin 2)) v0 ⊓ liftF (↑₂ 1) v0 v1)) ![o,P] (by
      intro f
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,permReal,liftReal,Option.elim]
      rfl)
  refine ⟨D,fun f => (hD f).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨r,_,l⟩
  apply (hU f).mpr
  refine ⟨l.1,?_⟩
  intro t ht
  obtain ⟨p,hp,q,k⟩ := l.1.2 t ht
  exact ⟨p,hp,q,(l.2 p q ⟨t,ht,k⟩).1,k⟩

def invF (f g : α) := univ (univ ((Core.eval (↑₂ f) v1 v0).imp (Core.eval (↑₂ g) v0 v1)))
def compF (f g h : α) := univ (univ (univ ((Core.eval (↑₃ g) v2 v1).imp
  ((Core.eval (↑₃ f) v1 v0).imp (Core.eval (↑₃ h) v2 v0)))))
def subF (U : α) := Core.bex U (Core.mem v0 (some U)) ⊓
  (Core.ball U (Core.bex (some U) (invF v1 v0)) ⊓
  Core.ball U (Core.ball (some U) (Core.bex (↑₂ U) (compF v2 v1 v0))))
def supportsF (o P s U : α) := univ ((permF (some o) v0).imp
  ((Core.ball (some s) (Core.eval v1 v0 v0)).imp
    (univ ((liftF (↑₂ P) v1 v0).imp (Core.mem v0 (↑₂ U))))))
def filterEntryF (o P U : α) := subF U ⊓ exist
  (partF (some o) v0 ⊓ supportsF (some o) (some P) v0 (some U))

theorem subReal (U : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (subF U) v ↔ subgroup E (v U) := by
  let _ := interpret E
  simp only [subF,invF,compF,subgroup,inv,comp,Core.ball,Core.bex,Formula.realize_inf,
    Formula.realize_imp,univClause,existClause,memReal,realEval,Option.elim,and_self]

theorem filterEntryReal (o P U : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (filterEntryF o P U) v ↔ subgroup E (v U) ∧
      ∃ s, finitePart E (v o) s ∧ supports E (v o) (v P) s (v U) := by
  let _ := interpret E
  simp only [filterEntryF,supportsF,supports,Core.ball,Formula.realize_inf,
    Formula.realize_imp,univClause,existClause,memReal,realEval,Option.elim,
    subReal,partReal,permReal,liftReal]

theorem makeFilter (H : modelsZF E) (o P D : A) : ∃ F, filterSet E o P D F := by
  obtain ⟨U,hU⟩ := power H D
  obtain ⟨F,hF⟩ := cut H U (fun V => subgroup E V ∧ ∃ s, finitePart E o s ∧ supports E o P s V)
    (filterEntryF (some (0 : Fin 2)) (some 1) v0) ![o,P] (fun _ => filterEntryReal _ _ _ _)
  exact ⟨F,fun V => (hF V).trans (and_congr_left' (hU V))⟩

theorem joinParts (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : Omega.leastInductive E o) (hx : finitePart E o x) (hy : finitePart E o y) :
    ∃ s, finitePart E o s ∧ setIncl E x s ∧ setIncl E y s := by
  obtain ⟨l,hl⟩ := two H x y
  obtain ⟨s,hs⟩ := unionSet H l
  unfold twoSet at hl
  simp only [hl,or_and_right,exists_or,exists_eq_left] at hs
  exact ⟨s,⟨fun t h => ((hs t).mp h).elim (hx.1 t) (hy.1 t),
    Cohen.finiteUnion H ac ho hx.2 hy.2 (fun t => (hs t).mp)⟩,
    fun t h => (hs t).mpr (.inl h),fun t h => (hs t).mpr (.inr h)⟩


variable {g h s t U V : A}
theorem compPerm (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : Omega.leastInductive E o) (hr : perm E o r) (hs : perm E o s) :
    ∃ t, perm E o t ∧ comp E r s t := by
  let φ : Form (Option (Option (Fin 2))) := exist (Core.eval (↑₃ 0) v2 v0 ⊓ Core.eval (↑₃ 1) v0 v1)
  have sp (i j) : instanceRel E φ ![s,r] i j ↔ ∃ k, graphValue E s i k ∧ graphValue E r k j := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
    rfl
  obtain ⟨t,⟨gt,l⟩,_⟩ := exactGraph E H φ ![s,r] o (by
    simp only [sp]
    intro i hi
    obtain ⟨k,u,_⟩ := hs.1.1.2 i hi
    obtain ⟨j,v,_⟩ := hr.1.1.2 k ((hs.2.1 k).mpr ⟨i,u⟩)
    refine ⟨j,⟨k,u,v⟩,?_⟩
    rintro w ⟨a,m,n⟩
    obtain rfl := single hs.1 u m
    exact single hr.1 n v)
  simp only [sp] at l
  have ct : comp E r s t := fun i j k m n => (l i k).mpr ⟨(hs.1.1.1 i).mpr ⟨j,m⟩,j,m,n⟩
  refine ⟨t,⟨gt,?_,?_,?_⟩,ct⟩
  · intro j
    constructor
    · intro hj
      obtain ⟨k,v⟩ := (hr.2.1 j).mp hj
      obtain ⟨i,u⟩ := (hs.2.1 k).mp ((hr.1.1.1 k).mpr ⟨j,v⟩)
      exact ⟨i,ct i k j u v⟩
    rintro ⟨i,m⟩
    obtain ⟨_,k,_,v⟩ := (l i j).mp m
    exact (hr.2.1 j).mpr ⟨k,v⟩
  · intro i j k m n
    obtain ⟨_,a,u,v⟩ := (l i k).mp m
    obtain ⟨_,b,w,z⟩ := (l j k).mp n
    obtain rfl := hr.2.2.1 a b k v z
    exact hs.2.2.1 i j a u w
  obtain ⟨x,hx,m⟩ := hr.2.2.2
  obtain ⟨y,hy,n⟩ := hs.2.2.2
  obtain ⟨a,ha,u,v⟩ := joinParts H ac ho hx hy
  exact ⟨a,ha,fun i hi h => ct i i i (n i hi (mt (v i) h)) (m i hi (mt (u i) h))⟩

theorem idPerm (H : modelsZF E) (ho : Omega.leastInductive E o) :
    ∃ r, perm E o r ∧ ∀ i, E i o → graphValue E r i i := by
  let φ : Form (Option (Option (Fin 0))) := Core.eq v0 v1
  have sp (i j) : instanceRel E φ Fin.elim0 i j ↔ j = i := Iff.rfl
  obtain ⟨r,⟨g,l⟩,_⟩ := exactGraph E H φ Fin.elim0 o (by simp only [sp]; exact fun i _ => ⟨i,rfl,fun _ h => h⟩)
  simp only [sp] at l
  obtain ⟨s,hs,_⟩ := ho.1.1
  have e (i) (hi : E i o) := (l i i).mpr ⟨hi,rfl⟩
  exact ⟨r,⟨g,fun j => ⟨fun hj => ⟨j,e j hj⟩,fun ⟨i,h⟩ => by
    obtain ⟨hi,rfl⟩ := (l i j).mp h
    exact hi⟩,fun i j k u v => ((l i k).mp u).2.symm.trans ((l j k).mp v).2,
    s,segment H ho hs,fun i hi _ => e i hi⟩,e⟩

section
variable (H : modelsZF E) (d : setup E o z a b X B P R)
include H d

theorem compLift (hr : perm E o r) (hs : perm E o s) (ht : perm E o t)
    (hf : liftPerm E P r f) (hg : liftPerm E P s g) (hh : liftPerm E P t h)
    (c : comp E r s t) : comp E f g h := by
  intro p q x u v
  obtain ⟨y,w,_⟩ := hh.1.1.2 p ((hg.1.1.1 p).mpr ⟨q,u⟩)
  suffices y = x by exact this ▸ w
  apply uniqueMove H d ht (hh.2 p y w).1 (hf.2 q x v).1 (p := p) (hh.2 p y w).2
  intro i j ij n a
  obtain ⟨k,l,_⟩ := hs.1.1.2 i ((ht.1.1.1 i).mpr ⟨j,ij⟩)
  obtain ⟨m,b,_⟩ := hr.1.1.2 k ((hs.2.1 k).mpr ⟨i,l⟩)
  obtain rfl := single ht.1 ij (c i k m l b)
  exact ((hg.2 p q u).2 i k l n a).trans ((hf.2 q x v).2 k j b n a)

theorem groupLaws (ac : satisfies E choiceAx default) (gd : groupSet E o P D) : subgroup E D := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨r,hr,_⟩ := idPerm H d.1.1
    obtain ⟨f,hf⟩ := makeLift H d hr
    exact ⟨f,(gd f).mpr ⟨r,hr,hf⟩⟩
  · intro f h
    obtain ⟨r,hr,hf⟩ := (gd f).mp h
    obtain ⟨s,hs,l⟩ := inversePerm H hr
    obtain ⟨g,hg⟩ := makeLift H d hs
    refine ⟨g,(gd g).mpr ⟨s,hs,hg⟩,?_⟩
    intro p q u
    obtain ⟨x,v,_⟩ := hg.1.1.2 q (hf.2 p q u).1
    suffices x = p by exact this ▸ v
    apply uniqueMove H d hs (hg.2 q x v).1 ((hf.1.1.1 p).mpr ⟨q,u⟩) (p := q) (hg.2 q x v).2
    exact fun i j k n y => ((hf.2 p q u).2 j i ((l j i).mp k) n y).symm
  intro f u g v
  obtain ⟨r,hr,hf⟩ := (gd f).mp u
  obtain ⟨s,hs,hg⟩ := (gd g).mp v
  obtain ⟨t,ht,c⟩ := compPerm H ac d.1.1 hr hs
  obtain ⟨h,hh⟩ := makeLift H d ht
  exact ⟨h,(gd h).mpr ⟨t,ht,hh⟩,compLift H d hr hs ht hf hg hh c⟩
end


theorem agreeAuto (H : modelsZF E) (u : Auto E P R f) (v : Auto E P R g)
    (k : ∀ p, E p P → ∃ q, graphValue E f p q ∧ graphValue E g p q) : f = g := by
  apply graphExt H u.fn v.fn
  intro p q
  constructor
  · intro l
    obtain ⟨a,m,n⟩ := k p (src u l)
    exact uniq u m l ▸ n
  intro l
  obtain ⟨a,m,n⟩ := k p (src v l)
  exact uniq v n l ▸ m

theorem interGroup (H : modelsZF E) (au : ∀ f, E f D → Auto E P R f)
    (su : setIncl E U D) (sv : setIncl E V D)
    (gu : subgroup E U) (gv : subgroup E V)
    (k : ∀ f, E f F ↔ E f U ∧ E f V) (ne : ∃ f, E f F) : subgroup E F := by
  refine ⟨ne,?_,?_⟩
  · intro f hf
    obtain ⟨u,v⟩ := (k f).mp hf
    obtain ⟨g,m,l⟩ := gu.2.1 f u
    obtain ⟨h,n,w⟩ := gv.2.1 f v
    have e : g = h := by
      apply agreeAuto H (au g (su g m)) (au h (sv h n))
      intro q hq
      obtain ⟨p,j⟩ := ((au f (su f u)).onto q).mp hq
      exact ⟨p,l p q j,w p q j⟩
    exact ⟨g,(k g).mpr ⟨m,e.symm ▸ n⟩,l⟩
  intro f hf g hg
  obtain ⟨u,v⟩ := (k f).mp hf
  obtain ⟨u',v'⟩ := (k g).mp hg
  obtain ⟨h,m,l⟩ := gu.2.2 f u g u'
  obtain ⟨i,n,w⟩ := gv.2.2 f v g v'
  have e : h = i := by
    apply agreeAuto H (au h (su h m)) (au i (sv i n))
    intro p hp
    have ag := au g (su g u')
    obtain ⟨q,j,_⟩ := ag.fn.1.2 p hp
    obtain ⟨r,t,_⟩ := (au f (su f u)).fn.1.2 q (dst ag j)
    exact ⟨r,l p q r j t,w p q r j t⟩
  exact ⟨h,(k h).mpr ⟨m,e.symm ▸ n⟩,l⟩

def conjF (f g h : α) := univ (univ (univ (univ
  ((Core.eval (↑₄ g) v3 v2).imp ((Core.eval (↑₄ f) v3 v1).imp
    ((Core.eval (↑₄ f) v2 v0).imp (Core.eval (↑₄ h) v1 v0)))))))

theorem conjSet (H : modelsZF E) (D f U : A) :
    ∃ V, ∀ h, E h V ↔ E h D ∧ ∃ g, E g U ∧ conjugate E f g h := by
  apply cut H D _ (Core.bex (some (0 : Fin 2)) (conjF (↑₂ 1) v0 v1)) ![U,f]
  intro h
  let _ := interpret E
  simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,conjF,
    univClause,Formula.realize_imp,realEval,Option.elim,conjugate]
  rfl

omit [Nonempty A] in
theorem conjGroup (au : ∀ f, E f D → Auto E P R f) (dg : subgroup E D)
    (hf : E f D) (su : setIncl E U D) (gu : subgroup E U)
    (k : ∀ h, E h V ↔ E h D ∧ ∃ g, E g U ∧ conjugate E f g h) : subgroup E V := by
  have af := au f hf
  refine ⟨?_,?_,?_⟩
  · obtain ⟨g,hg⟩ := gu.1
    obtain ⟨i,hi,l⟩ := dg.2.1 f hf
    obtain ⟨j,hj,m⟩ := dg.2.2 g (su g hg) i hi
    obtain ⟨h,hh,n⟩ := dg.2.2 f hf j hj
    exact ⟨h,(k h).mpr ⟨hh,g,hg,fun p q a b u v w => n a q b (m a p q (l p a v) u) w⟩⟩
  · intro h hh
    obtain ⟨d,g,hg,l⟩ := (k h).mp hh
    obtain ⟨i,hi,u⟩ := dg.2.1 h d
    obtain ⟨j,hj,v⟩ := gu.2.1 g hg
    refine ⟨i,(k i).mpr ⟨hi,j,hj,?_⟩,u⟩
    intro p q a b m n w
    obtain ⟨r,z,_⟩ := (au g (su g hg)).fn.1.2 q (src af w)
    obtain rfl := (au j (su j hj)).inj m (v q r z)
    exact u b a (l q p b a z w n)
  intro h hh i hi
  obtain ⟨d,g,hg,l⟩ := (k h).mp hh
  obtain ⟨e,j,hj,m⟩ := (k i).mp hi
  obtain ⟨x,hx,v⟩ := dg.2.2 h d i e
  obtain ⟨y,hy,w⟩ := gu.2.2 g hg j hj
  refine ⟨x,(k x).mpr ⟨hx,y,hy,?_⟩,v⟩
  intro p q a b t n o
  have aj := au j (su j hj)
  obtain ⟨r,z,_⟩ := aj.fn.1.2 p (src af n)
  obtain ⟨s,u,_⟩ := (au g (su g hg)).fn.1.2 r (dst aj z)
  obtain rfl := uniq (au y (su y hy)) t (w p r s z u)
  obtain ⟨c,hc,_⟩ := af.fn.1.2 r (dst aj z)
  exact v a c b (m p r a c z n hc) (l r q c b u hc o)


-- Enlarging the support by the support of r ensures that any s in the
-- new fixer commutes with r. This suffices for upward closure of the filter.
omit [Nonempty A] in
theorem commuting (hr : perm E o r) (hs : perm E o s)
    (u : ∀ i, E i o → ¬ E i t → graphValue E r i i)
    (v : ∀ i, E i t → graphValue E s i i) :
    ∀ i j k l, graphValue E s i j → graphValue E r i k → graphValue E r j l →
      graphValue E s k l := by
  intro i j k l ij ik jl
  by_cases hi : E i t
  · have eqj := single hs.1 ij (v i hi)
    subst j
    obtain rfl := single hr.1 ik jl
    by_cases hk : E k t
    · exact v k hk
    obtain rfl := hr.2.2.1 i k k ik (u k ((hr.2.1 k).mpr ⟨i,ik⟩) hk)
    exact ij
  have eqk := single hr.1 ik (u i ((hr.1.1.1 i).mpr ⟨k,ik⟩) hi)
  subst k
  have hj : ¬ E j t := by
    intro h
    obtain rfl := hs.2.2.1 i j j ij (v j h)
    exact hi h
  obtain rfl := single hr.1 jl (u j ((hs.2.1 j).mpr ⟨i,ij⟩) hj)
  exact ij

theorem commuteLift (H : modelsZF E) (d : setup E o z a b X B P R)
    (hr : perm E o r) (hs : perm E o s) (hf : liftPerm E P r f) (hg : liftPerm E P s g)
    (u : ∀ i, E i o → ¬ E i t → graphValue E r i i)
    (v : ∀ i, E i t → graphValue E s i i) : conjugate E f g g := by
  intro p q x y pq px qy
  obtain ⟨w,xw,_⟩ := hg.1.1.2 x (hf.2 p x px).1
  suffices w = y by exact this ▸ xw
  apply uniqueMove H d hs (hg.2 x w xw).1 (hf.2 q y qy).1 (p := x) (hg.2 x w xw).2
  intro k l kl n b
  obtain ⟨i,ik⟩ := (hr.2.1 k).mp ((hs.1.1.1 k).mpr ⟨l,kl⟩)
  obtain ⟨j,ij,_⟩ := hs.1.1.2 i ((hr.1.1.1 i).mpr ⟨k,ik⟩)
  obtain ⟨m,jm,_⟩ := hr.1.1.2 j ((hs.2.1 j).mpr ⟨i,ij⟩)
  obtain rfl := single hs.1 kl (commuting hr hs u v i j k m ij ik jm)
  exact ((hf.2 p x px).2 i k ik n b).symm.trans
    (((hg.2 p q pq).2 i j ij n b).trans ((hf.2 q y qy).2 j l jm n b))

theorem makeSystem (H : modelsZF E) (ac : satisfies E choiceAx default)
    (d : setup E o z a b X B P R) (gd : groupSet E o P D) (fl : filterSet E o P D F) :
    System E P R z D F := by
  have au (f) (hf : E f D) : Auto E P R f := by
    obtain ⟨r,m,n⟩ := (gd f).mp hf
    exact liftAuto H d m n
  have dg := groupLaws H d ac gd
  have ho := d.1.1
  refine ⟨Cohen.poset H d.1,au,dg,?_,?_,?_,?_,?_⟩
  · obtain ⟨s,hs,_⟩ := ho.1.1
    exact ⟨D,(fl D).mpr ⟨fun _ => id,dg,s,segment H ho hs,
      fun r hr _ f hf => (gd f).mpr ⟨r,hr,hf⟩⟩⟩
  · intro U hU
    obtain ⟨m,n,_⟩ := (fl U).mp hU
    exact ⟨m,n⟩
  · intro U V hU sub sv gv
    obtain ⟨_,_,s,hs,m⟩ := (fl U).mp hU
    exact (fl V).mpr ⟨sv,gv,s,hs,fun r hr l f hf => sub f (m r hr l f hf)⟩
  · intro U V hU hV
    obtain ⟨su,gu,s,hs,m⟩ := (fl U).mp hU
    obtain ⟨sv,gv,t,ht,n⟩ := (fl V).mp hV
    obtain ⟨W,k⟩ := cut H U (fun f => E f V) (Core.mem v0 (some (0 : Fin 1)))
      (fun _ => V) (fun _ => memReal E _ _ _)
    obtain ⟨a,ha,i,j⟩ := joinParts H ac ho hs ht
    have hw : supports E o P a W := fun r hr l f hf => (k f).mpr
      ⟨m r hr (fun x hx => l x (i x hx)) f hf,n r hr (fun x hx => l x (j x hx)) f hf⟩
    obtain ⟨r,hr,idr⟩ := idPerm H ho
    obtain ⟨f,hf⟩ := makeLift H d hr
    exact ⟨W,(fl W).mpr ⟨fun f h => su f ((k f).mp h).1,
      interGroup H au su sv gu gv k ⟨f,hw r hr (fun x hx => idr x (ha.1 x hx)) f hf⟩,
      a,ha,hw⟩,k⟩
  intro f hf U hU
  obtain ⟨su,gu,s,hs,m⟩ := (fl U).mp hU
  obtain ⟨r,hr,l⟩ := (gd f).mp hf
  obtain ⟨t,ht,u⟩ := hr.2.2.2
  obtain ⟨a,ha,i,j⟩ := joinParts H ac ho hs ht
  obtain ⟨V,k⟩ := conjSet H D f U
  refine ⟨V,(fl V).mpr ⟨fun h e => ((k h).mp e).1,conjGroup au dg hf su gu k,a,ha,?_⟩,k⟩
  intro w hw fixw g hg
  have h := m w hw (fun x hx => fixw x (i x hx)) g hg
  exact (k g).mpr ⟨su g h,g,h,commuteLift H d hr hw l hg u (fun x hx => fixw x (j x hx))⟩

theorem system : Specs.JointFoundations.FND02.CohenSymmetry.system_type.{w} := by
  intro A _ E H ac o z a b X B P R d
  obtain ⟨D,gd⟩ := makeGroup H o P
  obtain ⟨F,fl⟩ := makeFilter H o P D
  exact ⟨D,F,gd,fl,makeSystem H ac d gd fl,fun _ => makeLift H d⟩


theorem boundPart (H : modelsZF E) (ho : Omega.leastInductive E o) (hs : finitePart E o s) :
    ∃ n, E n o ∧ setIncl E s n := by
  obtain ⟨r,hr,k⟩ := idPerm H ho
  obtain ⟨n,hn,l⟩ := Cohen.bounded H ho hs.2 hr.1
  exact ⟨n,hn,fun i hi => l i hi i (hs.1 i hi) (k i (hs.1 i hi))⟩

theorem boundColumns (H : modelsZF E) (d : setup E o z a b X B P R) (hp : E p P) :
    ∃ m, E m o ∧ ∀ i n y, hasBit E p i n y → E i m := by
  obtain ⟨u,fin,sub,g,_⟩ := (d.1.2.2.2.2.2.1 p).mp hp
  let φ : Form (Option (Option (Fin 0))) := exist (Core.pair v1 v0 v2)
  have sp (t i) : instanceRel E φ Fin.elim0 t i ↔ ∃ n, kuratowski E i n t := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,existClause,Hartogs.rp,Option.elim]
  obtain ⟨f,⟨gf,k⟩,_⟩ := exactGraph E H φ Fin.elim0 u (by
    simp only [sp]
    intro t ht
    obtain ⟨i,_,n,_,l⟩ := (d.1.2.2.2.1 t).mp (sub t ht)
    exact ⟨i,⟨n,l⟩,fun _ ⟨_,w⟩ => (coords H w l).1⟩)
  obtain ⟨m,hm,h⟩ := Cohen.bounded H d.1.1 fin gf
  refine ⟨m,hm,?_⟩
  rintro i n y ⟨t,l,v⟩
  have ht := (g.1.1 t).mpr ⟨y,v⟩
  obtain ⟨j,hj,_,_,w⟩ := (d.1.2.2.2.1 t).mp (sub t ht)
  obtain rfl := (coords H l w).1
  exact h t ht i hj ((k t i).mpr ⟨ht,(sp t i).mpr ⟨n,l⟩⟩)

theorem swapPerm (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : Omega.leastInductive E o) (hi : E i o) (hj : E j o) :
    ∃ r, perm E o r ∧ graphValue E r i j ∧ graphValue E r j i ∧
      ∀ x, E x o → x ≠ i → x ≠ j → graphValue E r x x := by
  classical
  let σ := Equiv.swap i j
  have into (x) (hx : E x o) : E (σ x) o := by
    by_cases a : x = i
    · subst x
      simpa [σ] using hj
    by_cases b : x = j
    · subst x
      simpa [σ] using hi
    rwa [show σ x = x from Equiv.swap_apply_of_ne_of_ne a b]
  let φ : Form (Option (Option (Fin 2))) :=
    ((Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔
     (Core.eq v1 (↑₂ 1) ⊓ Core.eq v0 (↑₂ 0))) ⊔
      ((Core.eq v1 (↑₂ 0)).not ⊓ (Core.eq v1 (↑₂ 1)).not ⊓ Core.eq v0 v1)
  have sp (x y) : instanceRel E φ ![i,j] x y ↔ y = σ x := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_not,eqReal,Option.elim,Matrix.cons_val_zero,Matrix.cons_val_one]
    change ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∨ ((¬ x = i) ∧ ¬ x = j) ∧ y = x ↔ _
    by_cases a : x = i
    · subst x
      by_cases e : i = j <;> simp [σ,e]
    by_cases b : x = j
    · subst x
      simp [σ,a]
    simp [a,b,σ,Equiv.swap_apply_of_ne_of_ne a b]
  obtain ⟨r,⟨g,k⟩,_⟩ := exactGraph E H φ ![i,j] o (by
    simp only [sp]
    exact fun x _ => ⟨σ x,rfl,fun _ h => h⟩)
  simp only [sp] at k
  have fixes (x) (hx : E x o) (u : x ≠ i) (v : x ≠ j) : graphValue E r x x :=
    (k x x).mpr ⟨hx,(Equiv.swap_apply_of_ne_of_ne u v).symm⟩
  refine ⟨r,⟨g,?_,?_,?_⟩,(k i j).mpr ⟨hi,by simp [σ]⟩,(k j i).mpr ⟨hj,by simp [σ]⟩,fixes⟩
  · intro y
    constructor
    · intro hy
      exact ⟨σ y,(k _ _).mpr ⟨into y hy,by simp [σ]⟩⟩
    rintro ⟨x,l⟩
    obtain ⟨hx,e⟩ := (k x y).mp l
    exact e.symm ▸ into x hx
  · intro x y z u v
    exact σ.injective (((k x z).mp u).2.symm.trans ((k y z).mp v).2)
  obtain ⟨a,ha,ka⟩ := ho.1.2 i hi
  obtain ⟨b,hb,kb⟩ := ho.1.2 j hj
  obtain ⟨s,hs,m,n⟩ := joinParts H ac ho (segment H ho ha) (segment H ho hb)
  exact ⟨s,hs,fun x hx h => fixes x hx (fun e => h (e.symm ▸ m i ((ka i).mpr (.inr rfl))))
    (fun e => h (e.symm ▸ n j ((kb j).mpr (.inr rfl))))⟩


theorem freshSwap (H : modelsZF E) (ac : satisfies E choiceAx default)
    (d : setup E o z a b X B P R) (hs : finitePart E o s) (hi : E i o)
    (out : ¬ E i s) (hp : E p P) :
    ∃ j, E j o ∧ i ≠ j ∧ ∃ r f q, perm E o r ∧ (∀ x, E x s → graphValue E r x x) ∧
      graphValue E r i j ∧ liftPerm E P r f ∧ graphValue E f p q ∧ compatible E P R p q := by
  have ho := d.1.1
  obtain ⟨m,hm,bd⟩ := boundColumns H d hp
  obtain ⟨n,hn,k⟩ := ho.1.2 i hi
  obtain ⟨u,hu,a1,a2⟩ := joinParts H ac ho (segment H ho hm) (segment H ho hn)
  obtain ⟨v,hv,b1,b2⟩ := joinParts H ac ho hu hs
  obtain ⟨j,hj,sub⟩ := boundPart H ho hv
  have no := ((omegaOrder E H o ho).2 j hj).2.1
  have ne : i ≠ j := fun e => no (e ▸ sub i (b1 i (a2 i ((k i).mpr (.inr rfl)))))
  have fresh (n y) (h : hasBit E p j n y) := no (sub j (b1 j (a1 j (bd j n y h))))
  obtain ⟨r,hr,ij,ji,fixr⟩ := swapPerm H ac ho hi hj
  obtain ⟨f,hf⟩ := makeLift H d hr
  obtain ⟨q,pq,_⟩ := hf.1.1.2 p hp
  obtain ⟨hq,l⟩ := hf.2 p q pq
  refine ⟨j,hj,ne,r,f,q,hr,?_,ij,hf,pq,?_⟩
  · intro x hx
    exact fixr x (hs.1 x hx) (fun e => out (e ▸ hx))
      (fun e => no (sub j (b2 j (e ▸ hx))))
  have cond := d.1.2.2.2.2.2.1
  have ord := d.1.2.2.2.2.2.2
  obtain ⟨w,hw,pw,qw,_⟩ := Cohen.combine H ac ho ((cond p).mp hp) ((cond q).mp hq) (by
    intro t y z py qz
    obtain ⟨a,_,sa,g,_⟩ := (cond p).mp hp
    have ht := (g.1.1 t).mpr ⟨y,py⟩
    obtain ⟨x,hx,n,_,e⟩ := (d.1.2.2.2.1 t).mp (sa t ht)
    have xi : x ≠ i := by
      intro h
      subst x
      exact fresh n z ((l j i ji n z).mpr ⟨t,e,qz⟩)
    have xj : x ≠ j := by
      intro h
      subst x
      exact fresh n y ⟨t,e,py⟩
    obtain ⟨u,m,h⟩ := (l x x (fixr x hx xi xj) n z).mpr ⟨t,e,qz⟩
    obtain rfl := peq H e m
    exact single g py h)
  have h := (cond w).mpr hw
  exact ⟨w,h,(Cohen.le_iff H ord h hp).mpr pw,(Cohen.le_iff H ord h hq).mpr qw⟩

open Core.ForcingSyntax
def forced (E : A → A → Prop) (C : Atomic.Codes) (c : Rel 1) (P R D F : A)
    (φ : Form α) (v : α → A) (p : A) :=
  forces E C P R (HS E c P D F) v (parse φ) Fin.elim0 p

/-- Any forced assertion about a supported name, a ground parameter and an
outside column holds also for a different column at a compatible condition. -/
theorem doubleValue (H : modelsZF E) (ac : satisfies E choiceAx default)
    (d : setup E o z a b X B P R) (Lw : laws E N) {C : Atomic.Codes}
    (cl : Atomic.clauses E C P R) (gd : groupSet E o P D) (fl : filterSet E o P D F)
    (S : System E P R z D F) (T : SymmetricTruth.action E c P D)
    (hx : HS E c P D F x) (φ : Form (Fin 3)) :
    ∃ s, finitePart E o s ∧ ∀ u w i y p, check E N z u w → E i o → ¬ E i s →
      column E N o z a P i y → E p P → forced E C c P R D F φ ![x,w,y] p →
      ∃ j, E j o ∧ i ≠ j ∧ ∃ b q, column E N o z a P j b ∧ E q P ∧
        compatible E P R p q ∧ forced E C c P R D F φ ![x,w,b] q := by
  obtain ⟨_,⟨U,hU,k⟩,_⟩ := (unfoldHS H c P D F x).mp hx
  obtain ⟨_,_,s,hs,m⟩ := (fl U).mp hU
  refine ⟨s,hs,?_⟩
  intro u w i y p hw hi out hy hp h
  obtain ⟨j,hj,ne,r,f,q,hr,l,ij,hf,pq,v⟩ := freshSwap H ac d hs hi out hp
  obtain ⟨b,hb,_⟩ := makeColumn H Lw o z a P j
  have df := (gd f).mpr ⟨r,hr,hf⟩
  have fx := ((k f).mp (m r hr l f hf)).2
  have fw := checkFixed H S T Lw u w hw
  refine ⟨j,hj,ne,b,q,hb,(hf.2 p q pq).1,v,?_⟩
  apply (SymmetricTruth.equivariant H S T cl df ![x,w,y] ![x,w,b] ?_ (parse φ)
    Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) p q pq).mp h
  intro i
  fin_cases i
  · exact ⟨hx.1,fx⟩
  · exact ⟨fw.1.1,fw.2 f df⟩
  · exact ⟨columnNamed H Lw S T hy,moveColumn H Lw S T df hf ij hy hb⟩


open private namedF namedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private Delta.injF Delta.ri from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D01_01
open Specs.JointFoundations.FND02.SymmetricTruth
local notation "v4" => some v3
local notation "v5" => some v4
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))

def goalF : Form (Fin 2) := omegaSet 0 ⊓ (Core.ball 1 (Core.subset v0 (some 0)) ⊓
  ((Core.bex 0 (equipotent (some 1) v0)).not ⊓ (Delta.injF 0 1).not))

theorem goalReal (E : A → A → Prop) (v : Fin 2 → A) :
    satisfies E goalF v ↔ result E (v 0) (v 1) := by
  let _ := interpret E
  simp only [Core.satisfies,goalF,result,Core.omegaSet,Core.inductiveSet,Core.bex,Core.ball,
    Core.empty,Core.successor,Core.subset,Omega.leastInductive,Omega.inductiveSet,Omega.voidSet,
    Omega.nextSet,Omega.incl,setIncl,univClause,existClause,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_not,Formula.realize_sup,memReal,eqReal,realSize,Delta.ri,Option.elim]

def valueF : Form (Fin 3) := Core.eval 0 1 2 ⊓ univ
  ((Core.eval (some 0) (some 1) v0).imp (Core.eq v0 (some 2)))

theorem valueReal (v : Fin 3 → A) :
    @Formula.Realize L A (interpret E) _ valueF v ↔ graphValue E (v 0) (v 1) (v 2) ∧
      ∀ y, graphValue E (v 0) (v 1) y → y = v 2 := by
  let _ := interpret E
  simp only [valueF,Formula.realize_inf,Formula.realize_imp,univClause,realEval,eqReal,Option.elim]

def autoF (P R f : α) := functionGraph f P ⊓ (Cohen.rangeF f P ⊓
  (univ (univ (univ ((Core.eval (↑₃ f) v2 v0).imp ((Core.eval (↑₃ f) v1 v0).imp
    (Core.eq v2 v1))))) ⊓ univ (univ (univ (univ ((Core.eval (↑₄ f) v3 v1).imp
    ((Core.eval (↑₄ f) v2 v0).imp ((Core.eval (↑₄ R) v3 v2).iff (Core.eval (↑₄ R) v1 v0)))))))))

theorem autoReal (P R f : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (autoF P R f) v ↔ Auto E (v P) (v R) (v f) := by
  let _ := interpret E
  simp only [autoF,realGraph,Cohen.rr,Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,
    univClause,realEval,eqReal,Option.elim]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,fun {_ _ _} => c _ _ _,fun {_ _ _ _} => d _ _ _ _⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,@c,@d⟩⟩

def systemF (P R z D F : α) :=
  Cohen.ForceF P R z ⊓ (Core.ball D (autoF (some P) (some R) v0) ⊓
  (subF D ⊓ (exist (Core.mem v0 (some F)) ⊓
  (Core.ball F (Core.subset v0 (some D) ⊓ subF v0) ⊓
  (univ (univ ((Core.mem v1 (↑₂ F)).imp ((Core.subset v1 v0).imp
    ((Core.subset v0 (↑₂ D)).imp ((subF v0).imp (Core.mem v0 (↑₂ F))))))) ⊓
  (univ (univ ((Core.mem v1 (↑₂ F)).imp ((Core.mem v0 (↑₂ F)).imp
    (Core.bex (↑₂ F) (univ ((Core.mem v0 v1).iff (Core.mem v0 v3 ⊓ Core.mem v0 v2))))))) ⊓
  Core.ball D (Core.ball (some F) (Core.bex (↑₂ F) (univ ((Core.mem v0 v1).iff
    (Core.mem v0 (↑₄ D) ⊓ Core.bex v2 (conjF v4 v0 v1))))))))))))

theorem systemReal (P R z D F : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (systemF P R z D F) v ↔
      System E (v P) (v R) (v z) (v D) (v F) := by
  let _ := interpret E
  simp only [systemF,Cohen.rForce,autoReal,subReal,Core.bex,Core.ball,Core.subset,conjF,
    Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,univClause,existClause,memReal,
    realEval,Option.elim]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩

def actionF (c : Rel 1) (P D : α) := Core.ball D (
  univ (exist (mapF c v2 v1 v0 ⊓ univ ((mapF c v3 v2 v0).imp (Core.eq v0 v1)))) ⊓
  univ (univ ((namedF (↑₃ P) v1).imp ((mapF c v2 v1 v0).imp
    (namedF (↑₃ P) v0 ⊓ univ (univ ((Core.eval v2 v1 v0).iff
      (exist (exist (Core.eval v5 v1 v0 ⊓ (mapF c (some v5) v1 v3 ⊓ Core.eval (some v5) v0 v2)))))))))))

theorem actionReal (c : Rel 1) (P D : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (actionF c P D) v ↔
      SymmetricTruth.action E c (v P) (v D) := by
  let _ := interpret E
  simp only [actionF,Core.ball,namedReal,mapReal,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_iff,univClause,existClause,eqReal,memReal,realEval,Option.elim,
    SymmetricTruth.action,translates,total,ExistsUnique]


def familyF (N : Names.Codes) (o z a P y : α) :=
  univ ((Core.mem v0 (some y)).iff (Core.bex (some o) (exist
    (columnF N (↑₃ o) (↑₃ z) (↑₃ a) (↑₃ P) v1 v0 ⊓ Core.pair v0 (↑₃ z) v2))))

theorem familyReal (N : Names.Codes) (o z a P y : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (familyF N o z a P y) v ↔
      family E N (v o) (v z) (v a) (v P) (v y) := by
  let _ := interpret E
  simp only [familyF,family,univClause,Formula.realize_iff,memReal,Core.bex,
    existClause,Formula.realize_inf,columnReal,Hartogs.rp,Option.elim]

def builtF (N : Names.Codes) (c : Rel 1) (o z a P R D F y : α) :=
  univ ((Core.mem v0 (some D)).iff
    (exist (permF (↑₂ o) v0 ⊓ liftF (↑₂ P) v0 v1))) ⊓
  (univ ((Core.mem v0 (some F)).iff
    (Core.subset v0 (some D) ⊓ filterEntryF (some o) (some P) v0)) ⊓
  (systemF P R z D F ⊓
  (univ ((permF (some o) v0).imp (exist (liftF (↑₂ P) v1 v0))) ⊓
  (actionF c P D ⊓
  (Core.ball o (exist (columnF N (↑₂ o) (↑₂ z) (↑₂ a) (↑₂ P) v1 v0 ⊓
    hsF c (↑₂ P) (↑₂ D) (↑₂ F) v0)) ⊓ (familyF N o z a P y ⊓ hsF c P D F y))))))

theorem builtReal (N : Names.Codes) (c : Rel 1) (o z a P R D F y : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (builtF N c o z a P R D F y) v ↔
      built E N c (v o) (v z) (v a) (v P) (v R) (v D) (v F) (v y) := by
  let _ := interpret E
  simp only [builtF,built,univClause,existClause,Formula.realize_iff,Formula.realize_imp,
    Formula.realize_inf,memReal,Core.ball,Core.subset,permReal,liftReal,
    filterEntryReal,systemReal,actionReal,columnReal,hsReal,familyReal,Option.elim,
    groupSet,filterSet,setIncl,SymmetricTruth.action]

def forceAt {n : ℕ} (ψ : Form (Slots (Fin n))) (P R D F p : α) (v : Fin n → α) :=
  Formula.relabel (args P R D F p v) ψ

theorem atReal {n : ℕ} (ψ : Form (Slots (Fin n))) (P R D F p : α) (v : Fin n → α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (forceAt ψ P R D F p v) s ↔
      satisfies E ψ (args (s P) (s R) (s D) (s F) (s p) (s ∘ v)) := by
  let _ := interpret E
  rw [forceAt,Formula.realize_relabel]
  have e : s ∘ args P R D F p v = args (s P) (s R) (s D) (s F) (s p) (s ∘ v) := by
    funext i
    rcases i with _|(_|(_|(_|(_|_)))) <;> rfl
  rw [e]
  rfl


abbrev TestCode := Form (Slots (Fin 3))
abbrev GoalCode := Form (Slots (Fin 2))
def forceVal (E : A → A → Prop) (ψ : TestCode) (P R D F x w y p : A) :=
  satisfies E ψ (args P R D F p ![x,w,y])
def saysF (ψ : TestCode) (P R D F x w y p : α) := forceAt ψ P R D F p ![x,w,y]
theorem saysReal (ψ : TestCode) (P R D F x w y p : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (saysF ψ P R D F x w y p) v ↔
      forceVal E ψ (v P) (v R) (v D) (v F) (v x) (v w) (v y) (v p) := by
  rw [saysF,atReal,forceVal,show v ∘ ![x,w,y] = ![v x,v w,v y] by funext i; fin_cases i <;> rfl]

def compatF (P R p q : α) := Core.bex P (Core.eval (some R) v0 (some p) ⊓ Core.eval (some R) v0 (some q))
def secondF (N : Names.Codes) (ψ : TestCode) (o z a P R D F x w i p : α) :=
  Core.bex o ((Core.eq (some i) v0).not ⊓ exist (exist
    (columnF N (↑₃ o) (↑₃ z) (↑₃ a) (↑₃ P) v2 v1 ⊓
      (Core.mem v0 (↑₃ P) ⊓ (compatF (↑₃ P) (↑₃ R) (↑₃ p) v0 ⊓
        saysF ψ (↑₃ P) (↑₃ R) (↑₃ D) (↑₃ F) (↑₃ x) (↑₃ w) v1 v0)))))

def second (E : A → A → Prop) (N : Names.Codes) (ψ : TestCode) (o z a P R D F x w i p : A) :=
  ∃ j, E j o ∧ i ≠ j ∧ ∃ b q, column E N o z a P j b ∧ E q P ∧
    compatible E P R p q ∧ forceVal E ψ P R D F x w b q

theorem secondReal (N : Names.Codes) (ψ : TestCode) (o z a P R D F x w i p : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (secondF N ψ o z a P R D F x w i p) v ↔
      second E N ψ (v o) (v z) (v a) (v P) (v R) (v D) (v F) (v x) (v w) (v i) (v p) := by
  let _ := interpret E
  simp only [secondF,second,compatF,compatible,stronger,Core.bex,existClause,
    Formula.realize_inf,Formula.realize_not,eqReal,memReal,realEval,columnReal,saysReal,Option.elim,ne_eq]

def testF (N : Names.Codes) (ψ : TestCode) (o z a P R D F x k : α) :=
  univ (univ (univ (univ (univ
    ((mapF N.checkF (↑₅ z) v4 v3).imp ((Core.mem v2 (↑₅ o)).imp
    ((Core.mem v2 (↑₅ k)).not.imp ((columnF N (↑₅ o) (↑₅ z) (↑₅ a) (↑₅ P) v2 v1).imp
    ((Core.mem v0 (↑₅ P)).imp ((saysF ψ (↑₅ P) (↑₅ R) (↑₅ D) (↑₅ F) (↑₅ x) v3 v1 v0).imp
      (secondF N ψ (↑₅ o) (↑₅ z) (↑₅ a) (↑₅ P) (↑₅ R) (↑₅ D) (↑₅ F) (↑₅ x) v3 v2 v0)))))))))))

def tests (E : A → A → Prop) (N : Names.Codes) (ψ : TestCode) (o z a P R D F x k : A) :=
  ∀ u w i y p, check E N z u w → E i o → ¬ E i k → column E N o z a P i y → E p P →
    forceVal E ψ P R D F x w y p → second E N ψ o z a P R D F x w i p

theorem testReal (N : Names.Codes) (ψ : TestCode) (o z a P R D F x k : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (testF N ψ o z a P R D F x k) v ↔
      tests E N ψ (v o) (v z) (v a) (v P) (v R) (v D) (v F) (v x) (v k) := by
  let _ := interpret E
  simp only [testF,tests,univClause,Formula.realize_imp,Formula.realize_not,memReal,
    mapReal,trName,check,columnReal,saysReal,secondReal,Option.elim]

def package (E : A → A → Prop) (N : Names.Codes) (c : Rel 1) (ψ : TestCode)
    (o z a P R D F y w : A) :=
  built E N c o z a P R D F y ∧ check E N z o w ∧ HS E c P D F w ∧
  (∀ u v, check E N z u v → HS E c P D F v) ∧
  (∀ i, E i o → Omega.voidSet E i ∨ ∃ j, E j o ∧ Omega.nextSet E j i) ∧
  ∀ x, HS E c P D F x → ∃ k, E k o ∧ tests E N ψ o z a P R D F x k

def packF (N : Names.Codes) (c : Rel 1) (ψ : TestCode) (o z a P R D F y w : α) :=
  builtF N c o z a P R D F y ⊓ (mapF N.checkF z o w ⊓ (hsF c P D F w ⊓
  (univ (univ ((mapF N.checkF (↑₂ z) v1 v0).imp (hsF c (↑₂ P) (↑₂ D) (↑₂ F) v0))) ⊓
  (Core.ball o (Core.empty v0 ⊔ Core.bex (some o) (Core.successor v0 v1)) ⊓
    univ ((hsF c (some P) (some D) (some F) v0).imp (Core.bex (some o)
      (testF N ψ (↑₂ o) (↑₂ z) (↑₂ a) (↑₂ P) (↑₂ R) (↑₂ D) (↑₂ F) v1 v0)))))))

theorem packReal (N : Names.Codes) (c : Rel 1) (ψ : TestCode) (o z a P R D F y w : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (packF N c ψ o z a P R D F y w) v ↔
      package E N c ψ (v o) (v z) (v a) (v P) (v R) (v D) (v F) (v y) (v w) := by
  let _ := interpret E
  simp only [packF,package,Core.bex,Core.ball,Core.empty,Core.successor,Omega.voidSet,Omega.nextSet,
    univClause,existClause,Formula.realize_inf,Formula.realize_imp,Formula.realize_not,
    Formula.realize_iff,Formula.realize_sup,eqReal,memReal,builtReal,hsReal,mapReal,trName,
    check,testReal,Option.elim]


variable {ψ : TestCode} {C : Atomic.Codes} {w' : A}
theorem packExists (H : modelsZF E) (ac : satisfies E choiceAx default)
    (d : setup E o z a b X B P R) (Lw : laws E N) (cl : Atomic.clauses E C P R)
    (act : ∀ D F, System E P R z D F → SymmetricTruth.action E c P D)
    (code : computes.{w} C c valueF ψ) :
    ∃ D F y w, package E N c ψ o z a P R D F y w := by
  obtain ⟨D,F,gd,fl,S,l⟩ := system E H ac _ _ _ _ _ _ _ _ d
  have T := act D F S
  obtain ⟨m,y,hy,sy⟩ := names E H N Lw c _ _ _ _ _ _ _ _ D F d gd fl S T
  obtain ⟨w,hw,_⟩ := (Lw.2.2.1 z).1 o
  refine ⟨D,F,y,w,⟨gd,fl,S,l,T,m,hy,sy⟩,hw,(checkFixed H S T Lw o w hw).1,
    fun u v h => (checkFixed H S T Lw u v h).1,
    fun i hi => ((omegaOrder E H o d.1.1).2 i hi).2.2.1,?_⟩
  intro x hx
  obtain ⟨s,hs,t⟩ := doubleValue H ac d Lw cl gd fl S T hx valueF
  obtain ⟨k,hk,sub⟩ := boundPart H d.1.1 hs
  refine ⟨k,hk,?_⟩
  intro u v i y p hv hi out hy hp test
  obtain ⟨j,hj,ne,b,q,hb,hq,com,r⟩ := t u v i y p hv hi (mt (sub i) out) hy hp
    ((code E P R D F p ![x,v,y]).mp test)
  exact ⟨j,hj,ne,b,q,hb,hq,com,(code E P R D F q ![x,v,b]).mpr r⟩

theorem setupExists (H : modelsZF E) : ∃ o z a b X B P R, setup E o z a b X B P R := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨t,z,b,X,B,P,R,d⟩ := Cohen.construct H o
  have e : t = o := extSet H fun x => ⟨d.1.2 o ho.1 x,ho.2 t d.1.1 x⟩
  subst t
  exact ⟨o,z,d.2.2.1.choose,b,X,B,P,R,d,d.2.2.1.choose_spec.1⟩

def setupF (o z a b X B P R : α) := Cohen.DataF o o z b X B P R ⊓ Core.successor z a
theorem setupReal (o z a b X B P R : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (setupF o z a b X B P R) v ↔
      setup E (v o) (v z) (v a) (v b) (v X) (v B) (v P) (v R) := by
  let _ := interpret E
  simp only [setupF,setup,Cohen.rData,Core.successor,Omega.nextSet,univClause,
    Formula.realize_inf,Formula.realize_iff,Formula.realize_sup,eqReal,memReal,Option.elim]

def conclusionF (θ : GoalCode) (P R D F y w : α) :=
  Core.ball P (forceAt θ (some P) (some R) (some D) (some F) v0 ![some w,some y])

def conclusion (E : A → A → Prop) (θ : GoalCode) (P R D F y w : A) :=
  ∀ p, E p P → satisfies E θ (args P R D F p ![w,y])

theorem conclReal (θ : GoalCode) (P R D F y w : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (conclusionF θ P R D F y w) v ↔
      conclusion E θ (v P) (v R) (v D) (v F) (v y) (v w) := by
  let _ := interpret E
  simp only [conclusionF,Core.ball,univClause,Formula.realize_imp,memReal,atReal,Option.elim,conclusion]
  apply forall_congr'
  intro p
  have e : (fun i : Option α => i.elim p v) ∘ ![some w,some y] = ![v w,v y] := by
    funext i
    fin_cases i <;> rfl
  erw [e]


def stage (E : A → A → Prop) (N : Names.Codes) (c : Rel 1) (ψ : TestCode) (θ : GoalCode) :=
  (∃ o z a b X B P R, setup E o z a b X B P R) ∧
  ∀ o z a b X B P R, setup E o z a b X B P R →
    ∃ D F y w, package E N c ψ o z a P R D F y w ∧ conclusion E θ P R D F y w

def witnessF (N : Names.Codes) (c : Rel 1) (ψ : TestCode) (θ : GoalCode) (o z a P R : α) :=
  exist (exist (exist (exist
    (packF N c ψ (↑₄ o) (↑₄ z) (↑₄ a) (↑₄ P) (↑₄ R) v3 v2 v1 v0 ⊓
      conclusionF θ (↑₄ P) (↑₄ R) v3 v2 v1 v0))))

theorem witnessReal (N : Names.Codes) (c : Rel 1) (ψ : TestCode) (θ : GoalCode)
    (o z a P R : α) (v : α → A) :
    @Formula.Realize L A (interpret E) α (witnessF N c ψ θ o z a P R) v ↔
      ∃ D F y w, package E N c ψ (v o) (v z) (v a) (v P) (v R) D F y w ∧
        conclusion E θ (v P) (v R) D F y w := by
  let _ := interpret E
  simp only [witnessF,existClause,Formula.realize_inf,packReal,conclReal,Option.elim]

local notation "v6" => some v5
local notation "v7" => some v6
def stageF (N : Names.Codes) (c : Rel 1) (ψ : TestCode) (θ : GoalCode) : Form α :=
  exist (exist (exist (exist (exist (exist (exist (exist
    (setupF v7 v6 v5 v4 v3 v2 v1 v0)))))))) ⊓
  univ (univ (univ (univ (univ (univ (univ (univ
    ((setupF v7 v6 v5 v4 v3 v2 v1 v0).imp (witnessF N c ψ θ v7 v6 v5 v1 v0)))))))))

theorem stageReal (N : Names.Codes) (c : Rel 1) (ψ : TestCode) (θ : GoalCode) (v : α → A) :
    @Formula.Realize L A (interpret E) α (stageF N c ψ θ) v ↔ stage E N c ψ θ := by
  let _ := interpret E
  simp only [stageF,stage,univClause,existClause,Formula.realize_inf,Formula.realize_imp,
    setupReal,witnessReal,Option.elim]

open FormulaTruth ExtensionProof TruthProof ExternalGround
open private ambient buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private graphDown pairDown pairUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open AtomicProof
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private graphIff transfer supp suppReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private uniformLaws prepareTree formulaTruth from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricTruth
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "Vof" M:max => inner Vmem M

theorem supportedStage (law : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop),
      modelsZF E → laws E N)
    (cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, Atomic.clauses E C P R)
    (act : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R z D F, System E P R z D F → SymmetricTruth.action E c P D)
    (code : computes.{u+1} C c valueF ψ) :
    Supported.{u} fun M _ => satisfies (Vof M) choiceAx default → stage (Vof M) N c ψ ⊤ := by
  apply weaken (FormulaTruth.sentence (choiceAx.imp (stageF N c ψ ⊤)) ?_)
  · intro M _ _ h ac
    let _ := interpret (Vof M)
    exact (stageReal _ _ _ _ default).mp (Formula.realize_imp.mp h ac)
  intro A _ E H
  let _ := interpret E
  apply Formula.realize_imp.mpr
  intro ac
  apply (stageReal _ _ _ _ default).mpr
  refine ⟨setupExists H,?_⟩
  intro o z a b X B P R d
  obtain ⟨D,F,y,w,h⟩ := packExists H ac d (law E H) (cl E H P R) (act E H P R z) code
  exact ⟨D,F,y,w,h,fun _ _ => by simp [Core.satisfies]⟩


def truthAt (C : Atomic.Codes) (N : Names.Codes) (c : Rel 1) (M : ZFSet.{u}) [Nonempty ↥M]
    (φ : Form α) :=
  ∀ (P R D F z : ↥M), isForcing Vmem P.val R.val z.val →
    ∀ v : α → ↥M, (∀ i, HS (Vof M) c P D F (v i)) →
    good (Vof M) P R (forced (Vof M) C c P R D F φ v) ∧
    ∀ G, isGeneric Vmem M P.val R.val G →
      (holds N c M P D F G v φ ↔ ∃ p : ↥M, p.val ∈ G ∧ forced (Vof M) C c P R D F φ v p)

structure Ready (C : Atomic.Codes) (N : Names.Codes) (c : Rel 1) (ψ : TestCode)
    (M : ZFSet.{u}) [Nonempty ↥M] : Prop where
  tr : transSet Vmem M
  lw : laws (M := ZFSet.{u}) Vmem N
  ev : evaluations (M := ZFSet.{u}) Vmem N
  localLaw : laws (Vof M) N
  pairs : ∀ s p : ↥M, ∃ u, kuratowski (Vof M) s p u
  abs : absolute Vmem N M
  ext : Specs.JointFoundations.FND02.extensionFacts N M
  code : computes.{u+1} C c valueF ψ
  clauses : ∀ P R z : ↥M, isForcing Vmem P.val R.val z.val → Atomic.clauses (Vof M) C P R
  casesF : truthAt C N c M valueF
  goal : truthAt C N c M goalF
  base : stage (Vof M) N c ψ ⊤
  facts : Cohen.internal (Vof M)

theorem readySupport :
    ∃ (C : Atomic.Codes) (N : Names.Codes) (c : Rel 1) (ψ : TestCode),
      laws (M := ZFSet.{u}) Vmem N ∧ Supported.{u} fun M _ =>
        satisfies (Vof M) choiceAx default → Ready C N c ψ M := by
  obtain ⟨C,_,_,h⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, Atomic.clauses E C P R := fun E H P R => (h E H P R).2.1
  obtain ⟨c,act⟩ := SymmetricTruth.actionExists.{u+1}
  obtain ⟨N,s,k⟩ := JointFoundations.FND02.names.{u+1}
  obtain ⟨lw,ev,ab⟩ := (k Vmem).2 ambient.{u}
  obtain ⟨ψ,code⟩ := SymmetricTruth.codeExists.{u+1} C c valueF
  have atom := FormulaTruth.sentence.{u} (supp C) (fun E H =>
    (suppReal C).mpr fun P R => ⟨cl E H P R,conditionSet H _ P R,conditionSet H _ P R⟩)
  have nm := FormulaTruth.sentence.{u} s (fun E H =>
    (k E).1.mpr ⟨((k E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
  have st := supportedStage.{u} (N := N) (fun E H => ((k E).2 H).1) cl act code
  refine ⟨C,N,c,ψ,lw,?_⟩
  apply weaken (FormulaTruth.join st (FormulaTruth.join Cohen.supportedInternal
    (FormulaTruth.join nm (FormulaTruth.join atom (FormulaTruth.join (FormulaTruth.join (testSupport C.member) (testSupport C.equal))
      (FormulaTruth.join (prepareTree C c (parse valueF)) (prepareTree C c (parse goalF))))))))
  rintro M _ tr ⟨base,co,sat,atEq,law,d,e⟩ ac
  have fa := (suppReal C).mp atEq
  have m := ((k _).1.mp sat).1
  have abs := ab M tr sat
  have ext := buildExtension lw ev M tr m abs
  refine ⟨tr,lw,ev,m,((k _).1.mp sat).2,abs,ext,code,fun P R z pos => (fa P R).1,?_,?_,base ac,co ac⟩
  · intro P R D F z pos v hv
    have pre := FormulaTruth.preorder tr P R z.val pos
    have reg := uniformLaws tr P R pre (fa P R).1 (law.1 P R) (law.2 P R)
    exact ⟨reg _ v _ _,fun G gen => formulaTruth tr fa lw P R D F G pre gen
      (fun x => (m.1 P x).symm.trans (abs.1 P x)) v hv (fun t b => reg _ v t b) valueF d⟩
  · intro P R D F z pos v hv
    have pre := FormulaTruth.preorder tr P R z.val pos
    have reg := uniformLaws tr P R pre (fa P R).1 (law.1 P R) (law.2 P R)
    exact ⟨reg _ v _ _,fun G gen => formulaTruth tr fa lw P R D F G pre gen
      (fun x => (m.1 P x).symm.trans (abs.1 P x)) v hv (fun t b => reg _ v t b) goalF e⟩


open private ExternalGround.num ExternalGround.numInjective ExternalGround.least from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExternalGround
section Actual
variable {M W G : ZFSet.{u}} [Nonempty ↥M]
  {o z a b X B P R D F x y w i j : ↥M}

omit [Nonempty ↥M] in
theorem nextUp (tr : transSet Vmem M) {x y : ↥M} (h : Omega.nextSet (Vof M) x y) :
    y.val = insert x.val x.val := by
  apply ZFSet.ext
  intro t
  rw [ZFSet.mem_insert_iff]
  constructor
  · intro ht
    exact ((h ⟨t,tr _ y.property _ ht⟩).mp ht).elim Or.inr (fun e => Or.inl (congrArg Subtype.val e))
  rintro (rfl|ht)
  · exact (h x).mpr (.inr rfl)
  exact (h ⟨t,tr _ x.property _ ht⟩).mpr (.inl ht)

omit [Nonempty ↥M] in
theorem voidUp (tr : transSet Vmem M) {x : ↥M} (h : Omega.voidSet (Vof M) x) :
    x.val = ∅ :=
  ZFSet.ext fun t => iff_of_false (fun ht => h ⟨t,tr _ x.property _ ht⟩ ht) (ZFSet.notMem_empty _)

omit [Nonempty ↥M] in
theorem indUp (tr : transSet Vmem M) (h : Omega.inductiveSet (Vof M) o) :
    Omega.inductiveSet Vmem o.val := by
  obtain ⟨e,he,k⟩ := h.1
  refine ⟨⟨e.val,he,fun t ht => k ⟨t,tr _ e.property _ ht⟩ ht⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,l⟩ := h.2 ⟨x,tr _ o.property _ hx⟩ hx
  exact ⟨y.val,hy,fun t => by rw [nextUp tr l]; exact ZFSet.mem_insert_iff.trans or_comm⟩

omit [Nonempty ↥M] in
theorem omegaDown (tr : transSet Vmem M) (h : o.val = ZFSet.range ExternalGround.num.{u}) :
    Omega.leastInductive (Vof M) o := by
  have lo : Omega.leastInductive Vmem o.val := h.symm ▸ ExternalGround.least
  refine ⟨⟨?_,?_⟩,fun a ha t ht => lo.2 _ (indUp tr ha) _ ht⟩
  · obtain ⟨z,hz,e⟩ := lo.1.1
    exact ⟨⟨z,tr _ o.property _ hz⟩,hz,fun x => e x.val⟩
  intro x hx
  obtain ⟨y,hy,n⟩ := lo.1.2 x.val hx
  exact ⟨⟨y,tr _ o.property _ hy⟩,hy,fun t => (n t.val).trans (or_congr_right' (fun _ => Subtype.val_inj))⟩

theorem omegaStd (tr : transSet Vmem M) (d : setup (Vof M) o z a b X B P R)
    (pack : package (Vof M) N c ψ o z a P R D F y w) : o.val = ZFSet.range ExternalGround.num.{u} := by
  apply ZFSet.ext
  intro t
  refine ⟨?_,ExternalGround.least.2 _ (indUp tr d.1.1.1) t⟩
  induction t using ZFSet.inductionOn with
  | _ t ih =>
    intro ht
    let x : ↥M := ⟨t,tr _ o.property _ ht⟩
    rcases pack.2.2.2.2.1 x ht with e|⟨j,hj,k⟩
    · exact ZFSet.mem_range.mpr ⟨0,(voidUp tr e).symm⟩
    have l : t = insert j.val j.val := nextUp tr k
    obtain ⟨n,u⟩ := ZFSet.mem_range.mp (ih j.val ((k j).mpr (.inr rfl)) hj)
    exact ZFSet.mem_range.mpr ⟨n+1,by rw [ExternalGround.num,u,l]⟩

theorem numFinite (n : ℕ) : Finite ↥(ExternalGround.num.{u} n) := by
  change Set.Finite (ExternalGround.num.{u} n).toSet
  induction n with
  | zero => exact Set.finite_empty.subset fun x hx => (ZFSet.notMem_empty x hx).elim
  | succ n ih =>
    have e : (ExternalGround.num.{u} (n+1)).toSet = insert (ExternalGround.num n) (ExternalGround.num n).toSet :=
      Set.ext fun _ => ZFSet.mem_insert_iff
    rw [e]
    exact ih.insert _

def symSet (N : Names.Codes) (c : Rel 1) (M : ZFSet.{u}) [Nonempty ↥M] (P D F : ↥M)
    (G W : ZFSet.{u}) := ∀ t, t ∈ W ↔ ∃ x : ↥M, HS (Vof M) c P D F x ∧ val Vmem N G x.val t

variable (rd : Ready C N c ψ M) (d : setup (Vof M) o z a b X B P R)
  (pack : package (Vof M) N c ψ o z a P R D F y w)
  (gen : isGeneric Vmem M P.val R.val G)
include rd

theorem symTrans (sw : symSet N c M P D F G W) : transSet Vmem W := by
  intro t ht u hu
  obtain ⟨x,⟨⟨a,xa,cl⟩,b,xb,k⟩,v⟩ := (sw t).mp ht
  obtain ⟨s,⟨p,_,m⟩,l⟩ := ((rd.lw.2.2.2.2.1 G).2 _ _ v u).mp hu
  obtain ⟨sm,pm,r⟩ := graphDown rd.tr (x := x) m
  refine (sw u).mpr ⟨⟨s,sm⟩,⟨⟨a,?_,cl⟩,b,(k x xb).2 _ _ r,k⟩,l⟩
  obtain ⟨t,ht,e⟩ := r
  obtain ⟨i,hi,j,_,q⟩ := cl x xa t ht
  have eq := (coords ambient (pairUp rd.tr e) (pairUp rd.tr q)).1
  exact (show i = (⟨s,sm⟩ : ↥M) from Subtype.ext eq.symm) ▸ hi

include pack
theorem pos : isForcing Vmem P.val R.val z.val :=
  (groundPoset M rd.tr P R z).mp pack.1.2.2.1.pos

include gen
theorem checkVal {u v : ↥M} (k : check (Vof M) N z u v) : val Vmem N G v.val u.val :=
  (rd.ev.2.2.1 _ _ _ _ (pos rd pack) gen.1).1 _ _ ((rd.abs.2.1 z u v).mp k)

theorem symExists : ∃ W, symSet N c M P D F G W := by
  obtain ⟨U,hu,_⟩ := rd.ext _ _ _ G P.property R.property (pos rd pack) gen.1
  refine ⟨ZFSet.sep (fun t => ∃ x : ↥M, HS (Vof M) c P D F x ∧ val Vmem N G x.val t) U,
    fun t => ZFSet.mem_sep.trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,hx,v⟩
  exact (hu t).mpr ⟨_,x.property,(rd.abs.1 P x).mp ((rd.localLaw.1 P x).mpr hx.1),v⟩

theorem topMem : z.val ∈ G := by
  obtain ⟨p,hp⟩ := gen.1.2.1
  have l := pos rd pack
  exact gen.1.2.2.1 p hp _ l.2.1 (l.2.2 p (gen.1.1 p hp))



def realAt (G o a i t : ZFSet.{u}) := ∀ n, n ∈ t ↔ n ∈ o ∧ ∃ p ∈ G, hasBit Vmem p i n a

omit pack gen in
theorem valMem {t : ZFSet.{u}} (k : val Vmem N G x.val t) (u : ZFSet.{u}) :
    u ∈ t ↔ ∃ s p : ↥M, p.val ∈ G ∧ graphValue (Vof M) x s p ∧ val Vmem N G s.val u := by
  refine ((rd.lw.2.2.2.2.1 G).2 _ _ k u).trans ?_
  constructor
  · rintro ⟨s,⟨p,hp,l⟩,v⟩
    obtain ⟨sm,pm,m⟩ := graphDown rd.tr (x := x) l
    exact ⟨⟨s,sm⟩,⟨p,pm⟩,hp,m,v⟩
  rintro ⟨s,p,hp,l,v⟩
  exact ⟨s.val,⟨p.val,hp,(graphIff rd.tr x s p).mp l⟩,v⟩

theorem colVal {t : ZFSet.{u}} (hx : column (Vof M) N o z a P i x)
    (v : val Vmem N G x.val t) : realAt G o.val a.val i.val t := by
  intro n
  rw [valMem rd v]
  constructor
  · rintro ⟨s,p,hp,⟨u,hu,e⟩,vs⟩
    obtain ⟨m,hm,l,hl,q,_,bit,k⟩ := (hx u).mp hu
    have eq := coords ambient (pairUp rd.tr e) (pairUp rd.tr k)
    have sl : s = l := Subtype.ext eq.1
    have pq : p = q := Subtype.ext eq.2
    subst l q
    have eq := ((rd.lw.2.2.2.2.1 G).1 s.val).unique vs (checkVal rd pack gen hl)
    subst n
    exact ⟨hm,p.val,hp,(Cohen.bitAbs rd.tr p i m a).mp bit⟩
  rintro ⟨hn,p,hp,bit⟩
  let m : ↥M := ⟨n,rd.tr _ o.property _ hn⟩
  let q : ↥M := ⟨p,rd.tr _ P.property _ (gen.1.1 p hp)⟩
  obtain ⟨s,hs,_⟩ := (rd.localLaw.2.2.1 z).1 m
  have k : hasBit (Vof M) q i m a := (Cohen.bitAbs rd.tr q i m a).mpr bit
  have pair : ∃ u, kuratowski (Vof M) s q u := by
    -- Pair existence is needed for the interpretation of the column name.
    exact rd.pairs s q
  obtain ⟨u,e⟩ := pair
  exact ⟨s,q,hp,⟨u,(hx u).mpr ⟨m,hn,s,hs,q,gen.1.1 p hp,k,e⟩,e⟩,checkVal rd pack gen hs⟩

theorem familyVal {Y : ZFSet.{u}} (v : val Vmem N G y.val Y) (t : ZFSet.{u}) :
    t ∈ Y ↔ ∃ i ∈ o.val, realAt G o.val a.val i t := by
  have fam := pack.1.2.2.2.2.2.2.1
  rw [valMem rd v]
  constructor
  · rintro ⟨s,p,_,⟨u,hu,e⟩,vs⟩
    obtain ⟨i,hi,x,hx,k⟩ := (fam u).mp hu
    have eq : s = x := Subtype.ext (coords ambient (pairUp rd.tr e) (pairUp rd.tr k)).1
    subst x
    exact ⟨i.val,hi,colVal rd pack gen hx vs⟩
  rintro ⟨i,hi,r⟩
  let j : ↥M := ⟨i,rd.tr _ o.property _ hi⟩
  obtain ⟨x,hx,_⟩ := pack.1.2.2.2.2.2.1 j hi
  obtain ⟨b,hb,_⟩ := (rd.lw.2.2.2.2.1 G).1 x.val
  have eq : b = t := ZFSet.ext fun n => (colVal rd pack gen hx hb n).trans (r n).symm
  obtain ⟨u,e⟩ := rd.pairs x z
  exact ⟨x,z,topMem rd pack gen,⟨u,(fam u).mpr ⟨j,hi,x,hx,e⟩,e⟩,eq ▸ hb⟩


omit pack in
include d in
theorem distinct {r s t : ZFSet.{u}} (hr : r ∈ o.val) (hs : s ∈ o.val)
    (u : realAt G o.val a.val r t) (v : realAt G o.val a.val s t) : r = s := by
  by_contra ne
  obtain ⟨g,sep,_⟩ := Cohen.unionFacts rd.tr d.1 (rd.facts.2 _ _ _ _ _ _ _ _ d.1) gen
    (g := ZFSet.sUnion G) (fun _ => ZFSet.mem_sUnion)
  obtain ⟨n,hn,l,m,bl,bm,e⟩ := sep r s hr hs ne
  obtain ⟨i,ki,li⟩ := d.1.2.2.1
  have ia : i.val = a.val := (nextUp rd.tr ki).trans (nextUp rd.tr d.2).symm
  have bin {x y} (h : hasBit Vmem (ZFSet.sUnion G) x n y) : y = a.val ∨ y = z.val := by
    obtain ⟨w,_,h⟩ := h
    have hy : y ∈ b.val := g.2 w y h
    rw [nextUp rd.tr li,ia,nextUp rd.tr d.2,voidUp rd.tr d.1.2.1] at hy
    rw [nextUp rd.tr d.2,voidUp rd.tr d.1.2.1]
    simpa only [ZFSet.mem_insert_iff,ZFSet.notMem_empty,or_false] using hy
  have one {x y} (h : hasBit Vmem (ZFSet.sUnion G) x n y) (k : realAt G o.val a.val x t) :
      n ∈ t ↔ y = a.val := by
    obtain ⟨w,f,b,bt,q⟩ := h
    constructor
    · intro h
      obtain ⟨_,p,hp,i,j,m,hm,Z⟩ := (k n).mp h
      obtain rfl := peq ambient f j
      exact single g.1 (x := w) ⟨b,bt,q⟩ ⟨m,ZFSet.mem_sUnion.mpr ⟨p,hp,hm⟩,Z⟩
    intro h
    obtain ⟨p,hp,hb⟩ := ZFSet.mem_sUnion.mp bt
    exact (k n).mpr ⟨hn,p,hp,w,f,b,hb,h ▸ q⟩
  apply e
  by_cases h : n ∈ t
  · exact ((one bl u).mp h).trans ((one bm v).mp h).symm
  exact ((bin bl).resolve_left (mt (one bl u).mpr h)).trans
    ((bin bm).resolve_left (mt (one bm v).mpr h)).symm

include d
theorem externalInj {Y : ZFSet.{u}} (v : val Vmem N G y.val Y) : injectsInto Vmem o.val Y := by
  have ex (i : ↥o.val) : ∃ t ∈ Y, realAt G o.val a.val i.val t := by
    let j : ↥M := ⟨i.val,rd.tr _ o.property _ i.property⟩
    obtain ⟨x,hx,_⟩ := pack.1.2.2.2.2.2.1 j i.property
    obtain ⟨t,ht,_⟩ := (rd.lw.2.2.2.2.1 G).1 x.val
    have h := colVal rd pack gen hx ht
    exact ⟨t,(familyVal rd pack gen v t).mpr ⟨i.val,i.property,h⟩,h⟩
  choose f hf k using ex
  let g := ZFSet.range (fun i : ↥o.val => ZFSet.pair i.val (f i))
  have l (x t) : graphValue Vmem g x t ↔ ∃ i : ↥o.val, i.val = x ∧ f i = t := by
    unfold g; rw [values,ZFSet.mem_range]
    exact exists_congr fun _ => ZFSet.pair_inj
  refine ⟨g,(functions g o.val).mpr ⟨f,rfl⟩,?_,?_⟩
  · intro x t h
    obtain ⟨i,_,rfl⟩ := (l x t).mp h
    exact hf i
  intro x y t h j
  obtain ⟨i,rfl,rfl⟩ := (l x t).mp h
  obtain ⟨r,rfl,e⟩ := (l y _).mp j
  exact distinct rd d gen i.property r.property (k i) (e ▸ k r)
end Actual


section Test
variable {M W G : ZFSet.{u}} [Nonempty ↥M]
  {o z a b X B P R D F x y w i j : ↥M}
  (rd : Ready C N c ψ M) (d : setup (Vof M) o z a b X B P R)
  (pack : package (Vof M) N c ψ o z a P R D F y w)
  (gen : isGeneric Vmem M P.val R.val G)

theorem infiniteGraph {I : ↥W} {Y : ZFSet.{u}} (tr : transSet Vmem W)
    (std : I.val = ZFSet.range ExternalGround.num.{u})
    {Z : ↥W} (e : Z.val = Y) (inj : injectsInto Vmem I.val Y) :
    ¬ ∃ n, (Vof W) n I ∧ sameSize (Vof W) Z n := by
  rintro ⟨n,hn,f,g,r,k⟩
  have nm : n.val ∈ I.val := hn
  rw [std] at nm
  obtain ⟨m,hm⟩ := ZFSet.mem_range.mp nm
  have : Finite ↥n.val := hm ▸ numFinite m
  obtain ⟨a,ga,ra,ja⟩ := inj
  have ev (l : ℕ) : ∃ t : ↥W, (Vof W) t Z ∧ graphValue Vmem a (ExternalGround.num l) t.val := by
    obtain ⟨t,h,_⟩ := ga.1.2 (ExternalGround.num l)
      (show ExternalGround.num l ∈ I.val by rw [std]; exact ZFSet.mem_range.mpr ⟨l,rfl⟩)
    have ht : t ∈ Z.val := e.symm ▸ ra _ _ h
    exact ⟨⟨t,tr _ Z.property _ ht⟩,ht,h⟩
  choose b hb ub using ev
  choose c hc using fun l => (g.1.2 _ (hb l)).exists
  let v : ℕ → ↥n.val := fun l => ⟨(c l).val,(r _).mpr ⟨_,hc l⟩⟩
  have h : Function.Injective v := by
    intro l j eq
    have eq' : c l = c j := Subtype.ext (congrArg (fun x : ↥n.val => x.val) eq)
    have be := k _ _ _ (hc l) (eq'.symm ▸ hc j)
    exact ExternalGround.numInjective (ja _ _ _ (ub l) (be.symm ▸ ub j))
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) (Finite.of_injective v h)

include rd d pack
theorem noDouble [Countable ↥M] {u v s t p q : ↥M}
    (hx : HS (Vof M) c P D F x) (hv : check (Vof M) N z u v)
    (hi : (Vof M) i o) (hj : (Vof M) j o)
    (hs : column (Vof M) N o z a P i s) (ht : column (Vof M) N o z a P j t)
    (hs' : HS (Vof M) c P D F s) (ht' : HS (Vof M) c P D F t)
    (co : compatible (Vof M) P R p q) (hp : (Vof M) p P) (hq : (Vof M) q P)
    (l : forceVal (Vof M) ψ P R D F x v s p) (m : forceVal (Vof M) ψ P R D F x v t q) :
    i = j := by
  obtain ⟨r,hr,rp,rq⟩ := co
  have posP := pos rd pack
  obtain ⟨G,g,rg⟩ := genericThrough M _ _ _ r.val P.property posP hr
  have fg := (transfer rd.tr P R _ G posP g).2.1
  have test (s p : ↥M) (sy : HS (Vof M) c P D F s) (pg : p.val ∈ G)
      (h : forceVal (Vof M) ψ P R D F x v s p) :
      holds N c M P D F G ![x,v,s] valueF := by
    have ns : ∀ k, HS (Vof M) c P D F (![x,v,s] k) := by
      intro k
      fin_cases k
      · exact hx
      · exact pack.2.2.2.1 _ _ hv
      · exact sy
    exact ((rd.casesF P R D F z posP _ ns).2 G g).mpr
      ⟨p,pg,(rd.code _ P R D F p ![x,v,s]).mp h⟩
  obtain ⟨U,hU,f,ef,lf⟩ := test s p hs' (fg.2.2.1 r rg p hp rp) l
  obtain ⟨V,hV,b,eb,lb⟩ := test t q ht' (fg.2.2.1 r rg q hq rq) m
  have e : V = U := ZFSet.ext fun z => (hV z).trans (hU z).symm
  subst V
  have eq0 : b 0 = f 0 := Subtype.ext (((rd.lw.2.2.2.2.1 G).1 x.val).unique (eb 0) (ef 0))
  have eq1 : b 1 = f 1 := Subtype.ext (((rd.lw.2.2.2.2.1 G).1 v.val).unique (eb 1) (ef 1))
  let : Nonempty ↥U := ⟨b 0⟩
  have h := (valueReal b).mp lb
  rw [eq0,eq1] at h
  have eq2 := ((valueReal f).mp lf).2 _ h.1
  have bs := colVal rd pack g hs (ef 2)
  have bt := colVal rd pack g ht (eb 2)
  rw [eq2] at bt
  exact Subtype.ext (distinct rd d g hi hj bs bt)



omit d in
theorem allHS {s : ↥M} (hi : (Vof M) i o) (hs : column (Vof M) N o z a P i s) :
    HS (Vof M) c P D F s := by
  obtain ⟨t,ht,k⟩ := pack.1.2.2.2.2.2.1 i hi
  have e : t = s := by
    apply Subtype.ext
    apply ZFSet.ext
    intro u
    constructor
    · intro h
      let v : ↥M := ⟨u,rd.tr _ t.property _ h⟩
      exact (hs v).mpr ((ht v).mp h)
    intro h
    let v : ↥M := ⟨u,rd.tr _ s.property _ h⟩
    exact (ht v).mpr ((hs v).mp h)
  exact e ▸ k

include gen
theorem noInjection [Countable ↥M] (sw : symSet N c M P D F G W)
    (I Y : ↥W) (e : I.val = o.val) (vy : val Vmem N G y.val Y.val) :
    ¬ injectsInto (Vof W) I Y := by
  let : Nonempty ↥W := ⟨I⟩
  rintro ⟨f,g,r,inj⟩
  obtain ⟨x,hx,vx⟩ := (sw f.val).mp f.property
  obtain ⟨k,hk,test⟩ := pack.2.2.2.2.2 x hx
  have std := omegaStd rd.tr d pack
  have km : k.val ∈ o.val := hk
  rw [std] at km
  obtain ⟨m,hm⟩ := ZFSet.mem_range.mp km
  let : Finite ↥k.val := hm ▸ numFinite m
  have chosen (l : ℕ) : ∃ u : ↥W, u.val = ExternalGround.num l ∧
      ∃ t : ↥W, graphValue (Vof W) f u t ∧ ∃ i : ↥M, (Vof M) i o ∧
        realAt G o.val a.val i.val t.val ∧ (Vof M) i k := by
    have hn : ExternalGround.num.{u} l ∈ I.val := by
      rw [e,std]
      exact ZFSet.mem_range.mpr ⟨l,rfl⟩
    let u : ↥W := ⟨_,symTrans rd sw _ I.property _ hn⟩
    obtain ⟨t,hft,unique⟩ := g.1.2 u hn
    obtain ⟨j,hj,real⟩ := (familyVal rd pack gen vy _).mp (r u t hft)
    let i : ↥M := ⟨j,rd.tr _ o.property _ hj⟩
    refine ⟨u,rfl,t,hft,i,hj,real,?_⟩
    by_contra out
    have uo : u.val ∈ o.val := e ▸ hn
    let a' : ↥M := ⟨u.val,rd.tr _ o.property _ uo⟩
    obtain ⟨v,hv,_⟩ := (rd.localLaw.2.2.1 z).1 a'
    obtain ⟨s,hs,sy⟩ := pack.1.2.2.2.2.2.1 i hj
    obtain ⟨b,hb,_⟩ := (rd.lw.2.2.2.2.1 G).1 s.val
    have bt : b = t.val := ZFSet.ext fun n => (colVal rd pack gen hs hb n).trans (real n).symm
    have vt : val Vmem N G s.val t.val := bt ▸ hb
    have hw : holds N c M P D F G ![x,v,s] valueF := by
      refine ⟨W,sw,![f,u,t],?_,(valueReal _).mpr ⟨hft,unique⟩⟩
      intro j
      fin_cases j
      · exact vx
      · exact checkVal rd pack gen hv
      · exact vt
    have ns : ∀ j, HS (Vof M) c P D F (![x,v,s] j) := by
      intro j
      fin_cases j
      · exact hx
      · exact pack.2.2.2.1 _ _ hv
      · exact sy
    obtain ⟨p,pg,forceP⟩ := ((rd.casesF P R D F z (pos rd pack) _ ns).2 G gen).mp hw
    have hp : (Vof M) p P := gen.1.1 p.val pg
    have fp := (rd.code _ P R D F p ![x,v,s]).mpr forceP
    obtain ⟨j,hj2,ne,b,q,hb,hq,co,fq⟩ := test a' v i s p hv hj out hs hp fp
    exact ne (noDouble rd d pack hx hv hj hj2 hs hb sy (allHS rd pack hj2 hb) co hp hq fp fq)
  choose u hu t ht i hi re ik using chosen
  let idx : ℕ → ↥k.val := fun l => ⟨(i l).val,ik l⟩
  have j : Function.Injective idx := by
    intro l n eq
    have e' : (i l).val = (i n).val := congrArg (fun x : ↥k.val => x.val) eq
    have te : t l = t n := by
      apply Subtype.ext
      apply ZFSet.ext
      intro x
      rw [re l x,re n x,e']
    have ue := inj _ _ _ (ht l) (te.symm ▸ ht n)
    exact ExternalGround.numInjective ((hu l).symm.trans ((congrArg Subtype.val ue).trans (hu n)))
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ) (Finite.of_injective idx j)



theorem countedHolds [Countable ↥M] : holds N c M P D F G ![w,y] goalF := by
  obtain ⟨W,sw⟩ := symExists rd pack gen
  have tr := symTrans rd sw
  have vo := checkVal rd pack gen pack.2.1
  let I : ↥W := ⟨o.val,(sw _).mpr ⟨w,pack.2.2.1,vo⟩⟩
  let : Nonempty ↥W := ⟨I⟩
  obtain ⟨t,vt,_⟩ := (rd.lw.2.2.2.2.1 G).1 y.val
  let Y : ↥W := ⟨t,(sw t).mpr ⟨y,pack.1.2.2.2.2.2.2.2,vt⟩⟩
  have std : I.val = ZFSet.range ExternalGround.num.{u} := omegaStd (M := M) (o := o) rd.tr d pack
  have inj := externalInj rd d pack gen vt
  refine ⟨W,sw,![I,Y],?_,(goalReal (Vof W) ![I,Y]).mpr ?_⟩
  · intro i
    fin_cases i
    · exact vo
    · exact vt
  refine ⟨omegaDown (o := I) tr std,?_,infiniteGraph (I := I) (Z := Y) tr std rfl inj,
    noInjection rd d pack gen sw I Y rfl vt⟩
  intro x hx n hn
  obtain ⟨j,_,r⟩ := (familyVal rd pack gen vt x.val).mp hx
  exact ((r n.val).mp hn).1

omit d gen in
theorem goalTruth :
    good (Vof M) P R (forced (Vof M) C c P R D F goalF ![w,y]) ∧
    ∀ G, isGeneric Vmem M P.val R.val G →
      (holds N c M P D F G ![w,y] goalF ↔
       ∃ p : ↥M, p.val ∈ G ∧ forced (Vof M) C c P R D F goalF ![w,y] p) := by
  apply rd.goal P R D F z (pos rd pack)
  intro i
  fin_cases i
  · exact pack.2.2.1
  · exact pack.1.2.2.2.2.2.2.2

omit d gen pack in
theorem countedStage [Countable ↥M] {θ : GoalCode} (code : computes.{u+1} C c goalF θ) :
    stage (Vof M) N c ψ θ := by
  refine ⟨rd.base.1,?_⟩
  intro o z a b X B P R d
  obtain ⟨D,F,y,w,pack,_⟩ := rd.base.2 _ _ _ _ _ _ _ _ d
  refine ⟨D,F,y,w,pack,?_⟩
  intro p hp
  apply (code _ P R D F p ![w,y]).mpr
  have truth := goalTruth rd pack
  exact (allGenerics rd.tr P R z.val (pos rd pack) _ truth.1 _ truth.2 p hp).mpr
    (fun G g _ => countedHolds rd d pack g)

end Test

theorem forcing : Specs.JointFoundations.FND02.CohenSymmetry.forcing_type.{u} := by
  classical
  obtain ⟨C,N,c,ψ,lw,T,sub,h⟩ := readySupport.{u}
  obtain ⟨θ,code⟩ := SymmetricTruth.codeExists.{u+1} C c goalF
  let S := insert choiceAx T
  have sz : (S : L.Theory) ⊆ ZFC := by
    intro σ hs
    rcases Finset.mem_insert.mp hs with e|e
    · exact .inl e
    exact .inr (sub e)
  have enough (M : ZFSet.{u}) [Nonempty ↥M] (tr : transSet Vmem M)
      (sat : ∀ σ ∈ S, Core.truth (Vof M) σ default) : Ready C N c ψ M :=
    h M tr (fun σ hs => sat σ (Finset.mem_insert_of_mem hs)) (sat choiceAx (Finset.mem_insert_self _ _))
  -- The tuple formula quantifies the entire setup, including D and F.
  -- Thus its collapse test transports the symmetric forcing codes with all parameters.
  have lift := LocalTest.liftTest.{u} S (n := 0) (stageF N c ψ θ) (by
    intro M ground v
    let : Nonempty ↥M := ground.1
    let : Countable ↥M := ground.2.2.1
    exact (stageReal N c ψ θ v).mpr (countedStage (enough M ground.2.1 ground.2.2.2.1) code))
  refine ⟨C,N,c,goalF,θ,S,lw,sz,code,goalReal,?_⟩
  intro M _ tr
  dsimp only
  intro sat
  have rd := enough M tr sat
  have st := (stageReal (E := Vof M) N c ψ θ Fin.elim0).mp (lift.1 M tr sat Fin.elim0)
  refine ⟨rd.localLaw,st.1,?_⟩
  intro o z a b X B P R d
  obtain ⟨D,F,y,w,pack,concl⟩ := st.2 _ _ _ _ _ _ _ _ d
  have po := pos rd pack
  have forceAll (p) (hp : (Vof M) p P) := (code _ P R D F p ![w,y]).mp (concl p hp)
  refine ⟨po,rd.clauses P R z po,D,F,y,w,pack.1,pack.2.1,pack.2.2.1,forceAll,?_⟩
  intro G gen
  obtain ⟨W,sw,v,ev,k⟩ := ((goalTruth rd pack).2 G gen).mpr
    ⟨z,topMem rd pack gen,forceAll z pack.1.2.2.1.pos.2.1⟩
  let : Nonempty ↥W := ⟨v 0⟩
  have e := ((lw.2.2.2.2.1 G).1 w.val).unique (ev 0) (checkVal rd pack gen pack.2.1)
  have vy : val Vmem N G y.val (v 1).val := ev 1
  exact ⟨W,sw,v 0,v 1,e,vy,(goalReal (Vof W) v).mp k,familyVal rd pack gen vy,
    externalInj rd d pack gen vy⟩

end JointFoundations.FND02.CohenSymmetry
