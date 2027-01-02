import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHullSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Absolute
open private extSet graphExt power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private selfCard selfCof realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private mapsTo allMaps initialTwo realInitial realOmegaSet realTwo realMaps realRegular from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private Stage.closure Stage.graphIn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
open private HierarchyProof.closedApp HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
universe u
namespace PC2D1.FND06.DescentHullSizes
open InternalIteration InternalCuts InternalDescentDiagram
variable {M : Type u} {E : M → M → Prop} {o k X S A B : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

variable [Nonempty M]
private theorem regularity (H : modelsZF E) (h : Inaccessible E (fun _ => True) o k) :
    isInitial E k ∧ isCofinality E k k := by
  have bound (a d : M) (hd : E d k) (ha : isCofinalIn E k a) (s : sameSize E a d) : False := by
    obtain ⟨f,g,r,j⟩ := s
    obtain ⟨t,gt,v⟩ := Hartogs.inverse H r j
    have vt (x y) (p : graphValue E t x y) := (g.1.1 y).mpr ⟨x,(v x y).mp p⟩
    obtain ⟨b,hb,_,into⟩ := h.2.2.1 d t hd trivial ⟨gt,fun x y p => ha.2.1 y (vt x y p)⟩
    obtain ⟨y,hy,by'⟩ := ha.2.2 b hb
    obtain ⟨x,hx⟩ := (g.1.1 y).mp hy
    have yb := into x y ((v x y).mpr hx)
    apply h.1.2.2.1 b hb
    rcases by' with e|e
    · exact (ordMember h.1 hb).1 y yb b e
    · subst y
      exact yb
  have i : isInitial E k := ⟨h.1,fun d hd => bound k d hd (selfCof h.1)⟩
  exact ⟨i,⟨k,selfCof h.1,selfCard H i⟩,fun d hd ⟨a,ha,c⟩ => bound a d hd ha c.2.1⟩

private theorem binaryInjection (H : modelsZF E) {d t z w P T : M}
    (ht : twoSet E z w t) (hp : ∀ x, E x P ↔ setIncl E x d)
    (hs : ∀ f, E f T ↔ mapsTo E d t f) : injectsInto E T P := by
  let R (f a : M) := ∀ i, E i a ↔ E i d ∧ graphValue E f i z
  let F : BinaryForm (Fin 2) := Core.univ ((Core.mem v0 v1).iff
    (Core.mem v0 (↑₃ 0) ⊓ Core.eval v2 v0 (↑₃ 1)))
  refine (buildInjection H T P R F ![d,z] ?_ ?_ ?_ ?_).1
  · intro f a
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,F,univClause,Formula.realize_iff,memReal,
      Formula.realize_inf,realEval,Option.elim]
    rfl
  · intro f _
    obtain ⟨a,ha⟩ := cut H d (fun i => graphValue E f i z)
      (Core.eval (some 0) v0 (some 1)) ![f,z] (fun _ => realEval _ _ _ _)
    exact ⟨a,ha,fun b hb => extSet H fun i => (hb i).trans (ha i).symm⟩
  · exact fun f a _ h => (hp a).mpr fun i hi => ((h i).mp hi).1
  · intro f g a hf hg rf rg
    obtain ⟨gf,mf⟩ := (hs f).mp hf
    obtain ⟨gg,mg⟩ := (hs g).mp hg
    apply graphExt H gf gg
    intro i y
    by_cases hi : E i d
    · have eqz : graphValue E f i z ↔ graphValue E g i z :=
        (and_iff_right hi).symm.trans (((rf i).symm.trans (rg i)).trans (and_iff_right hi))
      obtain ⟨m,hm,vm⟩ := mf i hi
      obtain ⟨n,hn,vn⟩ := mg i hi
      have eq : m = n := by
        rcases (ht m).mp hm with rfl|e
        · exact (gg.1.2 i hi).unique (eqz.mp vm) vn
        rcases (ht n).mp hn with rfl|e'
        · exact (gf.1.2 i hi).unique vm (eqz.mpr vn)
        exact e.trans e'.symm
      subst n
      exact ⟨fun v => (gf.1.2 i hi).unique vm v ▸ vn,
        fun v => (gg.1.2 i hi).unique vn v ▸ vm⟩
    · exact iff_of_false (fun v => hi ((gf.1.1 i).mpr ⟨y,v⟩))
        (fun v => hi ((gg.1.1 i).mpr ⟨y,v⟩))

private theorem strong (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ho : Omega.leastInductive E o) (h : Inaccessible E (fun _ => True) o k) :
    Core.satisfies E (Core.stronglyInaccessible ()) (fun _ => k) := by
  obtain ⟨hk,reg⟩ := regularity H h
  let _ := Core.interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Core.strongLimit,
    Core.twoPower,Core.cardinalPow,Core.bex,Core.ball,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,memReal,realRegular,realOmegaSet,realInitial,
    realTwo,realMaps,realCard,Option.elim,and_assoc]
  have sub := hk.1.1 o h.2.1
  refine ⟨hk,⟨o,ho,sub⟩,reg,⟨o,h.2.1,ho⟩,hk,?_⟩
  intro i hi ii
  obtain ⟨z,zw,hz⟩ := ho.1.1
  obtain ⟨w,wo,hw⟩ := ho.1.2 z zw
  obtain ⟨t,wt,ht⟩ := ho.1.2 w wo
  have two : twoSet E z w t := by
    intro x
    rw [ht,hw,or_iff_right (hz x)]
  obtain ⟨T,hT⟩ := allMaps H i t
  obtain ⟨P,hP⟩ := power H i
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists E H ac T
  have no (j : injectsInto E k T) : False := by
    obtain ⟨f,g,r,l⟩ := injectionTrans H j (binaryInjection H two hP hT)
    exact h.2.2.2 i hi ⟨f,trivial,g,fun x y v => (hP y).mp (r x y v),l⟩
  have lt : E m k := by
    rcases (ordinalComparison E H m k cm.1 hk.1).1 with e|e|e
    · exact e
    · exact (no ((cardinalComparison E H k T k m (selfCard H hk) cm).1.mpr (.inr e.symm))).elim
    · exact (no ((cardinalComparison E H k T k m (selfCard H hk) cm).1.mpr (.inl e))).elim
  exact ⟨m,lt,t,⟨w,⟨z,hz,hw⟩,ht⟩,initialTwo H (ordMember hk.1 (sub t wt)) hz hw two,ii,T,hT,cm⟩

omit [Nonempty M] in
private def Rows (e : M → M → Prop) (k X F : M) :=
  graphValue e F k X ∧ (∀ i, e i k → ∃ U, graphValue e F i U) ∧
  ∀ i U, Le e i k → graphValue e F i U →
    (∀ x, e x U → ∃ j W, e j i ∧ graphValue e F j W ∧ setIncl e x W) ∧
    ∀ j W, e j i → graphValue e F j W → setIncl e j W → e j U

private theorem compareRank (H : modelsZF E) (ok : isOrdSet E k) {F : M}
    (rows : Rows E k X F) (r : ClassRec.Rel 0)
    (hr : Rank.ranks E (instanceRel E r Fin.elim0)) :
    setIncl E k X ∧ ∀ x z, E x X → instanceRel E r Fin.elim0 x z → E z k := by
  let P (i : M) := ∀ U, graphValue E F i U → setIncl E i U ∧
    ∀ x z, E x U → instanceRel E r Fin.elim0 x z → E z i
  have step (i) (hi : Le E i k) (ih : ∀ j, E j i → P j) : P i := by
    have oi : isOrdSet E i := hi.elim (ordMember ok) (fun e => e.symm ▸ ok)
    have ik : setIncl E i k := hi.elim (ok.1 i) (fun e => e.symm ▸ (show setIncl E k k from fun _ h => h))
    intro U gu
    obtain ⟨up,down⟩ := rows.2.2 i U hi gu
    constructor
    · intro j hj
      obtain ⟨W,gw⟩ := rows.2.1 j (ik j hj)
      exact down j W hj gw (ih j hj W gw).1
    intro x z hx hz
    obtain ⟨j,W,hj,gw,s⟩ := up x hx
    have oj := ordMember oi hj
    have sub := ((hr.2 x z hz).2.2.2 j oj).mpr
      (fun y hy t ht => (ih j hj W gw).2 y t (s y hy) ht)
    rcases (ordinalComparison E H z j (hr.2 x z hz).1 oj).2.2.2.1.mp sub with e|e
    · exact oi.1 j hj z e
    · exact e.symm ▸ hj
  let T : Form (Option (Fin 1)) :=
    Core.univ ((Core.eval (↑₂ 0) v1 v0).imp (Core.subset v1 v0 ⊓
      Core.univ (Core.univ ((Core.mem v1 v2).imp
        ((HierarchyProof.closedApp r v1 v0).imp (Core.mem v0 v3))))))
  obtain ⟨b,hb⟩ := cut H k (fun i => ¬ P i) T.not ![F] (by
    intro i
    let _ := Core.interpret E
    simp only [Core.satisfies,T,Formula.realize_not,univClause,Formula.realize_imp,realEval,
      Formula.realize_inf,Core.subset,Core.ball,memReal,HierarchyProof.closedReal,Option.elim]
    rfl)
  apply step k (.inr rfl) _ X rows.1
  intro i hi
  by_contra bad
  obtain ⟨j,hj,minj⟩ := ok.2.1 b (fun t ht => ((hb t).mp ht).1) ⟨i,(hb i).mpr ⟨hi,bad⟩⟩
  obtain ⟨jk,nj⟩ := (hb j).mp hj
  apply nj
  apply step j (.inl jk)
  intro t ht
  by_contra nt
  exact minj t ((hb t).mpr ⟨ok.1 j jk t ht,nt⟩) ht

omit [Nonempty M] in
private theorem mapsInto {a b f : M} : mapsTo E a b f ↔ Into E f a b := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g,fun i x v => ?_⟩
    have hi := (g.1.1 i).mpr ⟨x,v⟩
    obtain ⟨y,hy,w⟩ := h i hi
    exact (g.1.2 i hi).unique w v ▸ hy
  · rintro ⟨g,h⟩
    refine ⟨g,fun i hi => ?_⟩
    obtain ⟨x,v⟩ := (g.1.1 i).mp hi
    exact ⟨x,h i x v,v⟩

private theorem constants (H : modelsZF E) (ho : Omega.leastInductive E o)
    {Y : M} (hY : ∀ f, E f Y ↔ Into E f o k) : injectsInto E k Y := by
  let R (x f : M) := graphOn E f o ∧ ∀ i, E i o → graphValue E f i x
  let F : BinaryForm (Fin 1) := Core.functionGraph v0 (↑₂ 0) ⊓
    Core.ball (↑₂ 0) (Core.eval v1 v0 v2)
  refine (buildInjection H k Y R F ![o] ?_ ?_ ?_ ?_).1
  · intro x f
    let _ := Core.interpret E
    simp only [instanceRel,Core.satisfies,F,Formula.realize_inf,realGraph,Core.ball,
      univClause,Formula.realize_imp,memReal,realEval,Option.elim]
    rfl
  · intro x _
    let q : BinaryForm (Fin 1) := Core.eq v0 (↑₂ 0)
    have eq (i y) : instanceRel E q ![x] i y ↔ y = x := by
      let _ := Core.interpret E
      exact eqReal _ _ _
    obtain ⟨f,⟨gf,vf⟩,uf⟩ := exactGraph E H q ![x] o
      (fun i _ => ⟨x,(eq i x).mpr rfl,fun y hy => (eq i y).mp hy⟩)
    refine ⟨f,⟨gf,fun i hi => (vf i x).mpr ⟨hi,(eq i x).mpr rfl⟩⟩,?_⟩
    rintro g ⟨gg,vg⟩
    apply uf g
    refine ⟨gg,fun i y => ⟨fun v => ?_,?_⟩⟩
    · have hi := (gg.1.1 i).mpr ⟨y,v⟩
      exact ⟨hi,(eq i y).mpr ((gg.1.2 i hi).unique v (vg i hi))⟩
    · rintro ⟨hi,hy⟩
      exact (eq i y).mp hy ▸ vg i hi
  · rintro x f hx ⟨g,v⟩
    exact (hY f).mpr (mapsInto.mp ⟨g,fun i hi => ⟨x,hx,v i hi⟩⟩)
  · rintro x y f _ _ ⟨g,v⟩ ⟨_,w⟩
    obtain ⟨i,hi,_⟩ := ho.1.1
    exact (g.1.2 i hi).unique (v i hi) (w i hi)

private theorem ambient (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ho : Omega.leastInductive E o) (h : Inaccessible E (fun _ => True) o k)
    {F : M} (rows : Rows E k X F) :
    sameSize E k X ∧ ∃ Y, (∀ f, E f Y ↔ Into E f o k) ∧ sameSize E k Y := by
  have hi := strong H ac ho h
  obtain ⟨r,q,levels⟩ := cumulativeHierarchy.{u}
  have hh := levels E H Fin.elim0
  obtain ⟨K,hK,c⟩ := Stage.closure H ac (fun _ => k) () hi q Fin.elim0 r hh
  have sz := ((rankSizes E H ac (fun _ => k) () hi q Fin.elim0 _ hh).2 K hK).2
  obtain ⟨kx,ub⟩ := compareRank H h.1 rows r hh.1
  have xK : setIncl E X K := by
    intro x hx
    obtain ⟨z,hz,_⟩ := hh.1.1 x
    exact ((hh.2.2.2.1 k K hK).2.2.2.2.2 x z hz).mpr (ub x z hx hz)
  have squeeze (a) (l : injectsInto E k a) (s : setIncl E a K) :=
    cantorBernstein E H k a l (injectionTrans H (inclusionInjection H s) (sizeInjections H sz.2.1).1)
  obtain ⟨Y,hy⟩ := allMaps H o k
  have hY (f) := (hy f).trans mapsInto
  refine ⟨squeeze X (inclusionInjection H kx) xK,Y,hY,squeeze Y (constants H ho hY) ?_⟩
  intro f hf
  obtain ⟨g,v⟩ := (hY f).mp hf
  exact Stage.graphIn c H (xK o (kx o h.2.1)) g (fun i x t => xK x (kx x (v i x t)))

/- The single sentence transferred through the local theory. The room condition
puts graph entries in A, hence graphs in P(A) and the sequence space in P²(A). -/
private def Natural (e : M → M → Prop) (o : M) :=
  Omega.leastInductive e o ∧ ∀ n, e n o → Omega.voidSet e n ∨
    ∃ i, e i o ∧ Omega.nextSet e i n

private def Room (e : M → M → Prop) (A o k X : M) :=
  e k A ∧ ∀ i y, e i k → (e y X ∨ setIncl e y k ∨ Into e y o k) →
    ∃ p, e p A ∧ kuratowski e i y p

private def Claim (e : M → M → Prop) (A : M) :=
  ∀ o k X F, Natural e o → Inaccessible e (fun _ => True) o k →
    Rows e k X F → Room e A o k X →
    sameSize e k X ∧ ∃ Y, (∀ f, e f Y ↔ Into e f o k) ∧ sameSize e k Y

section Syntax
variable {α : Type}
local notation "↑₄" x:max => some (↑₃ x)
local notation "↑₅" x:max => some (↑₄ x)

private def intoF (f d a : α) :=
  Core.functionGraph f d ⊓ Core.univ (Core.univ
    ((Core.eval (↑₂ f) v1 v0).imp (Core.mem v0 (↑₂ a))))

private def naturalF (o : α) :=
  Core.omegaSet o ⊓ Core.ball o (Core.empty v0 ⊔
    Core.bex (some o) (Core.successor v0 v1))

private def injF (f : α) :=
  Core.univ (Core.univ (Core.univ ((Core.eval (↑₃ f) v2 v0).imp
    ((Core.eval (↑₃ f) v1 v0).imp (Core.eq v2 v1)))))

private def inacF (o k : α) :=
  Core.ordinal k ⊓ (Core.mem o k ⊓
    (Core.univ (Core.univ ((Core.mem v1 (↑₂ k)).imp
      ((intoF v0 v1 (↑₂ k)).imp (Core.bex (↑₂ k) (intoF v1 v2 v0))))) ⊓
    Core.ball k (Core.exist (Core.functionGraph v0 (↑₂ k) ⊓
      (Core.univ (Core.univ ((Core.eval v2 v1 v0).imp (Core.subset v0 v3))) ⊓ injF v0))).not))

private def rowsF (k X F : α) :=
  Core.eval F k X ⊓ (Core.ball k (Core.exist (Core.eval (↑₂ F) v1 v0)) ⊓
    Core.univ (Core.univ (((Core.mem v1 (↑₂ k)) ⊔ Core.eq v1 (↑₂ k)).imp
      ((Core.eval (↑₂ F) v1 v0).imp
        (Core.ball v0 (Core.exist (Core.exist
          (Core.mem v1 (some v3) ⊓ (Core.eval (↑₅ F) v1 v0 ⊓ Core.subset v2 v0)))) ⊓
        Core.univ (Core.univ ((Core.mem v1 v3).imp ((Core.eval (↑₄ F) v1 v0).imp
          ((Core.subset v1 v0).imp (Core.mem v1 v2))))))))))

private def roomF (A o k X : α) :=
  Core.mem k A ⊓ Core.univ (Core.univ ((Core.mem v1 (↑₂ k)).imp
    ((Core.mem v0 (↑₂ X) ⊔ (Core.subset v0 (↑₂ k) ⊔ intoF v0 (↑₂ o) (↑₂ k))).imp
      (Core.bex (↑₂ A) (Core.pair v2 v1 v0)))))

private def resultF (o k X : α) :=
  Core.equipotent k X ⊓ Core.exist
    (Core.univ ((Core.mem v0 v1).iff (intoF v0 (↑₂ o) (↑₂ k))) ⊓ Core.equipotent (some k) v0)

private def claimF (A : α) :=
  Core.univ (Core.univ (Core.univ (Core.univ ((naturalF v3).imp
    ((inacF v3 v2).imp ((rowsF v2 v1 v0).imp
      ((roomF (↑₄ A) v3 v2 v1).imp (resultF v3 v2 v1))))))))

local notation "Real" => @Formula.Realize L M (Core.interpret E) α
private theorem intoReal (f d a : α) (s : α → M) :
    Real (intoF f d a) s ↔ Into E (s f) (s d) (s a) := by
  let _ := Core.interpret E
  simp only [intoF,Formula.realize_inf,realGraph,univClause,Formula.realize_imp,
    realEval,memReal,Option.elim,Into]

omit [Nonempty M] in
private theorem naturalReal (o : α) (s : α → M) :
    Real (naturalF o) s ↔ Natural E (s o) := by
  let _ := Core.interpret E
  simp only [naturalF,Formula.realize_inf,realOmegaSet,Core.ball,Core.empty,Core.bex,
    Core.successor,univClause,existClause,Formula.realize_not,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_sup,eqReal,memReal,Option.elim,Natural,
    Omega.voidSet,Omega.nextSet]

private theorem ordReal (k : α) (s : α → M) :
    Real (Core.ordinal k) s ↔ isOrdSet E (s k) := (ordinalRealize E s k).2.1

private theorem pairReal (x y p : α) (s : α → M) :
    Real (Core.pair x y p) s ↔ kuratowski E (s x) (s y) (s p) := (graphFormulas E s x y p).1

private theorem sizeReal (x y : α) (s : α → M) :
    Real (Core.equipotent x y) s ↔ sameSize E (s x) (s y) := (sizeRealize E s x y).1

private theorem inacReal (o k : α) (s : α → M) :
    Real (inacF o k) s ↔ Inaccessible E (fun _ => True) (s o) (s k) := by
  let _ := Core.interpret E
  simp only [inacF,injF,Formula.realize_inf,ordReal,memReal,Core.ball,Core.bex,
    Core.subset,univClause,existClause,Formula.realize_imp,Formula.realize_not,
    realGraph,realEval,eqReal,intoReal,Option.elim,Inaccessible,setIncl,true_implies,true_and]

private theorem rowsReal (k X F : α) (s : α → M) :
    Real (rowsF k X F) s ↔ Rows E (s k) (s X) (s F) := by
  let _ := Core.interpret E
  simp only [rowsF,Formula.realize_inf,realEval,memReal,Core.ball,Core.subset,
    univClause,existClause,Formula.realize_imp,Formula.realize_sup,eqReal,Option.elim,
    Rows,InternalIteration.Le,setIncl]

private theorem roomReal (A o k X : α) (s : α → M) :
    Real (roomF A o k X) s ↔ Room E (s A) (s o) (s k) (s X) := by
  let _ := Core.interpret E
  simp only [roomF,Formula.realize_inf,memReal,Core.ball,Core.bex,Core.subset,
    univClause,existClause,Formula.realize_imp,Formula.realize_sup,intoReal,pairReal,
    Option.elim,Room,setIncl]

private theorem claimReal (A : α) (s : α → M) :
    Real (claimF A) s ↔ Claim E (s A) := by
  let _ := Core.interpret E
  simp only [claimF,resultF,univClause,Formula.realize_imp,naturalReal,inacReal,rowsReal,
    roomReal,Formula.realize_inf,sizeReal,existClause,Formula.realize_iff,memReal,intoReal,
    Option.elim,Claim]
end Syntax

section Transport
variable {D : Set M} (d : Down E D)
include d
omit [Nonempty M] in
private theorem rowsUp {a x f : D} (r : Rows (sub E D) a x f) :
    Rows E a.val x.val f.val := by
  refine ⟨(valueIff d _ _ _).mp r.1,?_,?_⟩
  · intro i hi
    obtain ⟨U,g⟩ := r.2.1 ⟨i,d _ _ hi a.property⟩ hi
    exact ⟨_,(valueIff d _ _ _).mp g⟩
  intro i U hi g
  obtain ⟨m,n⟩ := valueMem d (f := f) g
  let I : D := ⟨i,m⟩
  let V : D := ⟨U,n⟩
  obtain ⟨up,lo⟩ := r.2.2 I V (hi.imp id (fun e => Subtype.ext e)) ((valueIff d _ _ _).mpr g)
  constructor
  · intro y hy
    obtain ⟨j,W,hj,w,s⟩ := up ⟨y,d _ _ hy n⟩ hy
    exact ⟨_,_,hj,(valueIff d _ _ _).mp w,(inclIff d _ _).mp s⟩
  intro j W hj w s
  obtain ⟨b,c⟩ := valueMem d (f := f) w
  exact lo ⟨j,b⟩ ⟨W,c⟩ hj ((valueIff d _ _ _).mpr w) ((inclIff d _ _).mpr s)

omit [Nonempty M] in
private theorem rangeIff (f x : D) :
    isRange (sub E D) f x ↔ isRange E f.val x.val := by
  constructor
  · intro r y
    constructor
    · intro hy
      obtain ⟨i,v⟩ := (r ⟨y,d _ _ hy x.property⟩).mp hy
      exact ⟨_,(valueIff d _ _ _).mp v⟩
    rintro ⟨i,v⟩
    obtain ⟨a,b⟩ := valueMem d (f := f) v
    exact (r ⟨y,b⟩).mpr ⟨⟨i,a⟩,(valueIff d _ _ _).mpr v⟩
  · intro r y
    constructor
    · intro hy
      obtain ⟨i,v⟩ := (r y.val).mp hy
      exact ⟨⟨i,(valueMem d (f := f) v).1⟩,(valueIff d _ _ _).mpr v⟩
    rintro ⟨i,v⟩
    exact (r y.val).mpr ⟨_,(valueIff d _ _ _).mp v⟩

omit [Nonempty M] in
private theorem injIff (f : D) :
    (∀ i j y, graphValue (sub E D) f i y → graphValue (sub E D) f j y → i = j) ↔
    (∀ i j y, graphValue E f.val i y → graphValue E f.val j y → i = j) := by
  constructor
  · intro l i j y v w
    obtain ⟨a,b⟩ := valueMem d (f := f) v
    exact congrArg Subtype.val (l ⟨i,a⟩ ⟨j,(valueMem d (f := f) w).1⟩ ⟨y,b⟩
      ((valueIff d _ _ _).mpr v) ((valueIff d _ _ _).mpr w))
  · exact fun l i j y v w => Subtype.ext
      (l _ _ _ ((valueIff d _ _ _).mp v) ((valueIff d _ _ _).mp w))

omit [Nonempty M] in
private theorem sizeIff (a x : D) :
    sameSize (sub E D) a x ↔ ∃ f, f ∈ D ∧ graphOn E f a.val ∧ isRange E f x.val ∧
      ∀ i j y, graphValue E f i y → graphValue E f j y → i = j := by
  constructor
  · rintro ⟨f,g,r,l⟩
    exact ⟨_,f.property,(graphIff d _ _).mp g,(rangeIff d _ _).mp r,(injIff d _).mp l⟩
  · rintro ⟨f,b,g,r,l⟩
    exact ⟨⟨f,b⟩,(graphIff d _ _).mpr g,(rangeIff d _ _).mpr r,(injIff d _).mpr l⟩

variable [Nonempty D]
private theorem inacDown (H : modelsZF E) {a t : D}
    (ds : ∀ y ∈ D, E y S) (h : Inaccessible E (fun y => E y S) t.val a.val) :
    Inaccessible (sub E D) (fun _ => True) t a := by
  refine ⟨(ordIff H d a).mpr h.1,h.2.1,?_,?_⟩
  · intro i f hi _ g
    obtain ⟨b,hb,u⟩ := h.2.2.1 i.val f.val hi (ds _ f.property) ((finiteIff d a i f).mp g)
    exact ⟨⟨b,d _ _ hb a.property⟩,hb,(finiteIff d _ i f).mpr u⟩
  · rintro i hi ⟨f,_,g,v,l⟩
    refine h.2.2.2 i.val hi ⟨f.val,ds _ f.property,(graphIff d _ _).mp g,?_,(injIff d f).mp l⟩
    intro j y w
    obtain ⟨m,n⟩ := valueMem d (f := f) w
    exact (inclIff d ⟨y,n⟩ i).mp (v ⟨j,m⟩ _ ((valueIff d _ _ _).mpr w))

omit [Nonempty D] in
private theorem naturalDown (H : modelsZF E) {t : D} (ho : Omega.leastInductive E t.val) :
    Natural (sub E D) t := by
  have next (i j : D) (h : Omega.nextSet E i.val j.val) : Omega.nextSet (sub E D) i j :=
    fun x => (h x.val).trans (or_congr Iff.rfl Subtype.val_inj)
  obtain ⟨z,hz,vz⟩ := ho.1.1
  refine ⟨⟨⟨⟨⟨z,d _ _ hz t.property⟩,hz,fun x => vz x.val⟩,?_⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,hj,n⟩ := ho.1.2 i.val hi
    exact ⟨⟨j,d _ _ hj t.property⟩,hj,next _ _ n⟩
  · intro a ha
    obtain ⟨x,hx,ex⟩ := ha.1
    apply (inclIff d t a).mpr
    apply ho.2
    refine ⟨⟨_,hx,voidUp d ex⟩,?_⟩
    intro i hi
    obtain ⟨j,hj,n⟩ := ha.2 ⟨i,d _ _ hi a.property⟩ hi
    exact ⟨_,hj,nextUp d n⟩
  · intro n hn
    rcases ((omegaOrder E H _ ho).2 n.val hn).2.2.1 with h|⟨i,hi,s⟩
    · exact .inl (fun x => h x.val)
    exact .inr ⟨⟨i,d _ _ hi t.property⟩,hi,next _ _ s⟩
end Transport

private theorem ambientLocal (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default) :
    Local E (fun _ => True) 2 (claimF 0) := by
  intro A B _ _ tower ab
  obtain ⟨P,_,⟨C,_,eq,hp⟩,hb⟩ := tower
  change C = A at eq
  subst C
  have ta : transSet E A := fun x hx => ((hp x).mp (((hb A).mp ab).2 x hx)).2
  have ap : setIncl E A P := fun x hx => (hp x).mpr ⟨trivial,ta x hx⟩
  have pb : setIncl E P B := fun x hx => (hb x).mpr ⟨trivial,fun y hy =>
    ap y (((hp x).mp hx).2 y hy)⟩
  let D : Set M := fun x => E x B
  let a : D := ⟨A,ab⟩
  let _ : Nonempty D := ⟨a⟩
  have d : Down E D := fun x y xy yb => pb x (((hb y).mp yb).2 x xy)
  apply (claimReal (E := sub E D) 0 (fun _ : Fin 1 => a)).mpr
  intro t k X F nat inac rows room
  have ho := omegaUp H d nat.1 nat.2
  have ok := (ordIff H d k).mp inac.1
  have ka : E k.val A := room.1
  have subsetK (y) (h : setIncl E y k.val) : y ∈ D :=
    pb y ((hp y).mpr ⟨trivial,fun i hi => ta _ ka i (h i hi)⟩)
  have graphBound {i f : M} (ik : setIncl E i k.val) (g : graphOn E f i)
      (v : ∀ x y, graphValue E f x y → ∃ Y : D, Y.val = y ∧
        (sub E D Y X ∨ setIncl (sub E D) Y k ∨ Into (sub E D) Y t k)) : E f P := by
    refine (hp f).mpr ⟨trivial,?_⟩
    intro z hz
    obtain ⟨x,hx,y,q⟩ := g.2 z hz
    obtain ⟨Y,rfl,hY⟩ := v x y ⟨z,hz,q⟩
    let I : D := ⟨x,d _ _ (ik x hx) k.property⟩
    obtain ⟨p,pa,pair⟩ := room.2 I Y (ik x hx) hY
    have e : z = p.val := (pairExists E H x Y.val).unique q (pairUp d pair)
    rw [e]
    exact pa
  have graphSmall {i f : M} (ik : setIncl E i k.val) (g : graphOn E f i)
      (v : ∀ x y, graphValue E f x y → setIncl E y k.val) : E f P :=
    graphBound ik g fun x y w =>
      ⟨⟨y,subsetK y (v x y w)⟩,rfl,.inr (.inl ((inclIff d _ _).mpr (v x y w)))⟩
  have hi : Inaccessible E (fun _ => True) t.val k.val := by
    refine ⟨ok,inac.2.1,?_,?_⟩
    · intro i f ik _ g
      let I : D := ⟨i,d _ _ ik k.property⟩
      let G : D := ⟨f,pb f (graphSmall (ok.1 i ik) g.1
        (fun x y w => ok.1 y (g.2 x y w)))⟩
      obtain ⟨b,bk,u⟩ := inac.2.2.1 I G ik trivial ((finiteIff d k I G).mpr g)
      exact ⟨_,bk,(finiteIff d b I G).mp u⟩
    · rintro i ik ⟨f,_,g,v,l⟩
      let I : D := ⟨i,d _ _ ik k.property⟩
      let G : D := ⟨f,pb f (graphSmall (fun _ h => h) g
        (fun x y w z hz => ok.1 i ik z (v x y w z hz)))⟩
      refine inac.2.2.2 I ik ⟨G,trivial,(graphIff d G k).mpr g,?_,(injIff d G).mpr l⟩
      exact fun x y w => (inclIff d y I).mpr (v _ _ ((valueIff d _ _ _).mp w))
  obtain ⟨⟨f,g,r,l⟩,Y,hy,b⟩ := ambient H ac ho hi (rowsUp d rows)
  have seq (s) (u : Into E s t.val k.val) : E s P :=
    graphSmall (ok.1 _ hi.2.1) u.1 (fun i y w => ok.1 y (u.2 i y w))
  let Y' : D := ⟨Y,(hb Y).mpr ⟨trivial,fun s hs => seq s ((hy s).mp hs)⟩⟩
  refine ⟨(sizeIff d k X).mpr ⟨f,pb f (graphBound (fun _ h => h) g ?_),g,r,l⟩,
    Y',fun s => (hy s.val).trans (finiteIff d k t s).symm,?_⟩
  · intro x y w
    have yx := (r y).mpr ⟨x,w⟩
    exact ⟨⟨y,d _ _ yx X.property⟩,rfl,.inl yx⟩
  · obtain ⟨j,gj,rj,lj⟩ := b
    refine (sizeIff d k Y').mpr ⟨j,pb j (graphBound (fun _ h => h) gj ?_),gj,rj,lj⟩
    intro x y w
    have u := (hy y).mp ((rj y).mpr ⟨x,w⟩)
    exact ⟨⟨y,pb y (seq y u)⟩,rfl,.inr (.inr ((finiteIff d k t _).mpr u))⟩

private def PowStep (e : M → M → Prop) (S U V : M) :=
  ∀ x, e x V ↔ e x S ∧ setIncl e x U

omit [Nonempty M] in
private theorem nextPower (ts : transSet E S) (loc : LocalTheory E S)
    (ha : E A S) (ta : transSet E A) :
    ∃ B, E B S ∧ PowStep E S A B ∧ setIncl E A B ∧ transSet E B := by
  obtain ⟨B,hb,p⟩ := loc.1.2 A ha
  have ab : setIncl E A B := fun x hx => (p x).mpr ⟨ts _ ha x hx,ta _ hx⟩
  exact ⟨B,hb,p,ab,fun x hx y hy => ab _ (((p x).mp hx).2 y hy)⟩

omit [Nonempty M] in
private theorem pairBound (ts : transSet E S) (loc : LocalTheory E S)
    {U V W x y : M} (hu : E U S) (p : PowStep E S U V) (q : PowStep E S V W)
    (hx : E x U) (hy : E y U) : ∃ z, E z W ∧ kuratowski E x y z := by
  have two {a b C D : M} (u : E a C) (v : E b C) (cs : E C S) (s : PowStep E S C D) :
      ∃ z, E z D ∧ twoSet E a b z := by
    obtain ⟨z,hz,t⟩ := loc.1.1 a b (ts _ cs a u) (ts _ cs b v)
    refine ⟨z,(s z).mpr ⟨hz,?_⟩,t⟩
    intro i hi
    rcases (t i).mp hi with rfl|rfl
    · exact u
    · exact v
  obtain ⟨a,ha,ta⟩ := two hx hx hu p
  obtain ⟨b,hb,tb⟩ := two hx hy hu p
  obtain ⟨z,hz,tz⟩ := loc.1.1 a b (((p a).mp ha).1) (((p b).mp hb).1)
  refine ⟨z,(q z).mpr ⟨hz,?_⟩,a,ta,b,tb,tz⟩
  intro i hi
  rcases (tz i).mp hi with rfl|rfl
  · exact ha
  · exact hb

private theorem levelRows (H : modelsZF E) (ts : transSet E S) (loc : LocalTheory E S)
    {R U V P : M} (lev : Level E (fun x => E x S) k X) (tr : transSet E R)
    (kr : E k R) (xr : setIncl E X R) (us : E U S) (ru : setIncl E R U)
    (p : PowStep E S R U) (q : PowStep E S U V) (r : PowStep E S V A)
    (s : PowStep E S A P) : ∃ F, E F P ∧ Rows E k X F := by
  obtain ⟨ks,xs,_,b,F,_,fs,n,g,v,rule⟩ := lev
  have xu := (p X).mpr ⟨xs,xr⟩
  have d : Down E {x | E x S} := fun x y h hy => ts y hy x h
  refine ⟨F,(s F).mpr ⟨fs,?_⟩,v,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,Y,h⟩ := g.2 z hz
    have w : graphValue E F i Y := ⟨z,hz,h⟩
    have ys := (valueMem d (f := ⟨F,fs⟩) w).2
    have yu : E i U ∧ E Y U := by
      rcases (n i).mp hi with ik|e
      · have yx := (rule k X v Y).mpr ⟨ys,i,Y,ik,w,fun _ t => t⟩
        exact ⟨ru i (tr k kr i ik),ru Y (xr Y yx)⟩
      · subst i
        have eq := (g.1.2 k hi).unique w v
        exact ⟨ru _ kr,eq.symm ▸ xu⟩
    obtain ⟨z',hz',h'⟩ := pairBound ts loc us q r yu.1 yu.2
    exact (pairExists E H i Y).unique h' h ▸ hz'
  · exact fun i hi => (g.1.1 i).mp ((n i).mpr (.inl hi))
  · intro i Y _ w
    refine ⟨fun x hx => ((rule i Y w x).mp hx).2,?_⟩
    intro j W ji t sj
    exact (rule i Y w j).mpr ⟨(valueMem d (f := ⟨F,fs⟩) t).1,j,W,ji,t,sj⟩

omit [Nonempty M] in
private theorem rowsDown {D : Set M} (d : Down E D) {a x f : D}
    (r : Rows E a.val x.val f.val) : Rows (sub E D) a x f := by
  refine ⟨(valueIff d _ _ _).mpr r.1,?_,?_⟩
  · intro i hi
    obtain ⟨U,g⟩ := r.2.1 i.val hi
    exact ⟨⟨U,(valueMem d (f := f) g).2⟩,(valueIff d _ _ _).mpr g⟩
  intro i U hi g
  obtain ⟨up,lo⟩ := r.2.2 _ _ (hi.imp id (congrArg Subtype.val)) ((valueIff d _ _ _).mp g)
  constructor
  · intro y hy
    obtain ⟨j,W,hj,w,s⟩ := up y.val hy
    obtain ⟨m,n⟩ := valueMem d (f := f) w
    exact ⟨⟨j,m⟩,⟨W,n⟩,hj,(valueIff d _ _ _).mpr w,(inclIff d _ _).mpr s⟩
  exact fun j W hj w s => lo j.val W.val hj ((valueIff d _ _ _).mp w) ((inclIff d _ _).mp s)

/-- Compute both sizes in a bounded part of S. The relative tower starts
three powers above R, so it contains the pairs needed in Room. -/
theorem sizes : Expected.sizes.{u} := by
  intro M _ E Z o ho S k X δ R ts _ loc h lev _ _ lr _ tr cr xr kr _
  have H : modelsZF E := fun σ hσ => Z σ (Set.mem_insert_of_mem _ hσ)
  have ac : Core.satisfies E Core.choiceAx default := Z _ (Set.mem_insert _ _)
  obtain ⟨U,us,p,ru,tu⟩ := nextPower ts loc lr.2.1 tr
  obtain ⟨V,vs,q,uv,tv⟩ := nextPower ts loc us tu
  obtain ⟨A,as',r,va,ta⟩ := nextPower ts loc vs tv
  obtain ⟨P,ps,s,ap,tp⟩ := nextPower ts loc as' ta
  obtain ⟨B,bs,b,pb,tb⟩ := nextPower ts loc ps tp
  have ab := (b A).mpr ⟨as',ap⟩
  have tower : Tower E (fun x => E x S) 2 A B := ⟨P,ps,⟨A,as',rfl,s⟩,b⟩
  have truth := loc.2 2 (claimF 0) (ambientLocal H ac) A B as' bs tower ab
  let D : Set M := fun x => E x B
  let a : D := ⟨A,ab⟩
  let _ : Nonempty D := ⟨a⟩
  have d : Down E D := fun x y hxy hy => tb y hy x hxy
  have ds : ∀ y ∈ D, E y S := ts B bs
  have claim : Claim (sub E D) a := (claimReal (E := sub E D) 0 (fun _ : Fin 1 => a)).mp truth
  have ub : setIncl E U B := fun y hy => pb y (ap y (va y (uv y hy)))
  have rb : setIncl E R B := fun y hy => ub y (ru y hy)
  let K : D := ⟨k,rb k kr⟩
  let T : D := ⟨o,d _ _ h.2.1 K.property⟩
  let L : D := ⟨X,ub _ ((p X).mpr ⟨lev.2.1,xr⟩)⟩
  obtain ⟨F,fp,rows⟩ := levelRows H ts loc lev tr kr xr us ru p q r s
  let G : D := ⟨F,pb F fp⟩
  have seq (f) (v : Into E f o k) : E f R :=
    cr f ⟨v.1,fun i y w => tr k kr y (v.2 i y w)⟩
  have room : Room (sub E D) a T K L := by
    refine ⟨va k (uv k (ru k kr)),?_⟩
    intro i y hi hy
    have yu : E y.val U := by
      rcases hy with hy|hy|hy
      · exact ru _ (xr _ hy)
      · exact (p _).mpr ⟨ds _ y.property,fun z hz => tr k kr z ((inclIff d y K).mp hy z hz)⟩
      · exact ru _ (seq _ ((finiteIff d K T y).mp hy))
    obtain ⟨z,za,hz⟩ := pairBound ts loc us q r (ru i.val (tr k kr i.val hi)) yu
    exact ⟨⟨z,d _ _ za ab⟩,za,pairDown d hz⟩
  obtain ⟨sx,Y,hy,sy⟩ := claim T K L G (naturalDown d H ho)
    (inacDown d H ds h) (rowsDown d rows) room
  have index (y : D) (u : sameSize (sub E D) K y) : Indexed E S k y.val := by
    obtain ⟨f,hf,g,w,l⟩ := (sizeIff d K y).mp u
    exact ⟨f,ds _ hf,g,w,l⟩
  refine ⟨index L sx,Y.val,ds _ Y.property,?_,index Y sy⟩
  intro f
  constructor
  · intro hf
    let f' : D := ⟨f,d _ _ hf Y.property⟩
    exact (finiteIff d K T f').mp ((hy f').mp hf)
  · intro v
    let f' : D := ⟨f,rb _ (seq f v)⟩
    exact (hy f').mpr ((finiteIff d K T f').mpr v)

end PC2D1.FND06.DescentHullSizes
