import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Konig
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private memReal eqReal unionSet power graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private buildInjection realSize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

theorem familyRealize : Specs.JointFoundations.FND02.familyRealize_type.{w} := by
  intro M _ E α s i f t
  let _ := interpret E
  simp only [Core.satisfies,Core.cardinalFamily,Core.taggedUnion,Core.dependentProduct,
    Core.initialOrdinal,Core.ball,Core.bex,existClause,univClause,Formula.realize_inf,
    Formula.realize_iff,Formula.realize_imp,Formula.realize_not,memReal,realGraph,
    realEval,Option.elim,realSize,Hartogs.ro,Hartogs.rp,isInitial,isCardinalFamily,
    isTaggedUnion,isDependentProduct,iff_self,and_self]

namespace Konig

variable {I A B S P F : M}

omit [Nonempty M] in
private theorem uniqueVal {f d x y z : M} (hf : graphOn E f d)
    (h : graphValue E f x y) (k : graphValue E f x z) : y = z :=
  (hf.1.2 x ((hf.1.1 x).mpr ⟨y,h⟩)).unique h k

private theorem bound (H : modelsZF E) (A : M) :
    ∃ u, ∀ i a x, graphValue E A i a → E x a → E x u := by
  obtain ⟨r,hr,_⟩ := existsRange E H A
  obtain ⟨u,hu⟩ := unionSet H r
  exact ⟨u,fun i a x h k => (hu x).mpr ⟨a,(hr a).mpr ⟨i,h⟩,k⟩⟩

theorem taggedExists (H : modelsZF E) (ha : graphOn E A I) :
    ∃ S, isTaggedUnion E I A S := by
  obtain ⟨u,hu⟩ := bound H A
  obtain ⟨d,hd,_⟩ := existsProduct E H I u
  let R := fun p => ∃ i, E i I ∧ ∃ a, graphValue E A i a ∧ ∃ x, E x a ∧ kuratowski E i x p
  have spec (p : M) : satisfies E (Core.bex (some 0) (exist
      (Core.eval (↑₃ 1) v1 v0 ⊓ Core.bex v0 (Core.pair v2 v0 (↑₃ v0)))))
      (fun j => j.elim p ![I,A]) ↔ R p := by
    let _ := interpret E
    simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,
      realEval,Hartogs.rp,Option.elim]
    rfl
  obtain ⟨s,hs⟩ := cut H d R _ _ spec
  refine ⟨s,ha,fun p => (hs p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,hi,a,h,x,hx,hp⟩
  exact (hd p).mpr ⟨i,hi,x,hu i a x h hx,hp⟩

theorem productExists (H : modelsZF E) (hb : graphOn E B I) :
    ∃ P, isDependentProduct E I B P := by
  obtain ⟨u,hu⟩ := bound H B
  obtain ⟨d,hd,_⟩ := existsMaps E H I u
  let R := fun g => graphOn E g I ∧ ∀ i, E i I →
    ∃ b, graphValue E B i b ∧ ∃ y, E y b ∧ graphValue E g i y
  have spec (g : M) : satisfies E (functionGraph v0 (some 0) ⊓ Core.ball (some 0)
      (exist (Core.eval (↑₃ 1) v1 v0 ⊓ Core.bex v0 (Core.eval (↑₃ v0) v2 v0))))
      (fun j => j.elim g ![I,B]) ↔ R g := by
    let _ := interpret E
    simp only [Core.satisfies,Core.bex,Core.ball,existClause,univClause,Formula.realize_imp,
      Formula.realize_inf,memReal,realGraph,realEval,Option.elim]
    rfl
  obtain ⟨p,hp⟩ := cut H d R _ _ spec
  refine ⟨p,hb,fun g => (hp g).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨hg,h⟩
  refine (hd g).mpr ⟨hg,?_⟩
  intro z hz
  obtain ⟨i,hi,y,hy⟩ := hg.2 z hz
  obtain ⟨b,k,t,ht,l⟩ := h i hi
  have e := uniqueVal hg (show graphValue E g i y from ⟨z,hz,hy⟩) l
  subst t
  exact ⟨i,hi,y,hu i b y k ht,hy⟩

private theorem graph (H : modelsZF E) (d : M) (R : M → M → Prop)
    {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (spec : ∀ x y, instanceRel E p v x y ↔ R x y)
    (fn : ∀ x, E x d → ∃! y, R x y) :
    ∃! g, graphOn E g d ∧ ∀ x y, graphValue E g x y ↔ E x d ∧ R x y := by
  simp only [← spec] at fn ⊢
  exact exactGraph E H p v d fn

private def entry (E : M → M → Prop) (A i x j y : M) :=
  (j = i ∧ y = x) ∨ (¬ j = i ∧ graphValue E A j y)

private def entryF (A i x j y : α) : Form α :=
  (Core.eq j i ⊓ Core.eq y x) ⊔ ((Core.eq j i).not ⊓ Core.eval A j y)

private theorem entryReal (A i x j y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (entryF A i x j y) s ↔
      entry E (s A) (s i) (s x) (s j) (s y) := by
  let _ := interpret E
  simp only [entryF,entry,Formula.realize_inf,Formula.realize_sup,Formula.realize_not,
    eqReal,realEval]

private def spike (E : M → M → Prop) (I A i x g : M) :=
  graphOn E g I ∧ ∀ j y, graphValue E g j y ↔ E j I ∧ entry E A i x j y

private def spikeF (I A i x g : α) : Form α :=
  functionGraph g I ⊓ univ (univ ((Core.eval (↑₂ g) v1 v0).iff
    (mem v1 (↑₂ I) ⊓ entryF (↑₂ A) (↑₂ i) (↑₂ x) v1 v0)))

private theorem spikeReal (I A i x g : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (spikeF I A i x g) s ↔
      spike E (s I) (s A) (s i) (s x) (s g) := by
  let _ := interpret E
  simp only [spikeF,spike,Formula.realize_inf,univClause,Formula.realize_iff,
    realGraph,realEval,memReal,entryReal,Option.elim]

private theorem spikeExists (H : modelsZF E) (ha : graphOn E A I) (i x : M) :
    ∃! g, spike E I A i x g := by
  apply graph H I (entry E A i x) (entryF (↑₂ 0) (↑₂ 1) (↑₂ 2) v1 v0) ![A,i,x]
  · intro j y
    exact entryReal _ _ _ _ _ _
  intro j hj
  by_cases e : j = i
  · simp [entry,e]
  · simp only [entry,e,false_and,not_false_eq_true,true_and,false_or]
    exact ha.1.2 j hj

private theorem inject (H : modelsZF E) (ha : isCardinalFamily E I A)
    (hb : isCardinalFamily E I B)
    (lt : ∀ i, E i I → ∀ a b, graphValue E A i a → graphValue E B i b → E a b)
    (hs : isTaggedUnion E I A S) (hp : isDependentProduct E I B P) :
    injectsInto E S P := by
  let R := fun p g => ∃ i x, kuratowski E i x p ∧ spike E I A i x g
  let f : Form (Option (Option (Fin 2))) := exist (exist
    (Core.pair v1 v0 (↑₂ v1) ⊓ spikeF (↑₂ (↑₂ 0)) (↑₂ (↑₂ 1)) v1 v0 (↑₂ v0)))
  have spec (p g : M) : instanceRel E f ![I,A] p g ↔ R p g := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,f,existClause,Formula.realize_inf,
      Hartogs.rp,spikeReal,Option.elim]
    rfl
  have unpack {p g} (h : E p S) (r : R p g) :
      ∃ i, E i I ∧ ∃ a, graphValue E A i a ∧ ∃ x, E x a ∧
        kuratowski E i x p ∧ spike E I A i x g := by
    obtain ⟨i,hi,a,k,x,hx,u⟩ := (hs.2 p).mp h
    obtain ⟨j,y,v,t⟩ := r
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i x j y p p u v).mp rfl
    exact ⟨i,hi,a,k,x,hx,u,t⟩
  refine (buildInjection H S P R f ![I,A] spec ?_ ?_ ?_).1
  · intro p h
    obtain ⟨i,_,a,_,x,_,u⟩ := (hs.2 p).mp h
    obtain ⟨g,hg,ug⟩ := spikeExists H ha.1 i x
    refine ⟨g,⟨i,x,u,hg⟩,?_⟩
    rintro t ⟨j,y,v,l⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E H i x j y p p u v).mp rfl
    exact ug t l
  · intro p g h r
    obtain ⟨i,hi,a,k,x,hx,_,t⟩ := unpack h r
    refine (hp.2 g).mpr ⟨t.1,?_⟩
    intro j hj
    obtain ⟨b,l,hb'⟩ := hb.2 j hj
    refine ⟨b,l,?_⟩
    by_cases e : j = i
    · subst j
      exact ⟨x,hb'.1.1 a (lt i hi a b k l) x hx,(t.2 i x).mpr ⟨hi,.inl ⟨rfl,rfl⟩⟩⟩
    obtain ⟨c,m,_⟩ := ha.2 j hj
    exact ⟨c,lt j hj c b m l,(t.2 j c).mpr ⟨hj,.inr ⟨e,m⟩⟩⟩
  · intro p q g h k r s
    obtain ⟨i,hi,a,l,x,hx,u,t⟩ := unpack h r
    obtain ⟨j,_,_,_,y,_,v,w⟩ := unpack k s
    have val := (t.2 i x).mpr ⟨hi,.inl ⟨rfl,rfl⟩⟩
    rcases ((w.2 i x).mp val).2 with e | e
    · exact (pairEquality E H i x j y p q u v).mpr e
    · obtain ⟨c,m,hc⟩ := ha.2 i hi
      have ex := uniqueVal ha.1 e.2 m
      have ea := uniqueVal ha.1 l m
      subst x
      subst a
      exact False.elim (hc.1.2.2.1 c hx hx)

private def least (E : M → M → Prop) (d : M) (Q : M → Prop) (x : M) :=
  E x d ∧ Q x ∧ ∀ z, E z x → ¬ Q z

private theorem minimum (H : modelsZF E) {d : M} (hd : isOrdSet E d) (Q : M → Prop)
    {n : ℕ} (p : Form (Option (Fin n))) (v : Fin n → M)
    (spec : ∀ x, satisfies E p (fun j => j.elim x v) ↔ Q x)
    (hne : ∃ x, E x d ∧ Q x) : ∃! x, least E d Q x := by
  obtain ⟨c,hc⟩ := cut H d Q p v spec
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,m⟩ := hd.2.1 c (fun z h => ((hc z).mp h).1) ⟨x,(hc x).mpr hx⟩
  obtain ⟨yd,q⟩ := (hc y).mp hy
  have miny (z) (h : E z y) (k : Q z) := m z ((hc z).mpr ⟨hd.1 y yd z h,k⟩) h
  refine ⟨y,⟨yd,q,miny⟩,?_⟩
  rintro z ⟨zd,r,l⟩
  rcases hd.2.2.2.1 z zd y yd with e|e|e
  · exact e
  · exact (miny z e r).elim
  · exact (l y e q).elim

private def hit (E : M → M → Prop) (F i x y : M) :=
  ∃ p g, kuratowski E i x p ∧ graphValue E F p g ∧ graphValue E g i y

private def hitF (F i x y : α) : Form α :=
  exist (exist (Core.pair (↑₂ i) (↑₂ x) v1 ⊓
    (Core.eval (↑₂ F) v1 v0 ⊓ Core.eval v0 (↑₂ i) (↑₂ y))))

private theorem hitReal (F i x y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (hitF F i x y) s ↔
      hit E (s F) (s i) (s x) (s y) := by
  let _ := interpret E
  simp only [hitF,hit,existClause,Formula.realize_inf,Hartogs.rp,realEval,Option.elim]

private def missed (E : M → M → Prop) (F i a y : M) :=
  ¬ ∃ x, E x a ∧ hit E F i x y

private def missedF (F i a y : α) : Form α :=
  (Core.bex a (hitF (some F) (some i) v0 (some y))).not

private theorem missedReal (F i a y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (missedF F i a y) s ↔
      missed E (s F) (s i) (s a) (s y) := by
  let _ := interpret E
  simp only [missedF,missed,Core.bex,Formula.realize_not,existClause,Formula.realize_inf,
    memReal,hitReal,Option.elim]

private theorem omitted (H : modelsZF E) {i a b : M} (ha : isInitial E a)
    (hb : isInitial E b) (lt : E a b) (hf : graphOn E F S)
    (into : ∀ p g, graphValue E F p g → graphOn E g I) :
    ∃! y, least E b (missed E F i a) y := by
  apply minimum H hb.1 _ (missedF (some 0) (some 1) (some 2) v0) ![F,i,a]
  · intro y
    exact missedReal _ _ _ _ _
  by_contra h
  let R := fun y x => least E a (fun z => hit E F i z y) x
  let p : Form (Option (Option (Fin 3))) :=
    mem v0 (↑₂ 0) ⊓ (hitF (↑₂ 1) (↑₂ 2) v0 v1 ⊓
      Core.ball v0 (hitF (↑₃ 1) (↑₃ 2) v0 v2).not)
  have spec (y x : M) : instanceRel E p ![a,F,i] y x ↔ R y x := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_not,Formula.realize_inf,memReal,hitReal,Option.elim]
    rfl
  apply hb.2 a lt
  refine cantorBernstein E H b a (buildInjection H b a R p ![a,F,i] spec ?_
    (fun _ _ _ r => r.1) ?_).1 (inclusionInjection H (hb.1.1 a lt))
  · intro y hy
    apply minimum H ha.1 (fun z => hit E F i z y)
      (hitF (some 0) (some 1) v0 (some 2)) ![F,i,y]
    · intro x
      exact hitReal _ _ _ _ _
    exact Classical.byContradiction fun k => h ⟨y,hy,k⟩
  · intro y z x _ _ r t
    obtain ⟨u,g,k,l,m⟩ := r.2.1
    obtain ⟨v,f,d,e,j⟩ := t.2.1
    have eq := (pairExists E H i x).unique k d
    subst v
    have eg := uniqueVal hf l e
    subst f
    exact uniqueVal (into u g l) m j

private def diagonalF (F i a b y : α) : Form α :=
  mem y b ⊓ (missedF F i a y ⊓
    Core.ball y (missedF (some F) (some i) (some a) v0).not)

private theorem diagonalReal (F i a b y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (diagonalF F i a b y) s ↔
      least E (s b) (missed E (s F) (s i) (s a)) (s y) := by
  let _ := interpret E
  simp only [diagonalF,least,Core.ball,univClause,Formula.realize_imp,Formula.realize_not,
    Formula.realize_inf,memReal,missedReal,Option.elim]

private theorem noSurjection (H : modelsZF E) (ha : isCardinalFamily E I A)
    (hb : isCardinalFamily E I B)
    (lt : ∀ i, E i I → ∀ a b, graphValue E A i a → graphValue E B i b → E a b)
    (hs : isTaggedUnion E I A S) (hp : isDependentProduct E I B P) :
    ¬ ∃ F, graphOn E F S ∧ isRange E F P := by
  rintro ⟨F,hf,hr⟩
  have into (p g) (h : graphValue E F p g) :=
    ((hp.2 g).mp ((hr g).mpr ⟨p,h⟩)).1
  let R := fun i y => ∃ a b, graphValue E A i a ∧ graphValue E B i b ∧
    least E b (missed E F i a) y
  let f : Form (Option (Option (Fin 3))) := exist (exist
    (Core.eval (↑₂ (↑₂ 0)) (↑₂ v1) v1 ⊓ (Core.eval (↑₂ (↑₂ 1)) (↑₂ v1) v0 ⊓
      diagonalF (↑₂ (↑₂ 2)) (↑₂ v1) v1 v0 (↑₂ v0))))
  have spec (i y : M) : instanceRel E f ![A,B,F] i y ↔ R i y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,f,existClause,Formula.realize_inf,
      realEval,diagonalReal,Option.elim]
    rfl
  have fn (i) (hi : E i I) : ∃! y, R i y := by
    obtain ⟨a,u,ca⟩ := ha.2 i hi
    obtain ⟨b,v,cb⟩ := hb.2 i hi
    obtain ⟨y,k,l⟩ := omitted H (i := i) ca cb (lt i hi a b u v) hf into
    refine ⟨y,⟨a,b,u,v,k⟩,?_⟩
    rintro z ⟨c,d,r,s,t⟩
    have ec := uniqueVal ha.1 r u
    have ed := uniqueVal hb.1 s v
    subst c
    subst d
    exact l z t
  obtain ⟨g,⟨hg,h⟩,_⟩ := graph H I R f ![A,B,F] spec fn
  have gp : E g P := by
    refine (hp.2 g).mpr ⟨hg,?_⟩
    intro i hi
    obtain ⟨y,hy,_⟩ := fn i hi
    have gy := (h i y).mpr ⟨hi,hy⟩
    obtain ⟨a,b,_,v,k⟩ := hy
    exact ⟨b,v,y,k.1,gy⟩
  obtain ⟨p,fp⟩ := (hr g).mp gp
  obtain ⟨i,hi,a,u,x,hx,k⟩ := (hs.2 p).mp ((hf.1.1 p).mpr ⟨g,fp⟩)
  obtain ⟨y,gy,_⟩ := hg.1.2 i hi
  obtain ⟨c,b,r,_,t⟩ := ((h i y).mp gy).2
  have ec := uniqueVal ha.1 r u
  subst c
  exact t.2.1 ⟨x,hx,p,g,k,fp,gy⟩

end Konig

theorem konig : Specs.JointFoundations.FND02.konig_type.{w} := by
  intro M _ E H ac I A B ha hb lt
  obtain ⟨S,hs⟩ := Konig.taggedExists H ha.1
  obtain ⟨P,hp⟩ := Konig.productExists H hb.1
  have inj := Konig.inject H ha hb lt hs hp
  have ns := Konig.noSurjection H ha hb lt hs hp
  have ap : E A P := by
    refine (hp.2 A).mpr ⟨ha.1,?_⟩
    intro i hi
    obtain ⟨a,u,_⟩ := ha.2 i hi
    obtain ⟨b,v,_⟩ := hb.2 i hi
    exact ⟨b,v,a,lt i hi a b u v,u⟩
  refine ⟨S,P,hs,hp,inj,ns,⟨A,ap⟩,?_,?_⟩
  · intro emptyI
    refine ⟨?_,A,ap,?_⟩
    · intro p h
      obtain ⟨i,hi,_⟩ := (hs.2 p).mp h
      exact emptyI i hi
    intro g h
    have hg := ((hp.2 g).mp h).1
    apply graphExt H hg ha.1
    intro x y
    exact iff_of_false (fun v => emptyI x ((hg.1.1 x).mpr ⟨y,v⟩))
      (fun v => emptyI x ((ha.1.1.1 x).mpr ⟨y,v⟩))
  obtain ⟨k,⟨hk,_⟩,_⟩ := cardinalExists E H ac S
  obtain ⟨l,⟨hl,_⟩,_⟩ := cardinalExists E H ac P
  obtain ⟨le,eq⟩ := cardinalComparison E H S P k l hk hl
  refine ⟨k,l,hk,hl,?_⟩
  rcases le.mp inj with h|h
  · exact h
  obtain ⟨f,hf,r,_⟩ := eq.mpr h
  exact (ns ⟨f,hf,r⟩).elim

end JointFoundations.FND02
