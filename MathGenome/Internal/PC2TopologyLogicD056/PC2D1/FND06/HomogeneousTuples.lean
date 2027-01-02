import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.HomogeneousTuples
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Measure
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language JointFoundations.FND02
open JointFoundations.FND02.Core
open private graphExt memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private voidEq nextEq closeNext comparable gap naturalFacts cut realEval realGraph realRestr restrOn indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Enumeration.restrictVal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
open private smaller decideSide realInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

universe u
namespace PC2D1.FND06.HomogeneousTuples
variable {V : Type u} [Nonempty V] {E : V → V → Prop} {k U o m n f B A : V}
  {α : Type}

theorem obtainMeasure : Expected.obtainMeasure.{u} := by
  intro V _ E Z k h
  exact Measure.existsNormalMeasure E Z k h

theorem downward : Expected.downward.{u} := by
  rintro V _ E k η X F sub h A ha ⟨i,hi,hc⟩
  exact h A ha ⟨i,sub i hi,hc⟩

private theorem splitZ (Z : SetTheory.models E Core.ZFC) :
    Core.modelsZF E ∧ Core.satisfies E Core.choiceAx default :=
  ⟨fun σ h => Z σ ((memZFC σ).mpr (.inr h)),Z _ ((memZFC _).mpr (.inl rfl))⟩

theorem fullSize : Expected.fullSize.{u} := by
  intro V _ E Z k U mu B hb
  obtain ⟨H,ac⟩ := splitZ Z
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨i,⟨hc,_⟩,_⟩ := cardinalExists E H ac B
  have h : Core.measureCardinality E B i :=
    (sizeRealize E (fun b : Bool => if b then i else B) false true).2.1.mpr hc
  rcases (cardinalComparison E H B k i k hc (selfCard H ik)).1.mp
    (inclusionInjection H (mu.2.1.1.1.1.1.1 B hb)) with hi|rfl
  · exact (measureUniform E H ac k U mu.1 mu.2.1 B ⟨i,hi,h⟩ hb).elim
  · exact h

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))

variable (H : Core.modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
  (mu : Core.normalMeasure E k U)

include H ac mu in
private theorem gather {I : V} (small : Core.sizeBelow E I k)
    {l : ℕ} (p : Form (Option (Option (Fin l)))) (v : Fin l → V)
    (tot : ∀ i, E i I → ∃ b, instanceRel E p v i b)
    (large : ∀ i, E i I → ∀ b, instanceRel E p v i b → E b U) :
    ∃ B, E B U ∧ ∀ i, E i I → ∃ b, instanceRel E p v i b ∧ Core.boolSubset E B b := by
  obtain ⟨g,hg,w⟩ := Los.chooseGraph H ac p v tot
  obtain ⟨R,hr,_⟩ := existsRange E H g
  have sub : Core.boolSubset E R U := by
    intro b hb
    obtain ⟨i,h⟩ := (hr b).mp hb
    have hi := (hg.1.1 i).mpr ⟨b,h⟩
    exact large i hi b (w i hi b h)
  have inj : injectsInto E R I := by
    let q : Form (Option (Option (Fin 1))) := Core.eval (↑₂ 0) v0 v1
    have spec (b i) : instanceRel E q (fun _ => g) b i ↔ graphValue E g i b := by
      let _ := Core.interpret E
      simp only [instanceRel,Core.satisfies,q,realEval,Option.elim]
    obtain ⟨j,hj,s⟩ := Los.chooseGraph H ac q (fun _ => g) (I := R)
      (by simp only [spec]; exact fun b => (hr b).mp)
    have hj' (b i) (h : graphValue E j b i) := (spec b i).mp
      (s b ((hj.1.1 b).mpr ⟨i,h⟩) i h)
    have hi (b i) (h : graphValue E j b i) := (hg.1.1 i).mpr ⟨b,hj' b i h⟩
    exact ⟨j,hj,hi,fun b c i h t => (hg.1.2 i (hi b i h)).unique (hj' b i h) (hj' c i t)⟩
  obtain ⟨i,hi,hc⟩ := small
  have card : isCardOf E I i :=
    (sizeRealize E (fun b : Bool => if b then i else I) false true).2.1.mp hc
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨B,hb,s⟩ := mu.2.1.2 R sub
    (smaller H ac ik hi (injectionTrans H inj (sizeInjections H card.2.1).1))
  refine ⟨B,hb,fun a ha => ?_⟩
  obtain ⟨b,h⟩ := (hg.1.1 a).mp ha
  exact ⟨b,w a ha b h,fun x hx => ((s x).mp hx).2 b ((hr b).mpr ⟨a,h⟩)⟩

-- Normality handles the κ-indexed family. Only earlier indices are imposed.
include H ac mu in
private theorem diagonal (g : graphOn E f k)
    (w : ∀ i, E i k → ∀ b, graphValue E f i b → E b U) :
    ∃ D, E D U ∧ ∀ x, E x D → ∀ i, E i x → ∀ b, graphValue E f i b → E x b := by
  let _ := Core.interpret E
  let p : Form (Option (Option (Fin 1))) :=
    Core.mem v0 v1 ⊓ Core.exist (Core.eval (↑₃ 0) v1 v0 ⊓ (Core.mem v2 v0).not)
  let R (x i : V) := E i x ∧ ∃ b, graphValue E f i b ∧ ¬ E x b
  have sp (x i) : instanceRel E p (fun _ => f) x i ↔ R x i := by
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,
      Formula.realize_not,memReal,realEval,Option.elim,R]
  obtain ⟨D,hd⟩ := cut H k (fun x => ¬ ∃ i, R x i) (Core.exist p).not (fun _ => f)
    (by intro x; simp only [Core.satisfies,Formula.realize_not,existClause,← sp]; rfl)
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  suffices E D U from ⟨D,this,fun x hx i hi b h => Classical.byContradiction fun nb =>
    ((hd x).mp hx).2 ⟨i,hi,b,h,nb⟩⟩
  by_contra hn
  obtain ⟨S,hs,s⟩ := decideSide H mu.2.1.1.1 (fun x hx => ((hd x).mp hx).1) hn
  obtain ⟨j,hj,t⟩ := Los.chooseGraph H ac p (fun _ => f) (I := S) (by
    intro x hx
    obtain ⟨hk,nd⟩ := (s x).mp hx
    simp only [sp]
    exact Classical.byContradiction fun h => nd ((hd x).mpr ⟨hk,h⟩))
  obtain ⟨i,B,hb,r⟩ := mu.2.2 S hs j hj (fun x y hx h => ((sp x y).mp (t x hx y h)).1)
  have bad (x) (hx : E x B) := (sp x i).mp (t x ((r x).mp hx).1 i ((r x).mp hx).2)
  have proper := mu.2.1.1.1.1
  obtain ⟨x,hx⟩ := proper.2 B hb
  have hi := ik.1.1 x (proper.1.1 B hb x hx) i (bad x hx).1
  obtain ⟨b,h,_⟩ := (bad x hx).2
  obtain ⟨d,hu,e⟩ := proper.1.2.2.2 B b hb (w i hi b h)
  obtain ⟨z,hz⟩ := proper.2 d hu
  obtain ⟨zb,zz⟩ := (e z).mp hz
  obtain ⟨c,hc,nn⟩ := (bad z zb).2
  exact nn (((g.1.2 i hi).unique h hc) ▸ zz)

private def tup (m B t : α) : Form α :=
  Core.functionGraph t m ⊓
  (Core.univ (Core.univ ((Core.eval (↑₂ t) v1 v0).imp (Core.mem v0 (↑₂ B)))) ⊓
   Core.univ (Core.univ (Core.univ (Core.univ ((Core.mem v3 v2).imp ((Core.eval (↑₄ t) v3 v1).imp
     ((Core.eval (↑₄ t) v2 v0).imp (Core.mem v0 v1))))))))

private theorem rt (m B t : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (tup m B t) s ↔ tuple E (s m) (s B) (s t) := by
  let _ := Core.interpret E
  simp only [tup,tuple,Formula.realize_inf,univClause,Formula.realize_imp,
    realGraph,realEval,memReal,Option.elim]

private def agrees (E : V → V → Prop) (m B : V) (P : V → Prop) :=
  ∀ r s, tuple E m B r → tuple E m B s → (P r ↔ P s)

private def binary (E : V → V → Prop) (U m : V) :=
  ∀ A, ∃ B, E B U ∧ agrees E m B (fun r => E r A)

private def ag (m B : α) (p : Option (Option α) → Form (Option (Option α))) :=
  Core.univ (Core.univ ((tup (↑₂ m) (↑₂ B) v1).imp ((tup (↑₂ m) (↑₂ B) v0).imp
    ((p v1).iff (p v0)))))

private def sectionOf (E : V → V → Prop) (A n m a r : V) :=
  ∃ t, E t A ∧ graphOn E t m ∧ graphValue E t n a ∧ isRestriction E t n r

private def secF (A n m a r : α) :=
  Core.bex A (Core.functionGraph v0 (some m) ⊓
    (Core.eval v0 (some n) (some a) ⊓ Core.restriction v0 (some n) (some r)))

private theorem rs (A n m a r : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (secF A n m a r) s ↔
    sectionOf E (s A) (s n) (s m) (s a) (s r) := by
  let _ := Core.interpret E
  simp only [secF,sectionOf,Core.bex,Formula.realize_inf,existClause,realRestr,
    realGraph,realEval,memReal,Option.elim]

omit [Nonempty V] in
private theorem enlarge {t C : V} (h : tuple E m B t) (sub : Core.boolSubset E B C) :
    tuple E m C t :=
  ⟨h.1,fun i x v => sub x (h.2.1 i x v),h.2.2⟩

include H mu in
private theorem slice (ih : binary E U n) (A m a : V) :
    ∃ B, E B U ∧ agrees E n B (sectionOf E A n m a) := by
  let _ := Core.interpret E
  obtain ⟨T,hT,_⟩ := existsMaps E H n k
  obtain ⟨S,hS⟩ := cut H T (sectionOf E A n m a)
    (secF (some 0) (some 1) (some 2) (some 3) v0) ![A,n,m,a]
    (by intro r; simp only [Core.satisfies,rs,Option.elim]; rfl)
  obtain ⟨B,hb,u⟩ := ih S
  have spec (r) (hr : tuple E n B r) : E r S ↔ sectionOf E A n m a r := by
    rw [hS, and_iff_right]
    refine (hT r).mpr ⟨hr.1,?_⟩
    intro z hz
    obtain ⟨i,hi,x,hx⟩ := hr.1.2 z hz
    exact ⟨i,hi,x,mu.2.1.1.1.1.1.1 B hb x (hr.2.1 i x ⟨z,hz,hx⟩),hx⟩
  exact ⟨B,hb,fun r s hr hs => (spec r hr).symm.trans ((u r s hr hs).trans (spec s hs))⟩

include H in
private theorem readSlice {a t r : V} (next : Omega.nextSet E n m)
    (g : graphOn E t m) (last : graphValue E t n a) (hr : isRestriction E t n r) :
    E t A ↔ sectionOf E A n m a r := by
  refine ⟨fun h => ⟨t,h,g,last,hr⟩,?_⟩
  rintro ⟨s,hs,gs,ls,rs'⟩
  suffices t = s by rwa [this]
  apply graphExt H g gs
  intro i x
  by_cases hi : E i m
  · rcases (next i).mp hi with h|rfl
    · have e := (Enumeration.restrictVal H hr i x).symm.trans
        (Enumeration.restrictVal H rs' i x)
      simpa only [h,true_and] using e
    · exact ⟨fun v => ((g.1.2 i hi).unique last v) ▸ ls,
        fun v => ((gs.1.2 i hi).unique ls v) ▸ last⟩
  · exact iff_of_false (fun h => hi ((g.1.1 i).mpr ⟨x,h⟩))
      (fun h => hi ((gs.1.1 i).mpr ⟨x,h⟩))

include H ac mu in
private theorem step (next : Omega.nextSet E n m) (ih : binary E U n) : binary E U m := by
  intro A
  let _ := Core.interpret E
  let p : Form (Option (Option (Fin 4))) :=
    Core.mem v0 (↑₂ 0) ⊓ ag (↑₂ 1) v0 (secF (↑₄ 2) (↑₄ 1) (↑₄ 3) v3)
  have sp (a b) : instanceRel E p ![U,n,A,m] a b ↔
      E b U ∧ agrees E n b (sectionOf E A n m a) := by
    simp only [instanceRel,Core.satisfies,p,ag,agrees,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_iff,rt,rs,memReal,Option.elim]
    rfl
  obtain ⟨g,hg,w⟩ := Los.chooseGraph H ac p ![U,n,A,m] (I := k)
    (by simp only [sp]; exact fun a _ => slice H mu ih A m a)
  simp only [sp] at w
  obtain ⟨D,hd,d⟩ := diagonal H ac mu hg (fun i hi b h => (w i hi b h).1)
  let pos (a : V) := ∃ b, graphValue E g a b ∧
    ∃ r, tuple E n b r ∧ sectionOf E A n m a r
  obtain ⟨P,hp⟩ := cut H k pos
    (Core.exist (Core.eval (↑₂ 0) v1 v0 ⊓ Core.exist (tup (↑₃ 1) v1 v0 ⊓
      secF (↑₃ 2) (↑₃ 1) (↑₃ 3) v2 v0))) ![g,n,A,m]
    (by intro a; simp only [Core.satisfies,pos,existClause,Formula.realize_inf,
        realEval,rt,rs,Option.elim]; rfl)
  have fil := mu.2.1.1.1.1.1
  have decide : ∃ C, E C U ∧ ∀ a b, E a C → E b C → (pos a ↔ pos b) := by
    by_cases h : E P U
    · exact ⟨P,h,fun a b ha hb => iff_of_true ((hp a).mp ha).2 ((hp b).mp hb).2⟩
    obtain ⟨C,hc,q⟩ := decideSide H mu.2.1.1.1 (fun x hx => ((hp x).mp hx).1) h
    have neg (x) (hx : E x C) : ¬ pos x :=
      fun t => ((q x).mp hx).2 ((hp x).mpr ⟨((q x).mp hx).1,t⟩)
    exact ⟨C,hc,fun a b ha hb => iff_of_false (neg a ha) (neg b hb)⟩
  obtain ⟨C,hc,c⟩ := decide
  obtain ⟨B,hb,e⟩ := fil.2.2.2 D C hd hc
  have read (t) (ht : tuple E m B t) : ∃ a, E a C ∧ (E t A ↔ pos a) := by
    obtain ⟨a,ha⟩ := (ht.1.1.1 n).mp ((next n).mpr (.inr rfl))
    have ab := ht.2.1 n a ha
    have ak := fil.1 B hb a ab
    obtain ⟨b,h⟩ := (hg.1.1 a).mp ak
    obtain ⟨r,hr,_⟩ := existsRestriction E H t n
    have tr : tuple E n b r := by
      refine ⟨restrOn H ht.1 (fun i hi => (next i).mpr (.inl hi)) hr,?_,?_⟩
      · intro i x v
        obtain ⟨hi,v'⟩ := (Enumeration.restrictVal H hr i x).mp v
        exact d x ((e x).mp (ht.2.1 i x v')).1 a (ht.2.2 i n x a hi v' ha) b h
      · intro i j x y lt v u
        exact ht.2.2 i j x y lt ((Enumeration.restrictVal H hr i x).mp v).2
          ((Enumeration.restrictVal H hr j y).mp u).2
    refine ⟨a,((e a).mp ab).2,(readSlice H next ht.1 ha hr).trans
      ⟨fun u => ⟨b,h,r,tr,u⟩,?_⟩⟩
    rintro ⟨b',h',s,ts,u⟩
    obtain rfl := (hg.1.2 a ak).unique h h'
    exact ((w a ak b h).2 s r ts tr).mp u
  refine ⟨B,hb,fun t s ht hs => ?_⟩
  obtain ⟨a,ha,u⟩ := read t ht
  obtain ⟨b,hh,v⟩ := read s hs
  exact u.trans ((c a b ha hh).trans v.symm)

include H ac mu in
private theorem binaryAll (ho : Omega.leastInductive E o) :
    ∀ m, E m o → binary E U m := by
  let _ := Core.interpret E
  refine indBy H ho (binary E U)
    (Core.univ (Core.bex (↑₂ 0) (ag v2 v0 (fun r => Core.mem r v3)))) ![U] ?_ ?_
    (fun _ _ _ h => step H ac mu h)
  · intro m
    simp only [Core.satisfies,Core.bex,ag,agrees,binary,univClause,existClause,
      Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,rt,memReal,Option.elim]
    rfl
  · intro z hz A
    refine ⟨k,mu.2.1.1.1.1.1.2.1,fun t s ht hs => ?_⟩
    have h : t = s := graphExt H ht.1 hs.1 fun i x => iff_of_false
      (fun v => hz i ((ht.1.1.1 i).mpr ⟨x,v⟩))
      (fun v => hz i ((hs.1.1.1 i).mpr ⟨x,v⟩))
    rw [h]

include H ac mu in
private theorem fiberTest (ho : Omega.leastInductive E o) (hm : E m o) (f c : V) :
    ∃ B, E B U ∧ agrees E m B (fun t => graphValue E f t c) := by
  let _ := Core.interpret E
  obtain ⟨D,hd,_⟩ := existsDomain E H f
  obtain ⟨S,hs⟩ := cut H D (fun t => graphValue E f t c)
    (Core.eval (some 0) v0 (some 1)) ![f,c]
    (by intro t; simp only [Core.satisfies,realEval,Option.elim]; rfl)
  have h (t) : E t S ↔ graphValue E f t c :=
    (hs t).trans (and_iff_right_of_imp fun v => (hd t).mpr ⟨c,v⟩)
  obtain ⟨B,hb,b⟩ := binaryAll H ac mu ho m hm S
  exact ⟨B,hb,fun t s ht hs' => (h t).symm.trans ((b t s ht hs').trans (h s))⟩

theorem single : Expected.single.{u} := by
  intro V _ E Z k U mu o ho m hm C small f col
  obtain ⟨H,ac⟩ := splitZ Z
  let _ := Core.interpret E
  let p : Form (Option (Option (Fin 3))) :=
    Core.mem v0 (↑₂ 0) ⊓ ag (↑₂ 1) v0 (fun r => Core.eval (↑₄ 2) r v3)
  have sp (c b) : instanceRel E p ![U,m,f] c b ↔ E b U ∧
      agrees E m b (fun r => graphValue E f r c) := by
    simp only [instanceRel,Core.satisfies,p,ag,agrees,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_iff,rt,realEval,memReal,Option.elim]
    rfl
  obtain ⟨B,hb,w⟩ := gather H ac mu small p ![U,m,f]
    (by simp only [sp]; exact fun c _ => fiberTest H ac mu ho hm f c)
    (fun c _ b h => ((sp c b).mp h).1)
  refine ⟨B,hb,?_⟩
  intro t s c d ht hs hc h hd v
  obtain ⟨b,r,sub⟩ := w c hc
  have q := (((sp c b).mp r).2 t s (enlarge ht sub) (enlarge hs sub)).mp h
  exact (col s (enlarge hs (mu.2.1.1.1.1.1.1 B hb))).unique ⟨hc,q⟩ ⟨hd,v⟩

private def constF (m B C f : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ ((tup (↑₄ m) (↑₄ B) v3).imp
    ((tup (↑₄ m) (↑₄ B) v2).imp ((Core.mem v1 (↑₄ C)).imp
    ((Core.eval (↑₄ f) v3 v1).imp ((Core.mem v0 (↑₄ C)).imp
    ((Core.eval (↑₄ f) v2 v0).imp (Core.eq v1 v0))))))))))

private theorem rc (m B C f : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (constF m B C f) s ↔
      constantOn E (s m) (s B) (s C) (s f) := by
  let _ := Core.interpret E
  simp only [constF,constantOn,univClause,Formula.realize_imp,rt,memReal,
    realEval,eqReal,Option.elim]

theorem simultaneous : Expected.simultaneous.{u} := by
  intro V _ E Z k U mu o ho I small M D F gm gd gf tests
  obtain ⟨H,ac⟩ := splitZ Z
  let _ := Core.interpret E
  let p : Form (Option (Option (Fin 4))) :=
    Core.mem v0 (↑₂ 0) ⊓ Core.univ (Core.univ (Core.univ ((Core.eval (↑₅ 1) (some v3) v2).imp
      ((Core.eval (↑₅ 2) (some v3) v1).imp ((Core.eval (↑₅ 3) (some v3) v0).imp
        (constF v2 v3 v1 v0))))))
  have sp (i b) : instanceRel E p ![U,M,D,F] i b ↔ E b U ∧
      ∀ m C f, graphValue E M i m → graphValue E D i C → graphValue E F i f →
        constantOn E m b C f := by
    simp only [instanceRel,Core.satisfies,p,univClause,Formula.realize_inf,
      Formula.realize_imp,rc,realEval,memReal,Option.elim]
    rfl
  have tot (i) (hi : E i I) : ∃ b, instanceRel E p ![U,M,D,F] i b := by
    obtain ⟨m,hm,um⟩ := gm.1.2 i hi
    obtain ⟨C,hc,uc⟩ := gd.1.2 i hi
    obtain ⟨f,hf,uf⟩ := gf.1.2 i hi
    obtain ⟨mo,sc,col⟩ := tests i hi m C f hm hc hf
    obtain ⟨b,hb,h⟩ := single E Z k U mu o ho m mo C sc f col
    refine ⟨b,(sp i b).mpr ⟨hb,?_⟩⟩
    intro n A g hn ha hg
    rwa [um n hn,uc A ha,uf g hg]
  obtain ⟨B,hb,w⟩ := gather H ac mu small p ![U,M,D,F] tot
    (fun i _ b h => ((sp i b).mp h).1)
  refine ⟨B,hb,?_⟩
  intro i hi m C f hm hc hf t s c d ht hs
  obtain ⟨b,h,sub⟩ := w i hi
  exact ((sp i b).mp h).2 m C f hm hc hf t s c d (enlarge ht sub) (enlarge hs sub)

namespace Increasing

private def tup (m B t : α) : Form α :=
  Core.functionGraph t m ⊓
  (Core.univ (Core.univ ((Core.eval (↑₂ t) v1 v0).imp (Core.mem v0 (↑₂ B)))) ⊓
   Core.univ (Core.univ (Core.univ (Core.univ ((Core.mem v3 v2).imp ((Core.eval (↑₄ t) v3 v1).imp
     ((Core.eval (↑₄ t) v2 v0).imp (Core.mem v1 v0))))))))

private theorem rt (m B t : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (tup m B t) s ↔ tuple E (s m) (s B) (s t) := by
  let _ := Core.interpret E
  simp only [tup,tuple,Formula.realize_inf,univClause,Formula.realize_imp,
    realGraph,realEval,memReal,Option.elim]

private def agrees (E : V → V → Prop) (m B : V) (P : V → Prop) :=
  ∀ r s, tuple E m B r → tuple E m B s → (P r ↔ P s)

private def binary (E : V → V → Prop) (U m : V) :=
  ∀ A, ∃ B, E B U ∧ agrees E m B (fun r => E r A)

private def ag (m B : α) (p : Option (Option α) → Form (Option (Option α))) :=
  Core.univ (Core.univ ((tup (↑₂ m) (↑₂ B) v1).imp ((tup (↑₂ m) (↑₂ B) v0).imp
    ((p v1).iff (p v0)))))

-- Fix the first (least) entry. The other coordinates are indexed by
-- successors, so that the inductive hypothesis applies to their tail.
private def tailRel (E : V → V → Prop) (t r : V) :=
  ∀ i x, graphValue E r i x → ∃ j, Omega.nextSet E i j ∧ graphValue E t j x

private def sectionOf (E : V → V → Prop) (A _n m a r : V) :=
  ∃ t, E t A ∧ graphOn E t m ∧
    (∃ z, Omega.voidSet E z ∧ graphValue E t z a) ∧ tailRel E t r

private def secF (A _n m a r : α) :=
  Core.bex A (Core.functionGraph v0 (some m) ⊓
    (Core.exist (Core.empty v0 ⊓ Core.eval v1 v0 (↑₂ a)) ⊓
      Core.univ (Core.univ ((Core.eval (↑₃ r) v1 v0).imp
        (Core.exist (Core.successor v2 v0 ⊓ Core.eval v3 v0 v1))))))

private theorem rs (A n m a r : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (secF A n m a r) s ↔
    sectionOf E (s A) (s n) (s m) (s a) (s r) := by
  let _ := Core.interpret E
  simp only [secF,sectionOf,tailRel,Core.bex,Core.empty,Core.successor,
    Omega.voidSet,Omega.nextSet,Formula.realize_inf,existClause,univClause,
    Formula.realize_imp,Formula.realize_iff,Formula.realize_not,
    Formula.realize_sup,realGraph,realEval,memReal,eqReal,Option.elim]

omit [Nonempty V] in
private theorem enlarge {t C : V} (h : tuple E m B t) (sub : Core.boolSubset E B C) :
    tuple E m C t :=
  ⟨h.1,fun i x v => sub x (h.2.1 i x v),h.2.2⟩

include H mu in
private theorem slice (ih : binary E U n) (A m a : V) :
    ∃ B, E B U ∧ agrees E n B (sectionOf E A n m a) := by
  let _ := Core.interpret E
  obtain ⟨T,hT,_⟩ := existsMaps E H n k
  obtain ⟨S,hS⟩ := cut H T (sectionOf E A n m a)
    (secF (some 0) (some 1) (some 2) (some 3) v0) ![A,n,m,a]
    (by intro r; simp only [Core.satisfies,rs,Option.elim]; rfl)
  obtain ⟨B,hb,u⟩ := ih S
  have spec (r) (hr : tuple E n B r) : E r S ↔ sectionOf E A n m a r := by
    rw [hS, and_iff_right]
    refine (hT r).mpr ⟨hr.1,?_⟩
    intro z hz
    obtain ⟨i,hi,x,hx⟩ := hr.1.2 z hz
    exact ⟨i,hi,x,mu.2.1.1.1.1.1.1 B hb x (hr.2.1 i x ⟨z,hz,hx⟩),hx⟩
  exact ⟨B,hb,fun r s hr hs => (spec r hr).symm.trans ((u r s hr hs).trans (spec s hs))⟩

include H in
private theorem readSlice {a t r z : V} (ho : Omega.leastInductive E o)
    (hn : E n o) (next : Omega.nextSet E n m)
    (g : graphOn E t m) (hz : Omega.voidSet E z) (first : graphValue E t z a)
    (gr : graphOn E r n) (tail : tailRel E t r) :
    E t A ↔ sectionOf E A n m a r := by
  refine ⟨fun h => ⟨t,h,g,⟨z,hz,first⟩,tail⟩,?_⟩
  rintro ⟨s,hs,gs,⟨w,hw,fs⟩,ts⟩
  suffices t = s by rwa [this]
  apply graphExt H g gs
  intro i x
  by_cases hi : E i m
  · have io := (naturalFacts H ho m (closeNext H ho.1 hn next)).1 i hi
    have shared : ∃ y, graphValue E t i y ∧ graphValue E s i y := by
      rcases (naturalFacts H ho i io).2.2 with e|⟨j,_,hj⟩
      · exact ⟨a,voidEq H hz e ▸ first,voidEq H hw e ▸ fs⟩
      have ji := (hj j).mpr (.inr rfl)
      have jn : E j n := by
        rcases (next i).mp hi with h|rfl
        · exact (naturalFacts H ho n hn).2.1 i h j ji
        · exact ji
      obtain ⟨y,hy⟩ := (gr.1.1 j).mp jn
      obtain ⟨u,hu,vu⟩ := tail j y hy
      obtain ⟨v,hv,vv⟩ := ts j y hy
      exact ⟨y,nextEq H hu hj ▸ vu,nextEq H hv hj ▸ vv⟩
    obtain ⟨y,ht,hs'⟩ := shared
    exact ⟨fun v => ((g.1.2 i hi).unique ht v) ▸ hs',
      fun v => ((gs.1.2 i hi).unique hs' v) ▸ ht⟩
  · exact iff_of_false (fun h => hi ((g.1.1 i).mpr ⟨x,h⟩))
      (fun h => hi ((gs.1.1 i).mpr ⟨x,h⟩))

include H ac in
private theorem makeTail {t : V} (ho : Omega.leastInductive E o)
    (hn : E n o) (next : Omega.nextSet E n m) (g : graphOn E t m) :
    ∃ r, graphOn E r n ∧ tailRel E t r := by
  let _ := Core.interpret E
  let p : Form (Option (Option (Fin 1))) :=
    Core.exist (Core.successor v2 v0 ⊓ Core.eval (↑₃ 0) v0 v1)
  have sp (i x) : instanceRel E p (fun _ => t) i x ↔
      ∃ j, Omega.nextSet E i j ∧ graphValue E t j x := by
    simp only [instanceRel,Core.satisfies,p,Core.successor,Omega.nextSet,existClause,
      univClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_sup,
      memReal,eqReal,realEval,Option.elim]
  obtain ⟨r,gr,w⟩ := Los.chooseGraph H ac p (fun _ => t) (I := n) (by
    intro i hi
    obtain ⟨j,_,hj⟩ := ho.1.2 i ((naturalFacts H ho n hn).1 i hi)
    obtain ⟨x,hx⟩ := (g.1.1 j).mp ((next j).mpr (gap H ho hj n hn hi).symm)
    exact ⟨x,(sp i x).mpr ⟨j,hj,hx⟩⟩)
  exact ⟨r,gr,fun i x v => (sp i x).mp (w i ((gr.1.1 i).mpr ⟨x,v⟩) x v)⟩

include H ac mu in
private theorem step (ho : Omega.leastInductive E o) (hn : E n o) (next : Omega.nextSet E n m) (ih : binary E U n) : binary E U m := by
  intro A
  let _ := Core.interpret E
  let p : Form (Option (Option (Fin 4))) :=
    Core.mem v0 (↑₂ 0) ⊓ ag (↑₂ 1) v0 (secF (↑₄ 2) (↑₄ 1) (↑₄ 3) v3)
  have sp (a b) : instanceRel E p ![U,n,A,m] a b ↔
      E b U ∧ agrees E n b (sectionOf E A n m a) := by
    simp only [instanceRel,Core.satisfies,p,ag,agrees,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_iff,rt,rs,memReal,Option.elim]
    rfl
  obtain ⟨g,hg,w⟩ := Los.chooseGraph H ac p ![U,n,A,m] (I := k)
    (by simp only [sp]; exact fun a _ => slice H mu ih A m a)
  simp only [sp] at w
  obtain ⟨D,hd,d⟩ := diagonal H ac mu hg (fun i hi b h => (w i hi b h).1)
  let pos (a : V) := ∃ b, graphValue E g a b ∧
    ∃ r, tuple E n b r ∧ sectionOf E A n m a r
  obtain ⟨P,hp⟩ := cut H k pos
    (Core.exist (Core.eval (↑₂ 0) v1 v0 ⊓ Core.exist (tup (↑₃ 1) v1 v0 ⊓
      secF (↑₃ 2) (↑₃ 1) (↑₃ 3) v2 v0))) ![g,n,A,m]
    (by intro a; simp only [Core.satisfies,pos,existClause,Formula.realize_inf,
        realEval,rt,rs,Option.elim]; rfl)
  have fil := mu.2.1.1.1.1.1
  have decide : ∃ C, E C U ∧ ∀ a b, E a C → E b C → (pos a ↔ pos b) := by
    by_cases h : E P U
    · exact ⟨P,h,fun a b ha hb => iff_of_true ((hp a).mp ha).2 ((hp b).mp hb).2⟩
    obtain ⟨C,hc,q⟩ := decideSide H mu.2.1.1.1 (fun x hx => ((hp x).mp hx).1) h
    have neg (x) (hx : E x C) : ¬ pos x :=
      fun t => ((q x).mp hx).2 ((hp x).mpr ⟨((q x).mp hx).1,t⟩)
    exact ⟨C,hc,fun a b ha hb => iff_of_false (neg a ha) (neg b hb)⟩
  obtain ⟨C,hc,c⟩ := decide
  obtain ⟨B,hb,e⟩ := fil.2.2.2 D C hd hc
  have read (t) (ht : tuple E m B t) : ∃ a, E a C ∧ (E t A ↔ pos a) := by
    obtain ⟨z,zo,hz⟩ := ho.1.1
    have zm : E z m := by
      rcases comparable H ho n hn z zo with h|h|h
      · exact (next z).mpr (.inl h)
      · exact (next z).mpr (.inr h)
      · exact (hz n h).elim
    obtain ⟨a,ha⟩ := (ht.1.1.1 z).mp zm
    have ab := ht.2.1 z a ha
    have ak := fil.1 B hb a ab
    obtain ⟨b,h⟩ := (hg.1.1 a).mp ak
    obtain ⟨r,gr,tail⟩ := makeTail H ac ho hn next ht.1
    have tr : tuple E n b r := by
      refine ⟨gr,?_,?_⟩
      · intro i x v
        obtain ⟨j,hj,v'⟩ := tail i x v
        have io := (naturalFacts H ho n hn).1 i ((gr.1.1 i).mpr ⟨x,v⟩)
        have zj : E z j := by
          rcases comparable H ho i io z zo with h|h|h
          · exact (hj z).mpr (.inl h)
          · exact (hj z).mpr (.inr h)
          · exact (hz i h).elim
        exact d x ((e x).mp (ht.2.1 j x v')).1 a (ht.2.2 z j a x zj ha v') b h
      · intro i j x y lt v u
        obtain ⟨l,hl,v'⟩ := tail i x v
        obtain ⟨q,hq,u'⟩ := tail j y u
        have jo := (naturalFacts H ho n hn).1 j ((gr.1.1 j).mpr ⟨y,u⟩)
        exact ht.2.2 l q x y ((hq l).mpr (gap H ho hl j jo lt).symm) v' u'
    refine ⟨a,((e a).mp ab).2,(readSlice H ho hn next ht.1 hz ha gr tail).trans
      ⟨fun u => ⟨b,h,r,tr,u⟩,?_⟩⟩
    rintro ⟨b',h',s,ts,u⟩
    obtain rfl := (hg.1.2 a ak).unique h h'
    exact ((w a ak b h).2 s r ts tr).mp u
  refine ⟨B,hb,fun t s ht hs => ?_⟩
  obtain ⟨a,ha,u⟩ := read t ht
  obtain ⟨b,hh,v⟩ := read s hs
  exact u.trans ((c a b ha hh).trans v.symm)

include H ac mu in
private theorem binaryAll (ho : Omega.leastInductive E o) :
    ∀ m, E m o → binary E U m := by
  let _ := Core.interpret E
  refine indBy H ho (binary E U)
    (Core.univ (Core.bex (↑₂ 0) (ag v2 v0 (fun r => Core.mem r v3)))) ![U] ?_ ?_
    (fun _ _ hn h => step H ac mu ho hn h)
  · intro m
    simp only [Core.satisfies,Core.bex,ag,agrees,binary,univClause,existClause,
      Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,rt,memReal,Option.elim]
    rfl
  · intro z hz A
    refine ⟨k,mu.2.1.1.1.1.1.2.1,fun t s ht hs => ?_⟩
    have h : t = s := graphExt H ht.1 hs.1 fun i x => iff_of_false
      (fun v => hz i ((ht.1.1.1 i).mpr ⟨x,v⟩))
      (fun v => hz i ((hs.1.1.1 i).mpr ⟨x,v⟩))
    rw [h]

include H ac mu in
private theorem fiberTest (ho : Omega.leastInductive E o) (hm : E m o) (f c : V) :
    ∃ B, E B U ∧ agrees E m B (fun t => graphValue E f t c) := by
  let _ := Core.interpret E
  obtain ⟨D,hd,_⟩ := existsDomain E H f
  obtain ⟨S,hs⟩ := cut H D (fun t => graphValue E f t c)
    (Core.eval (some 0) v0 (some 1)) ![f,c]
    (by intro t; simp only [Core.satisfies,realEval,Option.elim]; rfl)
  have h (t) : E t S ↔ graphValue E f t c :=
    (hs t).trans (and_iff_right_of_imp fun v => (hd t).mpr ⟨c,v⟩)
  obtain ⟨B,hb,b⟩ := binaryAll H ac mu ho m hm S
  exact ⟨B,hb,fun t s ht hs' => (h t).symm.trans ((b t s ht hs').trans (h s))⟩

theorem single : Expected.single.{u} := by
  intro V _ E Z k U mu o ho m hm C small f col
  obtain ⟨H,ac⟩ := splitZ Z
  let _ := Core.interpret E
  let p : Form (Option (Option (Fin 3))) :=
    Core.mem v0 (↑₂ 0) ⊓ ag (↑₂ 1) v0 (fun r => Core.eval (↑₄ 2) r v3)
  have sp (c b) : instanceRel E p ![U,m,f] c b ↔ E b U ∧
      agrees E m b (fun r => graphValue E f r c) := by
    simp only [instanceRel,Core.satisfies,p,ag,agrees,univClause,Formula.realize_inf,
      Formula.realize_imp,Formula.realize_iff,rt,realEval,memReal,Option.elim]
    rfl
  obtain ⟨B,hb,w⟩ := gather H ac mu small p ![U,m,f]
    (by simp only [sp]; exact fun c _ => fiberTest H ac mu ho hm f c)
    (fun c _ b h => ((sp c b).mp h).1)
  refine ⟨B,hb,?_⟩
  intro t s c d ht hs hc h hd v
  obtain ⟨b,r,sub⟩ := w c hc
  have q := (((sp c b).mp r).2 t s (enlarge ht sub) (enlarge hs sub)).mp h
  exact (col s (enlarge hs (mu.2.1.1.1.1.1.1 B hb))).unique ⟨hc,q⟩ ⟨hd,v⟩

private def constF (m B C f : α) : Form α :=
  Core.univ (Core.univ (Core.univ (Core.univ ((tup (↑₄ m) (↑₄ B) v3).imp
    ((tup (↑₄ m) (↑₄ B) v2).imp ((Core.mem v1 (↑₄ C)).imp
    ((Core.eval (↑₄ f) v3 v1).imp ((Core.mem v0 (↑₄ C)).imp
    ((Core.eval (↑₄ f) v2 v0).imp (Core.eq v1 v0))))))))))

private theorem rc (m B C f : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (constF m B C f) s ↔
      constantOn E (s m) (s B) (s C) (s f) := by
  let _ := Core.interpret E
  simp only [constF,constantOn,univClause,Formula.realize_imp,rt,memReal,
    realEval,eqReal,Option.elim]

theorem simultaneous : Expected.simultaneous.{u} := by
  intro V _ E Z k U mu o ho I small M D F gm gd gf tests
  obtain ⟨H,ac⟩ := splitZ Z
  let _ := Core.interpret E
  let p : Form (Option (Option (Fin 4))) :=
    Core.mem v0 (↑₂ 0) ⊓ Core.univ (Core.univ (Core.univ ((Core.eval (↑₅ 1) (some v3) v2).imp
      ((Core.eval (↑₅ 2) (some v3) v1).imp ((Core.eval (↑₅ 3) (some v3) v0).imp
        (constF v2 v3 v1 v0))))))
  have sp (i b) : instanceRel E p ![U,M,D,F] i b ↔ E b U ∧
      ∀ m C f, graphValue E M i m → graphValue E D i C → graphValue E F i f →
        constantOn E m b C f := by
    simp only [instanceRel,Core.satisfies,p,univClause,Formula.realize_inf,
      Formula.realize_imp,rc,realEval,memReal,Option.elim]
    rfl
  have tot (i) (hi : E i I) : ∃ b, instanceRel E p ![U,M,D,F] i b := by
    obtain ⟨m,hm,um⟩ := gm.1.2 i hi
    obtain ⟨C,hc,uc⟩ := gd.1.2 i hi
    obtain ⟨f,hf,uf⟩ := gf.1.2 i hi
    obtain ⟨mo,sc,col⟩ := tests i hi m C f hm hc hf
    obtain ⟨b,hb,h⟩ := single E Z k U mu o ho m mo C sc f col
    refine ⟨b,(sp i b).mpr ⟨hb,?_⟩⟩
    intro n A g hn ha hg
    rwa [um n hn,uc A ha,uf g hg]
  obtain ⟨B,hb,w⟩ := gather H ac mu small p ![U,M,D,F] tot
    (fun i _ b h => ((sp i b).mp h).1)
  refine ⟨B,hb,?_⟩
  intro i hi m C f hm hc hf t s c d ht hs
  obtain ⟨b,h,sub⟩ := w i hi
  exact ((sp i b).mp h).2 m C f hm hc hf t s c d (enlarge ht sub) (enlarge hs sub)

end Increasing
end PC2D1.FND06.HomogeneousTuples
