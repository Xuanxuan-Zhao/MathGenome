import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureHullStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClubIntersections
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SkolemHull
import Batteries.Tactic.OpenPrivate

/-!
At index i we insert i if it is good and above δ. Otherwise we keep the
stage unchanged. A diagonal intersection makes i good for every earlier
stage on a measure-one set of limits. Continuity gives goodness for the
current stage there, so the union contains a measure-one set.

The membership model need not be externally well-founded. The proof of
elementarity therefore uses internal induction separately for each formula.
The predicate Stable below includes all the iterated pointwise witness
problems needed for the successor argument.
-/

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.OrdinalRec
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private smaller decideSide realInitial realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private HierarchyProof.app HierarchyProof.appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private Hull.pickGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureHullStep

namespace Enlargement
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k U : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private theorem tails (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (mu : Core.normalMeasure E k U) {y} (yk : E y k) :
    ∃ b, E b U ∧ ∀ t, E t b → E y t := by
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨o,ho,ok⟩ := mu.1.2
  have lim := infiniteInitialLimit E H k o ik ((realOmegaSet () (fun _ => o)).mp ho)
    (ik.1.1 o ok)
  obtain ⟨i,hi,yi⟩ := higher ik.1 lim yk
  have small := smaller H ac ik hi (inclusionInjection H (a := i) (fun _ => id))
  obtain ⟨b,hb,w⟩ := decideSide H mu.2.1.1.1 (ik.1.1 i hi)
    (measureUniform E H ac k U mu.1 mu.2.1 i small)
  have big (t) (ht : E t b) : E y t := by
    obtain ⟨tk,nt⟩ := (w t).mp ht
    rcases ik.1.2.2.2.1 i hi t tk with e|e|e
    · exact e ▸ yi
    · exact (ordMember ik.1 tk).1 i e y yi
    · exact (nt e).elim
  exact ⟨b,hb,big⟩

-- The diagonal of a definable family of measure-one conditions has measure one.
private theorem diagonal (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (mu : Core.normalMeasure E k U) {n : ℕ} (p : Rel n) (v : Fin n → M)
    (R : M → M → Prop) (sp : ∀ x i, instanceRel E p v x i ↔ R x i)
    (large : ∀ i, E i k → ∃ b, E b U ∧ ∀ x, E x b → R x i) :
    ∃ A, E A U ∧ ∀ x, E x A → ∀ i, E i x → R x i := by
  let _ := interpret E
  let q : Rel n := mem v0 v1 ⊓ (p.not)
  have sq (x i) : instanceRel E q v x i ↔ E i x ∧ ¬ R x i := by
    unfold instanceRel Core.satisfies q
    rw [Formula.realize_inf,Formula.realize_not,← sp]
    rfl
  obtain ⟨A,hA⟩ := cut H k (fun x => ∀ i, E i x → R x i)
    (univ ((mem v0 v1).imp p)) v (by
      intro x
      simp only [Core.satisfies,univClause,Formula.realize_imp,memReal,Option.elim]
      exact forall_congr' fun i => imp_congr_right fun _ => sp x i)
  suffices E A U from ⟨A,this,fun x h => ((hA x).mp h).2⟩
  by_contra bad
  obtain ⟨s,su,hs⟩ := decideSide H mu.2.1.1.1 (fun x h => ((hA x).mp h).1) bad
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨f,g,hf⟩ := Hull.pickGraph (k := s) (D := k) H ac q v (by
    intro x hx
    obtain ⟨xk,na⟩ := (hs x).mp hx
    by_contra h
    exact na ((hA x).mpr ⟨xk,fun i hi => Classical.byContradiction fun hn =>
      h ⟨i,ik.1.1 x xk i hi,(sq x i).mpr ⟨hi,hn⟩⟩⟩))
  obtain ⟨i,b,bu,hb⟩ := mu.2.2 s su f g (fun x y _ h => ((sq x y).mp (hf x y h).2).1)
  have proper := mu.2.1.1.1.1
  obtain ⟨x,hx⟩ := proper.2 b bu
  obtain ⟨c,cu,hc⟩ := large i (hf x i ((hb x).mp hx).2).1
  obtain ⟨d,du,hd⟩ := proper.1.2.2.2 b c bu cu
  obtain ⟨z,hz⟩ := proper.2 d du
  obtain ⟨zb,zc⟩ := (hd z).mp hz
  exact ((sq z i).mp (hf z i ((hb z).mp zb).2).2).2 (hc z zc)

end Enlargement
open Enlargement

theorem measureClub : Specs.JointFoundations.FND02.measureClub_type.{w} := by
  intro M _ E H ac k U mu C club
  let p : Rel 1 := exist (mem none (some (some (some 0))) ⊓
    mem (some none) none ⊓ mem none (some (some none)))
  let R (x i : M) := ∃ y, (E y C ∧ E i y) ∧ E y x
  have sp (x i) : instanceRel E p (fun _ => C) x i ↔ R x i := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,memReal,Option.elim,R]
  obtain ⟨ok,lk⟩ := club.1
  obtain ⟨A,au,hA⟩ := diagonal H ac mu p (fun _ => C) R sp (by
    intro i hi
    obtain ⟨j,hj,ij⟩ := higher ok lk hi
    obtain ⟨y,yk,yc,e⟩ := club.2.2.2 j hj
    obtain ⟨b,bu,hb⟩ := tails H ac mu yk
    refine ⟨b,bu,fun x hx => ⟨y,⟨yc,?_⟩,hb x hx⟩⟩
    rcases e with h|rfl
    · exact (ordMember ok yk).1 j h i ij
    · exact ij)
  obtain ⟨o,_,ho⟩ := mu.1.2
  obtain ⟨B,bu,hB⟩ := tails H ac mu ho
  have fil := mu.2.1.1.1.1.1
  obtain ⟨d,du,hd⟩ := fil.2.2.2 A B au bu
  refine fil.2.2.1 d C du club.2.1 ?_
  intro x hx
  obtain ⟨xa,xb⟩ := (hd x).mp hx
  have xk := fil.1 d du x hx
  refine club.2.2.1 x xk ⟨ordMember ok xk,fun h => h o (hB x xb),?_⟩ ?_
  · rintro ⟨t,ht⟩
    obtain ⟨y,⟨_,ty⟩,yx⟩ := hA x xa t ((ht t).mpr (.inr rfl))
    have irr := ok.2.2.1 y (ok.1 x xk y yx)
    rcases (ht y).mp yx with yt|rfl
    · exact irr ((ordMember ok (ok.1 x xk y yx)).1 t ty y yt)
    · exact irr ty
  · intro i hi
    obtain ⟨y,⟨yc,iy⟩,yx⟩ := hA x xa i hi
    exact ⟨y,yx,yc,.inl iy⟩

open private measureRegular from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
namespace Enlargement
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k U δ D X F Y : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))

private theorem limits (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (mu : Core.normalMeasure E k U) :
    ∃ C, E C U ∧ ∀ x, E x C → isLimitOrdinal E x := by
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨o,ho,ok⟩ := mu.1.2
  have wo := (realOmegaSet () (fun _ => o)).mp ho
  have lk := infiniteInitialLimit E H k o ik wo (ik.1.1 o ok)
  have reg := measureRegular H ac ik mu.1 lk mu.2.1
  obtain ⟨g,hg,h⟩ := Hull.pickGraph (k := k) (D := k) H ac (mem v1 v0) Fin.elim0
    (fun _ hx => higher ik.1 lk hx)
  obtain ⟨C,sc,hc⟩ := (clubIntersections E H ac k ⟨ik,reg,o,wo,ok⟩).2.2.1
    g hg (fun x y e => (h x y e).1)
  exact ⟨C,measureClub E H ac k U mu C hc,fun x hx => ((sc x).mp hx).2.1⟩

def Good (E : M → M → Prop) (k X a : M) :=
  ∀ y, (inMeasureHull E X k a y ∧ E y a) ↔ (E y X ∧ E y k)

-- A diagonal intersection gives simultaneous goodness for all earlier stages.
private theorem simultaneous (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (mu : Core.normalMeasure E k U) (gf : graphOn E F k)
    (large : ∀ i Z, graphValue E F i Z → ∃ b, E b U ∧ ∀ x, E x b → Good E k Z x) :
    ∃ A, E A U ∧ ∀ x, E x A → ∀ i, E i x → ∀ Z, graphValue E F i Z → Good E k Z x := by
  let p : Rel 2 := univ ((Core.eval (↑₃ 0) v1 v0).imp (univ
    (((bex v1 (Core.functionGraph v0 (↑₅ 1) ⊓ Core.eval v0 (some v3) v1)) ⊓
      mem v0 v3).iff (mem v0 v1 ⊓ mem v0 (↑₄ 1)))))
  refine diagonal H ac mu p ![F,k] _ ?_ ?_
  · let _ := interpret E
    intro x i
    simp only [instanceRel,Core.satisfies,p,Core.bex,existClause,univClause,Formula.realize_imp,
      Formula.realize_inf,Formula.realize_iff,realGraph,realEval,memReal,Option.elim,
      Good,inMeasureHull]
    rfl
  · intro i hi
    obtain ⟨Z,hz,uniq⟩ := gf.1.2 i hi
    obtain ⟨b,bu,hb⟩ := large i Z hz
    refine ⟨b,bu,fun x hx W hw => ?_⟩
    obtain rfl := uniq W hw
    exact hb x hx

-- For a continuous chain, simultaneous goodness at a limit implies goodness
-- there, because each witnessing function occurs at a strictly earlier stage.
omit [Nonempty M] in
private theorem goodUnion {i Z : M}
    (union : ∀ t, E t Z ↔ ∃ j W, E j i ∧ graphValue E F j W ∧ E t W)
    (good : ∀ j, E j i → ∀ W, graphValue E F j W → Good E k W i) :
    Good E k Z i := by
  intro y
  constructor
  · rintro ⟨⟨f,fz,g,v⟩,yi⟩
    obtain ⟨j,W,ji,jw,fw⟩ := (union f).mp fz
    obtain ⟨yw,yk⟩ := (good j ji W jw y).mp ⟨⟨f,fw,g,v⟩,yi⟩
    exact ⟨(union y).mpr ⟨j,W,ji,jw,yw⟩,yk⟩
  · rintro ⟨yz,yk⟩
    obtain ⟨j,W,ji,jw,yw⟩ := (union y).mp yz
    obtain ⟨⟨f,fw,g,v⟩,yi⟩ := (good j ji W jw y).mpr ⟨yw,yk⟩
    exact ⟨⟨f,(union f).mpr ⟨j,W,ji,jw,fw⟩,g,v⟩,yi⟩

omit [Nonempty M] in
theorem elementaryDirectedUnion (nonempty : ∃ i Z, graphValue E F i Z)
    (elem : ∀ i Z, graphValue E F i Z → elementaryPart E D Z)
    (dir : ∀ i Z j W, graphValue E F i Z → graphValue E F j W →
      ∃ t V, graphValue E F t V ∧ setIncl E Z V ∧ setIncl E W V)
    (union : ∀ x, E x Y ↔ ∃ i Z, graphValue E F i Z ∧ E x Z) :
    elementaryPart E D Y := by
  classical
  obtain ⟨i,Z,iz⟩ := nonempty
  obtain ⟨z,hz⟩ := (elem i Z iz).2.1
  refine ⟨?_,⟨z,(union z).mpr ⟨i,Z,iz,hz⟩⟩,?_⟩
  · intro x hx
    obtain ⟨j,W,jw,hw⟩ := (union x).mp hx
    exact (elem j W jw).1 x hw
  intro ι _ p v hv ex
  let _ := Fintype.ofFinite ι
  have collect (s : Finset ι) :
      ∃ j W, graphValue E F j W ∧ ∀ a ∈ s, E (v a).val W := by
    induction s using Finset.induction_on with
    | empty => exact ⟨i,Z,iz,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨j,W,jw,h⟩ := ih
      obtain ⟨l,B,lb,ab⟩ := (union _).mp (hv a)
      obtain ⟨t,V,tv,wv,bv⟩ := dir j W l B jw lb
      refine ⟨t,V,tv,fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|e
      · exact bv _ ab
      · exact wv _ (h _ e)
  obtain ⟨j,W,jw,h⟩ := collect Finset.univ
  obtain ⟨y,hy,py⟩ := (elem j W jw).2.2 p v (fun a => h a (Finset.mem_univ a)) ex
  exact ⟨y,(union _).mpr ⟨j,W,jw,hy⟩,py⟩

open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- A continuous increasing chain that inserts the current index whenever
it is good suffices. At other indices the chain may stay constant. -/
structure Chain (E : M → M → Prop) (k δ D X F : M) : Prop where
  graph : graphOn E F k
  stages : ∀ i Z, graphValue E F i Z →
    elementaryPart E D Z ∧ setIncl E X Z ∧ Core.sizeBelow E Z k ∧
      ∀ x, E x δ → E x Z → E x X
  mono : ∀ i Z j W, graphValue E F i Z → graphValue E F j W → E i j → setIncl E Z W
  continuous : ∀ i Z, graphValue E F i Z → isLimitOrdinal E i →
    ∀ t, E t Z ↔ ∃ j W, E j i ∧ graphValue E F j W ∧ E t W
  insert : ∀ i Z, graphValue E F i Z → E δ i → Good E k Z i →
    ∃ j W, graphValue E F j W ∧ E i W

theorem finishChainUnion (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {r q : Rel 0} {v : Fin 0 → M}
    (hr : hierarchy E (instanceRel E r v) (instanceRel E q v))
    {θ : M} (mu : Core.normalMeasure E k U) (kt : E k θ)
    (reg : Core.satisfies E (Core.regularCardinal ()) (fun _ => θ))
    (hd : instanceRel E q v θ D) (ux : E U X) (kx : E k X)
    (dk : E δ k) (ch : Chain E k δ D X F) :
    ∃ Y, (∀ x, E x Y ↔ ∃ i Z, graphValue E F i Z ∧ E x Z) ∧ elementaryPart E D Y ∧ setIncl E X Y ∧
      (∃ A, E A U ∧ ∀ x, E x A ↔ E x Y ∧ E x k) ∧
      ∀ x, E x δ → (E x Y ↔ E x X) := by
  obtain ⟨R,hR,_⟩ := existsRange E H F
  obtain ⟨Y,hY⟩ := unionSet H R
  have un (x) : E x Y ↔ ∃ i Z, graphValue E F i Z ∧ E x Z := by
    rw [hY]
    constructor
    · rintro ⟨Z,hz,xz⟩
      obtain ⟨i,iz⟩ := (hR Z).mp hz
      exact ⟨i,Z,iz,xz⟩
    · rintro ⟨i,Z,iz,xz⟩
      exact ⟨Z,(hR Z).mpr ⟨i,iz⟩,xz⟩
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨W,dw⟩ := (ch.graph.1.2 δ dk).exists
  have xy : setIncl E X Y := fun x hx =>
    (un x).mpr ⟨δ,W,dw,(ch.stages δ W dw).2.1 x hx⟩
  refine ⟨Y,un,elementaryDirectedUnion ⟨δ,W,dw⟩ (fun i Z h => (ch.stages i Z h).1) ?_ un,
    xy,?_,?_⟩
  · intro i Z j V iz jv
    have hi := (ch.graph.1.1 i).mpr ⟨Z,iz⟩
    have hj := (ch.graph.1.1 j).mpr ⟨V,jv⟩
    rcases ik.1.2.2.2.1 i hi j hj with rfl|e|e
    · obtain rfl := (ch.graph.1.2 _ hi).unique iz jv
      exact ⟨_,_,iz,fun _ => id,fun _ => id⟩
    · exact ⟨j,V,jv,ch.mono i Z j V iz jv e,fun _ => id⟩
    · exact ⟨i,Z,iz,fun _ => id,ch.mono j V i Z jv iz e⟩
  · obtain ⟨A,au,ha⟩ := simultaneous H ac mu ch.graph (by
      intro i Z iz
      obtain ⟨el,sub,sm,_⟩ := ch.stages i Z iz
      obtain ⟨b,bu,hb⟩ := (measureHullStep E H ac r q v hr k U θ D Z mu kt reg hd
        el (sub U ux) (sub k kx) sm).2
      exact ⟨b,bu,fun x hx => ((hb x).mp hx).2⟩)
    obtain ⟨B,bu,hb⟩ := tails H ac mu dk
    obtain ⟨C,cu,hc⟩ := limits H ac mu
    have fil := mu.2.1.1.1.1.1
    obtain ⟨S,su,hs⟩ := fil.2.2.2 A B au bu
    obtain ⟨T,tu,ht⟩ := fil.2.2.2 S C su cu
    obtain ⟨L,hl⟩ := cut H Y (fun x => E x k) (mem v0 (some (0 : Fin 1)))
      (fun _ => k) (fun _ => Iff.rfl)
    refine ⟨L,fil.2.2.1 T L tu (fun x hx => ((hl x).mp hx).2) ?_,hl⟩
    intro i hi
    have hk := fil.1 T tu i hi
    obtain ⟨is',ic⟩ := (ht i).mp hi
    obtain ⟨ia,ib⟩ := (hs i).mp is'
    obtain ⟨Z,iz⟩ := (ch.graph.1.2 i hk).exists
    have g := goodUnion (ch.continuous i Z iz (hc i ic)) (ha i ia)
    exact (hl i).mpr ⟨(un i).mpr (ch.insert i Z iz (hb i ib) g),hk⟩
  · intro x hx
    refine ⟨fun hy => ?_,xy x⟩
    obtain ⟨i,Z,iz,xz⟩ := (un x).mp hy
    exact (ch.stages i Z iz).2.2.2 x hx xz

theorem finishChain (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {r q : Rel 0} {v : Fin 0 → M}
    (hr : hierarchy E (instanceRel E r v) (instanceRel E q v))
    {θ : M} (mu : Core.normalMeasure E k U) (kt : E k θ)
    (reg : Core.satisfies E (Core.regularCardinal ()) (fun _ => θ))
    (hd : instanceRel E q v θ D) (ux : E U X) (kx : E k X)
    (dk : E δ k) (ch : Chain E k δ D X F) :
    ∃ Y, elementaryPart E D Y ∧ setIncl E X Y ∧
      (∃ A, E A U ∧ ∀ x, E x A ↔ E x Y ∧ E x k) ∧
      ∀ x, E x δ → (E x Y ↔ E x X) := by
  obtain ⟨Y,_,h⟩ := finishChainUnion H ac hr mu kt reg hd ux kx dk ch
  exact ⟨Y,h⟩

end Enlargement
namespace Enlargement
open Core.Recursion
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {k U δ D X F Y : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))

-- Only record new values outside δ. At an active step, goodness ensures
-- that the omitted values already occur in the old stage.
def AddAt (E : M → M → Prop) (k δ i Z y : M) :=
  E δ i ∧ Good E k Z i ∧ (¬ E y δ) ∧ inMeasureHull E Z k i y

def Iteration (E : M → M → Prop) (k δ D X F : M) :=
  graphOn E F k ∧ ∀ i Z, graphValue E F i Z → ∀ y, E y Z ↔
    E y D ∧ (E y X ∨ ∃ j W, E j i ∧ graphValue E F j W ∧ AddAt E k δ j W y)

private def hullFormula {α : Type} (Z k i y : α) : Form α :=
  bex Z (Core.functionGraph v0 (some k) ⊓ Core.eval v0 (some i) (some y))

private def addFormula {α : Type} (k δ i Z y : α) : Form α :=
  mem δ i ⊓ (univ ((hullFormula (some Z) (some k) (some i) v0 ⊓ mem v0 (some i)).iff
    (mem v0 (some Z) ⊓ mem v0 (some k))) ⊓
  ((mem y δ).not ⊓ hullFormula Z k i y))

private theorem addReal {α : Type} (k δ i Z y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (addFormula k δ i Z y) s ↔
      AddAt E (s k) (s δ) (s i) (s Z) (s y) := by
  let _ := interpret E
  simp only [addFormula,hullFormula,Core.bex,existClause,univClause,Formula.realize_inf,
    Formula.realize_not,Formula.realize_iff,realGraph,realEval,memReal,Option.elim,
    AddAt,Good,inMeasureHull]

private def stageFormula {α : Type} (k δ X g y : α) : Form α :=
  mem y X ⊔ exist (exist (Core.eval (↑₂ g) v1 v0 ⊓ addFormula (↑₂ k) (↑₂ δ) v1 v0 (↑₂ y)))

private theorem stageReal {α : Type} (k δ X g y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (stageFormula k δ X g y) s ↔
      E (s y) (s X) ∨ ∃ j W, graphValue E (s g) j W ∧ AddAt E (s k) (s δ) j W (s y) := by
  let _ := interpret E
  simp only [stageFormula,existClause,Formula.realize_inf,Formula.realize_sup,
    addReal,realEval,memReal,Option.elim]

theorem buildIteration (H : modelsZF E) (ok : isOrdSet E k) (δ D X : M) :
    ∃ F, Iteration E k δ D X F := by
  let p : Rule 4 := univ ((mem v0 v1).iff
    (mem v0 (↑₄ 3) ⊓ stageFormula (↑₄ 0) (↑₄ 1) (↑₄ 2) v2 v0))
  let v : Fin 4 → M := ![k,δ,X,D]
  let R (g y : M) := E y X ∨ ∃ j W, graphValue E g j W ∧ AddAt E k δ j W y
  have sp (i g Z) : ruleValue E p v i g Z ↔ ∀ y, E y Z ↔ E y D ∧ R g y := by
    let _ := interpret E
    simp only [ruleValue,Core.satisfies,p,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal,stageReal,Option.elim]
    rfl
  have tot : total E p v := by
    intro i _ g _
    obtain ⟨Z,hZ⟩ := cut H D (R g)
      (stageFormula (some (0 : Fin 4)) (some 1) (some 2) (some 3) v0) ![k,δ,X,g] (by
        let _ := interpret E
        intro y
        exact stageReal _ _ _ _ _ _)
    exact ⟨Z,(sp i g Z).mpr hZ,fun W h => extSet H fun y =>
      ((sp i g W).mp h y).trans (hZ y).symm⟩
  obtain ⟨_,recH⟩ := transfiniteRecursion.{w} p
  obtain ⟨F,⟨gf,steps⟩,_⟩ := (recH E H v tot).2.1 k ok
  refine ⟨F,gf,?_⟩
  intro i Z iz y
  have hi := (gf.1.1 i).mpr ⟨Z,iz⟩
  obtain ⟨g,rg,W,iw,r⟩ := steps i hi
  obtain rfl := (gf.1.2 i hi).unique iw iz
  rw [(sp i g _).mp r y]
  refine and_congr_right' (or_congr_right ?_)
  have gg := restrOn H gf (ok.1 i hi) rg
  constructor
  · rintro ⟨j,V,hj,a⟩
    have ji := (gg.1.1 j).mpr ⟨V,hj⟩
    obtain ⟨z,hz,q⟩ := hj
    exact ⟨j,V,ji,⟨z,((rg z).mp hz).1,q⟩,a⟩
  · rintro ⟨j,V,ji,⟨z,hz,q⟩,a⟩
    exact ⟨j,V,⟨z,(rg z).mpr ⟨hz,j,ji,V,q⟩,q⟩,a⟩

set_option linter.unusedSectionVars false

theorem Iteration.sub (it : Iteration E k δ D X F) (xd : setIncl E X D)
    {i Z} (iz : graphValue E F i Z) : setIncl E X Z :=
  fun y hy => (it.2 i Z iz y).mpr ⟨xd y hy,.inl hy⟩

theorem Iteration.mono (it : Iteration E k δ D X F) (ok : isOrdSet E k)
    {i Z j W} (iz : graphValue E F i Z) (jw : graphValue E F j W) (ij : E i j) :
    setIncl E Z W := by
  intro y hy
  obtain ⟨yd,h⟩ := (it.2 i Z iz y).mp hy
  refine (it.2 j W jw y).mpr ⟨yd,h.imp_right ?_⟩
  rintro ⟨l,V,li,lv,a⟩
  have oj := ordMember ok ((it.1.1.1 j).mpr ⟨W,jw⟩)
  exact ⟨l,V,oj.1 i ij l li,lv,a⟩

theorem Iteration.continuous (it : Iteration E k δ D X F) (ok : isOrdSet E k)
    {i Z} (iz : graphValue E F i Z) (lim : isLimitOrdinal E i) (y) :
    E y Z ↔ ∃ j W, E j i ∧ graphValue E F j W ∧ E y W := by
  have ik := (it.1.1.1 i).mpr ⟨Z,iz⟩
  constructor
  · intro hy
    obtain ⟨yd,h⟩ := (it.2 i Z iz y).mp hy
    rcases h with h|⟨j,W,ji,jw,a⟩
    · obtain ⟨j,ji⟩ : ∃ j, E j i := Classical.byContradiction fun no =>
        lim.2.1 fun t ht => no ⟨t,ht⟩
      obtain ⟨W,jw⟩ := (it.1.1.2 j (ok.1 i ik j ji)).exists
      exact ⟨j,W,ji,jw,(it.2 j W jw y).mpr ⟨yd,.inl h⟩⟩
    · obtain ⟨t,ti,jt⟩ := higher lim.1 lim.2 ji
      obtain ⟨V,tv⟩ := (it.1.1.2 t (ok.1 i ik t ti)).exists
      exact ⟨t,V,ti,tv,(it.2 t V tv y).mpr ⟨yd,.inr ⟨j,W,jt,jw,a⟩⟩⟩
  · rintro ⟨j,W,ji,jw,yw⟩
    exact it.mono ok jw iz ji y yw

theorem Iteration.successor (it : Iteration E k δ D X F) (ok : isOrdSet E k)
    {i Z j W} (iz : graphValue E F i Z) (jw : graphValue E F j W)
    (s : Omega.nextSet E i j) (y) :
    E y W ↔ E y Z ∨ (E y D ∧ AddAt E k δ i Z y) := by
  have ij := (s i).mpr (.inr rfl)
  constructor
  · intro hy
    obtain ⟨yd,h⟩ := (it.2 j W jw y).mp hy
    rcases h with h|⟨l,V,lj,lv,a⟩
    · exact .inl ((it.2 i Z iz y).mpr ⟨yd,.inl h⟩)
    rcases (s l).mp lj with li|rfl
    · exact .inl ((it.2 i Z iz y).mpr ⟨yd,.inr ⟨l,V,li,lv,a⟩⟩)
    obtain rfl := (it.1.1.2 _ ((it.1.1.1 _).mpr ⟨_,iz⟩)).unique lv iz
    exact .inr ⟨yd,a⟩
  · rintro (h|⟨yd,a⟩)
    · exact it.mono ok iz jw ij y h
    exact (it.2 j W jw y).mpr ⟨yd,.inr ⟨i,Z,ij,iz,a⟩⟩

private theorem hullSmall (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (ik : isInitial E k) {i Z W} (hi : E i k) (sm : Core.sizeBelow E Z k)
    (rep : ∀ y, E y W → inMeasureHull E Z k i y) : Core.sizeBelow E W k := by
  let p : Rel 2 := Core.functionGraph v0 (↑₂ 0) ⊓ Core.eval v0 (↑₂ 1) v1
  have sp (x f) : instanceRel E p ![k,i] x f ↔ graphOn E f k ∧ graphValue E f i x := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,Formula.realize_inf,realGraph,realEval,Option.elim]
    rfl
  obtain ⟨g,gg,hg⟩ := Hull.pickGraph (k := W) (D := Z) H ac p ![k,i] (by
    intro x hx
    obtain ⟨f,hf,h⟩ := rep x hx
    exact ⟨f,hf,(sp x f).mpr h⟩)
  have inj : injectsInto E W Z := by
    refine ⟨g,gg,fun x f h => (hg x f h).1,?_⟩
    intro x y f hx hy
    obtain ⟨gf,v⟩ := (sp x f).mp (hg x f hx).2
    exact (gf.1.2 i hi).unique v ((sp y f).mp (hg y f hy).2).2
  obtain ⟨l,hl,c⟩ := sm
  have card : isCardOf E Z l :=
    (sizeRealize E (fun b : Bool => if b then l else Z) false true).2.1.mp c
  exact smaller H ac ik hl (injectionTrans H inj (sizeInjections H card.2.1).1)

-- Induction is used only with predicates represented by membership formulas.
theorem stageInduction (H : modelsZF E) (ok : isOrdSet E k) (gf : graphOn E F k)
    {n : ℕ} (p : Rel n) (v : Fin n → M) (P : M → Prop)
    (sp : ∀ i Z, instanceRel E p v i Z ↔ P Z)
    (step : ∀ i Z, graphValue E F i Z →
      (∀ j W, E j i → graphValue E F j W → P W) → P Z) :
    ∀ i Z, graphValue E F i Z → P Z := by
  let u : Fin (n+1) → M := Fin.cons F v
  let q : Form (Option (Fin (n+1))) :=
    exist (Core.eval (↑₂ 0) v1 v0 ⊓ (HierarchyProof.app p (fun j => ↑₂ j.succ) v1 v0).not)
  obtain ⟨S,hS⟩ := cut H k (fun i => ∃ Z, graphValue E F i Z ∧ ¬ P Z) q u (by
    let _ := interpret E
    intro i
    simp only [Core.satisfies,q,existClause,Formula.realize_inf,Formula.realize_not,realEval,
      HierarchyProof.appReal,Option.elim,Function.comp_def,u,Fin.cons_zero,Fin.cons_succ,sp])
  intro i Z iz
  by_contra no
  have is' := (hS i).mpr ⟨(gf.1.1 i).mpr ⟨Z,iz⟩,Z,iz,no⟩
  obtain ⟨j,hj,m⟩ := ok.2.1 S (fun t ht => ((hS t).mp ht).1) ⟨i,is'⟩
  obtain ⟨jk,W,jw,neg⟩ := (hS j).mp hj
  exact neg (step j W jw fun l V lj lv => Classical.byContradiction fun hn =>
    m l ((hS l).mpr ⟨ok.1 j jk l lj,V,lv,hn⟩) lj)

open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

private theorem smallIff (a k : M) :
    Core.sizeBelow E a k ↔ ∃ l, isCardOf E a l ∧ E l k := by
  unfold Core.sizeBelow Core.measureCardinality
  exact exists_congr fun l => and_comm.trans (and_congr_left' (sizeRealize E
    (fun b : Bool => if b then l else a) false true).2.1)

theorem Iteration.small (it : Iteration E k δ D X F)
    (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (mu : Core.normalMeasure E k U) (xd : setIncl E X D) (sm : Core.sizeBelow E X k)
    (wrap : ∀ i Z, graphValue E F i Z → Core.sizeBelow E Z k →
      ∀ y, E y Z → inMeasureHull E Z k i y) :
    ∀ i Z, graphValue E F i Z → Core.sizeBelow E Z k := by
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨o,ho,ok⟩ := mu.1.2
  have wo := (realOmegaSet () (fun _ => o)).mp ho
  have lk := infiniteInitialLimit E H k o ik wo (ik.1.1 o ok)
  have reg := measureRegular H ac ik mu.1 lk mu.2.1
  let p : Rel 1 := exist (Core.cardinalOf v1 v0 ⊓ mem v0 (↑₃ 0))
  refine stageInduction H ik.1 it.1 p (fun _ => k) _ ?_ ?_
  · intro i Z
    rw [smallIff]
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,
      realCard,memReal,Option.elim]
  intro i Z iz ih
  have hi := (it.1.1.1 i).mpr ⟨Z,iz⟩
  have sub := ik.1.1 i hi
  by_cases empty : Omega.voidSet E i
  · have eq : Z = X := by
      refine extSet H fun y => ⟨fun h => ?_,it.sub xd iz y⟩
      rcases ((it.2 i Z iz y).mp h).2 with h|⟨j,_,ji,_⟩
      · exact h
      · exact (empty j ji).elim
    exact eq.symm ▸ sm
  by_cases succ : ∃ j, Omega.nextSet E j i
  · obtain ⟨j,s⟩ := succ
    have ji := (s j).mpr (.inr rfl)
    have jk := sub j ji
    obtain ⟨W,jw⟩ := (it.1.1.2 j jk).exists
    have sw := ih j W ji jw
    refine hullSmall H ac ik jk sw ?_
    intro y hy
    rcases (it.successor ik.1 jw iz s y).mp hy with h|⟨_,_,_,_,h⟩
    · exact wrap j W jw sw y h
    · exact h
  have lim : isLimitOrdinal E i := ⟨ordMember ik.1 hi,empty,succ⟩
  obtain ⟨g,rg,_⟩ := existsRestriction E H F i
  have gg := restrOn H it.1 sub rg
  have up {j W} (h : graphValue E g j W) : graphValue E F j W := by
    obtain ⟨p,hp,pair⟩ := h
    exact ⟨p,((rg p).mp hp).1,pair⟩
  have si := smaller H ac ik hi (inclusionInjection H (a := i) (fun _ => id))
  obtain ⟨V,hV,sV⟩ := (smallUnions E H ac k o ik wo (ik.1.1 o ok) reg i g gg
    ((smallIff i k).mp si) (fun j W h => (smallIff W k).mp
      (ih j W ((gg.1.1 j).mpr ⟨W,h⟩) (up h)))).2
  have eq : Z = V := by
    refine extSet H fun y => (it.continuous ik.1 iz lim y).trans (Iff.trans ?_ (hV y).symm)
    constructor
    · rintro ⟨j,W,ji,⟨p,hp,pair⟩,yw⟩
      exact ⟨j,W,⟨p,(rg p).mpr ⟨hp,j,ji,W,pair⟩,pair⟩,yw⟩
    · rintro ⟨j,W,h,yw⟩
      exact ⟨j,W,(gg.1.1 j).mpr ⟨W,h⟩,up h,yw⟩
  exact (smallIff Z k).mpr (eq.symm ▸ sV)

theorem Iteration.chain (it : Iteration E k δ D X F)
    (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {r q : Rel 0} {v : Fin 0 → M}
    (hr : hierarchy E (instanceRel E r v) (instanceRel E q v))
    {θ : M} (mu : Core.normalMeasure E k U) (kt : E k θ)
    (reg : Core.satisfies E (Core.regularCardinal ()) (fun _ => θ))
    (hd : instanceRel E q v θ D) (el : elementaryPart E D X)
    (ux : E U X) (kx : E k X) (sm : Core.sizeBelow E X k)
    (elem : ∀ i Z, graphValue E F i Z → elementaryPart E D Z) :
    Chain E k δ D X F := by
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨o,ho,ok⟩ := mu.1.2
  have lk := infiniteInitialLimit E H k o ik ((realOmegaSet () (fun _ => o)).mp ho)
    (ik.1.1 o ok)
  have next (i Z) (iz : graphValue E F i Z) (small : Core.sizeBelow E Z k) :=
    (measureHullStep E H ac r q v hr k U θ D Z mu kt reg hd (elem i Z iz)
      (it.sub el.1 iz U ux) (it.sub el.1 iz k kx) small).1 i ((it.1.1.1 i).mpr ⟨Z,iz⟩)
  have sizes := it.small H ac mu el.1 sm (by
    intro i Z iz small y hy
    obtain ⟨W,hw,_,zw,_⟩ := next i Z iz small
    exact (hw y).mp (zw y hy))
  refine ⟨it.1,?_,fun _ _ _ _ h g => it.mono ik.1 h g,
    fun _ _ h => it.continuous ik.1 h,?_⟩
  · intro i Z iz
    refine ⟨elem i Z iz,it.sub el.1 iz,sizes i Z iz,?_⟩
    intro y yd yz
    rcases ((it.2 i Z iz y).mp yz).2 with h|⟨_,_,_,_,_,_,n,_⟩
    · exact h
    · exact (n yd).elim
  · intro i Z iz di good
    have hi := (it.1.1.1 i).mpr ⟨Z,iz⟩
    obtain ⟨j,hj,ij⟩ := higher ik.1 lk hi
    obtain ⟨W,jw⟩ := (it.1.1.2 j hj).exists
    obtain ⟨V,hv,ev,_,iv⟩ := next i Z iz (sizes i Z iz)
    have nd : ¬ E i δ := fun h => ik.1.2.2.1 i hi ((ordMember ik.1 hi).1 δ di i h)
    exact ⟨j,W,jw,(it.2 j W jw i).mpr
      ⟨ev.1 i iv,.inr ⟨i,Z,ij,iz,di,good,nd,(hv i).mp iv⟩⟩⟩

end Enlargement
namespace Enlargement
open private Hull.pickInside Hull.graphAbs Hull.valAbs Hull.valD Hull.Closed Hull.graphClosed Hull.env from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureHullStep
variable {M : Type w} {E : M → M → Prop} {α β ι : Type}
-- A formula representing a predicate in a finite list of variable slots.
def Rep (E : M → M → Prop) (P : (α → M) → Prop) :=
  ∃ p : Form α, ∀ s, truth E p s ↔ P s

namespace Rep
variable {P Q : (α → M) → Prop}
theorem conj (h : Rep E P) (g : Rep E Q) : Rep E fun s => P s ∧ Q s := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  let _ := interpret E
  exact ⟨p ⊓ q,fun s => Formula.realize_inf.trans (and_congr (h s) (g s))⟩
theorem impl (h : Rep E P) (g : Rep E Q) : Rep E fun s => P s → Q s := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  let _ := interpret E
  exact ⟨p.imp q,fun s => Formula.realize_imp.trans (imp_congr (h s) (g s))⟩
theorem disj (h : Rep E P) (g : Rep E Q) : Rep E fun s => P s ∨ Q s := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  let _ := interpret E
  exact ⟨p ⊔ q,fun s => Formula.realize_sup.trans (or_congr (h s) (g s))⟩
theorem neg (h : Rep E P) : Rep E fun s => ¬ P s := by
  obtain ⟨p,h⟩ := h
  let _ := interpret E
  exact ⟨p.not,fun s => Formula.realize_not.trans (not_congr (h s))⟩

def push (x : M) (s : α → M) (i : Option α) := i.elim x s
theorem all {R : (α → M) → M → Prop}
    (h : Rep E fun t : Option α → M => R (t ∘ some) (t none)) :
    Rep E fun s => ∀ x, R s x := by
  obtain ⟨p,h⟩ := h
  let _ := interpret E
  exact ⟨univ p,fun s => (univClause s p).trans (forall_congr' fun x => h (push x s))⟩
theorem ex {R : (α → M) → M → Prop}
    (h : Rep E fun t : Option α → M => R (t ∘ some) (t none)) :
    Rep E fun s => ∃ x, R s x := by
  obtain ⟨p,h⟩ := h
  let _ := interpret E
  exact ⟨exist p,fun s => (existClause s p).trans (exists_congr fun x => h (push x s))⟩

theorem relabel (h : Rep E P) (f : α → β) : Rep E fun t => P (t ∘ f) := by
  obtain ⟨p,h⟩ := h
  let _ := interpret E
  exact ⟨Formula.relabel f p,fun t => Formula.realize_relabel.trans (h _)⟩

theorem each [Finite ι] {R : (α → M) → ι → Prop}
    (h : ∀ i, Rep E fun s => R s i) : Rep E fun s => ∀ i, R s i := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (b : Finset ι) : Rep E fun s => ∀ i ∈ b, R s i := by
    induction b using Finset.induction_on with
    | empty =>
      let _ := interpret E
      exact ⟨(⊥ : Form α).not,fun s => by simp [truth]⟩
    | @insert i b _ ih =>
      simpa only [Finset.forall_mem_insert] using (h i).conj ih
  simpa using aux Finset.univ

theorem tuples [Finite ι] {R : (α → M) → (ι → M) → Prop}
    (h : Rep E fun t : α ⊕ ι → M => R (t ∘ Sum.inl) (t ∘ Sum.inr)) :
    Rep E fun s => ∀ u, R s u := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ b : Finset ι, ∀ {γ : Type} (f : α → γ) (g : {i // i ∉ b} → γ),
      Rep E fun s => ∀ u, (∀ i (hi : i ∉ b), u i = s (g ⟨i,hi⟩)) → R (s ∘ f) u by
    simpa using this Finset.univ (id : α → α) (fun i => False.elim (i.property (Finset.mem_univ _)))
  intro b
  induction b using Finset.induction_on with
  | empty =>
    intro γ f g
    obtain ⟨p,hp⟩ := h.relabel (Sum.elim f (fun i => g ⟨i,by simp⟩))
    refine ⟨p,fun s => (hp s).trans ⟨?_,?_⟩⟩
    · intro r u hu
      obtain rfl : u = fun i => s (g ⟨i,by simp⟩) := funext fun i => hu i (by simp)
      exact r
    · exact fun r => r _ (fun _ _ => rfl)
  | @insert i b hi ih =>
    intro γ f g
    let l : {j // j ∉ b} → Option γ := fun j =>
      if e : j.val = i then none else some (g ⟨j.val,by simp [e,j.property]⟩)
    obtain ⟨p,hp⟩ := ih (some ∘ f) l
    let _ := interpret E
    refine ⟨univ p,fun s => (univClause s p).trans ⟨?_,?_⟩⟩
    · intro r u hu
      refine (hp (push (u i) s)).mp (r (u i)) u ?_
      intro j hj
      by_cases e : j = i
      · subst j; simp [push,l]
      · simpa [push,l,e] using hu j (by simp [e,hj])
    · intro r x
      refine (hp (push x s)).mpr fun u hu => r u ?_
      intro j hj
      have e : j ≠ i := fun h => hj (h.symm ▸ Finset.mem_insert_self i b)
      have hj : j ∉ b := fun h => hj (Finset.mem_insert_of_mem h)
      simpa [push,l,e] using hu j hj

end Rep
namespace Rep
theorem mem' (x y : α) : Rep E fun s => E (s x) (s y) := ⟨mem x y,fun _ => Iff.rfl⟩
theorem eq' (x y : α) : Rep E fun s => s x = s y := ⟨Core.eq x y,fun _ => Iff.rfl⟩
set_option linter.unusedSectionVars false
variable [Nonempty M]
theorem graph (x y : α) : Rep E fun s => graphOn E (s x) (s y) :=
  ⟨Core.functionGraph x y,fun s => realGraph x y s⟩
theorem value (x y z : α) : Rep E fun s => graphValue E (s x) (s y) (s z) :=
  ⟨Core.eval x y z,fun s => realEval x y z s⟩
theorem next (x y : α) : Rep E fun s => Omega.nextSet E (s x) (s y) := by
  let _ := interpret E
  refine ⟨univ ((mem none (some y)).iff (mem none (some x) ⊔ Core.eq none (some x))),?_⟩
  intro s
  simp only [truth,univClause,Formula.realize_iff,Formula.realize_sup,memReal,eqReal,
    Option.elim,Omega.nextSet]
theorem void (x : α) : Rep E fun s => Omega.voidSet E (s x) :=
  Rep.all (R := fun s y => ¬ E y (s x)) (Rep.mem' none (some x)).neg

theorem formula (p : Form ι) (f : ι → α) : Rep E fun s => truth E p (s ∘ f) :=
  (show Rep E (truth E p) from ⟨p,fun _ => Iff.rfl⟩).relabel f
end Rep

/- A path tracks a finite tuple, including the proposed witness in slot
none. Its coordinates are graphs on κ. At the transition from j+1 to j,
every coordinate is evaluated at the same argument a. Test asks for a
graph in the witness slot at each reachable nonzero level, and a witness
for p whenever one exists at level zero. Extending a path costs just one
change of value in each tracking graph. -/
def At (E : M → M → Prop) (f : ι → M) (n : M) (v : ι → M) :=
  ∀ i, graphValue E (f i) n (v i)
def Down (E : M → M → Prop) (k : M) (f : ι → M) (j : M) :=
  ∃ t, Omega.nextSet E j t ∧ ∃ a, E a k ∧ ∀ i, ∃ x y,
    graphValue E (f i) t x ∧ graphValue E (f i) j y ∧ graphOn E x k ∧ graphValue E x a y
def Path (E : M → M → Prop) (k n m : M) (u v : ι → M) :=
  ∃ f : ι → M, (∀ i, graphOn E (f i) k) ∧ At E f n u ∧ At E f m v ∧
    ∀ j, E j n → (E m j ∨ m = j) → Down E k f j
def Test (E : M → M → Prop) (k n : M) (p : Form (Option ι)) (u : Option ι → M) :=
  ∀ m, (E m n ∨ m = n) → ∀ v, Path E k n m u v →
    (Omega.voidSet E m → ((∃ z, truth E p (Rep.push z (v ∘ some))) → truth E p v)) ∧
    (¬ Omega.voidSet E m → graphOn E (v none) k)

variable [Nonempty M]
set_option linter.unusedSectionVars false
theorem repDown [Finite ι] (k : α) (f : ι → α) (j : α) :
    Rep E fun s => Down E (s k) (s ∘ f) (s j) := by
  unfold Down
  apply Rep.ex
  apply Rep.conj
  · exact Rep.next _ _
  apply Rep.ex
  apply Rep.conj
  · exact Rep.mem' _ _
  apply Rep.each
  intro i
  apply Rep.ex
  apply Rep.ex
  exact (Rep.value _ _ _).conj ((Rep.value _ _ _).conj
    ((Rep.graph _ _).conj (Rep.value _ _ _)))

theorem Rep.someTuple [Finite ι] {R : (α → M) → (ι → M) → Prop}
    (h : Rep E fun t : α ⊕ ι → M => R (t ∘ Sum.inl) (t ∘ Sum.inr)) :
    Rep E fun s => ∃ u, R s u := by
  simpa only [not_forall,not_not] using
    (Rep.tuples (R := fun s u => ¬ R s u) h.neg).neg

theorem repPath [Finite ι] (k n m : α) (u v : ι → α) :
    Rep E fun s => Path E (s k) (s n) (s m) (s ∘ u) (s ∘ v) := by
  unfold Path At
  apply Rep.someTuple
  apply Rep.conj
  · apply Rep.each; intro; exact Rep.graph _ _
  apply Rep.conj
  · apply Rep.each; intro; exact Rep.value _ _ _
  apply Rep.conj
  · apply Rep.each; intro; exact Rep.value _ _ _
  apply Rep.all
  apply Rep.impl
  · exact Rep.mem' _ _
  apply Rep.impl
  · exact (Rep.mem' _ _).disj (Rep.eq' _ _)
  exact repDown _ (fun i => some (Sum.inr i)) _

theorem repTest [Finite ι] (k n : α) (p : Form (Option ι)) (u : Option ι → α) :
    Rep E fun s => Test E (s k) (s n) p (s ∘ u) := by
  unfold Test
  apply Rep.all
  apply Rep.impl
  · exact (Rep.mem' _ _).disj (Rep.eq' _ _)
  apply Rep.tuples
  apply Rep.impl
  · exact repPath _ _ _ (fun i => Sum.inl (some (u i))) Sum.inr
  apply Rep.conj
  · apply Rep.impl
    · exact Rep.void _
    apply Rep.impl
    · apply Rep.ex
      obtain ⟨q,hq⟩ := Rep.formula (E := E) p
        (fun j => j.elim none (fun i => some (Sum.inr (some i) : Option α ⊕ Option ι)))
      refine ⟨q,fun s => (hq s).trans ?_⟩
      apply iff_of_eq
      apply congrArg (truth E p)
      funext i
      cases i <;> rfl
    exact Rep.formula p Sum.inr
  · exact (Rep.void _).neg.impl (Rep.graph _ _)

def TotalTest (E : M → M → Prop) (k n : M) (p : Form (Option ι)) :=
  ∀ v : ι → M, ∃ y, Test E k n p (Rep.push y v)

theorem repOutput [Finite ι] (k n : α) (p : Form (Option ι)) (u : ι → α) (y : α) :
    Rep E fun s => Test E (s k) (s n) p (Rep.push (s y) (s ∘ u)) := by
  obtain ⟨q,hq⟩ := repTest (E := E) k n p (Rep.push y u)
  refine ⟨q,fun s => (hq s).trans ?_⟩
  apply iff_of_eq
  apply congrArg (Test E (s k) (s n) p)
  funext i
  cases i <;> rfl

theorem repTotal [Finite ι] (k n : α) (p : Form (Option ι)) :
    Rep E fun s => TotalTest E (s k) (s n) p := by
  unfold TotalTest
  apply Rep.tuples
  apply Rep.ex
  exact repOutput _ _ p (some ∘ Sum.inr) _


structure Operations (E : M → M → Prop) (k : M) : Prop where
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  trans : transSet E k
  irr : ∀ i, E i k → ¬ E i i
  asym : ∀ i j, E i j → E j i → E j k → False
  select : ∀ {β : Type} [Finite β] (v : β → M) (R : (β → M) → M → M → Prop),
    Rep E (fun s : Option (Option β) → M => R (s ∘ some ∘ some) (s (some none)) (s none)) →
    (∀ x, E x k → ∃ y, R v x y) →
    ∃ g, graphOn E g k ∧ ∀ x y, graphValue E g x y → R v x y

variable {k n t m : M} {p : Form (Option ι)}

theorem Operations.const (op : Operations E k) (z : M) :
    ∃ g, graphOn E g k ∧ ∀ x, E x k → graphValue E g x z := by
  obtain ⟨g,gg,hg⟩ := op.select (fun _ : Unit => z) (fun v _ y => y = v ())
    (Rep.eq' none (some (some ()))) (fun x _ => ⟨z,rfl⟩)
  refine ⟨g,gg,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := (gg.1.2 x hx).exists
  exact (show y = z from hg x y hy) ▸ hy

theorem Operations.changeAt (op : Operations E k) {f : M} (gf : graphOn E f k)
    (ht : E t k) (z : M) : ∃ g, graphOn E g k ∧ graphValue E g t z ∧
      ∀ j y, j ≠ t → graphValue E f j y → graphValue E g j y := by
  obtain ⟨g,gg,hg⟩ := op.select ![t,z,f] (fun v x y =>
    (x = v 0 → y = v 1) ∧ (x ≠ v 0 → graphValue E (v 2) x y)) (by
      exact ((Rep.eq' _ _).impl (Rep.eq' _ _)).conj
        ((Rep.eq' _ _).neg.impl (Rep.value _ _ _))) (by
      intro x hx
      obtain ⟨y,hy⟩ := (gf.1.2 x hx).exists
      by_cases e : x = t
      · exact ⟨z,fun _ => rfl,fun h => (h e).elim⟩
      · exact ⟨y,fun h => (e h).elim,fun _ => hy⟩)
  obtain ⟨w,hw⟩ := (gg.1.2 t ht).exists
  have ew : w = z := (hg t w hw).1 rfl
  refine ⟨g,gg,ew ▸ hw,?_⟩
  intro j y ne hy
  have jk := (gf.1.1 j).mpr ⟨y,hy⟩
  obtain ⟨b,hb⟩ := (gg.1.2 j jk).exists
  exact (gf.1.2 j jk).unique ((hg j b hb).2 ne) hy ▸ hb

theorem Path.same {u v : ι → M} (h : Path E k n n u v) (hn : E n k) : u = v := by
  obtain ⟨f,g,x,y,_⟩ := h
  exact funext fun i => ((g i).1.2 n hn).unique (x i) (y i)

theorem Operations.stay (op : Operations E k) (hn : E n k) (u : ι → M) :
    Path E k n n u u := by
  choose f gf hf using fun i => op.const (u i)
  refine ⟨f,gf,fun i => hf i n hn,fun i => hf i n hn,?_⟩
  intro j jn h
  rcases h with e|rfl
  · exact (op.asym j n jn e hn).elim
  · exact (op.irr _ hn jn).elim

theorem Operations.extend (op : Operations E k) (ht : E t k) (s : Omega.nextSet E n t)
    {u v w : ι → M} {a : M} (ha : E a k) (gu : ∀ i, graphOn E (u i) k)
    (ev : At E u a v) (mn : E m n ∨ m = n) (h : Path E k n m v w) :
    Path E k t m u w := by
  obtain ⟨f,g,top,bot,d⟩ := h
  choose b gb hb old using fun i => op.changeAt (g i) ht (u i)
  have nt := (s n).mpr (.inr rfl)
  have mt := (s m).mpr mn
  have ne {j} (jt : E j t) : j ≠ t := by rintro rfl; exact op.irr _ ht jt
  refine ⟨b,gb,hb,fun i => old i m _ (ne mt) (bot i),?_⟩
  intro j jt mj
  rcases (s j).mp jt with jn|rfl
  · obtain ⟨l,sl,x,hx,r⟩ := d j jn mj
    have lt : l ≠ t := by
      rintro rfl
      have nj := (sl n).mp nt
      rcases nj with nj|rfl
      · exact op.asym j n jn nj (op.trans _ ht _ nt)
      · exact op.irr _ (op.trans _ ht _ nt) jn
    refine ⟨l,sl,x,hx,fun i => ?_⟩
    obtain ⟨z,y,hz,hy,e⟩ := r i
    exact ⟨z,y,old i l z lt hz,old i j y (ne jt) hy,e⟩
  · exact ⟨t,s,a,ha,fun i => ⟨_,_,hb i,old i _ _ (ne nt) (top i),gu i,ev i⟩⟩

theorem Operations.drop (op : Operations E k) (ht : E t k) (s : Omega.nextSet E n t)
    {u w : ι → M} (mn : E m n ∨ m = n) (h : Path E k t m u w) :
    ∃ a v, E a k ∧ (∀ i, graphOn E (u i) k) ∧ At E u a v ∧ Path E k n m v w := by
  obtain ⟨f,g,top,bot,d⟩ := h
  obtain ⟨l,sl,a,ha,r⟩ := d n ((s n).mpr (.inr rfl)) mn
  obtain rfl := op.ext l t fun z => (sl z).trans (s z).symm
  choose x v hx hv gx ev using r
  have e : x = u := funext fun i => ((g i).1.2 _ ht).unique (hx i) (top i)
  subst x
  exact ⟨a,v,ha,gx,ev,f,g,hv,bot,fun j jn => d j ((s j).mpr (.inl jn))⟩


theorem totalZero (hn : E n k) (z : Omega.voidSet E n) : TotalTest E k n p := by
  intro v
  obtain ⟨y,h⟩ : ∃ y, (∃ x, truth E p (Rep.push x v)) → truth E p (Rep.push y v) := by
    by_cases e : ∃ x, truth E p (Rep.push x v)
    · obtain ⟨x,hx⟩ := e
      exact ⟨x,fun _ => hx⟩
    · exact ⟨k,fun h => (e h).elim⟩
  refine ⟨y,?_⟩
  intro m hm w path
  rcases hm with e|rfl
  · exact (z m e).elim
  obtain rfl := path.same hn
  exact ⟨fun _ => h,fun bad => (bad z).elim⟩

theorem Operations.raise [Finite ι] (op : Operations E k) (ht : E t k)
    (s : Omega.nextSet E n t) (tot : TotalTest E k n p) : TotalTest E k t p := by
  intro u
  let R (b : Option (Option ι) → M) (x y : M) :=
    ∀ v : ι → M, (∀ i, graphOn E (b (some (some i))) (b none)) →
      (∀ i, graphValue E (b (some (some i))) x (v i)) →
        Test E (b none) (b (some none)) p (Rep.push y v)
  let b := Rep.push k (Rep.push n u)
  obtain ⟨g,gg,hg⟩ := op.select b R (by
    unfold R
    apply Rep.tuples
    apply Rep.impl
    · apply Rep.each; intro; exact Rep.graph _ _
    apply Rep.impl
    · apply Rep.each; intro; exact Rep.value _ _ _
    exact repOutput _ _ p Sum.inr _) (by
      intro x hx
      by_cases gu : ∀ i, graphOn E (u i) k
      · choose v hv using fun i => ((gu i).1.2 x hx).exists
        obtain ⟨y,hy⟩ := tot v
        refine ⟨y,fun w _ hw => ?_⟩
        have e : v = w := funext fun i => ((gu i).1.2 _ hx).unique (hv i) (hw i)
        subst w
        exact hy
      · exact ⟨k,fun _ h => (gu h).elim⟩)
  refine ⟨g,?_⟩
  intro m hm w path
  rcases hm with mt|rfl
  · have mn := (s m).mp mt
    obtain ⟨a,v,ha,graphs,ev,rest⟩ := op.drop ht s mn path
    have test : Test E k n p (Rep.push (v none) (v ∘ some)) :=
      hg a (v none) (ev none) (v ∘ some) (fun i => graphs (some i)) (fun i => ev (some i))
    have e : Rep.push (v none) (v ∘ some) = v := by funext i; cases i <;> rfl
    rw [e] at test
    exact test m mn w rest
  · have e := path.same ht
    subst w
    exact ⟨fun z => (z n ((s n).mpr (.inr rfl))).elim,fun _ => gg⟩

theorem Operations.lower (op : Operations E k) (ht : E t k)
    (s : Omega.nextSet E n t) {a : M} (ha : E a k)
    {u v : Option ι → M} (gu : ∀ i, graphOn E (u i) k)
    (ev : At E u a v) (test : Test E k t p u) : Test E k n p v :=
  fun m mn w path => test m (.inl ((s m).mpr mn)) w (op.extend ht s ha gu ev mn path)

variable {D X F δ : M}
local notation "DomD" => {x : M // E x D}
local notation "ED" => (fun a b : DomD => E (Subtype.val a) (Subtype.val b))

open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
theorem operations (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (tr : transSet E D) {K : DomD} (ok : isOrdSet E K.val)
    (cl : Hull.Closed E D K.val) : Operations ED K := by
  refine ⟨?_,fun i hi j hj => ok.1 _ hi _ hj,fun i hi => ok.2.2.1 _ hi,?_,?_⟩
  · intro x y h
    apply Subtype.ext
    exact extSet H fun z =>
      ⟨fun hz => (h ⟨z,tr _ x.property z hz⟩).mp hz,
       fun hz => (h ⟨z,tr _ y.property z hz⟩).mpr hz⟩
  · intro i j ij ji jk
    exact ok.2.2.1 _ jk ((ordMember ok jk).1 _ ij _ ji)
  · intro β _ v R rep tot
    obtain ⟨q,hq⟩ := rep
    obtain ⟨g,gg,out,hg⟩ := Hull.pickInside H ac tr K.property q v (by
      intro a ha
      obtain ⟨b,hb⟩ := tot a ha
      exact ⟨b,(hq (Hull.env v a b)).mpr hb⟩)
    let G : DomD := ⟨g,cl g gg out⟩
    exact ⟨G,(Hull.graphAbs tr G K).mpr gg,fun x y h =>
      (hq (Hull.env v x y)).mp (hg x y ((Hull.valAbs tr G x y).mp h))⟩


-- Only demand witnesses when the lifted problem is total. Totality at
-- depth n implies totality at its successor, even for nonstandard n.
def Stable (K : DomD) (X Z : M) (p : Form (Option ι)) :=
  ∀ n : DomD, E n.val X → E n.val K.val → TotalTest ED K n p →
    ∀ v : ι → DomD, (∀ i, E (v i).val Z) →
    ∃ y : DomD, E y.val Z ∧ Test ED K n p (Rep.push y v)

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

def Expressed (E : M → M → Prop) (D X k : M) (P : M → Prop) :=
  ∃ q : Rel 3, ∀ i Z, setIncl E Z D →
    (instanceRel E q ![D,X,k] i Z ↔ P Z)

theorem stableExpressed [Finite ι] (K : DomD) (xd : setIncl E X D) (p : Form (Option ι)) :
    Expressed E D X K.val (fun Z => Stable K X Z p) := by
  let _ : Nonempty DomD := ⟨K⟩
  obtain ⟨a,ha⟩ := repTotal (E := ED) (some ()) none p
  obtain ⟨b,hb⟩ := repOutput (E := ED) (↑₂ (none : Option ι)) v1 p
    (fun i => ↑₂ (some i)) v0
  let T (d k n : M) := truth E (translate (mem v0 v1) some a)
    (Rep.push d (Rep.push n (fun _ => k)))
  let B (d k n : M) (u : ι → M) (y : M) := truth E (translate (mem v0 v1) some b)
    (Rep.push d (Rep.push y (Rep.push n (Rep.push k u))))
  have ht (n : DomD) : T D K.val n.val ↔ TotalTest ED K n p := by
    let v := Rep.push n (fun _ : Unit => K)
    refine Iff.trans ?_ ((setInterpretation E D a v).symm.trans (ha v))
    apply iff_of_eq
    unfold T
    apply congrArg (truth E _)
    funext i
    rcases i with (_|_|i) <;> rfl
  have hb' (n : DomD) (v : ι → DomD) (y : DomD) :
      B D K.val n.val (Subtype.val ∘ v) y.val ↔ Test ED K n p (Rep.push y v) := by
    let w := Rep.push y (Rep.push n (Rep.push K v))
    refine Iff.trans ?_ ((setInterpretation E D b w).symm.trans (hb w))
    apply iff_of_eq
    unfold B
    apply congrArg (truth E _)
    funext i
    rcases i with (_|_|_|_|i) <;> rfl
  let P (d x k z : M) := ∀ n, E n x → E n k → T d k n →
    ∀ v : ι → M, (∀ i, E (v i) z) → ∃ y, E y z ∧ B d k n v y
  have rt {β : Type} (d k n : β) : Rep E fun s => T (s d) (s k) (s n) := by
    obtain ⟨q,hq⟩ := Rep.formula (E := E) (translate (mem v0 v1) some a)
      (Rep.push d (Rep.push n (fun _ => k)))
    refine ⟨q,fun s => (hq s).trans (iff_of_eq (congrArg (truth E _) ?_))⟩
    funext i
    rcases i with (_|_|i) <;> rfl
  have rb {β : Type} (d k n : β) (u : ι → β) (y : β) :
      Rep E fun s => B (s d) (s k) (s n) (s ∘ u) (s y) := by
    obtain ⟨q,hq⟩ := Rep.formula (E := E) (translate (mem v0 v1) some b)
      (Rep.push d (Rep.push y (Rep.push n (Rep.push k u))))
    refine ⟨q,fun s => (hq s).trans (iff_of_eq (congrArg (truth E _) ?_))⟩
    funext i
    rcases i with (_|_|_|_|i) <;> rfl
  have rp : Rep E (fun s : Option (Option (Fin 3)) → M =>
      P (s (↑₂ 0)) (s (↑₂ 1)) (s (↑₂ 2)) (s v0)) := by
    unfold P
    apply Rep.all
    apply Rep.impl
    · exact Rep.mem' _ _
    apply Rep.impl
    · exact Rep.mem' _ _
    apply Rep.impl
    · exact rt _ _ _
    apply Rep.tuples
    apply Rep.impl
    · apply Rep.each; intro; exact Rep.mem' _ _
    apply Rep.ex
    apply Rep.conj
    · exact Rep.mem' _ _
    exact rb _ _ _ (some ∘ Sum.inr) _
  obtain ⟨q,hq⟩ := rp
  refine ⟨q,fun i Z zd => (hq (Rep.push Z (Rep.push i ![D,X,K.val]))).trans ?_⟩
  change P D X K.val Z ↔ _
  constructor
  · intro h n nx nk tot v vz
    obtain ⟨y,yz,r⟩ := h n.val nx nk ((ht n).mpr tot) (Subtype.val ∘ v) vz
    exact ⟨⟨y,zd y yz⟩,yz,(hb' n v ⟨y,zd y yz⟩).mp r⟩
  · intro h n nx nk tot v vz
    let N : DomD := ⟨n,xd n nx⟩
    let V : ι → DomD := fun i => ⟨v i,zd _ (vz i)⟩
    obtain ⟨y,yz,r⟩ := h N nx nk ((ht N).mp tot) V vz
    exact ⟨y.val,yz,(hb' N V y).mpr r⟩


open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
variable {K : {x : M // E x D}} {Z W : M}

structure Background (K : DomD) (X : M) : Prop where
  zf : modelsZF E
  tr : transSet E D
  ok : isOrdSet E K.val
  lim : limitAt E K.val
  el : elementaryPart E D X
  kx : E K.val X
  op : Operations ED K

theorem Background.base (c : Background K X) [Finite ι] (p : Form (Option ι)) :
    Stable K X X p := by
  let _ : Nonempty DomD := ⟨K⟩
  obtain ⟨q,hq⟩ := repOutput (E := ED) (↑₂ (none : Option ι)) v1 p
    (fun i => ↑₂ (some i)) v0
  intro n nx nk tot v vx
  let w := Rep.push n (Rep.push K v)
  have h (y) := hq (Rep.push y w)
  obtain ⟨y,hy⟩ := tot v
  obtain ⟨z,zx,hz⟩ := c.el.2.2 q w (by
    rintro (_|_|i)
    · exact nx
    · exact c.kx
    · exact vx i) ⟨y,(h y).mpr hy⟩
  exact ⟨z,zx,(h z).mp hz⟩

theorem Background.zero (c : Background K X) :
    ∃ n : DomD, E n.val X ∧ E n.val K.val ∧ Omega.voidSet ED n := by
  let _ : Nonempty DomD := ⟨K⟩
  obtain ⟨q,hq⟩ := (Rep.mem' (E := ED) (none : Option Unit) (some ())).conj (Rep.void none)
  obtain ⟨x,hx⟩ : ∃ x, E x K.val := Classical.byContradiction fun h =>
    c.lim.1 fun x hx => h ⟨x,hx⟩
  obtain ⟨z,hz,m⟩ := c.ok.2.1 K.val (fun _ => id) ⟨x,hx⟩
  let Z : DomD := ⟨z,c.tr _ K.property z hz⟩
  let v := fun _ : Unit => K
  obtain ⟨n,nx,h⟩ := c.el.2.2 q v (fun _ => c.kx)
    ⟨Z,(hq (Rep.push Z v)).mpr ⟨hz,fun y e => m y.val (c.ok.1 z hz y.val e) e⟩⟩
  exact ⟨n,nx,(hq (Rep.push n v)).mp h⟩

theorem Background.succ (c : Background K X) {n : DomD} (nx : E n.val X) (nk : E n.val K.val) :
    ∃ t : DomD, E t.val X ∧ E t.val K.val ∧ Omega.nextSet ED n t := by
  let _ : Nonempty DomD := ⟨K⟩
  obtain ⟨q,hq⟩ := (Rep.mem' (E := ED) (none : Option (Option Unit)) v1).conj
    (Rep.next (↑₂ ()) none)
  obtain ⟨t,ot,s⟩ := HierarchyProof.successorOrd c.zf (ordMember c.ok nk)
  have tk : E t K.val := by
    obtain ⟨j,hj,nj⟩ := higher c.ok c.lim nk
    have oj := ordMember c.ok hj
    rcases (ordinalComparison E c.zf t j ot oj).1 with tj|e|jt
    · exact c.ok.1 j hj t tj
    · exact e.symm ▸ hj
    rcases (s j).mp jt with jn|rfl
    · exact (c.op.asym n ⟨j,c.tr _ K.property j hj⟩ nj jn hj).elim
    · exact (c.ok.2.2.1 _ hj nj).elim
  let T : DomD := ⟨t,c.tr _ K.property t tk⟩
  let v := Rep.push K (fun _ : Unit => n)
  have st : Omega.nextSet ED n T := fun x =>
    (s x.val).trans (or_congr_right (iff_of_eq (propext ⟨Subtype.ext,congrArg Subtype.val⟩)))
  obtain ⟨b,bx,h⟩ := c.el.2.2 q v (by rintro (_|i); exact c.kx; exact nx)
    ⟨T,(hq (Rep.push T v)).mpr ⟨tk,st⟩⟩
  exact ⟨b,bx,(hq (Rep.push b v)).mp h⟩

theorem Stable.witness (st : Stable K X Z p) (c : Background K X)
    (v : ι → DomD) (vz : ∀ i, E (v i).val Z)
    (h : ∃ y, truth ED p (Rep.push y v)) :
    ∃ y : DomD, E y.val Z ∧ truth ED p (Rep.push y v) := by
  let _ : Nonempty DomD := ⟨K⟩
  obtain ⟨n,nx,nk,zero⟩ := c.zero
  obtain ⟨y,yz,r⟩ := st n nx nk (totalZero nk zero) v vz
  exact ⟨y,yz,(r n (.inr rfl) _ (c.op.stay nk _)).1 zero h⟩

def constP : Form (Option Bool) := Core.functionGraph v0 (some false) ⊓
  Core.ball (some false) (Core.eval v1 v0 (↑₂ true))

theorem Stable.wrap (st : Stable K X Z constP) (c : Background K X)
    (kz : E K.val Z) {a y} (ha : E a K.val) (yd : E y D) (yz : E y Z) :
    inMeasureHull E Z K.val a y := by
  let _ : Nonempty DomD := ⟨K⟩
  let _ := interpret ED
  let Y : DomD := ⟨y,yd⟩
  let v : Bool → DomD := fun b => if b then Y else K
  have sp (g : DomD) : truth ED constP (Rep.push g v) ↔
      graphOn ED g K ∧ ∀ i : DomD, E i.val K.val → graphValue ED g i Y := by
    simp only [truth,constP,Formula.realize_inf,Core.ball,univClause,Formula.realize_imp,
      realGraph (E := ED),memReal (E := ED),realEval (E := ED),Rep.push,Option.elim]
    rfl
  obtain ⟨f,hf⟩ := c.op.const Y
  obtain ⟨g,gz,hg⟩ := st.witness c v (by intro i; cases i; exact kz; exact yz)
    ⟨f,(sp f).mpr hf⟩
  obtain ⟨gg,e⟩ := (sp g).mp hg
  let A : DomD := ⟨a,c.tr _ K.property _ ha⟩
  exact ⟨g.val,gz,(Hull.graphAbs c.tr g K).mp gg,(Hull.valAbs c.tr g A Y).mp (e A ha)⟩

theorem Stable.step [Finite ι] (st : Stable K X Z p) (c : Background K X)
    (zd : setIncl E Z D) {a : M} (ha : E a K.val)
    (hw : ∀ y, E y W ↔ inMeasureHull E Z K.val a y) : Stable K X W p := by
  let _ : Nonempty DomD := ⟨K⟩
  let A : DomD := ⟨a,c.tr _ K.property a ha⟩
  intro n nx nk tot v vw
  obtain ⟨t,tx,tk,s⟩ := c.succ nx nk
  have rep (i : ι) : ∃ f : DomD, E f.val Z ∧ graphOn ED f K ∧ graphValue ED f A (v i) := by
    obtain ⟨f,fz,g,e⟩ := (hw _).mp (vw i)
    let b : DomD := ⟨f,zd f fz⟩
    exact ⟨b,fz,(Hull.graphAbs c.tr b K).mpr g,(Hull.valAbs c.tr b A (v i)).mpr e⟩
  choose u hu using rep
  obtain ⟨g,gz,r⟩ := st t tx tk (c.op.raise tk s tot) u (fun i => (hu i).1)
  have gg : graphOn ED g K :=
    (r t (.inr rfl) _ (c.op.stay tk _)).2 (fun e => e n ((s n).mpr (.inr rfl)))
  obtain ⟨y,gy⟩ := (gg.1.2 A ha).exists
  refine ⟨y,(hw _).mpr ⟨g.val,gz,(Hull.graphAbs c.tr g K).mp gg,
    (Hull.valAbs c.tr g A y).mp gy⟩,c.op.lower tk s (a := A) ha ?_ ?_ r⟩
  · rintro (_|i)
    · exact gg
    · exact (hu i).2.1
  · rintro (_|i)
    · exact gy
    · exact (hu i).2.2

theorem Stable.limit [Finite ι] (it : Iteration E K.val δ D X F)
    (c : Background K X) {i : M} (iz : graphValue E F i Z) (lim : isLimitOrdinal E i)
    (ih : ∀ j W, E j i → graphValue E F j W → Stable K X W p) : Stable K X Z p := by
  classical
  let _ := Fintype.ofFinite ι
  intro n nx nk tot v vz
  have ik := (it.1.1.1 i).mpr ⟨Z,iz⟩
  have collect (s : Finset ι) : ∃ j W, E j i ∧ graphValue E F j W ∧
      ∀ a ∈ s, E (v a).val W := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨j,ji⟩ : ∃ j, E j i := Classical.byContradiction fun h =>
        lim.2.1 fun j hj => h ⟨j,hj⟩
      obtain ⟨W,jw⟩ := (it.1.1.2 j (c.ok.1 i ik j ji)).exists
      exact ⟨j,W,ji,jw,by simp⟩
    | @insert a s _ h =>
      obtain ⟨j,W,ji,jw,hw⟩ := h
      obtain ⟨l,V,li,lv,av⟩ := (it.continuous c.ok iz lim _).mp (vz a)
      rcases lim.1.2.2.2.1 j ji l li with rfl|jl|lj
      · obtain rfl := (it.1.1.2 _ (c.ok.1 i ik _ li)).unique jw lv
        exact ⟨_,_,li,jw,(Finset.forall_mem_insert a s _).mpr ⟨av,hw⟩⟩
      · exact ⟨l,V,li,lv,(Finset.forall_mem_insert a s _).mpr
          ⟨av,fun b hb => it.mono c.ok jw lv jl _ (hw b hb)⟩⟩
      · exact ⟨j,W,ji,jw,(Finset.forall_mem_insert a s _).mpr
          ⟨it.mono c.ok lv jw lj _ av,hw⟩⟩
  obtain ⟨j,W,ji,jw,h⟩ := collect Finset.univ
  obtain ⟨y,yw,hy⟩ := ih j W ji jw n nx nk tot v (fun a => h a (Finset.mem_univ a))
  exact ⟨y,it.mono c.ok jw iz ji _ yw,hy⟩

theorem Iteration.into (it : Iteration E k δ D X F) {i} (iz : graphValue E F i Z) :
    setIncl E Z D := fun y hy => ((it.2 i Z iz y).mp hy).1

-- Carry the constant-function formula along with p. This ensures that
-- old parameters also have representatives in the next evaluation hull.
theorem Iteration.stable [Finite ι] (it : Iteration E K.val δ D X F)
    (c : Background K X) (p : Form (Option ι)) :
    ∀ i Z, graphValue E F i Z → Stable K X Z p ∧ Stable K X Z constP := by
  obtain ⟨a,ha⟩ := stableExpressed K c.el.1 p
  obtain ⟨b,hb⟩ := stableExpressed K c.el.1 constP
  let q : Rel 3 := (Core.ball v0 (mem v0 (↑₃ 0))).imp (a ⊓ b)
  let P (Z : M) := setIncl E Z D → Stable K X Z p ∧ Stable K X Z constP
  have sp (i Z) : instanceRel E q ![D,X,K.val] i Z ↔ P Z := by
    let _ := interpret E
    have h (zd : setIncl E Z D) := and_congr (ha i Z zd) (hb i Z zd)
    simp only [instanceRel,Core.satisfies,q,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_inf,memReal,Option.elim]
    exact imp_congr_right h
  suffices ∀ i Z, graphValue E F i Z → P Z from fun i Z iz => this i Z iz (it.into iz)
  apply stageInduction c.zf c.ok it.1 q ![D,X,K.val] P sp
  intro i Z iz ih zd
  have ik := (it.1.1.1 i).mpr ⟨Z,iz⟩
  by_cases z : Omega.voidSet E i
  · have e : Z = X := by
      refine extSet c.zf fun y => ⟨fun h => ?_,it.sub c.el.1 iz y⟩
      rcases ((it.2 i Z iz y).mp h).2 with h|⟨j,_,ji,_⟩
      · exact h
      · exact (z j ji).elim
    rw [e]
    exact ⟨c.base p,c.base constP⟩
  by_cases succ : ∃ j, Omega.nextSet E j i
  · obtain ⟨j,s⟩ := succ
    have ji := (s j).mpr (.inr rfl)
    have jk := c.ok.1 i ik j ji
    obtain ⟨W,jw⟩ := (it.1.1.2 j jk).exists
    have wd := it.into jw
    have prev := ih j W ji jw wd
    by_cases active : E δ j ∧ Good E K.val W j
    · have eq (y) : E y Z ↔ inMeasureHull E W K.val j y := by
        rw [it.successor c.ok jw iz s]
        constructor
        · rintro (yw|⟨_,_,_,_,r⟩)
          · exact prev.2.wrap c (it.sub c.el.1 jw _ c.kx) jk (wd _ yw) yw
          · exact r
        intro h
        by_cases yd : E y δ
        · exact .inl ((active.2 y).mp ⟨h,(ordMember c.ok jk).1 δ active.1 y yd⟩).1
        have hy : E y D := by
          obtain ⟨f,fw,_,v⟩ := h
          exact (Hull.valD c.tr (wd f fw) v).2
        exact .inr ⟨hy,active.1,active.2,yd,h⟩
      exact ⟨prev.1.step c wd jk eq,prev.2.step c wd jk eq⟩
    · have e : Z = W := by
        refine extSet c.zf fun y => (it.successor c.ok jw iz s y).trans (or_iff_left ?_)
        exact fun h => active ⟨h.2.1,h.2.2.1⟩
      rw [e]
      exact prev
  have lim : isLimitOrdinal E i := ⟨ordMember c.ok ik,z,succ⟩
  exact ⟨Stable.limit it c iz lim (fun j W ji jw => (ih j W ji jw (it.into jw)).1),
    Stable.limit it c iz lim (fun j W ji jw => (ih j W ji jw (it.into jw)).2)⟩

theorem Iteration.elementary (it : Iteration E K.val δ D X F) (c : Background K X) :
    ∀ i Z, graphValue E F i Z → elementaryPart E D Z := by
  intro i Z iz
  refine ⟨it.into iz,⟨K.val,it.sub c.el.1 iz _ c.kx⟩,?_⟩
  intro ι _ p v vz h
  exact (it.stable c p i Z iz).1.witness c v vz h

end Enlargement
open Enlargement

open private Hull.Closed Hull.graphClosed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasureHullStep
theorem measureHull : Specs.JointFoundations.FND02.measureHull_type.{w} := by
  intro M _ E H ac r q v hr k U θ D X mu kt reg hd el ux kx sm δ dk
  obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨o,ho,ok⟩ := mu.1.2
  have lk := infiniteInitialLimit E H k o ik ((realOmegaSet () (fun _ => o)).mp ho)
    (ik.1.1 o ok)
  have tr := (hr.2.2.2.1 θ D hd).1
  let K : {x // E x D} := ⟨k,el.1 k kx⟩
  have cl : Hull.Closed E D k := fun _ g h =>
    Hull.graphClosed H ac hr reg hd kt K.property g h
  have c : Background K X := ⟨H,tr,ik.1,lk,el,kx,operations H ac tr ik.1 cl⟩
  obtain ⟨F,it⟩ := buildIteration H ik.1 δ D X
  have elem := Iteration.elementary (K := K) it c
  exact finishChain H ac hr mu kt reg hd ux kx dk (it.chain H ac hr mu kt reg hd el ux kx sm elem)

namespace Enlargement
open Core.Truth Codes
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o D X F k δ f : M}
  {T : Machine E o} {P : Programs}

private theorem codedIff (C : Context T P) (Z : M) :
    (∃ e, Core.satisfies E (inclusion P false 0 1 2 3 4 5) ![Z,e,Z,D,f,D]) ↔
      Core.Hull.Elementary T P Z D f := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨sub,ag⟩ := (elementaryTruth E C.H o C.ho T P C.Lw C.R false Z e Z D f D).mp h
    exact ⟨e,sub,ag,matrixOfTuple E C.H o C.ho T P C.Lw C.R Z e D f sub ag⟩
  · rintro ⟨e,sub,ag,_⟩
    exact ⟨e,(elementaryTruth E C.H o C.ho T P C.Lw C.R false Z e Z D f D).mpr ⟨sub,ag⟩⟩

-- Use the same ambient relation at every stage. StructureOK rules out
-- extraneous entries, so any two codes of membership on D coincide.
private theorem membershipIff (C : Context T P) (hf : StructureOK E false D f D)
    (fd : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y)) (Z : M) :
    internalElementary E P D Z ↔ Core.Hull.Elementary T P Z D f := by
  constructor
  · rintro ⟨e,g,_,gd,h⟩
    have hg := ((elementaryTruth E C.H o C.ho T P C.Lw C.R false Z e Z D g D).mp h).1.2.1
    have sub (a b : M) (ha : StructureOK E false D a D)
        (ab : ∀ x y, E x D → E y D → (graphValue E a x y ↔ graphValue E b x y)) :
        setIncl E a b := by
      intro p hp
      obtain ⟨x,hx,y,hy,hp'⟩ := ha.2.1 p hp
      obtain ⟨q,hq,hq'⟩ := (ab x y hx hy).mp ⟨p,hp,hp'⟩
      exact (pairExists E C.H x y).unique hq' hp' ▸ hq
    have same (x y) (hx : E x D) (hy : E y D) := (gd x y hx hy).trans (fd x y hx hy).symm
    have eq : g = f := extSet C.H fun p =>
      ⟨sub g f hg same p,sub f g hf (fun x y a b => (same x y a b).symm) p⟩
    subst g
    exact (codedIff C Z).mp ⟨e,h⟩
  · rintro ⟨e,sub,ag,_⟩
    exact ⟨e,f,fun x y hx hy => ((sub.2.2.2 x hx).2 y hy).trans
      (fd x y (sub.2.2.1 x hx) (sub.2.2.1 y hy)),fd,
      (elementaryTruth E C.H o C.ho T P C.Lw C.R false Z e Z D f D).mpr ⟨sub,ag⟩⟩

private theorem codedUnion (C : Context T P) (hf : StructureOK E false D f D)
    (it : Iteration E k δ D X F) (ok : isOrdSet E k) {i Y : M}
    (ik : setIncl E i k) (ne : ¬ Omega.voidSet E i)
    (elem : ∀ j W, E j i → graphValue E F j W → Core.Hull.Elementary T P W D f)
    (un : ∀ x, E x Y ↔ ∃ j W, E j i ∧ graphValue E F j W ∧ E x W) :
    Core.Hull.Elementary T P Y D f := by
  obtain ⟨g,rg,_⟩ := existsRestriction E C.H F i
  have gg := restrOn C.H it.1 ik rg
  obtain ⟨R,hR,_⟩ := existsRange E C.H g
  have memR (W) : E W R ↔ ∃ j, E j i ∧ graphValue E F j W := by
    rw [hR]
    constructor
    · rintro ⟨j,h⟩
      refine ⟨j,(gg.1.1 j).mpr ⟨W,h⟩,?_⟩
      obtain ⟨p,hp,hq⟩ := h
      exact ⟨p,((rg p).mp hp).1,hq⟩
    · rintro ⟨j,ji,p,hp,hq⟩
      exact ⟨j,p,(rg p).mpr ⟨hp,j,ji,W,hq⟩,hq⟩
  refine elementaryUnion E C.H o C.ho T P C.Lw C.R D f hf R ?_ ?_ ?_ Y ?_
  · intro empty
    apply ne
    intro j ji
    obtain ⟨W,jw⟩ := (it.1.1.2 j (ik j ji)).exists
    exact empty W ((memR W).mpr ⟨j,ji,jw⟩)
  · intro W hw
    obtain ⟨j,ji,jw⟩ := (memR W).mp hw
    exact elem j W ji jw
  · intro A B ha hb
    obtain ⟨j,ji,ja⟩ := (memR A).mp ha
    obtain ⟨l,li,lb⟩ := (memR B).mp hb
    rcases ok.2.2.2.1 j (ik j ji) l (ik l li) with rfl|jl|lj
    · obtain rfl := (it.1.1.2 _ (ik _ ji)).unique ja lb
      exact ⟨_,ha,fun _ => id,fun _ => id⟩
    · exact ⟨B,hb,it.mono ok ja lb jl,fun _ => id⟩
    · exact ⟨A,ha,fun _ => id,it.mono ok lb ja lj⟩
  · intro x
    rw [un]
    constructor
    · rintro ⟨j,W,ji,jw,xw⟩
      exact ⟨W,(memR W).mpr ⟨j,ji,jw⟩,xw⟩
    · rintro ⟨W,hw,xw⟩
      obtain ⟨j,ji,jw⟩ := (memR W).mp hw
      exact ⟨j,W,ji,jw,xw⟩

private theorem codedStages (C : Context T P) (hf : StructureOK E false D f D)
    (fd : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y))
    (it : Iteration E k δ D X F) (ok : isOrdSet E k)
    (el : internalElementary E P D X)
    (next : ∀ j W, graphValue E F j W → internalElementary E P D W →
      ∃ V, (∀ y, E y V ↔ inMeasureHull E W k j y) ∧
        internalElementary E P D V ∧ setIncl E W V ∧ E j V) :
    ∀ i Z, graphValue E F i Z → Core.Hull.Elementary T P Z D f := by
  let a : Fin 6 → Option (Option (Option (Fin 2))) :=
    ![some none,none,some none,some (some (some 0)),some (some (some 1)),some (some (some 0))]
  let p : Rel 2 := exist (Formula.relabel a (inclusion P false 0 1 2 3 4 5))
  have sp (i Z) : instanceRel E p ![D,f] i Z ↔ Core.Hull.Elementary T P Z D f := by
    refine Iff.trans ?_ (codedIff C Z)
    let _ := interpret E
    unfold instanceRel p
    refine (existClause _ _).trans (exists_congr fun e => ?_)
    unfold Core.satisfies
    refine Formula.realize_relabel.trans ?_
    apply iff_of_eq
    congr 1
    funext t
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  apply stageInduction C.H ok it.1 p ![D,f] _ sp
  intro i Z iz ih
  have ik := (it.1.1.1 i).mpr ⟨Z,iz⟩
  by_cases z : Omega.voidSet E i
  · have eq : Z = X := by
      refine extSet C.H fun y => ⟨fun h => ?_,it.sub (Hull.toElementaryPart C el).1 iz y⟩
      rcases ((it.2 i Z iz y).mp h).2 with h|⟨j,_,ji,_⟩
      · exact h
      · exact (z j ji).elim
    rw [eq]
    exact (membershipIff C hf fd X).mp el
  by_cases succ : ∃ j, Omega.nextSet E j i
  · obtain ⟨j,s⟩ := succ
    have ji := (s j).mpr (.inr rfl)
    have jk := ok.1 i ik j ji
    obtain ⟨W,jw⟩ := (it.1.1.2 j jk).exists
    have prev := ih j W ji jw
    by_cases active : E δ j ∧ Good E k W j
    · obtain ⟨V,hv,ev,wv,_⟩ := next j W jw ((membershipIff C hf fd W).mpr prev)
      have eq : Z = V := by
        apply extSet C.H
        intro y
        rw [it.successor ok jw iz s]
        constructor
        · rintro (yw|⟨_,_,_,_,h⟩)
          · exact wv y yw
          · exact (hv y).mpr h
        intro yv
        have h := (hv y).mp yv
        by_cases yd : E y δ
        · exact .inl ((active.2 y).mp ⟨h,(ordMember ok jk).1 δ active.1 y yd⟩).1
        exact .inr ⟨(Hull.toElementaryPart C ev).1 y yv,active.1,active.2,yd,h⟩
      rw [eq]
      exact (membershipIff C hf fd V).mp ev
    · have eq : Z = W := by
        refine extSet C.H fun y => (it.successor ok jw iz s y).trans (or_iff_left ?_)
        exact fun h => active ⟨h.2.1,h.2.2.1⟩
      rw [eq]
      exact prev
  exact codedUnion C hf it ok (ok.1 i ik) z ih
    (it.continuous ok iz ⟨ordMember ok ik,z,succ⟩)

end Enlargement

theorem internalMeasureHull : Specs.JointFoundations.FND02.internalMeasureHull_type.{w} := by
  intro M _ E H ac o ho T P L R r q v hr k U θ D X mu kt reg hd el ux kx sm δ dk
  obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
  have C : Truth.Context T P := ⟨H,ho,L,R⟩
  obtain ⟨e,f,_,fd,inc⟩ := id el
  have hf := ((elementaryTruth E H o ho T P L R false X e X D f D).mp inc).1.2.1
  have ex := Hull.toElementaryPart C el
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  obtain ⟨a,ha,ak⟩ := mu.1.2
  have lk := infiniteInitialLimit E H k a ik ((realOmegaSet () (fun _ => a)).mp ha)
    (ik.1.1 a ak)
  have tr := (hr.2.2.2.1 θ D hd).1
  let K : {x // E x D} := ⟨k,ex.1 k kx⟩
  have cl : Hull.Closed E D k := fun _ g h =>
    Hull.graphClosed H ac hr reg hd kt K.property g h
  have c : Background K X := ⟨H,tr,ik.1,lk,ex,kx,operations H ac tr ik.1 cl⟩
  obtain ⟨F,it⟩ := buildIteration H ik.1 δ D X
  have elem := Iteration.elementary (K := K) it c
  have ch := it.chain H ac hr mu kt reg hd ex ux kx sm elem
  have stages := codedStages C hf fd it ik.1 el (by
    intro j W jw ew
    obtain ⟨_,sub,small,_⟩ := ch.stages j W jw
    exact (internalMeasureHullStep E H ac o ho T P L R r q Fin.elim0 hr k U θ D W mu kt reg hd
      ew (sub U ux) (sub k kx) small).1 j ((ch.graph.1.1 j).mpr ⟨W,jw⟩))
  obtain ⟨Y,un,_,rest⟩ := finishChainUnion H ac hr mu kt reg hd ux kx dk ch
  refine ⟨Y,(membershipIff C hf fd Y).mpr ?_,rest⟩
  refine codedUnion C hf it ik.1 (i := k) (fun _ => id) (fun h => h δ dk)
    (fun j W _ => stages j W) ?_
  intro x
  rw [un]
  constructor
  · rintro ⟨j,W,jw,xw⟩
    exact ⟨j,W,(ch.graph.1.1 j).mpr ⟨W,jw⟩,jw,xw⟩
  · rintro ⟨j,W,_,jw,xw⟩
    exact ⟨j,W,jw,xw⟩

end JointFoundations.FND02
