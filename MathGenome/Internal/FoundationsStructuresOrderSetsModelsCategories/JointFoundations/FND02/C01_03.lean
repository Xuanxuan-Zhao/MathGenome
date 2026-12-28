import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TransitiveClosure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetRecursion
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Recursion Core.ClassRec
open private extSet two unionSet memReal graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realEval closeZero closeNext restrOn restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private solF solReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SetRecursion

theorem closureAndSetRecursion : Specs.JointFoundations.FND02.closureAndSetRecursion_type.{w} := by
  intro M _ E H
  exact ⟨closureExists E H,fun p v A R wf h => (setRecursion E H p v A R wf h).2⟩

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type} {k : ℕ}
  {D : Dom k} {R : Rel k} {p : Rule k} {v : Fin k → M}
  {a b d f g x y o r : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private def pointF (D : Dom k) (u : Fin k → α) (x : α) : Form α :=
  Formula.relabel (fun i => i.elim x u) D

private theorem pointReal (D : Dom k) (u : Fin k → α) (x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (pointF D u x) s ↔ point E D (s ∘ u) (s x) := by
  let _ := interpret E
  unfold pointF point Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

private def edgeF (D : Dom k) (R : Rel k) (u : Fin k → α) (y x : α) : Form α :=
  pointF D u y ⊓ Formula.relabel (fun i => i.elim x (fun j => j.elim y u)) R

private theorem edgeReal (D : Dom k) (R : Rel k) (u : Fin k → α) (y x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (edgeF D R u y x) s ↔
      edge E D R (s ∘ u) (s y) (s x) := by
  let _ := interpret E
  unfold edgeF edge instanceRel Core.satisfies
  rw [Formula.realize_inf,pointReal,Formula.realize_relabel]
  apply and_congr_right'
  apply iff_of_eq
  congr 1
  funext i
  rcases i with (_ | _ | j) <;> rfl

private def predCode (D : Dom k) (R : Rel k) : Rel k :=
  exactSet (edgeF D R (fun i => ↑₃ i) v0 v2) v0

private theorem predSpec (D : Dom k) (R : Rel k) (v : Fin k → M) (x b : M) :
    instanceRel E (predCode D R) v x b ↔ predSet E D R v x b := by
  let _ := interpret E
  simp only [instanceRel, Core.satisfies, predCode, exactSet, univClause,
    Formula.realize_iff, memReal, edgeReal, Option.elim, Function.comp_def, predSet]

private theorem nextLayer (H : modelsZF E) (sl : setLikeRel E D R v) (a : M) :
    ∃! b, layer E D R v a b := by
  obtain ⟨c,hc,_⟩ := exactSubset E H D v a
  have total (x : M) (hx : E x c) : ∃! b, instanceRel E (predCode D R) v x b := by
    obtain ⟨b,hb⟩ := sl x ((hc x).mp hx).2
    refine ⟨b,(predSpec D R v x b).mpr hb,?_⟩
    intro d hd
    exact extSet H fun y => (((predSpec D R v x d).mp hd) y).trans (hb y).symm
  obtain ⟨s,hs,_⟩ := exactImage E H _ _ c total
  obtain ⟨b,hb⟩ := unionSet H s
  have l : layer E D R v a b := by
    intro y
    constructor
    · intro h
      obtain ⟨t,ht,hy⟩ := (hb y).mp h
      obtain ⟨x,hx,k⟩ := (hs t).mp ht
      exact ⟨x,((hc x).mp hx).1,((hc x).mp hx).2,(((predSpec D R v x t).mp k) y).mp hy⟩
    · rintro ⟨x,hx,hp,hy⟩
      obtain ⟨t,ht⟩ := sl x hp
      exact (hb y).mpr ⟨t,(hs t).mpr ⟨x,(hc x).mpr ⟨hx,hp⟩,
        (predSpec D R v x t).mpr ht⟩,(ht y).mpr hy⟩
  exact ⟨b,l,fun _ h => extSet H fun y => (h y).trans (l y).symm⟩

private def layerF (D : Dom k) (R : Rel k) (u : Fin k → α) (a b : α) : Form α :=
  exactSet (bex (↑₁ a) (pointF D (fun i => ↑₂ (u i)) v0 ⊓
    edgeF D R (fun i => ↑₂ (u i)) v1 v0)) b

private theorem layerReal (D : Dom k) (R : Rel k) (u : Fin k → α) (a b : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (layerF D R u a b) s ↔
      layer E D R (s ∘ u) (s a) (s b) := by
  let _ := interpret E
  simp only [layerF, exactSet, Core.bex, univClause, existClause, Formula.realize_iff,
    Formula.realize_inf, memReal, pointReal, edgeReal, Option.elim, Function.comp_def, layer]

private def layerStep (D : Dom k) (R : Rel k) : Rel k :=
  exist (exist (Core.eval v3 v1 v0 ⊓
    univ (univ ((Core.eval (↑₂ v3) v1 v0).imp (mem v3 v1).not)) ⊓
    layerF D R (fun i => ↑₄ i) v0 v2))

private theorem layerStepSpec (D : Dom k) (R : Rel k) (v : Fin k → M)
    (ord : ∀ i, E i o → transSet E i ∧ ¬ E i i)
    {n s : M} (hn : E n o) (hs : nextSet E n s) (hr : graphOn E r s)
    (ha : graphValue E r n a) :
    instanceRel E (layerStep D R) v r b ↔ layer E D R v a b := by
  let _ := interpret E
  simp only [instanceRel, Core.satisfies, layerStep, existClause, univClause, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, realEval, memReal, layerReal, Option.elim,
    Function.comp_def]
  have m := (hs n).mpr (.inr rfl)
  constructor
  · rintro ⟨j,t,⟨ht,hj⟩,l⟩
    rcases (hs j).mp ((hr.1.1 j).mpr ⟨t,ht⟩) with h | rfl
    · exact (hj n a ha h).elim
    · rwa [← (hr.1.2 j m).unique ht ha]
  · intro l
    refine ⟨n,a,⟨ha,?_⟩,l⟩
    intro j t ht h
    apply (ord n hn).2
    rcases (hs j).mp ((hr.1.1 j).mpr ⟨t,ht⟩) with hj | rfl
    · exact (ord n hn).1 j hj n h
    · exact h

theorem predecessorLayers : Specs.JointFoundations.FND02.predecessorLayers_type.{w} := by
  intro M _ E H k D R v sl o ho x hx
  have ord := omegaOrder E H o ho
  have tr (i : M) (hi : E i o) := And.intro (ord.2 i hi).1 (ord.2 i hi).2.1
  have total (i : M) (hi : E i o) (ne : ¬ voidSet E i) (r : M) (hr : graphOn E r i) :
      ∃! b, instanceRel E (layerStep D R) v r b := by
    obtain ⟨n,hn,hs⟩ := (ord.2 i hi).2.2.1.resolve_left ne
    obtain ⟨a,ha⟩ := (hr.1.1 n).mp ((hs n).mpr (.inr rfl))
    have spec (b : M) := layerStepSpec (b := b) D R v tr hn hs hr ha
    obtain ⟨b,hb,u⟩ := nextLayer H sl a
    exact ⟨b,(spec b).mpr hb,fun t h => u t ((spec t).mp h)⟩
  obtain ⟨c,hc⟩ := two H x x
  obtain ⟨f,hf⟩ := (omegaRecursion E H o ho _ _ c total).2.1.exists
  have base (z : M) (hz : voidSet E z) (a : M) (ha : graphValue E f z a) (y : M) :
      E y a ↔ y = x := by
    have h := closeZero H ho.1 hz
    obtain ⟨t,ht,r,_,l⟩ := hf.2 z h
    rw [(hf.1.1.2 z h).unique ha ht,(l.resolve_right (fun m => m.1 hz)).2]
    exact (hc y).trans or_self_iff
  have step (n s a b : M) (hn : E n o) (hs : nextSet E n s)
      (ha : graphValue E f n a) (hb : graphValue E f s b) : layer E D R v a b := by
    have h := closeNext H ho.1 hn hs
    obtain ⟨t,ht,r,hr,l⟩ := hf.2 s h
    have eq := (hf.1.1.2 s h).unique ht hb
    subst t
    have m := (hs n).mpr (.inr rfl)
    have hna : graphValue E r n a := by
      obtain ⟨z,hz,q⟩ := ha
      exact ⟨z,(hr z).mpr ⟨hz,n,m,a,q⟩,q⟩
    exact (layerStepSpec D R v tr hn hs (restrOn H hf.1 (ord.1 s h) hr) hna).mp
      (l.resolve_left (fun j => j.1 n m)).2
  obtain ⟨u,hu,_⟩ := existsRange E H f
  obtain ⟨d,hd⟩ := unionSet H u
  have entry (y : M) : E y d ↔ ∃ n, E n o ∧ ∃ a, graphValue E f n a ∧ E y a := by
    rw [hd]
    constructor
    · rintro ⟨a,ha,hy⟩
      obtain ⟨n,hn⟩ := (hu a).mp ha
      exact ⟨n,(hf.1.1.1 n).mpr ⟨a,hn⟩,a,hn,hy⟩
    · rintro ⟨n,_,a,ha,hy⟩
      exact ⟨a,(hu a).mpr ⟨n,ha⟩,hy⟩
  have sub : inside E D v d := by
    intro y hy
    obtain ⟨i,hi,b,hb,h⟩ := (entry y).mp hy
    rcases (ord.2 i hi).2.2.1 with hz | ⟨n,hn,hs⟩
    · rwa [(base i hz b hb y).mp h]
    obtain ⟨a,ha⟩ := (hf.1.1.1 n).mp hn
    obtain ⟨_,_,_,e⟩ := (step n i a b hn hs ha hb y).mp h
    exact e.1
  refine ⟨f,d,⟨hf.1,base,step,entry⟩,⟨sub,?_⟩,?_,?_⟩
  · intro t ht y e
    obtain ⟨n,hn,a,ha,h⟩ := (entry t).mp ht
    obtain ⟨s,l,hs⟩ := ho.1.2 n hn
    obtain ⟨b,hb⟩ := (hf.1.1.1 s).mp l
    exact (entry y).mpr ⟨s,l,b,hb,(step n s a b hn hs ha hb y).mpr ⟨t,h,sub t ht,e⟩⟩
  · obtain ⟨z,hz,h⟩ := ho.1.1
    obtain ⟨a,ha⟩ := (hf.1.1.1 z).mp hz
    exact (entry x).mpr ⟨z,hz,a,ha,(base z h a ha x).mpr rfl⟩
  · intro B hB h₀
    have bound : ∀ n, E n o → ∀ a, graphValue E f n a → incl E a B := by
      refine indBy H ho (fun n => ∀ a, graphValue E f n a → incl E a B)
        (k := 2) (univ ((Core.eval (↑₂ 0) v1 v0).imp (Core.subset v0 (↑₂ 1)))) ![f,B] ?_ ?_ ?_
      · intro n
        let _ := interpret E
        simp only [Core.satisfies, Core.subset, Core.ball, univClause, Formula.realize_imp,
          realEval, memReal, Option.elim, incl]
        rfl
      · intro z hz a ha y hy
        rwa [(base z hz a ha y).mp hy]
      · intro n s hn hs ih b hb y hy
        obtain ⟨a,ha⟩ := (hf.1.1.1 n).mp hn
        obtain ⟨t,ht,_,e⟩ := (step n s a b hn hs ha hb y).mp hy
        exact hB.2 t (ih a ha t ht) y e
    intro y hy
    obtain ⟨n,hn,a,ha,h⟩ := (entry y).mp hy
    exact bound n hn a ha y h

private theorem pairReal (x y z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.pair x y z) s ↔
      kuratowski E (s x) (s y) (s z) :=
  (graphFormulas E s x y z).1

private theorem representOn (H : modelsZF E) (D : Dom k) (R : Rel k) (v : Fin k → M)
    (a : M) : ∃ r, represents E D R v a r := by
  obtain ⟨c,hc,_⟩ := existsProduct E H a a
  obtain ⟨r,hr⟩ := cut H c (fun z => ∃ y x, kuratowski E y x z ∧ edge E D R v y x)
    (exist (exist (Core.pair v1 v0 v2 ⊓ edgeF D R (fun i => ↑₃ i) v1 v0))) v (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies, existClause, Formula.realize_inf, pairReal, edgeReal,
        Option.elim, Function.comp_def])
  refine ⟨r,?_⟩
  intro y hy x hx
  constructor
  · rintro ⟨z,hz,q⟩
    obtain ⟨u,t,l,e⟩ := ((hr z).mp hz).2
    obtain ⟨rfl,rfl⟩ := (pairEquality E H y x u t z z q l).mp rfl
    exact e
  · intro e
    obtain ⟨z,q,_⟩ := pairExists E H y x
    exact ⟨z,(hr z).mpr ⟨(hc z).mpr ⟨y,hy,x,hx,q⟩,y,x,q,e⟩,q⟩

private theorem samePred (ha : downward E D R v a) (hr : represents E D R v a r)
    (hx : E x a) : predecessors E a r x b ↔ predSet E D R v x b := by
  have h (y : M) : (E y a ∧ graphValue E r y x) ↔ edge E D R v y x :=
    ⟨fun t => (hr y t.1 x hx).mp t.2,fun e =>
      let hy := ha.2 x hx y e
      ⟨hy,(hr y hy x hx).mpr e⟩⟩
  exact ⟨fun l y => (l y).trans (h y),fun l y => (l y).trans (h y).symm⟩

private theorem onSet (ha : downward E D R v a) (hr : represents E D R v a r)
    (wf : wellFoundedSets E D R v) (tot : classTotal E D R v p) :
    minimalProperty E a r ∧ totalRule E p v a r := by
  constructor
  · intro c sub ne
    obtain ⟨x,hx,m⟩ := wf c (fun t h => ha.1 t (sub t h)) ne
    exact ⟨x,hx,fun y hy e => m y hy ((hr y (sub y hy) x (sub x hx)).mp e)⟩
  · intro x hx b hb
    exact tot x (ha.1 x hx) b ((samePred ha hr hx).mp hb)

private theorem promote (ha : downward E D R v a) (hr : represents E D R v a r)
    (sub : incl E d a) (hf : localSolution E D R v p d f) : solution E p v a r d f := by
  obtain ⟨hd,s,hs,l⟩ := hf
  refine ⟨⟨sub,fun x hx y hy e => hd.2 x hx y ((hr y hy x (sub x hx)).mp e)⟩,l.2.1,?_⟩
  intro x hx
  obtain ⟨b,hb,k⟩ := l.2.2 x hx
  exact ⟨b,(samePred ha hr (sub x hx)).mpr ((samePred hd hs hx).mp hb),k⟩

private theorem localUnique (H : modelsZF E) (wf : wellFoundedSets E D R v)
    (tot : classTotal E D R v p) (ha : downward E D R v a) :
    ∃! f, localSolution E D R v p a f := by
  obtain ⟨r,hr⟩ := representOn H D R v a
  obtain ⟨m,t⟩ := onSet ha hr wf tot
  obtain ⟨f,hf,u⟩ := (setRecursion E H p v a r m t).2
  exact ⟨f,⟨ha,r,hr,hf⟩,fun g hg => u g (promote ha hr (fun _ => id) hg)⟩

private theorem overlap (H : modelsZF E) (wf : wellFoundedSets E D R v)
    (tot : classTotal E D R v p) (hf : localSolution E D R v p a f)
    (hg : localSolution E D R v p b g) (hx : E x a) (hx' : E x b)
    (hy : graphValue E f x y) : graphValue E g x y := by
  obtain ⟨c,hc⟩ := two H a b
  obtain ⟨d,hd⟩ := unionSet H c
  have h (t : M) : E t d ↔ E t a ∨ E t b := by
    rw [hd]
    constructor
    · rintro ⟨u,hu,ht⟩
      rcases (hc u).mp hu with rfl | rfl
      · exact .inl ht
      · exact .inr ht
    · exact Or.rec (fun l => ⟨a,(hc a).mpr (.inl rfl),l⟩)
        (fun l => ⟨b,(hc b).mpr (.inr rfl),l⟩)
  have closed : downward E D R v d := by
    refine ⟨fun t ht => ((h t).mp ht).elim (hf.1.1 t) (hg.1.1 t),?_⟩
    intro t ht u e
    exact (h u).mpr (((h t).mp ht).imp (fun l => hf.1.2 t l u e) (fun l => hg.1.2 t l u e))
  obtain ⟨r,hr⟩ := representOn H D R v d
  obtain ⟨m,t⟩ := onSet closed hr wf tot
  exact solutionAgreement E H p v d r m t a f b g
    (promote closed hr (fun i l => (h i).mpr (.inl l)) hf)
    (promote closed hr (fun i l => (h i).mpr (.inr l)) hg) x hx hx' y hy

private def downwardF (D : Dom k) (R : Rel k) (u : Fin k → α) (a : α) : Form α :=
  ball a (pointF D (fun i => ↑₁ (u i)) v0) ⊓
    ball a (univ ((edgeF D R (fun i => ↑₂ (u i)) v0 v1).imp (mem v0 (↑₂ a))))

private theorem downwardReal (D : Dom k) (R : Rel k) (u : Fin k → α) (a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (downwardF D R u a) s ↔
      downward E D R (s ∘ u) (s a) := by
  let _ := interpret E
  simp only [downwardF, Core.ball, univClause, Formula.realize_imp, Formula.realize_inf,
    pointReal, edgeReal, memReal, Function.comp_def, Option.elim, downward, inside]

private def repF (D : Dom k) (R : Rel k) (u : Fin k → α) (a r : α) : Form α :=
  ball a (ball (↑₁ a) ((Core.eval (↑₂ r) v1 v0).iff
    (edgeF D R (fun i => ↑₂ (u i)) v1 v0)))

private theorem repReal (D : Dom k) (R : Rel k) (u : Fin k → α) (a r : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (repF D R u a r) s ↔
      represents E D R (s ∘ u) (s a) (s r) := by
  let _ := interpret E
  simp only [repF, Core.ball, univClause, Formula.realize_imp, Formula.realize_iff,
    realEval, edgeReal, memReal, Function.comp_def, Option.elim, represents]

-- Quantify over any closed set containing the input. Agreement makes the
-- resulting values exactly those obtained on the least such set.
private def classFormula (D : Dom k) (R : Rel k) (p : Rule k) : Rel k :=
  exist (exist (mem v3 v1 ⊓
    ((downwardF D R (fun i => ↑₄ i) v1 ⊓
      exist (repF D R (fun i => some (↑₄ i)) v2 v0 ⊓
        solF p (fun i => some (↑₄ i)) v2 v0 v2 v1)) ⊓ Core.eval v0 v3 v2)))

private theorem formulaSpec (D : Dom k) (R : Rel k) (p : Rule k) (v : Fin k → M) (x y : M) :
    instanceRel E (classFormula D R p) v x y ↔
      ∃ a f, E x a ∧ localSolution E D R v p a f ∧ graphValue E f x y := by
  let _ := interpret E
  simp only [instanceRel, Core.satisfies, classFormula, existClause, Formula.realize_inf,
    memReal, downwardReal, repReal, solReal, realEval, Function.comp_def, Option.elim,
    localSolution]

private theorem localIff (H : modelsZF E) (wf : wellFoundedSets E D R v)
    (tot : classTotal E D R v p) (hf : localSolution E D R v p a f)
    (hx : E x a) (y : M) :
    graphValue E f x y ↔ instanceRel E (classFormula D R p) v x y := by
  rw [formulaSpec]
  refine ⟨fun hy => ⟨a,f,hx,hf,hy⟩,?_⟩
  rintro ⟨b,g,hb,hg,hy⟩
  exact overlap H wf tot hg hf hb hx hy

private theorem formulaSolves (H : modelsZF E) (sl : setLikeRel E D R v)
    (wf : wellFoundedSets E D R v) (tot : classTotal E D R v p) :
    solves E D R v p (instanceRel E (classFormula D R p) v) := by
  constructor
  · intro x y h
    obtain ⟨a,f,hx,hf,_⟩ := (formulaSpec D R p v x y).mp h
    exact hf.1.1 x hx
  intro x hx
  obtain ⟨o,ho,_⟩ := (omegaExists E H).exists
  obtain ⟨_,a,_,ha,hxa,_⟩ := predecessorLayers E H D R v sl o ho x hx
  obtain ⟨f,hf,_⟩ := localUnique H wf tot ha
  have val := localIff H wf tot hf hxa
  obtain ⟨_,r,hr,l⟩ := hf
  obtain ⟨b,hb,g,hg,y,hy,rule⟩ := l.2.2 x hxa
  have pred := (samePred ha hr hxa).mp hb
  have sub : incl E b a := fun t ht => ha.2 x hxa t ((pred t).mp ht)
  have out := (val y).mp hy
  refine ⟨⟨y,out,fun z hz => (l.2.1.1.2 x hxa).unique ((val z).mpr hz) hy⟩,
    b,pred,g,restrOn H l.2.1 sub hg,?_,y,out,rule⟩
  intro t ht z
  rw [← localIff H wf tot (a := a) (f := f) ⟨ha,r,hr,l⟩ (sub t ht) z]
  constructor
  · rintro ⟨w,hw,q⟩
    exact ⟨w,((hg w).mp hw).1,q⟩
  · rintro ⟨w,hw,q⟩
    exact ⟨w,(hg w).mpr ⟨hw,t,ht,z,q⟩,q⟩

-- Replacement makes the competing graph on a closed set into an object
-- of the model, so set-level uniqueness applies even with new parameters.
private theorem restrictCompetitor (H : modelsZF E) {l : ℕ} {s : Rel l} {u : Fin l → M}
    (hs : solves E D R v p (instanceRel E s u)) (ha : downward E D R v a) :
    ∃ f, localSolution E D R v p a f ∧
      ∀ x y, graphValue E f x y ↔ E x a ∧ instanceRel E s u x y := by
  obtain ⟨r,hr⟩ := representOn H D R v a
  obtain ⟨f,⟨hf,val⟩,_⟩ := exactGraph E H s u a (fun x hx => (hs.2 x (ha.1 x hx)).1)
  refine ⟨f,⟨ha,r,hr,⟨fun _ => id,fun _ _ _ h _ => h⟩,hf,?_⟩,val⟩
  intro x hx
  obtain ⟨b,hb,g,hg,ag,y,hy,rule⟩ := (hs.2 x (ha.1 x hx)).2
  refine ⟨b,(samePred ha hr hx).mpr hb,g,restrOfSub H hf hg ?_,
    y,(val x y).mpr ⟨hx,hy⟩,rule⟩
  intro z hz
  obtain ⟨t,ht,w,q⟩ := hg.2 z hz
  have h := (ag t ht w).mp ⟨z,hz,q⟩
  obtain ⟨z',hz',q'⟩ := (val t w).mpr ⟨ha.2 x hx t ((hb t).mp ht),h⟩
  rwa [(pairExists E H t w).unique q q']

theorem classRecursion : Specs.JointFoundations.FND02.classRecursion_type.{w} := by
  intro k D R p
  refine ⟨classFormula D R p,?_⟩
  intro M _ E H v sl wf tot
  have sol := formulaSolves H sl wf tot
  refine ⟨sol,fun _ ha => localUnique H wf tot ha,
    fun _ _ hf _ hx => localIff H wf tot hf hx,?_⟩
  intro l s u hs x y
  by_cases hx : point E D v x
  · obtain ⟨z,hz,_⟩ := (sol.2 x hx).1
    obtain ⟨a,_,hxa,hf,_⟩ := (formulaSpec D R p v x z).mp hz
    obtain ⟨g,hg,val⟩ := restrictCompetitor H hs hf.1
    rw [← localIff H wf tot hg hxa y,val]
    exact ⟨fun h => ⟨hxa,h⟩,And.right⟩
  · exact iff_of_false (fun h => hx (hs.1 x y h)) (fun h => hx (sol.1 x y h))

end JointFoundations.FND02
