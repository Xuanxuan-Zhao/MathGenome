import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureHullStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.OrdinalRec
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private rangeInj tooSmall higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private smaller decideSide realInitial realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private HierarchyProof.app HierarchyProof.appReal HierarchyProof.closedApp HierarchyProof.closedReal HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private Enumeration.fromChoice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice

namespace Hull
open HierarchyProof Enumeration
set_option linter.unusedSectionVars false
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k U X θ D a b f x y z : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private theorem coordsD (tr : transSet E D) (hz : E z D) (h : kuratowski E x y z) :
    E x D ∧ E y D := by
  obtain ⟨s,_,p,hp,hz'⟩ := h
  have t := tr p (tr z hz p ((hz' p).mpr (.inr rfl)))
  exact ⟨t x ((hp x).mpr (.inl rfl)),t y ((hp y).mpr (.inr rfl))⟩

private theorem valD (tr : transSet E D) (hf : E f D) (h : graphValue E f x y) :
    E x D ∧ E y D := by
  obtain ⟨z,hz,p⟩ := h
  exact coordsD tr (tr f hf z hz) p

-- Map each input to the rank of its output. Regularity bounds this range,
-- leaving three successor stages for the two sets, the pair, and the graph.
private theorem graphClosed (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {r q : Rel 0} (hr : hierarchy E (instanceRel E r Fin.elim0) (instanceRel E q Fin.elim0))
    (reg : Core.satisfies E (Core.regularCardinal ()) (fun _ => θ))
    (hd : instanceRel E q Fin.elim0 θ D) (kt : E k θ) (kd : E k D)
    (g : graphOn E f k) (out : ∀ x y, graphValue E f x y → E y D) : E f D := by
  have st := hr.2.2.2.1
  have ot := hr.2.1 θ D hd
  obtain ⟨inf,cf⟩ := (cofinalRealize E (fun _ => θ) () ()).2.2.mp reg
  obtain ⟨it,o,ho,sub⟩ := (sizeRealize E (fun _ => θ) () ()).2.2.2.mp inf
  have lim := infiniteInitialLimit E H θ o it ho sub
  let R := instanceRel E r Fin.elim0
  let V := instanceRel E q Fin.elim0
  have next {i A} (vi : V i A) (hi : E i θ) :
      ∃ j B, V j B ∧ E j θ ∧ ∀ x, setIncl E x A → E x B := by
    obtain ⟨j,oj,s⟩ := HierarchyProof.successorOrd H (ordMember ot hi)
    obtain ⟨B,vj⟩ := (hr.2.2.1 j oj).exists
    refine ⟨j,B,vj,?_,fun x => ((st i A vi).2.2.1 j B vj s x).mpr⟩
    refine (ordinalComparison E H j θ oj ot).2.2.2.2.mpr ⟨?_,?_⟩
    · intro t ht
      rcases (s t).mp ht with h|rfl
      · exact ot.1 i hi t h
      · exact hi
    · rintro rfl
      exact lim.2 ⟨i,s⟩
  let p : Rel 1 := exist (Core.eval (↑₃ 0) v2 v0 ⊓ HierarchyProof.closedApp r v0 v1)
  have sp (x y) : instanceRel E p (fun _ => f) x y ↔ ∃ z, graphValue E f x z ∧ R z y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      HierarchyProof.closedReal,Option.elim]
    rfl
  have un (x) (hx : E x k) : ∃! y, instanceRel E p (fun _ => f) x y := by
    obtain ⟨z,hz,u⟩ := g.1.2 x hx
    obtain ⟨y,hy,t⟩ := hr.1.1 z
    refine ⟨y,(sp x y).mpr ⟨z,hz,hy⟩,?_⟩
    intro a ha
    obtain ⟨b,hb,h⟩ := (sp x a).mp ha
    obtain rfl := u b hb
    exact t a h
  obtain ⟨t,⟨gt,vt⟩,_⟩ := exactGraph E H p (fun _ => f) k un
  obtain ⟨s,hs⟩ := (existsRange E H t).exists
  have ss : setIncl E s θ := by
    intro y hy
    obtain ⟨x,hx⟩ := (hs y).mp hy
    obtain ⟨z,hz,h⟩ := (sp x y).mp ((vt x y).mp hx).2
    exact ((st θ D hd).2.2.2.2.2 z y h).mp (out x z hz)
  obtain ⟨i,hi,low⟩ : ∃ i, E i θ ∧ setIncl E s i := by
    by_contra bad
    refine tooSmall H ac cf kt ⟨ot,ss,?_⟩ (rangeInj H (ordMember ot kt) gt hs)
    intro x hx
    by_contra no
    refine bad ⟨x,hx,fun y hy => ?_⟩
    rcases ot.2.2.2.1 x hx y (ss y hy) with e|e|e
    · exact (no ⟨y,hy,.inr e⟩).elim
    · exact (no ⟨y,hy,.inl e⟩).elim
    · exact e
  obtain ⟨j,hj,B,vj,kb⟩ := ((st θ D hd).2.2.2.1 lim k).mp kd
  obtain ⟨m,hm,im,C,vc,kc⟩ : ∃ m, E m θ ∧ setIncl E i m ∧ ∃ C, V m C ∧ E k C := by
    rcases ot.2.2.2.1 i hi j hj with e|e|e
    · subst j; exact ⟨i,hi,fun _ => id,B,vj,kb⟩
    · exact ⟨j,hj,(ordMember ot hj).1 i e,B,vj,kb⟩
    obtain ⟨A,va⟩ := (hr.2.2.1 i (ordMember ot hi)).exists
    exact ⟨i,hi,fun _ => id,A,va,(st j B vj).2.2.2.2.1 i A va e k kb⟩
  obtain ⟨n,N,vn,hn,sn⟩ := next vc hm
  obtain ⟨l,L',vl,hl,sl⟩ := next vn hn
  obtain ⟨u,W,vu,hu,sw⟩ := next vl hl
  apply (st u W vu).2.2.2.2.1 θ D hd hu f
  apply sw
  intro z hz
  obtain ⟨x,hx,y,a,ha,b,hb,hz'⟩ := g.2 z hz
  have xc := (st m C vc).1 k kc x hx
  obtain ⟨d,rd⟩ := (hr.1.1 y).exists
  have yc := ((st m C vc).2.2.2.2.2 y d rd).mpr (im d (low d ((hs d).mpr
    ⟨x,(vt x d).mpr ⟨hx,(sp x d).mpr ⟨y,⟨z,hz,a,ha,b,hb,hz'⟩,rd⟩⟩⟩)))
  apply sl
  intro w hw
  rcases (hz' w).mp hw with rfl|rfl
  · apply sn
    intro t ht
    rcases (ha t).mp ht with rfl|rfl <;> exact xc
  · apply sn
    intro t ht
    rcases (hb t).mp ht with rfl|rfl
    · exact xc
    · exact yc

local notation "DomD" => {x : M // E x D}
local notation "ED" => (fun a b : DomD => E a.val b.val)

private theorem twoAbs (tr : transSet E D) (a b z : DomD) :
    twoSet ED a b z ↔ twoSet E a.val b.val z.val := by
  constructor
  · intro h t
    constructor
    · intro ht
      rcases (h ⟨t,tr _ z.property t ht⟩).mp ht with e|e
      · exact .inl (congrArg Subtype.val e)
      · exact .inr (congrArg Subtype.val e)
    · rintro (rfl|rfl)
      · exact (h a).mpr (.inl rfl)
      · exact (h b).mpr (.inr rfl)
  · intro h t
    exact (h t.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

private theorem pairAbs (tr : transSet E D) (a b z : DomD) :
    kuratowski ED a b z ↔ kuratowski E a.val b.val z.val := by
  constructor
  · rintro ⟨s,hs,p,hp,h⟩
    exact ⟨_,(twoAbs tr _ _ _).mp hs,_,(twoAbs tr _ _ _).mp hp,(twoAbs tr _ _ _).mp h⟩
  · rintro ⟨s,hs,p,hp,h⟩
    let u : DomD := ⟨s,tr _ z.property s ((h s).mpr (.inl rfl))⟩
    let v : DomD := ⟨p,tr _ z.property p ((h p).mpr (.inr rfl))⟩
    exact ⟨u,(twoAbs tr a a u).mpr hs,v,(twoAbs tr a b v).mpr hp,(twoAbs tr u v z).mpr h⟩

private theorem valAbs (tr : transSet E D) (f a b : DomD) :
    graphValue ED f a b ↔ graphValue E f.val a.val b.val := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z.val,hz,(pairAbs tr a b z).mp h⟩
  · rintro ⟨z,hz,h⟩
    let t : DomD := ⟨z,tr _ f.property z hz⟩
    exact ⟨t,hz,(pairAbs tr a b t).mpr h⟩

private theorem graphAbs (tr : transSet E D) (f k : DomD) :
    graphOn ED f k ↔ graphOn E f.val k.val := by
  constructor
  · intro g
    have tot (x : M) (hx : E x k.val) : ∃! y, graphValue E f.val x y := by
      let a : DomD := ⟨x,tr _ k.property x hx⟩
      obtain ⟨y,hy,u⟩ := g.1.2 a hx
      refine ⟨_,(valAbs tr _ _ _).mp hy,fun z hz => ?_⟩
      let b : DomD := ⟨z,(valD tr f.property hz).2⟩
      exact congrArg Subtype.val (u b ((valAbs tr f a b).mpr hz))
    refine ⟨⟨fun x => ⟨fun hx => (tot x hx).exists,?_⟩,tot⟩,?_⟩
    · rintro ⟨y,h⟩
      obtain ⟨a,b⟩ := valD tr f.property h
      exact (g.1.1 ⟨x,a⟩).mpr ⟨⟨y,b⟩,(valAbs tr f ⟨x,a⟩ ⟨y,b⟩).mpr h⟩
    · intro z hz
      let t : DomD := ⟨z,tr _ f.property z hz⟩
      obtain ⟨x,hx,y,h⟩ := g.2 t hz
      exact ⟨x.val,hx,y.val,(pairAbs tr x y t).mp h⟩
  · intro g
    have tot (x : DomD) (hx : ED x k) : ∃! y, graphValue ED f x y := by
      obtain ⟨y,hy,u⟩ := g.1.2 x.val hx
      let b : DomD := ⟨y,(valD tr f.property hy).2⟩
      exact ⟨b,(valAbs tr f x b).mpr hy,fun z hz =>
        Subtype.ext (u _ ((valAbs tr f x z).mp hz))⟩
    refine ⟨⟨fun x => ⟨fun hx => (tot x hx).exists,?_⟩,tot⟩,?_⟩
    · rintro ⟨y,h⟩
      exact (g.1.1 _).mpr ⟨_,(valAbs tr f x y).mp h⟩
    · intro z hz
      obtain ⟨x,hx,y,h⟩ := g.2 z.val hz
      obtain ⟨a,b⟩ := coordsD tr z.property h
      exact ⟨⟨x,a⟩,hx,⟨y,b⟩,(pairAbs tr ⟨x,a⟩ ⟨y,b⟩ z).mpr h⟩

-- Apply the object-universe choice axiom to the nonempty subsets of D.
-- The graph pairs x with the selector value on the fiber defined by p.
private theorem pickGraph (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {n : ℕ} (p : Rel n) (v : Fin n → M)
    (tot : ∀ x, E x k → ∃ y, E y D ∧ instanceRel E p v x y) :
    ∃ f, graphOn E f k ∧ ∀ x y, graphValue E f x y → E y D ∧ instanceRel E p v x y := by
  obtain ⟨c,hc⟩ := Enumeration.fromChoice H D ac
  let A (x S : M) := ∀ y, E y S ↔ E y D ∧ instanceRel E p v x y
  let u : Fin (n+2) → M := Fin.cons c (Fin.cons D v)
  let q : Rel (n+2) := exist
    (univ ((mem v0 v1).iff (mem v0 (↑₄ 1) ⊓
      HierarchyProof.app p (fun i => ↑₄ i.succ.succ) v3 v0)) ⊓ Core.eval (↑₃ 0) v0 v1)
  have spec (x y) : instanceRel E q u x y ↔ ∃ S, A x S ∧ graphValue E c S y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,q,existClause,univClause,Formula.realize_inf,
      Formula.realize_iff,memReal,realEval,HierarchyProof.appReal,Option.elim,u,
      Function.comp_def,Fin.cons_zero,Fin.cons_succ,A]
    rfl
  have fiber (x) : ∃ S, A x S := by
    refine cut H D (instanceRel E p v x)
      (HierarchyProof.app p (fun i => some i.succ) (some (0 : Fin (n+1))) v0)
      (Fin.cons x v) ?_
    let _ := interpret E
    intro y
    simp only [Core.satisfies,HierarchyProof.appReal,Option.elim,Function.comp_def,
      Fin.cons_zero,Fin.cons_succ]
  have sel (x S) (hx : E x k) (h : A x S) :=
    hc S (fun y hy => ((h y).mp hy).1)
      (by obtain ⟨y,hy⟩ := tot x hx; exact ⟨y,(h y).mpr hy⟩)
  have uniq (x) (hx : E x k) : ∃! y, instanceRel E q u x y := by
    obtain ⟨S,hS⟩ := fiber x
    obtain ⟨y,hy,uy⟩ := (sel x S hx hS).1
    refine ⟨y,(spec x y).mpr ⟨S,hS,hy⟩,?_⟩
    intro z hz
    obtain ⟨T,hT,hz⟩ := (spec x z).mp hz
    obtain rfl := extSet H fun t => (hT t).trans (hS t).symm
    exact uy z hz
  obtain ⟨f,⟨hf,vf⟩,_⟩ := exactGraph E H q u k uniq
  refine ⟨f,hf,fun x y h => ?_⟩
  obtain ⟨hx,hy⟩ := (vf x y).mp h
  obtain ⟨S,hS,hv⟩ := (spec x y).mp hy
  exact (hS y).mp ((sel x S hx hS).2 y hv)

private def env {T : Type w} (v : α → T) (x y : T) (i : Option (Option α)) :=
  i.elim y (fun j => j.elim x v)

-- Relativize p to D before forming the fibers by Separation.
private theorem pickInside (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (tr : transSet E D) (kd : E k D) [Finite α]
    (p : Form (Option (Option α))) (v : α → DomD)
    (tot : ∀ x : DomD, E x.val k → ∃ y : DomD, truth ED p (env v x y)) :
    ∃ f, graphOn E f k ∧ (∀ x y, graphValue E f x y → E y D) ∧
      ∀ x y : DomD, graphValue E f x.val y.val → truth ED p (env v x y) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin α
  let u : Fin (n+1) → M := Fin.cons D (fun i => (v (e.symm i)).val)
  let l : Option (Option α) → Option (Option (Fin (n+1))) :=
    fun i => i.elim v0 (fun j => j.elim v1 (fun a => ↑₂ (e a).succ))
  let q := translate (mem v0 (↑₃ 0)) l p
  have spec (x y : DomD) : truth ED p (env v x y) ↔ instanceRel E q u x.val y.val := by
    apply interpretation E {x | E x D} (mem v0 (↑₃ 0)) l p (env v x y)
      (env u x.val y.val)
    · intro i
      rcases i with (_|_|a) <;> simp [env,l,u]
    · intro a
      exact memReal E _ _ _
  obtain ⟨f,hf,h⟩ := pickGraph H ac (k := k) (D := D) q u (by
    intro x hx
    let a : DomD := ⟨x,tr k kd x hx⟩
    obtain ⟨y,hy⟩ := tot a hx
    exact ⟨y.val,y.property,(spec a y).mp hy⟩)
  exact ⟨f,hf,fun x y g => (h x y g).1,fun x y g => (spec x y).mpr (h _ _ g).2⟩

private def Closed (E : M → M → Prop) (D k : M) :=
  ∀ f, graphOn E f k → (∀ x y, graphValue E f x y → E y D) → E f D

-- Totalize the relation by requiring p only when a witness exists.
-- Reflect the whole graph into X before evaluating it at a.
private theorem witness (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (tr : transSet E D) (cl : Closed E D k) (el : elementaryPart E D X) (kx : E k X)
    (ha : E a k) [Finite α] (p : Form (Option (Option α))) (v : α → DomD)
    (vx : ∀ i, E (v i).val X)
    (ex : ∃ y : DomD, truth ED p (env v ⟨a,tr k (el.1 k kx) a ha⟩ y)) :
    ∃ y : DomD, inMeasureHull E X k a y.val ∧ truth ED p (env v ⟨a,tr k (el.1 k kx) a ha⟩ y) := by
  let K : DomD := ⟨k,el.1 k kx⟩
  let : Nonempty DomD := ⟨K⟩
  let := interpret ED
  let q := (Formula.relabel some (exist p)).imp p
  have qs (x y : DomD) : truth ED q (env v x y) ↔
      ((∃ z, truth ED p (env v x z)) → truth ED p (env v x y)) := by
    simp only [truth,q,Formula.realize_imp,Formula.realize_relabel,existClause,env,
      Function.comp_def,Option.elim]
    rfl
  obtain ⟨f,hf,fo,good⟩ := pickInside H ac tr K.property q v (by
    intro x _
    by_cases h : ∃ z, truth ED p (env v x z)
    · obtain ⟨z,hz⟩ := h
      exact ⟨z,(qs x z).mpr fun _ => hz⟩
    · exact ⟨K,(qs x K).mpr fun e => (h e).elim⟩)
  let F : DomD := ⟨f,cl f hf fo⟩
  let w : Option α → DomD := fun i => i.elim K v
  let l : Option (Option α) → Option (Option (Option (Option α))) :=
    fun i => i.elim v0 (fun j => j.elim v1 (fun b => ↑₄ b))
  let t : Form (Option (Option α)) := Core.functionGraph v0 v1 ⊓
    univ (univ ((Core.eval v2 v1 v0).imp (Formula.relabel l q)))
  have ts (g : DomD) : inside E {x | E x D} t (fun i => i.elim g w) ↔
      graphOn E g.val k ∧ ∀ x y : DomD, graphValue E g.val x.val y.val → truth ED q (env v x y) := by
    simp only [Core.inside,truth,t,Formula.realize_inf,(realGraph (E := ED)),univClause,Formula.realize_imp,
      (realEval (E := ED)),Formula.realize_relabel,Option.elim,graphAbs tr,valAbs tr]
    refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun y => ?_)
    apply imp_congr_right
    intro _
    apply iff_of_eq
    congr 1
    funext i
    rcases i with (_|_|b) <;> rfl
  obtain ⟨g,gx,hg⟩ := el.2.2 t w (by rintro (_|i); exact kx; exact vx i)
    ⟨F,(ts F).mpr ⟨hf,good⟩⟩
  obtain ⟨gg,gv⟩ := (ts g).mp hg
  obtain ⟨y,hy⟩ := (gg.1.2 a ha).exists
  let b : DomD := ⟨y,(valD tr g.property hy).2⟩
  let A : DomD := ⟨a,tr k K.property a ha⟩
  exact ⟨b,⟨g.val,gx,gg,hy⟩,(qs A b).mp (gv A b hy) ex⟩

-- Replace parameters by function values one at a time. The induction set
-- records which input slots already hold functions.
private theorem tupleEval [Finite α] (E : M → M → Prop) (p : Form (Option α)) :
    ∃ q : Form (Option (Option α)), ∀ (x y : M) (u v : α → M),
      (∀ i, ∀ z, graphValue E (u i) x z ↔ z = v i) →
      (truth E q (env u x y) ↔ truth E p (fun i => i.elim y v)) := by
  classical
  let _ := interpret E
  let _ := Fintype.ofFinite α
  suffices ∀ s : Finset α, ∃ q : Form (Option (Option α)), ∀ (x y : M) (u v : α → M),
      (∀ i ∈ s, ∀ z, graphValue E (u i) x z ↔ z = v i) →
      (∀ i ∉ s, u i = v i) →
      (truth E q (env u x y) ↔ truth E p (fun i => i.elim y v)) by
    obtain ⟨q,hq⟩ := this Finset.univ
    exact ⟨q,fun x y u v h => hq x y u v (fun i _ => h i) (by simp)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Formula.relabel (Option.map some) p,?_⟩
    intro x y u v _ e
    obtain rfl : u = v := funext fun i => e i (by simp)
    unfold truth
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl
  | @insert i s hi ih =>
    obtain ⟨q,hq⟩ := ih
    let l : Option (Option α) → Option (Option (Option α)) :=
      fun j => j.elim v1 (fun t => t.elim v2 (fun b => if b = i then v0 else ↑₃ b))
    refine ⟨exist (Core.eval (↑₃ i) v2 v0 ⊓ Formula.relabel l q),?_⟩
    intro x y u v h e
    let w := Function.update u i (v i)
    have r := hq x y w v (by
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simpa [w,ne] using h j (Finset.mem_insert_of_mem hj)) (by
      intro j hj
      by_cases ne : j = i
      · simp [w,ne]
      · simpa [w,ne] using e j (by simp [ne,hj]))
    refine Iff.trans ?_ r
    simp only [truth,existClause,Formula.realize_inf,realEval,Formula.realize_relabel,
      env,Option.elim,h i (Finset.mem_insert_self i s),exists_eq_left]
    apply iff_of_eq
    congr 1
    funext j
    rcases j with (_|_|b)
    · rfl
    · rfl
    · by_cases hb : b = i <;> simp [l,env,w,hb]

private theorem hullElementary (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (tr : transSet E D) (cl : Closed E D k) (el : elementaryPart E D X) (kx : E k X)
    (ha : E a k) :
    ∃ Y, (∀ y, E y Y ↔ inMeasureHull E X k a y) ∧
      elementaryPart E D Y ∧ setIncl E X Y ∧ E a Y := by
  let K : DomD := ⟨k,el.1 k kx⟩
  let A : DomD := ⟨a,tr k K.property a ha⟩
  let _ : Nonempty DomD := ⟨K⟩
  have sub (y) : inMeasureHull E X k a y → E y D := by
    rintro ⟨f,hf,_,hy⟩
    exact (valD tr (el.1 f hf) hy).2
  obtain ⟨Y,hY⟩ := cut H D (inMeasureHull E X k a)
    (bex (some (0 : Fin 3)) (Core.functionGraph v0 (↑₂ 1) ⊓ Core.eval v0 (↑₂ 2) v1))
    ![X,k,a] (by
      let _ := interpret E
      intro
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realGraph,
        realEval,memReal,Option.elim,inMeasureHull]
      rfl)
  have hy (y) : E y Y ↔ inMeasureHull E X k a y :=
    (hY y).trans ⟨And.right,fun h => ⟨sub y h,h⟩⟩
  have xy : setIncl E X Y := by
    intro x hx
    let b : DomD := ⟨x,el.1 x hx⟩
    obtain ⟨y,h,e⟩ := witness H ac tr cl el kx ha (Core.eq v0 (↑₂ ()))
      (fun _ => b) (fun _ => hx) ⟨b,rfl⟩
    change y = b at e
    subst y
    exact (hy x).mpr h
  have ay : E a Y := by
    obtain ⟨y,h,e⟩ := witness H ac tr cl el kx ha (Core.eq v0 v1)
      (fun _ : Unit => K) (fun _ => kx) ⟨A,rfl⟩
    change y = A at e
    subst y
    exact (hy a).mpr h
  refine ⟨Y,hy,⟨fun y h => ((hY y).mp h).1,⟨a,ay⟩,?_⟩,xy,ay⟩
  intro ι _ p v hv ex
  have rep (i : ι) : ∃ f : DomD, E f.val X ∧ graphOn E f.val k ∧
      graphValue E f.val a (v i).val := by
    obtain ⟨f,fx,g,h⟩ := (hy _).mp (hv i)
    exact ⟨⟨f,el.1 f fx⟩,fx,g,h⟩
  choose u hu using rep
  obtain ⟨q,hq⟩ := tupleEval ED p
  have spec (y : DomD) := hq A y u v (by
    intro i z
    rw [valAbs tr]
    exact ⟨fun h => Subtype.ext (((hu i).2.1.1.2 a ha).unique h (hu i).2.2),
      by rintro rfl; exact (hu i).2.2⟩)
  obtain ⟨b,hb⟩ := ex
  obtain ⟨c,hc,r⟩ := witness H ac tr cl el kx ha q u (fun i => (hu i).1)
    ⟨b,(spec b).mpr hb⟩
  exact ⟨c,(hy _).mpr hc,(spec c).mp r⟩

private theorem goodSet (H : modelsZF E) (X k : M) :
    ∃ A, ∀ a, E a A ↔ E a k ∧
      ∀ y, (inMeasureHull E X k a y ∧ E y a) ↔ (E y X ∧ E y k) := by
  refine cut H k _ (univ
    (((bex (↑₂ (0 : Fin 2)) (Core.functionGraph v0 (↑₃ 1) ⊓ Core.eval v0 v2 v1)) ⊓
      mem v0 v1).iff (mem v0 (↑₂ 0) ⊓ mem v0 (↑₂ 1)))) ![X,k] ?_
  let _ := interpret E
  intro
  simp only [Core.satisfies,Core.bex,existClause,univClause,Formula.realize_inf,
    Formula.realize_iff,realGraph,realEval,memReal,Option.elim,inMeasureHull]
  rfl

private theorem tail (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (tr : transSet E D) (el : elementaryPart E D X) (ux : E U X)
    (mu : Core.normalMeasure E k U) (yx : E y X) (yk : E y k) :
    ∃ B, E B X ∧ E B U ∧ ∀ a, E a B → E y a := by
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
  let u : DomD := ⟨U,el.1 U ux⟩
  let z : DomD := ⟨y,el.1 y yx⟩
  let p : Form (Option (Fin 2)) := mem v0 (some 0) ⊓ Core.ball v0 (mem (↑₂ 1) v0)
  let v : Fin 2 → DomD := ![u,z]
  have sp (B : DomD) : Core.inside E {x | E x D} p (fun i => i.elim B v) ↔
      E B.val U ∧ ∀ a : DomD, E a.val B.val → E y a.val := by
    let _ := interpret ED
    simp only [Core.inside,truth,p,Formula.realize_inf,Core.ball,univClause,Formula.realize_imp,
      memReal (E := ED),Option.elim]
    rfl
  let B : DomD := ⟨b,tr _ u.property b hb⟩
  obtain ⟨C,cx,hc⟩ := el.2.2 p v (by intro j; refine Fin.cases ux (fun t => ?_) j; obtain rfl := Subsingleton.elim t (0 : Fin 1); exact yx)
    ⟨B,(sp B).mpr ⟨hb,fun a => big a.val⟩⟩
  obtain ⟨cu,h⟩ := (sp C).mp hc
  exact ⟨C.val,cx,cu,fun a ha => h ⟨a,tr _ C.property a ha⟩ ha⟩

-- Restrict f to the indices where its value belongs to its argument.
-- On a positive complement the conditional conclusion is vacuous.
private theorem regression (H : modelsZF E) (tr : transSet E D)
    (el : elementaryPart E D X) (ux : E U X) (kx : E k X)
    (mu : Core.normalMeasure E k U) (fx : E f X) (g : graphOn E f k) :
    ∃ c B : DomD, E B.val U ∧ ∀ x y : DomD, E x.val B.val →
      graphValue E f x.val y.val → E y.val x.val → y = c := by
  obtain ⟨s,hs⟩ := cut H k (fun x => ∃ y, graphValue E f x y ∧ E y x)
    (exist (Core.eval (↑₂ (0 : Fin 1)) v1 v0 ⊓ mem v0 v1)) (fun _ => f) (by
      let _ := interpret E
      intro
      simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,memReal,Option.elim])
  have sk : setIncl E s k := fun x hx => ((hs x).mp hx).1
  have bd {b} (hb : E b U) := tr U (el.1 U ux) b hb
  by_cases su : E s U
  · obtain ⟨r,hr⟩ := (existsRestriction E H f s).exists
    have gr := restrOn H g sk hr
    have up {x y} (h : graphValue E r x y) : graphValue E f x y := by
      obtain ⟨z,hz,p⟩ := h
      exact ⟨z,((hr z).mp hz).1,p⟩
    obtain ⟨c,b,hb,h⟩ := mu.2.2 s su r gr (by
      intro x y hx hy
      obtain ⟨hk,z,hz,e⟩ := (hs x).mp hx
      obtain rfl := (g.1.2 x hk).unique hz (up hy)
      exact e)
    obtain ⟨t,ht⟩ := mu.2.1.1.1.1.2 b hb
    have cd := (valD tr (el.1 f fx) (up ((h t).mp ht).2)).2
    refine ⟨⟨c,cd⟩,⟨b,bd hb⟩,hb,?_⟩
    intro x y hx hy _
    obtain ⟨xs,v⟩ := (h x.val).mp hx
    exact Subtype.ext ((g.1.2 x.val (sk _ xs)).unique hy (up v))
  · obtain ⟨b,hb,h⟩ := decideSide H mu.2.1.1.1 sk su
    refine ⟨⟨k,el.1 k kx⟩,⟨b,bd hb⟩,hb,?_⟩
    intro x y hx hy e
    obtain ⟨hk,n⟩ := (h x.val).mp hx
    exact (n ((hs x.val).mpr ⟨hk,y.val,hy,e⟩)).elim

-- Apply Tarski–Vaught twice to get both the constant and the positive set in X.
private theorem reflectRegression (H : modelsZF E) (tr : transSet E D)
    (el : elementaryPart E D X) (ux : E U X) (kx : E k X)
    (mu : Core.normalMeasure E k U) (fx : E f X) (g : graphOn E f k) :
    ∃ B, E B X ∧ E B U ∧ ∀ a y, E a B → graphValue E f a y → E y a → E y X := by
  let u : DomD := ⟨U,el.1 U ux⟩
  let z : DomD := ⟨f,el.1 f fx⟩
  let _ : Nonempty DomD := ⟨u⟩
  let _ := interpret ED
  let v : Bool → DomD := fun i => if i then z else u
  let p : Form (Option (Option Bool)) := mem v0 (↑₂ false) ⊓
    univ (univ ((mem v1 v2).imp ((Core.eval (↑₄ true) v1 v0).imp
      ((mem v0 v1).imp (Core.eq v0 v3)))))
  have sp (c B : DomD) : Core.inside E {x | E x D} p (env v c B) ↔
      E B.val U ∧ ∀ x y : DomD, E x.val B.val →
      graphValue E f x.val y.val → E y.val x.val → y = c := by
    simp only [Core.inside,truth,p,Formula.realize_inf,univClause,Formula.realize_imp,
      memReal (E := ED),realEval (E := ED),eqReal,Option.elim,env,valAbs tr]
    rfl
  have sx (c : DomD) : Core.inside E {x | E x D} (exist p) (fun i => i.elim c v) ↔
      ∃ B : DomD, Core.inside E {x | E x D} p (env v c B) := by
    exact @existClause _ (interpret ED) _ (fun i => i.elim c v) p
  obtain ⟨c,B,h⟩ := regression H tr el ux kx mu fx g
  have vx : ∀ i, E (v i).val X := by intro i; cases i; exact ux; exact fx
  obtain ⟨d,dx,hd⟩ := el.2.2 (exist p) v vx ⟨c,(sx c).mpr ⟨B,(sp c B).mpr h⟩⟩
  obtain ⟨C,cx,hc⟩ := el.2.2 p (fun i => i.elim d v)
    (by rintro (_|i); exact dx; exact vx i) ((sx d).mp hd)
  obtain ⟨cu,w⟩ := (sp d C).mp hc
  refine ⟨C.val,cx,cu,?_⟩
  intro a y ha hy ya
  obtain ⟨ad,yd⟩ := valD tr z.property hy
  have e : y = d.val := congrArg Subtype.val (w ⟨a,ad⟩ ⟨y,yd⟩ ha hy ya)
  exact e.symm ▸ dx

-- Use completeness on the internal family X ∩ U.
private theorem common (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (mu : Core.normalMeasure E k U) (small : Core.sizeBelow E X k) :
    ∃ b, E b U ∧ ∀ a, E a b → ∀ B, E B X → E B U → E a B := by
  obtain ⟨S,hS⟩ := cut H X (fun B => E B U) (mem v0 (some (0 : Fin 1)))
    (fun _ => U) (fun _ => Iff.rfl)
  obtain ⟨i,hi,card⟩ := small
  have ic : isCardOf E X i :=
    (sizeRealize E (fun b : Bool => if b then i else X) false true).2.1.mp card
  have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
  have sub : setIncl E S X := fun B h => ((hS B).mp h).1
  have sm := smaller H ac ik hi (injectionTrans H (inclusionInjection H sub)
    (sizeInjections H ic.2.1).1)
  obtain ⟨b,hb,w⟩ := mu.2.1.2 S (fun B h => ((hS B).mp h).2) sm
  exact ⟨b,hb,fun a ha B bx bu => ((w a).mp ha).2 B ((hS B).mpr ⟨bx,bu⟩)⟩

end Hull

open Hull in
theorem measureHullStep : Specs.JointFoundations.FND02.measureHullStep_type.{w} := by
  intro M _ E H ac r q v hr k U θ D X mu kt reg hd el ux kx small
  obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
  have tr := (hr.2.2.2.1 θ D hd).1
  have cl : Closed E D k := fun _ g h => graphClosed H ac hr reg hd kt (el.1 k kx) g h
  have hull := fun a (ha : E a k) => hullElementary H ac tr cl el kx ha
  obtain ⟨A,hA⟩ := goodSet H X k
  obtain ⟨b,hb,w⟩ := common H ac mu small
  have fil := mu.2.1.1.1.1.1
  refine ⟨hull,A,fil.2.2.1 b A hb (fun a ha => ((hA a).mp ha).1) ?_,hA⟩
  intro a ha
  have ak := fil.1 b hb a ha
  refine (hA a).mpr ⟨ak,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨⟨f,fx,g,hy⟩,ya⟩
    obtain ⟨B,bx,bu,h⟩ := reflectRegression H tr el ux kx mu fx g
    have ik : isInitial E k := (realInitial () (fun _ => k)).mp mu.1.1
    exact ⟨h a y (w a ha B bx bu) hy ya,ik.1.1 a ak y ya⟩
  · rintro ⟨yx,yk⟩
    obtain ⟨B,bx,bu,h⟩ := tail H ac tr el ux mu yx yk
    obtain ⟨Y,hY,_,xy,_⟩ := hull a ak
    exact ⟨(hY y).mp (xy y yx),h a (w a ha B bx bu)⟩

namespace Hull
open Codes Core.Truth
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o X D : M}
  {T : Machine E o} {P : Programs}
local notation "El" m:max => {x : M // E x m}

theorem standardAgreement (C : Context T P) (h : internalElementary E P D X)
    (i : El X → El D) (hi : ∀ x, (i x).val = x.val)
    {α : Type} [Finite α] (p : Form α) (v : α → El X) :
    inside E {x | E x X} p v ↔ inside E {x | E x D} p (i ∘ v) := by
  classical
  obtain ⟨e,f,ex,fd,inc⟩ := h
  obtain ⟨sub,ag⟩ := (elementaryTruth E C.H o C.ho T P C.Lw C.R false X e X D f D).mp inc
  let := Fintype.ofFinite α
  let l := Fintype.equivFin α
  obtain ⟨s,hs,hv⟩ := (finiteSat E C.H o C.ho T P C.Lw C.R X e sub.1 _
    (Formula.relabel l p) (v ∘ l.symm)).1
  let u : α → ℕ := fun a => (l a).val
  have hx (a : α) : graphValue E s (T.ops.num (u a)).val (v a).val := by
    simpa [u] using hv (l a)
  have hd : Omega.finiteSeq E D o s := ⟨hs.1,fun j y w => sub.2.2.1 y (hs.2 j y w)⟩
  have hc : T.accepts false T.ops.zero (T.ops.num (code (tree u p))) :=
    (C.Lw.accept_num false 0 _).mpr ((treeAgreement.2.2 _ _ _).mpr
      ⟨_,rfl,formulaAgreement.1 u p⟩)
  exact (standardSat E C.H o C.ho T P C.Lw C.R X e sub.1
    (fun x y => E x.val y.val) (fun x y => ex _ _ x.property y.property) p u v s hs hx).symm.trans
      (((finiteAgreement C sub).mpr ag _ hc s hs).trans
        (standardSat E C.H o C.ho T P C.Lw C.R D f sub.2.1
          (fun x y => E x.val y.val) (fun x y => fd _ _ x.property y.property)
          p u (i ∘ v) s hd (by intro a; rw [Function.comp_apply,hi]; exact hx a)))

theorem toElementaryPart (C : Context T P) (h : internalElementary E P D X) :
    elementaryPart E D X := by
  obtain ⟨e,f,_,_,inc⟩ := id h
  have sub := ((elementaryTruth E C.H o C.ho T P C.Lw C.R false X e X D f D).mp inc).1
  let i : El X → El D := fun x => ⟨x.val,sub.2.2.1 _ x.property⟩
  refine ⟨sub.2.2.1,Classical.byContradiction (fun n => sub.1.1 (fun x hx => n ⟨x,hx⟩)),?_⟩
  intro α _ p v hv w
  let u : α → El X := fun j => ⟨(v j).val,hv j⟩
  have ag := standardAgreement C h i (fun _ => rfl) (exist p) u
  rw [show i ∘ u = v from rfl] at ag
  obtain ⟨y,hy⟩ := (@existClause _ (interpret (fun x y : El X => E x.val y.val)) _ u p).mp
    (ag.mpr ((@existClause _ (interpret (fun x y : El D => E x.val y.val)) _ v p).mpr w))
  refine ⟨i y,y.property,?_⟩
  have t := (standardAgreement C h i (fun _ => rfl) p (fun j => j.elim y u)).mp hy
  rwa [show i ∘ (fun j : Option α => j.elim y u) = (fun j : Option α => j.elim (i y) v)
    by funext j; cases j <;> rfl] at t

open Codes.Grid Core.Omega
open private emptySeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
local notation "N" => Num E o
local notation "Z" => T.ops.zero
local notation "S" => T.ops.succ
local notation:50 a:51 " ≺ " b:51 => E (Subtype.val a) (Subtype.val b)
variable {r u s e f : M}

/-- Reflect failures of universal quantification, allowing arbitrary internal
bound environments and arbitrary assignment graphs. -/
def Reflects (E : M → M → Prop) (o X D u : M) :=
  ∀ (x n : Num E o) s h, finiteSeq E X o s → finiteSeq E X n.val h →
  (∀ v, E v X → ∃ g, appended E h n.val v g ∧ Holds E u x.val s g) →
  ∀ v, E v D → ∃ g, appended E h n.val v g ∧ Holds E u x.val s g

private def EqualBelow (T : Machine E o) (X r u s : M) (d : N) :=
  ∀ c : N, depth T c ≺ d → ∀ (n : N) h, finiteSeq E X n.val h →
    (Holds E r c.val s h ↔ Holds E u c.val s h)

private theorem branchAgreement (C : Context T P) (sub : Sub E false X e X D f D)
    (tv : Reflects E o X D u) (hs : finiteSeq E X o s)
    (n t x y : N) {h : M} (hh : finiteSeq E X n.val h)
    (ih : EqualBelow T X r u s (depth T (T.ops.mkNode t x y))) :
    Branch T X e X r n s h t x y ↔ Branch T D f D u n s h t x y := by
  have rd {j : N} {v} (hv : readVar T s h j v) : E v X := by
    obtain ⟨i,⟨_,a⟩|⟨_,a⟩⟩ := hv
    · exact hs.2 _ _ a
    · exact hh.2 _ _ a
  unfold Branch
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · refine exists_congr fun v => exists_congr fun w =>
      and_congr_right fun hv => and_congr_right fun hw =>
        or_congr Iff.rfl (and_congr_right' ?_)
    exact (sub.2.2.2 v (rd hv)).2 w (rd hw)
  · refine and_congr_right' (exists_congr fun v => ?_)
    exact ⟨fun a => ⟨sub.2.2.1 _ a.1,a.2⟩,fun a => ⟨rd a.2,a.2⟩⟩
  · apply and_congr_right
    rintro rfl
    rw [(node3 C x y).1] at ih
    have le (a b : N) : a ≺ S (T.ops.max a b) ∧ b ≺ S (T.ops.max a b) := by
      by_cases l : a ≺ b
      · rw [(C.Lw.maximum a b).1 l]
        exact ⟨((base C).ltS _ _).mpr (.inl l),(base C).self _⟩
      rw [(C.Lw.maximum a b).2 l]
      exact ⟨(base C).self _,((base C).ltS _ _).mpr (leCases C l)⟩
    have l := le (depth T x) (depth T y)
    exact imp_congr (ih x l.1 n h hh) (ih y l.2 n h hh)
  · apply and_congr_right
    rintro rfl
    rw [(node4 C x y).1] at ih
    have eq (v) (hv : E v X) (g) (a : appended E h n.val v g) :
        Holds E r x.val s g ↔ Holds E u x.val s g := by
      obtain ⟨j,⟨b,q⟩,_⟩ := (((finiteSequences E C.H o C.ho X).2 _ n.property).2 h hh).2.2
        v hv _ (C.Lw.next n)
      obtain rfl : j = g := extSet C.H fun z => (b z).trans (a z).symm
      exact ih x ((base C).self _) (S n) _ q
    constructor
    · intro w
      apply tv x n s h hs hh
      intro v hv
      obtain ⟨g,a,b⟩ := w v hv
      exact ⟨g,a,(eq v hv g a).mp b⟩
    · intro w v hv
      obtain ⟨g,a,b⟩ := w v (sub.2.2.1 _ hv)
      exact ⟨g,a,(eq v hv g a).mpr b⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "u2" a:max => some (some a)
local notation "u3" a:max => some (some (some a))

private def belowForm {α : Type} (P : Programs) (w z X r u s d : α) : Form α :=
  Core.ball w ((exist (test P .depth (u2 w) (u2 z) v1 v0 ⊓ mem v0 (u2 d))).imp
    (Core.ball (some w) (univ ((mapEntry v1 (u3 X) v0).imp
      ((holds (u3 r) v2 (u3 s) v0).iff (holds (u3 u) v2 (u3 s) v0))))))

private theorem equalBelowAll (C : Context T P) (sub : Sub E false X e X D f D)
    (tv : Reflects E o X D u) (hr : Graph T false X e X r) (hu : Graph T false D f D u)
    (hs : finiteSeq E X o s) (d : N) : EqualBelow T X r u s d := by
  have up {n h} (hh : finiteSeq E X n h) : finiteSeq E D n h :=
    ⟨hh.1,fun j y v => sub.2.2.1 _ (hh.2 j y v)⟩
  refine indN (base C) (EqualBelow T X r u s)
    (belowForm P (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) v0)
    ![o,T.ops.zero.val,X,r,u,s] ?_ ?_ ?_ d
  · intro i
    have R := C.R
    unfold Machine.represents at R
    simp only [belowForm,Core.ball,sat_all,sat_imp,sat_iff,sat_inf,sat_ex,memClause,
      satMap C,satHolds,test,show @operation = @call from rfl,call_clause,Option.elim,
      Matrix.cons_val_zero,Matrix.cons_val_one,subAll (E := E) (o := o),R,Machine.exec,
      exists_eq_left,EqualBelow,depth]
    rfl
  · intro c hc
    exact (C.Lw.empty _ hc).elim
  · intro i ih c l n h hh
    by_cases a : T.accepts false n c
    · rw [holdsStep C hr a hs hh,holdsStep C hu a (up hs) (up hh)]
      refine exists_congr fun t => exists_congr fun x => exists_congr fun y =>
        and_congr_right fun q => branchAgreement C sub tv hs n t x y hh ?_
      rw [q]
      intro j hj
      exact ih j (small C hj (downward C l))
    · have bad {m b w} (hw : Graph T false m b m w) : ¬ Holds E w c.val s h := by
        intro z
        obtain ⟨_,_,j,aj,hj,_⟩ := (readRows C (F := fun _ => True) hw c s h).mp z
        have eq : j = n := Subtype.ext
          ((((finiteSequences E C.H o C.ho X).2 _ n.property).2 h hh).1 _ hj.1)
        exact a (eq ▸ aj)
      exact iff_of_false (bad hr) (bad hu)

/-- Internal Tarski–Vaught criterion for membership structures. -/
theorem internalOfReflects (C : Context T P) (sub : setIncl E X D)
    (ne : ¬ voidSet E X)
    (tv : ∀ f, StructureOK E false D f D →
      (∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y)) →
      ∀ u, Graph T false D f D u → Reflects E o X D u) :
    internalElementary E P D X := by
  obtain ⟨e,he,ex,_⟩ := setSatGuard E C.H o C.ho T P C.Lw C.R X ne
  obtain ⟨f,hf,fd,_⟩ := setSatGuard E C.H o C.ho T P C.Lw C.R D
    (fun h => ne fun x hx => h x (sub x hx))
  have st : Sub E false X e X D f D := ⟨he,hf,sub,fun x hx =>
    ⟨(fun h => by cases h),fun y hy => (ex x y hx hy).trans (fd x y (sub x hx) (sub y hy)).symm⟩⟩
  refine ⟨e,f,ex,fd,(elementaryTruth E C.H o C.ho T P C.Lw C.R false X e X D f D).mpr
    ⟨st,(finiteAgreement C st).mp ?_⟩⟩
  obtain ⟨r,hr,_⟩ := graphExists C false X e X
  obtain ⟨u,hu,_⟩ := graphExists C false D f D
  intro c _ s hs
  rw [trueSpec C he hr,trueSpec C hf hu]
  exact equalBelowAll C st (tv f hf fd u hu) hr hu hs (S (depth T c))
    c ((base C).self _) Z _ (emptySeq C X)

open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {Y k a h n B A : M}

def Lifted (E : M → M → Prop) (X k n A : M) :=
  finiteSeq E X n A ∧ ∀ i f, graphValue E A i f → graphOn E f k

def Projects (E : M → M → Prop) (n A a s : M) :=
  graphOn E s n ∧ ∀ i f y, graphValue E A i f → graphValue E f a y → graphValue E s i y

private theorem satGraph {α : Type} (v : α → M) (x y : α) :
    Core.satisfies E (Core.functionGraph x y) v ↔ graphOn E (v x) (v y) :=
  (graphFormulas E v x y x).2.2.1

theorem liftAssignment (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (hy : ∀ y, E y Y ↔ inMeasureHull E X k a y) (hs : finiteSeq E Y n s) :
    ∃ A, Lifted E X k n A ∧ Projects E n A a s := by
  let p : Rel 3 := Core.functionGraph v0 (u2 0) ⊓
    exist (Core.eval (u3 1) v2 v0 ⊓ Core.eval v1 (u3 2) v0)
  let v := ![k,s,a]
  have spec (i f) : instanceRel E p v i f ↔
      graphOn E f k ∧ ∃ y, graphValue E s i y ∧ graphValue E f a y := by
    simp only [instanceRel,p,sat_inf,satGraph,sat_ex,sat_eval,Option.elim]
    rfl
  obtain ⟨A,g,q⟩ := pickGraph H ac (k := n) (D := X) p v (by
    intro i hi
    obtain ⟨y,w⟩ := (hs.1.1.2 i hi).exists
    obtain ⟨f,b,c,d⟩ := (hy y).mp (hs.2 _ _ w)
    exact ⟨f,b,(spec i f).mpr ⟨c,y,w,d⟩⟩)
  have val (i f) (t : graphValue E A i f) := (spec i f).mp (q i f t).2
  refine ⟨A,⟨⟨g,fun i f t => (q i f t).1⟩,fun i f t => (val i f t).1⟩,hs.1,?_⟩
  intro i f y t w
  obtain ⟨gf,z,b,c⟩ := val i f t
  obtain rfl := (gf.1.2 a ((gf.1.1 a).mpr ⟨y,w⟩)).unique w c
  exact b

theorem projectionUnique (H : modelsZF E) (ha : E a k) (l : Lifted E X k n A)
    {t : M} (p : Projects E n A a s) (q : Projects E n A a t) : s = t := by
  refine graphExt H p.1 q.1 fun i y => ?_
  by_cases hi : E i n
  · obtain ⟨f,hf⟩ := (l.1.1.1.2 i hi).exists
    obtain ⟨z,hz⟩ := ((l.2 _ _ hf).1.2 a ha).exists
    have ps := p.2 i f z hf hz
    have qt := q.2 i f z hf hz
    exact ⟨fun w => ((p.1.1.2 i hi).unique ps w) ▸ qt,
      fun w => ((q.1.1.2 i hi).unique qt w) ▸ ps⟩
  exact iff_of_false (fun w => hi ((p.1.1.1 i).mpr ⟨y,w⟩))
    (fun w => hi ((q.1.1.1 i).mpr ⟨y,w⟩))

def FailsAt (E : M → M → Prop) (o n A B u c a y : M) :=
  ∃ s h g, Projects E o A a s ∧ Projects E n B a h ∧ appended E h n y g ∧
    ¬ Holds E u c s g

def Selects (E : M → M → Prop) (D k o n A B u c f : M) :=
  graphOn E f k ∧ ∀ a y, graphValue E f a y →
    (∃ z, E z D ∧ FailsAt E o n A B u c a z) → FailsAt E o n A B u c a y

local notation "u4" a:max => some (some (some (some a)))
local notation "v3" => some (some (some none))

private def projectForm {α : Type} (n A a s : α) :=
  Core.functionGraph s n ⊓ univ (univ (univ
    ((Core.eval (u3 A) v2 v1).imp ((Core.eval v1 (u3 a) v0).imp (Core.eval (u3 s) v2 v0)))))

private def failForm {α : Type} (o n A B u c a y : α) :=
  exist (exist (exist (projectForm (u3 o) (u3 A) (u3 a) v2 ⊓
    (projectForm (u3 n) (u3 B) (u3 a) v1 ⊓
    (appendForm v1 (u3 n) (u3 y) v0 ⊓ (holds (u3 u) (u3 c) v2 v0).not)))))

private theorem failSpec {α : Type} (v : α → M) (o n A B u c a y : α) :
    Core.satisfies E (failForm o n A B u c a y) v ↔
      FailsAt E (v o) (v n) (v A) (v B) (v u) (v c) (v a) (v y) := by
  simp only [failForm,projectForm,appendForm,sat_ex,sat_inf,sat_all,sat_imp,sat_iff,sat_or,
    sat_not,satHolds,satGraph,sat_eval,sat_pair,memClause,Option.elim,FailsAt,Projects,appended]

private theorem selectorExists (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (cl : Closed E D k) (kd : E k D) (o n A B u c : M) :
    ∃ f, E f D ∧ Selects E D k o n A B u c f := by
  let p : Rel 7 := (bex (u2 0)
    (failForm (u3 1) (u3 2) (u3 3) (u3 4) (u3 5) (u3 6) v2 v0)).imp
      (failForm (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) v1 v0)
  let v := ![D,o,n,A,B,u,c]
  have spec (a y) : instanceRel E p v a y ↔
      ((∃ z, E z D ∧ FailsAt E o n A B u c a z) → FailsAt E o n A B u c a y) := by
    simp only [instanceRel,p,sat_imp,sat_bex,failSpec,Option.elim]
    rfl
  obtain ⟨f,g,w⟩ := pickGraph H ac (k := k) (D := D) p v (by
    intro a _
    by_cases h : ∃ z, E z D ∧ FailsAt E o n A B u c a z
    · obtain ⟨z,b,t⟩ := h
      exact ⟨z,b,(spec a z).mpr fun _ => t⟩
    exact ⟨k,kd,(spec a k).mpr fun t => (h t).elim⟩)
  exact ⟨f,cl f g (fun a y h => (w a y h).1),g,fun a y h => (spec a y).mp (w a y h).2⟩

/-- The remaining reflection problem for the pointwise condition. -/
def SelectorReflection (T : Machine E o) (X D k : M) :=
  ∀ f, StructureOK E false D f D →
    (∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y)) →
    ∀ u, Graph T false D f D u → ∀ (c n : N) A B,
      Lifted E X k o A → Lifted E X k n.val B →
      (∃ g, E g D ∧ Selects E D k o n.val A B u c.val g) →
      ∃ g, E g X ∧ Selects E D k o n.val A B u c.val g

private theorem internalHull (C : Context T P) (ac : Core.satisfies E Core.choiceAx default)
    (cl : Closed E D k) (kd : E k D) (ha : E a k)
    (hy : ∀ y, E y Y ↔ inMeasureHull E X k a y) (el : elementaryPart E D Y)
    (refl : SelectorReflection T X D k) : internalElementary E P D Y := by
  obtain ⟨b,hb⟩ := el.2.1
  apply internalOfReflects C el.1 (fun t => t b hb)
  intro f hf fd u hu c n s h hs hh all v hv
  obtain ⟨A,la,pa⟩ := liftAssignment C.H ac hy hs
  obtain ⟨B,lb,pb⟩ := liftAssignment C.H ac hy hh
  obtain ⟨g,gx,gg,good⟩ := refl f hf fd u hu c n A B la lb
    (selectorExists C.H ac cl kd o n.val A B u c.val)
  obtain ⟨y,w⟩ := (gg.1.2 a ha).exists
  obtain ⟨j,aj,tj⟩ := all y ((hy y).mpr ⟨g,gx,gg,w⟩)
  have hd : finiteSeq E D n.val h := ⟨hh.1,fun i z t => el.1 z (hh.2 i z t)⟩
  obtain ⟨l,⟨al,_⟩,_⟩ := (((finiteSequences E C.H o C.ho D).2 _ n.property).2 h hd).2.2
    v hv _ (C.Lw.next n)
  refine ⟨l,al,?_⟩
  by_contra fail
  obtain ⟨s',h',j',ps,ph,aj',nj⟩ :=
    good a y w ⟨v,hv,s,h,l,pa,pb,al,fail⟩
  obtain rfl := projectionUnique C.H ha la ps pa
  obtain rfl := projectionUnique C.H ha lb ph pb
  obtain rfl : j' = j := extSet C.H fun z => (aj' z).trans (aj z).symm
  exact nj tj

theorem reduceInternalMeasureHullStep
    (reflect : ∀ {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
      {T : Machine E o} {P : Programs}, Context T P → Core.satisfies E Core.choiceAx default → ∀ X D k,
      Core.transSet E D → internalElementary E P D X → E k X → SelectorReflection T X D k) :
    Specs.JointFoundations.FND02.internalMeasureHullStep_type.{w} := by
  intro M _ E H ac o ho T P lt rep r q v hr k U θ D X mu kt reg hd el ux kx small
  have C : Context T P := ⟨H,ho,lt,rep⟩
  have ex := toElementaryPart C el
  obtain ⟨hull,trace⟩ := measureHullStep E H ac r q v hr k U θ D X mu kt reg hd ex ux kx small
  refine ⟨?_,trace⟩
  intro a ha
  obtain ⟨Y,hy,ey,xy,ay⟩ := hull a ha
  obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
  have tr := (hr.2.2.2.1 θ D hd).1
  have cl : Closed E D k := fun _ g h => graphClosed H ac hr reg hd kt (ex.1 k kx) g h
  exact ⟨Y,hy,internalHull C ac cl (ex.1 k kx) ha hy ey (reflect C ac X D k tr el kx),xy,ay⟩

section One
local notation "nodeT" t:max x:max y:max => T.ops.mkNode (T.ops.num t) x y
local notation "allT" x:max => nodeT 4 x Z
local notation "eqT" i:max => nodeT 0 (T.ops.pair Z i) (T.ops.pair (S Z) Z)

private theorem allOK (C : Context T P) {c : Num E o} (hc : T.accepts false (S Z) c) :
    T.accepts false Z (allT c) := by
  have m := hc.1
  have l := hc.2.1
  have u := hc.2.2
  have pred : T.ops.pred (T.compute .levels Z Z c) = Z := by
    rcases leCases C l with h|h
    · rcases ((base C).ltS _ _).mp h with t|t
      · exact (C.Lw.empty _ t).elim
      rw [show T.compute .levels Z Z c = Z from t,C.Lw.predZero]
    rw [h,C.Lw.predSucc]
  simp only [Machine.accepts,computeNode C,Ops.branch,(C.Lw.select Z Z _ _).1 rfl]
  simp only [Machine.Laws.zero_num T.ops,Machine.Laws.succ_num,
    show natOps.succ 0 = 1 from rfl,selTag C]
  simp
  simp only [show T.ops.num 0 = Z from rfl]
  exact ⟨m,by rw [pred]; exact C.Lw.empty _,u.resolve_left (by decide)⟩

private theorem guardOK (C : Context T P) (i : N) {c : Num E o} (hc : T.accepts false (S Z) c) :
    T.accepts false (S Z) (nodeT 3 (eqT i) c) := by
  have m := hc.1
  have l := hc.2.1
  have u := hc.2.2
  have un := u.resolve_left (by decide)
  have mx (a : N) : T.ops.max a a = a := by
    by_cases t : a ≺ a
    · exact (C.Lw.maximum a a).1 t
    exact (C.Lw.maximum a a).2 t
  have sm := (C.Lw.maximum Z (S Z)).1 ((base C).self _)
  have eq := (C.Lw.maximum (S Z) _).2 l
  simp only [Machine.accepts,computeNode C,Ops.branch,Ops.variableStep,C.Lw.fst,C.Lw.snd,
    (C.Lw.select Z Z _ _).1 rfl,(C.Lw.select (S Z) Z _ _).2 ((base C).nz _)]
  simp only [Machine.Laws.zero_num T.ops,Machine.Laws.succ_num,
    show natOps.succ 0 = 1 from rfl,selTag C]
  simp
  simp only [show T.ops.num 0 = Z from rfl,show T.ops.num 1 = S Z from rfl,m,un,sm,eq,mx]
  exact ⟨trivial,(fun t => (base C).asymm t t),trivial⟩

private theorem fresh (C : Context T P) (hs : finiteSeq E X o s) (c : N)
    {v} (hv : E v X) : ∃ t, finiteSeq E X o t ∧ Agree T c s t ∧
      graphValue E t (width T c).val v := by
  let i := width T c
  obtain ⟨q,hq,p⟩ := restrictTuple C hs i
  obtain ⟨j,⟨a,hj⟩,_⟩ := (((finiteSequences E C.H o C.ho X).2 _ i.property).2 q hq).2.2
    v hv _ (C.Lw.next i)
  obtain ⟨t,ht,b⟩ := padTuple C (fun h => h v hv) _ j hj
  refine ⟨t,ht,?_,(restrictRead b ((base C).self i) v).mpr ?_⟩
  · intro k hk _ y
    rw [restrictRead b (((base C).ltS k i).mpr (.inl hk)) y,restrictRead p hk y]
    constructor
    · rintro ⟨z,hz,w⟩
      exact ⟨z,(a z).mpr (.inl hz),w⟩
    · rintro ⟨z,hz,w⟩
      rcases (a z).mp hz with m|m
      · exact ⟨z,m,w⟩
      have e := ((pairEquality E C.H _ _ _ _ _ _ w m).mp rfl).1
      have eq : k = i := Subtype.ext e
      subst k
      exact ((base C).asymm hk hk).elim
  · obtain ⟨z,w,_⟩ := pairExists E C.H i.val v
    exact ⟨z,(a z).mpr (.inr w),w⟩

private theorem eqOK (C : Context T P) (i : N) :
    T.accepts false (S Z) (eqT i) := by
  have sm := (C.Lw.maximum Z (S Z)).1 ((base C).self _)
  have mx := (C.Lw.maximum Z Z).2 (C.Lw.empty _)
  simp only [Machine.accepts,computeNode C,Ops.branch,Ops.variableStep,C.Lw.fst,C.Lw.snd,
    (C.Lw.select Z Z _ _).1 rfl,(C.Lw.select (S Z) Z _ _).2 ((base C).nz _),mx,sm]
  simp only [show T.ops.num 0 = Z from rfl,(C.Lw.select Z Z _ _).1 rfl]
  exact ⟨trivial,(fun t => (base C).asymm t t),.inr trivial⟩

private theorem eqSlot (C : Context T P) (hr : Graph T false X e X r)
    (hs : finiteSeq E X o s) {i : Num E o} {x y : M}
    (hx : graphValue E s i.val x) (hh : finiteSeq E X (S Z).val h)
    (hy : graphValue E h T.ops.zero.val y) :
    Holds E r (eqT i).val s h ↔ x = y := by
  rw [holdsStep C hr (eqOK C i) hs hh,nodeBranch C]
  have inj {a b d j} (p : T.ops.pair a b = T.ops.pair d j) : a = d ∧ b = j := by
    simpa only [C.Lw.fst,C.Lw.snd] using
      And.intro (congrArg T.ops.left p) (congrArg T.ops.right p)
  have free (v) : readVar T s h (T.ops.pair Z i) v ↔ v = x := by
    refine ⟨?_,by rintro rfl; exact ⟨i,.inl ⟨rfl,hx⟩⟩⟩
    rintro ⟨j,⟨p,q⟩|⟨p,_⟩⟩
    · rw [(inj p).2] at q
      exact (hs.1.1.2 i.val i.property).unique q hx
    · exact ((base C).nz j (inj p).1).elim
  have bound (v) : readVar T s h (T.ops.pair (S Z) Z) v ↔ v = y := by
    refine ⟨?_,by rintro rfl; exact ⟨Z,.inr ⟨rfl,hy⟩⟩⟩
    rintro ⟨j,⟨p,_⟩|⟨p,q⟩⟩
    · exact ((base C).nz Z (inj p).1.symm).elim
    · have a := congrArg T.ops.pred (inj p).1
      rw [C.Lw.predSucc,C.Lw.predSucc] at a
      rw [a] at q
      exact (hh.1.1.2 _ ((base C).self Z)).unique q hy
  simp [Branch,free,bound,C.Lw.inject.eq_iff]

private theorem guardSpec (C : Context T P) (hr : Graph T false X e X r)
    {c : N} (hc : T.accepts false (S Z) c) (hs : finiteSeq E X o s)
    {i : N} {x : M} (hx : graphValue E s i.val x)
    (ah : appended E T.ops.zero.val T.ops.zero.val x h) (hh : finiteSeq E X (S Z).val h) :
    (¬ Holds E r (allT (nodeT 3 (eqT i) c)).val s T.ops.zero.val) ↔ ¬ Holds E r c.val s h := by
  have ok := guardOK C i hc
  refine (negatedUniversal C hr _ (allOK C ok) hs (emptySeq C X)).trans ?_
  have step {y j} (a : appended E T.ops.zero.val T.ops.zero.val y j)
      (b : finiteSeq E X (S Z).val j) :
      Holds E r (nodeT 3 (eqT i) c).val s j ↔ (x = y → Holds E r c.val s j) := by
    obtain ⟨z,p,_⟩ := pairExists E C.H T.ops.zero.val y
    have q := eqSlot C hr hs hx b (y := y) ⟨z,(a z).mpr (.inr p),p⟩
    rw [holdsStep C hr ok hs b,nodeBranch C]
    simp [Branch,C.Lw.inject.eq_iff,q]
  constructor
  · rintro ⟨y,_,j,a,b,w⟩
    rw [step a b] at w
    obtain ⟨rfl,l⟩ := not_imp.mp w
    have eq : j = h := extSet C.H fun z => (a z).trans (ah z).symm
    exact eq ▸ l
  · exact fun w => ⟨x,hs.2 _ _ hx,h,ah,hh,fun q => w ((step ah hh).mp q rfl)⟩

/-- Reflect a witness of a coded negation, using a fresh free name to
recover agreement at a particular witness from level-zero agreement. -/
theorem reflectOne (C : Context T P) (sub : Sub E false X e X D f D)
    (ag : TupleAgreement T P false X e X D f D)
    (hr : Graph T false X e X r) (hu : Graph T false D f D u)
    {c : N} (hc : T.accepts false (S Z) c) (hs : finiteSeq E X o s)
    (fail : ¬ Holds E u (allT c).val s T.ops.zero.val) :
    ∃ x, E x X ∧ ∃ h, appended E T.ops.zero.val T.ops.zero.val x h ∧
      ¬ Holds E u c.val s h := by
  have up {n t} (w : finiteSeq E X n t) : finiteSeq E D n t :=
    ⟨w.1,fun i y h => sub.2.2.1 _ (w.2 i y h)⟩
  have agree (d : N) (ok : T.accepts false Z d) (t) (ht : finiteSeq E X o t) :
      Holds E r d.val t T.ops.zero.val ↔ Holds E u d.val t T.ops.zero.val := by
    rw [← trueSpec C sub.1 hr,← trueSpec C sub.2.1 hu]
    exact (finiteAgreement C sub).mpr ag d ok t ht
  obtain ⟨x,hx,h,a,b,w⟩ := (negatedUniversal C hr _ (allOK C hc) hs (emptySeq C X)).mp
    (mt (agree _ (allOK C hc) s hs).mp fail)
  obtain ⟨t,ht,g,v⟩ := fresh C hs c hx
  have aux := (guardSpec C hr hc ht v a b).mpr
    (mt (compareAt C (F := fun _ => True) (G := fun _ => True) hr hr hs ht g
      (fun _ _ => ⟨trivial,trivial⟩) h).mpr w)
  have h' := (guardSpec C hu hc (up ht) v a (up b)).mp
    (mt (agree _ (allOK C (guardOK C _ hc)) t ht).mpr aux)
  exact ⟨x,hx,h,a,mt (compareAt C (F := fun _ => True) (G := fun _ => True) hu hu
    (up hs) (up ht) g (fun _ _ => ⟨trivial,trivial⟩) h).mp h'⟩

/-- A predicate on D defined by the negation of an internal formula
at one bound slot, with all its free parameters from X. -/
def OneCode (T : Machine E o) (X D u : M) (R : M → Prop) :=
  ∃ (d : Num E o), ∃ s, T.accepts false (T.ops.succ T.ops.zero) d ∧ finiteSeq E X o s ∧
    ∀ v, E v D → ∀ h, appended E T.ops.zero.val T.ops.zero.val v h →
      (R v ↔ ¬ Holds E u d.val s h)

theorem reflectCoded (C : Context T P) (el : internalElementary E P D X)
    (hf : StructureOK E false D f D)
    (fd : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y))
    (hu : Graph T false D f D u) {R : M → Prop} (code : OneCode T X D u R)
    (ex : ∃ v, E v D ∧ R v) : ∃ v, E v X ∧ R v := by
  obtain ⟨e,j,_,jd,inc⟩ := el
  obtain ⟨sub,ag⟩ := (elementaryTruth E C.H o C.ho T P C.Lw C.R false X e X D j D).mp inc
  have incl {b l} (ok : StructureOK E false D b D)
      (eq : ∀ x y, E x D → E y D → (graphValue E b x y ↔ E x y))
      (eq' : ∀ x y, E x D → E y D → (graphValue E l x y ↔ E x y)) :
      setIncl E b l := by
    intro z hz
    obtain ⟨x,hx,y,hy,p⟩ := ok.2.1 z hz
    obtain ⟨w,hw,q⟩ := (eq' x y hx hy).mpr ((eq x y hx hy).mp ⟨z,hz,p⟩)
    exact (pairExists E C.H x y).unique q p ▸ hw
  obtain rfl : j = f := extSet C.H fun z =>
    ⟨incl sub.2.1 jd fd z,incl hf fd jd z⟩
  obtain ⟨d,t,hd,ht,spec⟩ := code
  obtain ⟨v,hv,w⟩ := ex
  have td : finiteSeq E D o t := ⟨ht.1,fun i y h => sub.2.2.1 _ (ht.2 i y h)⟩
  obtain ⟨g,⟨a,b⟩,_⟩ := (((finiteSequences E C.H o C.ho D).2 _ T.ops.zero.property).2 _
    (emptySeq C D)).2.2 v hv _ (C.Lw.next Z)
  have fail := (negatedUniversal C hu d (allOK C hd) td (emptySeq C D)).mpr
    ⟨v,hv,g,a,b,(spec v hv g a).mp w⟩
  obtain ⟨r,hr,_⟩ := graphExists C false X e X
  obtain ⟨x,hx,h,ah,l⟩ := reflectOne C sub ag hr hu hd ht fail
  exact ⟨x,hx,(spec x (sub.2.2.1 x hx) h ah).mpr l⟩

def SelectorCoding (T : Machine E o) (X D k : M) :=
  ∀ f, StructureOK E false D f D →
    (∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y)) →
    ∀ u, Graph T false D f D u → ∀ (c n : N) A B,
      Lifted E X k o A → Lifted E X k n.val B →
      OneCode T X D u (Selects E D k o n.val A B u c.val)

theorem reflectionOfCoding (C : Context T P) (el : internalElementary E P D X)
    (coding : SelectorCoding T X D k) : SelectorReflection T X D k :=
  fun f hf fd u hu c n A B la lb =>
    reflectCoded C el hf fd hu (coding f hf fd u hu c n A B la lb)

end One

namespace Compile
open private noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
local notation "nd" t:max x:max y:max => T.ops.mkNode (T.ops.num t) x y
variable {m d x y : Num E o}

theorem bottomOK (C : Context T P) (m : N) : T.accepts false m Z := by
  have q (t : Test) : T.compute t Z Z Z = Z := by
    rw [C.Lw.recursion,Ops.step,(C.Lw.select Z Z _ _).1 rfl]
  exact ⟨q _,by rw [q]; exact C.Lw.empty _,.inr (q _)⟩

theorem impOK (C : Context T P) (hx : T.accepts false m x) (hy : T.accepts false m y) :
    T.accepts false m (nd 3 x y) := by
  have zero := (C.Lw.maximum Z Z).2 (C.Lw.empty _)
  have bound : ¬m ≺ T.ops.max (T.compute .levels Z Z x) (T.compute .levels Z Z y) := by
    by_cases h : T.compute .levels Z Z x ≺ T.compute .levels Z Z y
    · rw [(C.Lw.maximum _ _).1 h]; exact hy.2.1
    rw [(C.Lw.maximum _ _).2 h]; exact hx.2.1
  simp only [Machine.accepts,computeNode C,Ops.branch]
  simp only [Machine.Laws.zero_num T.ops,Machine.Laws.succ_num,
    show natOps.succ 0 = 1 from rfl,selTag C]
  simp
  simp only [show T.ops.num 0 = Z from rfl,hx.1,hy.1,zero,
    hx.2.2.resolve_left (by decide),hy.2.2.resolve_left (by decide)]
  exact ⟨trivial,bound,trivial⟩

theorem quantOK (C : Context T P) (hx : T.accepts false (S m) x) :
    T.accepts false m (nd 4 x Z) := by
  have bound : ¬m ≺ T.ops.pred (T.compute .levels Z Z x) := by
    generalize h : T.compute .levels Z Z x = a
    have l := hx.2.1
    rw [h] at l
    rcases ((omegaOrder E C.H o C.ho).2 _ a.property).2.2.1 with b|⟨i,hi,b⟩
    · have eq : a = Z := Subtype.ext (extSet C.H fun z => iff_of_false (b z) (C.Lw.empty z))
      rw [eq,C.Lw.predZero]
      exact C.Lw.empty _
    let j : N := ⟨i,hi⟩
    have eq := (nextSpec C j a).mp b
    rw [eq,C.Lw.predSucc]
    rw [eq] at l
    intro u
    rcases (base C).cmp (S m) j with q|q|q
    · exact l (((base C).ltS _ _).mpr (.inl q))
    · exact l (((base C).ltS _ _).mpr (.inr q))
    · rcases ((base C).ltS _ _).mp q with t|t
      · exact (base C).asymm u t
      · exact noLoop C.H _ (t ▸ u : m ≺ m)
  simp only [Machine.accepts,computeNode C,Ops.branch,(C.Lw.select Z Z _ _).1 rfl]
  simp only [Machine.Laws.zero_num T.ops,Machine.Laws.succ_num,
    show natOps.succ 0 = 1 from rfl,selTag C]
  simp
  exact ⟨hx.1,bound,hx.2.2.resolve_left (by decide)⟩

variable {I : Type w} {b : I → M} {R Q : I → Prop}

def Express (T : Machine E o) (u s : M) (m : Num E o) (b : I → M) (R : I → Prop) :=
  ∃ c : Num E o, T.accepts false m c ∧ ∀ i, Holds E u c.val s (b i) ↔ R i

def Names (E : M → M → Prop) (o s m : M) (b v : I → M) :=
  (∃ i, E i o ∧ ∀ j, graphValue E s i (v j)) ∨
  (∃ i, E i m ∧ ∀ j, graphValue E (b j) i (v j))

structure Frame (T : Machine E o) (P : Programs) (D f u s : M) (m : Num E o) (b : I → M)
    extends Context T P where
  graph : Graph T false D f D u
  rel : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y)
  free : finiteSeq E D o s
  bound : ∀ i, finiteSeq E D m.val (b i)

variable (W : Frame T P D f u s m b)
include W

theorem bot : Express T u s m b (fun _ => False) :=
  ⟨Z,bottomOK W.toContext m,fun _ => iff_of_false (botFalse W.toContext W.graph _ _) id⟩

theorem impl (a : Express T u s m b R) (l : Express T u s m b Q) :
    Express T u s m b (fun i => R i → Q i) := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := l
  have C := W.toContext
  have ok := impOK C hx hy
  refine ⟨_,ok,fun i => ?_⟩
  rw [holdsStep C W.graph ok W.free (W.bound i),nodeBranch C]
  simp [Branch,C.Lw.inject.eq_iff,ex,ey]

omit W [Nonempty M] in
theorem changeProp (a : Express T u s m b R) (q : ∀ i, R i ↔ Q i) :
    Express T u s m b Q := by
  obtain ⟨x,hx,t⟩ := a
  exact ⟨x,hx,fun i => (t i).trans (q i)⟩

theorem neg (a : Express T u s m b R) : Express T u s m b (fun i => ¬ R i) :=
  impl W a (bot W)

theorem conj (a : Express T u s m b R) (q : Express T u s m b Q) :
    Express T u s m b (fun i => R i ∧ Q i) :=
  changeProp (neg W (impl W a (neg W q))) (fun _ => by simp)

noncomputable def extend (i : I) (v : El D) : M :=
  ((((finiteSequences E W.H o W.ho D).2 _ m.property).2 _ (W.bound i)).2.2
    v.val v.property _ (W.Lw.next m)).exists.choose

theorem extendSpec (i : I) (v : El D) :
    appended E (b i) m.val v.val (extend W i v) ∧ finiteSeq E D (S m).val (extend W i v) :=
  ((((finiteSequences E W.H o W.ho D).2 _ m.property).2 _ (W.bound i)).2.2
    v.val v.property _ (W.Lw.next m)).exists.choose_spec

theorem more : Frame T P D f u s (S m) (fun j : I × El D => extend W j.1 j.2) :=
  ⟨W.toContext,W.graph,W.rel,W.free,fun j => (extendSpec W j.1 j.2).2⟩

theorem keep {v : I → M} (h : Names E o s m.val b v) :
    Names E o s (S m).val (fun j : I × El D => extend W j.1 j.2) (fun j => v j.1) := by
  rcases h with ⟨l,a,t⟩|⟨l,a,t⟩
  · exact .inl ⟨l,a,fun j => t j.1⟩
  refine .inr ⟨l,(W.Lw.next m l).mpr (.inl a),fun j => ?_⟩
  obtain ⟨k,hk,p⟩ := t j.1
  exact ⟨k,((extendSpec W j.1 j.2).1 k).mpr (.inl hk),p⟩

theorem lastName :
    Names E o s (S m).val (fun j : I × El D => extend W j.1 j.2) (fun j => j.2.val) := by
  refine .inr ⟨m.val,(base W.toContext).self m,fun j => ?_⟩
  obtain ⟨k,hk,_⟩ := pairExists E W.H m.val j.2.val
  exact ⟨k,((extendSpec W j.1 j.2).1 k).mpr (.inr hk),hk⟩

theorem forallCode {p : I → El D → Prop}
    (q : Express T u s (S m) (fun j : I × El D => extend W j.1 j.2) (fun j => p j.1 j.2)) :
    Express T u s m b (fun i => ∀ v, p i v) := by
  obtain ⟨x,hx,r⟩ := q
  have C := W.toContext
  have ok := quantOK C hx
  refine ⟨_,ok,fun i => ?_⟩
  rw [holdsStep C W.graph ok W.free (W.bound i),nodeBranch C]
  simp only [Branch,C.Lw.inject.eq_iff]
  simp [-Subtype.forall]
  constructor
  · intro t v
    obtain ⟨g,a,w⟩ := t v.val v.property
    have eq : g = extend W i v := extSet W.H fun z => (a z).trans ((extendSpec W i v).1 z).symm
    rw [eq] at w
    exact (r (i,v)).mp w
  · intro t v hv
    exact ⟨_,(extendSpec W i ⟨v,hv⟩).1,(r (i,⟨v,hv⟩)).mpr (t _)⟩

local notation "statV" a:max x:max => T.ops.variableStep a Z Z x

theorem token {v : I → M} (hv : Names E o s m.val b v) :
    ∃ x : N, statV Test.malformed x = Z ∧ ¬ (m ≺ statV Test.levels x) ∧
      ∀ i y, readVar T s (b i) x y ↔ y = v i := by
  have C := W.toContext
  have inj {a p d j} (q : T.ops.pair a p = T.ops.pair d j) : a = d ∧ p = j := by
    simpa only [C.Lw.fst,C.Lw.snd] using
      And.intro (congrArg T.ops.left q) (congrArg T.ops.right q)
  rcases hv with ⟨j,t,h⟩|⟨j,t,h⟩
  · let l : N := ⟨j,t⟩
    refine ⟨T.ops.pair Z l,?_,?_,?_⟩
    · simp only [Ops.variableStep,C.Lw.fst,(C.Lw.select Z Z _ _).1 rfl]
    · simp only [Ops.variableStep,C.Lw.fst]
      exact C.Lw.empty _
    intro i y
    refine ⟨?_,by rintro rfl; exact ⟨l,.inl ⟨rfl,h i⟩⟩⟩
    rintro ⟨a,⟨p,q⟩|⟨p,_⟩⟩
    · rw [(inj p).2] at q
      exact (W.free.1.1.2 _ t).unique q (h i)
    exact ((base C).nz a (inj p).1).elim
  · let l : N := ⟨j,(omegaOrder E C.H o C.ho).1 _ m.property _ t⟩
    refine ⟨T.ops.pair (S l) Z,?_,?_,?_⟩
    · simp only [Ops.variableStep,C.Lw.fst,C.Lw.snd,(C.Lw.select Z Z _ _).1 rfl,
        (C.Lw.select (S l) Z _ _).2 ((base C).nz _)]
    · simp only [Ops.variableStep,C.Lw.fst]
      intro w
      exact downward C w t
    intro i y
    refine ⟨?_,by rintro rfl; exact ⟨l,.inr ⟨rfl,h i⟩⟩⟩
    rintro ⟨a,⟨p,_⟩|⟨p,q⟩⟩
    · exact ((base C).nz l (inj p).1.symm).elim
    have eq := congrArg T.ops.pred (inj p).1
    rw [C.Lw.predSucc,C.Lw.predSucc] at eq
    rw [eq] at q
    exact ((W.bound i).1.1.2 _ t).unique q (h i)

theorem atoms {v w : I → El D} (a : Names E o s m.val b (fun i => (v i).val))
    (l : Names E o s m.val b (fun i => (w i).val)) :
    Express T u s m b (fun i => v i = w i) ∧
    Express T u s m b (fun i => E (v i).val (w i).val) := by
  have C := W.toContext
  obtain ⟨x,hx,lx,rx⟩ := token W a
  obtain ⟨y,hy,ly,ry⟩ := token W l
  have bound : ¬ m ≺ T.ops.max (statV Test.levels x) (statV Test.levels y) := by
    by_cases t : statV Test.levels x ≺ statV Test.levels y
    · rw [(C.Lw.maximum _ _).1 t]; exact ly
    rw [(C.Lw.maximum _ _).2 t]; exact lx
  have zero := (C.Lw.maximum Z Z).2 (C.Lw.empty _)
  have ok (t : ℕ) (ht : t = 0 ∨ t = 1) : T.accepts false m (nd t x y) := by
    rcases ht with rfl|rfl <;>
      simp only [Machine.accepts,computeNode C,Ops.branch,hx,hy,zero] <;>
      simp only [Machine.Laws.zero_num T.ops,Machine.Laws.succ_num,
        show natOps.succ 0 = 1 from rfl,selTag C] <;>
      simp <;> exact bound
  constructor
  · have q := ok 0 (.inl rfl)
    refine ⟨_,q,fun i => ?_⟩
    rw [holdsStep C W.graph q W.free (W.bound i),nodeBranch C]
    simp [Branch,C.Lw.inject.eq_iff,rx,ry,Subtype.val_inj]
  · have q := ok 1 (.inr rfl)
    refine ⟨_,q,fun i => ?_⟩
    rw [holdsStep C W.graph q W.free (W.bound i),nodeBranch C]
    simp [Branch,C.Lw.inject.eq_iff,rx,ry,W.rel _ _ (v i).property (w i).property]

local notation "DD" => (fun x y : El D => E x.val y.val)

theorem standard {α : Type} {n : ℕ} (p : L.BoundedFormula α n)
    (v : I → α → El D) (a : I → Fin n → El D)
    (hv : ∀ j, Names E o s m.val b (fun i => (v i j).val))
    (ha : ∀ j, Names E o s m.val b (fun i => (a i j).val)) :
    letI := interpret DD
    Express T u s m b (fun i => p.Realize (v i) (a i)) := by
  let _ := interpret DD
  induction p generalizing I m with
  | falsum => exact bot W
  | @equal k x y =>
    have name (t : L.Term (α ⊕ Fin k)) :
        Names E o s m.val b (fun i => (t.realize (Sum.elim (v i) (a i))).val) := by
      cases t with
      | var j => cases j with
        | inl j => exact hv j
        | inr j => exact ha j
      | func g => nomatch g
    exact (atoms W (v := fun i => x.realize (Sum.elim (v i) (a i)))
      (w := fun i => y.realize (Sum.elim (v i) (a i))) (name x) (name y)).1
  | @rel k _ r ts =>
    have name (t : L.Term (α ⊕ Fin k)) :
        Names E o s m.val b (fun i => (t.realize (Sum.elim (v i) (a i))).val) := by
      cases t with
      | var j => cases j with
        | inl j => exact hv j
        | inr j => exact ha j
      | func g => nomatch g
    let x := ts (Fin.cast r.down.symm 0)
    let y := ts (Fin.cast r.down.symm 1)
    exact (atoms W (v := fun i => x.realize (Sum.elim (v i) (a i)))
      (w := fun i => y.realize (Sum.elim (v i) (a i))) (name x) (name y)).2
  | imp p q ip iq => exact impl W (ip W v a hv ha) (iq W v a hv ha)
  | @all k p ih =>
    refine forallCode W (p := fun i x => p.Realize (v i) (Fin.snoc (a i) x)) ?_
    apply ih (more W) (fun j => v j.1) (fun j => Fin.snoc (a j.1) j.2) (fun j => keep W (hv j))
    intro j
    cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact lastName W
    | cast j => simp only [Fin.snoc_castSucc]; exact keep W (ha j)

theorem form {α : Type} (p : Form α) (v : I → α → El D)
    (hv : ∀ j, Names E o s m.val b (fun i => (v i j).val)) :
    Express T u s m b (fun i => truth DD p (v i)) :=
  standard W p v (fun _ => Fin.elim0) hv (fun j => j.elim0)

theorem existsCode {p : I → El D → Prop}
    (q : Express T u s (S m) (fun j : I × El D => extend W j.1 j.2) (fun j => p j.1 j.2)) :
    Express T u s m b (fun i => ∃ v, p i v) :=
  changeProp (neg W (forallCode W (p := fun i y => ¬p i y) (neg (more W) q)))
    (fun _ => by simp)

theorem evalCode (tr : Core.transSet E D) (a x y : I → El D)
    (ha : Names E o s m.val b (fun i => (a i).val))
    (hx : Names E o s m.val b (fun i => (x i).val))
    (hy : Names E o s m.val b (fun i => (y i).val)) :
    Express T u s m b (fun i => graphValue E (a i).val (x i).val (y i).val) := by
  refine changeProp (form W (Core.eval (0 : Fin 3) 1 2) (fun i => ![a i,x i,y i]) ?_) ?_
  · intro j
    rcases j with ⟨_|_|_|j,h⟩
    · exact ha
    · exact hx
    · exact hy
    · omega
  · intro i
    let _ : Nonempty (El D) := ⟨y i⟩
    exact (realEval (E := DD) (0 : Fin 3) 1 2 ![a i,x i,y i]).trans (valAbs tr (a i) (x i) (y i))

end Compile

namespace Simulation
open private seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open Compile
variable {m l c n' : Num E o} {G t z j : M}

/-- Rows (s,h,j) relate original free and bound assignments s,h to the
new bound assignment j. The new free assignment t stays fixed. -/
def ValidRows (E : M → M → Prop) (o D n m G : M) :=
  ∀ s h j, Holds E G s h j →
    finiteSeq E D o s ∧ finiteSeq E D n h ∧ finiteSeq E D m j

def MatchVar (T : Machine E o) (G t z m : M) (x : N) :=
  (∀ s h j, Holds E G s h j → ∀ y, ¬ readVar T s h x y) ∨
  (∃ i, E i m ∧ ∀ s h j, Holds E G s h j →
    ∀ y, readVar T s h x y ↔ graphValue E j i y) ∨
  (∃ F, (∃ i, graphValue E t i F) ∧ ∀ s h j, Holds E G s h j →
    ∀ y, readVar T s h x y ↔ ∃ a, graphValue E j z a ∧ graphValue E F a y)

def Related (T : Machine E o) (D G t z n m : M) :=
  E z m ∧ ValidRows E o D n m G ∧ ∀ x : N, MatchVar T G t z m x

def Simulates (T : Machine E o) (D t u : M) (c : N) :=
  ∀ (n m : N) G z, Related T D G t z n.val m.val →
    ∃ d : N, T.accepts false m d ∧ ∀ s h j, Holds E G s h j →
      (Holds E u d.val t j ↔ Holds E u c.val s h)

abbrev Index (E : M → M → Prop) (G : M) :=
  {a : M × M × M // Holds E G a.1 a.2.1 a.2.2}

local notation "J" => Index E G
local notation "js" => (fun i : J => Prod.snd (Prod.snd (Subtype.val i)))
local notation "rd" x:max i:max y:max => readVar T (Prod.fst (Subtype.val i)) (Prod.fst (Prod.snd (Subtype.val i))) x y

theorem readCode (W : Frame T P D f u t m js) (tr : Core.transSet E D)
    (hz : E z m.val) (x : N) (mx : MatchVar T G t z m.val x) :
    ∃ (a b : J → El D) (p : Form (Fin 3)),
      Names E o t m.val js (fun i => (a i).val) ∧
      Names E o t m.val js (fun i => (b i).val) ∧
      ∀ (i : J) (y : El D), truth (fun v w : El D => E v.val w.val) p ![a i,b i,y] ↔
        rd x i y.val := by
  have slot (k) (hk : E k m.val) :
      ∃ a : J → El D, Names E o t m.val js (fun i => (a i).val) ∧
        ∀ i y, graphValue E (js i) k y ↔ y = (a i).val := by
    choose a ha using fun i => ((W.bound i).1.1.2 k hk).exists
    refine ⟨fun i => ⟨a i,(W.bound i).2 _ _ (ha i)⟩,.inr ⟨k,hk,ha⟩,fun i y => ?_⟩
    exact ⟨fun q => ((W.bound i).1.1.2 k hk).unique q (ha i),fun e => e.symm ▸ ha i⟩
  obtain ⟨b,hb,sb⟩ := slot z hz
  rcases mx with miss|⟨k,hk,r⟩|⟨F,⟨k,hk⟩,r⟩
  · exact ⟨b,b,⊥,hb,hb,fun i y => iff_of_false id (miss _ _ _ i.property _)⟩
  · obtain ⟨a,ha,sa⟩ := slot k hk
    refine ⟨a,b,Core.eq 2 0,ha,hb,fun i y => ?_⟩
    rw [r _ _ _ i.property,sa i]
    exact Subtype.ext_iff
  · let a : El D := ⟨F,W.free.2 _ _ hk⟩
    refine ⟨fun _ => a,b,Core.eval 0 1 2,.inl ⟨k,(W.free.1.1.1 k).mpr ⟨F,hk⟩,fun _ => hk⟩,
      hb,fun i y => ?_⟩
    rw [r _ _ _ i.property]
    simp only [sb i,exists_eq_left]
    let _ : Nonempty (El D) := ⟨y⟩
    exact (realEval (E := fun v w : El D => E v.val w.val) (0 : Fin 3) 1 2 ![a,b i,y]).trans (valAbs tr a (b i) y)

theorem binary (W : Frame T P D f u t m js) (tr : Core.transSet E D)
    (hz : E z m.val) (x y : N) (mx : MatchVar T G t z m.val x)
    (my : MatchVar T G t z m.val y) (p : El D → El D → Prop)
    (rel : (∀ v w, p v w ↔ v = w) ∨ (∀ v w, p v w ↔ E v.val w.val)) :
    Express T u t m js (fun i : J => ∃ v w : El D, rd x i v.val ∧ rd y i w.val ∧ p v w) := by
  obtain ⟨a,b,q,ha,hb,hq⟩ := readCode W tr hz x mx
  obtain ⟨l,r,d,hl,hr,hd⟩ := readCode W tr hz y my
  let W' := more W
  let W'' := more W'
  let K := (J × El D) × El D
  let get₁ : K → El D := fun i => i.1.2
  let get₂ : K → El D := fun i => i.2
  let body (i : J) (v w : El D) := rd x i v.val ∧ rd y i w.val ∧ p v w
  apply existsCode W (p := fun i v => ∃ w, body i v w)
  apply existsCode W' (p := fun i w => body i.1 i.2 w)
  apply conj W''
  · refine changeProp (form W'' q (fun i : K => ![a i.1.1,b i.1.1,get₁ i]) ?_)
      (fun i => hq _ _)
    rintro ⟨_|_|_|j,h⟩
    · exact keep W' (keep W ha)
    · exact keep W' (keep W hb)
    · exact keep W' (lastName W)
    · omega
  apply conj W''
  · refine changeProp (form W'' d (fun i : K => ![l i.1.1,r i.1.1,get₂ i]) ?_)
      (fun i => hd _ _)
    rintro ⟨_|_|_|j,h⟩
    · exact keep W' (keep W hl)
    · exact keep W' (keep W hr)
    · exact lastName W'
    · omega
  have e := atoms W'' (v := get₁) (w := get₂) (keep W' (lastName W)) (lastName W')
  rcases rel with g|g
  · exact changeProp e.1 (fun _ => (g _ _).symm)
  · exact changeProp e.2 (fun _ => (g _ _).symm)

local notation "u5" a:max => some (u4 a)
local notation "u6" a:max => some (u5 a)
local notation "u7" a:max => some (u6 a)
local notation "u8" a:max => some (u7 a)
local notation "v4" => some v3
local notation "v5" => some v4
local notation "v6" => some v5

theorem collect (C : Context T P) (D : M) (n m : N)
    (R : M → M → M → Prop) (valid : ∀ s h j, R s h j →
      finiteSeq E D o s ∧ finiteSeq E D n.val h ∧ finiteSeq E D m.val j)
    {k} (p : Form (Option (Option (Option (Option (Fin k)))))) (v : Fin k → M)
    (spec : ∀ a s h j, Core.satisfies E p
      (fun i => i.elim j (fun i => i.elim h (fun i => i.elim s (fun i => i.elim a v)))) ↔ R s h j) :
    ∃ G, ∀ s h j, Holds E G s h j ↔ R s h j := by
  obtain ⟨a,ha,_⟩ := existsMaps E C.H o D
  obtain ⟨b,hb,_⟩ := ((finiteSequences E C.H o C.ho D).2 _ n.property).1
  obtain ⟨c,hc,_⟩ := ((finiteSequences E C.H o C.ho D).2 _ m.property).1
  obtain ⟨l,hl,_⟩ := existsProduct E C.H b c
  obtain ⟨B,hB,_⟩ := existsProduct E C.H a l
  obtain ⟨G,w⟩ := cut C.H B (fun k => ∃ s h j, Key E s h j k ∧ R s h j)
    (exist (exist (exist (key v2 v1 v0 v3 ⊓ p)))) v (by
      intro k
      simp only [sat_ex,sat_inf,satKey,Option.elim]
      exact exists_congr fun s => exists_congr fun h => exists_congr fun j =>
        and_congr_right' (spec k s h j))
  refine ⟨G,fun s h j => ⟨?_,?_⟩⟩
  · rintro ⟨k,hk,t⟩
    obtain ⟨s',h',j',t',q⟩ := ((w k).mp hk).2
    obtain ⟨rfl,rfl,rfl⟩ := keyInj C t t'
    exact q
  · intro q
    obtain ⟨k,t⟩ := makeKey C s h j
    refine ⟨k,(w k).mpr ⟨?_,s,h,j,t,q⟩,t⟩
    obtain ⟨p,hp,x⟩ := t
    obtain ⟨ds,dh,dj⟩ := valid s h j q
    exact (hB k).mpr ⟨s,(ha s).mpr ((seqIff C.H _ _ _).mp ds),p,
      (hl p).mpr ⟨h,(hb h).mpr dh,j,(hc j).mpr dj,hp⟩,x⟩

theorem appendSeq (C : Context T P) (hs : finiteSeq E D m.val s)
    (ha : E a D) (v : appended E s m.val a j) : finiteSeq E D (S m).val j := by
  obtain ⟨g,⟨w,q⟩,_⟩ := (((finiteSequences E C.H o C.ho D).2 _ m.property).2 s hs).2.2
    a ha _ (C.Lw.next m)
  have eq : g = j := extSet C.H fun z => (w z).trans (v z).symm
  exact eq ▸ q

theorem appendRead (C : Context T P) {i y} (ne : i ≠ m.val)
    (v : appended E s m.val a j) : graphValue E j i y ↔ graphValue E s i y := by
  constructor
  · rintro ⟨p,hp,q⟩
    rcases (v p).mp hp with t|t
    · exact ⟨p,t,q⟩
    exact (ne ((pairEquality E C.H _ _ _ _ _ _ q t).mp rfl).1).elim
  · rintro ⟨p,hp,q⟩
    exact ⟨p,(v p).mpr (.inl hp),q⟩

theorem appLast (C : Context T P) (hs : finiteSeq E D m.val s)
    (ha : E a D) (v : appended E s m.val a j) (y) :
    graphValue E j m.val y ↔ y = a := by
  obtain ⟨p,q,_⟩ := pairExists E C.H m.val a
  have t : graphValue E j m.val a := ⟨p,(v p).mpr (.inr q),q⟩
  exact ⟨fun w => ((appendSeq C hs ha v).1.1.2 _ ((base C).self m)).unique w t,
    by rintro rfl; exact t⟩

def NextRows (E : M → M → Prop) (D G n m s h j : M) :=
  ∃ a, E a D ∧ ∃ p q, Holds E G s p q ∧ appended E p n a h ∧ appended E q m a j

theorem nextRows (C : Context T P) (w : ValidRows E o D n'.val m.val G) :
    ∃ L, ∀ s h j, Holds E L s h j ↔ NextRows E D G n'.val m.val s h j := by
  refine collect C D (S n') (S m) (NextRows E D G n'.val m.val) ?_
    (bex (u4 0) (exist (exist (holds (u7 1) v5 v1 v0 ⊓
      (appendForm v1 (u7 2) v2 v4 ⊓ appendForm v0 (u7 3) v2 v3)))))
    ![D,G,n'.val,m.val] ?_
  · rintro s h j ⟨a,ha,p,q,t,l,r⟩
    obtain ⟨ds,dp,dq⟩ := w _ _ _ t
    exact ⟨ds,appendSeq C dp ha l,appendSeq C dq ha r⟩
  · intro a s h j
    simp only [sat_bex,sat_ex,sat_inf,satHolds,appendForm,sat_all,sat_iff,sat_or,sat_pair,
      memClause,Option.elim,NextRows,appended]
    rfl

theorem readFree (C : Context T P) (i : N) (s h y : M) :
    readVar T s h (T.ops.pair Z i) y ↔ graphValue E s i.val y := by
  refine ⟨?_,fun q => ⟨i,.inl ⟨rfl,q⟩⟩⟩
  rintro ⟨j,⟨p,q⟩|⟨p,_⟩⟩
  · have e := congrArg T.ops.right p
    rw [C.Lw.snd,C.Lw.snd] at e
    exact e ▸ q
  have e := congrArg T.ops.left p
  rw [C.Lw.fst,C.Lw.fst] at e
  exact ((base C).nz _ e).elim

theorem readBound (C : Context T P) (i : N) (s h y : M) :
    readVar T s h (T.ops.pair (S i) Z) y ↔ graphValue E h i.val y := by
  refine ⟨?_,fun q => ⟨i,.inr ⟨rfl,q⟩⟩⟩
  rintro ⟨j,⟨p,_⟩|⟨p,q⟩⟩
  · have e := congrArg T.ops.left p
    rw [C.Lw.fst,C.Lw.fst] at e
    exact ((base C).nz _ e.symm).elim
  have e := congrArg (T.ops.pred ∘ T.ops.left) p
  simp only [Function.comp_apply,C.Lw.fst,C.Lw.predSucc] at e
  exact e ▸ q

theorem readOld (C : Context T P) (x : N) (ne : T.ops.pair (S m) Z ≠ x)
    (v : appended E h m.val a j) (s y : M) :
    readVar T s j x y ↔ readVar T s h x y := by
  apply exists_congr
  intro i
  refine or_congr Iff.rfl (and_congr_right fun eq => appendRead C ?_ v)
  exact fun e => ne ((congrArg (fun w => T.ops.pair (S w) Z) (Subtype.ext e : i = m)).symm.trans eq)

theorem extendRelated (C : Context T P) (w : Related T D G t z n'.val m.val)
    {L} (l : ∀ s h j, Holds E L s h j ↔ NextRows E D G n'.val m.val s h j) :
    Related T D L t z (S n').val (S m).val := by
  refine ⟨(C.Lw.next m z).mpr (.inl w.1),?_,?_⟩
  · intro s h j r
    obtain ⟨a,ha,p,q,v,b,d⟩ := (l _ _ _).mp r
    obtain ⟨hs,hp,hq⟩ := w.2.1 _ _ _ v
    exact ⟨hs,appendSeq C hp ha b,appendSeq C hq ha d⟩
  intro x
  by_cases eq : T.ops.pair (S n') Z = x
  · subst x
    refine .inr (.inl ⟨m.val,(base C).self m,?_⟩)
    intro s h j r y
    obtain ⟨a,ha,p,q,v,b,d⟩ := (l _ _ _).mp r
    obtain ⟨_,hp,hq⟩ := w.2.1 _ _ _ v
    rw [readBound C,appLast C hp ha b,appLast C hq ha d]
  have ne {i} (hi : E i m.val) : i ≠ m.val := by
    rintro rfl
    exact (omegaOrder E C.H o C.ho).2 _ m.property |>.2.1 hi
  rcases w.2.2 x with miss|⟨i,hi,t'⟩|⟨F,hF,t'⟩
  · left
    intro s h j r y
    obtain ⟨a,_,p,q,v,b,_⟩ := (l _ _ _).mp r
    rw [readOld C x eq b]
    exact miss _ _ _ v y
  · refine .inr (.inl ⟨i,(C.Lw.next m i).mpr (.inl hi),?_⟩)
    intro s h j r y
    obtain ⟨a,_,p,q,v,b,d⟩ := (l _ _ _).mp r
    rw [readOld C x eq b,t' _ _ _ v,appendRead C (ne hi) d]
  · refine .inr (.inr ⟨F,hF,?_⟩)
    intro s h j r y
    obtain ⟨a,_,p,q,v,b,d⟩ := (l _ _ _).mp r
    rw [readOld C x eq b,t' _ _ _ v]
    exact exists_congr fun _ => and_congr (appendRead C (ne w.1) d).symm Iff.rfl

private theorem binaryIff (_C : Context T P) (w : ValidRows E o D n'.val m.val G)
    (hf : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y))
    (i : J) (x y l : N) :
    (∃ v w : El D, rd x i v.val ∧ rd y i w.val ∧
      ((l = T.ops.num 0 ∧ v = w) ∨ (l = T.ops.num 1 ∧ E v.val w.val))) ↔
    (∃ v w, rd x i v ∧ rd y i w ∧
      ((l = T.ops.num 0 ∧ v = w) ∨ (l = T.ops.num 1 ∧ graphValue E f v w))) := by
  have val {a : N} {v} (q : rd a i v) : E v D := by
    have d := w _ _ _ i.property
    obtain ⟨k,⟨_,p⟩|⟨_,p⟩⟩ := q
    · exact d.1.2 _ _ p
    · exact d.2.1.2 _ _ p
  constructor
  · rintro ⟨v,b,p,q,h⟩
    exact ⟨_,_,p,q,(or_congr (and_congr_right' Subtype.ext_iff)
      (and_congr_right' (hf _ _ v.property b.property).symm)).mp h⟩
  · rintro ⟨v,b,p,q,h⟩
    exact ⟨⟨v,val p⟩,⟨b,val q⟩,p,q,(or_congr (and_congr_right' Subtype.ext_iff)
      (and_congr_right' (hf _ _ (val p) (val q)).symm)).mpr h⟩

local notation "nd" t:max x:max y:max => T.ops.mkNode (T.ops.num t) x y

theorem simulateStep (C : Context T P) (tr : Core.transSet E D)
    (hf : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y))
    (hu : Graph T false D f D u) (ht : finiteSeq E D o t) (c : N)
    (ih : ∀ x : N, depth T x ≺ depth T c → Simulates T D t u x) :
    Simulates T D t u c := by
  intro n m G z w
  have W : Frame T P D f u t m (fun i : Index E G => i.val.2.2) :=
    ⟨C,hu,hf,ht,fun i => (w.2.1 _ _ _ i.property).2.2⟩
  suffices Express T u t m (fun i : Index E G => i.val.2.2) (fun i : Index E G => Holds E u c.val i.val.1 i.val.2.1) by
    obtain ⟨d,ok,h⟩ := this
    exact ⟨d,ok,fun s h' j v => h ⟨(s,h',j),v⟩⟩
  by_cases ex : ∃ i : Index E G, Holds E u c.val i.val.1 i.val.2.1
  case neg => exact changeProp (bot W) (fun i => iff_of_false id (fun p => ex ⟨i,p⟩))
  obtain ⟨i,h⟩ := ex
  obtain ⟨_,_,n',ok,q,tag,x,y,eq,br⟩ := (readRows C (F := fun _ => True) hu c _ _).mp h
  have v := w.2.1 _ _ _ i.property
  have en : n' = n := Subtype.ext
    ((((finiteSequences E C.H o C.ho D).2 _ n.property).2 _ v.2.1).1 _ q.1)
  subst n'
  subst c
  have step (a : Index E G) := (holdsStep C hu ok (w.2.1 _ _ _ a.property).1
    (w.2.1 _ _ _ a.property).2.1).trans (nodeBranch C tag x y)
  rcases br with ⟨v',b,_,_,r⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · have rel : tag = T.ops.num 0 ∨ tag = T.ops.num 1 := r.imp And.left And.left
    let p (a b : El D) := (tag = T.ops.num 0 ∧ a = b) ∨ (tag = T.ops.num 1 ∧ E a.val b.val)
    have rp : (∀ a b, p a b ↔ a = b) ∨ (∀ a b, p a b ↔ E a.val b.val) := by
      rcases rel with e|e
      · left; simp [p,e,C.Lw.inject.eq_iff]
      · right; simp [p,e,C.Lw.inject.eq_iff]
    refine changeProp (binary W tr w.1 x y (w.2.2 x) (w.2.2 y) p rp) fun a =>
      (binaryIff C w.2.1 hf a x y tag).trans (Iff.trans ?_ (step a).symm)
    rcases rel with e|e <;> simp [Branch,e,C.Lw.inject.eq_iff]
  · have bad := ok.2.2.resolve_left (by decide)
    simp only [computeNode C,Ops.branch] at bad
    simp only [Machine.Laws.zero_num T.ops,Machine.Laws.succ_num,
      show natOps.succ 0 = 1 from rfl,selTag C] at bad
    simp [C.Lw.inject.eq_iff] at bad
  · rw [(node3 C x y).1] at ih
    have le (a b : N) : a ≺ S (T.ops.max a b) ∧ b ≺ S (T.ops.max a b) := by
      by_cases l : a ≺ b
      · rw [(C.Lw.maximum a b).1 l]
        exact ⟨((base C).ltS _ _).mpr (.inl l),(base C).self _⟩
      rw [(C.Lw.maximum a b).2 l]
      exact ⟨(base C).self _,((base C).ltS _ _).mpr (leCases C l)⟩
    have b := le (depth T x) (depth T y)
    have recode (d : N) (p : Simulates T D t u d) :
        Express T u t m (fun i : Index E G => i.val.2.2) (fun a : Index E G => Holds E u d.val a.val.1 a.val.2.1) := by
      obtain ⟨l,hl,r⟩ := p _ _ _ _ w
      exact ⟨l,hl,fun a => r _ _ _ a.property⟩
    refine changeProp (impl W (recode x (ih x b.1)) (recode y (ih y b.2))) fun a => ?_
    rw [step a]
    simp [Branch,C.Lw.inject.eq_iff]
  · rw [(node4 C x y).1] at ih
    obtain ⟨L,l⟩ := nextRows C w.2.1
    obtain ⟨d,hd,e⟩ := ih x ((base C).self _) _ _ _ _ (extendRelated C w l)
    let p (a : Index E G) (v : El D) := ∃ g, appended E a.val.2.1 n.val v.val g ∧
      Holds E u x.val a.val.1 g
    refine changeProp (forallCode W (p := p) ⟨d,hd,?_⟩) ?_
    · rintro ⟨a,v⟩
      have b := (w.2.1 _ _ _ a.property).2.1
      obtain ⟨g,⟨q,_⟩,_⟩ := (((finiteSequences E C.H o C.ho D).2 _ n.property).2 _ b).2.2
        v.val v.property _ (C.Lw.next n)
      refine (e _ g (extend W a v) ((l _ _ _).mpr
        ⟨_,v.property,_,_,a.property,q,(extendSpec W a v).1⟩)).trans ?_
      refine ⟨fun j => ⟨g,q,j⟩,?_⟩
      rintro ⟨j,q',h'⟩
      have eq : j = g := extSet C.H fun z => (q' z).trans (q z).symm
      exact eq ▸ h'
    · intro a
      rw [step a]
      simp [Branch,C.Lw.inject.eq_iff,p]

variable {α : Type}

def allRows (G : α) (p : Form (Option (Option (Option α)))) :=
  univ (univ (univ ((holds (u3 G) v2 v1 v0).imp p)))

def matchForm (P : Programs) (o b G t z m x : α) :=
  allRows G (univ (lookupVar P (u4 o) (u4 b) v3 v2 (u4 x) v0).not) ⊔
  (bex m (allRows (some G) (univ
    ((lookupVar P (u5 o) (u5 b) v3 v2 (u5 x) v0).iff (Core.eval v1 v4 v0)))) ⊔
  exist (exist (Core.eval (u2 t) v0 v1) ⊓
    allRows (some G) (univ
      ((lookupVar P (u5 o) (u5 b) v3 v2 (u5 x) v0).iff
        (exist (Core.eval v2 (u6 z) v0 ⊓ Core.eval v5 v0 v1))))))

theorem matchSpec (C : Context T P) (v : α → M) (w b g l a d x : α) (i : N)
    (hw : v w = o) (hb : v b = T.ops.zero.val) (hx : v x = i.val) :
    Core.satisfies E (matchForm P w b g l a d x) v ↔ MatchVar T (v g) (v l) (v a) (v d) i := by
  have lu {β : Type} (r : β → M) (w' b' s' h' x' a' : β) (h1 : r w' = o)
      (h2 : r b' = T.ops.zero.val) (h3 : r x' = i.val) :=
    lookupSpec C r w' b' s' h' x' a' i h1 h2 h3
  simp (disch := simp only [Option.elim,hw,hb,hx]) only [matchForm,allRows,sat_all,sat_imp,
    sat_or,satHolds,sat_bex,sat_ex,sat_not,sat_inf,sat_iff,sat_eval,lu,Option.elim,MatchVar]

def relatedForm (P : Programs) (o b D G t z n m : α) :=
  mem z m ⊓ (allRows G (mapEntry (u3 o) (u3 D) v2 ⊓
    (mapEntry (u3 n) (u3 D) v1 ⊓ mapEntry (u3 m) (u3 D) v0)) ⊓
    Core.ball o (matchForm P (some o) (some b) (some G) (some t) (some z) (some m) v0))

theorem relatedSpec (C : Context T P) (v : α → M) (w b d g l a i k : α)
    (hw : v w = o) (hb : v b = T.ops.zero.val) :
    Core.satisfies E (relatedForm P w b d g l a i k) v ↔
      Related T (v d) (v g) (v l) (v a) (v i) (v k) := by
  simp only [relatedForm,allRows,sat_all,sat_imp,satHolds,Core.ball,sat_inf,satMap C,
    memClause,Option.elim,hw,subAll (E := E) (o := o),Related,ValidRows]
  exact and_congr_right' (and_congr_right' (forall_congr' fun x =>
    matchSpec C _ _ _ _ _ _ _ _ x hw hb rfl))

def simForm (P : Programs) (o b D t u c : α) :=
  Core.ball o (Core.ball (some o) (univ (univ
    ((relatedForm P (u4 o) (u4 b) (u4 D) v1 (u4 t) v0 v3 v2).imp
      (bex (u4 o) (acceptForm P false (u5 o) (u5 b) v3 v0 ⊓
        allRows v2 ((holds (u8 u) v3 (u8 t) v0).iff (holds (u8 u) (u8 c) v2 v1))))))))

theorem simSpec (C : Context T P) (v : α → M) (w b d l r x : α) (a : N)
    (hw : v w = o) (hb : v b = T.ops.zero.val) (hx : v x = a.val) :
    Core.satisfies E (simForm P w b d l r x) v ↔ Simulates T (v d) (v l) (v r) a := by
  simp only [simForm,Core.ball,sat_bex,sat_all,sat_imp,sat_inf,memClause,Option.elim,hw,
    subAll (E := E) (o := o),subEx (E := E) (o := o),Simulates]
  refine forall_congr' fun n => forall_congr' fun m => forall_congr' fun g =>
    forall_congr' fun z => imp_congr (relatedSpec C _ _ _ _ _ _ _ _ _ hw hb)
      (exists_congr fun y => and_congr (accepts_clause C.R false _ _ _ _ _ m y hw hb rfl rfl) ?_)
  simp only [allRows,sat_all,sat_imp,sat_iff,satHolds,Option.elim,hx]

theorem simulate (C : Context T P) (tr : Core.transSet E D)
    (hf : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y))
    (hu : Graph T false D f D u) (ht : finiteSeq E D o t) (c : N) :
    Simulates T D t u c := by
  suffices ∀ d : N, ∀ x : N, depth T x ≺ d → Simulates T D t u x from
    this (S (depth T c)) c ((base C).self _)
  refine indN (base C) (fun d => ∀ x : N, depth T x ≺ d → Simulates T D t u x)
    (Core.ball (some 0) ((exist (test P .depth (u3 0) (u3 1) v1 v0 ⊓ mem v0 v2)).imp
      (simForm P (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) v0)))
    ![o,T.ops.zero.val,D,t,u] ?_ ?_ ?_
  · intro d
    simp only [Core.ball,sat_all,sat_imp,sat_ex,sat_inf,memClause,Option.elim,
      Matrix.cons_val_zero,subAll (E := E) (o := o)]
    refine forall_congr' fun x => imp_congr ?_ (simSpec C _ _ _ _ _ _ _ x rfl rfl rfl)
    refine Iff.trans (exists_congr fun v => and_congr (depthSpec C _ _ _ _ _ x rfl rfl rfl)
      Iff.rfl) ?_
    simp
  · exact fun _ e => (C.Lw.empty _ e).elim
  · intro d ih x hx
    exact simulateStep C tr hf hu ht x (fun y hy => ih y (small C hy (downward C hx)))

def Covers (E : M → M → Prop) (t A : M) :=
  ∀ i F, graphValue E A i F → ∃ j, graphValue E t j F

theorem params (C : Context T P) (ac : Core.satisfies E Core.choiceAx default)
    (kx : E k X) (la : Lifted E X k o A) (lb : Lifted E X k n'.val B) :
    ∃ t, finiteSeq E X o t ∧ Covers E t A ∧ Covers E t B ∧ ∃ j, graphValue E t j k := by
  let l := T.ops.num 1
  let r := T.ops.num 2
  let b := T.ops.pair r Z
  let p : Rel 8 :=
    (Core.ball (u2 0) ((paired P (u3 0) (u3 1) v0 v2).imp (Core.eval (u3 3) v0 v1))) ⊓
    (Core.ball (u2 0) ((mem v0 (u3 5)).imp
      ((paired P (u3 0) (u3 2) v0 v2).imp (Core.eval (u3 4) v0 v1))) ⊓
      (Core.eq v1 (u2 6)).imp (Core.eq v0 (u2 7)))
  -- The penultimate parameter is reserved for the index of the constant.
  let v := ![o,T.ops.zero.val,l.val,A,B,n'.val,b.val,k]
  have pairSpec {β : Type} (w : β → M) (a e i y : β) (j h : N)
      (ha : w a = o) (he : w e = j.val) (hi : w i = h.val) :
      Core.satisfies E (paired P a e i y) w ↔ w y = (T.ops.pair j h).val := by
    exact (call_clause w .pair a e i e y).trans (by rw [ha,he,hi]; exact C.R _ j h j _)
  have spec (i : N) (y) : instanceRel E p v i.val y ↔
      (∀ j : N, i = T.ops.pair Z j → graphValue E A j.val y) ∧
      (∀ j : N, j ≺ n' → i = T.ops.pair l j → graphValue E B j.val y) ∧ (i = b → y = k) := by
    simp only [instanceRel,p,Core.ball,sat_all,sat_inf,sat_imp,sat_eq,sat_eval,memClause,
      Option.elim,show v 0 = o from rfl,subAll (E := E) (o := o)]
    refine and_congr (forall_congr' fun j => imp_congr ?_ Iff.rfl)
      (and_congr (forall_congr' fun j => imp_congr Iff.rfl (imp_congr ?_ Iff.rfl))
        (imp_congr Subtype.val_inj Iff.rfl))
    · exact (pairSpec _ _ _ _ _ Z j rfl rfl rfl).trans Subtype.val_inj
    · exact (pairSpec _ _ _ _ _ l j rfl rfl rfl).trans Subtype.val_inj
  have tag {i j h a : N} (e : T.ops.pair i j = T.ops.pair h a) : i = h ∧ j = a := by
    simpa only [C.Lw.fst,C.Lw.snd] using And.intro
      (congrArg T.ops.left e) (congrArg T.ops.right e)
  have zl : Z ≠ l := C.Lw.inject.ne (show 0 ≠ 1 by decide)
  have zr : Z ≠ r := C.Lw.inject.ne (show 0 ≠ 2 by decide)
  have lr : l ≠ r := C.Lw.inject.ne (show 1 ≠ 2 by decide)
  obtain ⟨t,g,w⟩ := pickGraph C.H ac (k := o) (D := X) p v (by
    intro x hx
    let i : N := ⟨x,hx⟩
    by_cases h : ∃ j : N, i = T.ops.pair Z j
    · obtain ⟨j,e⟩ := h
      obtain ⟨F,q⟩ := (la.1.1.1.2 _ j.property).exists
      refine ⟨F,la.1.2 _ _ q,(spec i F).mpr ⟨?_,?_,?_⟩⟩
      · intro a ha
        rw [← (tag (e.symm.trans ha)).2]; exact q
      · exact fun _ _ ha => (zl (tag (e.symm.trans ha)).1).elim
      · exact fun ha => (zr (tag (e.symm.trans ha)).1).elim
    by_cases h' : ∃ j : N, j ≺ n' ∧ i = T.ops.pair l j
    · obtain ⟨j,jh,e⟩ := h'
      obtain ⟨F,q⟩ := (lb.1.1.1.2 _ jh).exists
      refine ⟨F,lb.1.2 _ _ q,(spec i F).mpr ⟨fun a ha => (h ⟨a,ha⟩).elim,?_,?_⟩⟩
      · intro a _ ha
        rw [← (tag (e.symm.trans ha)).2]; exact q
      · exact fun ha => (lr (tag (e.symm.trans ha)).1).elim
    exact ⟨k,kx,(spec i k).mpr ⟨fun a ha => (h ⟨a,ha⟩).elim,
      fun a q ha => (h' ⟨a,q,ha⟩).elim,fun _ => rfl⟩⟩)
  have entry (i : N) := (g.1.2 _ i.property).exists
  refine ⟨t,⟨g,fun i y q => (w i y q).1⟩,?_,?_,?_⟩
  · intro i F q
    have hi := (la.1.1.1.1 i).mpr ⟨F,q⟩
    let j := T.ops.pair Z ⟨i,hi⟩
    obtain ⟨y,hy⟩ := entry j
    have eq := (la.1.1.1.2 i hi).unique (((spec j y).mp (w _ _ hy).2).1 ⟨i,hi⟩ rfl) q
    exact ⟨_,eq ▸ hy⟩
  · intro i F q
    have hi := (lb.1.1.1.1 i).mpr ⟨F,q⟩
    let a : N := ⟨i,(omegaOrder E C.H o C.ho).1 _ n'.property i hi⟩
    let j := T.ops.pair l a
    obtain ⟨y,hy⟩ := entry j
    have eq := (lb.1.1.1.2 i hi).unique (((spec j y).mp (w _ _ hy).2).2.1 a hi rfl) q
    exact ⟨_,eq ▸ hy⟩
  · obtain ⟨y,hy⟩ := entry b
    have eq := ((spec b y).mp (w _ _ hy).2).2.2 rfl
    exact ⟨_,eq ▸ hy⟩

theorem projection (H : modelsZF E) (tr : Core.transSet E D) (sub : setIncl E X D)
    (la : Lifted E X k n A) (ha : E a k) :
    ∃ s, Projects E n A a s ∧ finiteSeq E D n s := by
  let p : Rel 2 := exist (Core.eval (u3 0) v2 v0 ⊓ Core.eval v0 (u3 1) v1)
  have spec i y : instanceRel E p ![A,a] i y ↔
      ∃ F, graphValue E A i F ∧ graphValue E F a y := by
    simp only [instanceRel,p,sat_ex,sat_inf,sat_eval,Option.elim]
    rfl
  obtain ⟨s,⟨g,w⟩,_⟩ := exactGraph E H p ![A,a] n (by
    intro i hi
    obtain ⟨F,hF⟩ := (la.1.1.1.2 _ hi).exists
    obtain ⟨y,hy⟩ := ((la.2 _ _ hF).1.2 a ha).exists
    refine ⟨y,(spec i y).mpr ⟨F,hF,hy⟩,?_⟩
    intro z hz
    obtain ⟨f,hf,m⟩ := (spec i z).mp hz
    obtain rfl := (la.1.1.1.2 _ hi).unique hf hF
    exact ((la.2 _ _ hf).1.2 a ha).unique m hy)
  refine ⟨s,⟨g,fun i F y q v => (w i y).mpr ⟨(la.1.1.1.1 i).mpr ⟨F,q⟩,
    (spec i y).mpr ⟨F,q,v⟩⟩⟩,g,?_⟩
  intro i y q
  obtain ⟨F,hF,v⟩ := (spec i y).mp ((w i y).mp q).2
  exact (valD tr (sub _ (la.1.2 _ _ hF)) v).2

def Inputs (E : M → M → Prop) (D k o n m A B z l s h j : M) :=
  finiteSeq E D m j ∧ ∃ a, E a k ∧ ∃ y p, graphValue E j z a ∧ graphValue E j l y ∧
    Projects E o A a s ∧ Projects E n B a p ∧ appended E p n y h

theorem inputsExist (C : Context T P) (tr : Core.transSet E D) (sub : setIncl E X D)
    (la : Lifted E X k o A) (lb : Lifted E X k n'.val B) (m : N) (z l : M) :
    ∃ G, ∀ s h j, Holds E G s h j ↔ Inputs E D k o n'.val m.val A B z l s h j := by
  refine collect C D (S n') m (Inputs E D k o n'.val m.val A B z l) ?_
    (mapEntry (u4 4) (u4 1) v0 ⊓ bex (u4 2) (exist (exist
      (Core.eval v3 (u7 5) v2 ⊓ (Core.eval v3 (u7 6) v1 ⊓
      (projectForm (u7 0) (u7 7) v2 v5 ⊓ (projectForm (u7 3) (u7 8) v2 v0 ⊓
        appendForm v0 (u7 3) v1 v4)))))))
    ![o,D,k,n'.val,m.val,z,l,A,B] ?_
  · rintro s h j ⟨hj,a,ha,y,p,_,hy,ps,pp,q⟩
    obtain ⟨s',ps',hs⟩ := projection C.H tr sub la ha
    obtain ⟨p',pp',hp⟩ := projection C.H tr sub lb ha
    obtain rfl := projectionUnique C.H ha la ps' ps
    obtain rfl := projectionUnique C.H ha lb pp' pp
    exact ⟨hs,appendSeq C hp (hj.2 _ _ hy) q,hj⟩
  · intro a s h j
    simp only [satMap C,sat_inf,sat_bex,sat_ex,sat_eval,projectForm,satGraph,sat_all,sat_imp,
      appendForm,sat_iff,memClause,sat_or,sat_pair,Option.elim,Inputs,Projects,appended]
    rfl

omit [Nonempty M] in
private theorem projectRead (la : Lifted E X k n A) (ps : Projects E n A a s)
    (ha : E a k) {i F} (q : graphValue E A i F) (y) :
    graphValue E s i y ↔ graphValue E F a y := by
  constructor
  · intro hy
    obtain ⟨v,hv⟩ := ((la.2 _ _ q).1.2 a ha).exists
    have eq := (ps.1.1.2 i ((ps.1.1.1 i).mpr ⟨y,hy⟩)).unique (ps.2 i F v q hv) hy
    exact eq ▸ hv
  · exact ps.2 i F y q

theorem inputsRelated (C : Context T P) (tr : Core.transSet E D) (sub : setIncl E X D)
    (la : Lifted E X k o A) (lb : Lifted E X k n'.val B) (ca : Covers E t A) (cb : Covers E t B)
    {l : M} (hz : E z m.val) (hl : E l m.val)
    (g : ∀ s h j, Holds E G s h j ↔ Inputs E D k o n'.val m.val A B z l s h j) :
    Related T D G t z (S n').val m.val := by
  have valid : ValidRows E o D (S n').val m.val G := by
    intro s h j r
    obtain ⟨hj,a,ha,y,p,_,hy,ps,pp,q⟩ := (g _ _ _).mp r
    obtain ⟨s',ps',hs⟩ := projection C.H tr sub la ha
    obtain ⟨p',pp',hp⟩ := projection C.H tr sub lb ha
    obtain rfl := projectionUnique C.H ha la ps' ps
    obtain rfl := projectionUnique C.H ha lb pp' pp
    exact ⟨hs,appendSeq C hp (hj.2 _ _ hy) q,hj⟩
  refine ⟨hz,valid,?_⟩
  intro x
  by_cases empty : ∀ s h j, Holds E G s h j → ∀ y, ¬ readVar T s h x y
  · exact .inl empty
  right
  push Not at empty
  obtain ⟨s,h,j,r,y,i,⟨rfl,hi⟩|⟨rfl,hi⟩⟩ := empty
  · obtain ⟨F,q⟩ := (la.1.1.1.2 _ i.property).exists
    refine .inr ⟨F,ca _ _ q,?_⟩
    intro s h j v y
    obtain ⟨hj,a,ha,_,_,t',_,ps,_⟩ := (g _ _ _).mp v
    rw [readFree C,projectRead la ps ha q]
    exact ⟨fun d => ⟨a,t',d⟩,by
      rintro ⟨b,tb,d⟩
      obtain rfl := (hj.1.1.2 _ hz).unique t' tb
      exact d⟩
  · have lt : i ≺ S n' := ((valid _ _ _ r).2.1.1.1.1 i.val).mpr ⟨y,hi⟩
    rcases ((base C).ltS _ _).mp lt with lt|eq
    · obtain ⟨F,q⟩ := (lb.1.1.1.2 _ lt).exists
      refine .inr ⟨F,cb _ _ q,?_⟩
      intro s h j v y
      obtain ⟨hj,a,ha,_,_,t',_,_,pp,d⟩ := (g _ _ _).mp v
      have ne : i.val ≠ n'.val := by
        intro e
        have q' : i = n' := Subtype.ext e
        subst i
        exact (base C).asymm lt lt
      rw [readBound C,appendRead C ne d,projectRead lb pp ha q]
      exact ⟨fun u => ⟨a,t',u⟩,by
        rintro ⟨b,tb,w⟩
        obtain rfl := (hj.1.1.2 _ hz).unique t' tb
        exact w⟩
    · subst i
      refine .inl ⟨l,hl,?_⟩
      intro s h j v y
      obtain ⟨hj,a,ha,b,p,_,t',_,pp,d⟩ := (g _ _ _).mp v
      obtain ⟨p',pp',hp⟩ := projection C.H tr sub lb ha
      obtain rfl := projectionUnique C.H ha lb pp' pp
      rw [readBound C,appLast C hp (hj.2 _ _ t') d]
      exact ⟨by rintro rfl; exact t',fun q => (hj.1.1.2 _ hl).unique q t'⟩

theorem failures (C : Context T P) (tr : Core.transSet E D) (sub : setIncl E X D)
    (hf : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y))
    (hu : Graph T false D f D u) (ht : finiteSeq E D o t)
    (la : Lifted E X k o A) (lb : Lifted E X k n'.val B)
    (ca : Covers E t A) (cb : Covers E t B)
    (c m : N) {z l : M} (hz : E z m.val) (hl : E l m.val) :
    ∃ d : N, T.accepts false m d ∧ ∀ j, finiteSeq E D m.val j →
      ∀ a y, graphValue E j z a → graphValue E j l y → E a k →
        (FailsAt E o n'.val A B u c.val a y ↔ ¬ Holds E u d.val t j) := by
  obtain ⟨G,g⟩ := inputsExist C tr sub la lb m z l
  obtain ⟨d,hd,h⟩ := simulate C tr hf hu ht c _ _ _ _
    (inputsRelated C tr sub la lb ca cb hz hl g)
  refine ⟨d,hd,?_⟩
  intro j hj a y va vy ha
  constructor
  · rintro ⟨s,p,b,ps,pp,q,w⟩
    exact mt (h s b j ((g _ _ _).mpr ⟨hj,a,ha,y,p,va,vy,ps,pp,q⟩)).mp w
  · intro w
    obtain ⟨s,ps,_⟩ := projection C.H tr sub la ha
    obtain ⟨p,pp,hp⟩ := projection C.H tr sub lb ha
    obtain ⟨b,⟨q,_⟩,_⟩ := (((finiteSequences E C.H o C.ho D).2 _ n'.property).2 p hp).2.2
      y (hj.2 _ _ vy) _ (C.Lw.next n')
    exact ⟨s,p,b,ps,pp,q,mt (h s b j ((g _ _ _).mpr ⟨hj,a,ha,y,p,va,vy,ps,pp,q⟩)).mpr w⟩

local notation "D₀" => (fun x y : El D => E (Subtype.val x) (Subtype.val y))
local notation "V" => (El D)

theorem keepValue {I : Type w} {b : I → M} (W : Frame T P D f u t m b)
    {i : I} {x y} (q : graphValue E (b i) x y) (v : V) :
    graphValue E (extend W i v) x y := by
  obtain ⟨p,hp,w⟩ := q
  exact ⟨p,((extendSpec W i v).1 _).mpr (.inl hp),w⟩

theorem lastValue {I : Type w} {b : I → M} (W : Frame T P D f u t m b)
    (i : I) (v : V) : graphValue E (extend W i v) m.val v.val :=
  (appLast W.toContext (W.bound i) v.property (extendSpec W i v).1 _).mpr rfl

theorem graphCode {I : Type w} {b : I → M} (W : Frame T P D f u t m b)
    (tr : Core.transSet E D) (kd : E k D) (tk : ∃ j, graphValue E t j k) (F : I → V)
    (name : Names E o t m.val b (fun i => (F i).val)) :
    Express T u t m b (fun i => graphOn E (F i).val k) := by
  obtain ⟨j,hj⟩ := tk
  let K : V := ⟨k,kd⟩
  let _ : Nonempty V := ⟨K⟩
  refine changeProp (form W (Core.functionGraph false true)
    (fun i x => if x then K else F i) ?_) ?_
  · rintro (_|_)
    · exact name
    · exact .inl ⟨j,(W.free.1.1.1 j).mpr ⟨k,hj⟩,fun _ => hj⟩
  · intro i
    exact (realGraph (E := D₀) false true (fun x => if x then K else F i)).trans
      (graphAbs tr (F i) K)

theorem codeSelects (C : Context T P) (tr : Core.transSet E D) (sub : setIncl E X D)
    (hf : ∀ x y, E x D → E y D → (graphValue E f x y ↔ E x y))
    (hu : Graph T false D f D u) (ht : finiteSeq E X o t)
    (la : Lifted E X k o A) (lb : Lifted E X k n'.val B)
    (ca : Covers E t A) (cb : Covers E t B) (kx : E k X) (tk : ∃ j, graphValue E t j k)
    (c : N) : OneCode T X D u (Selects E D k o n'.val A B u c.val) := by
  have td : finiteSeq E D o t := ⟨ht.1,fun i y w => sub _ (ht.2 i y w)⟩
  let W₀ : Frame T P D f u t Z (fun _ : PUnit.{w+1} => T.ops.zero.val) :=
    ⟨C,hu,hf,td,fun _ => emptySeq C D⟩
  let b₁ : V → M := fun F => extend W₀ PUnit.unit F
  let W₁ : Frame T P D f u t (S Z) b₁ :=
    ⟨C,hu,hf,td,fun F => (extendSpec W₀ PUnit.unit F).2⟩
  let W₂ := more W₁
  let W₃ := more W₂
  let W₄ := more W₃
  let b₄ := fun i : ((V × V) × V) × V => extend W₃ i.1 i.2
  let one := S Z
  let two := S one
  let three := S two
  let four := S three
  have h₂ : two ≺ four := ((base C).ltS _ _).mpr (.inl ((base C).self two))
  have h₁ : one ≺ four := transLT C ((base C).self one) h₂
  obtain ⟨d,hd,sd⟩ := failures C tr sub hf hu td la lb ca cb c four h₁ h₂
  obtain ⟨e,he,se⟩ := failures C tr sub hf hu td la lb ca cb c four h₁ ((base C).self three)
  let test (F a y z : V) := graphValue E F.val a.val y.val →
    ¬ Holds E u e.val t (b₄ (((F,a),y),z)) → ¬ Holds E u d.val t (b₄ (((F,a),y),z))
  have name : Names E o t one.val b₁ (fun F => F.val) :=
    .inr ⟨T.ops.zero.val,(base C).self Z,fun F => lastValue W₀ PUnit.unit F⟩
  have body : Express T u t one b₁ (fun F => ∀ a y z, test F a y z) := by
    apply forallCode W₁ (p := fun F a => ∀ y z, test F a y z)
    apply forallCode W₂ (p := fun i y => ∀ z, test i.1 i.2 y z)
    apply forallCode W₃ (p := fun i z => test i.1.1 i.1.2 i.2 z)
    refine impl W₄ (evalCode W₄ tr (fun i => i.1.1.1) (fun i => i.1.1.2) (fun i => i.1.2)
      (keep W₃ (keep W₂ (keep W₁ name))) (keep W₃ (keep W₂ (lastName W₁)))
      (keep W₃ (lastName W₂))) ?_
    exact impl W₄ (neg W₄ ⟨e,he,fun _ => Iff.rfl⟩) (neg W₄ ⟨d,hd,fun _ => Iff.rfl⟩)
  have both := conj W₁ (graphCode W₁ tr (sub k kx) tk id name) body
  have code : Express T u t one b₁
      (fun F => Selects E D k o n'.val A B u c.val F.val) := by
    refine changeProp both fun F => and_congr_right fun g => ?_
    have spec (a y z : V) (v : graphValue E F.val a.val y.val) :
        test F a y z ↔ (FailsAt E o n'.val A B u c.val a.val z.val →
          FailsAt E o n'.val A B u c.val a.val y.val) := by
      have va := keepValue W₃ (i := ((F,a),y)) (keepValue W₂ (i := (F,a)) (lastValue W₁ F a) y) z
      have vy := keepValue W₃ (i := ((F,a),y)) (lastValue W₂ (F,a) y) z
      have vz := lastValue W₃ ((F,a),y) z
      have ak := (g.1.1 a.val).mpr ⟨_,v⟩
      exact (imp_iff_right v).trans (imp_congr
        (se _ (W₄.bound (((F,a),y),z)) _ _ va vz ak).symm
        (sd _ (W₄.bound (((F,a),y),z)) _ _ va vy ak).symm)
    constructor
    · rintro w a y v ⟨z,hz,p⟩
      obtain ⟨ad,yd⟩ := valD tr F.property v
      exact (spec ⟨a,ad⟩ ⟨y,yd⟩ ⟨z,hz⟩ v).mp (w _ _ _) p
    · intro w a y z v
      exact (spec a y z v).mpr (fun h => w _ _ v ⟨_,z.property,h⟩) v
  obtain ⟨d',ok,q⟩ := neg W₁ code
  refine ⟨d',t,ok,ht,fun F hF j aj => ?_⟩
  have eq : j = b₁ ⟨F,hF⟩ := extSet C.H fun x =>
    (aj x).trans ((extendSpec W₀ PUnit.unit ⟨F,hF⟩).1 x).symm
  rw [eq,q]
  exact not_not.symm

end Simulation
end Hull

open Hull Hull.Simulation in
theorem internalMeasureHullStep :
    Specs.JointFoundations.FND02.internalMeasureHullStep_type.{w} := by
  apply reduceInternalMeasureHullStep
  intro M _ E o T P C ac X D k tr el kx
  refine reflectionOfCoding C el ?_
  intro f _ hf u hu c n A B la lb
  obtain ⟨t,ht,ca,cb,tk⟩ := params C ac kx la lb
  exact codeSelects C tr (toElementaryPart C el).1 hf hu ht la lb ca cb kx tk c

end JointFoundations.FND02
