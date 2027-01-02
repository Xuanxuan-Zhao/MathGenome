import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalNoDescent
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalBranchCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCuts
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalDescentDiagram
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentHull
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalDescentHull
open JointFoundations.FND02 JointFoundations.FND02.Core FirstOrder.Language
open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private SerialOn dcReal realPair from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

universe u
namespace PC2D1.FND06.InternalNoDescent
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy InternalDescentHull
variable {V : Type u} [Nonempty V] {E : V → V → Prop} {o : V}

private theorem singletonTable (Z : modelsZF E) {z j : V} (hz : Zero E z)
    (hj : Next E z j) (a : V) : ∃ f, graphOn E f j ∧ graphValue E f z a := by
  obtain ⟨p,hp,_⟩ := pairExists E Z z a
  obtain ⟨f,hf⟩ := two Z p p
  have val : graphValue E f z a := ⟨p,(hf p).mpr (.inl rfl),hp⟩
  have uniq (x y : V) (h : graphValue E f x y) : x = z ∧ y = a := by
    obtain ⟨q,hq,k⟩ := h
    exact (pairEquality E Z _ _ _ _ _ _ k hp).mp (or_self_iff.mp ((hf q).mp hq))
  have eq (x : V) (hx : E x j) : x = z := ((hj x).mp hx).resolve_left (hz x)
  have mem : E z j := (hj z).mpr (.inr rfl)
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,val⟩
  · intro x
    constructor
    · intro hx
      rw [eq x hx]
      exact ⟨_,val⟩
    · rintro ⟨y,h⟩
      rw [(uniq x y h).1]
      exact mem
  · intro x hx
    rw [eq x hx]
    exact ⟨_,val,fun y h => (uniq _ y h).2⟩
  · intro q hq
    rw [or_self_iff.mp ((hf q).mp hq)]
    exact ⟨z,mem,a,hp⟩

private theorem initial (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {I : Codes.Machine E o} {p : Core.Truth.Programs} {tree rows v H T q t D : V}
    (R : Reduction E I p tree rows v H T q t D) :
    ∃ i P σ N, Zero E i ∧ E i o ∧ History E I t D i P σ ∧ graphValue E P i N ∧ Core.transSet E N := by
  obtain ⟨z,hz,zero⟩ := ho.1.1
  obtain ⟨j,_,hj⟩ := ho.1.2 z hz
  obtain ⟨_,_,_,_,β,A,C,U,J,_,_,row,_⟩ := R.diagram.rows z hz
  obtain ⟨_,B,_,_,_,f,_,_,_,_,_,_,_,_,base⟩ := R.lifts _ _ _ _ _ _ row
  have target := (base zero).2.2
  obtain ⟨P,hP,vP⟩ := singletonTable Z zero hj B
  obtain ⟨σ,hs,vs⟩ := singletonTable Z zero hj f
  have lz (l : V) (h : Le E l z) : l = z := h.resolve_left (zero l)
  refine ⟨z,P,σ,B,zero,hz,⟨⟨j,hj,hP,hs⟩,?_,?_⟩,vP,target.1⟩
  · intro l β' A' C' U' J' N g h r hn hg
    have el := lz l h
    subst l
    have mem : E z j := (hj z).mpr (.inr rfl)
    rw [(hP.1.2 z mem).unique hn vP,(hs.1.2 z mem).unique hg vs]
    obtain ⟨x,y,a,b,hx,hy,ha,_⟩ := row
    obtain ⟨x',y',a',b',hx',hy',ha',_⟩ := r
    have ex := (R.diagram.graph.1.2 z hz).unique hx' hx
    have ey := ((pairEquality E Z _ _ _ _ _ _ hy' hy).mp ex).2
    rw [((pairEquality E Z _ _ _ _ _ _ ha' ha).mp ey).1]
    exact target
  · intro h l _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hl
    exact (zero h (lz l hl ▸ e)).elim

private theorem endpoints (Z : modelsZF E) {I : Codes.Machine E o} {t D : V}
    (definable : DefinableHistory E I t D) (B : V) :
    ∃ A, ∀ x, E x A ↔ E x B ∧
      ∃ i P σ, E i o ∧ History E I t D i P σ ∧ graphValue E P i x := by
  obtain ⟨n,F,a,hF⟩ := definable
  let r : Fin (3+n) → Option (Option (Option (Option (Fin (n+1))))) :=
    Fin.append ![some (some none),some none,none]
      (fun k : Fin n => some (some (some (some k.succ))))
  let v : Fin (n+1) → V := Fin.cons o a
  let φ : Form (Option (Fin (n+1))) :=
    Core.exist (Core.exist (Core.exist
      (Core.mem (some (some none)) (some (some (some (some 0)))) ⊓
        (Formula.relabel r F ⊓ Core.eval (some none) (some (some none)) (some (some (some none)))))))
  obtain ⟨A,hA,_⟩ := exactSubset E Z φ v B
  refine ⟨A,fun x => (hA x).trans (and_congr_right' ?_)⟩
  let _ := Core.interpret E
  simp only [φ,Core.satisfies,existClause,Formula.realize_inf,Formula.realize_relabel]
  refine exists_congr fun i => exists_congr fun P => exists_congr fun σ => ?_
  let s : Option (Option (Option (Option (Fin (n+1))))) → V :=
    fun k => k.elim σ (fun l => l.elim P (fun m => m.elim i (fun j => j.elim x v)))
  have eq : s ∘ r = Fin.append ![i,P,σ] a := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Function.comp_apply,r,Fin.append_left]
      fin_cases j <;> rfl
    · simp only [Function.comp_apply,r,Fin.append_right]
      simp [s,v]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · change Core.satisfies E F (s ∘ r) ↔ _
    rw [eq,hF]
  · exact (graphFormulas E s (some none) (some (some none)) (some (some (some none)))).2.1

private def follows {I : Codes.Machine E o} (t D x y : V) :=
  ∃ i j P σ Q τ, E i o ∧ E j o ∧ Next E i j ∧ History E I t D i P σ ∧
    History E I t D j Q τ ∧ setIncl E P Q ∧ setIncl E σ τ ∧
    graphValue E P i x ∧ graphValue E Q j y ∧ E y x

private def clause {α : Type} {n : ℕ} (F : TupleForm (3+n))
    (a : Fin n → α) (i P σ : α) : Form α :=
  Formula.relabel (Fin.append ![i,P,σ] a) F

private theorem clauseReal {α : Type} {n : ℕ} (F : TupleForm (3+n))
    (a : Fin n → α) (i P σ : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (clause F a i P σ) s ↔
      Core.satisfies E F (Fin.append ![s i,s P,s σ] (s ∘ a)) := by
  let _ := Core.interpret E
  rw [clause,Formula.realize_relabel]
  have eq : s ∘ Fin.append ![i,P,σ] a = Fin.append ![s i,s P,s σ] (s ∘ a) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Function.comp_apply,Fin.append_left]
      fin_cases j <;> rfl
    · simp only [Function.comp_apply,Fin.append_right]
  rw [eq]
  rfl

omit [Nonempty V] in
private theorem successorReal {α : Type} (i j : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (Core.successor i j) s ↔ Next E (s i) (s j) := by
  let _ := Core.interpret E
  simp only [Core.successor,univClause,Formula.realize_iff,Formula.realize_sup]
  exact Iff.rfl

omit [Nonempty V] in
private theorem inclReal {α : Type} (i j : α) (s : α → V) :
    @Formula.Realize L V (Core.interpret E) α (Core.subset i j) s ↔ setIncl E (s i) (s j) := by
  let _ := Core.interpret E
  simp only [Core.subset,Core.ball,univClause,Formula.realize_imp]
  exact Iff.rfl

local notation "w0" => none
local notation "w1" => some w0
local notation "w2" => some w1
local notation "w3" => some w2
local notation "w4" => some w3
local notation "w5" => some w4
local notation "w6" => some w5
local notation "w7" => some w6
local notation "w8" => some w7

/-- Separate the edges witnessed by two nested histories. The quantified
slots in order from the innermost are τ, Q, σ, P, j, i, y, x, pair. -/
private theorem extensionRelation (H : modelsZF E) {I : Codes.Machine E o} {t D : V}
    (definable : DefinableHistory E I t D) (B : V) :
    ∃ R, ∀ p, E p R ↔ E p B ∧ ∃ x y, kuratowski E x y p ∧ follows (I := I) t D x y := by
  obtain ⟨n,F,a,hF⟩ := definable
  let v : Fin (n+1) → V := Fin.cons o a
  let lift := fun k : Fin (n+1) =>
    some (some (some (some (some (some (some (some (some k))))))))
  let φ : Form (Option (Fin (n+1))) :=
    Core.exist <| Core.exist <| Core.exist <| Core.exist <|
    Core.exist <| Core.exist <| Core.exist <| Core.exist <|
    Core.pair w7 w6 w8 ⊓ (Core.mem w5 (lift 0) ⊓ (Core.mem w4 (lift 0) ⊓
    (Core.successor w5 w4 ⊓ (clause F (lift ∘ Fin.succ) w5 w3 w2 ⊓
    (clause F (lift ∘ Fin.succ) w4 w1 w0 ⊓ (Core.subset w3 w1 ⊓
    (Core.subset w2 w0 ⊓ (Core.eval w3 w5 w7 ⊓ (Core.eval w1 w4 w6 ⊓ Core.mem w6 w7)))))))))
  obtain ⟨R,hR,_⟩ := exactSubset E H φ v B
  refine ⟨R,fun p => (hR p).trans (and_congr_right' ?_)⟩
  let _ := Core.interpret E
  simp only [φ,Core.satisfies,existClause,Formula.realize_inf,realPair,successorReal,
    clauseReal,inclReal,realEval]
  refine exists_congr fun x => exists_congr fun y => ?_
  simp only [← exists_and_left,follows]
  refine exists_congr fun i => exists_congr fun j => exists_congr fun P =>
    exists_congr fun σ => exists_congr fun Q => exists_congr fun τ => ?_
  simp only [Function.comp_def,lift,Option.elim,v,Fin.cons_succ]
  rw [← hF,← hF]
  exact Iff.rfl

/-- Code witnessed extensions on the set of possible endpoints, then use
dependent choice in the interpreting model, starting at a given endpoint. -/
private theorem descend (Z : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) {I : Codes.Machine E o} {t D : V}
    (definable : DefinableHistory E I t D) {A a : V} (ha : E a A)
    (down : ∀ x, E x A → ∃ y, E y A ∧ follows (I := I) t D x y) :
    ∃ f, graphOn E f o ∧ (∃ z, E z o ∧ Zero E z ∧ graphValue E f z a) ∧
      ∀ i, E i o → ∃ j, E j o ∧ Next E i j ∧ ∃ x y,
        graphValue E f i x ∧ graphValue E f j y ∧ follows (I := I) t D x y := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨P,hP,_⟩ := existsProduct E H A A
  obtain ⟨R,rel⟩ := extensionRelation H definable P
  have serial : SerialOn E A R := by
    refine ⟨fun p hp => (hP p).mp ((rel p).mp hp).1,?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := down x hx
    obtain ⟨p,hp,_⟩ := pairExists E H x y
    exact ⟨y,hy,p,(rel p).mpr ⟨(hP p).mpr ⟨x,hx,y,hy,hp⟩,x,y,hp,e⟩,hp⟩
  obtain ⟨f,hf,start,path⟩ := dcReal.mp (acImpliesDC E H (Z _ (.inl rfl)))
    o ho A R ⟨⟨a,ha⟩,serial⟩ a ha
  refine ⟨f,hf,start,?_⟩
  intro i hi
  obtain ⟨j,hj,nxt,x,_,y,_,hx,hy,p,hp,pair⟩ := path i hi
  obtain ⟨u,v,h,edge⟩ := ((rel p).mp hp).2
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ h pair).mp rfl
  exact ⟨j,hj,nxt,_,_,hx,hy,edge⟩

/-- Separate history endpoints in the power set of the initial transitive
target so that dependent choice starts at the initial target itself.
The descending graph and its nonempty range are both internal to V. -/
theorem descendingGraph (extend : InternalDescentHull.Expected.extend.{u})
    (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    {tree rows : V} (nice : OmegaTree E o tree) (diagram : Diagram E o tree rows)
    {I : Codes.Machine E o} {p : Core.Truth.Programs}
    (laws : I.Laws) (rep : I.represents p)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    {v H T q t D : V} (R : Reduction E I p tree rows v H T q t D) :
    ∃ f, graphOn E f o ∧
      (∃ i B P σ, Zero E i ∧ E i o ∧ History E I t D i P σ ∧ graphValue E P i B ∧
        graphValue E f i B) ∧
      ∀ k, E k o → ∃ j, E j o ∧ Next E k j ∧ ∃ x y,
        graphValue E f k x ∧ graphValue E f j y ∧ E y x := by
  have zf : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨definable,step⟩ :=
    extend E Z o ho tree rows nice diagram I p laws rep inst v H T q t D R
  let EndAt := fun x => ∃ i P σ, E i o ∧ History E I t D i P σ ∧ graphValue E P i x
  have down (x : V) (hx : EndAt x) : ∃ y, follows (I := I) t D x y ∧ EndAt y := by
    obtain ⟨i,P,σ,hi,hist,hx⟩ := hx
    obtain ⟨j,hj,nxt⟩ := ho.1.2 i hi
    obtain ⟨N,B,s,P',σ',hN,hB,inc,incσ,hv,_,hist',_⟩ := step i j P σ hi nxt hist
    obtain ⟨d,hd,hP,_⟩ := hist.tables
    have e := (hP.1.2 i ((hd i).mpr (.inr rfl))).unique hN hx
    exact ⟨B,⟨i,j,P,σ,P',σ',hi,hj,nxt,hist,hist',inc,incσ,hx,hv,e ▸ hB⟩,
      j,P',σ',hj,hist',hv⟩
  obtain ⟨i,P,σ,B,zero,hi,hist,hB,tr⟩ := initial zf ho R
  obtain ⟨U,hU⟩ := (powerSetSemantics E).mp (zf _ (by simp [memZF])) B
  obtain ⟨A,hA⟩ := endpoints zf definable U
  have base : E B A := (hA B).mpr ⟨(hU B).mpr (fun _ h => h),i,P,σ,hi,hist,hB⟩
  have edgeMem {x y : V} (edge : follows (I := I) t D x y) : E y x := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mem⟩ := edge
    exact mem
  have serial : ∀ x, E x A → ∃ w, E w A ∧ follows (I := I) t D x w := by
    intro x hx
    obtain ⟨sub,last⟩ := (hA x).mp hx
    obtain ⟨w,hw,hw'⟩ := down x last
    have wb := (hU x).mp sub w (edgeMem hw)
    exact ⟨w,(hA w).mpr ⟨(hU w).mpr (tr w wb),hw'⟩,hw⟩
  obtain ⟨f,hf,⟨z,_,hz,start⟩,path⟩ := descend Z ho definable base serial
  have zi : z = i := (extensionalitySemantics E).mp (zf _ (by simp [memZF])) z i
    (fun x => iff_of_false (hz x) (zero x))
  subst z
  refine ⟨f,hf,⟨i,B,P,σ,zero,hi,hist,hB,start⟩,?_⟩
  intro k hk
  obtain ⟨j,hj,nxt,x,y,hx,hy,edge⟩ := path k hk
  exact ⟨j,hj,nxt,x,y,hx,hy,edgeMem edge⟩

/-- Foundation applies to the range of the internal graph even when E
is externally ill-founded. The graph may start at any inhabited index. -/
theorem noDescendingGraph (zf : modelsZF E) {f i B : V}
    (hf : graphOn E f o) (start : graphValue E f i B)
    (path : ∀ k, E k o → ∃ j, E j o ∧ Next E k j ∧ ∃ x y,
      graphValue E f k x ∧ graphValue E f j y ∧ E y x) : False := by
  obtain ⟨d,hd,_⟩ := existsRange E zf f
  obtain ⟨x,hx,minimal⟩ := (foundationSemantics E).mp (zf _ (by simp [memZF])) d
    ⟨B,(hd B).mpr ⟨i,start⟩⟩
  obtain ⟨k,hk⟩ := (hd x).mp hx
  have mem := (hf.1.1 k).mpr ⟨x,hk⟩
  obtain ⟨j,_,_,u,w,hu,hw,edge⟩ := path k mem
  rw [(hf.1.2 k mem).unique hu hk] at edge
  exact minimal w edge ((hd w).mpr ⟨j,hw⟩)

theorem noReduction (extend : InternalDescentHull.Expected.extend.{u})
    (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    {tree rows : V} (nice : OmegaTree E o tree) (diagram : Diagram E o tree rows)
    {I : Codes.Machine E o} {p : Core.Truth.Programs}
    (laws : I.Laws) (rep : I.represents p)
    (inst : ∀ A B f, Embedding E I A B f → Instances E A B f)
    {v H T q t D : V} (R : Reduction E I p tree rows v H T q t D) : False := by
  obtain ⟨f,hf,⟨_,_,_,_,_,_,_,_,start⟩,path⟩ :=
    descendingGraph extend Z ho nice diagram laws rep inst R
  exact noDescendingGraph (fun φ h => Z φ (.inr h)) hf start path

theorem unpad
    (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    {t : V} (nice : OmegaTree E o t) (bad : Descent E o t) :
    ∃ s, OmegaTree E o s ∧ (∀ i, E i o → ∃ b k r g, Active E s i b k r g) ∧
      Descent E o s := by
  obtain ⟨contract,tail⟩ := InternalBranchCodes.pads E Z o ho t nice
  by_cases h : InternalBranchCodes.Frequent E o t
  · obtain ⟨s,f,l,c⟩ := contract h
    obtain ⟨F,hF⟩ := bad
    obtain ⟨G,hG,_⟩ := c.restrict F hF
    refine ⟨s,c.nice,?_,G,hG⟩
    intro i hi
    obtain ⟨b,k,r,g,act,_⟩ := (c.nice.2.2 i hi).resolve_left (c.unpadded i hi)
    exact ⟨b,k,r,g,act⟩
  · exact ((tail h).2 bad).elim

/-- Truncation already produces the full uncollapsed set diagram. For
this same active tree, *every* choice of rows lacks a compatible
reduction if a descending labelling exists and hull extension holds. -/
theorem activeDiagramObstruction
    (extend : InternalDescentHull.Expected.extend.{u})
    (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    {t : V} (nice : OmegaTree E o t) (bad : Descent E o t) :
    ∃ s, OmegaTree E o s ∧ (∀ i, E i o → ∃ b k r g, Active E s i b k r g) ∧
      Descent E o s ∧ (∃ rows, Diagram E o s rows) ∧
      ∀ rows, Diagram E o s rows →
        ∀ (I : Codes.Machine E o) (p : Core.Truth.Programs), I.Laws → I.represents p →
        (∀ A B f, Embedding E I A B f → Instances E A B f) →
        ∀ v H T q u G, ¬ Reduction E I p s rows v H T q u G := by
  obtain ⟨s,hs,active,des⟩ := unpad Z ho nice bad
  refine ⟨s,hs,active,des,InternalCuts.truncate E Z o ho s hs active des,?_⟩
  intro rows diagram I p laws rep inst v H T q u G R
  exact noReduction extend Z ho hs diagram laws rep inst R

/-- A descending labelling would give an active tree on which the
diagram construction fails. This uses the full collapse specification
negatively and does not establish the existence of a collapsed diagram. -/
theorem descentRefutesCollapse
    (extend : InternalDescentHull.Expected.extend.{u})
    (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    {t : V} (nice : OmegaTree E o t) (bad : Descent E o t) :
    ¬ InternalDescentDiagram.Expected.collapse.{u} := by
  obtain ⟨s,hs,active,des,_,obstruction⟩ := activeDiagramObstruction extend Z ho nice bad
  intro collapse
  obtain ⟨rows,diagram,I,p,laws,rep,inst,v,H,T,q,t',D,R⟩ :=
    collapse E Z o ho s hs active des
  exact obstruction rows diagram I p laws rep inst v H T q t' D R

/-- With pad removal and hull extension, the remaining obligation is
exactly the diagram existence statement. The forward direction is vacuous
because the diagram construction takes a descending labelling as input. -/
theorem noDescent_iff_collapse
    (extend : InternalDescentHull.Expected.extend.{u}) :
    InternalNoDescent.Expected.noDescent.{u} ↔ InternalDescentDiagram.Expected.collapse.{u} := by
  constructor
  · intro h M _ r Z ω₀ hω t nice _ bad
    exact (h r Z ω₀ hω t nice bad).elim
  · intro collapse M _ r Z ω₀ hω t nice bad
    exact descentRefutesCollapse extend Z hω nice bad collapse

/-- The initial collapse is available for every active tree with a
descending labelling. Only the extension of histories remains conditional. -/
theorem noDescent_conditional
    (extend : InternalDescentHull.Expected.extend.{u}) :
    InternalNoDescent.Expected.noDescent.{u} :=
  by
    intro M _ r Z o ho t nice bad
    obtain ⟨s,hs,active,des⟩ := unpad Z ho nice bad
    obtain ⟨rows,diagram,I,p,laws,rep,inst,v,H,T,q,t',D,R⟩ :=
      InternalDescentDiagram.collapse r Z o ho s hs active des
    exact noReduction extend Z ho hs diagram laws rep inst R

end PC2D1.FND06.InternalNoDescent

universe v8_closure_54f1ca71d24449f7_u0
theorem _root_.«PC2D1».«FND06».«InternalNoDescent».«noDescent» : _root_.«PC2D1».«FND06».«InternalNoDescent».«Expected».«noDescent».{v8_closure_54f1ca71d24449f7_u0} :=
  @_root_.«PC2D1».«FND06».«InternalNoDescent».«noDescent_conditional».{v8_closure_54f1ca71d24449f7_u0} (@_root_.«PC2D1».«FND06».«InternalDescentHull».«extend».{v8_closure_54f1ca71d24449f7_u0})
