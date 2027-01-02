import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHullSkolem
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHullClosure
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentHullClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentHullSizes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentHullSkolem
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalDescentCopy
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
open private extendGraph nextEq closeNext valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

universe u
namespace PC2D1.FND06.InternalDescentHull
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy
variable {V : Type u} [Nonempty V] {e : V → V → Prop}
  {o t D i j P σ B s : V} {I : Machine e o}

private theorem addEntry (Z : modelsZF e) (g : graphOn e P j)
    {m : V} (nm : Next e j m) (B : V) :
    ∃ P', graphOn e P' m ∧ setIncl e P P' ∧ graphValue e P' j B ∧
      ∀ l x, e l j → graphValue e P' l x → graphValue e P l x := by
  obtain ⟨P',app,G⟩ := extendGraph Z g nm B
  obtain ⟨z,hz,_⟩ := pairExists e Z j B
  have sub : setIncl e P P' := fun w h => (app w).mpr (.inl h)
  refine ⟨P',G,sub,⟨z,(app z).mpr (.inr hz),hz⟩,?_⟩
  intro l x hl hx
  obtain ⟨y,hy,_⟩ := g.1.2 l hl
  have eq := (G.1.2 l ((nm l).mpr (.inl hl))).unique (valSub sub hy) hx
  exact eq ▸ hy

/-- Conditions at just the new row, before either table is enlarged. -/
structure Last (e : V → V → Prop) {o : V} (I : Machine e o)
    (t D j P σ B s : V) : Prop where
  target : ∀ d Q G X M, Row e D j d Q G X M → Target e I Q B s
  coherent : ∀ h b k r g β A C U J N f φ,
    e h j → Active e t h b k r g → Row e D h β A C U J →
    graphValue e P h N → graphValue e σ h f → graphValue e f r φ →
    graphValue e s r φ ∧ (∃ X, Common e N B φ X) ∧
      ∃ X, Level e (fun x => e x A) r X ∧ Agree e f s X

theorem appendHistory (Z : modelsZF e) (ho : leastInductive e o)
    (hi : e i o) (hj : Next e i j) (hist : History e I t D i P σ)
    (last : Last e I t D j P σ B s) :
    ∃ P' σ', setIncl e P P' ∧ setIncl e σ σ' ∧ graphValue e P' j B ∧
      graphValue e σ' j s ∧ History e I t D j P' σ' := by
  obtain ⟨d,nd,g,f⟩ := hist.tables
  have deq : d = j := nextEq Z nd hj
  subst d
  have jo := closeNext Z ho.1 hi hj
  have tr := ((omegaOrder e Z o ho).2 j jo).1
  obtain ⟨m,_,nm⟩ := ho.1.2 j jo
  obtain ⟨P',G,sub,b,old⟩ := addEntry Z g nm B
  obtain ⟨σ',F,inc,a,prev⟩ := addEntry Z f nm s
  have jm := (nm j).mpr (.inr rfl)
  refine ⟨P',σ',sub,inc,b,a,⟨m,nm,G,F⟩,?_,?_⟩
  · intro l β A C U J N w le row hn hw
    rcases le with lt | rfl
    · exact hist.targets l β A C U J N w ((hj l).mp lt) row (old l N lt hn) (prev l w lt hw)
    · rw [(G.1.2 _ jm).unique hn b,(F.1.2 _ jm).unique hw a]
      exact last.target _ _ _ _ _ row
  · intro h l b₀ k r g₀ β A C U J N Y w z φ hl le act row hn hy hw hz hφ
    rcases le with lt | rfl
    · have ht := tr l lt h hl
      exact hist.coherence h l b₀ k r g₀ β A C U J N Y w z φ hl ((hj l).mp lt)
        act row (old h N ht hn) (old l Y lt hy) (prev h w ht hw) (prev l z lt hz) hφ
    · rw [(G.1.2 _ jm).unique hy b,(F.1.2 _ jm).unique hz a]
      exact last.coherent _ _ _ _ _ _ _ _ _ _ _ _ _ hl act row
        (old _ _ hl hn) (prev _ _ hl hw) hφ

open Core.Absolute

omit [Nonempty V] in
theorem liftCollapse {W : Set V} (d : Down e W) {a r b f : W}
    (iso : Core.Collapse.setIso (sub e W) a r b f) :
    Core.Collapse.setIso e a.val r.val b.val f.val := by
  obtain ⟨g,tr,_,_,ran,inj,rel⟩ := iso
  have G := (graphIff d f a).mp g
  have read {x y : V} (h : graphValue e f.val x y) :
      ∃ (i j : W), i.val = x ∧ j.val = y ∧ graphValue (sub e W) f i j := by
    obtain ⟨hx,hy⟩ := valueMem d (f := f) h
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,rfl,(valueIff d _ _ _).mpr h⟩
  refine ⟨G,?_,fun x y h => (G.1.1 x).mpr ⟨y,h⟩,G.1.2,?_,?_,?_⟩
  · intro x hx y hy
    exact tr ⟨x,d _ _ hx b.property⟩ hx ⟨y,d _ _ hy (d _ _ hx b.property)⟩ hy
  · intro y
    constructor
    · intro hy
      let j : W := ⟨y,d _ _ hy b.property⟩
      obtain ⟨i,h⟩ := (ran j).mp hy
      exact ⟨i.val,(valueIff d f i j).mp h⟩
    · rintro ⟨x,h⟩
      obtain ⟨i,j,rfl,rfl,H⟩ := read h
      exact (ran j).mpr ⟨i,H⟩
  · intro x y z hx hy
    obtain ⟨i,k,rfl,rfl,H⟩ := read hx
    obtain ⟨j,l,rfl,eq,L⟩ := read hy
    have : l = k := Subtype.ext eq
    subst l
    exact congrArg Subtype.val (inj _ _ _ H L)
  · intro x y z w hx hy
    obtain ⟨i,k,rfl,rfl,H⟩ := read hx
    obtain ⟨j,l,rfl,rfl,L⟩ := read hy
    exact (valueIff d r i j).symm.trans (rel _ _ _ _ H L)

/-- Only the relation must initially be present in N. Minimality tests
inside N range over fewer subsets. The resulting internal collapse is
also an ambient collapse, so uniqueness identifies both the set and map. -/
theorem transferCollapse (Z : modelsZF e) {N φ r : V}
    (tr : Core.transSet e N) (room : CollapseRoom e N φ) (hr : e r N)
    (wf : Core.Recursion.minimalProperty e φ r)
    (ext : Core.Collapse.extensional (fun x => e x φ) (graphValue e r)) :
    ∃ B f, e B N ∧ e f N ∧ Core.Collapse.setIso e φ r B f ∧
      ∀ D g, Core.Collapse.setIso e φ r D g → D = B ∧ g = f := by
  obtain ⟨hφ,room⟩ := room
  let W : Set V := {x | e x N}
  let a : W := ⟨φ,hφ⟩
  let t : W := ⟨r,hr⟩
  have d : Down e W := fun x y xy hy => tr y hy x xy
  have mw : Core.Recursion.minimalProperty (sub e W) a t := by
    rintro b hb ⟨x,hx⟩
    obtain ⟨i,hi,mi⟩ := wf b.val (fun y hy => hb ⟨y,d _ _ hy b.property⟩ hy) ⟨x.val,hx⟩
    let j : W := ⟨i,d _ _ hi b.property⟩
    exact ⟨j,hi,fun y hy h => mi y.val hy ((valueIff d t y j).mp h)⟩
  have ex : Core.Collapse.extensional (fun x => sub e W x a) (graphValue (sub e W) t) := by
    intro x hx y hy h
    apply Subtype.ext
    apply ext x.val hx y.val hy
    intro i hi
    let j : W := ⟨i,d _ _ hi hφ⟩
    exact (valueIff d t j x).symm.trans ((h j hi).trans (valueIff d t j y))
  obtain ⟨b,f,iso,_⟩ := room t mw ex
  have h := liftCollapse d iso
  obtain ⟨C,g,_,_,uniq⟩ := mostowski e Z φ r wf ext
  obtain ⟨eb,ef⟩ := uniq _ _ h
  refine ⟨b.val,f.val,b.property,f.property,h,?_⟩
  intro D k H
  exact ⟨(uniq D k H).1.trans eb.symm,(uniq D k H).2.trans ef.symm⟩

open FirstOrder.Language
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- Pointwise fixation uses Foundation on a separated set, without
any external well-foundedness assumption on the interpreting relation. -/
theorem fixesTransitive (Z : modelsZF e) {H a f X : V}
    (mem : Membership e H a) (g : graphOn e f H)
    (eqn : Core.Collapse.equation e (fun x => e x H) (graphValue e a) (graphValue e f))
    (tr : Core.transSet e X) (subH : setIncl e X H) :
    ∀ x, e x X → graphValue e f x x := by
  obtain ⟨b,hb⟩ := cut Z X (fun x => ¬ graphValue e f x x) (k := 1)
    (Core.eval (some 0) none none).not ![f] (by
      intro x
      let _ := Core.interpret e
      simp only [Core.satisfies, Formula.realize_not, realEval]
      exact Iff.rfl)
  intro x hx
  by_contra h
  obtain ⟨i,hi,minimal⟩ := (foundationSemantics e).mp (Z _ (by simp [memZF]))
    b ⟨x,(hb x).mpr ⟨hx,h⟩⟩
  obtain ⟨ix,bad⟩ := (hb i).mp hi
  have fix (y : V) (hy : e y i) : graphValue e f y y := by
    by_contra hn
    exact minimal y hy ((hb y).mpr ⟨tr i ix y hy,hn⟩)
  obtain ⟨w,hw,_⟩ := g.1.2 i (subH i ix)
  have same : w = i := by
    apply extSet Z
    intro y
    rw [eqn i w hw y]
    constructor
    · rintro ⟨t,ht,r,v⟩
      have ti := ((mem.2 t i).mp r).2.2
      rwa [(g.1.2 t ht).unique v (fix t ti)]
    · intro yi
      have yh := subH y (tr i ix y yi)
      exact ⟨y,yh,(mem.2 y i).mpr ⟨yh,subH i ix,yi⟩,fix y yi⟩
  exact bad (same ▸ hw)

/-- Set-coded pullback along the inverse collapse, including at
nonstandard indices of the internal omega. -/
theorem pullback (Z : modelsZF e) {H a f u : V}
    (iso : Core.Collapse.setIso e H a B f) (seq : Into e u o B) :
    ∃ v, Into e v o H ∧ ∀ i y, graphValue e v i y →
      ∃ z, graphValue e u i z ∧ graphValue e f y z := by
  let p : Form (Option (Option (Fin 2))) := Core.exist
    (Core.eval (some (some (some 0))) (some (some none)) none ⊓
      Core.eval (some (some (some 1))) (some none) none)
  have meaning (i y : V) : instanceRel e p ![u,f] i y ↔
      ∃ z, graphValue e u i z ∧ graphValue e f y z := by
    let _ := Core.interpret e
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval]
    exact Iff.rfl
  obtain ⟨-,_,dom,_,ran,inj,_⟩ := iso
  have total (i : V) (hi : e i o) : ∃! y, instanceRel e p ![u,f] i y := by
    obtain ⟨z,hz,uniq⟩ := seq.1.1.2 i hi
    obtain ⟨y,hy⟩ := (ran z).mp (seq.2 i z hz)
    refine ⟨y,(meaning i y).mpr ⟨z,hz,hy⟩,?_⟩
    intro t ht
    obtain ⟨w,hw,h⟩ := (meaning i t).mp ht
    rw [uniq w hw] at h
    exact inj t y z h hy
  obtain ⟨v,⟨G,hv⟩,_⟩ := exactGraph e Z p ![u,f] o total
  have spec := fun i y h => (meaning i y).mp (((hv i y).mp h).2)
  refine ⟨v,⟨G,?_⟩,spec⟩
  intro i y h
  obtain ⟨z,_,k⟩ := spec i y h
  exact dom y z k

theorem closedCollapse (Z : modelsZF e) {H a f : V}
    (iso : Core.Collapse.setIso e H a B f) (closed : Closed e o H)
    (transport : ∀ v w, Into e v o H → graphValue e f v w →
      graphOn e w o ∧ ∀ i y z, graphValue e v i y → graphValue e f y z → graphValue e w i z) :
    Closed e o B := by
  intro u hu
  obtain ⟨v,hv,P⟩ := pullback Z iso hu
  obtain ⟨w,hw,_⟩ := iso.1.1.2 v (closed v hv)
  obtain ⟨g,T⟩ := transport v w hv hw
  have eq : u = w := by
    apply graphExt Z hu.1 g
    intro i z
    have both (hi : e i o) : ∃ b, graphValue e u i b ∧ graphValue e w i b := by
      obtain ⟨y,hy,_⟩ := hv.1.1.2 i hi
      obtain ⟨b,hb,h⟩ := P i y hy
      exact ⟨b,hb,T i y b hy h⟩
    constructor
    · intro h
      have hi := (hu.1.1.1 i).mpr ⟨z,h⟩
      obtain ⟨b,k,l⟩ := both hi
      rwa [(hu.1.1.2 i hi).unique h k]
    · intro h
      have hi := (g.1.1 i).mpr ⟨z,h⟩
      obtain ⟨b,k,l⟩ := both hi
      rwa [(g.1.2 i hi).unique h l]
  rw [eq]
  exact (iso.2.2.2.2.1 w).mpr ⟨v,hw⟩

/-- The data to which the local hull construction is applied. -/
structure AtStep {o : V} (I : Machine e o)
    (t D i j P σ b k r g β A C U J γ A' Y Z O d Q G X M N N' f π : V) : Prop where
  active : Active e t i b k r g
  supplier : Row e D i β A C U J
  parent : Row e D b γ A' Y Z O
  child : Row e D j d Q G X M
  current : graphValue e P i N
  previous : graphValue e P b N'
  map : graphValue e σ i f
  other : graphValue e σ b π
  step : StepData e I k r g β A A' d Q C U J

/-- Isolate the two remaining tasks from graph extension and selection
of all row and copy witnesses. -/
def LocalConstruction : Prop :=
  ∀ {V : Type u} [Nonempty V] (e : V → V → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ tree rows, OmegaTree e o tree → Diagram e o tree rows →
  ∀ (I : Machine e o) (p : Programs), I.Laws → I.represents p →
  (∀ A B f, Embedding e I A B f → Instances e A B f) →
  ∀ v H T q t D, Reduction e I p tree rows v H T q t D →
  DefinableHistory e I t D ∧
  ∀ i j P σ, e i o → Next e i j → History e I t D i P σ →
  ∀ b k r g β A C U J γ A' Y Z O d Q G X M N N' f π l φ F W S L K δ R u,
    AtStep I t D i j P σ b k r g β A C U J γ A' Y Z O d Q G X M N N' f π →
    Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u →
    ∃ B s, Shrink e I p N S φ Q R u B s ∧ Last e I t D j P σ B s

theorem assemble (copy : InternalDescentCopy.Expected.copy.{u})
    (build : LocalConstruction.{u}) : Expected.extend.{u} := by
  intro V _ e z o ho tree rows ht hr I p laws rep inst v H T q t D red
  have Z : modelsZF e := fun a h => z a (Set.mem_insert_of_mem _ h)
  obtain ⟨definable,make⟩ := build e z o ho tree rows ht hr I p laws rep inst v H T q t D red
  refine ⟨definable,?_⟩
  intro i j P σ hi hj hist
  have data := red.diagram
  obtain ⟨b,k,r,g,β,A,C,U,J,active,le,sup,_⟩ := data.rows i hi
  have bj := (hj b).mpr le
  have jo := closeNext Z ho.1 hi hj
  have bo := (omegaOrder e Z o ho).1 j jo b bj
  obtain ⟨_,_,_,_,γ,A',Y,Z',O,_,_,par,_⟩ := data.rows b bo
  obtain ⟨_,_,_,_,d,Q,G,X,M,_,_,ch,_⟩ := data.rows j jo
  obtain ⟨m,hm,gP,gσ⟩ := hist.tables
  have eq : m = j := nextEq Z hm hj
  subst m
  have ij := (hj i).mpr (.inr rfl)
  obtain ⟨N,hN,_⟩ := gP.1.2 i ij
  obtain ⟨N',hN',_⟩ := gP.1.2 b bj
  obtain ⟨f,hf,_⟩ := gσ.1.2 i ij
  obtain ⟨π,hπ,_⟩ := gσ.1.2 b bj
  obtain ⟨l,φ,F,W,S,L,K,δ,R,u,c⟩ :=
    copy e z o ho tree rows ht hr I p laws rep inst v H T q t D red i j P σ hi hj hist
      b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π active sup par ch hN hN' hf hπ
  have step := data.steps i j b k r g β A C U J γ A' Y Z' O d Q G X M hi hj active sup par ch
  obtain ⟨B,s,shrink,last⟩ :=
    make i j P σ hi hj hist b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u
      ⟨active,sup,par,ch,hN,hN',hf,hπ,step⟩ c
  obtain ⟨P',σ',incP,incσ,valP,valσ,hist'⟩ := appendHistory Z ho hi hj hist last
  exact ⟨N,B,s,P',σ',hN,shrink.descent,incP,incσ,valP,valσ,hist',
    b,k,r,g,β,A,C,U,J,γ,A',Y,Z',O,d,Q,G,X,M,N',f,π,l,φ,F,W,S,L,K,δ,R,u,
    active,sup,par,ch,hN',hf,hπ,c,shrink⟩


/-- Closure properties needed from the elementary hull for the graph
transport argument. -/
def PairClosed (e : V → V → Prop) (H : V) :=
  ∀ v, e v H → ∀ x y z, e z v → kuratowski e x y z → (e z H ↔ e x H ∧ e y H)

omit [Nonempty V] in
private theorem twoImage {H a f x y z u v w : V}
    (mem : Membership e H a) (g : graphOn e f H)
    (eqn : Core.Collapse.equation e (fun x => e x H) (graphValue e a) (graphValue e f))
    (h : twoSet e x y z) (hx : graphValue e f x u) (hy : graphValue e f y v)
    (hz : graphValue e f z w) : twoSet e u v w := by
  have dom {i j} (p : graphValue e f i j) := (g.1.1 i).mpr ⟨j,p⟩
  intro b
  rw [eqn z w hz b]
  constructor
  · rintro ⟨t,ht,r,k⟩
    rcases (h t).mp (((mem.2 t z).mp r).2.2) with rfl | rfl
    · exact .inl ((g.1.2 t ht).unique k hx)
    · exact .inr ((g.1.2 t ht).unique k hy)
  · rintro (rfl | rfl)
    · exact ⟨x,dom hx,(mem.2 x z).mpr ⟨dom hx,dom hz,(h x).mpr (.inl rfl)⟩,hx⟩
    · exact ⟨y,dom hy,(mem.2 y z).mpr ⟨dom hy,dom hz,(h y).mpr (.inr rfl)⟩,hy⟩

def TwoClosed (e : V → V → Prop) (H : V) :=
  ∀ x y z, twoSet e x y z → e z H → e x H ∧ e y H

omit [Nonempty V] in
theorem pairImage {H a f x y z u v w : V}
    (mem : Membership e H a) (g : graphOn e f H)
    (eqn : Core.Collapse.equation e (fun x => e x H) (graphValue e a) (graphValue e f))
    (two : TwoClosed e H)
    (h : kuratowski e x y z) (hx : graphValue e f x u) (hy : graphValue e f y v)
    (hz : graphValue e f z w) : kuratowski e u v w := by
  obtain ⟨b,hb,c,hc,k⟩ := h
  obtain ⟨bh,ch⟩ := two _ _ _ k ((g.1.1 z).mpr ⟨_,hz⟩)
  obtain ⟨b',p,_⟩ := g.1.2 b bh
  obtain ⟨c',q,_⟩ := g.1.2 c ch
  exact ⟨b',twoImage mem g eqn hb hx hx p,c',twoImage mem g eqn hc hx hy q,
    twoImage mem g eqn k p q hz⟩

/-- Collapse of a graph with fixed domain. In particular, this applies
both to a map with countable transitive domain and to every omega sequence. -/
theorem transportGraph (Z : modelsZF e) {H a f A v w : V}
    (mem : Membership e H a) (g : graphOn e f H)
    (eqn : Core.Collapse.equation e (fun x => e x H) (graphValue e a) (graphValue e f))
    (two : TwoClosed e H) (pairs : PairClosed e H)
    (fix : ∀ i, e i A → graphValue e f i i)
    (seq : Into e v A H) (h : graphValue e f v w) :
    graphOn e w A ∧ ∀ i y z, graphValue e v i y → graphValue e f y z → graphValue e w i z := by
  have push (i y z : V) (read : graphValue e v i y) (val : graphValue e f y z) :
      graphValue e w i z := by
    have fi := fix i ((seq.1.1.1 i).mpr ⟨y,read⟩)
    obtain ⟨t,ht,k⟩ := read
    have th := (pairs v ((g.1.1 v).mpr ⟨_,h⟩) _ _ _ ht k).mpr ⟨(g.1.1 i).mpr ⟨_,fi⟩,(g.1.1 y).mpr ⟨_,val⟩⟩
    obtain ⟨b,hb,_⟩ := g.1.2 t th
    have r := (mem.2 t v).mpr ⟨th,(g.1.1 v).mpr ⟨_,h⟩,ht⟩
    exact ⟨b,(eqn _ _ h b).mpr ⟨t,th,r,hb⟩,pairImage mem g eqn two k fi val hb⟩
  have entry (b : V) (hb : e b w) :
      ∃ i, e i A ∧ ∃ z, kuratowski e i z b ∧ ∃ y, graphValue e v i y ∧ graphValue e f y z := by
    obtain ⟨t,_,r,ft⟩ := (eqn _ _ h b).mp hb
    have tv := ((mem.2 t v).mp r).2.2
    obtain ⟨i,hi,y,k⟩ := seq.1.2 t tv
    have read : graphValue e v i y := ⟨t,tv,k⟩
    obtain ⟨z,hz,_⟩ := g.1.2 y (seq.2 i y read)
    exact ⟨i,hi,z,pairImage mem g eqn two k (fix i hi) hz ft,y,read,hz⟩
  have back (i z : V) (read : graphValue e w i z) :
      e i A ∧ ∃ y, graphValue e v i y ∧ graphValue e f y z := by
    obtain ⟨b,hb,k⟩ := read
    obtain ⟨j,hj,t,l,p⟩ := entry b hb
    obtain ⟨rfl,rfl⟩ := (pairEquality e Z i z j t b b k l).mp rfl
    exact ⟨hj,p⟩
  have total (i : V) (hi : e i A) : ∃! z, graphValue e w i z := by
    obtain ⟨y,hy,uy⟩ := seq.1.1.2 i hi
    obtain ⟨z,hz,uz⟩ := g.1.2 y (seq.2 i y hy)
    refine ⟨z,push i y z hy hz,?_⟩
    intro t ht
    obtain ⟨_,b,hb,k⟩ := back i t ht
    rw [uy b hb] at k
    exact uz t k
  refine ⟨⟨⟨fun i => ⟨fun hi => (total i hi).exists,?_⟩,total⟩,?_⟩,push⟩
  · rintro ⟨z,hz⟩
    exact (back i z hz).1
  · intro b hb
    obtain ⟨i,hi,z,k,_⟩ := entry b hb
    exact ⟨i,hi,z,k⟩

/-- Reindex the transitive collapse of H by an internal bijection from φ. -/
theorem reindexCollapse (Z : modelsZF e) {H a φ r b f : V}
    (mem : Membership e H b) (iso : Core.Collapse.setIso e H b B f)
    (g : graphOn e a φ) (ran : isRange e a H)
    (inj : ∀ x y z, graphValue e a x z → graphValue e a y z → x = y)
    (coded : ∀ i j x y, graphValue e a i x → graphValue e a j y →
      (graphValue e r i j ↔ e x y)) :
    ∃ k, Core.Collapse.setIso e φ r B k := by
  let p : Form (Option (Option (Fin 2))) := Core.exist
    (Core.eval (some (some (some 0))) (some (some none)) none ⊓
      Core.eval (some (some (some 1))) none (some none))
  have meaning (i y : V) : instanceRel e p ![a,f] i y ↔
      ∃ z, graphValue e a i z ∧ graphValue e f z y := by
    let _ := Core.interpret e
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval]
    exact Iff.rfl
  obtain ⟨-,tr,dom,tot,sur,one,rel⟩ := iso
  have total (i : V) (hi : e i φ) : ∃! y, instanceRel e p ![a,f] i y := by
    obtain ⟨x,hx,ux⟩ := g.1.2 i hi
    obtain ⟨y,hy,uy⟩ := tot x ((ran x).mpr ⟨i,hx⟩)
    refine ⟨y,(meaning i y).mpr ⟨x,hx,hy⟩,?_⟩
    intro t ht
    obtain ⟨z,hz,k⟩ := (meaning i t).mp ht
    rw [ux z hz] at k
    exact uy t k
  obtain ⟨k,⟨G,read⟩,_⟩ := exactGraph e Z p ![a,f] φ total
  have split := fun i y h => (meaning i y).mp (((read i y).mp h).2)
  refine ⟨k,G,tr,fun i y h => (G.1.1 i).mpr ⟨y,h⟩,G.1.2,?_,?_,?_⟩
  · intro z
    rw [sur]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨i,hi⟩ := (ran x).mp (dom x z hx)
      exact ⟨i,(read i z).mpr ⟨(g.1.1 i).mpr ⟨x,hi⟩,(meaning i z).mpr ⟨x,hi,hx⟩⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨x,_,hx⟩ := split i z hi
      exact ⟨x,hx⟩
  · intro i j z hi hj
    obtain ⟨x,hx,vx⟩ := split i z hi
    obtain ⟨y,hy,vy⟩ := split j z hj
    rw [one x y z vx vy] at hx
    exact inj i j y hx hy
  · intro i j z w hi hj
    obtain ⟨x,hx,vx⟩ := split i z hi
    obtain ⟨y,hy,vy⟩ := split j w hj
    rw [coded i j x y hx hy,← rel x y z w vx vy,mem.2]
    exact ⟨fun h => ⟨dom x z vx,dom y w vy,h⟩,fun h => h.2.2⟩

theorem collapseTests (Z : modelsZF e) {φ r k : V}
    (iso : Core.Collapse.setIso e φ r B k) :
    Core.Recursion.minimalProperty e φ r ∧
      Core.Collapse.extensional (fun x => e x φ) (graphValue e r) := by
  obtain ⟨-,tr,dom,tot,sur,one,rel⟩ := iso
  constructor
  · rintro d subd ⟨x,hx⟩
    let p : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) (some none) none
    have meaning (i y : V) : instanceRel e p ![k] i y ↔ graphValue e k i y := by
      exact realEval _ _ _ _
    have total (i : V) (hi : e i d) : ∃! y, instanceRel e p ![k] i y := by
      simp only [meaning]
      exact tot i (subd i hi)
    obtain ⟨Y,hY,_⟩ := exactImage e Z p ![k] d total
    simp only [meaning] at hY
    obtain ⟨z,hz,_⟩ := tot x (subd x hx)
    obtain ⟨t,ht,minimal⟩ := (foundationSemantics e).mp (Z _ (by simp [memZF]))
      Y ⟨z,(hY z).mpr ⟨x,hx,hz⟩⟩
    obtain ⟨i,hi,ki⟩ := (hY t).mp ht
    refine ⟨i,hi,?_⟩
    intro j hj ji
    obtain ⟨u,hu,_⟩ := tot j (subd j hj)
    exact minimal u ((rel j i u t hu ki).mp ji) ((hY u).mpr ⟨j,hj,hu⟩)
  · intro i hi j hj eq
    obtain ⟨x,hx,_⟩ := tot i hi
    obtain ⟨y,hy,_⟩ := tot j hj
    have xy : x = y := by
      apply extSet Z
      intro z
      by_cases h : e z B
      · obtain ⟨w,hw⟩ := (sur z).mp h
        rw [← rel w i z x hw hx,← rel w j z y hw hy,eq w (dom w z hw)]
      · exact iff_of_false (fun p => h (tr x ((sur x).mpr ⟨i,hx⟩) z p))
          (fun p => h (tr y ((sur y).mpr ⟨j,hy⟩) z p))
    subst y
    exact one i j x hx hy

theorem codedDescent (Z : modelsZF e) {N φ r k : V}
    (tr : Core.transSet e N) (room : CollapseRoom e N φ) (hr : e r N)
    (iso : Core.Collapse.setIso e φ r B k) :
    e B N ∧ e k N ∧ ∀ D g, Core.Collapse.setIso e φ r D g → D = B ∧ g = k := by
  obtain ⟨wf,ext⟩ := collapseTests Z iso
  obtain ⟨C,f,hC,hf,_,unique⟩ := transferCollapse Z tr room hr wf ext
  obtain ⟨rfl,rfl⟩ := unique B k iso
  exact ⟨hC,hf,unique⟩


namespace Room
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
local notation "s4" x:max => some (some (some (some x)))

variable {α : Type}

def tests (a r : α) : Form α :=
  Core.univ ((Core.ball v0 (Core.mem v0 (s2 a))).imp
    ((Core.exist (Core.mem v0 v1)).imp
      (Core.bex v0 (Core.ball v1 (Core.eval (s3 r) v0 v1).not)))) ⊓
  Core.ball a (Core.ball (some a)
    ((Core.ball (s2 a) ((Core.eval (s3 r) v0 v2).iff (Core.eval (s3 r) v0 v1))).imp
      (Core.eq v1 v0)))

def witness (a r b f : α) : Form α :=
  Core.functionGraph f a ⊓
  (Core.ball b (Core.ball v0 (Core.mem v0 (s2 b))) ⊓
  (Core.univ ((Core.mem v0 (some b)).iff (Core.exist (Core.eval (s2 f) v0 v1))) ⊓
  (Core.univ (Core.univ (Core.univ ((Core.eval (s3 f) v2 v0).imp
    ((Core.eval (s3 f) v1 v0).imp (Core.eq v2 v1))))) ⊓
  Core.univ (Core.univ (Core.univ (Core.univ ((Core.eval (s4 f) v3 v1).imp
    ((Core.eval (s4 f) v2 v0).imp ((Core.eval (s4 r) v3 v2).iff (Core.mem v1 v0))))))))))

def formula (a : α) : Form α :=
  Core.univ ((tests (some a) v0).imp (Core.exist (Core.exist (witness (s3 a) v2 v1 v0))))

theorem testsReal (a r : α) (v : α → V) :
    @Formula.Realize L V (Core.interpret e) α (tests a r) v ↔
    Core.Recursion.minimalProperty e (v a) (v r) ∧
      Core.Collapse.extensional (fun x => e x (v a)) (graphValue e (v r)) := by
  let _ := Core.interpret e
  simp only [tests, Core.ball, Core.bex, univClause, existClause, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_inf, Formula.realize_not, memReal, eqReal,
    realEval, Option.elim]
  exact Iff.rfl

theorem witnessReal (a r b f : α) (v : α → V) :
    @Formula.Realize L V (Core.interpret e) α (witness a r b f) v ↔
      Core.Collapse.setIso e (v a) (v r) (v b) (v f) := by
  let _ := Core.interpret e
  simp only [witness, Core.ball, univClause, existClause, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_inf, memReal, eqReal, realEval, realGraph, Option.elim]
  constructor
  · rintro ⟨g,tr,ran,inj,rel⟩
    exact ⟨g,tr,fun x y h => (g.1.1 x).mpr ⟨y,h⟩,g.1.2,ran,inj,rel⟩
  · rintro ⟨g,tr,_,_,ran,inj,rel⟩
    exact ⟨g,tr,ran,inj,rel⟩

omit [Nonempty V] in
theorem equation {a r b f : V} (iso : Core.Collapse.setIso e a r b f) :
    Core.Collapse.equation e (fun x => e x a) (graphValue e r) (graphValue e f) := by
  obtain ⟨-,tr,dom,_,ran,_,rel⟩ := iso
  intro x z hx y
  constructor
  · intro yz
    obtain ⟨t,ht⟩ := (ran y).mp (tr z ((ran z).mpr ⟨x,hx⟩) y yz)
    exact ⟨t,dom t y ht,(rel t x y z ht hx).mpr yz,ht⟩
  · rintro ⟨t,_,tx,ht⟩
    exact (rel t x y z ht hx).mp tx

theorem formulaReal (a : α) (v : α → V) :
    Core.truth e (formula a) v ↔
    ∀ r, Core.Recursion.minimalProperty e (v a) r →
      Core.Collapse.extensional (fun x => e x (v a)) (graphValue e r) →
      ∃ b f, Core.Collapse.setIso e (v a) r b f ∧
        Core.Collapse.equation e (fun x => e x (v a)) (graphValue e r) (graphValue e f) := by
  let _ := Core.interpret e
  simp only [Core.truth,formula,univClause,existClause,Formula.realize_imp,testsReal,
    witnessReal,Option.elim]
  constructor
  · intro h r w t
    obtain ⟨b,f,iso⟩ := h r ⟨w,t⟩
    exact ⟨b,f,iso,equation iso⟩
  · rintro h r ⟨w,t⟩
    obtain ⟨b,f,iso,_⟩ := h r w t
    exact ⟨b,f,iso⟩

end Room

omit [Nonempty V] in
theorem mapRoom {A N r φ f : V} (elem : Instances e A N f)
    (room : CollapseRoom e A r) (hr : graphValue e f r φ) (hφ : e φ N) :
    CollapseRoom e N φ := by
  obtain ⟨ha,h⟩ := room
  let a : {x // e x A} := ⟨r,ha⟩
  let b : {x // e x N} := ⟨φ,hφ⟩
  let : Nonempty {x // e x A} := ⟨a⟩
  let : Nonempty {x // e x N} := ⟨b⟩
  have agree := elem 1 (Room.formula 0) (fun _ => a) (fun _ => b) (fun _ => hr)
  refine ⟨hφ,?_⟩
  exact (Room.formulaReal 0 (fun _ : Fin 1 => b)).mp
    (agree.mp ((Room.formulaReal 0 (fun _ : Fin 1 => a)).mpr h))


namespace OrdinalCode
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

def pairF {α : Type} (p x y z : α) : Form α :=
  Core.exist (Core.pair (some x) (some y) none ⊓ Core.eval (some p) none (some z))

theorem pairReal {α : Type} (p x y z : α) (v : α → V) :
    @Formula.Realize L V (Core.interpret e) α (pairF p x y z) v ↔
    Pair e (v p) (v x) (v y) (v z) := by
  let _ := Core.interpret e
  have pair {β : Type} (a b c : β) (s : β → V) :
      Formula.Realize (Core.pair a b c) s ↔ kuratowski e (s a) (s b) (s c) :=
    (graphFormulas e s a b c).1
  simp only [pairF,existClause,Formula.realize_inf,pair,realEval,Option.elim]
  exact Iff.rfl

/-- An internal least-disagreement argument. No external ordinal
induction on the possibly nonstandard order is used. -/
theorem compatible (Z : modelsZF e) {φ p q : V}
    (P : Coding e p φ) (Q : Coding e q φ) :
    ∀ x y z, e x φ → e y φ → Pair e p x y z → Pair e q x y z := by
  let bad := fun z => ∃ x, e x φ ∧ ∃ y, e y φ ∧ Pair e p x y z ∧ ¬ Pair e q x y z
  obtain ⟨D,hD⟩ := cut Z φ bad (k := 3)
    (Core.bex (some 0) (Core.bex (some (some 0))
      (pairF (some (some (some 1))) (some none) none (some (some none)) ⊓
        (pairF (some (some (some 2))) (some none) none (some (some none))).not)))
    ![φ,p,q] (by
      intro z
      let _ := Core.interpret e
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,Formula.realize_not,
        memReal,pairReal]
      exact Iff.rfl)
  intro a b c ha hb hc
  by_contra h
  have subD : setIncl e D φ := fun i hi => ((hD i).mp hi).1
  obtain ⟨z,hz,least⟩ := P.1.2.1 D subD
    ⟨c,(hD c).mpr ⟨P.2.2.2.1 a b c ha hb hc,a,ha,b,hb,hc,h⟩⟩
  have zφ := subD z hz
  obtain ⟨x,hx,y,hy,v,n⟩ := ((hD z).mp hz).2
  obtain ⟨w,t,_⟩ := Q.2.1 x y hx hy
  have wφ := Q.2.2.2.1 x y w hx hy t
  have agree (u i j : V) (hu : e u φ) (lt : e u z) (hi : e i φ) (hj : e j φ)
      (k : Pair e p i j u) : Pair e q i j u := by
    by_contra ne
    exact least u ((hD u).mpr ⟨hu,i,hi,j,hj,k,ne⟩) lt
  rcases P.1.2.2.2.1 z zφ w wφ with eq | zw | wz
  · exact n (eq.symm ▸ t)
  · obtain ⟨i,j,hi,hj,k⟩ := Q.2.2.1 z zφ
    obtain ⟨u,l,_⟩ := P.2.1 i j hi hj
    have lt := (P.2.2.2.2 i j u x y z hi hj hx hy l v).2.mpr
      ((Q.2.2.2.2 i j z x y w hi hj hx hy k t).2.mp zw)
    have eq := (Q.2.1 i j hi hj).unique (agree u i j (P.2.2.2.1 i j u hi hj l) lt hi hj l) k
    exact P.1.2.2.1 z zφ (eq ▸ lt)
  · obtain ⟨i,j,hi,hj,k⟩ := P.2.2.1 w wφ
    have kw := agree w i j wφ wz hi hj k
    obtain ⟨rfl,rfl⟩ := (Q.2.2.2.2 i j w x y w hi hj hx hy kw t).1.mp rfl
    exact n ((P.2.1 i j hi hj).unique k v ▸ t)

theorem decode (Z : modelsZF e) {φ p q c r : V}
    (P : Coding e p φ) (Q : Coding e q φ) (code : Binary e p φ c (graphValue e r)) :
    Binary e q φ c (graphValue e r) :=
  fun x y z hx hy h => code x y z hx hy (compatible Z Q P x y z hx hy h)

end OrdinalCode

open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem limitOfClosed (Z : modelsZF e) {N φ : V}
    (ho : leastInductive e o) (closed : Closed e o N)
    (tr : Core.transSet e N) (hn : e φ N)
    (ina : Inaccessible e (fun x => e x N) o φ) :
    ∀ x, e x φ → ∃ y, e y φ ∧ e x y := by
  intro x hx
  let p : Form (Option (Option (Fin 1))) := Core.eq none (some (some 0))
  have meaning (i y : V) : instanceRel e p ![x] i y ↔ y = x := Iff.rfl
  have total (i : V) (_ : e i o) : ∃! y, instanceRel e p ![x] i y :=
    ⟨x,(meaning i x).mpr rfl,fun y hy => (meaning i y).mp hy⟩
  obtain ⟨f,⟨gf,read⟩,_⟩ := exactGraph e Z p ![x] o total
  have val (i y : V) (h : graphValue e f i y) := (meaning i y).mp (((read i y).mp h).2)
  have fn := closed f ⟨gf,fun i y h => (val i y h).symm ▸ tr φ hn x hx⟩
  obtain ⟨b,hb,g⟩ := ina.2.2.1 o f ina.2.1 fn ⟨gf,fun i y h => (val i y h).symm ▸ hx⟩
  obtain ⟨i,hi,_⟩ := ho.1.1
  exact ⟨b,hb,g.2 i x ((read i x).mpr ⟨hi,(meaning i x).mpr rfl⟩)⟩

/-- Every ordinal below φ is a subset of its own hierarchy stage.
Separate the counterexamples before using minimality. -/
private theorem ordinalStage (Z : modelsZF e) {N φ d H : V}
    (ord : isOrdSet e φ) (tr : Core.transSet e N) (hn : e φ N)
    (nd : Next e φ d) (g : graphOn e H d)
    (rule : ∀ i U, graphValue e H i U → ∀ x, e x U ↔
      e x N ∧ ∃ j W, e j i ∧ graphValue e H j W ∧ setIncl e x W) :
    ∀ i U, e i φ → graphValue e H i U → setIncl e i U := by
  let bad := fun i => ∃ U, graphValue e H i U ∧ ∃ x, e x i ∧ ¬ e x U
  obtain ⟨b,hb⟩ := cut Z φ bad (k := 1)
    (Core.exist (Core.eval (some (some 0)) (some none) none ⊓
      Core.bex (some none) (Core.mem none (some none)).not)) ![H] (by
      intro i
      let _ := Core.interpret e
      simp only [Core.satisfies,existClause,Core.bex,Formula.realize_inf,Formula.realize_not,
        realEval,memReal]
      exact Iff.rfl)
  intro i U hi hu x hx
  by_contra ne
  obtain ⟨j,hj,minimal⟩ := ord.2.1 b (fun t ht => ((hb t).mp ht).1)
    ⟨i,(hb i).mpr ⟨hi,U,hu,x,hx,ne⟩⟩
  obtain ⟨jφ,W,hw,y,hy,no⟩ := (hb j).mp hj
  have yφ := ord.1 j jφ y hy
  obtain ⟨Y,hY,_⟩ := g.1.2 y ((nd y).mpr (.inl yφ))
  apply no
  refine (rule j W hw y).mpr ⟨tr φ hn y yφ,y,Y,hy,hY,?_⟩
  intro z hz
  by_contra fail
  exact minimal y ((hb y).mpr ⟨yφ,Y,hY,z,hz,fail⟩) hy

omit [Nonempty V] in
theorem boundPair {φ x y : V} (ord : isOrdSet e φ)
    (lim : ∀ i, e i φ → ∃ a, e a φ ∧ e i a) (hi : e x φ) (hj : e y φ) :
    ∃ a, e a φ ∧ e x a ∧ e y a := by
  rcases ord.2.2.2.1 x hi y hj with h | h | h
  · subst y
    obtain ⟨a,ha,ia⟩ := lim x hi
    exact ⟨a,ha,ia,ia⟩
  · obtain ⟨a,ha,ja⟩ := lim y hj
    exact ⟨a,ha,ord.2.2.2.2 x hi y hj a ha ⟨h,ja⟩,ja⟩
  · obtain ⟨a,ha,ia⟩ := lim x hi
    exact ⟨a,ha,ia,ord.2.2.2.2 y hj x hi a ha ⟨h,ia⟩⟩

theorem levelPair (Z : modelsZF e) {N φ X : V} (tr : Core.transSet e N)
    (lim : ∀ x, e x φ → ∃ y, e y φ ∧ e x y)
    (level : Level e (fun x => e x N) φ X) {i j z : V}
    (hi : e i φ) (hj : e j φ) (hz : e z N) (pair : kuratowski e i j z) : e z X := by
  obtain ⟨hn,_,ord,d,H,_,_,nd,g,hX,rule⟩ := level
  have stage := ordinalStage Z ord tr hn nd g rule
  obtain ⟨a,ha,ia,ja⟩ := boundPair ord lim hi hj
  obtain ⟨b,hb,ab⟩ := lim a ha
  obtain ⟨A,hA,_⟩ := g.1.2 a ((nd a).mpr (.inl ha))
  obtain ⟨B,hB,_⟩ := g.1.2 b ((nd b).mpr (.inl hb))
  have isub := stage a A ha hA i ia
  have jsub := stage a A ha hA j ja
  obtain ⟨s,hs,t,ht,p⟩ := pair
  refine (rule φ X hX z).mpr ⟨hz,b,B,hb,hB,?_⟩
  intro w hw
  refine (rule b B hB w).mpr ⟨tr z hz w hw,a,A,ab,hA,?_⟩
  intro x hx
  rcases (p w).mp hw with rfl | rfl
  · rcases (hs x).mp hx with rfl | rfl <;> exact isub
  · rcases (ht x).mp hx with rfl | rfl
    · exact isub
    · exact jsub


private def decodeF : Form (Option (Fin 3)) :=
  Core.productEntry (some 0) (some 0) none ⊓
    Core.bex (some 1) (Core.eval (some (some 2)) (some none) none)

private theorem decodeReal (φ c q z : V) : Core.satisfies e decodeF
    (fun i => i.elim z ![φ,c,q]) ↔
    (∃ x, e x φ ∧ ∃ y, e y φ ∧ kuratowski e x y z) ∧
    ∃ w, e w c ∧ graphValue e q z w := by
  let _ := Core.interpret e
  have prod {α : Type} (a b t : α) (s : α → V) :
      Formula.Realize (Core.productEntry a b t) s ↔
        ∃ x, e x (s a) ∧ ∃ y, e y (s b) ∧ kuratowski e x y (s t) :=
    (graphFormulas e s a b t).2.2.2.1
  simp only [Core.satisfies,decodeF,Core.bex,Formula.realize_inf,existClause,prod,memReal,realEval]
  exact Iff.rfl

/-- Recover the entire relation by a single Separation in N on its
φ-level. The pairing graph can have irrelevant entries outside φ². -/
theorem recoverRelation (Z : modelsZF e) {N φ q r c X l : V}
    (frag : Fragment e (fun x => e x N) N l)
    (lim : ∀ x, e x φ → ∃ y, e y φ ∧ e x y)
    (level : Level e (fun x => e x N) φ X)
    (hq : e q N) (Q : Coding e q φ) (hc : e c N)
    (rel : CopyCut.RelationOn e φ φ r) (bin : Binary e q φ c (graphValue e r)) :
    e r N := by
  have tr := frag.1
  obtain ⟨hl,_,sep⟩ := frag.2.2.2
  let W : Set V := {x | e x N}
  have d : Down e W := fun x y h hy => tr y hy x h
  let : Nonempty W := ⟨⟨l,hl⟩⟩
  let a : W := ⟨φ,level.1⟩
  let b : W := ⟨c,hc⟩
  let p : W := ⟨q,hq⟩
  let u : W := ⟨X,level.2.1⟩
  obtain ⟨v,hv⟩ := (separationSemantics (sub e W) decodeF).mp (sep 3 decodeF) u ![a,b,p]
  have eq : r = v.val := by
    apply extSet Z
    intro z
    constructor
    · intro hz
      obtain ⟨i,hi,j,hj,k⟩ := rel z hz
      obtain ⟨w,⟨t,kt,pt⟩,_⟩ := Q.2.1 i j hi hj
      have teq := (pairExists e Z i j).unique kt k
      subst t
      have zN := (valueMem d (f := p) pt).1
      have wc := (bin i j w hi hj ⟨z,k,pt⟩).mpr ⟨z,hz,k⟩
      let m : W := ⟨z,zN⟩
      let n : W := ⟨w,tr c hc w wc⟩
      refine (hv m).mpr ⟨levelPair Z tr lim level hi hj zN k,?_⟩
      apply (decodeReal (e := sub e W) a b p m).mpr
      exact ⟨⟨⟨i,tr φ level.1 i hi⟩,hi,⟨j,tr φ level.1 j hj⟩,hj,pairDown d k⟩,
        n,wc,(valueIff d p m n).mpr pt⟩
    · intro hz
      let m : W := ⟨z,tr v.val v.property z hz⟩
      obtain ⟨⟨i,hi,j,hj,kt⟩,w,hw,pt⟩ :=
        (decodeReal (e := sub e W) a b p m).mp (((hv m).mp hz).2)
      have k := pairUp d kt
      obtain ⟨t,ht,k'⟩ := (bin i.val j.val w.val hi hj
        ⟨z,k,(valueIff d p m w).mp pt⟩).mp hw
      exact (show t = z from (pairExists e Z _ _).unique k' k) ▸ ht
  exact eq.symm ▸ v.property


/-- Inputs built entirely on the S side before the code is transferred. -/
structure HullCode (e : V → V → Prop) (S H φ : V) : Prop where
  presentation : ∃ a r p c, e a S ∧ graphOn e a φ ∧ isRange e a H ∧
    (∀ x y z, graphValue e a x z → graphValue e a y z → x = y) ∧
    e r S ∧ CopyCut.RelationOn e φ φ r ∧
    (∀ i j x y, graphValue e a i x → graphValue e a j y →
      (graphValue e r i j ↔ e x y)) ∧
    e p S ∧ Coding e p φ ∧ e c S ∧ setIncl e c φ ∧ Binary e p φ c (graphValue e r)

/-- Starting with the S-side presentation, transfer only the subset,
reconstruct its binary relation, and identify the actual hull collapse
by uniqueness in the ambient interpreting model. -/
theorem transferHull (Z : modelsZF e) (ho : leastInductive e o)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    {b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u H a h : V}
    (hist : History e I t D i P σ)
    (row : AtStep I t D i j P σ b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π)
    (copy : Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u)
    (code : HullCode e S H φ)
    (mem : Membership e H a) (iso : Core.Collapse.setIso e H a B h) :
    Transfer e S N H φ B ∧ e B N := by
  have target := hist.targets i β A C U J N f (.inr rfl) row.supplier row.current row.map
  have hφ := copy.images.2.2.1
  have φN := copy.legal.2.1
  have room := mapRoom (inst _ _ _ target.2.2.1) row.step.room hφ φN
  obtain ⟨m,r',p,c,ms,gm,ran,inj,rs,rel,coded,ps,hp,cs,subc,bin⟩ := code.presentation
  obtain ⟨q,qn,_,hq,_⟩ := copy.legal.2.2.2.2.2.2.2
  have cn := copy.subsets c cs subc
  have bin' := OrdinalCode.decode Z hp hq bin
  have lim := limitOfClosed Z ho target.2.1 target.1 φN copy.legal.2.2.2.2.2.2.1
  obtain ⟨T,level,_⟩ := copy.common
  have rn := recoverRelation Z copy.supplier lim level qn hq cn rel bin'
  obtain ⟨v,iso'⟩ := reindexCollapse Z mem iso gm ran inj coded
  obtain ⟨wf,ext⟩ := collapseTests Z iso'
  obtain ⟨bn,vn,uniq⟩ := codedDescent Z target.1 room rn iso'
  exact ⟨⟨room,m,r',p,q,c,v,ms,gm,ran,inj,rs,rel,coded,ps,hp,qn,hq,cs,subc,bin,
    cn,bin',rn,wf,ext,bn,vn,iso',uniq⟩,bn⟩


private def CalculationAt (e : V → V → Prop) (A : V → Prop) (r X : V) :=
  isOrdSet e r ∧ ∃ d H, Next e r d ∧ graphOn e H d ∧ graphValue e H r X ∧
    ∀ i U, graphValue e H i U → ∀ x, e x U ↔
      A x ∧ ∃ j W, e j i ∧ graphValue e H j W ∧ setIncl e x W

/-- Compare two internal hierarchy computations in the same class.
The first disagreement is searched for only below the smaller index. -/
private theorem compareCalculations (Z : modelsZF e) {A : V → Prop} {r s X Y : V}
    (h : CalculationAt e A r X) (k : CalculationAt e A s Y) (le : Le e r s) :
    setIncl e X Y ∧ (r = s → X = Y) := by
  obtain ⟨ord,d,H,nd,g,x,rule⟩ := h
  obtain ⟨os,b,K,nb,f,y,step⟩ := k
  have rs : setIncl e r s := by
    rcases le with lt | rfl
    · exact os.1 r lt
    · exact fun _ u => u
  let bad := fun i => ∃ U, graphValue e H i U ∧ ¬ graphValue e K i U
  obtain ⟨D,hD⟩ := cut Z r bad (k := 2)
    (Core.exist (Core.eval (some (some 0)) (some none) none ⊓
      (Core.eval (some (some 1)) (some none) none).not)) ![H,K] (by
        intro t
        let _ := Core.interpret e
        simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,Formula.realize_not]
        exact Iff.rfl)
  have same (i U : V) (hi : e i r) (hu : graphValue e H i U) : graphValue e K i U := by
    by_contra no
    obtain ⟨j,hj,minimal⟩ := ord.2.1 D (fun t ht => ((hD t).mp ht).1)
      ⟨i,(hD i).mpr ⟨hi,U,hu,no⟩⟩
    obtain ⟨jr,W,hw,ne⟩ := (hD j).mp hj
    have lower (l T : V) (lj : e l j) (ht : graphValue e H l T) : graphValue e K l T := by
      by_contra hn
      exact minimal l ((hD l).mpr ⟨ord.1 j jr l lj,T,ht,hn⟩) lj
    obtain ⟨B,hB,_⟩ := f.1.2 j ((nb j).mpr (.inl (rs j jr)))
    have eq : W = B := by
      apply extSet Z
      intro z
      rw [rule j W hw z,step j B hB z]
      apply and_congr_right'
      constructor
      · rintro ⟨l,T,lj,ht,subT⟩
        exact ⟨l,T,lj,lower l T lj ht,subT⟩
      · rintro ⟨l,T,lj,ht,subT⟩
        have lr := ord.1 j jr l lj
        obtain ⟨F,hF,_⟩ := g.1.2 l ((nd l).mpr (.inl lr))
        have eq := (f.1.2 l ((nb l).mpr (.inl (rs l lr)))).unique ht (lower l F lj hF)
        subst T
        exact ⟨l,F,lj,hF,subT⟩
    exact ne (eq.symm ▸ hB)
  have subXY : setIncl e X Y := by
    intro z hz
    obtain ⟨az,l,T,lr,ht,st⟩ := (rule r X x z).mp hz
    exact (step s Y y z).mpr ⟨az,l,T,rs l lr,same l T lr ht,st⟩
  refine ⟨subXY,?_⟩
  rintro rfl
  apply extSet Z
  intro z
  refine ⟨subXY z,?_⟩
  intro hz
  obtain ⟨az,l,T,lr,ht,st⟩ := (step r Y y z).mp hz
  obtain ⟨F,hF,_⟩ := g.1.2 l ((nd l).mpr (.inl lr))
  have eq := (f.1.2 l ((nb l).mpr (.inl lr))).unique ht (same l F lr hF)
  subst T
  exact (rule r X x z).mpr ⟨az,l,F,lr,hF,st⟩

omit [Nonempty V] in
private theorem calculationAt {A : V → Prop} {r X : V} (h : Level e A r X) :
    CalculationAt e A r X := by
  obtain ⟨_,_,ord,d,H,_,_,rest⟩ := h
  exact ⟨ord,d,H,rest⟩

theorem compareLevels (Z : modelsZF e) {A : V → Prop} {r s X Y : V}
    (h : Level e A r X) (k : Level e A s Y) (le : Le e r s) :
    setIncl e X Y ∧ (r = s → X = Y) :=
  compareCalculations Z (calculationAt h) (calculationAt k) le

theorem agreeLevels (Z : modelsZF e) {N B r X Y : V}
    (h : Level e (fun x => e x N) r X) (k : Level e (fun x => e x B) r Y)
    (subB : setIncl e B N) (contains : setIncl e X B) : X = Y := by
  apply (compareCalculations Z _ (calculationAt k) (.inr rfl) (X := X)).2 rfl
  obtain ⟨ord,d,H,n,g,v,rule⟩ := calculationAt h
  refine ⟨ord,d,H,n,g,v,?_⟩
  intro i U w x
  rw [rule i U w x]
  constructor
  · rintro ⟨xn,j,W,ji,hw,sx⟩
    have jr : e j r := by
      rcases (n i).mp ((g.1.1 i).mpr ⟨U,w⟩) with lt | eq
      · exact ord.1 i lt j ji
      · exact eq ▸ ji
    exact ⟨contains x ((rule r X v x).mpr ⟨xn,j,W,jr,hw,sx⟩),j,W,ji,hw,sx⟩
  · exact fun h => ⟨subB x h.1,h.2⟩

omit [Nonempty V] in
theorem preservesMem {A N f x y z w : V} (elem : Instances e A N f)
    (into : Into e f A N) (hx : graphValue e f x z) (hy : graphValue e f y w)
    (xy : e x y) : e z w := by
  let a : {t // e t A} := ⟨x,(into.1.1.1 x).mpr ⟨z,hx⟩⟩
  let b : {t // e t A} := ⟨y,(into.1.1.1 y).mpr ⟨w,hy⟩⟩
  let c : {t // e t N} := ⟨z,into.2 x z hx⟩
  let d : {t // e t N} := ⟨w,into.2 y w hy⟩
  exact (elem 2 (Core.mem 0 1) ![a,b] ![c,d] (by
    intro i
    fin_cases i
    · exact hx
    · exact hy)).mp xy


private theorem rowModel (Z : modelsZF e) {o D i β A C U J γ B F W K : V}
    (g : graphOn e D o) (r : Row e D i β A C U J) (t : Row e D i γ B F W K) :
    A = B := by
  obtain ⟨x,y,z,w,h,p,q,_⟩ := r
  obtain ⟨x',y',z',w',h',p',q',_⟩ := t
  have eq := (g.1.2 i ((g.1.1 i).mpr ⟨_,h⟩)).unique h h'
  have yy := ((pairEquality e Z _ _ _ _ _ _ p p').mp eq).2
  exact ((pairEquality e Z _ _ _ _ _ _ q q').mp yy).1

private theorem activeStrength (Z : modelsZF e) {o t i b k r g a l s h : V}
    (G : graphOn e t o) (p : Active e t i b k r g) (q : Active e t i a l s h) :
    r = s := by
  obtain ⟨x,y,z,u,v,w,c⟩ := p
  obtain ⟨x',y',z',u',v',w',c'⟩ := q
  have eq := (G.1.2 i ((G.1.1 i).mpr ⟨_,u⟩)).unique u u'
  have yy := ((pairEquality e Z _ _ _ _ _ _ v v').mp eq).2
  have zz := ((pairEquality e Z _ _ _ _ _ _ w w').mp yy).2
  exact ((pairEquality e Z _ _ _ _ _ _ c c').mp zz).1

/-- Propagate agreement at the current cut to all earlier rows. -/
theorem propagate (Z : modelsZF e) (data : Data e I t D)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    {b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π φ T : V}
    (hi : e i o) (hj : Next e i j) (hist : History e I t D i P σ)
    (row : AtStep I t D i j P σ b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π)
    (target : Target e I Q B s) (image : graphValue e f r φ) (nextImage : graphValue e s r φ)
    (common : ∃ L, Common e N B φ L)
    (lower : ∀ ψ L, e ψ φ → Level e (fun x => e x N) ψ L → Level e (fun x => e x B) ψ L)
    (lvl : Level e (fun x => e x A) r T) (agree : Agree e f s T) :
    Last e I t D j P σ B s := by
  have emb := (hist.targets i β A C U J N f (.inr rfl) row.supplier row.current row.map).2.2.1
  constructor
  · intro d' Q' G' X' M' ch
    rw [rowModel Z data.graph ch row.child]
    exact target
  intro h a l t' w β' A₀ C₀ U₀ J₀ N₀ f₀ ψ hj' act R n m v
  rcases (hj h).mp hj' with lt | eq
  · obtain ⟨v',⟨L,hL,hN⟩,T₀,hT,ag⟩ := hist.coherence h i a l t' w β' A₀ C₀ U₀ J₀
      N₀ N f₀ f ψ lt (.inr rfl) act R n row.current m row.map v
    obtain ⟨tr,ta,T',level₀,level⟩ :=
      data.earlier h i a l t' w b k r g β' A₀ C₀ U₀ J₀ β A C U J hi lt act row.active R row.supplier
    have eq := (compareLevels Z hT level₀ (.inr rfl)).2 rfl
    subst T'
    have subT := (compareLevels Z level lvl (.inl tr)).1
    have ltφ := preservesMem (inst A N f emb) emb.1 v' image tr
    have right := lower ψ L ltφ hN
    obtain ⟨hn,_,ord,d₀,H,_,_,nd,gH,hr,rule⟩ := lvl
    -- Ordinals below r lie in the level, so agreement also covers t'.
    have tm : e t' T := by
      -- Use the ordinal-stage argument on this same hierarchy graph.
      obtain ⟨W,hW,_⟩ := gH.1.2 t' ((nd t').mpr (.inl tr))
      exact (rule r T hr t').mpr ⟨ta,t',W,tr,hW,
        ordinalStage Z ord row.step.supplier.1 hn nd gH rule t' W tr hW⟩
    exact ⟨(agree t' tm ψ).mp v',⟨L,hL,right⟩,T₀,hT,
      fun x hx y => (ag x hx y).trans (agree x (subT x hx) y)⟩
  · subst h
    have eq := activeStrength Z data.tree act row.active
    subst t'
    have eq := rowModel Z data.graph R row.supplier
    subst A₀
    obtain ⟨j',nj,pG,sG⟩ := hist.tables
    have ij := (nj i).mpr (.inr rfl)
    have en := (pG.1.2 i ij).unique n row.current
    have ef := (sG.1.2 i ij).unique m row.map
    subst N₀
    subst f₀
    have eq := (emb.1.1.1.2 r ((emb.1.1.1.1 r).mpr ⟨_,image⟩)).unique v image
    subst ψ
    exact ⟨nextImage,common,T,lvl,agree⟩


namespace Hierarchy
open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
local notation "s5" x:max => some (some (some (some (some x))))

def Computes (e : V → V → Prop) (r X : V) :=
  ∃ d H, Next e r d ∧ graphOn e H d ∧ graphValue e H r X ∧
    ∀ i U, graphValue e H i U → ∀ x, e x U ↔
      ∃ j W, e j i ∧ graphValue e H j W ∧ setIncl e x W

def ruleF {α : Type} (H : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (s2 H) v1 v0).imp
    (Core.univ ((Core.mem v0 v1).iff
      (Core.exist (Core.exist (Core.mem v1 (some v3) ⊓
        (Core.eval (s5 H) v1 v0 ⊓ Core.subset v2 v0))))))))

def formula {α : Type} (r X : α) : Form α :=
  Core.exist (Core.exist (Core.successor (s2 r) v1 ⊓ (Core.functionGraph v0 v1 ⊓
    (Core.eval v0 (s2 r) (s2 X) ⊓ ruleF v0))))

theorem meaning {α : Type} (r X : α) (v : α → V) :
    Core.truth e (formula r X) v ↔ Computes e (v r) (v X) := by
  let _ := Core.interpret e
  simp only [Core.truth,formula,ruleF,Core.successor,Core.subset,Core.ball,univClause,
    existClause,Formula.realize_imp,Formula.realize_iff,Formula.realize_inf,
    Formula.realize_sup,memReal,eqReal,realGraph,realEval,Option.elim]
  exact Iff.rfl

omit [Nonempty V] in
theorem absolute {S : Set V} (down : Down e S) (r X : S) (ord : isOrdSet e r.val) :
    Computes (sub e S) r X ↔ Level e (fun x => x ∈ S) r.val X.val := by
  constructor
  · rintro ⟨d,H,nd,g,h,rule⟩
    refine ⟨r.property,X.property,ord,d.val,H.val,d.property,H.property,nextUp down nd,
      (graphIff down H d).mp g,(valueIff down H r X).mp h,?_⟩
    intro i U hu x
    obtain ⟨hi,hU⟩ := valueMem down (f := H) hu
    let a : S := ⟨i,hi⟩
    let b : S := ⟨U,hU⟩
    have test := rule a b ((valueIff down H a b).mpr hu)
    constructor
    · intro hx
      have xs := down x U hx hU
      obtain ⟨j,W,ji,hw,sw⟩ := (test ⟨x,xs⟩).mp hx
      exact ⟨xs,j.val,W.val,ji,(valueIff down H j W).mp hw,
        fun z hz => sw ⟨z,down _ _ hz xs⟩ hz⟩
    · rintro ⟨xs,j,W,ji,hw,sw⟩
      obtain ⟨js,ws⟩ := valueMem down (f := H) hw
      exact (test ⟨x,xs⟩).mpr ⟨⟨j,js⟩,⟨W,ws⟩,ji,(valueIff down H _ _).mpr hw,
        fun z hz => sw z.val hz⟩
  · rintro ⟨_,_,_,d,H,hd,hH,nd,g,h,rule⟩
    let D : S := ⟨d,hd⟩
    let G : S := ⟨H,hH⟩
    refine ⟨D,G,fun x => (nd x.val).trans (or_congr Iff.rfl Subtype.val_inj),
      (graphIff down G D).mpr g,(valueIff down G r X).mpr h,?_⟩
    intro i U hu x
    have test := rule i.val U.val ((valueIff down G i U).mp hu) x.val
    constructor
    · intro hx
      obtain ⟨_,j,W,ji,hw,sw⟩ := test.mp hx
      obtain ⟨js,ws⟩ := valueMem down (f := G) hw
      exact ⟨⟨j,js⟩,⟨W,ws⟩,ji,(valueIff down G _ _).mpr hw,fun z hz => sw z.val hz⟩
    · rintro ⟨j,W,ji,hw,sw⟩
      exact test.mpr ⟨x.property,j.val,W.val,ji,(valueIff down G j W).mp hw,
        fun z hz => sw ⟨z,down _ _ hz x.property⟩ hz⟩

omit [Nonempty V] in
theorem mapLevel {A N r φ f X Y : V} (ta : Core.transSet e A) (tn : Core.transSet e N)
    (elem : Instances e A N f) (into : Into e f A N)
    (h : Level e (fun x => e x A) r X) (ord : isOrdSet e φ)
    (hr : graphValue e f r φ) (hx : graphValue e f X Y) :
    Level e (fun x => e x N) φ Y := by
  let S : Set V := {x | e x A}
  let T : Set V := {x | e x N}
  let a : S := ⟨r,h.1⟩
  let b : S := ⟨X,h.2.1⟩
  let c : T := ⟨φ,into.2 r φ hr⟩
  let d : T := ⟨Y,into.2 X Y hx⟩
  let _ : Nonempty S := ⟨a⟩
  let _ : Nonempty T := ⟨c⟩
  have ds : Down e S := fun x y xy hy => ta _ hy _ xy
  have dt : Down e T := fun x y xy hy => tn _ hy _ xy
  have agree := elem 2 (formula 0 1) ![a,b] ![c,d] (by
    intro i
    fin_cases i
    · exact hr
    · exact hx)
  exact (absolute dt c d ord).mp ((meaning 0 1 ![c,d]).mp
    (agree.mp ((meaning 0 1 ![a,b]).mpr ((absolute ds a b h.2.2.1).mpr h))))

end Hierarchy

open private nextOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def Restricts (e : V → V → Prop) (B : V) :=
  ∀ H d, e H B → e d B → ∃ K, e K B ∧ isRestriction e H d K

private def restrictF : Form (Option (Fin 2)) :=
  Core.restrictedEntry (some 0) (some 1) none

omit [Nonempty V] in
private theorem restrictReal {W : Set V} [Nonempty W] (H d z : W) :
    Core.satisfies (sub e W) restrictF (fun i => i.elim z ![H,d]) ↔
      e z.val H.val ∧ ∃ x : W, e x.val d.val ∧
        ∃ y : W, kuratowski (sub e W) x y z :=
  (graphFormulas (sub e W) (fun i : Option (Fin 2) => i.elim z ![H,d])
    (some 0) (some 1) none).2.2.2.2.2.2.2.1

omit [Nonempty V] in
theorem restrictsTarget {Q k s : V} (frag : Fragment e (fun x => e x Q) Q k)
    (tr : Core.transSet e B) (elem : Instances e Q B s) : Restricts e B := by
  intro H d hH hd
  obtain ⟨hk,_,sep⟩ := frag.2.2.2
  let W : Set V := {x | e x B}
  let _ : Nonempty W := ⟨⟨H,hH⟩⟩
  have down : Down e W := fun x y xy hy => tr _ hy _ xy
  let G : W := ⟨H,hH⟩
  let a : W := ⟨d,hd⟩
  have agree := elem 0 (Formula.relabel (fun i => Empty.elim i) (Core.separation restrictF))
    Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  have bridge {U : Type u} (R : U → U → Prop) [Nonempty U] :
      Core.truth R (Formula.relabel (fun i => Empty.elim i) (Core.separation restrictF))
        (Fin.elim0 : Fin 0 → U) ↔ Core.satisfies R (Core.separation restrictF) default := by
    let _ := Core.interpret R
    unfold Core.truth Core.satisfies
    rw [Formula.realize_relabel]
    have eq : (Fin.elim0 : Fin 0 → U) ∘ (fun i : Empty => Empty.elim i) = default :=
      funext fun i => Empty.elim i
    rw [eq]
  let _ : Nonempty {x // e x Q} := ⟨⟨k,hk⟩⟩
  have h := (bridge (sub e W)).mp (agree.mp ((bridge _).mpr (sep 2 restrictF)))
  obtain ⟨K,hK⟩ := (separationSemantics (sub e W) restrictF).mp h G ![G,a]
  refine ⟨K.val,K.property,?_⟩
  intro z
  constructor
  · intro hz
    let t : W := ⟨z,down _ _ hz K.property⟩
    obtain ⟨h',x,hx,y,p⟩ := (restrictReal (e := e) G a t).mp (((hK t).mp hz).2)
    exact ⟨h',x.val,hx,y.val,pairUp down p⟩
  · rintro ⟨hz,x,hx,y,p⟩
    have zw := down _ _ hz hH
    obtain ⟨xw,yw⟩ := components down zw p
    let t : W := ⟨z,zw⟩
    exact (hK t).mpr ⟨hz,(restrictReal (e := e) G a t).mpr
      ⟨hz,⟨x,xw⟩,hx,⟨y,yw⟩,pairDown down p⟩⟩

theorem commonBelow (Z : modelsZF e) {N φ X : V}
    (tr : Core.transSet e B) (subB : setIncl e B N) (res : Restricts e B)
    (common : Common e N B φ X) :
    ∀ ψ L, e ψ φ → Level e (fun x => e x N) ψ L → Level e (fun x => e x B) ψ L := by
  intro ψ L lt h
  have subL := (compareLevels Z h common.1 (.inl lt)).1
  have contains : setIncl e L B := fun z hz => tr _ common.2.2.1 z (subL z hz)
  obtain ⟨_,_,ord,d,_,_,_,nd,_⟩ := id h
  obtain ⟨φB,_,oφ,b,H,_,hH,nb,g,_,rule⟩ := common.2
  have dφ : setIncl e d φ := by
    intro z hz
    rcases (nd z).mp hz with h | rfl
    · exact oφ.1 ψ lt z h
    · exact lt
  have od : isOrdSet e d := nextOrd Z ord nd
  have dB : e d B := by
    rcases (ordinalComparison e Z d φ od oφ).2.2.2.1.mp dφ with u | rfl
    · exact tr _ φB _ u
    · exact φB
  obtain ⟨K,hK,resK⟩ := res H d hH dB
  have k := restrOn Z g (fun i hi => (nb i).mpr (.inl (dφ i hi))) resK
  have ψd := (nd ψ).mpr (.inr rfl)
  obtain ⟨Y,hy,_⟩ := k.1.2 ψ ψd
  have down : Down e {x | e x B} := fun x y xy h => tr _ h _ xy
  have yB := (valueMem down (f := ⟨K,hK⟩) hy).2
  have lev : Level e (fun x => e x B) ψ Y := by
    refine ⟨tr _ φB _ lt,yB,ord,d,K,dB,hK,nd,k,hy,?_⟩
    intro i U hu x
    have subK : incl e K H := fun z hz => ((resK z).mp hz).1
    rw [rule i U (valSub subK hu) x]
    apply and_congr_right'
    constructor
    · rintro ⟨j,W,ji,⟨z,hz,p⟩,sx⟩
      have jd := od.1 i ((k.1.1 i).mpr ⟨U,hu⟩) j ji
      exact ⟨j,W,ji,⟨z,(resK z).mpr ⟨hz,j,jd,W,p⟩,p⟩,sx⟩
    · rintro ⟨j,W,ji,hW,sx⟩
      exact ⟨j,W,ji,valSub subK hW,sx⟩
  have eq := agreeLevels Z (by assumption : Level e (fun x => e x N) ψ L) lev subB contains
  exact eq.symm ▸ lev


theorem rowFragment (Z : modelsZF e) (ho : leastInductive e o) (data : Data e I t D)
    {d Q G X M : V} (hj : e j o) (row : Row e D j d Q G X M) :
    ∃ l, Fragment e (fun x => e x Q) Q l := by
  obtain ⟨b,l,r,g,β,A,C,U,J,act,le,cur,_⟩ := data.rows j hj
  have eq := rowModel Z data.graph cur row
  subst A
  obtain ⟨n,hn,next⟩ := ho.1.2 j hj
  have bo := (omegaOrder e Z o ho).1 n hn b ((next b).mpr le)
  obtain ⟨_,_,_,_,γ,P,F,W,K,_,_,par,_⟩ := data.rows b bo
  obtain ⟨_,_,_,_,δ,B,Y,Z',L,_,_,ch,_⟩ := data.rows n hn
  exact ⟨l,(data.steps j n b l r g β Q C U J γ P F W K δ B Y Z' L hj next act cur par ch).supplier⟩

theorem lastOfShrink (Z : modelsZF e) (ho : leastInductive e o) (data : Data e I t D)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    {p : Programs}
    {b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u : V}
    (hi : e i o) (hj : Next e i j) (hist : History e I t D i P σ)
    (row : AtStep I t D i j P σ b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π)
    (copy : Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u)
    (shrink : Shrink e I p N S φ Q R u B s) :
    Last e I t D j P σ B s := by
  have tar := hist.targets i β A C U J N f (.inr rfl) row.supplier row.current row.map
  have emb := tar.2.2.1
  have emb' := shrink.target.2.2.1
  have tb := shrink.target.1
  have subB : setIncl e B N := tar.1 _ shrink.descent
  have image := copy.images.2.2.1
  obtain ⟨⟨T,⟨ta,tq⟩,ag⟩,ur⟩ := copy.agreement
  obtain ⟨H,Y₀,h,a,b',m,_,_,_,lev,_,_,_,_,_,_,_,_,_,iso,_,fix,fixφ,_,_,push,_⟩ := shrink.hull
  obtain ⟨D₀,levN,levS⟩ := copy.common
  have eq := (compareLevels Z lev levS (.inr rfl)).2 rfl
  subst Y₀
  have contains : setIncl e D₀ B := fun x hx => (iso.2.2.2.2.1 x).mpr ⟨x,fix x hx⟩
  obtain ⟨z,hz,sz⟩ := push r φ ur
  have eq := (iso.1.1.2 φ ((iso.1.1.1 φ).mpr ⟨_,hz⟩)).unique hz fixφ
  subst z
  obtain ⟨l',frag⟩ := rowFragment Z ho data (closeNext Z ho.1 hi hj) row.child
  have es := inst _ _ _ emb'
  have ef := inst _ _ _ emb
  obtain ⟨D₁,hD₁,_⟩ := emb'.1.1.1.2 T tq.2.1
  have levB := Hierarchy.mapLevel frag.1 tb es emb'.1 tq levN.2.2.1 sz hD₁
  have eq := agreeLevels Z levN levB subB contains
  subst D₁
  have common : Common e N B φ D₀ := ⟨levN,levB⟩
  have lower := commonBelow Z tb subB (restrictsTarget frag tb es) common
  apply propagate Z data inst hi hj hist row shrink.target image sz ⟨D₀,common⟩ lower ta
  obtain ⟨D₂,hD₂,_⟩ := emb.1.1.1.2 T ta.2.1
  have lvl := Hierarchy.mapLevel row.step.supplier.1 tar.1 ef emb.1 ta levN.2.2.1 image hD₂
  have eq := (compareLevels Z lvl levN (.inr rfl)).2 rfl
  subst D₂
  intro x hx y
  obtain ⟨w,hw,_⟩ := emb.1.1.1.2 x (row.step.supplier.1 T ta.2.1 x hx)
  have wx := preservesMem ef emb.1 hw hD₂ hx
  obtain ⟨v,mv,sv⟩ := push x w ((ag x hx w).mp hw)
  have eq := (iso.1.1.2 w ((iso.1.1.1 w).mpr ⟨_,mv⟩)).unique mv (fix w wx)
  subst v
  constructor
  · intro h
    rwa [(emb.1.1.1.2 x ((emb.1.1.1.1 x).mpr ⟨_,hw⟩)).unique h hw]
  · intro h
    rwa [(emb'.1.1.1.2 x ((emb'.1.1.1.1 x).mpr ⟨_,sv⟩)).unique h sv]


namespace HistoryFormula
open Codes.Grid
variable {α : Type} {p : Programs}

private theorem graphReal (v : α → V) (g d : α) :
    Core.satisfies e (Core.functionGraph g d) v ↔ graphOn e (v g) (v d) :=
  (graphFormulas e v g d g).2.2.1

private theorem ordinalReal (v : α → V) (a : α) :
    Core.satisfies e (Core.ordinal a) v ↔ isOrdSet e (v a) :=
  (ordinalRealize e v a).2.1

private theorem successorReal (v : α → V) (a b : α) :
    Core.satisfies e (Core.successor a b) v ↔ Next e (v a) (v b) := by
  simp only [Core.successor,sat_all,sat_iff,memClause,sat_or,sat_eq,Option.elim]
  exact Iff.rfl

private theorem seqReal (v : α → V) (a d f : α) :
    Core.satisfies e (seqForm a d f) v ↔ Into e (v f) (v d) (v a) :=
  seqSpec v a d f

def testF (p : Programs) (w z R S a b : α) : Form α :=
  Core.ball w ((acceptForm p false (some w) (some z) (some z) none).imp
    ((holds (some R) none (some a) (some z)).iff (holds (some S) none (some b) (some z))))

theorem testReal (W : Weak I p) (v : α → V) (w z R S a b : α)
    (hw : v w = o) (hz : v z = I.ops.zero.val) :
    Core.satisfies e (testF p w z R S a b) v ↔
    ∀ c, I.accepts false I.ops.zero c →
      (Holds e (v R) c.val (v a) I.ops.zero.val ↔ Holds e (v S) c.val (v b) I.ops.zero.val) := by
  simp only [testF,Core.ball,sat_all,sat_imp,sat_iff,satHolds,memClause,Option.elim,hw,hz]
  rw [subAll (E := e) (o := o)]
  exact forall_congr' fun c => imp_congr
    (accepts_clause W.rep false _ _ _ _ _ I.ops.zero c hw hz hz rfl) Iff.rfl

local notation "up1" x:max => some (x)
local notation "up2" x:max => some (some (x))
local notation "up3" x:max => some (some (some (x)))
local notation "up4" x:max => some (some (some (some (x))))
local notation "up5" x:max => some (some (some (some (some (x)))))
local notation "up6" x:max => some (some (some (some (some (some (x))))))
local notation "up7" x:max => some (some (some (some (some (some (some (x)))))))
local notation "up8" x:max => some (some (some (some (some (some (some (some (x))))))))
local notation "up9" x:max => some (some (some (some (some (some (some (some (some (x)))))))))
local notation "up10" x:max => some (some (some (some (some (some (some (some (some (some (x))))))))))
local notation "up11" x:max => some (some (some (some (some (some (some (some (some (some (some (x)))))))))))
local notation "up12" x:max => some (some (some (some (some (some (some (some (some (some (some (some (x))))))))))))
local notation "up13" x:max => some (some (some (some (some (some (some (some (some (some (some (some (some (x)))))))))))))
local notation "up14" x:max => some (some (some (some (some (some (some (some (some (some (some (some (some (some (x))))))))))))))
local notation "up15" x:max => some (some (some (some (some (some (some (some (some (some (some (some (some (some (some (x)))))))))))))))
local notation "up16" x:max => some (some (some (some (some (some (some (some (some (some (some (some (some (some (some (some (x))))))))))))))))

def memberF (A a : α) : Form α :=
  ((structureForm false A a A) ⊓
    (Core.univ (Core.univ (
    ((Core.eval (up2 a) (up1 none) none).iff ((Core.mem (up1 none) (up2 A)) ⊓
    ((Core.mem none (up2 A)) ⊓
    (Core.mem (up1 none) none))))))))

theorem memberReal (v : α → V) (A a : α) :
    Core.satisfies e (memberF A a) v ↔
    Membership e (v A) (v a) := by
  simp only [memberF,sat_inf,sat_all,structSpec,sat_eval,memClause,sat_iff,Option.elim]
  exact Iff.rfl

def embedF (p : Programs) (w z A B f : α) : Form α :=
  ((seqForm B A f) ⊓
    (Core.exist (Core.exist (Core.exist (Core.exist (
    ((memberF (up4 A) (up3 none)) ⊓
    ((memberF (up4 B) (up2 none)) ⊓
    ((fullForm p false (up4 w) (up4 z) (up4 A) (up3 none) (up4 A) (up1 none)) ⊓
    ((fullForm p false (up4 w) (up4 z) (up4 B) (up2 none) (up4 B) none) ⊓
    (Core.univ (
    ((seqForm (up5 A) (up5 w) none).imp
    (Core.exist (
    ((seqForm (up6 B) (up6 w) none) ⊓
    ((Core.univ (Core.univ (Core.univ (
    ((Core.eval (up4 none) (up2 none) (up1 none)).imp
    ((Core.eval (up9 f) (up1 none) none).imp
    (Core.eval (up3 none) (up2 none) none))))))) ⊓
    (testF p (up6 w) (up6 z) (up3 none) (up2 none) (up1 none) none))))))))))))))))))

theorem embedReal (W : Weak I p) (v : α → V) (w z A B f : α) (hw : v w = o) (hz : v z = I.ops.zero.val) :
    Core.satisfies e (embedF p w z A B f) v ↔
    Embedding e I (v A) (v B) (v f) := by
  simp (disch := first | exact hw | exact hz | rfl) only [embedF,sat_ex,sat_inf,sat_all,sat_imp,seqReal,memberReal,fullReal W,testReal W,sat_eval,hw,Option.elim]
  exact Iff.rfl

def targetF (p : Programs) (w z A B f : α) : Form α :=
  ((Core.membershipTransitive B) ⊓
    ((Core.univ (
    ((seqForm (up1 B) (up1 w) none).imp
    (Core.mem none (up1 B))))) ⊓
    ((embedF p w z A B f) ⊓
    ((Core.mem f B) ⊓
    (Core.exist (
    ((Core.mem none (up1 B)) ⊓
    ((seqForm (up1 f) (up1 w) none) ⊓
    (Core.univ (
    ((Core.mem none (up2 f)).imp
    (Core.exist (
    (Core.eval (up2 none) none (up1 none)))))))))))))))

theorem targetReal (W : Weak I p) (v : α → V) (w z A B f : α) (hw : v w = o) (hz : v z = I.ops.zero.val) :
    Core.satisfies e (targetF p w z A B f) v ↔
    Target e I (v A) (v B) (v f) := by
  simp (disch := first | exact hw | exact hz | rfl) only [targetF,sat_ex,sat_inf,sat_all,sat_imp,Core.membershipTransitive,Core.subset,Core.ball,memClause,sat_eval,seqReal,embedReal W,hw,Option.elim]
  exact Iff.rfl

def activeF (t i b k r g : α) : Form α :=
  (Core.exist (Core.exist (Core.exist (
    ((Core.eval (up3 t) (up3 i) (up2 none)) ⊓
    ((Core.pair (up3 b) (up1 none) (up2 none)) ⊓
    ((Core.pair (up3 k) none (up1 none)) ⊓
    (Core.pair (up3 r) (up3 g) none))))))))

theorem activeReal (v : α → V) (t i b k r g : α) :
    Core.satisfies e (activeF t i b k r g) v ↔
    Active e (v t) (v i) (v b) (v k) (v r) (v g) := by
  simp only [activeF,sat_ex,sat_inf,sat_eval,sat_pair,Option.elim]
  exact Iff.rfl

def rowF (D i β A C U J : α) : Form α :=
  (Core.exist (Core.exist (Core.exist (Core.exist (
    ((Core.eval (up4 D) (up4 i) (up3 none)) ⊓
    ((Core.pair (up4 β) (up2 none) (up3 none)) ⊓
    ((Core.pair (up4 A) (up1 none) (up2 none)) ⊓
    ((Core.pair (up4 C) none (up1 none)) ⊓
    (Core.pair (up4 U) (up4 J) none))))))))))

theorem rowReal (v : α → V) (D i β A C U J : α) :
    Core.satisfies e (rowF D i β A C U J) v ↔
    Row e (v D) (v i) (v β) (v A) (v C) (v U) (v J) := by
  simp only [rowF,sat_ex,sat_inf,sat_eval,sat_pair,Option.elim]
  exact Iff.rfl

def levelF (A r X : α) : Form α :=
  ((Core.mem r A) ⊓
    ((Core.mem X A) ⊓
    ((Core.ordinal r) ⊓
    (Core.exist (Core.exist (
    ((Core.mem (up1 none) (up2 A)) ⊓
    ((Core.mem none (up2 A)) ⊓
    ((Core.successor (up2 r) (up1 none)) ⊓
    ((Core.functionGraph none (up1 none)) ⊓
    ((Core.eval none (up2 r) (up2 X)) ⊓
    (Core.univ (Core.univ (
    ((Core.eval (up2 none) (up1 none) none).imp
    (Core.univ (
    ((Core.mem none (up1 none)).iff ((Core.mem none (up5 A)) ⊓
    (Core.exist (Core.exist (
    ((Core.mem (up1 none) (up4 none)) ⊓
    ((Core.eval (up5 none) (up1 none) none) ⊓
    (Core.subset (up2 none) none)))))))))))))))))))))))))

theorem levelReal (v : α → V) (A r X : α) :
    Core.satisfies e (levelF A r X) v ↔
    Level e (fun x => e x (v A)) (v r) (v X) := by
  simp only [levelF,sat_ex,sat_inf,sat_all,sat_imp,memClause,sat_iff,sat_eval,Core.subset,Core.ball,ordinalReal,graphReal,successorReal,Option.elim]
  exact Iff.rfl

def tablesF (i P σ : α) : Form α :=
  (Core.exist (
    ((Core.successor (up1 i) none) ⊓
    ((Core.functionGraph (up1 P) none) ⊓
    (Core.functionGraph (up1 σ) none)))))

theorem tablesReal (v : α → V) (i P σ : α) :
    Core.satisfies e (tablesF i P σ) v ↔
    ∃ j, Next e (v i) j ∧ graphOn e (v P) j ∧ graphOn e (v σ) j := by
  simp only [tablesF,sat_ex,sat_inf,successorReal,graphReal,Option.elim]

def leF (x y : α) : Form α := Core.mem x y ⊔ Core.eq x y
theorem leReal (v : α → V) (x y : α) :
    Core.satisfies e (leF x y) v ↔ Le e (v x) (v y) := by
  simp only [leF,sat_or,memClause,sat_eq]
  exact Iff.rfl


def targetsF (p : Programs) (w z D i P σ : α) : Form α :=
  (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (
    ((leF (up7 none) (up8 i)).imp
    ((rowF (up8 D) (up7 none) (up6 none) (up5 none) (up4 none) (up3 none) (up2 none)).imp
    ((Core.eval (up8 P) (up7 none) (up1 none)).imp
    ((Core.eval (up8 σ) (up7 none) none).imp
    (targetF p (up8 w) (up8 z) (up5 none) (up1 none) none))))))))))))))

theorem targetsReal (W : Weak I p) (v : α → V) (w z D i P σ : α) (hw : v w = o) (hz : v z = I.ops.zero.val) :
    Core.satisfies e (targetsF p w z D i P σ) v ↔
    ∀ l β A C U J N f, Le e l (v i) → Row e (v D) l β A C U J →
      graphValue e (v P) l N → graphValue e (v σ) l f → Target e I A N f := by
  simp (disch := first | exact hw | exact hz | rfl) only [targetsF,sat_all,sat_imp,leReal,rowReal,sat_eval,targetReal W,Option.elim]

def agreesF (f s X : α) : Form α :=
  (Core.univ (
    ((Core.mem none (up1 X)).imp
    (Core.univ (
    ((Core.eval (up2 f) (up1 none) none).iff (Core.eval (up2 s) (up1 none) none)))))))

theorem agreesReal (v : α → V) (f s X : α) :
    Core.satisfies e (agreesF f s X) v ↔
    Agree e (v f) (v s) (v X) := by
  simp only [agreesF,sat_all,sat_imp,memClause,sat_iff,sat_eval,Option.elim]
  exact Iff.rfl

def coherenceF (t D i P σ : α) : Form α :=
  (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (Core.univ (
    ((Core.mem (up15 none) (up14 none)).imp
    ((leF (up14 none) (up16 i)).imp
    ((activeF (up16 t) (up15 none) (up13 none) (up12 none) (up11 none) (up10 none)).imp
    ((rowF (up16 D) (up15 none) (up9 none) (up8 none) (up7 none) (up6 none) (up5 none)).imp
    ((Core.eval (up16 P) (up15 none) (up4 none)).imp
    ((Core.eval (up16 P) (up14 none) (up3 none)).imp
    ((Core.eval (up16 σ) (up15 none) (up2 none)).imp
    ((Core.eval (up16 σ) (up14 none) (up1 none)).imp
    ((Core.eval (up2 none) (up11 none) none).imp
    ((Core.eval (up1 none) (up11 none) none) ⊓
    ((Core.exist (
    ((levelF (up5 none) (up1 none) none) ⊓
    (levelF (up4 none) (up1 none) none)))) ⊓
    (Core.exist (
    ((levelF (up9 none) (up12 none) none) ⊓
    (agreesF (up3 none) (up2 none) none))))))))))))))))))))))))))))))))

theorem coherenceReal (v : α → V) (t D i P σ : α) :
    Core.satisfies e (coherenceF t D i P σ) v ↔
    ∀ h l b k r g β A C U J N B f s φ,
      e h l → Le e l (v i) → Active e (v t) h b k r g → Row e (v D) h β A C U J →
      graphValue e (v P) h N → graphValue e (v P) l B → graphValue e (v σ) h f →
      graphValue e (v σ) l s → graphValue e f r φ →
      graphValue e s r φ ∧ (∃ X, Common e N B φ X) ∧
        ∃ X, Level e (fun x => e x A) r X ∧ Agree e f s X := by
  simp only [coherenceF,sat_ex,sat_inf,sat_all,sat_imp,memClause,leReal,activeReal,rowReal,sat_eval,levelReal,agreesReal,Option.elim]
  exact Iff.rfl

def historyF (p : Programs) (w z t D i P σ : α) : Form α :=
  ((tablesF i P σ) ⊓
    ((targetsF p w z D i P σ) ⊓
    (coherenceF t D i P σ)))

theorem historyReal (W : Weak I p) (v : α → V) (w z t D i P σ : α) (hw : v w = o) (hz : v z = I.ops.zero.val) :
    Core.satisfies e (historyF p w z t D i P σ) v ↔
    History e I (v t) (v D) (v i) (v P) (v σ) := by
  simp (disch := first | exact hw | exact hz | rfl) only [historyF,sat_inf,tablesReal,targetsReal W,coherenceReal]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.tables,h.targets,h.coherence⟩⟩

theorem definable (W : Weak I p) (t D : V) : DefinableHistory e I t D := by
  refine ⟨4,historyF p 3 4 5 6 0 1 2,![o,I.ops.zero.val,t,D],?_⟩
  intro i P σ
  exact historyReal W (Fin.append ![i,P,σ] ![o,I.ops.zero.val,t,D]) 3 4 5 6 0 1 2 rfl rfl

end HistoryFormula

def HullExistence : Prop :=
  ∀ {V : Type u} [Nonempty V] (e : V → V → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ tree rows, OmegaTree e o tree → Diagram e o tree rows →
  ∀ (I : Machine e o) (p : Programs), I.Laws → I.represents p →
  (∀ A B f, Embedding e I A B f → Instances e A B f) →
  ∀ v H T q t D, Reduction e I p tree rows v H T q t D →
  ∀ i j P σ, e i o → Next e i j → History e I t D i P σ →
  ∀ b k r g β A C U J γ A' Y Z O d Q G X M N N' f π l φ F W S L K δ R u,
    AtStep I t D i j P σ b k r g β A C U J γ A' Y Z O d Q G X M N N' f π →
    Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u →
    ∃ B s, Shrink e I p N S φ Q R u B s

theorem reduceToHull (copy : InternalDescentCopy.Expected.copy.{u})
    (build : HullExistence.{u}) : Expected.extend.{u} := by
  apply assemble copy
  intro V _ e z o ho tree rows ht hr I p laws rep inst v H T q t D red
  have Z : modelsZF e := fun a h => z a (Set.mem_insert_of_mem _ h)
  have W : Weak I p := ⟨fun _ _ h => extSet Z h,laws,rep⟩
  refine ⟨HistoryFormula.definable W t D,?_⟩
  intro i j P σ hi hj hist b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u row c
  obtain ⟨B,s,shrink⟩ :=
    build e z o ho tree rows ht hr I p laws rep inst v H T q t D red i j P σ hi hj hist
      b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u row c
  exact ⟨B,s,shrink,lastOfShrink Z ho red.diagram inst hi hj hist row c shrink⟩


/-- Standard instances for the inclusion, obtained from the same coded
satisfaction graphs as the iteration maps. -/
def Inclusion (e : V → V → Prop) (H R : V) :=
  ∀ n (p : TupleForm n) (s : Fin n → {x // e x H}) (t : Fin n → {x // e x R}),
    (∀ i, (s i).val = (t i).val) →
    (Core.truth (fun x y => e x.val y.val) p s ↔ Core.truth (fun x y => e x.val y.val) p t)

theorem elementaryInclusion {p : Programs} (ctx : Context I p)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    {H R a : V} (mem : Membership e R a) (el : Hull.Elementary I p H R a) :
    Inclusion e H R ∧ ∃ b, Membership e H b := by
  obtain ⟨b,subH,_,agreement⟩ := el
  have mb : Membership e H b := by
    refine ⟨subH.1,?_⟩
    intro x y
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨i,hi,j,hj,l⟩ := subH.1.2.1 z hz
      obtain ⟨rfl,rfl⟩ := (pairEquality e ctx.H x y i j z z k l).mp rfl
      exact ⟨hi,hj,((mem.2 x y).mp (((subH.2.2.2 x hi).2 y hj).mp ⟨z,hz,k⟩)).2.2⟩
    · rintro ⟨hx,hy,xy⟩
      exact ((subH.2.2.2 x hx).2 y hy).mpr ((mem.2 x y).mpr
        ⟨subH.2.2.1 x hx,subH.2.2.1 y hy,xy⟩)
  let q : Form (Option (Option (Fin 0))) := Core.eq none (some none)
  have tot (x : V) (_ : e x H) : ∃! y, instanceRel e q Fin.elim0 x y :=
    ⟨x,rfl,fun _ h => h⟩
  obtain ⟨f,⟨gf,read⟩,_⟩ := exactGraph e ctx.H q Fin.elim0 H tot
  have val (x y : V) : graphValue e f x y ↔ e x H ∧ y = x := read x y
  obtain ⟨u,hu,_⟩ := graphExists ctx false H b H
  obtain ⟨v,hv,_⟩ := graphExists ctx false R a R
  have emb : Embedding e I H R f := by
    refine ⟨⟨gf,?_⟩,b,a,u,v,mb,mem,hu,hv,?_⟩
    · intro x y h
      obtain ⟨hx,rfl⟩ := (val x y).mp h
      exact subH.2.2.1 _ hx
    intro s hs
    refine ⟨s,⟨hs.1,fun i x h => subH.2.2.1 x (hs.2 i x h)⟩,?_,?_⟩
    · intro i x y h g
      exact ((val x y).mp g).2.symm ▸ h
    · intro c hc
      have empty := ctx.Lw.empty
      have seq : finiteSeq e H I.ops.zero.val I.ops.zero.val := by
        refine ⟨⟨⟨fun x => ⟨fun hx => (empty x hx).elim,?_⟩,fun x hx => (empty x hx).elim⟩,
          fun x hx => (empty x hx).elim⟩,?_⟩
        · rintro ⟨_,t,ht,_⟩
          exact (empty t ht).elim
        · rintro _ _ ⟨t,ht,_⟩
          exact (empty t ht).elim
      exact agreement u v hu hv _ c hc s _ hs seq
  exact ⟨fun n q s t h => inst H R f emb n q s t
    (fun i => (val _ _).mpr ⟨(s i).property,(h i).symm⟩),b,mb⟩

theorem collapseHull (Z : modelsZF e) {H R b : V}
    (tr : Core.transSet e R) (incl : setIncl e H R) (el : Inclusion e H R)
    (mem : Membership e H b) :
    ∃ B f, Core.Collapse.setIso e H b B f ∧
      Core.Collapse.equation e (fun x => e x H) (graphValue e b) (graphValue e f) := by
  have wf : Core.Recursion.minimalProperty e H b := by
    intro d _ hd
    obtain ⟨x,hx,h⟩ := (foundationSemantics e).mp (Z _ (by simp [memZF])) d hd
    exact ⟨x,hx,fun y hy r => h y (((mem.2 y x).mp r).2.2) hy⟩
  have ext : Core.Collapse.extensional (fun x => e x H) (graphValue e b) := by
    intro x hx y hy h
    let X : {x // e x H} := ⟨x,hx⟩
    let Y : {x // e x H} := ⟨y,hy⟩
    let A : {x // e x R} := ⟨x,incl x hx⟩
    let D : {x // e x R} := ⟨y,incl y hy⟩
    let p : TupleForm 2 :=
      Core.univ ((Core.mem none (some 0)).iff (Core.mem none (some 1)))
    have spec {S : V} (s : Fin 2 → {x // e x S}) :
        Core.truth (fun x y => e x.val y.val) p s ↔
        ∀ t : {x // e x S}, e t.val (s 0).val ↔ e t.val (s 1).val := by
      let _ := Core.interpret (fun x y : {x // e x S} => e x.val y.val)
      simp only [Core.truth,p,univClause,Formula.realize_iff,memReal,Option.elim]
    have test : ∀ t, e t H → (e t x ↔ e t y) := by
      intro t ht
      simpa only [mem.2,ht,hx,hy,true_and] using h t ht
    have eq := (spec ![A,D]).mp ((el 2 p ![X,Y] ![A,D] (by intro i; fin_cases i <;> rfl)).mp
      ((spec ![X,Y]).mpr (fun t => test t.val t.property)))
    apply extSet Z
    exact fun t => ⟨fun h => (eq ⟨t,tr x A.property t h⟩).mp h,
      fun h => (eq ⟨t,tr y D.property t h⟩).mpr h⟩
  obtain ⟨B,f,iso,eqn,_⟩ := mostowski e Z H b wf ext
  exact ⟨B,f,iso,eqn⟩


/- Reflection of a single existential with parameters from H. -/
omit [Nonempty V] in
theorem reflectWitness {H R : V} (el : Inclusion e H R)
    (inc : setIncl e H R) {n : ℕ} (p : Form (Option (Fin n)))
    (s : Fin n → {x // e x H}) (x : {x // e x R})
    (h : Core.truth (fun x y : {x // e x R} => e x.val y.val) p
      (fun i => i.elim x (fun j => ⟨(s j).val,inc _ (s j).property⟩))) :
    ∃ y : {x // e x R}, e y.val H ∧
      Core.truth (fun x y : {x // e x R} => e x.val y.val) p
        (fun i => i.elim y (fun j => ⟨(s j).val,inc _ (s j).property⟩)) := by
  let t : Fin n → {x // e x R} := fun j => ⟨(s j).val,inc _ (s j).property⟩
  have ex {S : V} (v : Fin n → {x // e x S}) :
      Core.truth (fun x y => e x.val y.val) (Core.exist p) v ↔
        ∃ y, Core.truth (fun x y : {x // e x S} => e x.val y.val) p (fun i => i.elim y v) := by
    let _ := Core.interpret (fun x y : {x // e x S} => e x.val y.val)
    exact existClause v p
  obtain ⟨y,hy⟩ := (ex s).mp ((el _ _ s t (fun _ => rfl)).mpr ((ex t).mpr ⟨x,h⟩))
  let Y : {x // e x R} := ⟨y.val,inc _ y.property⟩
  refine ⟨Y,y.property,?_⟩
  let r : Option (Fin n) → Fin (n+1) := fun i => i.elim 0 Fin.succ
  have bridge {S : V} (z : {x // e x S}) (v : Fin n → {x // e x S}) :
      Core.truth (fun x y => e x.val y.val) (Formula.relabel r p) (Fin.cons z v) ↔
      Core.truth (fun x y => e x.val y.val) p (fun i => i.elim z v) := by
    let _ := Core.interpret (fun x y : {x // e x S} => e x.val y.val)
    unfold Core.truth
    rw [Formula.realize_relabel]
    have eq : Fin.cons z v ∘ r = fun i => i.elim z v := by
      funext i
      cases i <;> simp [r]
    rw [eq]
  apply (bridge Y t).mp
  apply (el _ _ (Fin.cons y s) (Fin.cons Y t) _).mp ((bridge y s).mpr hy)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Y]
  · simp [t]

omit [Nonempty V] in
theorem valueInHull {H R f A i y : V} (el : Inclusion e H R)
    (inc : setIncl e H R) (tr : Core.transSet e R) (hf : e f H)
    (g : graphOn e f A) (hi : e i H) (v : graphValue e f i y) : e y H := by
  let S : Set V := {x | e x R}
  have down : Down e S := fun x y xy hy => tr _ hy _ xy
  let F : S := ⟨f,inc f hf⟩
  let I' : S := ⟨i,inc i hi⟩
  let Y : S := ⟨y,(valueMem down (f := F) v).2⟩
  let _ : Nonempty S := ⟨F⟩
  let p : Form (Option (Fin 2)) := Core.eval (some 0) (some 1) none
  let s : Fin 2 → {x // e x H} := ![⟨f,hf⟩,⟨i,hi⟩]
  have test (x : S) : Core.truth (sub e S) p
      (fun j => j.elim x (fun k => ⟨(s k).val,inc _ (s k).property⟩)) ↔ graphValue e f i x.val :=
    (realEval _ _ _ _).trans (valueIff down F I' x)
  obtain ⟨x,hx,tx⟩ := reflectWitness el inc p s Y ((test Y).mpr v)
  have eq := (g.1.2 i ((g.1.1 i).mpr ⟨y,v⟩)).unique ((test x).mp tx) v
  exact eq ▸ hx


omit [Nonempty V] in
theorem twoInHull {H R : V} (el : Inclusion e H R) (inc : setIncl e H R)
    (tr : Core.transSet e R) : TwoClosed e H := by
  intro x y z pair hz
  let Z : {x // e x R} := ⟨z,inc z hz⟩
  have xr := tr z Z.property x ((pair x).mpr (.inl rfl))
  have yr := tr z Z.property y ((pair y).mpr (.inr rfl))
  obtain ⟨t,ht,tm⟩ := reflectWitness (n := 1) el inc (Core.mem none (some 0))
    ![⟨z,hz⟩] ⟨x,xr⟩ (by change e x z; exact (pair x).mpr (.inl rfl))
  have other (u : V) (hu : e u R) (uz : e u z) (ne : u ≠ t.val) :
      ∃ v, e v H ∧ e v z ∧ v ≠ t.val := by
    let s : Fin 2 → {x // e x H} := ![⟨z,hz⟩,⟨t.val,ht⟩]
    let p : Form (Option (Fin 2)) := Core.mem none (some 0) ⊓ (Core.eq none (some 1)).not
    have test (a : {x // e x R}) : Core.truth (fun x y : {x // e x R} => e x.val y.val) p
        (fun i => i.elim a (fun j => ⟨(s j).val,inc _ (s j).property⟩)) ↔
        e a.val z ∧ a.val ≠ t.val := by
      let _ := Core.interpret (fun x y : {x // e x R} => e x.val y.val)
      simp only [Core.truth,p,Formula.realize_inf,Formula.realize_not,memReal,eqReal,Option.elim]
      exact and_congr Iff.rfl (not_congr Subtype.val_inj.symm)
    obtain ⟨v,hv,h⟩ := reflectWitness el inc p s ⟨u,hu⟩ ((test ⟨u,hu⟩).mpr ⟨uz,ne⟩)
    exact ⟨v.val,hv,(test v).mp h⟩
  rcases (pair t.val).mp tm with eq | eq
  · subst x
    refine ⟨ht,?_⟩
    by_cases h : y = t.val
    · exact h.symm ▸ ht
    obtain ⟨v,hv,hz',ne⟩ := other y yr ((pair y).mpr (.inr rfl)) h
    exact ((pair v).mp hz').resolve_left ne ▸ hv
  · subst y
    refine ⟨?_,ht⟩
    by_cases h : x = t.val
    · exact h.symm ▸ ht
    obtain ⟨v,hv,hz',ne⟩ := other x xr ((pair x).mpr (.inl rfl)) h
    exact ((pair v).mp hz').resolve_right ne ▸ hv

theorem pairInHull (Z : modelsZF e) {H R : V} (el : Inclusion e H R)
    (inc : setIncl e H R) (tr : Core.transSet e R) : PairClosed e H := by
  intro v hv x y z hz p
  constructor
  · intro zh
    obtain ⟨i,_,j,hj,h⟩ := p
    have two := twoInHull el inc tr
    exact two x y j hj (two i j z h zh).2
  · rintro ⟨hx,hy⟩
    let S : Set V := {x | e x R}
    let _ : Nonempty S := ⟨⟨v,inc v hv⟩⟩
    have d : Down e S := fun x y h hy => tr _ hy _ h
    let s : Fin 2 → {x // e x H} := ![⟨x,hx⟩,⟨y,hy⟩]
    let q : Form (Option (Fin 2)) := Core.pair (some 0) (some 1) none
    let X : S := ⟨x,inc x hx⟩
    let Y : S := ⟨y,inc y hy⟩
    let W : S := ⟨z,tr v (inc v hv) z hz⟩
    have test (t : S) : Core.truth (sub e S) q
        (fun i => i.elim t (fun j => ⟨(s j).val,inc _ (s j).property⟩)) ↔
        kuratowski (sub e S) X Y t :=
      (graphFormulas (sub e S) (fun i : Option (Fin 2) => i.elim t (fun j => ⟨(s j).val,inc _ (s j).property⟩))
        (some 0) (some 1) none).1
    obtain ⟨w,hw,h⟩ := reflectWitness el inc q s W ((test W).mpr (pairDown d p))
    exact (show w.val = z from (pairExists e Z x y).unique (pairUp d ((test w).mp h)) p) ▸ hw


omit [Nonempty V] in
theorem levelTransitive {S φ X : V}
    (lvl : Level e (fun x => e x S) φ X) : Core.transSet e X := by
  obtain ⟨_,_,ord,d,H,_,_,nd,g,v,rule⟩ := lvl
  intro x hx y hy
  obtain ⟨xn,j,W,jφ,hw,sw⟩ := (rule φ X v x).mp hx
  obtain ⟨yn,i,U,ij,hu,su⟩ := (rule j W hw y).mp (sw y hy)
  exact (rule φ X v y).mpr ⟨yn,i,U,ord.1 j jφ i ij,hu,su⟩

theorem ordinalsInLevel (Z : modelsZF e) {S φ X : V} (tr : Core.transSet e S)
    (lvl : Level e (fun x => e x S) φ X) : setIncl e φ X := by
  obtain ⟨hn,_,ord,d,H,_,_,nd,g,v,rule⟩ := lvl
  intro i hi
  obtain ⟨U,hu,_⟩ := g.1.2 i ((nd i).mpr (.inl hi))
  exact (rule φ X v i).mpr ⟨tr φ hn i hi,i,U,hi,hu,ordinalStage Z ord tr hn nd g rule i U hi hu⟩

/-- The in-model hull, with an indexed presentation. No collapse or
next target is part of this input. -/
structure SmallHull (e : V → V → Prop) {o : V} (I : Machine e o) (p : Programs)
    (S φ R u H : V) : Prop where
  inside : e H S
  incl : setIncl e H R
  closed : Closed e o H
  base : ∃ X, Level e (fun x => e x S) φ X ∧ setIncl e X H
  strength : e φ H
  map : e u H
  enumeration : ∃ h, e h H ∧ Into e h o u ∧ ∀ x, e x u → ∃ i, graphValue e h i x
  elementary : ∃ a, Membership e R a ∧ Hull.Elementary I p H R a
  code : HullCode e S H φ

/-- Transport of coded satisfaction under a change of presentation
of an elementary substructure. -/
def CollapseEmbedding (e : V → V → Prop) {o : V} (I : Machine e o) (p : Programs) :=
  ∀ Q R u H a b B f s,
    Embedding e I Q R u → Membership e R a → Hull.Elementary I p H R a →
    Membership e H b → Core.Collapse.setIso e H b B f → Into e s Q B →
    (∀ x y, graphValue e u x y → ∃ z, graphValue e f y z ∧ graphValue e s x z) →
    Embedding e I Q B s

theorem shrinkOfHull {p : Programs} (ctx : Context I p)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    (transport : CollapseEmbedding e I p)
    {b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u H : V}
    (hist : History e I t D i P σ)
    (row : AtStep I t D i j P σ b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π)
    (copy : Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u)
    (qt : Core.transSet e Q) (sm : SmallHull e I p S φ R u H) :
    ∃ B s, Shrink e I p N S φ Q R u B s := by
  have Z := ctx.H
  obtain ⟨a,mem,el⟩ := sm.elementary
  obtain ⟨inc,c,mc⟩ := elementaryInclusion ctx inst mem el
  have tr := copy.target.1
  obtain ⟨B,m,iso,eqn⟩ := collapseHull Z tr sm.incl inc mc
  obtain ⟨transfer,bn⟩ := transferHull Z ctx.ho inst hist row copy sm.code mc iso
  obtain ⟨T,level,subT⟩ := sm.base
  have subφ : setIncl e φ H := fun x hx => subT x (ordinalsInLevel Z copy.range.1 level x hx)
  have subo : setIncl e o H :=
    fun x hx => subφ x (copy.inaccessible.1.1 o copy.inaccessible.2.1 x hx)
  have ft := fixesTransitive Z mc iso.1 eqn (levelTransitive level) subT
  have fo := fixesTransitive Z mc iso.1 eqn (omegaOrder e Z o ctx.ho).1 subo
  have fp := fixesTransitive Z mc iso.1 eqn copy.inaccessible.1.1 subφ
  have fixφ : graphValue e m φ φ := by
    obtain ⟨y,hy,_⟩ := iso.1.1.2 φ sm.strength
    have same : y = φ := by
      apply extSet Z
      intro z
      rw [eqn φ y hy z]
      constructor
      · rintro ⟨x,hx,edge,hz⟩
        have xφ := ((mc.2 x φ).mp edge).2.2
        rwa [(iso.1.1.2 x hx).unique hz (fp x xφ)]
      · intro hz
        exact ⟨z,subφ z hz,(mc.2 z φ).mpr ⟨subφ z hz,sm.strength,hz⟩,fp z hz⟩
    exact same ▸ hy
  have two := twoInHull inc sm.incl tr
  have pairs := pairInHull Z inc sm.incl tr
  have closed := closedCollapse Z iso sm.closed
    (fun _ _ seq val => transportGraph Z mc iso.1 eqn two pairs fo seq val)
  obtain ⟨h,hh,enum,onto⟩ := sm.enumeration
  have subu : setIncl e u H := by
    intro x hx
    obtain ⟨i,hi⟩ := onto x hx
    exact valueInHull inc sm.incl tr hh enum.1 (subo i ((enum.1.1.1 i).mpr ⟨x,hi⟩)) hi
  have emb := copy.target.2.2.1
  have coords (x y : V) (v : graphValue e u x y) : e x H ∧ e y H := by
    obtain ⟨z,hz,k⟩ := v
    exact (pairs u sm.map x y z hz k).mp (subu z hz)
  have subQ : setIncl e Q H := by
    intro x hx
    obtain ⟨y,v,_⟩ := emb.1.1.1.2 x hx
    exact (coords x y v).1
  have fq := fixesTransitive Z mc iso.1 eqn qt subQ
  obtain ⟨s,ms,_⟩ := iso.1.1.2 u sm.map
  obtain ⟨gs,push⟩ := transportGraph Z mc iso.1 eqn two pairs fq
    (show Into e u Q H from ⟨emb.1.1,fun x y v => (coords x y v).2⟩) ms
  have move (x y : V) (v : graphValue e u x y) :
      ∃ z, graphValue e m y z ∧ graphValue e s x z := by
    obtain ⟨z,hz,_⟩ := iso.1.1.2 y (coords x y v).2
    exact ⟨z,hz,push x y z v hz⟩
  have ran := iso.2.2.2.2.1
  have into : Into e s Q B := by
    refine ⟨gs,?_⟩
    intro x z hz
    have xq := (gs.1.1 x).mpr ⟨z,hz⟩
    obtain ⟨y,hy,_⟩ := emb.1.1.1.2 x xq
    obtain ⟨w,hw,sw⟩ := move x y hy
    rw [(gs.1.2 x xq).unique hz sw]
    exact (ran w).mpr ⟨y,hw⟩
  have elem := transport Q R u H a c B m s emb mem el mc iso into move
  obtain ⟨h',mh,_⟩ := iso.1.1.2 h hh
  obtain ⟨gh',pushh⟩ := transportGraph Z mc iso.1 eqn two pairs fo
    (show Into e h o H from ⟨enum.1,fun i y v => subu y (enum.2 i y v)⟩) mh
  have enum' : Into e h' o s := by
    refine ⟨gh',?_⟩
    intro i z hz
    have io := (gh'.1.1 i).mpr ⟨z,hz⟩
    obtain ⟨y,hy,_⟩ := enum.1.1.2 i io
    have yu := enum.2 i y hy
    obtain ⟨w,hw,_⟩ := iso.1.1.2 y (subu y yu)
    rw [(gh'.1.2 i io).unique hz (pushh i y w hy hw)]
    exact (eqn u s ms w).mpr ⟨y,subu y yu,(mc.2 y u).mpr ⟨subu y yu,sm.map,yu⟩,hw⟩
  have onto' (z : V) (hz : e z s) : ∃ i, graphValue e h' i z := by
    obtain ⟨y,_,edge,hy⟩ := (eqn u s ms z).mp hz
    obtain ⟨i,hi⟩ := onto y (((mc.2 y u).mp edge).2.2)
    exact ⟨i,pushh i y z hi hy⟩
  have hb := (ran h').mpr ⟨h,mh⟩
  exact ⟨B,s,⟨H,T,h,a,c,m,sm.inside,sm.incl,sm.closed,level,subT,sm.strength,sm.map,
    hh,enum,onto,mem,el,mc,iso,eqn,ft,fixφ,fq,ms,move,⟨h',mh,hb,enum',onto'⟩,transfer⟩,
    ⟨iso.2.1,closed,elem,(ran s).mpr ⟨u,ms⟩,h',hb,enum',onto'⟩,bn⟩


namespace IsoTruth
open Codes.Grid
local notation "N" => Num e o
local notation:50 x:51 " ≺ " y:51 => e (Subtype.val x) (Subtype.val y)
variable {p : Programs} {H B a b f r u s t h k : V}

/-- Link two environments componentwise by a set graph. -/
def Sync (e : V → V → Prop) (f s t : V) :=
  ∀ i x y, graphValue e s i x → graphValue e t i y → graphValue e f x y

private theorem appRead (Z : modelsZF e) {i x y z : V} (app : appended e h i x k)
    (v : graphValue e k y z) : graphValue e h y z ∨ (y = i ∧ z = x) := by
  obtain ⟨q,hq,p⟩ := v
  rcases (app q).mp hq with old | new
  · exact .inl ⟨q,old,p⟩
  · exact .inr ((pairEquality e Z _ _ _ _ _ _ p new).mp rfl)

private theorem appSync (Z : modelsZF e) {n x y h' k' : V}
    (hn : ¬ e n n) (gh : graphOn e h n) (gk : graphOn e k n) (sync : Sync e f h k)
    (v : graphValue e f x y) (l : appended e h n x h') (r : appended e k n y k') :
    Sync e f h' k' := by
  intro i z w hz hw
  rcases appRead Z l hz with p | ⟨rfl,rfl⟩ <;>
    rcases appRead Z r hw with q | ⟨ei,rfl⟩
  · exact sync i z w p q
  · subst i; exact (hn ((gh.1.1 _).mpr ⟨_,p⟩)).elim
  · exact (hn ((gk.1.1 _).mpr ⟨_,q⟩)).elim
  · exact v

omit [Nonempty V] in
private theorem linkedRead {n x : N} {v : V}
    (gs : graphOn e s o) (gt : graphOn e t o) (st : Sync e f s t)
    (gh : graphOn e h n.val) (gk : graphOn e k n.val) (hk : Sync e f h k) :
    (readVar I s h x v → ∃ w, readVar I t k x w ∧ graphValue e f v w) ∧
    (readVar I t k x v → ∃ w, readVar I s h x w ∧ graphValue e f w v) := by
  constructor
  · rintro ⟨i,⟨eq,p⟩|⟨eq,p⟩⟩
    · obtain ⟨w,q,_⟩ := gt.1.2 i.val i.property
      exact ⟨w,⟨i,.inl ⟨eq,q⟩⟩,st _ _ _ p q⟩
    · obtain ⟨w,q,_⟩ := gk.1.2 i.val ((gh.1.1 _).mpr ⟨_,p⟩)
      exact ⟨w,⟨i,.inr ⟨eq,q⟩⟩,hk _ _ _ p q⟩
  · rintro ⟨i,⟨eq,p⟩|⟨eq,p⟩⟩
    · obtain ⟨w,q,_⟩ := gs.1.2 i.val i.property
      exact ⟨w,⟨i,.inl ⟨eq,q⟩⟩,st _ _ _ q p⟩
    · obtain ⟨w,q,_⟩ := gh.1.2 i.val ((gk.1.1 _).mpr ⟨_,p⟩)
      exact ⟨w,⟨i,.inr ⟨eq,q⟩⟩,hk _ _ _ q p⟩

def MatchBelow (I : Machine e o) (H B f r u s t : V) (d : N) :=
  ∀ c : N, depth I c ≺ d → ∀ (n : N) h k, finiteSeq e H n.val h →
    finiteSeq e B n.val k → Sync e f h k → (Holds e r c.val s h ↔ Holds e u c.val t k)

private theorem linkedStep (ctx : Context I p)
    (iso : Core.Collapse.setIso e H a B f) (mb : Membership e B b)
    (gs : graphOn e s o) (gt : graphOn e t o) (st : Sync e f s t)
    {n c : N} (gh : finiteSeq e H n.val h) (gk : finiteSeq e B n.val k)
    (hk : Sync e f h k) (ih : MatchBelow I H B f r u s t (depth I c)) :
    Step I H a H r n c s h ↔ Step I B b B u n c t k := by
  obtain ⟨_,_,dom,tot,ran,inj,rel⟩ := iso
  have val {x y} (v : graphValue e f x y) := (ran y).mpr ⟨x,v⟩
  have read (x : N) (v : V) := linkedRead (I := I) (x := x) (v := v) (n := n) gs gt st gh.1 gk.1 hk
  refine exists_congr fun l => exists_congr fun x => exists_congr fun y => and_congr_right fun eq => ?_
  subst c
  unfold Branch
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · constructor
    · rintro ⟨v,w,hv,hw,atom⟩
      obtain ⟨i,hi,vi⟩ := (read x v).1 hv
      obtain ⟨j,hj,wj⟩ := (read y w).1 hw
      refine ⟨i,j,hi,hj,?_⟩
      rcases atom with ⟨l0,rfl⟩ | ⟨l1,q⟩
      · exact .inl ⟨l0,(tot _ (dom _ _ vi)).unique vi wj⟩
      · exact .inr ⟨l1,(mb.2 i j).mpr ⟨val vi,val wj,(rel _ _ _ _ vi wj).mp q⟩⟩
    · rintro ⟨v,w,hv,hw,atom⟩
      obtain ⟨i,hi,iv⟩ := (read x v).2 hv
      obtain ⟨j,hj,jw⟩ := (read y w).2 hw
      refine ⟨i,j,hi,hj,?_⟩
      rcases atom with ⟨l0,rfl⟩ | ⟨l1,q⟩
      · exact .inl ⟨l0,inj _ _ _ iv jw⟩
      · exact .inr ⟨l1,(rel _ _ _ _ iv jw).mpr (((mb.2 _ _).mp q).2.2)⟩
  · apply and_congr_right'
    constructor
    · rintro ⟨v,_,hv⟩
      obtain ⟨i,hi,vi⟩ := (read x v).1 hv
      exact ⟨i,val vi,hi⟩
    · rintro ⟨v,_,hv⟩
      obtain ⟨i,hi,iv⟩ := (read x v).2 hv
      exact ⟨i,dom _ _ iv,hi⟩
  · apply and_congr_right
    intro eq
    subst l
    rw [(node3 ctx x y).1] at ih
    have lt (i j : N) : i ≺ I.ops.succ (I.ops.max i j) ∧ j ≺ I.ops.succ (I.ops.max i j) := by
      by_cases v : i ≺ j
      · rw [(ctx.Lw.maximum i j).1 v]
        exact ⟨((base ctx).ltS _ _).mpr (.inl v),(base ctx).self _⟩
      rw [(ctx.Lw.maximum i j).2 v]
      exact ⟨(base ctx).self _,((base ctx).ltS _ _).mpr (leCases ctx v)⟩
    have lxy := lt (depth I x) (depth I y)
    exact imp_congr (ih x lxy.1 n h k gh gk hk) (ih y lxy.2 n h k gh gk hk)
  · apply and_congr_right
    intro eq
    subst l
    rw [(node4 ctx x y).1] at ih
    have hn := ((omegaOrder e ctx.H o ctx.ho).2 n.val n.property).2.1
    have step {v w g j} (vw : graphValue e f v w)
        (hg : appended e h n.val v g) (kj : appended e k n.val w j) :
        Holds e r x.val s g ↔ Holds e u x.val t j :=
      ih x ((base ctx).self _) (I.ops.succ n) g j
        (Hull.appendSeq ctx gh (dom _ _ vw) hg) (Hull.appendSeq ctx gk (val vw) kj)
        (appSync ctx.H hn gh.1 gk.1 hk vw hg kj)
    constructor
    · intro all w hw
      obtain ⟨v,vw⟩ := (ran w).mp hw
      obtain ⟨g,hg,ok⟩ := all v (dom _ _ vw)
      obtain ⟨j,kj,_⟩ := extendGraph ctx.H gk.1 (ctx.Lw.next n) w
      exact ⟨j,kj,(step vw hg kj).mp ok⟩
    · intro all v hv
      obtain ⟨w,vw,_⟩ := tot v hv
      obtain ⟨j,kj,ok⟩ := all w (val vw)
      obtain ⟨g,hg,_⟩ := extendGraph ctx.H gh.1 (ctx.Lw.next n) v
      exact ⟨g,hg,(step vw hg kj).mpr ok⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up2" x:max => some (some x)
local notation "up3" x:max => some (some (some x))
local notation "up4" x:max => some (some (some (some x)))

def syncF {α : Type} (f h k : α) : Form α :=
  Core.univ (Core.univ (Core.univ ((Core.eval (up3 h) v2 v1).imp
    ((Core.eval (up3 k) v2 v0).imp (Core.eval (up3 f) v1 v0)))))

def matchF {α : Type} (p : Programs) (w z H B f r u s t d : α) : Form α :=
  Core.ball w ((Core.exist (test p .depth (up2 w) (up2 z) v1 v0 ⊓ Core.mem v0 (up2 d))).imp
    (Core.ball (some w) (Core.univ (Core.univ ((seqForm (up4 H) v2 v1).imp
      ((seqForm (up4 B) v2 v0).imp ((syncF (up4 f) v1 v0).imp
        ((holds (up4 r) v3 (up4 s) v1).iff (holds (up4 u) v3 (up4 t) v0)))))))))

private theorem matchSpec (ctx : Context I p) {α : Type} (v : α → V)
    (w z H B f r u s t d : α) (i : N)
    (hw : v w = o) (hz : v z = I.ops.zero.val) (hd : v d = i.val) :
    Core.satisfies e (matchF p w z H B f r u s t d) v ↔
      MatchBelow I (v H) (v B) (v f) (v r) (v u) (v s) (v t) i := by
  have rep := ctx.R
  unfold Machine.represents at rep
  simp only [matchF,Core.ball,sat_all,sat_imp,sat_iff,sat_inf,sat_ex,memClause,
    syncF,sat_eval,satHolds,seqSpec,test,show @operation = @call from rfl,call_clause,
    Option.elim,hw,hz,hd,subAll (E := e) (o := o),rep,Machine.exec,exists_eq_left,
    MatchBelow,Sync,depth]

private theorem readAt (ctx : Context I p) (hr : Graph I false H a H r)
    (hs : finiteSeq e H o s) (c n : N) (gh : finiteSeq e H n.val h) :
    Holds e r c.val s h ↔ I.accepts false n c ∧ Step I H a H r n c s h := by
  rw [readRows ctx (F := fun _ => True) hr]
  constructor
  · rintro ⟨_,_,m,hc,hm,step⟩
    have eq : m = n := Subtype.ext
      ((((finiteSequences e ctx.H o ctx.ho H).2 _ n.property).2 h gh).1 _ hm.1)
    subst m
    exact ⟨hc,step⟩
  · rintro ⟨hc,step⟩
    exact ⟨trivial,hs,n,hc,gh,step⟩

theorem invariant (ctx : Context I p)
    (iso : Core.Collapse.setIso e H a B f) (mb : Membership e B b)
    (hr : Graph I false H a H r) (hu : Graph I false B b B u)
    (hs : finiteSeq e H o s) (ht : finiteSeq e B o t) (st : Sync e f s t) :
    ∀ d, MatchBelow I H B f r u s t d := by
  apply indN (base ctx) (MatchBelow I H B f r u s t)
    (matchF p (some 0) (some 1) (some 2) (some 3) (some 4) (some 5)
      (some 6) (some 7) (some 8) none) ![o,I.ops.zero.val,H,B,f,r,u,s,t]
  · intro i
    exact matchSpec ctx _ _ _ _ _ _ _ _ _ _ _ i rfl rfl rfl
  · exact fun c lt => (ctx.Lw.empty _ lt).elim
  · intro i ih c lt n h k gh gk hk
    rw [readAt ctx hr hs c n gh,readAt ctx hu ht c n gk]
    apply and_congr_right'
    apply linkedStep ctx iso mb hs.1 ht.1 st gh gk hk
    intro y hy
    rcases ((base ctx).ltS _ _).mp lt with a | a
    · exact ih y (transLT ctx hy a)
    · rw [show depth I c = i from a] at hy
      exact ih y hy


private theorem membershipUnique (Z : modelsZF e)
    (m : Membership e H a) (n : Membership e H b) : a = b := by
  apply extSet Z
  intro z
  constructor
  · intro hz
    obtain ⟨x,_,y,_,k⟩ := m.1.2.1 z hz
    obtain ⟨w,hw,l⟩ := (n.2 x y).mpr ((m.2 x y).mp ⟨z,hz,k⟩)
    rwa [(pairExists e Z x y).unique k l]
  · intro hz
    obtain ⟨x,_,y,_,k⟩ := n.1.2.1 z hz
    obtain ⟨w,hw,l⟩ := (m.2 x y).mpr ((n.2 x y).mp ⟨z,hz,k⟩)
    rwa [(pairExists e Z x y).unique k l]

private theorem membershipExists (Z : modelsZF e) (ne : ¬ voidSet e B) :
    ∃ b, Membership e B b := by
  obtain ⟨d,hd,_⟩ := existsProduct e Z B B
  obtain ⟨b,hb⟩ := cut Z d (fun z => ∃ x y, kuratowski e x y z ∧ e x y) (k := 0)
    (Core.exist (Core.exist (Core.pair v1 v0 v2 ⊓ Core.mem v1 v0))) Fin.elim0 (by
      intro z
      simp only [sat_ex,sat_inf,sat_pair,memClause,Option.elim])
  refine ⟨b,⟨ne,fun z hz => (hd z).mp (((hb z).mp hz).1),fun _ _ h => h⟩,?_⟩
  intro x y
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨h,i,j,l,ij⟩ := (hb z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality e Z _ _ _ _ _ _ k l).mp rfl
    obtain ⟨i,hi,j,hj,m⟩ := (hd z).mp h
    obtain ⟨rfl,rfl⟩ := (pairEquality e Z _ _ _ _ _ _ k m).mp rfl
    exact ⟨hi,hj,ij⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨z,k,_⟩ := pairExists e Z x y
    exact ⟨z,(hb z).mpr ⟨(hd z).mpr ⟨x,hx,y,hy,k⟩,x,y,k,h⟩,k⟩

private theorem pushSeq (Z : modelsZF e) (iso : Core.Collapse.setIso e H a B f)
    (seq : Into e s o H) :
    ∃ t, Into e t o B ∧ Sync e f s t := by
  let q : Form (Option (Option (Fin 2))) := Core.exist
    (Core.eval (some (some (some 0))) v2 v0 ⊓ Core.eval (some (some (some 1))) v0 v1)
  have spec (i y : V) : instanceRel e q ![s,f] i y ↔
      ∃ z, graphValue e s i z ∧ graphValue e f z y := by
    simp only [instanceRel,q,sat_ex,sat_inf,sat_eval,Option.elim]
    exact Iff.rfl
  have tot (i : V) (hi : e i o) : ∃! y, instanceRel e q ![s,f] i y := by
    obtain ⟨z,hz,uz⟩ := seq.1.1.2 i hi
    obtain ⟨y,hy,uy⟩ := iso.1.1.2 z (seq.2 i z hz)
    refine ⟨y,(spec i y).mpr ⟨z,hz,hy⟩,?_⟩
    intro w hw
    obtain ⟨b,hb,k⟩ := (spec i w).mp hw
    rw [uz b hb] at k
    exact uy _ k
  obtain ⟨t,⟨g,h⟩,_⟩ := exactGraph e Z q ![s,f] o tot
  refine ⟨t,⟨g,?_⟩,?_⟩
  · intro i x hx
    exact (iso.2.2.2.2.1 x).mpr (by
      obtain ⟨z,_,k⟩ := (spec i x).mp (((h i x).mp hx).2)
      exact ⟨z,k⟩)
  · intro i x y hx hy
    obtain ⟨hi,read⟩ := (h i y).mp hy
    obtain ⟨z,hz,k⟩ := (spec i y).mp read
    rwa [(seq.1.1.2 i hi).unique hx hz]

theorem collapseEmbedding (ctx : Context I p) : CollapseEmbedding e I p := by
  intro Q R u H a b B f s emb ma el mb iso into move
  obtain ⟨gu,q,a',g,r,mq,ma',hg,hr,agree⟩ := emb
  have aa := membershipUnique ctx.H ma ma'
  subst a'
  obtain ⟨b',subH,_,matrix⟩ := el
  have mb' : Membership e H b' := by
    refine ⟨subH.1,?_⟩
    intro x y
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨i,hi,j,hj,l⟩ := subH.1.2.1 z hz
      obtain ⟨rfl,rfl⟩ := (pairEquality e ctx.H x y i j z z k l).mp rfl
      exact ⟨hi,hj,((ma.2 x y).mp (((subH.2.2.2 x hi).2 y hj).mp ⟨z,hz,k⟩)).2.2⟩
    · rintro ⟨hx,hy,xy⟩
      exact ((subH.2.2.2 x hx).2 y hy).mpr ((ma.2 x y).mpr
        ⟨subH.2.2.1 x hx,subH.2.2.1 y hy,xy⟩)
  have bb := membershipUnique ctx.H mb mb'
  subst b'
  have ne : ¬ voidSet e B := by
    intro empty
    apply mb.1.1
    intro x hx
    obtain ⟨y,hy,_⟩ := iso.1.1.2 x hx
    exact empty y ((iso.2.2.2.2.1 y).mpr ⟨x,hy⟩)
  obtain ⟨c,mc⟩ := membershipExists ctx.H ne
  obtain ⟨v,hv,_⟩ := graphExists ctx false H b H
  obtain ⟨w,hw,_⟩ := graphExists ctx false B c B
  refine ⟨into,q,c,g,w,mq,mc,hg,hw,?_⟩
  intro d hd
  obtain ⟨t,ht,assign,sat⟩ := agree d hd
  have seq : Into e t o H := by
    refine ⟨ht.1,?_⟩
    intro i y hy
    have io := (ht.1.1.1 i).mpr ⟨_,hy⟩
    obtain ⟨x,hx,_⟩ := hd.1.1.2 i io
    obtain ⟨z,hz,_⟩ := gu.1.1.2 x (hd.2 i x hx)
    obtain ⟨l,hl,_⟩ := move x z hz
    rw [(ht.1.1.2 i io).unique hy (assign i x z hx hz)]
    exact iso.2.2.1 _ _ hl
  obtain ⟨t',seq',sync⟩ := pushSeq ctx.H iso seq
  refine ⟨t',seq',?_,?_⟩
  · intro i x y hx hy
    have io := (hd.1.1.1 i).mpr ⟨_,hx⟩
    have xq := hd.2 i x hx
    obtain ⟨z,hz,_⟩ := gu.1.1.2 x xq
    obtain ⟨l,hl,sl⟩ := move x z hz
    obtain ⟨m,hm,_⟩ := seq'.1.1.2 i io
    have zm := sync i z m (assign i x z hx hz) hm
    rw [(into.1.1.2 x xq).unique hy sl,(iso.1.1.2 z (iso.2.2.1 _ _ hl)).unique hl zm]
    exact hm
  · intro code valid
    have empty := ctx.Lw.empty
    have nil (A : V) : finiteSeq e A I.ops.zero.val I.ops.zero.val := by
      refine ⟨⟨⟨fun x => ⟨fun hx => (empty x hx).elim,?_⟩,fun x hx => (empty x hx).elim⟩,
        fun x hx => (empty x hx).elim⟩,?_⟩
      · rintro ⟨_,i,hi,_⟩
        exact (empty i hi).elim
      · rintro _ _ ⟨i,hi,_⟩
        exact (empty i hi).elim
    have nilSync : Sync e f I.ops.zero.val I.ops.zero.val := by
      rintro _ _ _ ⟨i,hi,_⟩
      exact (empty i hi).elim
    exact (sat code valid).trans ((matrix v r hv hr _ code valid t _ seq (nil H)).symm.trans
      (invariant ctx iso mc hv hw seq seq' sync (I.ops.succ (depth I code)) code
        ((base ctx).self _) I.ops.zero _ _ (nil H) (nil B) nilSync))

end IsoTruth

namespace Presentation
open Codes.Grid
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "up3" x:max => some (some (some x))
local notation "up5" x:max => some (some (some (some (some x))))

def Separates (e : V → V → Prop) (S : V) :=
  ∀ n (p : Form (Option (Fin n))) (d : V) (v : Fin n → {x // e x S}), e d S →
    ∃ r, e r S ∧ ∀ z, e z r ↔ e z d ∧
      ∃ h : e z S, Core.truth (fun x y : {x // e x S} => e x.val y.val)
        p (fun i => i.elim ⟨z,h⟩ v)

omit [Nonempty V] in
theorem separation {P S f l : V} (frag : Fragment e (fun x => e x P) P l)
    (tr : Core.transSet e S) (elem : Instances e P S f) : Separates e S := by
  intro n p d v hd
  obtain ⟨hl,_,sep⟩ := frag.2.2.2
  let W : Set V := {x | e x S}
  let _ : Nonempty W := ⟨⟨d,hd⟩⟩
  let _ : Nonempty {x // e x P} := ⟨⟨l,hl⟩⟩
  have agree := elem 0 (Formula.relabel (fun i => Empty.elim i) (Core.separation p))
    Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
  have bridge {U : Type u} (R : U → U → Prop) [Nonempty U] :
      Core.truth R (Formula.relabel (fun i => Empty.elim i) (Core.separation p))
        (Fin.elim0 : Fin 0 → U) ↔ Core.satisfies R (Core.separation p) default := by
    let _ := Core.interpret R
    unfold Core.truth Core.satisfies
    rw [Formula.realize_relabel]
    have eq : (Fin.elim0 : Fin 0 → U) ∘ (fun i : Empty => Empty.elim i) = default :=
      funext fun i => Empty.elim i
    rw [eq]
  have h := (bridge (sub e W)).mp (agree.mp ((bridge _).mpr (sep n p)))
  obtain ⟨r,hr⟩ := (separationSemantics (sub e W) p).mp h ⟨d,hd⟩ v
  refine ⟨r.val,r.property,?_⟩
  intro z
  constructor
  · intro hz
    have zs := tr _ r.property z hz
    have q := (hr ⟨z,zs⟩).mp hz
    exact ⟨q.1,zs,q.2⟩
  · rintro ⟨zd,zs,q⟩
    exact (hr ⟨z,zs⟩).mpr ⟨zd,q⟩

def relationF : Form (Option (Fin 2)) :=
  Core.bex (some 0) (Core.bex (some (some 0)) (Core.pair v1 v0 v2 ⊓
    Core.exist (Core.exist (Core.eval (up5 1) v3 v1 ⊓
      (Core.eval (up5 1) v2 v0 ⊓ Core.mem v1 v0)))))

def subsetF : Form (Option (Fin 2)) :=
  Core.exist (Core.mem v0 (some (some 0)) ⊓ Core.eval (some (some 1)) v0 v1)

private theorem relationReal (φ a t : V) :
    Core.truth e relationF (fun i => i.elim t ![φ,a]) ↔
    ∃ i, e i φ ∧ ∃ j, e j φ ∧ kuratowski e i j t ∧
      ∃ x y, graphValue e a i x ∧ graphValue e a j y ∧ e x y := by
  change Core.satisfies e relationF _ ↔ _
  simp only [relationF,sat_bex,sat_inf,sat_pair,sat_ex,sat_eval,memClause,Option.elim]
  exact Iff.rfl

private theorem subsetReal (r p t : V) :
    Core.truth e subsetF (fun i => i.elim t ![r,p]) ↔
    ∃ z, e z r ∧ graphValue e p z t := by
  change Core.satisfies e subsetF _ ↔ _
  simp only [subsetF,sat_ex,sat_inf,memClause,sat_eval,Option.elim]
  exact Iff.rfl

theorem code (Z : modelsZF e) {S φ X H a p : V} (tr : Core.transSet e S)
    (sep : Separates e S) (lim : ∀ x, e x φ → ∃ y, e y φ ∧ e x y)
    (lvl : Level e (fun x => e x S) φ X)
    (ha : e a S) (ga : graphOn e a φ) (ran : isRange e a H)
    (inj : ∀ x y z, graphValue e a x z → graphValue e a y z → x = y)
    (hp : e p S) (cp : Coding e p φ) : HullCode e S H φ := by
  let W : Set V := {x | e x S}
  have down : Down e W := fun x y xy hy => tr _ hy _ xy
  let A : W := ⟨a,ha⟩
  let F : W := ⟨φ,lvl.1⟩
  let P : W := ⟨p,hp⟩
  let _ : Nonempty W := ⟨A⟩
  obtain ⟨r,rs,hr⟩ := sep 2 relationF X ![F,A] lvl.2.1
  let R : W := ⟨r,rs⟩
  obtain ⟨c,cs,hc⟩ := sep 2 subsetF φ ![R,P] lvl.1
  have entry (t : V) (ht : e t r) : ∃ i, e i φ ∧ ∃ j, e j φ ∧ kuratowski e i j t ∧
      ∃ x y, graphValue e a i x ∧ graphValue e a j y ∧ e x y := by
    obtain ⟨_,ts,q⟩ := (hr t).mp ht
    obtain ⟨i,hi,j,hj,k,x,y,hx,hy,xy⟩ := (relationReal (e := sub e W) F A ⟨t,ts⟩).mp q
    exact ⟨i.val,hi,j.val,hj,pairUp down k,x.val,y.val,(valueIff down A i x).mp hx,
      (valueIff down A j y).mp hy,xy⟩
  have rel : CopyCut.RelationOn e φ φ r := by
    intro t ht
    obtain ⟨i,hi,j,hj,k,_⟩ := entry t ht
    exact ⟨i,hi,j,hj,k⟩
  refine ⟨a,r,p,c,ha,ga,ran,inj,rs,rel,?_,hp,cp,cs,fun z hz => ((hc z).mp hz).1,?_⟩
  · intro i j x y hx hy
    have hi := (ga.1.1 i).mpr ⟨_,hx⟩
    have hj := (ga.1.1 j).mpr ⟨_,hy⟩
    constructor
    · rintro ⟨t,ht,k⟩
      obtain ⟨l,_,m,_,q,u,v,hu,hv,uv⟩ := entry t ht
      obtain ⟨rfl,rfl⟩ := (pairEquality e Z _ _ _ _ _ _ k q).mp rfl
      rwa [(ga.1.2 _ hi).unique hx hu,(ga.1.2 _ hj).unique hy hv]
    · intro xy
      obtain ⟨w,⟨t,k,pt⟩,_⟩ := cp.2.1 i j hi hj
      have ts := (valueMem down (f := P) pt).1
      obtain ⟨is',xs⟩ := valueMem down (f := A) hx
      obtain ⟨js,ys⟩ := valueMem down (f := A) hy
      refine ⟨t,(hr t).mpr ⟨levelPair Z tr lim lvl hi hj ts k,ts,?_⟩,k⟩
      apply (relationReal (e := sub e W) F A ⟨t,ts⟩).mpr
      exact ⟨⟨i,is'⟩,hi,⟨j,js⟩,hj,pairDown down k,⟨x,xs⟩,⟨y,ys⟩,
        (valueIff down A _ _).mpr hx,(valueIff down A _ _).mpr hy,xy⟩
  · intro i j z hi hj pair
    have zφ := cp.2.2.2.1 i j z hi hj pair
    obtain ⟨t,k,pt⟩ := pair
    constructor
    · intro hz
      obtain ⟨_,zs,q⟩ := (hc z).mp hz
      obtain ⟨w,hw,pw⟩ := (subsetReal (e := sub e W) R P ⟨z,zs⟩).mp q
      obtain ⟨x,hx,y,hy,l⟩ := rel w.val hw
      have pe : Pair e p x y z := ⟨w.val,l,(valueIff down P w ⟨z,zs⟩).mp pw⟩
      obtain ⟨rfl,rfl⟩ := (cp.2.2.2.2 i j z x y z hi hj hx hy ⟨t,k,pt⟩ pe).1.mp rfl
      exact ⟨_,hw,l⟩
    · rintro ⟨w,hw,l⟩
      have eq := (pairExists e Z _ _).unique l k
      subst w
      have zs := tr _ lvl.1 z zφ
      refine (hc z).mpr ⟨zφ,zs,(subsetReal (e := sub e W) R P ⟨z,zs⟩).mpr ?_⟩
      exact ⟨⟨t,tr _ rs _ hw⟩,hw,(valueIff down P _ _).mpr pt⟩

end Presentation

/-- The remaining local construction in S. All sizes and all graphs
are sets of the interpreting model. -/
structure IndexedHull (e : V → V → Prop) {o : V} (I : Machine e o) (p : Programs)
    (S φ R u H : V) : Prop where
  inside : e H S
  incl : setIncl e H R
  closed : Closed e o H
  base : ∃ X, Level e (fun x => e x S) φ X ∧ setIncl e X H
  strength : e φ H
  map : e u H
  enumeration : ∃ h, e h H ∧ Into e h o u ∧ ∀ x, e x u → ∃ i, graphValue e h i x
  elementary : ∃ a, Membership e R a ∧ Hull.Elementary I p H R a
  size : ∃ a, e a S ∧ graphOn e a φ ∧ isRange e a H ∧
    ∀ x y z, graphValue e a x z → graphValue e a y z → x = y
  pairing : ∃ q, e q S ∧ Coding e q φ

theorem indexedToSmall (Z : modelsZF e) (ho : leastInductive e o)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    {p : Programs}
    {A A' Q C U J k r g d N N' f π l φ F W S L K δ R u H : V}
    (copy : Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u)
    (sm : IndexedHull e I p S φ R u H) : SmallHull e I p S φ R u H := by
  obtain ⟨X,lvl,_⟩ := sm.base
  obtain ⟨a,ha,g,ran,inj⟩ := sm.size
  obtain ⟨q,hq,cp⟩ := sm.pairing
  have sep := Presentation.separation copy.parent copy.range.1 (inst _ _ _ copy.square.lower)
  have lim := limitOfClosed Z ho copy.closed copy.range.1 lvl.1 copy.inaccessible
  have code := Presentation.code Z copy.range.1 sep lim lvl ha g ran inj hq cp
  exact ⟨sm.inside,sm.incl,sm.closed,sm.base,sm.strength,sm.map,sm.enumeration,sm.elementary,code⟩

def IndexedHullExistence : Prop :=
  ∀ {V : Type u} [Nonempty V] (e : V → V → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ tree rows, OmegaTree e o tree → Diagram e o tree rows →
  ∀ (I : Machine e o) (p : Programs), I.Laws → I.represents p →
  (∀ A B f, Embedding e I A B f → Instances e A B f) →
  ∀ v H T q t D, Reduction e I p tree rows v H T q t D →
  ∀ i j P σ, e i o → Next e i j → History e I t D i P σ →
  ∀ b k r g β A C U J γ A' Y Z O d Q G X M N N' f π l φ F W S L K δ R u,
    AtStep I t D i j P σ b k r g β A C U J γ A' Y Z O d Q G X M N N' f π →
    Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u →
    ∃ H, IndexedHull e I p S φ R u H

theorem reduceToIndexedHull (copy : InternalDescentCopy.Expected.copy.{u})
    (build : IndexedHullExistence.{u}) : Expected.extend.{u} := by
  apply reduceToHull copy
  intro V _ e z o ho tree rows ht hr I p laws rep inst v H T q t D red
  have Z : modelsZF e := fun a h => z a (Set.mem_insert_of_mem _ h)
  have ctx : Context I p := ⟨Z,ho,laws,rep⟩
  intro i j P σ hi hj hist b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u row c
  obtain ⟨h,sm⟩ :=
    build e z o ho tree rows ht hr I p laws rep inst v H T q t D red i j P σ hi hj hist
      b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u row c
  obtain ⟨_,frag⟩ := rowFragment Z ho red.diagram (closeNext Z ho.1 hi hj) row.child
  exact shrinkOfHull ctx inst (IsoTruth.collapseEmbedding ctx) hist row c frag.1
    (indexedToSmall Z ho inst c sm)


namespace Inheritance

/-- Satisfaction of a fixed sentence by the membership structure on A.
Using zero free variables lets us use Instances even at empty carriers. -/
def Valid (e : V → V → Prop) (p : TupleForm 0) (A : V) :=
  Core.truth (fun x y : {x // e x A} => e x.val y.val) p Fin.elim0

def onSet {α : Type} (p : TupleForm 0) (x : α) : Form α :=
  Core.translate (Core.mem none (some x)) Fin.elim0 p

omit [Nonempty V] in
theorem onSetReal {α : Type} (p : TupleForm 0) (s : α → V) (x : α) :
    Core.truth e (onSet p x) s ↔ Valid e p (s x) :=
  (interpretation e {a | e a (s x)} (Core.mem none (some x)) Fin.elim0 p
    Fin.elim0 s (fun i => Fin.elim0 i) (fun _ => Iff.rfl)).symm

omit [Nonempty V] in
theorem along {A B f : V} (elem : Instances e A B f) (p : TupleForm 0) :
    Valid e p A ↔ Valid e p B :=
  elem 0 p Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "up6" x:max => some (some (some (some (some (some x)))))

private def badRow (p : TupleForm 0) : Form (Option (Fin 1)) :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    (HistoryFormula.rowF (up6 0) (some v4) v4 v3 v2 v1 v0 ⊓ (onSet p v3).not)))))

private theorem badRowReal (p : TupleForm 0) (i D : V) :
    Core.satisfies e (badRow p) (fun k => k.elim i ![D]) ↔
      ∃ β A C U J, Row e D i β A C U J ∧ ¬ Valid e p A := by
  have law {α : Type} (s : α → V) (x : α) :
      Core.satisfies e (onSet p x) s ↔ Valid e p (s x) := onSetReal p s x
  simp only [badRow,sat_ex,sat_inf,sat_not,HistoryFormula.rowReal,law,Option.elim]
  exact Iff.rfl

/-- A property may be passed to a regular initial segment if it survives
this one operation. This hypothesis must be proved separately for each
sentence, as full Replacement need not survive. -/
def Hereditary (e : V → V → Prop) (o : V) (p : TupleForm 0) :=
  ∀ U d Q, Core.transSet e U → Valid e p U →
    Regular e (fun x => e x U) o d → Level e (fun x => e x U) d Q →
    Core.transSet e Q → Valid e p Q

def Initial (e : V → V → Prop) (o : V) (p : TupleForm 0) :=
  ∀ d Q, Regular e (fun _ => True) o d → Level e (fun _ => True) d Q →
    Core.transSet e Q → Valid e p Q

/-- Internal induction on the collapsed rows. The set of failures is
separated from the full internal omega, so the conclusion covers
nonstandard stages and predecessors that skip several rows. -/
theorem rows (Z : modelsZF e) (ho : leastInductive e o)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    {p : Programs} {tree original v H T q : V}
    (red : Reduction e I p tree original v H T q t D)
    (θ : TupleForm 0) (start : Initial e o θ) (step : Hereditary e o θ) :
    ∀ i, e i o → ∀ β A C U J, Row e D i β A C U J → Valid e θ A := by
  let bad := fun i => ∃ β A C U J, Row e D i β A C U J ∧ ¬ Valid e θ A
  obtain ⟨Y,hY⟩ := cut Z o bad (badRow θ) ![D] (fun i => badRowReal θ i D)
  intro i hi β A C U J row
  by_contra fail
  obtain ⟨j,hj,minimal⟩ := (foundationSemantics e).mp (Z _ (by simp [memZF]))
    Y ⟨i,(hY i).mpr ⟨hi,β,A,C,U,J,row,fail⟩⟩
  obtain ⟨jo,d,Q,G,X,M,ch,wrong⟩ := (hY j).mp hj
  apply wrong
  have data := red.diagram
  rcases ((omegaOrder e Z o ho).2 j jo).2.2.1 with zero | ⟨n,hn,next⟩
  · obtain ⟨γ,B,_,_,_,f,_,_,_,_,_,_,emb,_,base⟩ := red.lifts j d Q G X M ch
    obtain ⟨lvl,reg,tar⟩ := base zero
    exact (along (inst _ _ _ emb) θ).mpr (start γ B reg lvl tar.1)
  · obtain ⟨b,k,r,g,β',A',C',U',J',act,le,cur,_⟩ := data.rows n hn
    have bj := (next b).mpr le
    have bo := (omegaOrder e Z o ho).1 j jo b bj
    obtain ⟨_,_,_,_,γ,B,F,W,K,_,_,par,_⟩ := data.rows b bo
    have ok : Valid e θ B := by
      by_contra no
      exact minimal b bj ((hY b).mpr ⟨bo,γ,B,F,W,K,par,no⟩)
    have edge := data.steps n j b k r g β' A' C' U' J' γ B F W K d Q G X M hn next act cur par ch
    obtain ⟨_,frag⟩ := rowFragment Z ho data jo ch
    exact step U' d Q edge.range.1 ((along (inst _ _ _ edge.elementary) θ).mp ok)
      edge.cut.2.2.1 edge.cut.2.2.2 frag.1

theorem copied (Z : modelsZF e) (ho : leastInductive e o)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    {p : Programs} {tree original v H T q : V}
    (red : Reduction e I p tree original v H T q t D)
    {b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u : V}
    (row : AtStep I t D i j P σ b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π)
    (copy : Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u)
    (θ : TupleForm 0) (start : Initial e o θ) (step : Hereditary e o θ) :
    Valid e θ S := by
  have bo := (red.diagram.graph.1.1 b).mpr (by
    obtain ⟨x,_,_,_,hx,_⟩ := row.parent
    exact ⟨x,hx⟩)
  have base := rows Z ho inst red θ start step b bo γ A' Y Z' O row.parent
  have upper := (along (inst _ _ _ row.step.elementary) θ).mp base
  exact (along (inst _ _ _ copy.square.copy) θ).mp upper


/-- Pairing and power sets relative to a transitive class. -/
def Pairs (e : V → V → Prop) (W : V → Prop) :=
  ∀ x y, W x → W y → ∃ z, W z ∧ twoSet e x y z

def Powers (e : V → V → Prop) (W : V → Prop) :=
  ∀ x, W x → ∃ y, W y ∧ ∀ z, e z y ↔ W z ∧ setIncl e z x

def Basic (e : V → V → Prop) (W : V → Prop) := Pairs e W ∧ Powers e W

def basicF : TupleForm 0 :=
  Formula.relabel Empty.elim (Core.pairingAx ⊓ Core.powerSetAx)

omit [Nonempty V] in
theorem basicReal {U : V} (tr : Core.transSet e U) (ne : ∃ x, e x U) :
    Valid e basicF U ↔ Basic e (fun x => e x U) := by
  let W : Set V := {x | e x U}
  have d : Down e W := fun x y h hy => tr _ hy _ h
  obtain ⟨u,hu⟩ := ne
  let _ : Nonempty W := ⟨⟨u,hu⟩⟩
  have clause : Valid e basicF U ↔ Core.satisfies (sub e W)
      (Core.pairingAx ⊓ Core.powerSetAx) default := by
    let _ := Core.interpret (sub e W)
    change Core.truth (sub e W) basicF Fin.elim0 ↔ _
    unfold Core.truth Core.satisfies basicF
    rw [Formula.realize_relabel]
    have eq : (Fin.elim0 : Fin 0 → W) ∘ (Empty.elim : Empty → Fin 0) = default :=
      funext fun i => Empty.elim i
    rw [eq]
  rw [clause,sat_inf]
  refine Iff.trans (and_congr (pairingSemantics (sub e W)) (powerSetSemantics (sub e W))) ?_
  constructor
  · rintro ⟨pairs,pow⟩
    constructor
    · intro x y hx hy
      obtain ⟨z,hz⟩ := pairs ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨z.val,z.property,twoUp d hz⟩
    · intro x hx
      obtain ⟨y,hy⟩ := pow ⟨x,hx⟩
      refine ⟨y.val,y.property,?_⟩
      intro z
      constructor
      · intro hz
        have zs := tr y.val y.property z hz
        exact ⟨zs,fun i hi => (hy ⟨z,zs⟩).mp hz ⟨i,tr z zs i hi⟩ hi⟩
      · rintro ⟨zs,incl⟩
        exact (hy ⟨z,zs⟩).mpr (fun i hi => incl i.val hi)
  · rintro ⟨pairs,pow⟩
    constructor
    · intro x y
      obtain ⟨z,hz,h⟩ := pairs x.val y.val x.property y.property
      exact ⟨⟨z,hz⟩,fun t => (h t.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
    · intro x
      obtain ⟨y,hy,h⟩ := pow x.val x.property
      exact ⟨⟨y,hy⟩,fun z => ⟨fun hz t ht => ((h z.val).mp hz).2 t.val ht,
        fun k => (h z.val).mpr ⟨z.property,fun t ht => k ⟨t,tr _ z.property _ ht⟩ ht⟩⟩⟩

variable {W : V → Prop} {d Q : V}

/-- Testing regularity on a singleton-domain graph suffices to show the
height is a limit. Only Pairing is used to put that graph in W. -/
theorem regularLimit (Z : modelsZF e) (ho : leastInductive e o)
    (down : ∀ a b, W a → e b a → W b) (pairs : Pairs e W)
    (reg : Regular e W o d) : ∀ x, e x d → ∃ y, e y d ∧ e x y := by
  intro x hx
  obtain ⟨z,hz,empty⟩ := ho.1.1
  obtain ⟨one,h1,next⟩ := ho.1.2 _ hz
  have zw := down o z (down d o reg.1 reg.2.2.1) hz
  obtain ⟨l,hl,sl⟩ := pairs z z zw zw
  obtain ⟨m,hm,sm⟩ := pairs z x zw (down d x reg.1 hx)
  obtain ⟨p,hp,sp⟩ := pairs l m hl hm
  have pair : kuratowski e z x p := ⟨l,sl,m,sm,sp⟩
  obtain ⟨f,hf,sf⟩ := pairs p p hp hp
  have val : graphValue e f z x := ⟨p,(sf p).mpr (.inl rfl),pair⟩
  have only (i y : V) (v : graphValue e f i y) : i = z ∧ y = x := by
    obtain ⟨t,ht,k⟩ := v
    exact (pairEquality e Z i y z x t p k pair).mp (or_self_iff.mp ((sf t).mp ht))
  have unique (i : V) (hi : e i one) : ∃! y, graphValue e f i y := by
    have eq := ((next i).mp hi).resolve_left (empty i)
    subst i
    exact ⟨x,val,fun y h => (only _ _ h).2⟩
  have g : graphOn e f one := by
    refine ⟨⟨fun i => ⟨fun hi => (unique i hi).exists,?_⟩,unique⟩,?_⟩
    · rintro ⟨y,h⟩
      exact (next i).mpr (.inr (only i y h).1)
    · intro t ht
      have eq := or_self_iff.mp ((sf t).mp ht)
      subst t
      exact ⟨z,(next z).mpr (.inr rfl),x,pair⟩
  obtain ⟨b,hb,k⟩ := reg.2.2.2.2 one f (reg.2.1.1 o reg.2.2.1 one h1) hf
    ⟨g,fun i y v => (only i y v).2.symm ▸ hx⟩
  exact ⟨b,hb,k.2 z x val⟩

/- Closure of a rank cut under subsets, pairing and relative power
sets. The same calculation applies in the initial universe and in
each transitive set ultrapower. -/
omit [Nonempty V] in
theorem cutClosure (down : ∀ a b, W a → e b a → W b) (basic : Basic e W)
    (lim : ∀ x, e x d → ∃ y, e y d ∧ e x y) (lvl : Level e W d Q) :
    Basic e (fun x => e x Q) ∧
    ∀ a x, e a Q → W x → setIncl e x a → e x Q := by
  obtain ⟨_,wQ,ord,b,H,_,_,next,g,v,rule⟩ := lvl
  have subs (a x : V) (ha : e a Q) (wx : W x) (subx : setIncl e x a) : e x Q := by
    obtain ⟨_,i,U,hi,hu,ha'⟩ := (rule d Q v a).mp ha
    exact (rule d Q v x).mpr ⟨wx,i,U,hi,hu,fun y hy => ha' y (subx y hy)⟩
  refine ⟨⟨?_,?_⟩,subs⟩
  · intro x y hx hy
    obtain ⟨wx,i,X,hi,xi,sx⟩ := (rule d Q v x).mp hx
    obtain ⟨wy,j,Y,hj,yj,sy⟩ := (rule d Q v y).mp hy
    obtain ⟨k,hk,ik,jk⟩ := boundPair ord lim hi hj
    obtain ⟨K,vk,_⟩ := g.1.2 k ((next k).mpr (.inl hk))
    obtain ⟨z,wz,hz⟩ := basic.1 x y wx wy
    refine ⟨z,(rule d Q v z).mpr ⟨wz,k,K,hk,vk,?_⟩,hz⟩
    intro t ht
    rcases (hz t).mp ht with rfl | rfl
    · exact (rule k K vk _).mpr ⟨wx,i,X,ik,xi,sx⟩
    · exact (rule k K vk _).mpr ⟨wy,j,Y,jk,yj,sy⟩
  · intro x hx
    obtain ⟨wx,i,X,hi,xi,sx⟩ := (rule d Q v x).mp hx
    obtain ⟨k,hk,ik⟩ := lim i hi
    obtain ⟨K,vk,_⟩ := g.1.2 k ((next k).mpr (.inl hk))
    obtain ⟨y,wy,hy⟩ := basic.2 x wx
    refine ⟨y,(rule d Q v y).mpr ⟨wy,k,K,hk,vk,?_⟩,?_⟩
    · intro z hz
      obtain ⟨wz,zx⟩ := (hy z).mp hz
      exact (rule k K vk z).mpr ⟨wz,i,X,ik,xi,fun t ht => sx t (zx t ht)⟩
    · intro z
      rw [hy]
      exact ⟨fun h => ⟨subs x z hx h.1 h.2,h.2⟩,fun h => ⟨down Q z wQ h.1,h.2⟩⟩


theorem basicAmbient (Z : modelsZF e) : Basic e (fun _ => True) := by
  constructor
  · intro x y _ _
    obtain ⟨z,hz⟩ := (pairingSemantics e).mp (Z _ (by simp [memZF])) x y
    exact ⟨z,trivial,hz⟩
  · intro x _
    obtain ⟨y,hy⟩ := (powerSetSemantics e).mp (Z _ (by simp [memZF])) x
    exact ⟨y,trivial,fun z => (hy z).trans (and_iff_right trivial).symm⟩

theorem basicCut (Z : modelsZF e) (ho : leastInductive e o)
    (down : ∀ a b, W a → e b a → W b) (basic : Basic e W)
    (reg : Regular e W o d) (lvl : Level e W d Q) :
    Basic e (fun x => e x Q) ∧ ∀ a x, e a Q → W x → setIncl e x a → e x Q :=
  cutClosure down basic (regularLimit Z ho down basic.1 reg) lvl

omit [Nonempty V] in
theorem nonemptyCut (down : ∀ a b, W a → e b a → W b)
    (reg : Regular e W o d) (lvl : Level e W d Q) (ho : leastInductive e o) :
    ∃ x, e x Q := by
  obtain ⟨_,_,ord,b,H,_,_,next,g,v,rule⟩ := lvl
  obtain ⟨z,hz,empty⟩ := ho.1.1
  have zd := ord.1 o reg.2.2.1 z hz
  obtain ⟨T,hT,_⟩ := g.1.2 z ((next z).mpr (.inl zd))
  exact ⟨z,(rule d Q v z).mpr ⟨down d z reg.1 zd,z,T,zd,hT,fun i hi => (empty i hi).elim⟩⟩

open DescentHullSizes (Tower Local LocalTheory)

def towerF : ∀ {α : Type}, ℕ → α → α → Form α
  | _, 0, A, B => Core.eq B A
  | _, n+1, A, B => Core.exist (towerF n (some A) none ⊓
      Core.univ ((Core.mem v0 (some (some B))).iff (Core.subset v0 v1)))

omit [Nonempty V] in
theorem towerReal {U : V} (tr : Core.transSet e U) {α : Type}
    (n : ℕ) (s : α → {x // e x U}) (A B : α) :
    Core.truth (fun x y => e x.val y.val) (towerF n A B) s ↔
      Tower e (fun x => e x U) n (s A).val (s B).val := by
  let _ := Core.interpret (fun x y : {x // e x U} => e x.val y.val)
  induction n generalizing α with
  | zero =>
    simp only [Core.truth,towerF,eqReal,Tower,Subtype.val_inj]
  | succ n ih =>
    unfold Core.truth at *
    simp only [towerF,existClause,Formula.realize_inf,ih,univClause,Formula.realize_iff,
      Core.subset,Core.ball,Formula.realize_imp,memReal,Option.elim,Tower]
    constructor
    · rintro ⟨C,ht,pow⟩
      refine ⟨C.val,C.property,ht,?_⟩
      intro x
      constructor
      · intro hx
        have hU := tr _ (s B).property x hx
        exact ⟨hU,fun y hy => (pow ⟨x,hU⟩).mp hx ⟨y,tr _ hU y hy⟩ hy⟩
      · rintro ⟨hU,subx⟩
        exact (pow ⟨x,hU⟩).mpr (fun y hy => subx y.val hy)
    · rintro ⟨C,hc,ht,pow⟩
      exact ⟨⟨C,hc⟩,ht,fun x => ⟨fun hx y hy => ((pow x.val).mp hx).2 y.val hy,
        fun k => (pow x.val).mpr ⟨x.property,fun y hy => k ⟨y,tr _ x.property y hy⟩ hy⟩⟩⟩

omit [Nonempty V] in
theorem towerUp (incl : ∀ x, e x Q → W x)
    (subs : ∀ a x, e a Q → W x → setIncl e x a → e x Q)
    {n : ℕ} {A B : V} (h : Tower e (fun x => e x Q) n A B) : Tower e W n A B := by
  induction n generalizing B with
  | zero => exact h
  | succ n ih =>
    obtain ⟨C,hc,t,pow⟩ := h
    exact ⟨C,incl C hc,ih t,fun x => (pow x).trans
      ⟨fun k => ⟨incl x k.1,k.2⟩,fun k => ⟨subs C x hc k.1 k.2,k.2⟩⟩⟩

omit [Nonempty V] in
theorem towerExists (pow : Powers e W) (n : ℕ) {A : V} (ha : W A) :
    ∃ B, W B ∧ Tower e W n A B := by
  induction n with
  | zero => exact ⟨A,ha,rfl⟩
  | succ n ih =>
    obtain ⟨B,hb,t⟩ := ih
    obtain ⟨C,hc,k⟩ := pow B hb
    exact ⟨C,hc,B,hb,t,k⟩

def At (e : V → V → Prop) (θ : TupleForm 1) (A B : V) :=
  ∀ h : e A B, Core.truth (fun x y : {x // e x B} => e x.val y.val) θ (fun _ => ⟨A,h⟩)

def atF {α : Type} (θ : TupleForm 1) (A B : α) :=
  (Core.mem A B).imp (Core.translate (Core.mem none (some B)) (fun _ => A) θ)

omit [Nonempty V] in
theorem atReal {U : V} (tr : Core.transSet e U) {α : Type}
    (θ : TupleForm 1) (s : α → {x // e x U}) (A B : α) :
    Core.truth (fun x y => e x.val y.val) (atF θ A B) s ↔ At e θ (s A).val (s B).val := by
  let W : Set V := {x | e x U}
  let T : Set W := {x | e x.val (s B).val}
  let f : T → {x // e x (s B).val} := fun x => ⟨x.val.val,x.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext (Subtype.ext (congrArg (fun z : {x // e x (s B).val} => z.val) eq))
    · intro y
      exact ⟨⟨⟨y.val,tr _ (s B).property _ y.property⟩,y.property⟩,rfl⟩
  let _ := Core.interpret (sub e W)
  change Core.truth (sub e W) (atF θ A B) s ↔ _
  unfold Core.truth atF
  rw [Formula.realize_imp,memReal]
  apply forall_congr'
  intro h
  let v : Fin 1 → T := fun _ => ⟨s A,h⟩
  exact (interpretation (sub e W) T (Core.mem none (some B)) (fun _ => A) θ v s
    (fun _ => rfl) (fun _ => Iff.rfl)).symm.trans
    (UP.isoTruth (sub (sub e W) T) (fun x y : {x // e x (s B).val} => e x.val y.val) f bij (fun _ _ => Iff.rfl) θ v)

def localF (n : ℕ) (θ : TupleForm 1) : TupleForm 0 :=
  basicF ⊓ Core.univ (Core.univ ((towerF n v1 v0).imp (atF θ v1 v0)))

omit [Nonempty V] in
theorem localReal {U : V} (tr : Core.transSet e U) (ne : ∃ x, e x U)
    (n : ℕ) (θ : TupleForm 1) : Valid e (localF n θ) U ↔
    Basic e (fun x => e x U) ∧ Local e (fun x => e x U) n θ := by
  let _ := Core.interpret (fun x y : {x // e x U} => e x.val y.val)
  unfold Valid Core.truth localF
  rw [Formula.realize_inf]
  refine and_congr (basicReal tr ne) ?_
  have ht := @towerReal V e U tr
  have ha := @atReal V e U tr
  unfold Core.truth at ht ha
  simp only [univClause,Formula.realize_imp,ht,ha,Option.elim]
  exact ⟨fun h A B a b => h ⟨A,a⟩ ⟨B,b⟩,fun h A B => h _ _ A.property B.property⟩

theorem localInitial (Z : modelsZF e) (ho : leastInductive e o)
    {n : ℕ} {θ : TupleForm 1} (all : Local e (fun _ => True) n θ) :
    Initial e o (localF n θ) := by
  intro d Q reg lvl tr
  have down : ∀ a b, True → e b a → True := fun _ _ _ _ => trivial
  obtain ⟨basic,subs⟩ := basicCut Z ho down (basicAmbient Z) reg lvl
  exact (localReal tr (nonemptyCut down reg lvl ho) n θ).mpr
    ⟨basic, fun A B _ _ t => all A B trivial trivial (towerUp (fun _ _ => trivial) subs t)⟩

theorem localHereditary (Z : modelsZF e) (ho : leastInductive e o)
    (n : ℕ) (θ : TupleForm 1) : Hereditary e o (localF n θ) := by
  intro U d Q tr ok reg lvl trQ
  have down : ∀ a b, e a U → e b a → e b U := fun a b ha hb => tr a ha b hb
  obtain ⟨basic,all⟩ := (localReal tr ⟨d,reg.1⟩ n θ).mp ok
  obtain ⟨basicQ,subs⟩ := basicCut Z ho down basic reg lvl
  have incl := tr Q lvl.2.1
  exact (localReal trQ (nonemptyCut down reg lvl ho) n θ).mpr
    ⟨basicQ, fun A B a b t => all A B (incl A a) (incl B b) (towerUp incl subs t)⟩

theorem copiedLocal (Z : modelsZF e) (ho : leastInductive e o)
    (inst : ∀ A B f, Embedding e I A B f → Instances e A B f)
    {p : Programs} {tree original v H T q : V}
    (red : Reduction e I p tree original v H T q t D)
    {b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u : V}
    (row : AtStep I t D i j P σ b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π)
    (copy : Copied e I A A' Q C U J k r g d N N' f π l φ F W S L K δ R u) :
    LocalTheory e S := by
  have get := fun n θ (all : Local e (fun _ => True) n θ) =>
    (localReal copy.range.1 ⟨δ,copy.cut.2.2.1.1⟩ n θ).mp
      (copied Z ho inst red row copy _ (localInitial Z ho all) (localHereditary Z ho n θ))
  refine ⟨(get 0 (Core.eq 0 0) ?_).1,fun n θ h => (get n θ h).2⟩
  intro A B _ _ _ h
  let _ := Core.interpret (fun x y : {x // e x B} => e x.val y.val)
  unfold Core.truth
  rw [eqReal]

end Inheritance

namespace PartialCode
open Codes.Grid OrdinalCode
open PreExtender (Maximum PairBefore)
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "up2" x:max => some (some x)
local notation "up3" x:max => some (some (some x))
local notation "up4" x:max => some (some (some (some x)))
local notation "up6" x:max => some (some (some (some (some (some x)))))
variable {α : Type}

def Good (e : V → V → Prop) (a T : V) :=
  ∀ x, e x a → ∀ y, e y a → ∀ z, e z a → Pair e T x y z →
    (∀ i, e i a → ∀ j, e j a → PairBefore e i j x y → ∃ w, e w z ∧ Pair e T i j w) ∧
    ∀ w, e w z → ∃ i, e i a ∧ ∃ j, e j a ∧ PairBefore e i j x y ∧ Pair e T i j w

def maxF (x y z : α) : Form α :=
  (Core.eq z x ⊓ (Core.eq y x ⊔ Core.mem y x)) ⊔ (Core.eq z y ⊓ Core.mem x y)

def beforeF (x y a b : α) : Form α :=
  Core.exist (Core.exist (maxF (up2 x) (up2 y) v1 ⊓ (maxF (up2 a) (up2 b) v0 ⊓
    (Core.mem v1 v0 ⊔ (Core.eq v1 v0 ⊓ (Core.mem (up2 x) (up2 a) ⊔
    (Core.eq (up2 x) (up2 a) ⊓ Core.mem (up2 y) (up2 b))))))))

def stepF (a T x y z : α) : Form α :=
  Core.ball a (Core.ball (some a) ((beforeF v1 v0 (up2 x) (up2 y)).imp
    (Core.bex (up2 z) (pairF (up3 T) v2 v1 v0)))) ⊓
  Core.ball z (Core.bex (some a) (Core.bex (up2 a)
    (beforeF v1 v0 (up3 x) (up3 y) ⊓ pairF (up3 T) v1 v0 v2)))

def goodF (a T : α) : Form α :=
  Core.ball a (Core.ball (some a) (Core.ball (up2 a)
    ((pairF (up3 T) v2 v1 v0).imp (stepF (up3 a) (up3 T) v2 v1 v0))))

theorem goodReal (s : α → V) (a T : α) :
    Core.satisfies e (goodF a T) s ↔ Good e (s a) (s T) := by
  have read {β : Type} (v : β → V) (p x y z : β) :
      Core.satisfies e (pairF p x y z) v ↔ Pair e (v p) (v x) (v y) (v z) :=
    pairReal p x y z v
  simp only [goodF,stepF,Core.ball,sat_all,sat_imp,memClause,read,sat_inf,sat_bex,
    beforeF,sat_ex,maxF,sat_eq,sat_or,Option.elim]
  exact Iff.rfl

omit [Nonempty V] in
theorem earlier {φ a i j x y : V} (ord : isOrdSet e φ) (ha : e a φ)
    (hi : e i φ) (hj : e j φ) (hx : e x a) (hy : e y a)
    (before : PairBefore e i j x y) : e i a ∧ e j a := by
      have sub := ord.1 a ha
      obtain ⟨s,t,ms,mt,st⟩ := before
      have ta : e t a := by rcases mt with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
      have sa : e s a := by
        rcases st with lt | ⟨eq,_⟩
        · exact ord.2.2.2.2 s (ord.1 t (sub _ ta) s lt) t (sub _ ta) a ha ⟨lt,ta⟩
        · exact eq.symm ▸ ta
      rcases ms with ⟨rfl,eq|lt⟩ | ⟨rfl,lt⟩
      · exact ⟨sa,eq.symm ▸ sa⟩
      · exact ⟨sa,ord.2.2.2.2 _ hj _ hi a ha ⟨lt,sa⟩⟩
      · exact ⟨ord.2.2.2.2 _ hi _ hj a ha ⟨lt,sa⟩,sa⟩

theorem sound (Z : modelsZF e) {φ p a T : V} (c : Coding e p φ) (ha : e a φ)
    (ok : Good e a T) : ∀ x y z, e x a → e y a → e z a → Pair e T x y z → Pair e p x y z := by
  let bad := fun z => ∃ x, e x a ∧ ∃ y, e y a ∧ Pair e T x y z ∧ ¬ Pair e p x y z
  obtain ⟨D,hD⟩ := cut Z a bad (k := 3)
    (Core.bex (some 0) (Core.bex (some (some 0))
      (pairF (up3 1) v1 v0 v2 ⊓ (pairF (up3 2) v1 v0 v2).not)))
    ![a,T,p] (by
      intro z
      let _ := Core.interpret e
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,Formula.realize_not,
        memReal,pairReal]
      exact Iff.rfl)
  intro l m n hl hm hn h
  by_contra fail
  have sub := c.1.1 a ha
  obtain ⟨z,hz,least⟩ := c.1.2.1 D (fun i hi => sub i ((hD i).mp hi).1)
    ⟨n,(hD n).mpr ⟨hn,l,hl,m,hm,h,fail⟩⟩
  obtain ⟨za,x,hx,y,hy,k,no⟩ := (hD z).mp hz
  have rec' (w i j : V) (wz : e w z) (hi : e i a) (hj : e j a) (v : Pair e T i j w) :
      Pair e p i j w := by
    by_contra ne
    have wa := c.1.2.2.2.2 w (c.1.1 z (sub z za) w wz) z (sub z za) a ha ⟨wz,za⟩
    exact least w ((hD w).mpr ⟨wa,i,hi,j,hj,v,ne⟩) wz
  obtain ⟨u,v,_⟩ := c.2.1 x y (sub _ hx) (sub _ hy)
  have hu := c.2.2.2.1 _ _ _ (sub _ hx) (sub _ hy) v
  obtain ⟨left,right⟩ := ok _ hx _ hy _ za k
  rcases c.1.2.2.2.1 z (sub _ za) u hu with eq | zu | uz
  · exact no (eq.symm ▸ v)
  · obtain ⟨i,j,hi,hj,r⟩ := c.2.2.1 z (sub _ za)
    have before := (c.2.2.2.2 _ _ _ _ _ _ hi hj (sub _ hx) (sub _ hy) r v).2.mp zu
    have both := earlier c.1 ha hi hj hx hy before
    obtain ⟨w,wz,b⟩ := left _ both.1 _ both.2 before
    have eq := (c.2.1 i j hi hj).unique (rec' _ _ _ wz both.1 both.2 b) r
    exact c.1.2.2.1 z (sub _ za) (eq ▸ wz)
  · obtain ⟨i,hi,j,hj,b,r⟩ := right _ uz
    have lt := (c.2.2.2.2 _ _ _ _ _ _ (sub _ hi) (sub _ hj) (sub _ hx) (sub _ hy)
      (rec' _ _ _ uz hi hj r) v).2.mpr b
    exact c.1.2.2.1 u hu lt

omit [Nonempty V] in
theorem complete {φ p a T : V} (c : Coding e p φ) (ha : e a φ)
    (read : ∀ x y z, e x a → e y a → e z a → (Pair e T x y z ↔ Pair e p x y z)) :
    Good e a T := by
  intro x hx y hy z hz k
  have sub := c.1.1 a ha
  have v := (read _ _ _ hx hy hz).mp k
  have wz' (w : V) (wz : e w z) :=
    c.1.2.2.2.2 w (c.1.1 z (sub _ hz) w wz) z (sub _ hz) a ha ⟨wz,hz⟩
  constructor
  · intro i hi j hj b
    obtain ⟨w,h,_⟩ := c.2.1 i j (sub _ hi) (sub _ hj)
    have wz := (c.2.2.2.2 _ _ _ _ _ _ (sub _ hi) (sub _ hj) (sub _ hx) (sub _ hy) h v).2.mpr b
    exact ⟨w,wz,(read _ _ _ hi hj (wz' w wz)).mpr h⟩
  · intro w wz
    obtain ⟨i,j,hi,hj,h⟩ := c.2.2.1 w (sub _ (wz' w wz))
    have b := (c.2.2.2.2 _ _ _ _ _ _ hi hj (sub _ hx) (sub _ hy) h v).2.mp wz
    obtain ⟨ia,ja⟩ := earlier c.1 ha hi hj hx hy b
    exact ⟨i,ia,j,ja,b,(read _ _ _ ia ja (wz' w wz)).mpr h⟩

variable {W : Set V}

omit [Nonempty V] in
theorem beforeIff (i j x y : W) :
    PairBefore (sub e W) i j x y ↔ PairBefore e i.val j.val x.val y.val := by
  have mx (a b c : W) : Maximum (sub e W) a b c ↔ Maximum e a.val b.val c.val := by
    simp only [Maximum,Subtype.val_inj]
  constructor
  · rintro ⟨s,t,ms,mt,h⟩
    refine ⟨s.val,t.val,(mx _ _ _).mp ms,(mx _ _ _).mp mt,?_⟩
    simp only [Subtype.val_inj]
    exact h
  · rintro ⟨s,t,ms,mt,h⟩
    have hs : s ∈ W := by rcases ms with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact Subtype.property _
    have ht : t ∈ W := by rcases mt with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact Subtype.property _
    refine ⟨⟨s,hs⟩,⟨t,ht⟩,(mx _ _ _).mpr ms,(mx _ _ _).mpr mt,?_⟩
    simp only [← Subtype.val_inj]
    exact h

omit [Nonempty V] in
theorem readIff (d : Down e W) (T i j z : W) :
    Pair (sub e W) T i j z ↔ Pair e T.val i.val j.val z.val := by
  constructor
  · rintro ⟨t,k,v⟩
    exact ⟨t.val,pairUp d k,(valueIff d T t z).mp v⟩
  · rintro ⟨t,k,v⟩
    exact ⟨⟨t,(valueMem d (f := T) v).1⟩,pairDown d k,(valueIff d T _ z).mpr v⟩

omit [Nonempty V] in
theorem goodIff (d : Down e W) (a T : W) :
    Good (sub e W) a T ↔ Good e a.val T.val := by
  let lift := fun x (h : e x a.val) => (⟨x,d _ _ h a.property⟩ : W)
  constructor
  · intro g x hx y hy z hz k
    obtain ⟨l,r⟩ := g (lift x hx) hx (lift y hy) hy (lift z hz) hz ((readIff d _ _ _ _).mpr k)
    constructor
    · intro i hi j hj b
      obtain ⟨w,hw,t⟩ := l (lift i hi) hi (lift j hj) hj ((beforeIff _ _ _ _).mpr b)
      exact ⟨w.val,hw,(readIff d _ _ _ _).mp t⟩
    · intro w hw
      obtain ⟨i,hi,j,hj,b,t⟩ := r ⟨w,d _ _ hw (lift z hz).property⟩ hw
      exact ⟨i.val,hi,j.val,hj,(beforeIff _ _ _ _).mp b,(readIff d _ _ _ _).mp t⟩
  · intro g x hx y hy z hz k
    obtain ⟨l,r⟩ := g x.val hx y.val hy z.val hz ((readIff d _ _ _ _).mp k)
    constructor
    · intro i hi j hj b
      obtain ⟨w,hw,t⟩ := l i.val hi j.val hj ((beforeIff _ _ _ _).mp b)
      exact ⟨⟨w,d _ _ hw z.property⟩,hw,(readIff d _ _ _ _).mpr t⟩
    · intro w hw
      obtain ⟨i,hi,j,hj,b,t⟩ := r w.val hw
      exact ⟨lift i hi,hi,lift j hj,hj,(beforeIff _ _ _ _).mpr b,(readIff d _ _ _ _).mpr t⟩

open Inheritance

omit [Nonempty V] in
theorem powerStep {X a : V} (tr : Core.transSet e X) (basic : Basic e (fun x => e x X))
    (ha : e a X) (ta : Core.transSet e a) :
    ∃ b, e b X ∧ Core.transSet e b ∧ setIncl e a b ∧
      ∀ x y, e x a → e y a → ∃ z, e z b ∧ twoSet e x y z := by
  obtain ⟨b,hb,pow⟩ := basic.2 a ha
  have incl : setIncl e a b := fun x hx => (pow x).mpr ⟨tr _ ha _ hx,ta _ hx⟩
  refine ⟨b,hb,fun x hx y hy => incl y (((pow x).mp hx).2 y hy),incl,?_⟩
  intro x y hx hy
  obtain ⟨z,hz,t⟩ := basic.1 x y (tr _ ha _ hx) (tr _ ha _ hy)
  refine ⟨z,(pow z).mpr ⟨hz,?_⟩,t⟩
  intro w hw
  rcases (t w).mp hw with rfl | rfl <;> assumption

theorem pairStep (Z : modelsZF e) {X a : V} (tr : Core.transSet e X)
    (basic : Basic e (fun x => e x X)) (ha : e a X) (ta : Core.transSet e a) :
    ∃ b, e b X ∧ Core.transSet e b ∧ setIncl e a b ∧
      ∀ x y z, e x a → e y a → kuratowski e x y z → e z b := by
  obtain ⟨b,hb,tb,ab,first⟩ := powerStep tr basic ha ta
  obtain ⟨c,hc,tc,bc,second⟩ := powerStep tr basic hb tb
  refine ⟨c,hc,tc,fun x hx => bc x (ab x hx),?_⟩
  intro x y z hx hy k
  obtain ⟨s,hs,l⟩ := first x x hx hx
  obtain ⟨t,ht,m⟩ := first x y hx hy
  obtain ⟨w,hw,n⟩ := second s t hs ht
  exact ((pairEquality e Z x y x y z w k ⟨s,l,t,m,n⟩).mpr ⟨rfl,rfl⟩).symm ▸ hw

omit [Nonempty V] in
theorem intersect {N l p Y : V} (frag : Fragment e (fun x => e x N) N l)
    (hp : e p N) (hy : e Y N) : ∃ T, e T N ∧ ∀ t, e t T ↔ e t Y ∧ e t p := by
  obtain ⟨hl,_,sep⟩ := frag.2.2.2
  let U : Set V := {x | e x N}
  let _ : Nonempty U := ⟨⟨l,hl⟩⟩
  let f : Form (Option (Fin 1)) := Core.mem none (some 0)
  obtain ⟨T,h⟩ := (separationSemantics (sub e U) f).mp (sep 1 f) ⟨Y,hy⟩ ![⟨p,hp⟩]
  refine ⟨T.val,T.property,?_⟩
  intro t
  constructor
  · intro ht
    exact (h ⟨t,frag.1 _ T.property _ ht⟩).mp ht
  · intro ht
    exact (h ⟨t,frag.1 _ hy _ ht.1⟩).mpr ht

theorem piece (Z : modelsZF e) {N l p φ X a : V} (frag : Fragment e (fun x => e x N) N l)
    (hp : e p N) (c : Coding e p φ) (lvl : Level e (fun x => e x N) φ X)
    (basic : Basic e (fun x => e x X)) (ha : e a φ) :
    ∃ T, e T X ∧ Good e a T ∧
      ∀ x y z, e x a → e y a → e z a → (Pair e T x y z ↔ Pair e p x y z) := by
  have ta : Core.transSet e a := fun x hx y hy =>
    c.1.2.2.2.2 y (c.1.1 x (c.1.1 a ha x hx) y hy) x (c.1.1 a ha x hx) a ha ⟨hy,hx⟩
  have tr := levelTransitive lvl
  obtain ⟨b,hb,tb,ab,first⟩ := pairStep Z tr basic (ordinalsInLevel Z frag.1 lvl a ha) ta
  obtain ⟨Y,hY,_,_,second⟩ := pairStep Z tr basic hb tb
  obtain ⟨T,hT,r⟩ := intersect frag hp (frag.1 X lvl.2.1 Y hY)
  have tx : e T X := by
    obtain ⟨_,_,_,_,_,_,_,_,_,v,rule⟩ := lvl
    obtain ⟨_,i,U,hi,hu,subY⟩ := (rule φ X v Y).mp hY
    exact (rule φ X v T).mpr ⟨hT,i,U,hi,hu,fun w hw => subY w ((r w).mp hw).1⟩
  have read : ∀ x y z, e x a → e y a → e z a → (Pair e T x y z ↔ Pair e p x y z) := by
    intro x y z hx hy hz
    constructor
    · rintro ⟨t,k,w,hw,m⟩
      exact ⟨t,k,w,((r w).mp hw).2,m⟩
    · rintro ⟨t,k,w,hw,m⟩
      exact ⟨t,k,w,(r w).mpr ⟨second t z w (first x y t hx hy k) (ab z hz) m,hw⟩,m⟩
  exact ⟨T,tx,complete c ha read,read⟩

/-- Select only entries of a partial graph whose three coordinates
are below the bound at which its recursion was checked. -/
private def entryF : Form (Option (Fin 2)) :=
  Core.bex (some 0) (Core.bex (up2 1) (goodF v1 v0 ⊓ (Core.mem v2 v0 ⊓
    Core.bex v1 (Core.bex v2 (Core.bex v3 (Core.exist
      (Core.pair v3 v2 v0 ⊓ Core.pair v0 v1 (up6 v0))))))))

private theorem entryReal (φ X w : V) :
    Core.truth e entryF (fun i => i.elim w ![φ,X]) ↔
      ∃ a, e a φ ∧ ∃ T, e T X ∧ Good e a T ∧ e w T ∧
        ∃ x, e x a ∧ ∃ y, e y a ∧ ∃ z, e z a ∧
          ∃ t, kuratowski e x y t ∧ kuratowski e t z w := by
  change Core.satisfies e entryF _ ↔ _
  simp only [entryF,sat_bex,sat_inf,goodReal,memClause,sat_ex,sat_pair,Option.elim]
  exact Iff.rfl

omit [Nonempty V] in
private theorem codingOfAgreement {φ p q : V} (c : Coding e p φ)
    (agree : ∀ x y z, e x φ → e y φ → (Pair e q x y z ↔ Pair e p x y z)) :
    Coding e q φ := by
  refine ⟨c.1,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨z,hz,uniq⟩ := c.2.1 x y hx hy
    exact ⟨z,(agree x y z hx hy).mpr hz,fun w hw => uniq w ((agree x y w hx hy).mp hw)⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,h⟩ := c.2.2.1 z hz
    exact ⟨x,y,hx,hy,(agree x y z hx hy).mpr h⟩
  · intro x y z hx hy h
    exact c.2.2.2.1 x y z hx hy ((agree x y z hx hy).mp h)
  · intro x y z i j w hx hy hi hj h k
    exact c.2.2.2.2 x y z i j w hx hy hi hj
      ((agree x y z hx hy).mp h) ((agree i j w hi hj).mp k)

/-- Recover the ordinal pairing in S by Separation on the common level.
The graph p in N is used to prove correctness but is not a parameter
of the separating formula in S. -/
theorem pairing (Z : modelsZF e) {N l p S φ X : V}
    (frag : Fragment e (fun x => e x N) N l) (hp : e p N) (c : Coding e p φ)
    (lvl : Common e N S φ X) (tr : Core.transSet e S) (sep : Presentation.Separates e S)
    (basic : Basic e (fun x => e x X)) (lim : ∀ i, e i φ → ∃ a, e a φ ∧ e i a) :
    ∃ q, e q S ∧ Coding e q φ := by
  let U : Set V := {x | e x S}
  have down : Down e U := fun x y xy hy => tr _ hy _ xy
  let φ' : U := ⟨φ,lvl.2.1⟩
  let X' : U := ⟨X,lvl.2.2.1⟩
  let _ : Nonempty U := ⟨φ'⟩
  obtain ⟨q,hq,read⟩ := sep 2 entryF X ![φ',X'] X'.property
  refine ⟨q,hq,codingOfAgreement c ?_⟩
  intro x y z hx hy
  constructor
  · rintro ⟨t,k,w,hw,m⟩
    obtain ⟨_,ws,ok⟩ := (read w).mp hw
    obtain ⟨a,ha,T,_,good,wT,i,hi,j,hj,b,hb,r,hij,hrb⟩ :=
      (entryReal (e := sub e U) φ' X' ⟨w,ws⟩).mp ok
    have inner := pairUp down hij
    have outer := pairUp down hrb
    obtain ⟨et,ez⟩ := (pairEquality e Z _ _ _ _ _ _ m outer).mp rfl
    obtain ⟨ex,ey⟩ := (pairEquality e Z _ _ _ _ _ _ k inner).mp et
    rw [ex,ey,ez]
    exact sound Z c ha ((goodIff down a T).mp good) i.val j.val b.val hi hj hb
      ⟨r.val,inner,w,wT,outer⟩
  · intro h
    have hz := c.2.2.2.1 x y z hx hy h
    obtain ⟨b,bφ,xb,yb⟩ := boundPair c.1 lim hx hy
    obtain ⟨a,aφ,ba,za⟩ := boundPair c.1 lim bφ hz
    have xa := c.1.2.2.2.2 x hx b bφ a aφ ⟨xb,ba⟩
    have ya := c.1.2.2.2.2 y hy b bφ a aφ ⟨yb,ba⟩
    obtain ⟨T,tx,good,agree⟩ := piece Z frag hp c lvl.1 basic aφ
    obtain ⟨t,k,w,wT,m⟩ := (agree x y z xa ya za).mpr h
    have wx := levelTransitive lvl.2 T tx w wT
    have ws := tr X X'.property w wx
    have ts := (components down ws m).1
    let a' : U := ⟨a,tr φ φ'.property a aφ⟩
    let T' : U := ⟨T,tr X X'.property T tx⟩
    refine ⟨t,k,w,(read w).mpr ⟨wx,ws,?_⟩,m⟩
    apply (entryReal (e := sub e U) φ' X' ⟨w,ws⟩).mpr
    exact ⟨a',aφ,T',tx,(goodIff down a' T').mpr good,wT,
      ⟨x,tr φ φ'.property x hx⟩,xa,⟨y,tr φ φ'.property y hy⟩,ya,
      ⟨z,tr φ φ'.property z hz⟩,za,⟨t,ts⟩,pairDown down k,pairDown down m⟩

end PartialCode

omit [Nonempty V] in
/-- The inputs here are arbitrary elements of S, including operation
codes that may have members outside the cut R. -/
theorem Presentation.intersections {S : V} (tr : Core.transSet e S)
    (sep : Presentation.Separates e S) :
    ∀ A B, e A S → e B S → ∃ C, e C S ∧ ∀ x, e x C ↔ e x A ∧ e x B := by
  intro A B ha hb
  obtain ⟨C,hc,h⟩ := sep 1 (Core.mem none (some 0)) A ![⟨B,hb⟩] ha
  refine ⟨C,hc,?_⟩
  intro x
  rw [h x]
  exact and_congr_right fun hx =>
    ⟨fun ⟨_,m⟩ => m,fun m => ⟨tr A ha x hx,m⟩⟩

/-- At the copied step, use the same ordinal code and common level
in all three constructions, and close under the operation whose
stability implies elementarity for the internal satisfaction graphs. -/
theorem buildIndexedHull (closure : DescentHullClosure.Expected.closure.{u})
    (sizes : DescentHullSizes.Expected.sizes.{u})
    (skolem : DescentHullSkolem.Expected.skolem.{u}) : IndexedHullExistence.{u} := by
  intro V _ e z o ho tree rows _ _ I p laws rep inst v H T q t D red
    i j P σ _ _ _ b k r g β A C U J γ A' Y Z' O d Q G X M N N' f π l φ F W S L K δ R u row c
  have Z : modelsZF e := fun a h => z a (Set.mem_insert_of_mem _ h)
  have tr := c.range.1
  have theory := Inheritance.copiedLocal Z ho inst red row c
  have sep := Presentation.separation c.parent tr (inst _ _ _ c.square.lower)
  have inter := Presentation.intersections tr sep
  obtain ⟨base,common⟩ := c.common
  obtain ⟨_,lt,reg,lvl⟩ := c.cut
  have incl := (compareLevels Z common.2 lvl (.inl lt)).1
  have mem := ordinalsInLevel Z tr lvl φ lt
  have lim := limitOfClosed Z ho c.closed tr common.2.1 c.inaccessible
  have basic := (Inheritance.cutClosure (W := fun x => e x S)
    (fun a b ha hb => tr a ha b hb) theory.1 lim common.2).1
  obtain ⟨code,hcode,_,coding,_⟩ := c.legal.2.2.2.2.2.2.2
  have pairing := PartialCode.pairing Z c.supplier hcode coding common tr sep basic lim
  obtain ⟨baseSize,seqSize⟩ := sizes e z o ho S φ base δ R tr c.closed theory c.inaccessible
    common.2 lt reg lvl c.segment c.target.1 c.target.2.1 incl mem pairing
  obtain ⟨op,operation,elem⟩ := skolem e z o ho S φ base δ R tr c.closed theory c.inaccessible
    common.2 lt reg lvl c.segment c.target.1 c.target.2.1 incl mem pairing I p laws rep
  obtain ⟨uR,h,hR,enum,onto⟩ := c.target.2.2.2
  obtain ⟨B,bs,br,subB,φB,uB,hB,closed,stable,size⟩ :=
    closure e z o ho S φ base δ R tr c.closed theory c.inaccessible common.2 lt reg lvl
      c.segment c.target.1 c.target.2.1 incl mem pairing inter baseSize seqSize
      op u h operation uR hR
  exact ⟨B,bs,br,closed,⟨base,common.2,subB⟩,φB,uB,⟨h,hB,enum,onto⟩,
    elem B bs br subB φB closed stable,size,pairing⟩

/-- Conditional extension of both internal history tables at every
successor step, including the collapse and its transfer certificate. -/
theorem extend_conditional (closure : DescentHullClosure.Expected.closure.{u})
    (sizes : DescentHullSizes.Expected.sizes.{u})
    (skolem : DescentHullSkolem.Expected.skolem.{u})
    (copy : InternalDescentCopy.Expected.copy.{u}) : Expected.extend.{u} :=
  reduceToIndexedHull copy (buildIndexedHull closure sizes skolem)

end PC2D1.FND06.InternalDescentHull

universe v8_closure_f73261f561703f54_u0
theorem _root_.«PC2D1».«FND06».«InternalDescentHull».«extend» : _root_.«PC2D1».«FND06».«InternalDescentHull».«Expected».«extend».{v8_closure_f73261f561703f54_u0} :=
  @_root_.«PC2D1».«FND06».«InternalDescentHull».«extend_conditional».{v8_closure_f73261f561703f54_u0} (@_root_.«PC2D1».«FND06».«DescentHullClosure».«closure».{v8_closure_f73261f561703f54_u0}) (@_root_.«PC2D1».«FND06».«DescentHullSizes».«sizes».{v8_closure_f73261f561703f54_u0}) (@_root_.«PC2D1».«FND06».«DescentHullSkolem».«skolem».{v8_closure_f73261f561703f54_u0}) (@_root_.«PC2D1».«FND06».«InternalDescentCopy».«copy».{v8_closure_f73261f561703f54_u0})
