import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenCollapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EvenBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EvenDescent
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EvenLists
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PrefixAgreement
import Batteries.Tactic.OpenPrivate

/-!
# Applying the odd supplier's extender to the even predecessor

The quotient is presented inside the root model using least-rank sets of raw
names. The supplier provides the extender graph, and the predecessor provides
the functions. Both the collapse and the count bounding the image of δ use
the root's set theory.
-/

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenCollapse
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound D01_09c2 D01_09c5
universe u
variable {M : Type u} [Nonempty M] {W : World M}
set_option maxHeartbeats 1200000
open FixedDelta

theorem restrictions (F : modelsZF W.r) {S : Iteration.Stage.{u}} {p f : S.X → M}
    (vp : View (base W) S p)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ f a = z)) :
    Restrictions (base W) S p f := by
  intro a
  obtain ⟨g,hg,eq⟩ := ExtenderTruth.Codes.restriction
    (S := fun x z => ∃ t, p t = x ∧ f t = z) F @df (p a) (by
      intro i hi
      obtain ⟨x,_,rfl⟩ := (vp.members a _).mp hi
      refine ⟨f x,⟨x,rfl,rfl⟩,?_⟩
      rintro z ⟨t,e,rfl⟩
      rw [vp.inj e])
  exact ⟨g,hg,fun x hx => (eq _ _).mpr ⟨(vp.members _ _).mpr ⟨x,hx,rfl⟩,x,rfl,rfl⟩⟩

open Iteration ExtenderTruth DomainCopy
variable {S P Y : Iteration.Stage.{u}} {s : S.X → M} {p : P.X → M} {y : Y.X → M}

theorem viewMem {p : S.X → M} (v : View (base W) S p) (a b : S.X) :
    W.r (p a) (p b) ↔ S.r a b :=
  v.mem

open EvenDescent (diagram)

theorem evaluation (e : Active S P Y) (real : RealStep (V := base W) e s p y)
    (f : Fn e.B) (b : e.B.Lg) (z : M) :
    graphValue W.r (y (e.map f.val)) (s b.val) z ↔
      y (e.repr (name e.F e.rank (f,b))) = z :=
  ((FixedDelta.evaluate real).2 f b z).trans eq_comm

theorem names (e : Active S P Y) (real : RealStep (V := base W) e s p y)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ y (e.map a) = z)) :
    Def₂ W.r (fun x z => ∃ f : Fn e.B, ∃ b : e.B.Lg,
      kuratowski W.r (p f.val) (s b.val) x ∧ y (e.repr (name e.F e.rank (f,b))) = z) := by
  intro α i k
  have d : D W.r (fun t : α → M => ∃ a b c, kuratowski W.r a b (t i) ∧
      graphOn W.r a (p e.B.cut) ∧ W.r b (s e.B.support) ∧
      (∃ u, p u = a ∧ y (e.map u) = c) ∧ graphValue W.r c b (t k)) := by
    apply D.ex
    apply D.ex
    apply D.ex
    exact (dKur (W := W) (some (some none)) (some none) (some (some (some i)))).and
      ((Codes.fnD W.r _ (p e.B.cut)).and ((dparam _ _).and ((df _ _).and (graphD _ _ _ _))))
  apply d.cong
  intro t
  have G := diagram real.parent
  constructor
  · rintro ⟨_,b,_,h,g,hb,⟨a,rfl,rfl⟩,v⟩
    obtain ⟨l,hl,rfl⟩ := (real.supplier.members _ _).mp hb
    have ga : graphOn e.B.s a e.B.cut := by
      rw [e.parent]
      exact G.rev.graph rfl rfl g
    refine ⟨⟨a,ga⟩,⟨l,by rw [e.supply]; exact hl⟩,h,?_⟩
    exact (evaluation e real _ _ _).mp v
  · rintro ⟨f,b,h,hv⟩
    refine ⟨_,_,_,h,G.graph rfl rfl ?_,(viewMem real.supplier _ _).mpr ?_,
      ⟨_,rfl,rfl⟩,(evaluation e real f b _).mpr hv⟩
    · rw [← e.parent]
      exact f.property
    · rw [← e.supply]
      exact b.property

variable (e : Active S P Y) (real : RealStep (V := base W) e s p y)

theorem edgeIff (x z : Ult e.F e.rank) :
    edge e.F e.rank x z ↔ Y.r (e.repr x) (e.repr z) :=
  e.iso (Core.mem (0 : Fin 2) 1) ![x,z]

include real in
theorem bounded {a : P.X} {x : M} (hx : W.r x (y (e.map a))) :
    ∃ f : Fn e.B, ∃ b : e.B.Lg, y (e.repr (name e.F e.rank (f,b))) = x ∧
      ∀ i, P.r (value f i) a := by
  obtain ⟨z,hz,rfl⟩ := (real.target.members _ _).mp hx
  obtain ⟨w,rfl⟩ := e.repr.surjective z
  let b : e.B.Lg := ⟨e.B.κ,e.B.lt⟩
  have h : edge e.F e.rank w (name e.F e.rank (e.const a,b)) := (edgeIff e _ _).mpr hz
  obtain ⟨g,c,rfl,hg⟩ := boundedName e.fragment e.rank e.const e.constant h
    (V := a) (by intro i; rw [e.constant]; exact fun _ => id)
  exact ⟨g,c,rfl,by rw [← e.parent]; exact hg⟩

theorem inputGraph (vp : View (base W) P p) (f : Fn e.B) :
    graphOn W.r (p f.val) (p e.B.cut) ∧
    ∀ t z, graphValue W.r (p f.val) t z → ∃ i, p (value f i) = z := by
  have gf : graphOn P.r f.val e.B.cut := by rw [← e.parent]; exact f.property
  have G := diagram vp
  refine ⟨G.graph rfl rfl gf,?_⟩
  intro t z h
  obtain ⟨a,c,_,hc,v⟩ := G.rev.val (f := p f.val) (g := f.val) rfl h
  have ha := (gf.1.1 a).mpr ⟨c,v⟩
  rw [← e.parent] at ha v
  obtain ⟨i,hi⟩ := e.B.identify.surjective ⟨a,ha⟩
  have eq : ground i = a := congrArg Subtype.val hi
  subst a
  exact ⟨i,(congrArg p ((f.property.1.2 _ ha).unique (readVal f i) v)).trans hc⟩

open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open D01_09c1

include real in
/-- Below the image of a smaller ordinal, every class has a representative
in a single set in Vδ. Bound its function graph by a subset of κ × a, then
pair that graph with a seed below the support. -/
theorem smallPairs (F : modelsZF W.r) {δ K : M} (facts : StageFacts W.r δ K)
    (hs : W.r (s e.B.support) δ) {a : P.X} (ha : W.r (p a) δ) :
    ∃ A, W.r A K ∧ ∀ x, W.r x (y (e.map a)) →
      ∃ f : Fn e.B, ∃ b : e.B.Lg, W.r (W.pair (p f.val) (s b.val)) A ∧
        y (e.repr (name e.F e.rank (f,b))) = x := by
  have hκ : W.r (p e.B.cut) (s e.B.support) := by
    rw [real.cut,viewMem real.supplier,← e.supply]
    exact e.B.lt
  have cl := facts.closed
  have hρ := facts.incl _ hs
  obtain ⟨T,ht,enclose⟩ := envelope F cl (cl.tr _ hρ _ hκ) (facts.incl _ ha)
  obtain ⟨L,hl⟩ := power F T
  obtain ⟨A,hA,put⟩ := envelope F cl (cl.pow ht hl) hρ
  refine ⟨A,hA,?_⟩
  intro x hx
  obtain ⟨f,b,eq,hf⟩ := bounded e real hx
  obtain ⟨g,hg⟩ := inputGraph e real.parent f
  have fl : W.r (p f.val) L := by
    apply (hl _).mpr
    intro z hz
    obtain ⟨i,hi,v,q⟩ := g.2 z hz
    obtain ⟨j,rfl⟩ := hg i v ⟨z,hz,q⟩
    exact enclose _ _ _ hi ((viewMem real.parent _ _).mpr (hf j)) q
  exact ⟨f,b,put _ _ _ fl ((viewMem real.supplier _ _).mpr
    (by rw [← e.supply]; exact b.property)) (W.pairs _ _),eq⟩

include real in
/-- If the image covered δ, choosing one such pair per ordinal would
inject δ into a member of Vδ. The choice graph is formed in the root. -/
theorem smallImage (Z : SetTheory.models W.r Core.ZFC)
    {δ K : M} (ini : isInitial W.r δ) (facts : StageFacts W.r δ K)
    (hs : W.r (s e.B.support) δ) {a : P.X} (ha : W.r (p a) δ)
    (df : Def₂ W.r (fun x z => ∃ w, p w = x ∧ y (e.map w) = z)) :
    ¬ setIncl W.r δ (y (e.map a)) := by
  intro inc
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨A,hA,represent⟩ := smallPairs e real F facts hs ha
  let R := fun x q => W.r q A ∧ ∃ f : Fn e.B, ∃ b : e.B.Lg,
    kuratowski W.r (p f.val) (s b.val) q ∧ y (e.repr (name e.F e.rank (f,b))) = x
  have dr : Def₂ W.r R := fun i j => (dparam j A).and (names e real df j i)
  obtain ⟨t,gt,et⟩ := Factor.Tree.select F (Z _ (.inl rfl)) δ R dr (by
    intro x hx
    obtain ⟨f,b,h,eq⟩ := represent x (inc x hx)
    exact ⟨_,h,f,b,W.pairs _ _,eq⟩)
  apply noCover F ini facts hA
  refine ⟨t,gt,fun x q h => (et x q h).1,?_⟩
  intro x z q hx hz
  obtain ⟨_,f,b,u,rfl⟩ := et _ _ hx
  obtain ⟨_,g,c,v,rfl⟩ := et _ _ hz
  have eq := ((pairExists W.r F _ _).unique (W.pairs _ _) u).trans
    ((pairExists W.r F _ _).unique v (W.pairs _ _))
  obtain ⟨i,j⟩ := W.pair_injective eq
  have ef : f = g := Subtype.ext (real.parent.inj i)
  have eb : b = c := Subtype.ext (real.supplier.inj j)
  rw [ef,eb]

include real in
theorem nondecreasing (F : modelsZF W.r)
    (df : Def₂ W.r (fun x z => ∃ w, p w = x ∧ y (e.map w) = z)) (a : P.X) :
    ¬ W.r (y (e.map a)) (p a) := by
  let R := fun x => ¬ ∃ z, (∃ w, p w = x ∧ y (e.map w) = z) ∧ W.r z x
  have d : D W.r (fun t : Unit → M => R (t ())) :=
    (D.ex ((df (some ()) none).and (D.mem _ none (some ())))).neg
  have h : ∀ x, R x := by
    apply setInduction F d
    rintro _ ih ⟨_,⟨w,rfl,rfl⟩,m⟩
    obtain ⟨v,hv,eq⟩ := (real.parent.members _ _).mp m
    apply ih _ m
    refine ⟨_,⟨v,eq,rfl⟩,(viewMem real.target _ _).mpr ?_⟩
    exact (FiniteClosure.activeElementary e (Core.mem (0 : Fin 2) 1) ![v,w]).mp hv
  exact fun m => h _ ⟨_,⟨a,rfl,rfl⟩,m⟩

open FirstOrder.Language

include real in
/-- A predecessor function into δ is bounded in the root, and the bound
belongs to the transitive predecessor. Count bounded graphs paired with
seeds in the root's Vδ. Only the supplier needs the extender graph. -/
theorem fixesDelta (Z : SetTheory.models W.r Core.ZFC)
    {d : P.X} (wd : Woodin.IsWoodin W.r (p d)) (od : isOrdSet P.r d)
    (hs : W.r (s e.B.support) (p d))
    (df : Def₂ W.r (fun x z => ∃ w, p w = x ∧ y (e.map w) = z)) :
    y (e.map d) = p d := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have ac := Z _ (.inl rfl)
  have hi := (WoodinSize.size W.r Z _ wd).1
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have H := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (H.2.2.1 _ wd.1.1).exists
  have facts := stageFacts Z hi H (drel (W := W) r) hK
  have ord (a) (oa : isOrdSet P.r a) : isOrdSet W.r (y (e.map a)) :=
    real.target.ord F ((ordinalRealize Y.r (fun _ => e.map a) ()).2.1.mp
      ((FiniteClosure.activeElementary e (Core.ordinal (0 : Fin 1)) (fun _ => a)).mp
        ((ordinalRealize P.r (fun _ => a) ()).2.1.mpr oa)))
  rcases (ordinalComparison _ F (p d) _ wd.1.1 (ord d od)).1 with lt|eq|gt
  · obtain ⟨f,b,eq,hf⟩ := bounded e real lt
    obtain ⟨gf,vals⟩ := inputGraph e real.parent f
    have kd : W.r (p e.B.cut) (p d) := wd.1.1.1 _ hs _ (by
      rw [real.cut,viewMem real.supplier,← e.supply]; exact e.B.lt)
    let _ := Core.interpret W.r
    simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
      Formula.realize_inf] at hi
    obtain ⟨inf,reg⟩ := (cofinalRealize W.r (fun _ => p d) () ()).2.2.mp hi.1.1
    obtain ⟨ini,o,ho,so⟩ := (sizeRealize W.r (fun _ => p d) () ()).2.2.2.mp inf
    obtain ⟨a,ha,into⟩ := shortSequenceBound W.r F ac (p d) o ini ho so reg _ _ kd gf
      (by
        intro t z hz
        obtain ⟨i,rfl⟩ := vals t z hz
        exact (viewMem real.parent _ _).mpr (hf i))
    obtain ⟨v,hv,rfl⟩ := (real.parent.members _ _).mp ha
    have allv (i : e.B.K) : e.B.s (value f i) v := by
      have h : graphValue P.r f.val (ground i) (value f i) := by
        rw [← e.parent]; exact readVal f i
      suffices hs : P.r (value f i) v by exact e.parent.symm ▸ hs
      obtain ⟨t,z,ht,hz,g⟩ := (diagram real.parent).val
        (f := f.val) (g := p f.val) rfl h
      apply (viewMem real.parent _ _).mp
      rw [hz]
      exact into _ _ g
    have m : Y.r (e.repr (name e.F e.rank (f,b))) (e.map v) := by
      apply (edgeIff e _ _).mp
      apply (member e.fragment e.F e.rank _ _).mpr
      apply (ExtenderTruth.memIff e.fragment e.F _ _).mpr
      apply (bigTrue e.F).mono
      intro w _
      change e.B.s (value f (w b)) (value (e.const v) _)
      rw [e.constant]
      exact allv _
    have l := (viewMem real.target _ _).mpr m
    rw [eq] at l
    exact (smallImage e real Z wd.1 facts hs ((viewMem real.parent _ _).mpr hv) df
      ((ord v (ordMember od hv)).1 _ l)).elim
  · exact eq.symm
  · exact (nondecreasing e real F df d gt).elim

/-- Definable evaluation of raw names on the transitive presentation. -/
def Evaluates (W : World M) (e : Active S P Y) (s : S.X → M) (p : P.X → M) (y : Y.X → M) :=
  ∃ R, Def₂ W.r R ∧ ∀ (f : Fn e.B) (b : e.B.Lg) z,
    R (W.pair (p f.val) (s b.val)) z ↔ y (e.repr (name e.F e.rank (f,b))) = z

/-- The identity representatives have the right predecessors. Definable
induction in the root identifies their collapsed values with the seeds. -/
theorem seedsFixed (F : modelsZF W.r) (vs : View (base W) S s) (vy : View (base W) Y y)
    (ev : Evaluates W e s p y) (I : Fn e.B) (hi : ∀ i, value I i = ground i) :
    ∀ b : e.B.Lg, y (e.repr (name e.F e.rank (I,b))) = s b.val := by
  obtain ⟨R,dr,hr⟩ := ev
  let L := fun x => R (W.pair (p I.val) x) x
  have d : D W.r (fun t : Unit → M => L (t ())) := by
    have dp : D W.r (fun t : Option Unit → M => t none = W.pair (p I.val) (t (some ()))) :=
      (dpair F (0 : Fin 3) 1 2).sub ![.inr (p I.val),.inl (some ()),.inl none]
    have t : D W.r (fun s : Unit → M => ∃ q, q = W.pair (p I.val) (s ()) ∧ R q (s ())) := by
      apply D.ex
      exact dp.and (dr none (some ()))
    exact t.cong fun _ => by simp [L]
  have h : ∀ x, W.r x (s e.B.support) → L x := by
    apply setInduction F (P := fun x => W.r x (s e.B.support) → L x) ((dparam _ _).imp d)
    intro x ih hx
    obtain ⟨a,ha,rfl⟩ := (vs.members _ _).mp hx
    rw [← e.supply] at ha
    let b : e.B.Lg := ⟨a,ha⟩
    apply (hr I b _).mpr
    have prev (c : e.B.Lg) (hc : e.B.r c.val a) :
        y (e.repr (name e.F e.rank (I,c))) = s c.val :=
      (hr I c _).mp (ih _ ((viewMem vs _ _).mpr (by rw [← e.supply]; exact hc))
        ((viewMem vs _ _).mpr (by rw [← e.supply]; exact c.property)))
    have pred := SeedOrdinal.predecessors e.fragment e.F e.rank I hi b
    apply setExt F
    intro z
    constructor
    · intro hz
      obtain ⟨t,ht,rfl⟩ := (vy.members _ _).mp hz
      obtain ⟨w,rfl⟩ := e.repr.surjective t
      obtain ⟨c,hc,rfl⟩ := (pred _).mp ((edgeIff e _ _).mpr ht)
      rw [prev c hc,viewMem vs,← e.supply]
      exact hc
    · intro hz
      obtain ⟨c,hc,rfl⟩ := (vs.members _ _).mp hz
      rw [← e.supply] at hc
      let t : e.B.Lg := ⟨c,SeedOrdinal.transitive e.B.large.ord _ ha _ hc⟩
      exact (vy.members _ _).mpr ⟨_,(edgeIff e _ _).mp ((pred _).mpr ⟨t,hc,rfl⟩),prev t hc⟩
  intro b
  exact (hr I b _).mp (h _ ((viewMem vs _ _).mpr (by rw [← e.supply]; exact b.property)))

open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem constantGraph (vp : View (base W) P p) (a : P.X) :
    graphOn W.r (p (e.const a).val) (p e.B.cut) ∧
    ∀ t, W.r t (p e.B.cut) → graphValue W.r (p (e.const a).val) t (p a) := by
  have G := diagram vp
  refine ⟨G.graph rfl rfl (by rw [← e.parent]; exact (e.const a).property),?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := (vp.members _ _).mp ht
  rw [← e.parent] at hx
  obtain ⟨i,hi⟩ := e.B.identify.surjective ⟨x,hx⟩
  have ex : ground i = x := congrArg Subtype.val hi
  subst x
  have gv : graphValue P.r (e.const a).val (ground i) a := by
    rw [← e.parent]
    simpa only [e.constant] using readVal (e.const a) i
  obtain ⟨v,z,hv,hz,g⟩ := G.val (g := p (e.const a).val) rfl gv
  rw [hv,hz]
  exact g

theorem mapDef (F : modelsZF W.r) (vp : View (base W) P p)
    (dom : D W.r (fun t : Unit → M => ∃ a, p a = t ()))
    (ev : Evaluates W e s p y) :
    Def₂ W.r (fun x z => ∃ w, p w = x ∧ y (e.map w) = z) := by
  obtain ⟨R,dr,hr⟩ := ev
  intro α i j
  have dp {β : Type} (a b : β) : D W.r (fun t => t b = W.pair (t a) (s e.B.κ)) :=
    (dpair F (0 : Fin 3) 1 2).sub ![.inl a,.inr (s e.B.κ),.inl b]
  have d : D W.r (fun t : α → M => (∃ a, p a = t i) ∧ ∃ f q,
      graphOn W.r f (p e.B.cut) ∧
      (∀ u, W.r u (p e.B.cut) → graphValue W.r f u (t i)) ∧
      q = W.pair f (s e.B.κ) ∧ R q (t j)) := by
    apply D.and (dom.sub (fun _ => .inl i))
    apply D.ex
    apply D.ex
    apply D.and (Codes.fnD W.r _ (p e.B.cut))
    apply D.and
    · apply D.all
      exact (dparam _ _).imp (graphD _ _ _ _)
    exact (dp _ _).and (dr _ _)
  apply d.cong
  intro t
  let k : e.B.Lg := ⟨e.B.κ,e.B.lt⟩
  constructor
  · rintro ⟨⟨a,ha⟩,f,_,g,h,rfl,r⟩
    obtain ⟨gc,hc⟩ := constantGraph e vp a
    have eq : f = p (e.const a).val := by
      apply graphExt F g gc
      intro u z
      rw [← ha] at h
      constructor
      · intro v
        have hu := (g.1.1 u).mpr ⟨_,v⟩
        rw [(g.1.2 u hu).unique v (h u hu)]
        exact hc u hu
      · intro v
        have hu := (gc.1.1 u).mpr ⟨_,v⟩
        rw [(gc.1.2 u hu).unique v (hc u hu)]
        exact h u hu
    subst f
    exact ⟨a,ha,(hr _ k _).mp r⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨gc,hc⟩ := constantGraph e vp a
    exact ⟨⟨a,ha⟩,_,_,gc,ha ▸ hc,rfl,(hr (e.const a) k _).mpr h⟩

theorem rangeDef (F : modelsZF W.r) (vp : View (base W) P p) (vs : View (base W) S s)
    (dom : D W.r (fun t : Unit → M => ∃ a, p a = t ()))
    (ev : Evaluates W e s p y) :
    D W.r (fun t : Unit → M => ∃ w, y w = t ()) := by
  obtain ⟨R,dr,hr⟩ := ev
  have d : D W.r (fun t : Unit → M => ∃ f b q, (∃ a, p a = f) ∧
      graphOn W.r f (p e.B.cut) ∧ W.r b (s e.B.support) ∧
      q = W.pair f b ∧ R q (t ())) := by
    apply D.ex
    apply D.ex
    apply D.ex
    exact (dom.sub (fun _ => .inl (some (some none)))).and
      ((Codes.fnD W.r _ (p e.B.cut)).and ((dparam _ _).and ((dpair F _ _ _).and (dr _ _))))
  apply d.cong
  intro t
  constructor
  · rintro ⟨_,b,_,⟨a,rfl⟩,g,hb,rfl,h⟩
    obtain ⟨c,hc,rfl⟩ := (vs.members _ _).mp hb
    have ga : graphOn e.B.s a e.B.cut := by
      rw [e.parent]
      exact (diagram vp).rev.graph rfl rfl g
    rw [← e.supply] at hc
    exact ⟨_,(hr ⟨a,ga⟩ ⟨c,hc⟩ _).mp h⟩
  · rintro ⟨w,hw⟩
    obtain ⟨⟨_,⟨f,b⟩,rfl⟩,rfl⟩ := e.repr.surjective w
    refine ⟨_,_,_,⟨f.val,rfl⟩,(diagram vp).graph rfl rfl ?_,
      (viewMem vs _ _).mpr ?_,rfl,(hr f b _).mpr hw⟩
    · rw [← e.parent]; exact f.property
    · rw [← e.supply]; exact b.property

open EvenRound
section Prepared
variable {T : Data M} {n : ℕ} {D : ThroughOdd W T n}
    {U : World (D.t.M (2*n)).X} {V : World (D.t.M (2*n+1)).X}
    {κ : (D.t.M (2*n)).X} {g : Over V}
    (C : EvenBase.Prepared D U V κ g)

/-- A constant rank suffices for the external quotient. The actual codes
in the ambient model use its rank hierarchy in `Raw.collapse`. -/
noncomputable def nextStage : Iteration.Stage.{u} :=
  ⟨Ult C.F (fun _ => (0 : Ordinal.{u})),
    ⟨name C.F _ ((ExtenderTruth.constant C.fragment κ).choose,⟨C.B.κ,C.B.lt⟩)⟩,
    edge C.F _⟩

noncomputable def action : Active (D.t.M (2*n+1)) (D.t.M (2*n)) (nextStage C) where
  B := C.B
  supply := C.supply
  parent := C.parent
  agree := C.agree
  E := C.G
  F := C.F
  uses := C.uses
  fragment := C.fragment
  rank := fun _ => 0
  repr := Equiv.refl _
  iso := fun _ _ => Iff.rfl
  const := fun x => (ExtenderTruth.constant C.fragment x).choose
  constant := fun x => (ExtenderTruth.constant C.fragment x).choose_spec

def HasCollapse : Prop :=
  ∃ y : (nextStage C).X → M, View (base W) (nextStage C) y ∧
    Evaluates W (action C) (D.p (2*n+1)) (D.p (2*n)) y

end Prepared

open D01_09b1.Internal
open private two extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- Collapse a definable set-like chart using foundation for internal sets of codes. -/
theorem collapseChart (F : modelsZF W.r) (G : modelsZF Y.r)
    (C : Chart W.r Y) (wf : Founded C) :
    ∃ y : Y.X → M, View (base W) Y y ∧ ∃ R, Def₂ W.r R ∧
      ∀ a z, R (C.code a) z ↔ y a = z := by
  obtain ⟨n,r,v,hr⟩ := D.binary
    (R := fun x z => ∃ a b, C.code a = x ∧ C.code b = z ∧ Y.r a b) (C.mem true false)
  let d : ClassRec.Dom n := Core.exist r
  let pt := ClassRec.point W.r d v
  let rel := instanceRel W.r r v
  have domain (x) : pt x ↔ ∃ a, C.code a = x := by
    let _ := Core.interpret W.r
    have e : pt x ↔ ∃ z, rel x z := existClause _ _
    rw [e]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨a,_,ha,_⟩ := (hr _ _).mp hz
      exact ⟨a,ha⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,hb⟩ := two G a a
      exact ⟨_,(hr _ _).mpr ⟨a,b,rfl,rfl,(hb a).mpr (.inl rfl)⟩⟩
  have atCode (a) := (domain _).mpr ⟨a,rfl⟩
  have mem (a b) : rel (C.code a) (C.code b) ↔ Y.r a b := by
    refine (hr _ _).trans ⟨?_,fun h => ⟨a,b,rfl,rfl,h⟩⟩
    rintro ⟨x,z,i,j,h⟩
    rwa [← C.inj i,← C.inj j]
  have like : ClassRec.setLikeRel W.r d r v := by
    intro x hx
    obtain ⟨a,rfl⟩ := (domain x).mp hx
    obtain ⟨A,hA⟩ := C.setLike a
    refine ⟨A,fun z => (hA z).trans ⟨?_,?_⟩⟩
    · rintro ⟨b,m,rfl⟩
      exact ⟨atCode b,(mem b a).mpr m⟩
    · rintro ⟨hz,m⟩
      obtain ⟨b,rfl⟩ := (domain z).mp hz
      exact ⟨b,(mem b a).mp m,rfl⟩
  have foundation : ClassRec.wellFoundedSets W.r d r v := by
    rintro A sub ⟨x,hx⟩
    have sc := fun z hz => (domain z).mp (sub z hz)
    obtain ⟨a,rfl⟩ := sc x hx
    obtain ⟨b,hb,minimal⟩ := wf A sc ⟨a,hx⟩
    refine ⟨_,hb,?_⟩
    rintro z hz ⟨_,m⟩
    obtain ⟨c,rfl⟩ := sc z hz
    exact minimal c hz ((mem c b).mp m)
  have ext : Collapse.extensional pt rel := by
    intro x hx z hz same
    obtain ⟨a,rfl⟩ := (domain x).mp hx
    obtain ⟨b,rfl⟩ := (domain z).mp hz
    exact congrArg C.code (extSet G fun t =>
      (mem t a).symm.trans ((same _ (atCode t)).trans (mem t b)))
  obtain ⟨_,q,h⟩ := Mostowski.classes.{u} d r
  obtain ⟨iso,_,_⟩ := h W.r F v like foundation ext
  choose y hy using fun x => (iso.2.2.1 _ (atCode x)).exists
  have val (a z) : instanceRel W.r q v (C.code a) z ↔ y a = z :=
    ⟨(iso.2.2.1 _ (atCode a)).unique (hy a),fun e => e ▸ hy a⟩
  have eq (a b) : Y.r a b ↔ W.r (y a) (y b) :=
    (mem a b).symm.trans (iso.2.2.2.2.2 _ _ _ _ (hy a) (hy b))
  refine ⟨y,⟨fun a b e => C.inj (iso.2.2.2.2.1 _ _ _ (hy a) ((val b _).mpr e.symm)),?_⟩,
    instanceRel W.r q v,?_,val⟩
  · intro a z
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := (iso.2.2.2.1 z).mp (iso.1 _ ((iso.2.2.2.1 _).mpr ⟨_,hy a⟩) z hz)
      obtain ⟨b,rfl⟩ := (domain _).mp (iso.2.1 _ _ hx)
      have ez := (val b z).mp hx
      exact ⟨b,(eq _ _).mpr (by rwa [ez]),ez⟩
    · rintro ⟨b,m,rfl⟩
      exact (eq b a).mp m
  · intro α i j
    refine ⟨_,inferInstance,q,fun k => k.elim (.inl j) (fun l => l.elim (.inl i) (Sum.inr ∘ v)),?_⟩
    intro s
    unfold instanceRel JointFoundations.FND02.satisfies
    apply iff_of_eq
    congr 1
    funext k
    rcases k with _|(_|k) <;> rfl

namespace Raw
open ExtenderTruth.Codes
open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {A : Type u} (key : A → M) (val : A → Y.X)

def sameClass (x z : M) := ∃ a b, key a = x ∧ key b = z ∧ val a = val b
def below (x z : M) := ∃ a b, key a = x ∧ key b = z ∧ Y.r (val a) (val b)
def minimal (r : M → M → Prop) :=
  ∀ L, (∀ x, r x L → ∃ a, key a = x) → (∃ x, r x L) →
    ∃ x, r x L ∧ ∀ z, r z L → ¬ below (Y := Y) key val z x
def boundedBySet (r : M → M → Prop) :=
  ∀ a, ∃ L, ∀ b, Y.r b (val a) → ∃ c, val c = b ∧ r (key c) L
def fiberAt (b : Y.X) (x : M) := ∃ c, key c = x ∧ val c = b

variable (inj : Function.Injective key) (onto : Function.Surjective val)
    (de : Def₂ W.r (sameClass (Y := Y) key val))
    (dm : Def₂ W.r (below (Y := Y) key val))

include inj in
omit [Nonempty M] in
theorem fiberEq (a) : sameClass (Y := Y) key val (key a) = fiberAt (Y := Y) key val (val a) := by
  funext x
  apply propext
  constructor
  · rintro ⟨c,b,eq,h,g⟩
    exact ⟨b,h,g.symm.trans (congrArg val (inj eq))⟩
  · rintro ⟨b,h,g⟩
    exact ⟨a,b,rfl,h,g.symm⟩

include inj onto de dm in
/-- Use the set of least-rank names in each fiber as its Scott code.
Taking the union of an internal set of codes reduces its foundation
condition to the one for raw names. -/
theorem collapse (F : modelsZF W.r) (G : modelsZF Y.r)
    (small : boundedBySet (Y := Y) key val W.r) (wf : minimal (Y := Y) key val W.r) :
    ∃ y : Y.X → M, View (base W) Y y ∧ ∃ R, Def₂ W.r R ∧
      ∀ a z, R (key a) z ↔ y (val a) = z := by
  obtain ⟨R,T,H,dR⟩ := hierarchyExists F
  let fiber := fiberAt (Y := Y) key val
  have eq := fiberEq (Y := Y) key val inj
  have total (b) : ∃! L, minimalSet W.r R (fiber b) L := by
    obtain ⟨a,rfl⟩ := onto b
    apply minimalExists F H @dR
    · unfold fiber
      rw [← eq]
      exact (de true false).sub (fun i => if i then .inr (key a) else .inl ())
    · exact ⟨_,a,rfl,rfl⟩
  choose c hc using fun b => (total b).exists
  let S := fun x => minimalSet W.r R (sameClass (Y := Y) key val x)
  have ds : Def₂ W.r S := minimalD (S := sameClass (Y := Y) key val) (R := R) @de @dR
  have sc (a z) : S (key a) z ↔ z = c (val a) := by
    unfold S
    rw [eq]
    exact ⟨fun h => (total _).unique h (hc _),fun e => e.symm ▸ hc _⟩
  have ne (b) : ∃ x, W.r x (c b) := by
    obtain ⟨_,⟨_,⟨x,h,hx⟩,_⟩,e⟩ := hc b
    exact ⟨x,(e x).mpr ⟨h,hx⟩⟩
  have rep (b x) (hx : W.r x (c b)) : fiber b x := by
    obtain ⟨_,_,e⟩ := hc b
    exact ((e _).mp hx).1
  have ci : Function.Injective c := by
    intro a b h
    obtain ⟨x,hx⟩ := ne a
    obtain ⟨i,hi,rfl⟩ := rep a x hx
    rw [h] at hx
    obtain ⟨j,hj,rfl⟩ := rep b x hx
    exact congrArg val (inj (hi.trans hj.symm))
  have dom : D W.r (fun t : Unit → M => ∃ b, c b = t ()) := by
    have d : D W.r (fun t : Unit → M => ∃ x, sameClass (Y := Y) key val x x ∧ S x (t ())) := by
      apply D.ex
      exact (de none none).and (ds _ _)
    apply d.cong
    intro t
    constructor
    · rintro ⟨_,⟨a,_,rfl,_⟩,h⟩
      exact ⟨_,((sc a _).mp h).symm⟩
    · rintro ⟨b,h⟩
      obtain ⟨a,rfl⟩ := onto b
      exact ⟨_,⟨a,a,rfl,rfl,rfl⟩,(sc a _).mpr h.symm⟩
  have mem : Def₂ W.r (fun x z => ∃ a b, c a = x ∧ c b = z ∧ Y.r a b) := by
    intro α i j
    have d : D W.r (fun t : α → M => ∃ x z, below (Y := Y) key val x z ∧
        S x (t i) ∧ S z (t j)) := by
      apply D.ex
      apply D.ex
      exact (dm _ _).and ((ds _ _).and (ds _ _))
    apply d.cong
    intro t
    constructor
    · rintro ⟨_,_,⟨a,b,rfl,rfl,m⟩,h,k⟩
      exact ⟨_,_,((sc a _).mp h).symm,((sc b _).mp k).symm,m⟩
    · rintro ⟨a,b,h,k,m⟩
      obtain ⟨u,rfl⟩ := onto a
      obtain ⟨v,rfl⟩ := onto b
      exact ⟨_,_,⟨u,v,rfl,rfl,m⟩,(sc u _).mpr h.symm,(sc v _).mpr k.symm⟩
  have sl (b) : ∃ L, ∀ z, W.r z L ↔ ∃ a, Y.r a b ∧ c a = z := by
    obtain ⟨u,rfl⟩ := onto b
    obtain ⟨L,hL⟩ := small u
    obtain ⟨A,hA⟩ := Factor.Tree.subset F L (fun x => below (Y := Y) key val x (key u))
      ((dm true false).sub (fun i => if i then .inl () else .inr (key u)))
    obtain ⟨f,_,hf⟩ := restriction (S := S) F @ds A (by
      intro x hx
      obtain ⟨_,a,_,rfl,_⟩ := (hA x).mp hx
      exact ⟨_,(sc a _).mpr rfl,fun z => (sc a z).mp⟩)
    obtain ⟨B,hB⟩ := (existsRange _ F f).exists
    refine ⟨B,fun z => (hB z).trans ⟨?_,?_⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨m,h⟩ := (hf _ _).mp hx
      obtain ⟨_,a,b,rfl,k,l⟩ := (hA x).mp m
      exact ⟨_,inj k ▸ l,((sc a _).mp h).symm⟩
    · rintro ⟨a,m,rfl⟩
      obtain ⟨w,rfl,hw⟩ := hL a m
      exact ⟨_,(hf _ _).mpr ⟨(hA _).mpr ⟨hw,w,u,rfl,rfl,m⟩,(sc w _).mpr rfl⟩⟩
  let C : Chart W.r Y := ⟨c,ci,dom,mem,sl⟩
  have found : Founded C := by
    rintro L sub ⟨b,hb⟩
    obtain ⟨A,hA⟩ := unionSet F L
    have raw (x) (hx : W.r x A) : ∃ a, key a = x := by
      obtain ⟨z,hz,h⟩ := (hA x).mp hx
      obtain ⟨a,rfl⟩ := sub z hz
      obtain ⟨w,k,_⟩ := rep a x h
      exact ⟨w,k⟩
    obtain ⟨q,hq⟩ := ne b
    obtain ⟨x,hx,least⟩ := wf A raw ⟨q,(hA _).mpr ⟨_,hb,hq⟩⟩
    obtain ⟨z,hz,h⟩ := (hA x).mp hx
    obtain ⟨a,rfl⟩ := sub z hz
    obtain ⟨w,rfl,hw⟩ := rep a x h
    refine ⟨a,hz,?_⟩
    intro t ht m
    obtain ⟨p,hp⟩ := ne t
    obtain ⟨l,rfl,hl⟩ := rep t p hp
    exact least _ ((hA _).mpr ⟨_,ht,hp⟩) ⟨l,w,rfl,rfl,by rwa [hl,hw]⟩
  obtain ⟨y,vy,Q,dq,hq⟩ := collapseChart F G C found
  refine ⟨y,vy,fun x z => ∃ w, S x w ∧ Q w z,?_,?_⟩
  · intro α i j
    apply D.ex
    exact (ds _ _).and (dq _ _)
  · intro a z
    simp only [sc,exists_eq_left]
    exact hq _ _
end Raw

abbrev key (W : World M) (e : Active S P Y) (s : S.X → M) (p : P.X → M) (x : Rep e.B) :=
  EvenDescent.raw W s p x

def output (e : Active S P Y) (x : Rep e.B) := e.repr (name e.F e.rank x)

/-- A transitive set containing the function also contains all members
of its values. Use it to bound representatives of every predecessor. -/
theorem predecessorBound (F : modelsZF W.r) (G : modelsZF P.r)
    (vp : View (base W) P p) (vs : View (base W) S s) :
    Raw.boundedBySet (Y := Y) (key W e s p) (output e) W.r := by
  rintro ⟨f,b⟩
  obtain ⟨_,V,_,_,tr,hf,_⟩ := singletonClosure P.r G f.val
  obtain ⟨T,hT⟩ := (existsProduct _ F (p e.B.cut) (p V)).exists
  obtain ⟨L,hL⟩ := power F T
  obtain ⟨A,hA⟩ := (existsProduct _ F L (s e.B.support)).exists
  refine ⟨A,?_⟩
  intro z hz
  obtain ⟨w,rfl⟩ := e.repr.surjective z
  have m : edge e.F e.rank w (name e.F e.rank (f,b)) := (edgeIff e _ _).mpr hz
  have sub (i) : Sub e.B.s (value f i) V := by
    have g : graphValue P.r f.val (ground i) (value f i) := by
      rw [← e.parent]; exact readVal f i
    obtain ⟨q,hq,_,_,d,hd,pair⟩ := g
    have hv := tr _ (tr _ (tr _ hf _ hq) _ ((pair d).mpr (.inr rfl))) _ ((hd _).mpr (.inr rfl))
    intro a h
    rw [e.parent] at h ⊢
    exact tr _ hv _ h
  obtain ⟨g,c,rfl,hg⟩ := boundedName e.fragment e.rank e.const e.constant m sub
  refine ⟨(g,c),rfl,(hA _).mpr ⟨_,(hL (p g.val)).mpr ?_,_,
    (viewMem vs _ _).mpr (by rw [← e.supply]; exact c.property),W.pairs _ _⟩⟩
  obtain ⟨gg,gv⟩ := inputGraph e vp g
  intro x hx
  obtain ⟨t,ht,v,q⟩ := gg.2 x hx
  obtain ⟨j,rfl⟩ := gv t v ⟨x,hx,q⟩
  exact (hT x).mpr ⟨_,ht,_,(viewMem vp _ _).mpr (by rw [← e.parent]; exact hg j),q⟩

theorem realizeRaw (F : modelsZF W.r) (G : modelsZF P.r) (J : modelsZF Y.r)
    (vp : View (base W) P p) (vs : View (base W) S s)
    (de : Def₂ W.r (Raw.sameClass (Y := Y) (key W e s p) (output e)))
    (dm : Def₂ W.r (Raw.below (Y := Y) (key W e s p) (output e)))
    (wf : Raw.minimal (Y := Y) (key W e s p) (output e) W.r) :
    ∃ y : Y.X → M, View (base W) Y y ∧ Evaluates W e s p y := by
  have inj : Function.Injective (key W e s p) := by
    intro x z h
    obtain ⟨i,j⟩ := W.pair_injective h
    exact Prod.ext (Subtype.ext (vp.inj i)) (Subtype.ext (vs.inj j))
  have onto : Function.Surjective (output e) := by
    intro x
    obtain ⟨⟨_,a,rfl⟩,rfl⟩ := e.repr.surjective x
    exact ⟨a,rfl⟩
  obtain ⟨y,vy,R,d,h⟩ := Raw.collapse (Y := Y) _ _ inj onto de dm F J
    (predecessorBound e F G vp vs) wf
  exact ⟨y,vy,R,d,fun f b => h (f,b)⟩

namespace Tests
open ExtenderTruth.Codes

theorem graph (e : Active S P Y) : Graph e.F e.E.graph := by
  constructor
  · intro X
    let A : (ChangeBase.supplier e.B).Input := ⟨X.val,(e.agree _).mp X.property⟩
    obtain ⟨x,d,hx,hd,g⟩ := e.E.codes.1 A
    exact ⟨x,d,hx,by rw [e.uses X A rfl]; exact hd,g⟩
  · intro q h
    obtain ⟨A,x,d,hx,hd,g⟩ := e.E.codes.2 q h
    let X : e.B.Input := ⟨A.val,(e.agree _).mpr A.property⟩
    exact ⟨X,x,d,hx,by rw [e.uses X A rfl]; exact hd,g⟩

theorem gv (vp : View (base W) P p) (f x z : P.X) :
    graphValue W.r (p f) (p x) (p z) ↔ graphValue P.r f x z :=
  EvenBase.vg vp

theorem hitView (vs : View (base W) S s) (h a b d : S.X) :
    hit W.r (s h) (s a) (s b) (s d) ↔ hit S.r h a b d := by
  constructor
  · rintro ⟨z,⟨q,k,g⟩,m⟩
    obtain ⟨t,ht,rfl⟩ := (vs.members _ _).mp m
    obtain ⟨c,_,hc,_,g'⟩ := (diagram vs).rev.val (g := h) rfl g
    change s c = q at hc
    subst q
    obtain ⟨i,j,u,v,r⟩ := (diagram vs).rev.pair (q := c) rfl k
    exact ⟨t,⟨c,by rwa [← vs.inj u,← vs.inj v],(gv vs _ _ _).mp g⟩,ht⟩
  · rintro ⟨z,⟨q,k,g⟩,m⟩
    obtain ⟨i,j,u,v,r⟩ := (diagram vs).pair (q := s q) rfl k
    exact ⟨_,⟨_,by rw [u,v]; exact r,(gv vs _ _ _).mpr g⟩,(viewMem vs _ _).mpr m⟩

def check (r A : M → M → Prop) (κ h g f a k b : M) :=
  ∃ x d, graphValue r g x d ∧ hit r h a b d ∧
    ∀ i, r i κ → ∀ j, r j κ →
      (hit r h i j x ↔ ∃ y z, graphValue r f i y ∧ graphValue r k j z ∧ A y z)

theorem checkD {r A : M → M → Prop} (d : Def₂ r A) (κ h g : M)
    {α : Type} (f a k b : α) :
    D r (fun t => check r A κ h g (t f) (t a) (t k) (t b)) := by
  unfold check hit
  repeat' first | apply joinD | apply D.mem | apply memC | apply graphD | apply graphC | apply d | apply D.ex | apply D.all | apply D.and | apply D.imp | apply iffD

variable (vp : View (base W) P p) (vs : View (base W) S s)
    (coord : ∀ i : e.B.K, p (ground i) = s i.val)
    (A : M → M → Prop) (B : P.X → P.X → Prop) (ab : ∀ x z, A (p x) (p z) ↔ B x z)
    {h : S.X} (hc : ∀ x y z, join e.B.r h x y z ↔
      ∃ a b : e.B.Lg, a.val = x ∧ b.val = y ∧ (e.B.large.pair a b).val = z)

include vp coord in
theorem valueAt (f : Fn e.B) (i : e.B.K) (z) :
    graphValue W.r (p f.val) (s i.val) z ↔ p (value f i) = z := by
  have g := (inputGraph e vp f).1
  have u : graphValue W.r (p f.val) (s i.val) (p (value f i)) := by
    rw [← coord,gv vp,← e.parent]
    exact readVal f i
  exact ⟨fun v => (g.1.2 _ ((g.1.1 _).mpr ⟨_,u⟩)).unique u v,fun l => l ▸ u⟩

include vp vs coord ab hc in
theorem input (f k : Fn e.B) {x} {X : e.B.Input} (hx : Names x X.val) :
    (∀ i, W.r i (s e.B.κ) → ∀ j, W.r j (s e.B.κ) →
      (hit W.r (s h) i j (s x) ↔ ∃ y z, graphValue W.r (p f.val) i y ∧
        graphValue W.r (p k.val) j z ∧ A y z)) ↔
    ∀ t : Fin 2 → e.B.K, B (value f (t 0)) (value k (t 1)) ↔
      PreExtender.tuple e.B.small.pair 1 t ∈ X.val := by
  have ev (i j : e.B.K) :
      (∃ y z, graphValue W.r (p f.val) (s i.val) y ∧
        graphValue W.r (p k.val) (s j.val) z ∧ A y z) ↔ B (value f i) (value k j) := by
    simp only [valueAt e vp coord]
    exact ⟨by rintro ⟨_,_,rfl,rfl,l⟩; exact (ab _ _).mp l,fun l => ⟨_,_,rfl,rfl,(ab _ _).mpr l⟩⟩
  have code (i j : e.B.K) :
      hit W.r (s h) (s i.val) (s j.val) (s x) ↔ e.B.small.pair i j ∈ X.val := by
    rw [hitView vs,← e.supply,← hx.2,e.B.restrictPair]
    exact hitReal hc (e.B.lift i) (e.B.lift j) x
  constructor
  · intro l t
    have m (i : e.B.K) := (viewMem vs _ _).mpr (show S.r i.val e.B.κ by
      rw [← e.supply]; exact i.property)
    exact (ev _ _).symm.trans ((l _ (m (t 0)) _ (m (t 1))).symm.trans (code _ _))
  · intro l i hi j hj
    obtain ⟨a,ha,rfl⟩ := (vs.members _ _).mp hi
    obtain ⟨b,hb,rfl⟩ := (vs.members _ _).mp hj
    rw [← e.supply] at ha hb
    exact (code ⟨a,ha⟩ ⟨b,hb⟩).trans
      ((l ![⟨a,ha⟩,⟨b,hb⟩]).symm.trans (ev ⟨a,ha⟩ ⟨b,hb⟩).symm)

include vp vs coord ab hc in
theorem test (G : modelsZF S.r) (a b : Rep e.B) :
    check W.r A (s e.B.κ) (s h) (s e.E.graph) (p a.1.val) (s a.2.val)
      (p b.1.val) (s b.2.val) ↔ atom e.F B a b := by
  have hd (d) : hit W.r (s h) (s a.2.val) (s b.2.val) (s d) ↔
      e.B.r (e.B.large.pair a.2 b.2).val d := by
    rw [hitView vs,← e.supply]
    exact hitReal hc a.2 b.2 d
  have read {x} {X : e.B.Input} (hx : Names x X.val) := input e vp vs coord A B ab hc a.1 b.1 hx
  constructor
  · rintro ⟨x,d,g,k,t⟩
    obtain ⟨i,j,hi,hj,q⟩ := (diagram vs).rev.val (g := e.E.graph) rfl g
    change s i = x at hi
    change s j = d at hj
    subst x d
    obtain ⟨u,hu,eq⟩ := q
    obtain ⟨X,v,w,hv,hw,pair⟩ := (graph e).2 u (by rw [e.supply]; exact hu)
    rw [e.supply] at pair
    obtain ⟨rfl,rfl⟩ := (pairEquality _ G _ _ _ _ _ _ eq pair).mp rfl
    exact ⟨_,⟨X,(read hv).mp t,fun _ => Iff.rfl⟩,(hw.2 _).mp ((hd _).mp k)⟩
  · rintro ⟨_,⟨X,l,w⟩,ok⟩
    obtain ⟨x,d,hx,hz,g⟩ := (graph e).1 X
    refine ⟨_,_,(gv vs _ _ _).mpr ?_,(hd d).mpr ((hz.2 _).mpr ((w _).mp ok)),(read hx).mpr l⟩
    rw [← e.supply]
    exact g

theorem defined (F : modelsZF W.r) (G : modelsZF S.r)
    (vp : View (base W) P p) (vs : View (base W) S s)
    (dom : D W.r (fun t : Unit → M => ∃ a, p a = t ()))
    (coord : ∀ i : e.B.K, p (ground i) = s i.val)
    (A : M → M → Prop) (B : P.X → P.X → Prop) (ab : ∀ x z, A (p x) (p z) ↔ B x z)
    (da : Def₂ W.r A) :
    Def₂ W.r (fun x z => ∃ a b : Rep e.B, key W e s p a = x ∧ key W e s p b = z ∧
      atom e.F B a b) := by
  obtain ⟨h,hc⟩ := coding (B := e.B) (by rw [e.supply]; exact G)
  have dc {α : Type} (i : α) : D W.r (fun t => ∃ a, p a = t i) :=
    dom.sub (fun _ => .inl i)
  intro α i j
  have d : D W.r (fun t : α → M => ∃ f a k b,
      (∃ u, p u = f) ∧ graphOn W.r f (p e.B.cut) ∧ W.r a (s e.B.support) ∧ t i = W.pair f a ∧
      (∃ v, p v = k) ∧ graphOn W.r k (p e.B.cut) ∧ W.r b (s e.B.support) ∧ t j = W.pair k b ∧
      check W.r A (s e.B.κ) (s h) (s e.E.graph) f a k b) := by
    repeat' first | apply dc | apply fnD | apply memC | apply dpair F | apply checkD da | apply D.and | apply D.ex
  apply d.cong
  intro t
  have g (x) : graphOn W.r (p x) (p e.B.cut) ↔ graphOn e.B.s x e.B.cut := by
    rw [e.parent]
    exact ⟨(diagram vp).rev.graph rfl rfl,(diagram vp).graph rfl rfl⟩
  have m (x) : W.r (s x) (s e.B.support) ↔ e.B.r x e.B.support := by
    rw [viewMem vs,e.supply]
  constructor
  · rintro ⟨_,a,_,b,⟨u,rfl⟩,gu,ha,eq,⟨v,rfl⟩,gv,hb,eq',r⟩
    obtain ⟨x,_,rfl⟩ := (vs.members _ _).mp ha
    obtain ⟨z,_,rfl⟩ := (vs.members _ _).mp hb
    exact ⟨(⟨u,(g _).mp gu⟩,⟨x,(m _).mp ha⟩),(⟨v,(g _).mp gv⟩,⟨z,(m _).mp hb⟩),
      eq.symm,eq'.symm,(test e vp vs coord A B ab hc G _ _).mp r⟩
  · rintro ⟨a,b,eq,eq',r⟩
    exact ⟨_,_,_,_,⟨_,rfl⟩,(g _).mpr a.1.property,(m _).mpr a.2.property,eq.symm,
      ⟨_,rfl⟩,(g _).mpr b.1.property,(m _).mpr b.2.property,eq'.symm,
      (test e vp vs coord A B ab hc G a b).mpr r⟩
end Tests

omit [Nonempty M] in
/-- On a pair of raw codes, the quotient edge is exactly the binary
membership test used by the internal descent argument. -/
theorem rawBelow (W : World M) (s : S.X → M) (p : P.X → M) :
    Raw.below (Y := Y) (key W e s p) (output e) = EvenDescent.edgeCode W s p e.F := by
  funext x z
  simp only [Raw.below, output, ← edgeIff, member e.fragment, EvenDescent.edgeCode, key]

theorem rawRelations (F : modelsZF W.r) (G : modelsZF S.r)
    (vp : View (base W) P p) (vs : View (base W) S s)
    (dom : D W.r (fun t : Unit → M => ∃ a, p a = t ()))
    (coord : ∀ i : e.B.K, p (ground i) = s i.val) :
    Def₂ W.r (Raw.sameClass (Y := Y) (key W e s p) (output e)) ∧
    Def₂ W.r (Raw.below (Y := Y) (key W e s p) (output e)) := by
  constructor
  · intro α i j
    apply (Tests.defined e F G vp vs dom coord Eq Eq (fun _ _ => vp.inj.eq_iff)
      (deq W.r) i j).cong
    intro t
    simp only [Raw.sameClass,output,Equiv.apply_eq_iff_eq,same e.fragment]
  · rw [rawBelow]
    exact Tests.defined e F G vp vs dom coord W.r e.B.s
      (fun a b => by rw [viewMem vp,e.parent]) (D.mem _)

section
variable {T : Data M} {n : ℕ} {A : M} {D : ThroughOdd W T n}
    {U : World (D.t.M (2*n)).X} {V : World (D.t.M (2*n+1)).X}
    {κ : (D.t.M (2*n)).X} {g : Over V}

/-- The old stages are founded and closed in their given root coordinates.
This presentation only uses edges already in the prefix. -/
theorem prefixStage (Z : SetTheory.models W.r Core.ZFC) (D : ThroughOdd W T n)
    (j : ℕ) (hj : j ≤ 2*n+1) :
    ∃ c : Chart W.r (D.t.M j), c.code = D.p j ∧ StageResult c := by
  obtain ⟨c,eq,found,closed⟩ :=
    (PrefixAgreement.presentation W Z D.t D.p D.history.1).2.2 j hj
  exact ⟨c,eq,D.history.1.zfc j hj,found,closed⟩

/-- Use the supplier's closure at its actual ω to prove minimality on raw
names. The target at this point is just the quotient with its edge relation. -/
theorem collapsePrepared (h : assumptions W T A) (C : EvenBase.Prepared D U V κ g) :
    HasCollapse C := by
  let i := 2*n
  let a := i+1
  let f := action C
  obtain ⟨P,ep,gp⟩ := prefixStage (zfc h) D i (Nat.le_succ _)
  obtain ⟨S,es,gs⟩ := prefixStage (zfc h) D a le_rfl
  have vp : FixedDelta.View (base W) (D.t.M i) P.code := by
    rw [ep]
    exact D.view i (Nat.le_succ _)
  have vs : FixedDelta.View (base W) (D.t.M a) S.code := by
    rw [es]
    exact D.view a le_rfl
  have coord : ∀ j : f.B.K, P.code (ground j) = S.code j.val := by
    rw [ep,es]
    exact C.coord
  have J : modelsZF (D.t.M a).r := fun σ t => gs.1 σ (.inr t)
  have target := FiniteClosure.modelsStep (Step.use (Nat.le_refl 0) f) gp.1
  obtain ⟨de,dm⟩ := rawRelations f (zf h) J vp vs P.domain coord
  have closed := EvenLists.closed W T A h n D a le_rfl
  rw [← es] at closed
  have wf : Raw.minimal (Y := nextStage C) (key W f S.code P.code) (output f) W.r := by
    unfold Raw.minimal
    rw [rawBelow] at dm ⊢
    exact EvenDescent.minimal W f S.code P.code (zfc h) J vs vp coord closed dm
  have result := realizeRaw f (zf h) (fun σ t => gp.1 σ (.inr t))
    (fun σ t => target σ (.inr t)) vp vs de dm wf
  rw [es,ep] at result
  exact result

end

/-- Apply the prepared extender to the even predecessor, including the
duplicate root case. Keep the comparison towers for this very action. -/
theorem application : applicationExpected.{u} := by
  intro M inst W T A h n D i a E O U V u v κ g inc cut gap graph large strength θ ρ earlier
  obtain ⟨C⟩ := EvenBase.prepare W T A h n D U V u v κ g inc cut gap graph large strength θ ρ earlier
  obtain ⟨y,vy,ev⟩ := collapsePrepared h C
  have vp := D.view i (Nat.le_succ _)
  have vs := D.view a (le_refl _)
  have dom := D.domains i (Nat.le_succ _)
  have df : Def₂ W.r (fun x z => ∃ w, D.p i w = x ∧ y ((action C).map w) = z) :=
    mapDef (action C) (zf h) vp dom ev
  have hc : D.p i C.B.cut = D.p a C.B.κ := by
    have eq := congrArg PreExtender.Base.κ C.supplier
    rw [C.cut,← cut]
    exact congrArg (D.p a) eq.symm
  have real : RealStep (V := base W) (action C) (D.p a) (D.p i) y :=
    ⟨vs,vp,vy,hc,C.coord,seedsFixed (action C) (zf h) vs vy ev,restrictions (zf h) vp df⟩
  refine ⟨_,action C,y,real,C.supplier,C.he,C.cut,df,rangeDef (action C) (zf h) vp vs dom ev,
    ?_,C.H,C.seeds,C.L,C.R,C.left,C.right,C.segments,C.start⟩
  have hd := D.delta i (Nat.le_succ _)
  refine Eq.trans (fixesDelta (action C) real (zfc h) ?_ ?_ ?_ df) hd
  · rw [hd]; exact h.1
  · exact (ordinalRealize E.r (fun _ => D.j i T.δ) ()).2.1.mp
      ((D.elem i (Nat.le_succ _) (Core.ordinal (0 : Fin 1)) (fun _ => T.δ)).mp
        ((ordinalRealize W.r (fun _ => T.δ) ()).2.1.mpr h.1.1.1))
  · have eq : C.B.support = g.B.support := congrArg PreExtender.Base.support C.supplier
    change W.r (D.p a C.B.support) (D.p i (D.j i T.δ))
    rwa [hd,eq]

end PC2D1.FND06.EvenCollapse
