import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FixedDelta
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c1
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core Cardinal
open PC2D1.FND06.Iteration PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
open PC2D1.FND06.FiniteClosure
open private FiniteClosure.alternatives from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
open private HierarchyProof.closedApp HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
universe u
namespace PC2D1.FND06.FixedDelta
noncomputable section
variable {S P T : Iteration.Stage.{u}} {s : S.X → ZFSet.{u}} {p : P.X → ZFSet.{u}}
  {q : T.X → ZFSet.{u}}

theorem inj (g : Good S) (h : Mostowski.Images S.r s) : Function.Injective s := by
  obtain ⟨_,c,i,hc,_⟩ := Mostowski.externalCollapse _ g.1 g.2.1
  have e : s = c := funext (Mostowski.restriction _ _ g.1 id (fun _ _ => by simp) c s hc h)
  exact e.symm ▸ i.2.2.1

theorem rankEq (g : Good S) (h : Mostowski.Images S.r s)
    {R} (r : Rank.ranks S.r R) (x) : ∀ y, R x y → (s x).rank = (s y).rank := by
  induction x using g.1.induction with
  | h x ih =>
    intro y hy
    have e := (r.2 x y hy).2.1
    apply le_antisymm <;> apply ZFSet.rank_le_iff.mpr
    · intro b hb
      obtain ⟨i,hi,rfl⟩ := (h _ _).mp hb
      obtain ⟨z,hz,_⟩ := r.1 i
      rw [ih i hi z hz]
      exact ZFSet.rank_lt_of_mem ((h _ _).mpr ⟨z,(e z).mpr ⟨i,hi,z,hz,.inr rfl⟩,rfl⟩)
    intro b hb
    obtain ⟨t,ht,rfl⟩ := (h _ _).mp hb
    obtain ⟨i,hi,z,hz,lt⟩ := (e t).mp ht
    apply ZFSet.lt_rank_iff.mpr
    refine ⟨s i,(h _ _).mpr ⟨i,hi,rfl⟩,?_⟩
    rw [ih i hi z hz]
    rcases lt with lt|rfl
    · exact (ZFSet.rank_lt_of_mem ((h _ _).mpr ⟨_,lt,rfl⟩)).le
    exact le_rfl

theorem memMap (A : Active S P T) (x y) : P.r x y ↔ T.r (A.map x) (A.map y) :=
  activeElementary A (Core.mem (0 : Fin 2) 1) ![x,y]

theorem low (A : Active S P T) (gs : Good S) (gp : Good P) (gt : Good T)
    (Z : SetTheory.models P.r Core.ZFC)
    (hs : Mostowski.Images S.r s) (hp : Mostowski.Images P.r p) (hq : Mostowski.Images T.r q)
    (back : ∀ z : ZFSet.{u}, z.rank < (s A.B.κ).rank → (∃ y, q y = z) → ∃ x, p x = z)
    (x) : (p x).rank < (s A.B.κ).rank → q (A.map x) = p x := by
  obtain ⟨seed,H,fixed,_⟩ := activeGenerators A
  obtain ⟨cut,gr⟩ := groundCollapse A gs hs hp
  have op : IsOrdinal P.r A.B.cut := by rw [← A.parent]; exact A.B.ground.ord
  have fix (y) (hy : P.r y A.B.cut) : q (A.map y) = p y := by
    rw [← A.parent] at hy
    obtain ⟨i,ei⟩ := A.B.identify.surjective ⟨y,hy⟩
    have e : ground (B := A.B) i = y := congrArg Subtype.val ei
    rw [← e,fixed,seedCollapse A seed H gs.1 hs hq,gr]
    rfl
  obtain ⟨r,_,w⟩ := cumulativeHierarchy.{u}
  have rp := (w P.r (fun σ h => Z σ (.inr h)) Fin.elim0).1
  have Z' := modelsStep (Step.use (n := 0) le_rfl A) Z
  have rt := (w T.r (fun σ h => Z' σ (.inr h)) Fin.elim0).1
  have ranks (a) (ha : (p a).rank < (s A.B.κ).rank) :
      (q (A.map a)).rank = (p a).rank := by
    obtain ⟨y,hy,_⟩ := rp.1 a
    have ey := rankEq gp hp rp a y hy
    have oy := ordinalCollapse (S := P) ((ordinalRealize P.r (fun _ => y) ()).2.1.mpr
      (rp.2 a y hy).1) hp
    have m : P.r y A.B.cut := by
      apply (memCollapse hp (inj gp hp)).mp
      rw [← oy.toZFSet_rank_eq,← (ordinalCollapse op hp).toZFSet_rank_eq,
        Ordinal.toZFSet_mem_toZFSet_iff,cut,← ey]
      exact ha
    have j := (HierarchyProof.closedReal r 0 1 (A.map ∘ ![a,y])).mp
      ((activeElementary A (HierarchyProof.closedApp r (0 : Fin 2) 1) ![a,y]).mp
        ((HierarchyProof.closedReal r 0 1 ![a,y]).mpr hy))
    exact (rankEq gt hq rt _ (A.map y) j).trans ((congrArg ZFSet.rank (fix y m)).trans ey.symm)
  induction x using (InvImage.wf (fun a => (p a).rank) Ordinal.lt_wf).induction with
  | h x ih =>
    intro hx
    ext z
    constructor
    · intro hz
      have l := ZFSet.rank_lt_of_mem hz
      rw [ranks x hx] at l
      obtain ⟨y,rfl⟩ := back z (l.trans hx) (by obtain ⟨b,_,e⟩ := (hq _ _).mp hz; exact ⟨b,e⟩)
      rw [← ih y l (l.trans hx),memCollapse hq (inj gt hq),← memMap] at hz
      exact (memCollapse hp (inj gp hp)).mpr hz
    intro hz
    have l := ZFSet.rank_lt_of_mem hz
    obtain ⟨y,hy,rfl⟩ := (hp _ _).mp hz
    exact (hq _ _).mpr ⟨_,(memMap A _ _).mp hy,ih y l (l.trans hx)⟩

theorem belowCard (g : Good S) (h : Mostowski.Images S.r s) {a}
    (o : IsOrdinal S.r a) : #(Below S.r a) = (s a).rank.card := by
  have e : Below S.r a ≃ ↥(s a) := Equiv.ofBijective
    (fun x => ⟨s x.val,(h _ _).mpr ⟨_,x.property,rfl⟩⟩) (by
      constructor
      · exact fun _ _ eq => Subtype.ext (inj g h (congrArg Subtype.val eq))
      · intro b
        obtain ⟨x,hx,e⟩ := (h _ _).mp b.property
        exact ⟨⟨x,hx⟩,Subtype.ext e⟩)
  have eq := mk_congr (e.trans (equivShrink _))
  change #(Below S.r a) = (s a).card at eq
  exact eq.trans (by simpa only [(ordinalCollapse o h).toZFSet_rank_eq] using
    Ordinal.card_toZFSet (s a).rank)

open Reflection ClassRec D01_09c1
theorem facts (Z : SetTheory.models P.r Core.ZFC) {d} (W : Woodin.IsWoodin P.r d) :
    ∃ K, StageFacts P.r d K := by
  obtain ⟨r,t,w⟩ := cumulativeHierarchy.{u}
  have H := w P.r (fun σ h => Z σ (.inr h)) Fin.elim0
  obtain ⟨K,hK,_⟩ := H.2.2.1 d W.1.1
  refine ⟨K,stageFacts Z (woodinSize _ Z d W).1 H ?_ hK⟩
  intro α x y
  exact ⟨Fin 2,inferInstance,HierarchyProof.closedApp r 0 1,![.inl x,.inl y],
    fun v => HierarchyProof.closedReal r 0 1 _⟩

theorem smallSet (gp : Good P) (hp : Mostowski.Images P.r p)
    (H : modelsZF P.r) {δ : Cardinal.{u}} {d K} (ed : p d = δ.ord.toZFSet)
    (F : StageFacts P.r d K) {a} (ha : P.r a K) : #(Below P.r a) < δ := by
  obtain ⟨l,hl,ld⟩ := F.small a ha
  obtain ⟨f,g,into,one⟩ := (sizeInjections H hl.2.1).1
  have total (x : Below P.r a) : ∃ y : Below P.r l, graphValue P.r f x.val y.val := by
    obtain ⟨y,hy⟩ := (g.1.1 _).mp x.property
    exact ⟨⟨_,into _ _ hy⟩,hy⟩
  choose j hj using total
  have ij : Function.Injective j := by
    intro x y eq
    exact Subtype.ext (one _ _ _ (hj x) (eq.symm ▸ hj y))
  have lt := ZFSet.rank_lt_of_mem ((memCollapse hp (inj gp hp)).mpr ld)
  rw [ed,Ordinal.rank_toZFSet] at lt
  exact (mk_le_of_injective ij).trans_lt ((sizeBound
    ((ordinalRealize P.r (fun _ => l) ()).2.1.mpr hl.1) hp (inj gp hp)).trans_lt (lt_ord.mp lt))

theorem bounded (A : Active S P T) (a x) (hx : T.r x (A.map a)) (d) (hd : P.r d a) :
    ∃ (g : Fn A.B) (b : A.B.Lg), x = A.repr (name A.F A.rank (g,b)) ∧
      ∀ i, P.r (value g i) a := by
  obtain ⟨c,j,hc,hj,_,_⟩ := (laws A.fragment A.F A.rank).embedding
  obtain ⟨_,L⟩ := SeedOrdinal.seeds A.fragment A.F A.rank c j hc hj
  obtain ⟨u,rfl⟩ := A.repr.surjective x
  let b : A.B.Lg := ⟨A.B.κ,A.B.lt⟩
  have m : edge A.F A.rank u (name A.F A.rank (A.const a,b)) :=
    (A.iso (Core.mem (0 : Fin 2) 1) ![u,name A.F A.rank (A.const a,b)]).mpr hx
  obtain ⟨g,y,rfl,hg⟩ := L.bounded _ _ _ m d
  refine ⟨g,y,rfl,fun i => ?_⟩
  rcases hg i with h|⟨t,h⟩
  · rwa [h]
  rwa [A.parent,A.constant] at h

open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
theorem parentGraph (A : Active S P T) (f : Fn A.B) : graphOn P.r f.val A.B.cut :=
  (congrArg (fun r => graphOn r f.val A.B.cut) A.parent).mp f.property

theorem coord (A : Active S P T) (i) (hi : P.r i A.B.cut) :
    ∃ j : A.B.K, ground (B := A.B) j = i := by
  rw [← A.parent] at hi
  obtain ⟨j,e⟩ := A.B.identify.surjective ⟨i,hi⟩
  exact ⟨j,congrArg Subtype.val e⟩

theorem parentVal (A : Active S P T) (f : Fn A.B) (j) :
    graphValue P.r f.val (ground j) (value f j) :=
  (congrArg (fun r => graphValue r f.val (ground j) (value f j)) A.parent).mp (readVal f j)

theorem countImage (A : Active S P T) (gp : Good P) (hp : Mostowski.Images P.r p)
    (H : modelsZF P.r) {δ : Cardinal.{u}} {d K} (ed : p d = δ.ord.toZFSet)
    (F : StageFacts P.r d K) (kd : P.r A.B.cut d) (inf : ℵ₀ ≤ δ)
    (small : #A.B.Lg < δ) {a z} (ha : P.r a d) (hz : P.r z a) :
    #(Below T.r (A.map a)) < δ := by
  obtain ⟨U,hU,pack⟩ := envelope H F.closed (F.incl _ kd) (F.incl _ ha)
  obtain ⟨V,hV⟩ := power H U
  have sz := smallSet gp hp H ed F (F.closed.pow hU hV)
  have all (x : Below T.r (A.map a)) :
      ∃ w : Below P.r V × A.B.Lg, ∃ f : Fn A.B, f.val = w.1.val ∧
        x.val = A.repr (name A.F A.rank (f,w.2)) := by
    obtain ⟨f,b,eq,into⟩ := bounded A a x.val x.property z hz
    refine ⟨(⟨f.val,(hV _).mpr ?_⟩,b),f,rfl,eq⟩
    have g := parentGraph A f
    intro v hv
    obtain ⟨i,hi,y,k⟩ := g.2 v hv
    apply pack i y v hi _ k
    obtain ⟨j,ej⟩ := coord A i hi
    rw [← (g.1.2 i hi).unique (ej ▸ parentVal A f j) ⟨v,hv,k⟩]
    exact into j
  choose w f hf ef using all
  have iw : Function.Injective w := by
    intro x y eq
    have fe : f x = f y := Subtype.ext (by rw [hf,hf,eq])
    exact Subtype.ext (by rw [ef,ef,fe,eq])
  apply (mk_le_of_injective iw).trans_lt
  simp only [mk_prod,lift_id]
  exact Cardinal.mul_lt_of_lt inf sz small

open FirstOrder.Language
theorem regularBound (A : Active S P T) (Z : SetTheory.models P.r Core.ZFC)
    {d} (W : Woodin.IsWoodin P.r d) (kd : P.r A.B.cut d)
    (f : Fn A.B) (into : ∀ i, P.r (value f i) d) :
    ∃ a, P.r a d ∧ ∀ i, P.r (value f i) a := by
  have H : modelsZF P.r := fun σ h => Z σ (.inr h)
  have hi := (woodinSize _ Z d W).1
  let _ := Core.interpret P.r
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  obtain ⟨inf,reg⟩ := (cofinalRealize P.r (fun _ => d) () ()).2.2.mp hi.1.1
  obtain ⟨ini,o,ho,so⟩ := (sizeRealize P.r (fun _ => d) () ()).2.2.2.mp inf
  have g := parentGraph A f
  obtain ⟨a,ha,bd⟩ := shortSequenceBound P.r H (Z _ (.inl rfl)) d o ini ho so reg
    A.B.cut f.val kd g (by
      intro i y hy
      have hi := (g.1.1 i).mpr ⟨y,hy⟩
      obtain ⟨j,ej⟩ := coord A i hi
      rw [← (g.1.2 i hi).unique (ej ▸ parentVal A f j) hy]
      exact into _)
  exact ⟨a,ha,fun i => bd _ _ (parentVal A f i)⟩

theorem noDecrease (A : Active S P T) (gp : Good P) (hp : Mostowski.Images P.r p)
    (hq : Mostowski.Images T.r q) (x) : (p x).rank ≤ (q (A.map x)).rank := by
  induction x using gp.1.induction with
  | h x ih =>
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (hp _ _).mp hz
    exact (ih y hy).trans_lt (ZFSet.rank_lt_of_mem ((hq _ _).mpr ⟨_,(memMap A _ _).mp hy,rfl⟩))

theorem delta (A : Active S P T) (gs : Good S) (gp : Good P) (gt : Good T)
    (Z : SetTheory.models P.r Core.ZFC) (cont : ThroughContinuum P)
    (hs : Mostowski.Images S.r s) (hp : Mostowski.Images P.r p) (hq : Mostowski.Images T.r q)
    {δ : Cardinal.{u}} {d} (ed : p d = δ.ord.toZFSet) (W : Woodin.IsWoodin P.r d)
    (sup : (s A.B.support).rank < δ.ord) : q (A.map d) = p d := by
  have H : modelsZF P.r := fun σ h => Z σ (.inr h)
  have os : IsOrdinal S.r A.B.support := by rw [← A.supply]; exact A.B.large.ord
  have ks : S.r A.B.κ A.B.support := by rw [← A.supply]; exact A.B.lt
  have lt := (ZFSet.rank_lt_of_mem ((memCollapse hs (inj gs hs)).mpr ks)).trans sup
  have op : IsOrdinal P.r A.B.cut := by rw [← A.parent]; exact A.B.ground.ord
  have kd : P.r A.B.cut d := by
    apply (memCollapse hp (inj gp hp)).mp
    rw [ed,← (ordinalCollapse op hp).toZFSet_rank_eq,Ordinal.toZFSet_mem_toZFSet_iff,
      (groundCollapse A gs hs hp).1]
    exact lt
  have small : #A.B.Lg < δ := by
    change #(Below A.B.r A.B.support) < δ
    rw [A.supply]
    exact (sizeBound os hs (inj gs hs)).trans_lt (lt_ord.mp sup)
  have inf := aleph0_le_continuum.trans (ord_lt_ord.mp
    ((criticalBound A gs gp hs (inj gs hs) cont).trans lt)).le
  obtain ⟨K,F⟩ := facts Z W
  have ord (a) (oa : isOrdSet P.r a) : IsOrdinal T.r (A.map a) :=
    (activeElementary A (Core.ordinal (0 : Fin 1)) (fun _ => a)).mp
      ((ordinalRealize P.r (fun _ => a) ()).2.1.mpr oa)
  apply ((ordinalCollapse (ord d W.1.1) hq).rank_inj (ed.symm ▸ ZFSet.isOrdinal_toZFSet δ.ord)).mp
  refine le_antisymm ?_ (noDecrease A gp hp hq d)
  rw [ed,Ordinal.rank_toZFSet]
  apply ZFSet.rank_le_iff.mpr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (hq _ _).mp hz
  obtain ⟨g,y,rfl,hg⟩ := bounded A d x hx _ kd
  obtain ⟨a,ha,ga⟩ := regularBound A Z W kd g hg
  let b : A.B.Lg := ⟨A.B.κ,A.B.lt⟩
  have m : T.r (A.repr (name A.F A.rank (g,y))) (A.map a) := by
    apply (A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank (g,y),
      name A.F A.rank (A.const a,b)]).mp
    apply ((laws A.fragment A.F A.rank).member _ _).mpr
    apply (memIff A.fragment A.F _ _).mpr
    apply (bigTrue A.F).mono
    intro w _
    change A.B.s (value g (w y)) (value (A.const a) (w b))
    rw [A.parent,A.constant]
    exact ga _
  obtain ⟨i,_⟩ := (bigTrue A.F).point
  have sz := countImage A gp hp H ed F kd inf small ha (ga (i b))
  rw [belowCard gt hq (ord a (ordMember W.1.1 ha))] at sz
  exact (ZFSet.rank_lt_of_mem ((memCollapse hq (inj gt hq)).mpr m)).trans (lt_ord.mpr sz)

/-- Retain the agreement conclusion at earlier supports as the finite
tree grows, including when the current step is padding. -/
theorem past {D : ℕ → Prop} (t : Tree.{u} D) (nice : t.Nice) (marked : t.Marked)
    (Z : SetTheory.models (t.M 0).r Core.ZFC) (wf : WellFounded (t.M 0).r)
    (small : D01_09b1.SmallSets (t.M 0)) (n) (dom : ∀ i, i < n → D i) :
    Past t n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have dn := dom n (Nat.lt_succ_self n)
    have pre (i) (hi : i < n) := dom i (Nat.lt_succ_of_lt hi)
    have st (i) (hi : i ≤ n) := D01_09b1.stages t nice marked Z wf small i
      (fun j hj => pre j (hj.trans_le hi))
    have prev := ih pre
    intro i hi b hb
    rcases FiniteClosure.alternatives (t.step n dn) with ⟨eq,no⟩|⟨le,a,e⟩
    · rw [← eq]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · obtain ⟨_,h⟩ := hb
        rw [no] at h
        contradiction
      exact prev i lt b hb
    have ha : t.At n a := ⟨dn,e⟩
    have com := sharedAtJump t nice marked prev pre (fun j hj => (st j hj).2.1) a ha le
    have gn := (st n le_rfl).2.1
    have ct := agreement a (nice.1 n a ha) gn (st _ le).2.1
      (localOfZFC (st n le_rfl).1 _) (localOfZFC (st _ le).1 _) com
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · obtain ⟨_,h⟩ := hb
      have ab := Option.some.inj (e.symm.trans h)
      subst b
      exact ct
    exact commonTrans gn (nice.1 _ _ hb).1.1 (nice.2 _ _ lt _ _ hb ha)
      (prev i lt b hb) ct

theorem fixed : expected.{u} := by
  intro D t nice marked Z wf small n dom A ha s p q hs hp hq δ d ed W sup
  obtain ⟨dn,e⟩ := ha
  have le : t.parent n ≤ n := by
    rcases FiniteClosure.alternatives (t.step n dn) with ⟨_,no⟩|⟨le,_⟩
    · rw [no] at e
      contradiction
    exact le
  have st (i) (hi : i ≤ n) := D01_09b1.stages t nice marked Z wf small i
    (fun j hj => dom j (hj.trans_le hi))
  obtain ⟨zs,gs,_⟩ := st n le_rfl
  obtain ⟨zp,gp,cp⟩ := st _ le
  have atA : t.At n A := ⟨dn,e⟩
  have com := sharedAtJump t nice marked (past t nice marked Z wf small n dom)
    dom (fun i hi => (st i hi).2.1) A atA le
  obtain ⟨gt,ct,_⟩ := FiniteClosure.step A (nice.1 n A atA) gs gp
    (localOfZFC zs _) (localOfZFC zp _) com
  refine ⟨delta A gs gp gt zp cp hs hp hq ed W sup,?_⟩
  intro θ hθ x hx
  refine low A gs gp gt zp hs hp hq ?_ x (hx.trans_lt hθ)
  intro z hz h
  have ks : (t.M n).r A.B.κ A.B.support := by rw [← A.supply]; exact A.B.lt
  apply (com s p hs hp z (hz.trans_le le_self_add)).mp
  apply (ct s q hs hq z ?_).mpr h
  rw [add_zero]
  exact hz.trans (ZFSet.rank_lt_of_mem ((memCollapse hs (inj gs hs)).mpr ks))

end
end PC2D1.FND06.FixedDelta

namespace PC2D1.FND06.FixedDelta
open Reflection ClassRec D01_09c1 ExtenderTruth.Codes FirstOrder.Language
open private extSet two power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private minimalMember noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
noncomputable section
variable {V S P T : Iteration.Stage.{u}} {s : S.X → V.X} {p : P.X → V.X}
  {q : T.X → V.X} {A : Active S P T}

namespace View
variable (h : View V P p)
include h
theorem mem {x y} : V.r (p x) (p y) ↔ P.r x y := by
  rw [h.members]
  exact ⟨by rintro ⟨z,hz,e⟩; rwa [← h.inj e],fun m => ⟨_,m,rfl⟩⟩

theorem ord (H : modelsZF V.r) {a} (o : isOrdSet P.r a) : isOrdSet V.r (p a) := by
  have tr (x) (t : Core.transSet P.r x) : Core.transSet V.r (p x) := by
    intro y hy z hz
    obtain ⟨b,hb,rfl⟩ := (h.members _ _).mp hy
    obtain ⟨c,hc,rfl⟩ := (h.members _ _).mp hz
    exact h.mem.mpr (t b hb c hc)
  apply ordOfTransitiveMembers H (tr _ o.1)
  intro y hy
  obtain ⟨b,hb,rfl⟩ := (h.members _ _).mp hy
  exact tr _ (ordMember o hb).1

theorem twoEq {a b c} : twoSet P.r a b c ↔ twoSet V.r (p a) (p b) (p c) := by
  constructor
  · intro e z
    rw [h.members]
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ((e x).mp m).imp (congrArg p) (congrArg p)
    rintro (rfl|rfl)
    · exact ⟨_,(e _).mpr (.inl rfl),rfl⟩
    exact ⟨_,(e _).mpr (.inr rfl),rfl⟩
  intro e z
  rw [← h.mem,e,h.inj.eq_iff,h.inj.eq_iff]

theorem pair {x y z} (k : kuratowski P.r x y z) : kuratowski V.r (p x) (p y) (p z) := by
  obtain ⟨a,ha,b,hb,hz⟩ := k
  exact ⟨_,h.twoEq.mp ha,_,h.twoEq.mp hb,h.twoEq.mp hz⟩

theorem graph {f x y} (g : graphValue P.r f x y) : graphValue V.r (p f) (p x) (p y) := by
  obtain ⟨z,m,k⟩ := g
  exact ⟨_,h.mem.mpr m,h.pair k⟩

theorem pull {f x y} (g : graphValue V.r (p f) x y) :
    ∃ a b, p a = x ∧ p b = y ∧ graphValue P.r f a b := by
  obtain ⟨z,m,c,hc,d,hd,hz⟩ := g
  obtain ⟨w,hw,rfl⟩ := (h.members _ _).mp m
  obtain ⟨i,_,rfl⟩ := (h.members _ _).mp ((hz c).mpr (.inl rfl))
  obtain ⟨j,_,rfl⟩ := (h.members _ _).mp ((hz d).mpr (.inr rfl))
  obtain ⟨a,_,rfl⟩ := (h.members _ _).mp ((hd x).mpr (.inl rfl))
  obtain ⟨b,_,rfl⟩ := (h.members _ _).mp ((hd y).mpr (.inr rfl))
  exact ⟨a,b,rfl,rfl,w,hw,i,h.twoEq.mpr hc,j,h.twoEq.mpr hd,h.twoEq.mpr hz⟩

theorem desc {f} (g : Factor.Desc P.r f) : Factor.Desc V.r (p f) := by
  intro x i e y m
  obtain ⟨a,b,rfl,rfl,ab⟩ := h.pull e
  obtain ⟨c,hc,rfl⟩ := (h.members _ _).mp m
  obtain ⟨j,hj,v⟩ := g _ _ ab _ hc
  exact ⟨_,h.mem.mpr hj,h.graph v⟩
end View

theorem evaluate (H : RealStep (V := V) A s p q) :
    (∀ x, P.r x A.B.cut → q (A.map x) = p x) ∧
    ∀ (f : Fn A.B) (b : A.B.Lg) z,
      graphValue V.r (q (A.map f.val)) (s b.val) z ↔
        z = q (A.repr (name A.F A.rank (f,b))) := by
  obtain ⟨c,j,hc,hj,_,_⟩ := (laws A.fragment A.F A.rank).embedding
  obtain ⟨I,L⟩ := SeedOrdinal.seeds A.fragment A.F A.rank c j hc hj
  have e (x) : A.map x = A.repr (j x) := by
    unfold Active.map
    rw [hj x ⟨A.B.κ,A.B.lt⟩]
    apply congrArg A.repr
    apply (same A.fragment A.F A.rank _ _).mpr
    apply (eqIff A.fragment A.F _ _).mpr
    exact (bigTrue A.F).mono fun w _ => (A.constant x _).trans (hc x _).symm
  constructor
  · intro x hx
    obtain ⟨i,rfl⟩ := coord A x hx
    rw [e,L.fixed,H.seeds I L.identity,H.coord]
    rfl
  intro f b z
  let : Nonempty (Ult A.F A.rank) := ⟨j f.val⟩
  let k := name A.F A.rank (I,b)
  have test (w) : graphValue T.r (A.repr (j f.val)) (A.repr k) (A.repr w) ↔
      w = name A.F A.rank (f,b) := by
    have t := A.iso (Core.eval (0 : Fin 3) 1 2) ![j f.val,k,w]
    simp only [Core.truth,evalReal] at t
    exact t.symm.trans (L.evaluation f b w)
  rw [e,← H.seeds I L.identity b]
  constructor
  · intro v
    obtain ⟨a,y,ea,rfl,gy⟩ := H.target.pull v
    obtain ⟨w,rfl⟩ := A.repr.surjective y
    rw [H.target.inj ea] at gy
    rw [(test w).mp gy]
  rintro rfl
  exact H.target.graph ((test _).mpr rfl)

theorem ambientSmall (H : RealStep (V := V) A s p q)
    (Z : SetTheory.models V.r Core.ZFC) (Zp : SetTheory.models P.r Core.ZFC)
    {d} (W : Woodin.IsWoodin V.r (p d)) (Wp : Woodin.IsWoodin P.r d)
    (hs : V.r (s A.B.support) (p d)) (kd : P.r A.B.cut d)
    {a z} (ha : P.r a d) (hz : P.r z a) : V.r (q (A.map a)) (p d) := by
  have hv : modelsZF V.r := fun σ h => Z σ (.inr h)
  have hp : modelsZF P.r := fun σ h => Zp σ (.inr h)
  have oa := ordMember Wp.1.1 ha
  have oj := H.target.ord hv ((ordinalRealize T.r (fun _ => A.map a) ()).2.1.mp
    ((activeElementary A (Core.ordinal (0 : Fin 1)) (fun _ => a)).mp
      ((ordinalRealize P.r (fun _ => a) ()).2.1.mpr oa)))
  by_contra ne
  have sub : setIncl V.r (p d) (q (A.map a)) := by
    have cmp := ordinalComparison _ hv _ _ W.1.1 oj
    apply cmp.2.2.2.1.mpr
    exact cmp.1.elim Or.inl (fun h => h.elim Or.inr (fun l => (ne l).elim))
  obtain ⟨K,F⟩ := facts Z W
  obtain ⟨L,G⟩ := facts Zp Wp
  obtain ⟨U,hu,pack⟩ := envelope hv F.closed (F.incl _ (H.parent.mem.mpr kd))
    (F.incl _ (H.parent.mem.mpr ha))
  obtain ⟨B,hB⟩ := power hv U
  obtain ⟨C,hC,put⟩ := envelope hv F.closed (F.closed.pow hu hB) (F.incl _ hs)
  obtain ⟨Y,_,packP⟩ := envelope hp G.closed (G.incl _ kd) (G.incl _ ha)
  obtain ⟨Dom,hD⟩ := power hp Y
  obtain ⟨g,hg,eg⟩ := H.codes Dom
  let hit := fun x t => V.r t C ∧ ∃ f b w, kuratowski V.r f b t ∧
    graphValue V.r g f w ∧ graphValue V.r w b x ∧ ∀ y, graphValue V.r w b y → y = x
  have dh : Def₂ V.r hit := by
    intro α x t
    unfold hit
    repeat' first | apply memC | apply graphC | apply graphD | apply pairD |
      apply D01_09a1.equalD | apply D.and | apply D.ex | apply D.all | apply D.imp
  have cover (x) (hx : V.r x (p d)) : ∃ t, hit x t := by
    obtain ⟨u,mu,rfl⟩ := (H.target.members _ _).mp (sub x hx)
    obtain ⟨f,b,rfl,into⟩ := bounded A a u mu z hz
    have gr := parentGraph A f
    have vals (v) (m : P.r v f.val) : ∃ i y, P.r i A.B.cut ∧ P.r y a ∧ kuratowski P.r i y v := by
      obtain ⟨i,hi,y,k⟩ := gr.2 v m
      refine ⟨i,y,hi,?_,k⟩
      obtain ⟨j,ej⟩ := coord A i hi
      rw [← (gr.1.2 i hi).unique (ej ▸ parentVal A f j) ⟨v,m,k⟩]
      exact into j
    have fd : P.r f.val Dom := by
      apply (hD _).mpr
      intro v m
      obtain ⟨i,y,hi,hy,k⟩ := vals v m
      exact packP i y v hi hy k
    have fb : V.r (p f.val) B := by
      apply (hB _).mpr
      intro v m
      obtain ⟨w,mw,rfl⟩ := (H.parent.members _ _).mp m
      obtain ⟨i,y,hi,hy,k⟩ := vals w mw
      exact pack _ _ _ (H.parent.mem.mpr hi) (H.parent.mem.mpr hy) (H.parent.pair k)
    have mb := H.supplier.mem.mpr (show S.r b.val A.B.support by rw [← A.supply]; exact b.property)
    obtain ⟨i,hi⟩ := two hv (p f.val) (p f.val)
    obtain ⟨j,hj⟩ := two hv (p f.val) (s b.val)
    obtain ⟨t,ht⟩ := two hv i j
    have k : kuratowski V.r (p f.val) (s b.val) t := ⟨i,hi,j,hj,ht⟩
    have ev := (evaluate H).2 f b
    exact ⟨t,put _ _ _ fb mb k,_,_,_,k,eg _ fd,(ev _).mpr rfl,fun y => (ev y).mp⟩
  obtain ⟨t,gt,et⟩ := Factor.Tree.select hv (Z _ (.inl rfl)) (p d) hit dh cover
  refine noCover hv W.1 F hC ⟨t,gt,fun x y h => (et x y h).1,?_⟩
  intro x y v hx hy
  obtain ⟨_,f,b,w,k,m,_,uniq⟩ := et x v hx
  obtain ⟨_,f',b',w',k',m',e,_⟩ := et y v hy
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k k'
  have eq := (hg.1.2 f ((hg.1.1 _).mpr ⟨_,m⟩)).unique m m'
  exact (uniq y (eq.symm ▸ e)).symm

theorem ambientDelta (H : RealStep (V := V) A s p q)
    (Z : SetTheory.models V.r Core.ZFC) (Zp : SetTheory.models P.r Core.ZFC)
    {d} (W : Woodin.IsWoodin V.r (p d)) (Wp : Woodin.IsWoodin P.r d)
    (hs : V.r (s A.B.support) (p d)) : q (A.map d) = p d := by
  have hv : modelsZF V.r := fun σ h => Z σ (.inr h)
  have kd : P.r A.B.cut d := by
    apply H.parent.mem.mp
    rw [H.cut]
    exact W.1.1.1 _ hs _ (H.supplier.mem.mpr (by rw [← A.supply]; exact A.B.lt))
  have oj := H.target.ord hv ((ordinalRealize T.r (fun _ => A.map d) ()).2.1.mp
    ((activeElementary A (Core.ordinal (0 : Fin 1)) (fun _ => d)).mp
      ((ordinalRealize P.r (fun _ => d) ()).2.1.mpr Wp.1.1)))
  rcases (ordinalComparison _ hv _ _ oj W.1.1).1 with lt|eq|gt
  · obtain ⟨g,gg,eg⟩ := H.codes d
    let bad := fun x => ∃ y, graphValue V.r g x y ∧ V.r y x
    obtain ⟨D,hD⟩ := Factor.Tree.subset hv (p d) bad (by
      unfold bad
      repeat' first | apply graphC | apply D.mem | apply D.and | apply D.ex)
    have step (x) (hx : V.r x (p d)) {y} (e : graphValue V.r g x y) (m : V.r y x) :
        V.r y D := by
      obtain ⟨a,ha,rfl⟩ := (H.parent.members _ _).mp hx
      have eq : y = q (A.map a) := (gg.1.2 _ hx).unique e (eg a ha)
      obtain ⟨b,hb,rfl⟩ := (H.parent.members _ _).mp m
      have bd := Wp.1.1.1 _ ha _ hb
      exact (hD _).mpr ⟨H.parent.mem.mpr bd,_,eg _ bd,by
        change V.r (q (A.map b)) (p b)
        rw [eq]
        exact H.target.mem.mpr ((memMap A _ _).mp hb)⟩
    obtain ⟨a,ha,ea⟩ := (H.parent.members _ _).mp lt
    have ma : V.r (q (A.map a)) (p a) := by
      rw [ea]
      exact H.target.mem.mpr ((memMap A _ _).mp ha)
    obtain ⟨x,hx,mn⟩ := minimalMember hv D
      ⟨_,step _ (H.parent.mem.mpr ha) (eg a ha) ma⟩
    obtain ⟨xd,y,e,m⟩ := (hD x).mp hx
    exact (mn y (step x xd e m) m).elim
  · exact eq
  obtain ⟨x,hx,ex⟩ := (H.target.members _ _).mp gt
  obtain ⟨g,y,rfl,hg⟩ := bounded A d x hx _ kd
  obtain ⟨a,ha,ga⟩ := regularBound A Zp Wp kd g hg
  let b : A.B.Lg := ⟨A.B.κ,A.B.lt⟩
  have m : T.r (A.repr (name A.F A.rank (g,y))) (A.map a) := by
    apply (A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank (g,y),
      name A.F A.rank (A.const a,b)]).mp
    apply ((laws A.fragment A.F A.rank).member _ _).mpr
    apply (memIff A.fragment A.F _ _).mpr
    apply (bigTrue A.F).mono
    intro w _
    change A.B.s (value g (w y)) (value (A.const a) (w b))
    rw [A.parent,A.constant]
    exact ga _
  obtain ⟨i,_⟩ := (bigTrue A.F).point
  have small := ambientSmall H Z Zp W Wp hs kd ha (ga (i b))
  have l := H.target.mem.mpr m
  rw [ex] at l
  exact (noSelf hv _ (W.1.1.1 _ small _ l)).elim

open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem descReal (U : Iteration.Stage.{u}) (g : U.X) :
    Core.satisfies U.r (Factor.descF (0 : Fin 1)) (fun _ => g) ↔ Factor.Desc U.r g := by
  let _ := Core.interpret U.r
  simp only [Core.satisfies,Factor.descF,Core.bex,Core.ball,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,realEval,memReal,Option.elim]
  rfl

theorem rootLow (H : View V P p) (Z : modelsZF V.r)
    {j : V.X → P.X} (el : SetTheory.elementary V.r P.r j)
    (codes : Restrictions V V id (p ∘ j))
    {κ θ} (ok : isOrdSet V.r κ) (tk : V.r θ κ)
    (fix : ∀ i, V.r i θ ∨ i = θ → p (j i) = i)
    {R L} (hh : Core.hierarchy V.r R L) (dr : Def₂ V.r R)
    {x i} (rx : R x i) (it : V.r i θ ∨ i = θ) : p (j x) = x := by
  obtain ⟨K,hk,_⟩ := hh.2.2.1 κ ok
  obtain ⟨g,gg,eg⟩ := codes K
  have level := (hh.2.2.2.1 _ _ hk).2.2.2.2.2
  have ik : V.r i κ := it.elim (fun h => ok.1 _ tk _ h) (fun e => e.symm ▸ tk)
  let bad := fun b => ∃ a y, R a b ∧ graphValue V.r g a y ∧ ¬ y = a
  obtain ⟨D,hD⟩ := Factor.Tree.subset Z κ bad (by
    unfold bad
    repeat' first | apply dr | apply graphC | apply D01_09a1.equalD |
      apply D.neg | apply D.and | apply D.ex)
  by_contra ne
  have bi : V.r i D := (hD _).mpr ⟨ik,x,_,rx,eg x ((level _ _ rx).mpr ik),ne⟩
  obtain ⟨b,hb,mn⟩ := minimalMember Z D ⟨_,bi⟩
  obtain ⟨bk,a,y,ra,gy,ny⟩ := (hD _).mp hb
  have ob := ordMember ok bk
  have bt : V.r b θ ∨ b = θ := by
    rcases (ordinalComparison _ Z _ _ ob (ordMember ok tk)).1 with h|h|h
    · exact .inl h
    · exact .inr h
    exact (mn i bi (it.elim (fun e => ob.1 _ h _ e) (fun e => e.symm ▸ h))).elim
  have ih (u) (m : ∃ v, R u v ∧ V.r v b) : p (j u) = u := by
    obtain ⟨v,r,l⟩ := m
    have vk := ok.1 _ bk _ l
    by_contra n
    exact mn v ((hD _).mpr ⟨vk,u,_,r,eg u ((level _ _ r).mpr vk),n⟩) l
  have ak := (level _ _ ra).mpr bk
  apply ny
  refine ((gg.1.2 a ak).unique gy (eg _ ak)).trans ?_
  change p (j a) = a
  obtain ⟨f,_,ef,df⟩ := Factor.labelLevel Z hh dr hk
  have dj := (descReal P (j f)).mp ((el (Factor.descF (0 : Fin 1)) (fun _ => f)).mp
    ((descReal V f).mpr df))
  have gv := (evalReal P.r (0 : Fin 3) 1 2 (j ∘ ![f,a,b])).mp
    ((el (Core.eval (0 : Fin 3) 1 2) ![f,a,b]).mp
      ((evalReal V.r (0 : Fin 3) 1 2 ![f,a,b]).mpr ((ef _ _).mpr ⟨ak,ra⟩)))
  have d := H.desc dj
  have e : graphValue V.r (p (j f)) (p (j a)) (p (j b)) := H.graph gv
  rw [fix b bt] at e
  apply extSet Z
  intro u
  constructor
  · intro m
    obtain ⟨l,lb,v⟩ := d _ _ e u m
    obtain ⟨w,rw,_⟩ := hh.1.1 u
    have wb := Factor.rankUpper Z hh.1 dr ob d lb v rw
    rw [← ih u ⟨_,rw,wb⟩,H.mem] at m
    exact (el (Core.mem (0 : Fin 2) 1) ![u,a]).mpr m
  intro m
  obtain ⟨w,rw,_⟩ := hh.1.1 u
  have wb := ((hh.1.2 _ _ ra).2.1 w).mpr ⟨u,m,w,rw,.inr rfl⟩
  rw [← ih u ⟨_,rw,wb⟩,H.mem]
  exact (el (Core.mem (0 : Fin 2) 1) ![u,a]).mp m

theorem compositeCodes (H : RealStep (V := V) A s p q)
    (Z : SetTheory.models V.r Core.ZFC) {j : V.X → P.X}
    (el : SetTheory.elementary V.r P.r j) (codes : Restrictions V V id (p ∘ j)) :
    Restrictions V V id (q ∘ (A.map ∘ j)) := by
  intro a
  obtain ⟨f,gf,ef⟩ := codes a
  obtain ⟨g,gg,eg⟩ := H.codes (j a)
  have m (x) (hx : V.r x a) : P.r (j x) (j a) := (el (Core.mem (0 : Fin 2) 1) ![x,a]).mp hx
  obtain ⟨h,gh,eh⟩ := Factor.Tree.select (r := V.r) (fun σ h => Z σ (.inr h)) (Z _ (.inl rfl)) a
    (fun x z => ∃ y, graphValue V.r f x y ∧ graphValue V.r g y z)
    (by intro α x z; repeat' first | apply graphC | apply D.and | apply D.ex)
    (fun x hx => ⟨_,_,ef x hx,eg _ (m x hx)⟩)
  refine ⟨h,gh,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := (gh.1.1 x).mp hx
  obtain ⟨y,v,w⟩ := eh _ _ hz
  have eq : y = p (j x) := (gf.1.2 x hx).unique v (ef x hx)
  subst y
  have ez : z = q (A.map (j x)) :=
    (gg.1.2 _ (H.parent.mem.mpr (m x hx))).unique w (eg _ (m x hx))
  rw [ez] at hz
  exact hz

theorem ambient : ambientExpected.{u} := by
  intro V S P T A s p q H Z Zp d W Wp hs
  refine ⟨ambientDelta H Z Zp W Wp hs,?_⟩
  intro j el codes θ tk fix R L hh dr x i rx it
  have hv : modelsZF V.r := fun σ h => Z σ (.inr h)
  have ok := ordMember (ordMember W.1.1 hs)
    (H.supplier.mem.mpr (show S.r A.B.κ A.B.support by rw [← A.supply]; exact A.B.lt))
  have fj (a) (ha : V.r a θ ∨ a = θ) : q (A.map (j a)) = a := by
    have ak : V.r a (s A.B.κ) := ha.elim (fun h => ok.1 _ tk _ h) (fun e => e.symm ▸ tk)
    apply Eq.trans _ (fix a ha)
    apply (evaluate H).1
    apply H.parent.mem.mp
    rwa [H.cut,fix a ha]
  have comp : SetTheory.elementary V.r T.r (A.map ∘ j) :=
    fun f v => (el f v).trans (activeElementary A f (j ∘ v))
  exact ⟨rootLow H.parent hv el codes ok tk fix hh dr rx it,
    rootLow H.target hv comp (compositeCodes H Z el codes) ok tk fj hh dr rx it⟩

end
end PC2D1.FND06.FixedDelta
