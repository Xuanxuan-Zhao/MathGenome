import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ImageRankCut
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Relativize
import Batteries.Tactic.OpenPrivate

open FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Reflection JointFoundations.FND02.Core.Absolute
open JointFoundations.FND02.Core.ClassRec
open private minimalMember noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private HierarchyProof.closedReal HierarchyProof.closedApp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

universe u
namespace PC2D1.FND06.ImageRankCut
variable {M : Type u} [Nonempty M] {E : M → M → Prop}

private theorem inductionSet (Z : modelsZF E) {a : M} (tr : Core.transSet E a)
    (P : M → Prop) (d : D E (fun s : Unit → M => P (s ())))
    (step : ∀ x, E x a → (∀ y, E y x → P y) → P x) : ∀ x, E x a → P x := by
  obtain ⟨_,p,v,h⟩ := one (P := fun x => ¬ P x) d.neg
  obtain ⟨b,hb,_⟩ := exactSubset E Z p v a
  simp_rw [h] at hb
  intro x hx
  by_contra bad
  obtain ⟨z,hz,m⟩ := minimalMember Z b ⟨x,(hb x).mpr ⟨hx,bad⟩⟩
  obtain ⟨za,n⟩ := (hb z).mp hz
  apply n (step z za ?_)
  intro y hy
  by_contra ny
  exact m y ((hb y).mpr ⟨tr z za y hy,ny⟩) hy

private abbrev rel (E : M → M → Prop) (p : ClassRec.Rel 0) :=
  instanceRel E p Fin.elim0

private theorem definable (p : ClassRec.Rel 0) : Def₂ E (rel E p) := by
  intro α x y
  refine ⟨_,inferInstance,p,fun i => .inl (i.elim y (fun j => j.elim x Fin.elim0)),?_⟩
  intro s
  unfold rel instanceRel JointFoundations.FND02.satisfies
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|j)
  · rfl
  · rfl
  · exact Fin.elim0 j

private theorem graphDef {α : Type} (g : M) (x y : α) :
    D E (fun s => graphValue E g (s x) (s y)) :=
  (graphD E (0 : Fin 3) 1 2).sub ![.inr g,.inl x,.inl y]

variable {S : Set M} [Nonempty S]
omit [Nonempty M] in
private theorem insideZF (h : SetTheory.transitiveModel E S Core.ZFC) :
    modelsZF (sub E S) := fun σ hs => h.2.2 σ (.inr hs)

/-- Code the inner ranks on a transitive set before using ambient Foundation. -/
private theorem absoluteRank (Z : modelsZF E) (h : SetTheory.transitiveModel E S Core.ZFC)
    {p q : ClassRec.Rel 0} (outer : Rank.ranks E (rel E p))
    (inner : hierarchy (sub E S) (rel (sub E S) p) (rel (sub E S) q))
    (x r : S) (hr : rel (sub E S) p x r) : rel E p x.val r.val := by
  have d : Down E S := h.2.1
  obtain ⟨i,a,ha,hx⟩ := inner.2.2.2.2 x
  have tr := (transIff d a).mp (inner.2.2.2.1 i a ha).1
  obtain ⟨g,⟨_,hg⟩,_⟩ := exactGraph _ (insideZF h) p Fin.elim0 a (fun t _ => inner.1.1 t)
  let P := fun t => ∀ y, graphValue E g.val t y → rel E p t y
  have dp : D E (fun s : Unit → M => P (s ())) :=
    D.all (R := fun s y => graphValue E g.val (s ()) y → rel E p (s ()) y)
      ((graphDef g.val (some ()) none).imp (definable p (some ()) none))
  suffices ∀ t, E t a.val → P t from
    this x.val hx r.val ((valueIff d _ _ _).mp ((hg x r).mpr ⟨hx,hr⟩))
  apply inductionSet Z tr P dp
  intro t ht ih y gy
  obtain ⟨st,sy⟩ := valueMem d (f := g) gy
  let b : S := ⟨t,st⟩
  let c : S := ⟨y,sy⟩
  have bc := ((hg b c).mp ((valueIff d g b c |>.mpr gy))).2
  have eqn := (inner.1.2 b c bc).2.1
  obtain ⟨w,hw,_⟩ := outer.1 t
  have agree (l k : S) (hl : sub E S l b) (hk : rel (sub E S) p l k) :=
    ih l.val hl k.val ((valueIff d _ _ _).mp ((hg l k).mpr ⟨tr t ht _ hl,hk⟩))
  have yw : y = w := by
    apply extSet Z
    intro z
    rw [(outer.2 t w hw).2.1]
    constructor
    · intro zy
      obtain ⟨l,hl,k,hk,e⟩ := (eqn ⟨z,d _ _ zy sy⟩).mp zy
      exact ⟨l.val,hl,k.val,agree l k hl hk,e.imp id (congrArg Subtype.val)⟩
    · rintro ⟨l,hl,k,hk,e⟩
      let u : S := ⟨l,d _ _ hl st⟩
      obtain ⟨v,hv,_⟩ := inner.1.1 u
      have e' := (outer.1 l).unique hk (agree u v hl hv)
      subst k
      have sz : z ∈ S := e.elim (fun h' => d _ _ h' v.property) (fun h' => h'.symm ▸ v.property)
      exact (eqn ⟨z,sz⟩).mpr ⟨u,hl,v,hv,e.imp id (fun e => Subtype.ext e)⟩
  exact yw.symm ▸ hw


private theorem cut (Z : modelsZF E) {p : ClassRec.Rel 0} (R : Rank.ranks E (rel E p))
    {v : M} (hv : InternalIteration.Bound E v) :
    ∃ a, isOrdSet E a ∧ (∀ i, E i a → ∃ j, E j a ∧ E i j) ∧
      ∀ x r, rel E p x r → (E x v ↔ E r a) := by
  obtain ⟨a,d,g,oa,_,lim,nd,hg,gv,recg⟩ := hv
  have tr : Core.transSet E d := by
    intro i hi j hj
    apply (nd j).mpr
    rcases (nd i).mp hi with e|rfl
    · exact .inl (oa.1 i e j hj)
    · exact .inl hj
  have ord (i) (hi : E i d) : isOrdSet E i := by
    rcases (nd i).mp hi with e|rfl
    · exact ordMember oa e
    · exact oa
  let P := fun i => ∀ w, graphValue E g i w → ∀ x r, rel E p x r → (E x w ↔ E r i)
  have dp : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    apply D.all
    apply D.imp (graphDef g (some ()) none)
    apply D.all
    apply D.all
    apply D.imp (definable p (some none) none)
    have l := D.mem E (some none) (some (some (none : Option Unit)))
    have r := D.mem E none (some (some (some ())))
    exact ((l.imp r).and (r.imp l)).cong fun _ => iff_iff_implies_and_implies.symm
  refine ⟨a,oa,lim,?_⟩
  suffices ∀ i, E i d → P i from this a ((nd a).mpr (.inr rfl)) v gv
  apply inductionSet Z tr P dp
  intro i hi ih w gw x r hr
  have oi := ord i hi
  obtain ⟨orr,_,_,incl⟩ := R.2 x r hr
  rw [recg i w gw x]
  constructor
  · rintro ⟨j,b,ji,gb,xb⟩
    have oj := ordMember oi ji
    have subr := (incl j oj).mpr fun z hz t ht => (ih j ji b gb z t ht).mp (xb z hz)
    rcases (ordinalComparison E Z r j orr oj).2.2.2.1.mp subr with e|e
    · exact oi.1 j ji r e
    · exact e.symm ▸ ji
  · intro ri
    obtain ⟨b,gb⟩ := (hg.1.2 r (tr i hi r ri)).exists
    refine ⟨r,b,ri,gb,?_⟩
    intro z hz
    obtain ⟨t,ht⟩ := (R.1 z).exists
    exact (ih r ri b gb z t ht).mpr ((incl r orr).mp (fun _ h => h) z hz t ht)

variable {T : Set M} [Nonempty T] {j : S → T}

omit [Nonempty M] in
private theorem move (el : SetTheory.elementary (sub E S) (sub E T) j)
    (p : ClassRec.Rel 0) (x y : S) (h : rel (sub E S) p x y) :
    rel (sub E T) p (j x) (j y) := by
  have k := el (HierarchyProof.closedApp p (0 : Fin 2) 1) ![x,y]
  exact (HierarchyProof.closedReal (E := sub E T) p (0 : Fin 2) 1 (j ∘ ![x,y])).mp
    (k.mp ((HierarchyProof.closedReal (E := sub E S) p (0 : Fin 2) 1 ![x,y]).mpr h))

private theorem nondecrease (Z : modelsZF E) (d : Down E S)
    (el : SetTheory.elementary (sub E S) (sub E T) j)
    (dj : Def₂ E (fun x y => ∃ z : S, z.val = x ∧ (j z).val = y))
    (b : S) (ob : isOrdSet E b.val) : ¬ E (j b).val b.val := by
  let P := fun x => ∀ y, (∃ z : S, z.val = x ∧ (j z).val = y) → ¬ E y x
  have dp : D E (fun s : Unit → M => P (s ())) :=
    D.all (R := fun s y => (∃ z : S, z.val = s () ∧ (j z).val = y) → ¬ E y (s ()))
      ((dj (some ()) none).imp (D.mem E none (some ())).neg)
  have step (x : M) (ih : ∀ y, E y x → P y) : P x := by
    rintro _ ⟨z,rfl,rfl⟩ hz
    let t : S := ⟨(j z).val,d _ _ hz z.property⟩
    exact ih t.val hz (j t).val ⟨t,rfl,rfl⟩
      ((el (Core.mem (0 : Fin 2) 1) ![t,z]).mp hz)
  exact step b.val (inductionSet Z ob.1 P dp fun x _ => step x) _ ⟨b,rfl,rfl⟩


theorem bound : Expected.bound.{u} := by
  intro V _ F h P Q _ _ hp hq k el dk v hv f hf x hx
  have Z : modelsZF F := fun σ hs => h σ (.inr hs)
  obtain ⟨r,q,H⟩ := cumulativeHierarchy.{u}
  have U := H F Z Fin.elim0
  have L := H (sub F P) (insideZF hp) Fin.elim0
  have W := H (sub F Q) (insideZF hq) Fin.elim0
  obtain ⟨a,oa,lim,cutoff⟩ := cut Z U.1 hv
  obtain ⟨s,hs⟩ := (L.1.1 f).exists
  obtain ⟨t,ht⟩ := (W.1.1 x).exists
  have fs := absoluteRank Z hp U.1 L f s hs
  have xt := absoluteRank Z hq U.1 W x t ht
  have ta := (cutoff _ _ xt).mp hx
  have sa : ¬ F s.val a := fun e => hf ((cutoff _ _ fs).mpr e)
  obtain ⟨b,ba,tb⟩ := lim _ ta
  have ob := ordMember oa ba
  have bs : F b s.val := by
    rcases (ordinalComparison F Z _ _ oa (U.1.2 _ _ fs).1).1 with e|e|e
    · exact (U.1.2 _ _ fs).1.1 a e b ba
    · exact e ▸ ba
    · exact (sa e).elim
  let β : P := ⟨b,hp.2.1 _ _ bs s.property⟩
  have oβ := (Absolute.ordIff Z (S := P) hp.2.1 β).mpr ob
  obtain ⟨A,hA⟩ := (L.2.2.1 β oβ).exists
  refine ⟨A,?_,?_⟩
  · obtain ⟨u,hu⟩ := (L.1.1 A).exists
    have au := absoluteRank Z hp U.1 L A u hu
    have le : setIncl (sub F P) u β :=
      ((L.1.2 A u hu).2.2.2 β oβ).mpr fun y hy z hz =>
        ((L.2.2.2.1 β A hA).2.2.2.2.2 y z hz).mp hy
    apply (cutoff _ _ au).mpr
    rcases (ordinalComparison _ (insideZF hp) u β (L.1.2 _ _ hu).1 oβ).2.2.2.1.mp le with e|e
    · exact oa.1 b ba u.val e
    · exact e.symm ▸ (show F β.val a from ba)
  · have moved := move (E := F) el q β A hA
    apply ((W.2.2.2.1 (k β) (k A) moved).2.2.2.2.2 x t ht).mpr
    have ok := (Absolute.ordIff Z (S := Q) hq.2.1 (k β)).mp (W.2.1 _ _ moved)
    change F t.val (k β).val
    rcases (ordinalComparison F Z β.val _ ob ok).1 with lt|eq|gt
    · exact ok.1 β.val lt _ tb
    · rw [← eq]
      exact tb
    · exact (nondecrease Z hp.2.1 el dk β ob gt).elim

end PC2D1.FND06.ImageRankCut
