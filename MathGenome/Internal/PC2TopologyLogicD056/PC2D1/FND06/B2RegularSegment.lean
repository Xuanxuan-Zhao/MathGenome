import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.B2RegularSegment
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 FirstOrder.Language
namespace PC2D1.FND06.B2RegularSegment
open DescentDiagram FiniteClosure PreExtender ExtenderTruth Core Core.ClassRec
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private HierarchyProof.closedApp HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
universe u
noncomputable section
variable {S : Model.{u}}

private theorem lt {a b : S.S.X} (h : S.S.r a b) :
    (S.val a).rank < (S.val b).rank :=
  ZFSet.rank_lt_of_mem ((memCollapse S.images S.inj).mpr h)

private theorem ord (a : S.S.X) : IsOrdinal S.S.r a ↔ isOrdSet S.S.r a :=
  (ordinalRealize S.S.r (fun _ => a) ()).2.1

private theorem rankTest (Z : modelsZF S.S.r) (wf : WellFounded S.S.r)
    {R} (hr : Rank.ranks S.S.r R) (b) (ob : isOrdSet S.S.r b) :
    ∀ x y, R x y → (S.S.r y b ↔ (S.val x).rank < (S.val b).rank) := by
  induction b using wf.induction with
  | h b ih =>
    intro x y h
    obtain ⟨oy,_,_,bound⟩ := hr.2 x y h
    rw [ZFSet.lt_rank_iff]
    constructor
    · intro hy
      refine ⟨_,(memCollapse S.images S.inj).mpr hy,ZFSet.rank_le_iff.mpr ?_⟩
      intro z hz
      obtain ⟨i,hi,rfl⟩ := (S.images _ _).mp hz
      obtain ⟨w,hw⟩ := (hr.1 i).exists
      exact (ih y hy oy i w hw).mp ((bound y oy).mp (fun _ => id) _ hi _ hw)
    · rintro ⟨z,hz,le⟩
      obtain ⟨d,hd,rfl⟩ := (S.images _ _).mp hz
      have od := ordMember ob hd
      have sub := (bound d od).mpr fun i hi w hw => (ih d hd od i w hw).mpr
        ((lt hi).trans_le le)
      rcases (ordinalComparison _ Z _ _ oy od).2.2.2.1.mp sub with h|rfl
      · exact ob.1 _ hd _ h
      · exact hd

structure Cut (S : Model.{u}) where
  zfc : SetTheory.models S.S.r Core.ZFC
  good : Good S.S
  β : S.S.X
  reg : Regular S.S β
  K : S.S.X
  level : ∀ x, S.S.r x K ↔ (S.val x).rank < (S.val β).rank
  room : ∀ α < (S.val β).rank, Order.succ α < (S.val β).rank
  ne : Nonempty (Below S.S.r K)

namespace Cut
variable (C : Cut S)
abbrev U := Below S.S.r C.K
abbrev D (x y : C.U) := S.S.r x.val y.val
instance : Nonempty C.U := C.ne
include C in
theorem z : modelsZF S.S.r := fun p h => C.zfc p (.inr h)
theorem down (x : C.U) {y} (h : S.S.r y x.val) : S.S.r y C.K :=
  (C.level _).mpr ((lt h).trans ((C.level _).mp x.property))
def X : Model.{u} where
  S := ⟨C.U,C.ne,C.D⟩
  val x := S.val x.val
  inj := fun _ _ h => Subtype.ext (S.inj h)
  images := by
    intro x y
    rw [S.images]
    exact ⟨fun ⟨i,h,e⟩ => ⟨⟨i,C.down x h⟩,h,e⟩,fun ⟨i,h,e⟩ => ⟨i.val,h,e⟩⟩

theorem diag : DomainCopy.Diagram C.D S.S.r (fun x y => x.val = y) := by
  constructor
  · rintro x _ y _ rfl rfl
    exact Subtype.ext_iff
  · rintro x _ y _ rfl rfl
    rfl
  · exact fun _ a _ => ⟨a.val,rfl⟩
  · rintro x _ rfl y hy
    exact ⟨⟨y,C.down x hy⟩,rfl⟩

theorem graphs (f a : C.U) : graphOn C.D f a ↔ graphOn S.S.r f.val a.val :=
  ⟨C.diag.graph rfl rfl,C.diag.rev.graph rfl rfl⟩

theorem values (f x y : C.U) :
    graphValue C.D f x y ↔ graphValue S.S.r f.val x.val y.val := by
  constructor
  · intro h
    obtain ⟨_,_,rfl,rfl,t⟩ := C.diag.val (g := f.val) rfl h
    exact t
  · intro h
    obtain ⟨a,b,u,v,t⟩ := C.diag.rev.val (g := f) rfl h
    rwa [show a = x from Subtype.ext u,show b = y from Subtype.ext v] at t

theorem inside (a : C.U) : (S.val a.val).rank < (S.val C.β).rank := (C.level _).mp a.property

theorem pack {a} {d : Ordinal.{u}} (hd : d < (S.val C.β).rank)
    (h : ∀ x, S.S.r x a → (S.val x).rank < d) : S.S.r a C.K := by
  apply (C.level _).mpr
  refine lt_of_le_of_lt (ZFSet.rank_le_iff.mpr ?_) hd
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (S.images _ _).mp hz
  exact h x hx

theorem sub {a b} (ha : S.S.r a C.K) (h : setIncl S.S.r b a) : S.S.r b C.K :=
  C.pack ((C.level _).mp ha) fun _ hx => lt (h _ hx)

theorem graphIn {a f} (ha : S.S.r a C.K) (hf : graphOn S.S.r f a)
    {d : Ordinal.{u}} (hd : d < (S.val C.β).rank)
    (h : ∀ i y, graphValue S.S.r f i y → (S.val y).rank < d) : S.S.r f C.K := by
  have hm := max_lt ((C.level _).mp ha) hd
  apply C.pack (C.room _ (C.room _ hm))
  intro z hz
  obtain ⟨x,hx,y,p⟩ := hf.2 z hz
  have l := lt_of_lt_of_le (lt hx) (le_max_left (S.val a).rank d)
  have r := lt_of_lt_of_le (h x y ⟨z,hz,p⟩) (le_max_right (S.val a).rank d)
  rw [(pairCollapse S.images S.inj).mp p,ZFSet.pair,ZFSet.rank_pair,ZFSet.rank_singleton,ZFSet.rank_pair]
  simp only [max_lt_iff,Order.succ_lt_succ_iff]
  exact ⟨l,l,r⟩

/-- Apply internal regularity to the graph of ranks, even for an externally
specified sequence whose graph is available in the ambient model. -/
theorem short {a f} (ha : S.S.r a C.β) (hf : graphOn S.S.r f a)
    (into : ∀ i y, graphValue S.S.r f i y → S.S.r y C.K) :
    S.S.r f C.K ∧ ∃ b, S.S.r b C.K ∧ ∀ i y, graphValue S.S.r f i y → S.S.r y b := by
  obtain ⟨r,q,H⟩ := cumulativeHierarchy.{u}
  have hr := (H S.S.r C.z Fin.elim0).1
  let p : Rel 1 := Core.exist (Core.eval (some (some (some 0))) (some (some none)) none ⊓
    HierarchyProof.closedApp r none (some none))
  have test (i z) : instanceRel S.S.r p ![f] i z ↔
      ∃ y, graphValue S.S.r f i y ∧ instanceRel S.S.r r Fin.elim0 y z := by
    let _ := Core.interpret S.S.r
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,
      HierarchyProof.closedReal,Option.elim]
    rfl
  have total (i) (hi : S.S.r i a) : ∃! z, instanceRel S.S.r p ![f] i z := by
    obtain ⟨y,hy,uy⟩ := hf.1.2 i hi
    obtain ⟨z,hz,uz⟩ := hr.1 y
    refine ⟨z,(test i z).mpr ⟨y,hy,hz⟩,?_⟩
    intro t ht
    obtain ⟨y',hy',ht'⟩ := (test i t).mp ht
    obtain rfl := uy _ hy'
    exact uz _ ht'
  obtain ⟨g,hg,vals⟩ := (exactGraph _ C.z p ![f] a total).exists
  obtain ⟨d,hd,bd⟩ := C.reg.2.2 a ha g hg (by
    intro i z _ hz
    obtain ⟨y,hy,t⟩ := (test i z).mp ((vals i z).mp hz).2
    exact (rankTest C.z C.good.1 hr _ C.reg.1.1 y z t).mpr
      ((C.level y).mp (into i y hy)))
  have bound (i y) (h : graphValue S.S.r f i y) : (S.val y).rank < (S.val d).rank := by
    obtain ⟨z,hz⟩ := (hr.1 y).exists
    have hi := (hf.1.1 i).mpr ⟨_,h⟩
    exact (rankTest C.z C.good.1 hr _ (ordMember C.reg.1.1 hd) y z hz).mp
      (bd i z hi ((vals i z).mpr ⟨hi,(test i z).mpr ⟨_,h,hz⟩⟩))
  obtain ⟨b,hb⟩ := (existsRange _ C.z f).exists
  refine ⟨C.graphIn ((C.level _).mpr (lt ha)) hf (lt hd) bound,b,C.pack (lt hd) ?_,
    fun i y h => (hb y).mpr ⟨i,h⟩⟩
  intro y hy
  obtain ⟨i,h⟩ := (hb y).mp hy
  exact bound i y h

theorem ordinalIff (a : C.U) : IsOrdinal C.D a ↔ IsOrdinal S.S.r a.val := by
  have abs (M : Model.{u}) (wf : WellFounded M.S.r) (x : M.S.X) :
      IsOrdinal M.S.r x ↔ (M.val x).IsOrdinal := by
    refine ⟨fun h => ordinalCollapse h M.images, fun h => (ord x).mpr ?_⟩
    have m := @memCollapse _ M.val M.images M.inj
    refine ⟨fun i hi j hj => (m).mp (h.mem_trans ((m).mpr hj) ((m).mpr hi)),?_,
      fun i _ => wf.irrefl.irrefl i,?_,?_⟩
    · intro b _ ex
      exact wf.has_min {i | M.S.r i b} ex
    · intro i hi j hj
      rcases (h.mem ((m).mpr hi)).mem_trichotomous (h.mem ((m).mpr hj)) with e|e|e
      · exact .inr (.inl ((m).mp e))
      · exact .inl (M.inj e)
      · exact .inr (.inr ((m).mp e))
    · intro i _ j _ k hk t
      exact (m).mp (h.mem_trans' ((m).mpr t.1) ((m).mpr t.2) ((m).mpr hk))
  exact (abs C.X (InvImage.wf Subtype.val C.good.1) a).trans (abs S C.good.1 a.val).symm

theorem omegaDown (w : C.U) (hw : Omega.leastInductive S.S.r w.val) :
    Omega.leastInductive C.D w := by
  obtain ⟨z,hz,ez⟩ := hw.1.1
  refine ⟨⟨⟨⟨z,C.down w hz⟩,hz,fun x => ez x.val⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := hw.1.2 _ hx
    exact ⟨⟨y,C.down w hy⟩,hy,fun i => (e i.val).trans
      (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
  · intro a h x hx
    refine hw.2 a.val ?_ x.val hx
    obtain ⟨b,hb,e⟩ := h.1
    refine ⟨⟨b.val,hb,fun i hi => e ⟨i,C.down b hi⟩ hi⟩,?_⟩
    intro i hi
    let I : C.U := ⟨i,C.down a hi⟩
    obtain ⟨j,hj,t⟩ := h.2 I hi
    refine ⟨j.val,hj,fun k => ⟨fun hk => ?_,?_⟩⟩
    · exact ((t ⟨k,C.down j hk⟩).mp hk).imp_right (congrArg Subtype.val)
    · rintro (hk|rfl)
      · exact (t ⟨k,C.down I hk⟩).mpr (.inl hk)
      · exact (t I).mpr (.inr rfl)

theorem ext : Ext C.X.S := by
  intro a b h
  apply Subtype.ext
  apply C.good.2.1
  exact fun x => ⟨fun hx => (h ⟨x,C.down a hx⟩).mp hx,
    fun hx => (h ⟨x,C.down b hx⟩).mpr hx⟩

theorem closed : CountablyClosed C.X.S := by
  obtain ⟨w,hw,hwβ⟩ := C.reg.2.1
  let W : C.U := ⟨w,(C.level _).mpr (lt hwβ)⟩
  intro b hb
  have ob : Omega.leastInductive C.D b := (UP.omegaReal _).mp hb
  have ow := C.omegaDown W hw
  have eq : b = W := C.ext b W fun x => ⟨ob.2 _ ow.1 x,ow.2 _ ob.1 x⟩
  subst b
  obtain ⟨e,ran,z,s,lists⟩ := C.good.2.2 w ((UP.omegaReal _).mpr hw)
  let E : ℕ → C.U := fun n => ⟨e n,C.down W ((ran _).mpr ⟨n,rfl⟩)⟩
  refine ⟨E,?_,fun x => z x.val,fun n x => (s n x.val).trans
    (or_congr Iff.rfl (show x.val = (E n).val ↔ (x : C.U) = E n from Subtype.ext_iff.symm)),?_⟩
  · intro x
    exact (ran x.val).trans (exists_congr fun n => (show x.val = (E n).val ↔ (x : C.U) = E n from Subtype.ext_iff.symm))
  · intro f
    obtain ⟨g,hg,v⟩ := lists (fun n => (f n).val)
    have small := (C.short hwβ hg (by
      intro i y h
      have hi := (hg.1.1 i).mpr ⟨y,h⟩
      obtain ⟨n,rfl⟩ := (ran i).mp hi
      rw [(hg.1.2 _ hi).unique h (v n)]
      exact (f n).property)).1
    let G : C.U := ⟨g,small⟩
    exact ⟨G,(C.graphs G W).mpr hg,fun n => (C.values G (E n) (f n)).mpr (v n)⟩

def Bounded {M : Type u} (r : M → M → Prop) (a : M) :=
  ∀ d, r d a → ∀ f, graphOn r f d →
    (∀ i y, r i d → graphValue r f i y → r y a) →
    ∃ b, r b a ∧ ∀ i y, r i d → graphValue r f i y → r y b

theorem bounded (a : C.U) (h : Bounded S.S.r a.val) : Bounded C.D a := by
  intro d hd f hf v
  obtain ⟨b,hb,t⟩ := h d.val hd f.val ((C.graphs f d).mp hf) (by
    intro i y hi hy
    obtain ⟨i',y',hi',hy',u⟩ := C.diag.rev.val (g := f) rfl hy
    change i'.val = i at hi'
    change y'.val = y at hy'
    subst i y
    exact v _ _ hi u)
  exact ⟨⟨b,C.down a hb⟩,hb,fun i y hi hy => t _ _ hi ((C.values f i y).mp hy)⟩

theorem above (a : C.U) (h : ∃ w, Omega.leastInductive S.S.r w ∧ S.S.r w a.val) :
    ∃ w, Omega.leastInductive C.D w ∧ C.D w a := by
  obtain ⟨w,hw,h⟩ := h
  exact ⟨_,C.omegaDown ⟨w,C.down a h⟩ hw,h⟩

theorem regular (a : C.U) (h : Regular S.S a.val) : Regular C.X.S a := by
  refine ⟨⟨(ord (S := C.X) a).mp ((C.ordinalIff a).mpr ((ord _).mpr h.1.1)),?_⟩,
    C.above a h.2.1,C.bounded a h.2.2⟩
  rintro t ht ⟨f,hf,ran,inj⟩
  apply h.1.2 t.val ht
  refine ⟨f.val,(C.graphs f a).mp hf,?_,?_⟩
  · intro y
    constructor
    · intro hy
      let Y : C.U := ⟨y,C.down t hy⟩
      obtain ⟨x,hx⟩ := (ran Y).mp hy
      exact ⟨x.val,(C.values f x Y).mp hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨i,j,_,e,v⟩ := C.diag.rev.val (g := f) rfl hx
      change j.val = y at e
      subst y
      exact (ran j).mpr ⟨i,v⟩
  · intro x y z hx hy
    obtain ⟨i,k,ei,ek,v⟩ := C.diag.rev.val (g := f) rfl hx
    obtain ⟨j,l,ej,el,w⟩ := C.diag.rev.val (g := f) rfl hy
    change i.val = x at ei
    change j.val = y at ej
    have kl : k = l := Subtype.ext (Eq.trans ek (Eq.symm el))
    subst l
    exact ei.symm.trans ((congrArg Subtype.val (inj i j k v w)).trans ej)

theorem inaccessible (a : C.U) (h : Iteration.Inaccessible S.S a.val) :
    Iteration.Inaccessible C.X.S a := by
  refine ⟨(C.ordinalIff a).mpr h.1,C.above a h.2.1,C.bounded a h.2.2.1,?_⟩
  rintro d hd ⟨f,hf,sub,inj⟩
  apply h.2.2.2 d.val hd
  refine ⟨f.val,(C.graphs f a).mp hf,?_,?_⟩
  · intro x y hx hy z hz
    obtain ⟨i,j,ei,ej,v⟩ := C.diag.rev.val (g := f) rfl hy
    change i.val = x at ei
    change j.val = y at ej
    subst x y
    exact sub i j hx v ⟨z,C.down j hz⟩ hz
  · intro x y z hx hy u v
    obtain ⟨i,k,ei,ek,w⟩ := C.diag.rev.val (g := f) rfl u
    obtain ⟨j,l,ej,el,t⟩ := C.diag.rev.val (g := f) rfl v
    change i.val = x at ei
    change j.val = y at ej
    have kl : k = l := Subtype.ext (Eq.trans ek (Eq.symm el))
    subst l x y
    exact congrArg Subtype.val (inj i j k hx hy w t)

theorem choice : Core.satisfies C.D Core.choiceAx default := by
  apply (choiceSemantics C.D).mpr
  rintro I A ⟨g,h⟩
  have ga := (C.graphs A I).mp g
  obtain ⟨f,hf,s⟩ := (choiceSemantics _).mp (C.zfc _ (.inl rfl)) I.val A.val ⟨ga,by
    intro i hi y hy
    obtain ⟨j,k,ej,ek,v⟩ := C.diag.rev.val (g := A) rfl hy
    change j.val = i at ej
    change k.val = y at ek
    subst i y
    obtain ⟨x,hx⟩ := h j hi k v
    exact ⟨x.val,hx⟩⟩
  have small : S.S.r f C.K := by
    apply C.graphIn I.property hf (C.inside A)
    intro i x hx
    have hi := (hf.1.1 i).mpr ⟨_,hx⟩
    obtain ⟨y,hy⟩ := (ga.1.1 i).mp hi
    obtain ⟨t,ht,vt⟩ := s i hi y hy
    obtain rfl := (hf.1.2 i hi).unique hx vt
    obtain ⟨p,hp,_,_,b,hb,hp'⟩ := hy
    exact (lt ht).trans ((lt ((hb y).mpr (.inr rfl))).trans
      ((lt ((hp' b).mpr (.inr rfl))).trans (lt hp)))
  let F : C.U := ⟨f,small⟩
  refine ⟨F,(C.graphs F I).mpr hf,?_⟩
  intro i hi y hy
  obtain ⟨x,hx,v⟩ := s _ hi _ ((C.values A i y).mp hy)
  exact ⟨⟨x,C.down y hx⟩,hx,(C.values F i _).mpr v⟩

theorem sep {n} (p : Form (Option (Fin n))) :
    Core.satisfies C.D (Core.separation p) default := by
  apply (separationSemantics C.D p).mpr
  intro a v
  let j : Option (Fin (n+1)) := some 0
  let t := translate (Core.mem none (some j)) (Option.map Fin.succ) p
  let w : Fin (n+1) → S.S.X := Fin.cons C.K (Subtype.val ∘ v)
  obtain ⟨b,hb,_⟩ := exactSubset _ C.z t w a.val
  refine ⟨⟨b,C.sub a.property (fun x hx => ((hb x).mp hx).1)⟩,?_⟩
  intro x
  apply (hb x.val).trans
  apply and_congr_right'
  symm
  apply interpretation S.S.r {x | S.S.r x C.K} (Core.mem none (some j)) (Option.map Fin.succ)
    p (fun i => i.elim x v) (fun i => i.elim x.val w)
  · rintro (_|i)
    · rfl
    · simp [w]
  · intro z
    rfl

theorem base : SetTheory.models C.D ({Core.extensionalityAx, Core.emptySetAx, Core.pairingAx,
    Core.unionAx, Core.powerSetAx, Core.infinityAx, Core.foundationAx, Core.choiceAx} ∪
    {σ | ∃ n : ℕ, ∃ p : Form (Option (Fin n)), σ = Core.separation p}) := by
  have ambient := (localOfZFC C.zfc C.β).1
  obtain ⟨o,ho,ltβ⟩ := C.reg.2.1
  let O : C.U := ⟨o,(C.level _).mpr (lt ltβ)⟩
  have inf := (C.omegaDown O ho).1
  intro σ h
  rcases h with h|⟨_,p,rfl⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (extensionalitySemantics _).mpr C.ext
    · obtain ⟨e,_,he⟩ := inf.1
      exact (emptySetSemantics _).mpr ⟨e,he⟩
    · apply (pairingSemantics _).mpr
      intro a b
      obtain ⟨p,hp⟩ := (pairingSemantics _).mp (ambient _ (.inl (by simp))) a.val b.val
      have small : S.S.r p C.K := by
        apply (C.level _).mpr
        rw [(twoCollapse S.images S.inj).mp hp,ZFSet.rank_pair]
        exact max_lt (C.room _ (C.inside a)) (C.room _ (C.inside b))
      exact ⟨⟨p,small⟩,fun i => (hp i.val).trans
        (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
    · apply (unionSemantics _).mpr
      intro a
      obtain ⟨b,hb⟩ := (unionSemantics _).mp (ambient _ (.inl (by simp))) a.val
      have small : S.S.r b C.K := by
        apply C.pack (C.inside a)
        intro x hx
        obtain ⟨y,hy,hxy⟩ := (hb x).mp hx
        exact (lt hxy).trans (lt hy)
      refine ⟨⟨b,small⟩,fun x => (hb x.val).trans ?_⟩
      exact ⟨fun ⟨y,hy,hx⟩ => ⟨⟨y,C.down a hy⟩,hy,hx⟩,fun ⟨y,hy,hx⟩ => ⟨y.val,hy,hx⟩⟩
    · apply (powerSetSemantics _).mpr
      intro a
      obtain ⟨b,hb⟩ := (powerSetSemantics _).mp (ambient _ (.inl (by simp))) a.val
      have small : S.S.r b C.K := by
        apply C.pack (C.room _ (C.inside a))
        intro x hx
        apply Order.lt_succ_iff.mpr
        apply ZFSet.rank_le_iff.mpr
        intro y hy
        obtain ⟨i,hi,rfl⟩ := (S.images _ _).mp hy
        exact lt ((hb x).mp hx i hi)
      refine ⟨⟨b,small⟩,fun x => (hb x.val).trans ?_⟩
      exact ⟨fun h y => h y.val,fun h y hy => h ⟨y,C.down x hy⟩ hy⟩
    · exact (infinitySemantics _).mpr ⟨O,inf⟩
    · apply (foundationSemantics _).mpr
      rintro a ⟨x,hx⟩
      obtain ⟨y,hy,t⟩ := (foundationSemantics _).mp
        (ambient _ (.inl (by simp))) a.val ⟨x.val,hx⟩
      exact ⟨⟨y,C.down a hy⟩,hy,fun i => t i.val⟩
    · exact C.choice
  · exact C.sep p

theorem theory (a : C.U) (oa : IsOrdinal C.D a) : LocalTheory C.X.S a := by
  have ha : S.S.r a.val C.β :=
    (memCollapse S.images S.inj).mp (((ordinalCollapse ((C.ordinalIff a).mp oa) S.images).rank_lt_iff_mem
      (ordinalCollapse ((ord _).mpr C.reg.1.1) S.images)).mp (C.inside a))
  refine ⟨C.base,?_⟩
  intro n p v
  let _ := Core.interpret S.S.r
  let R (i y : C.U) := Core.satisfies C.D p (fun j => j.elim y (fun k => k.elim i v))
  let slot := Option.map (Option.map (Fin.succ : Fin n → Fin (n+1)))
  let k : Option (Option (Fin (n+1))) := some (some 0)
  let guard := Core.mem none (some k)
  let q : Rel (n+1) := Core.mem none k ⊓ Core.translate guard slot p
  let w : Fin (n+1) → S.S.X := Fin.cons C.K (Subtype.val ∘ v)
  have test (i : C.U) (y : S.S.X) :
      instanceRel S.S.r q w i.val y ↔ ∃ t : S.S.r y C.K, R i ⟨y,t⟩ := by
    have eq (t : S.S.r y C.K) : R i ⟨y,t⟩ ↔ Core.truth S.S.r (Core.translate guard slot p)
        (fun j => j.elim y (fun l => l.elim i.val w)) := by
      apply interpretation S.S.r {x | S.S.r x C.K} guard slot p
        (fun j => j.elim (⟨y,t⟩ : C.U) (fun l => l.elim i v))
      · rintro (_|(_|j)) <;> simp [slot,w,Option.elim]
        rfl
      · intro z
        rfl
    constructor
    · intro h
      have s : S.S.r y C.K ∧ Core.truth S.S.r (Core.translate guard slot p)
          (fun j => j.elim y (fun l => l.elim i.val w)) := Formula.realize_inf.mp h
      exact ⟨s.1,(eq s.1).mpr s.2⟩
    · rintro ⟨t,h⟩
      exact Formula.realize_inf.mpr ⟨t,(eq t).mp h⟩
  have build (tot : ∀ i, C.D i a → ∃ y, R i y) :
      ∃ b f, graphOn C.D f a ∧ ∀ i, C.D i a →
        ∃ y, C.D y b ∧ graphValue C.D f i y ∧ R i y := by
    obtain ⟨f,hf,sel⟩ := Los.chooseGraph C.z (C.zfc _ (.inl rfl)) q w (I := a.val) (by
      intro i hi
      let I : C.U := ⟨i,C.down a hi⟩
      obtain ⟨y,hy⟩ := tot I hi
      exact ⟨y.val,(test I _).mpr ⟨y.property,hy⟩⟩)
    obtain ⟨small,b,hb,ran⟩ := C.short ha hf (by
      intro i y h
      have hi := (hf.1.1 i).mpr ⟨_,h⟩
      exact ((test ⟨i,C.down a hi⟩ y).mp (sel i hi y h)).choose)
    let F : C.U := ⟨f,small⟩
    refine ⟨⟨b,hb⟩,F,(C.graphs F a).mpr hf,?_⟩
    intro i hi
    obtain ⟨y,hy⟩ := (hf.1.2 _ hi).exists
    obtain ⟨t,ht⟩ := (test i y).mp (sel _ hi y hy)
    exact ⟨⟨y,t⟩,ran _ _ hy,(C.values F i _).mpr hy,ht⟩
  constructor
  · intro tot
    obtain ⟨b,_,_,h⟩ := build tot
    refine ⟨b,fun i hi => ?_⟩
    obtain ⟨y,t,_,r⟩ := h i hi
    exact ⟨y,t,r⟩
  · intro tot
    obtain ⟨_,f,hf,h⟩ := build tot
    refine ⟨f,hf,fun i hi => ?_⟩
    obtain ⟨y,_,t,r⟩ := h i hi
    exact ⟨y,t,r⟩
end Cut

theorem segment : Expected.segment.{u} := by
  intro M zfc good β reg
  have Z : modelsZF M.S.r := fun p h => zfc p (.inr h)
  obtain ⟨r,q,H⟩ := cumulativeHierarchy.{u}
  have hh := H M.S.r Z Fin.elim0
  obtain ⟨K,hK⟩ := (hh.2.2.1 β reg.1.1).exists
  have level (x) : M.S.r x K ↔ (M.val x).rank < (M.val β).rank := by
    obtain ⟨y,hy⟩ := (hh.1.1 x).exists
    exact ((hh.2.2.2.1 _ _ hK).2.2.2.2.2 x y hy).trans
      (rankTest Z good.1 hh.1 β reg.1.1 x y hy)
  obtain ⟨w,hw,hwβ⟩ := reg.2.1
  have lim := infiniteInitialLimit _ Z β w reg.1 hw (reg.1.1.1 _ hwβ)
  have room (α) (h : α < (M.val β).rank) : Order.succ α < (M.val β).rank := by
    obtain ⟨z,hz,le⟩ := ZFSet.lt_rank_iff.mp h
    obtain ⟨x,hx,rfl⟩ := (M.images _ _).mp hz
    obtain ⟨y,hy,l⟩ := higher reg.1.1 lim hx
    exact (Order.succ_le_iff.mpr (le.trans_lt (lt l))).trans_lt (lt hy)
  let C : Cut M := ⟨zfc,good,β,reg,K,level,room,⟨⟨w,(level _).mpr (lt hwβ)⟩⟩⟩
  refine ⟨C.X,?_,C.closed,?_⟩
  · intro z
    rw [Model.set,ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,rfl,C.inside x⟩
    · rintro ⟨x,rfl,h⟩
      exact ⟨⟨x,(level x).mpr h⟩,rfl⟩
  · intro i x eq
    have e : i.val = x := M.inj eq
    subst x
    exact ⟨C.theory i,C.regular i,C.inaccessible i⟩

end
end PC2D1.FND06.B2RegularSegment
