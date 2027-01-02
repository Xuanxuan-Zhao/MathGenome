import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CollapseOrder

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.CollapseOrder

theorem mem_product {I p : ZFSet.{u}} : p ∈ product I ↔ condition I p := by
  refine ZFSet.mem_sep.trans ⟨And.right, fun h => ⟨ZFSet.mem_powerset.mpr ?_, h⟩⟩
  intro z hz
  obtain ⟨ξ,hξ,n,hn,a,ha,rfl⟩ := h.2.1 z hz
  exact ZFSet.mem_prod.mpr ⟨ξ,hξ,_,ZFSet.mem_prod.mpr
    ⟨n,hn,a,ZFSet.mem_sUnion.mpr ⟨ξ,hξ,ha⟩,rfl⟩,rfl⟩

theorem stronger_iff {P q p : ZFSet.{u}} :
    ForceData.stronger (order P) q p ↔ q ∈ P ∧ p ∈ P ∧ p ⊆ q := by
  refine (ExternalGround.values _ _ _).trans (ZFSet.mem_pairSep.trans ?_)
  constructor
  · rintro ⟨x,hx,y,hy,e,h⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact ⟨hx,hy,h⟩
  · rintro ⟨hq,hp,h⟩
    exact ⟨_,hq,_,hp,rfl,h⟩

theorem order_laws {P : ZFSet.{u}} (h : top ∈ P) :
    Core.Forcing.isForcing ForceData.Vmem P (order P) top := by
  refine ⟨⟨⟨⟨_,h⟩,?_,?_,?_⟩,?_⟩,h,?_⟩
  · intro z hz
    obtain ⟨q,hq,p,hp,e,_⟩ := ZFSet.mem_pairSep.mp hz
    exact ⟨q,hq,p,hp,(ExternalGround.pairs _ _ _).mpr e⟩
  · exact fun p hp => stronger_iff.mpr ⟨hp,hp,fun _ hz => hz⟩
  · intro r q p hr _ hp hrq hqp
    exact stronger_iff.mpr ⟨hr,hp,fun _ hz =>
      (stronger_iff.mp hrq).2.2 ((stronger_iff.mp hqp).2.2 hz)⟩
  · intro p q _ _ hpq hqp
    exact ZFSet.ext fun _ => ⟨fun hz => (stronger_iff.mp hqp).2.2 hz,
      fun hz => (stronger_iff.mp hpq).2.2 hz⟩
  · exact fun p hp => stronger_iff.mpr ⟨hp,h,fun z hz => (ZFSet.notMem_empty z hz).elim⟩

theorem API.productOrder : Expected.productOrder.{u} := by
  intro I
  apply order_laws
  rw [mem_product]
  simp [condition, top]
  exact (show (∅ : ZFSet.{u}).toSet = ∅ from ZFSet.coe_empty).symm ▸ Set.finite_empty

theorem API.factorOrder : Expected.factorOrder.{u} := by
  intro ξ
  apply order_laws
  simp [factor, top, ZFSet.mem_powerset, ZFSet.subset_def]
  exact (show (∅ : ZFSet.{u}).toSet = ∅ from ZFSet.coe_empty).symm ▸ Set.finite_empty

theorem API.recover : Expected.recover.{u} := by
  intro κ δ p hp
  apply ZFSet.ext
  intro z
  rw [combine, ZFSet.mem_union, project, project, ZFSet.mem_sep, ZFSet.mem_sep]
  refine ⟨fun h => h.elim And.left And.left, fun hz => ?_⟩
  obtain ⟨ξ,hξ,n,_,a,_,e⟩ := (mem_product.mp hp).2.1 z hz
  by_cases h : ξ ∈ δ
  · exact .inl ⟨hz,ξ,ZFSet.mem_inter.mpr ⟨hξ,h⟩,_,e⟩
  · exact .inr ⟨hz,ξ,ZFSet.mem_sep.mpr ⟨hξ,h⟩,_,e⟩

theorem project_mem {I p : ZFSet.{u}} (J : ZFSet.{u}) (hp : p ∈ product I) :
    project J p ∈ product J := by
  obtain ⟨fin,typed,uniq⟩ := mem_product.mp hp
  refine mem_product.mpr ⟨fin.subset (fun _ h => (ZFSet.mem_sep.mp h).1), ?_,
    fun _ _ _ _ h k => uniq _ _ _ _ (ZFSet.mem_sep.mp h).1 (ZFSet.mem_sep.mp k).1⟩
  intro z hz
  obtain ⟨h,ξ,hξ,t,rfl⟩ := ZFSet.mem_sep.mp hz
  obtain ⟨η,_,n,hn,a,ha,e⟩ := typed _ h
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
  exact ⟨ξ,hξ,n,hn,a,ha,rfl⟩

theorem coordinate_mem {I p : ZFSet.{u}} (ξ : ZFSet.{u}) (hp : p ∈ product I) :
    coordinate ξ p ∈ factor ξ := by
  obtain ⟨fin,_,uniq⟩ := mem_product.mp hp
  refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr (fun _ h => (ZFSet.mem_sep.mp h).1),
    ?_,fun n a b h k => uniq ξ n a b (ZFSet.mem_sep.mp h).2 (ZFSet.mem_sep.mp k).2⟩
  exact (fin.preimage (f := ZFSet.pair ξ)
    (fun _ _ _ _ e => (ZFSet.pair_inj.mp e).2)).subset (fun _ h => (ZFSet.mem_sep.mp h).2)

theorem entry_index {I p ξ n a : ZFSet.{u}} (hp : p ∈ product I)
    (h : entry ξ n a ∈ p) : ξ ∈ I := by
  obtain ⟨η,hη,_,_,_,_,e⟩ := (mem_product.mp hp).2.1 _ h
  exact (ZFSet.pair_inj.mp e).1.symm ▸ hη

theorem combine_mem {I J p q : ZFSet.{u}} (hd : ∀ ξ ∈ I, ξ ∉ J)
    (hp : p ∈ product I) (hq : q ∈ product J) :
    combine p q ∈ product (I ∪ J) := by
  obtain ⟨fp,tp,up⟩ := mem_product.mp hp
  obtain ⟨fq,tq,uq⟩ := mem_product.mp hq
  refine mem_product.mpr ⟨(fp.union fq).subset (fun _ h => ZFSet.mem_union.mp h),?_,?_⟩
  · intro z hz
    rcases ZFSet.mem_union.mp hz with h|h
    · obtain ⟨ξ,hξ,t⟩ := tp z h
      exact ⟨ξ,ZFSet.mem_union.mpr (.inl hξ),t⟩
    · obtain ⟨ξ,hξ,t⟩ := tq z h
      exact ⟨ξ,ZFSet.mem_union.mpr (.inr hξ),t⟩
  · intro ξ n a b ha hb
    rcases ZFSet.mem_union.mp ha with h|h <;> rcases ZFSet.mem_union.mp hb with k|k
    · exact up ξ n a b h k
    · exact (hd ξ (entry_index hp h) (entry_index hq k)).elim
    · exact (hd ξ (entry_index hp k) (entry_index hq h)).elim
    · exact uq ξ n a b h k

theorem empty_product : product (∅ : ZFSet.{u}) = {top} := by
  apply ZFSet.ext
  intro p
  rw [ZFSet.mem_singleton]
  constructor
  · intro hp
    apply (ZFSet.eq_empty p).mpr
    intro z hz
    obtain ⟨ξ,hξ,_⟩ := (mem_product.mp hp).2.1 z hz
    exact ZFSet.notMem_empty ξ hξ
  · rintro rfl
    exact (API.productOrder ∅).2.1

namespace API
abbrev context := @PC2D1.FND06.CollapseOrder.context
abbrev condition := @PC2D1.FND06.CollapseOrder.condition
abbrev top := @PC2D1.FND06.CollapseOrder.top
abbrev indices := @PC2D1.FND06.CollapseOrder.indices
abbrev factor := @PC2D1.FND06.CollapseOrder.factor
abbrev product := @PC2D1.FND06.CollapseOrder.product
abbrev full := @PC2D1.FND06.CollapseOrder.full
abbrev order := @PC2D1.FND06.CollapseOrder.order
abbrev below := @PC2D1.FND06.CollapseOrder.below
abbrev above := @PC2D1.FND06.CollapseOrder.above
abbrev initial := @PC2D1.FND06.CollapseOrder.initial
abbrev tail := @PC2D1.FND06.CollapseOrder.tail
abbrev project := @PC2D1.FND06.CollapseOrder.project
abbrev coordinate := @PC2D1.FND06.CollapseOrder.coordinate
abbrev tag := @PC2D1.FND06.CollapseOrder.tag
abbrev combine := @PC2D1.FND06.CollapseOrder.combine
abbrev entry := @PC2D1.FND06.CollapseOrder.entry
abbrev splitAtCut := @PC2D1.FND06.CollapseOrder.splitAtCut
end API
end PC2D1.FND06.CollapseOrder
