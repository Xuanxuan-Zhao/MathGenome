import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SmallFamily

universe u
namespace PC2D1.FND04.SmallFamily
open SetFamilies ZFSet

variable {κ : Cardinal.{u}} {x : ZFSet.{u}}

theorem card_lt (h : κ.IsInaccessible) (hx : x ∈ vonNeumann κ.ord) :
    x.card < κ := by
  refine (card_mono (subset_vonNeumann_self x)).trans_lt ?_
  rw [card_vonNeumann]
  exact (Cardinal.preBeth_lt_preBeth.mpr (mem_vonNeumann.mp hx)).trans_eq h.preBeth_ord

theorem range_mem (h : κ.IsInaccessible) (hx : x ∈ vonNeumann κ.ord)
    (B : Family x) (hb : ∀ i, B i ∈ vonNeumann κ.ord) :
    ZFSet.range B ∈ vonNeumann κ.ord := by
  rw [mem_vonNeumann, rank_range]
  apply Ordinal.lift_iSup_lt_of_lt_cof
  · rw [cardinalMk_coe_sort, Cardinal.lift_lift, ← Ordinal.lift_cof,
      h.isRegular.cof_ord, Cardinal.lift_lt]
    exact card_lt h hx
  · exact fun i => (Cardinal.isSuccLimit_ord h.aleph0_lt.le).succ_lt
      (mem_vonNeumann.mp (hb i))

theorem closure : Expected.closure.{u} := by
  intro κ h U
  have lim := Cardinal.isSuccLimit_ord h.aleph0_lt.le
  have he : (∅ : ZFSet) ∈ U := by
    rw [show U = vonNeumann κ.ord from rfl, mem_vonNeumann, rank_empty]
    exact lim.pos
  have ins : ∀ {a b : ZFSet}, a ∈ U → b ∈ U → insert a b ∈ U := by
    intro a b ha hb
    apply mem_vonNeumann.mpr
    rw [rank_insert]
    exact max_lt (lim.succ_lt (mem_vonNeumann.mp ha)) (mem_vonNeumann.mp hb)
  have pow : ∀ {a : ZFSet}, a ∈ U → powerset a ∈ U := by
    intro a ha
    apply mem_vonNeumann.mpr
    rw [rank_powerset]
    exact lim.succ_lt (mem_vonNeumann.mp ha)
  refine ⟨isTransitive_vonNeumann _, he, ?_, ?_⟩
  · apply mem_vonNeumann.mpr
    rw [Ordinal.rank_toZFSet, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]
    exact h.aleph0_lt
  intro a ha
  refine ⟨card_lt h ha, pow ha, mem_vonNeumann.mpr
    ((rank_sUnion_le a).trans_lt (mem_vonNeumann.mp ha)),
    fun _ hz => mem_vonNeumann_of_subset hz ha, ?_⟩
  intro b hb
  have hab : a ∪ b ∈ U := by
    apply mem_vonNeumann.mpr
    rw [rank_union]
    exact max_lt (mem_vonNeumann.mp ha) (mem_vonNeumann.mp hb)
  refine ⟨ins ha hb, hab, ?_, mem_vonNeumann_of_subset ?_ (pow (pow hab))⟩
  · exact ins (ins ha he) (ins (ins ha (ins hb he)) he)
  · unfold ZFSet.prod pairSep
    exact sep_subset

theorem families : Expected.families.{u} := by
  intro κ h U A ha B hb
  have hr := range_mem h ha B hb
  have ops := (closure κ h).2.2.2
  have product : ∀ Y ∈ U, prod A Y ∈ U :=
    fun Y hy => ((ops A ha).2.2.2.2 Y hy).2.2.2
  have hu : ZFSet.iUnion B ∈ U := (ops _ hr).2.2.1
  have hg : graph A B ∈ U := by
    apply mem_vonNeumann_of_subset _ (product _ hr)
    intro z hz
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hz
    exact pair_mem_prod.mpr ⟨a.property, mem_range_self (f := B) a⟩
  have he : extend B ∈ U := by
    apply mem_vonNeumann_of_subset _ (product _ hu)
    intro z hz
    obtain ⟨a, hz⟩ := mem_iUnion.mp hz
    obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hz
    exact pair_mem_prod.mpr ⟨a.property, mem_iUnion.mpr ⟨a, b.property⟩⟩
  have hs : functionSet B ⊆ powerset (extend B) := by
    intro f hf
    obtain ⟨t, rfl⟩ := ZFSet.mem_range.mp hf
    apply mem_powerset.mpr
    intro z hz
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hz
    exact (tag B a (t a)).property
  exact ⟨⟨_, mem_vonNeumann.mp hr, fun a => rank_lt_of_mem (mem_range_self (f := B) a)⟩,
    hr, hg, he, hu, hs, mem_vonNeumann_of_subset hs (ops _ he).2.1⟩

end PC2D1.FND04.SmallFamily
