import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Reduction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankRefinement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ClosedStability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_13

namespace PC2D1.FND06.Difference
open Ordinal Set BorelLevels TopologicalSpace Topology OrdinalApprox
universe u v
variable {X : Type u} [t : TopologicalSpace X] {ξ : Ordinal.{0}} {A : Set X}

theorem parity : Expected.parity.{u} := by
  intro Y _ η B
  constructor
  · rintro ⟨θ,hθ,F,H,h,d,rfl⟩
    refine ⟨θ,hθ,fun i => (F i)ᶜ,fun i => (H i)ᶜ,
      fun i => ⟨(h i).1,(h i).2.1,compl_subset_compl.mpr (h i).2.2⟩,
      fun i j e => compl_subset_compl.mpr (d i j e),?_⟩
    intro x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi,hn⟩
      exact ⟨i,hn,fun e => e hi,fun j e hj => hj (d j i e hi)⟩
    · rintro ⟨i,hn,hi,_⟩
      exact ⟨i,not_not.mp hi,hn⟩
  · rintro ⟨θ,hθ,L,U,h,d,e⟩
    refine ⟨θ,hθ,fun i => (L i)ᶜ,fun i => (U i)ᶜ,fun i => ⟨?_,?_,
      compl_subset_compl.mpr (h i).2.2⟩,fun i j hij => compl_subset_compl.mpr (d i j hij),?_⟩
    · simpa [BorelLevels.Multiplicative] using (h i).1
    · simpa [BorelLevels.Multiplicative] using (h i).2.1
    ext x
    rw [e, mem_iUnion]
    constructor
    · rintro ⟨i,hi,hn,_⟩
      exact ⟨i,hn,fun a => a hi⟩
    · rintro ⟨i,hn,hi⟩
      exact ⟨i,not_not.mp hi,hn,fun j hj a => hn (d j i hj a)⟩

section Metric
variable [MetrizableSpace X]

private theorem countUnion {ι : Type*} [Countable ι] (h : 1 ≤ ξ)
    (a : ι → Set X) (ha : ∀ i, Additive ξ (a i)) : Additive ξ (⋃ i, a i) := by
  rcases (range a).eq_empty_or_nonempty with e | ne
  · rw [← sUnion_range, e, sUnion_empty]
    rcases h.eq_or_lt with rfl | l
    · exact additive_one.mpr isOpen_empty
    exact additive_raise le_rfl l (additive_one.mpr isOpen_empty)
  obtain ⟨b,hb⟩ := (countable_range a).exists_eq_range ne
  rw [← sUnion_range,hb,sUnion_range]
  apply additive_iUnion h
  intro n
  obtain ⟨i,hi⟩ := show b n ∈ range a by rw [hb]; exact mem_range_self _
  rw [← hi]
  exact ha i

theorem selected : Expected.selected.{u} := by
  classical
  intro Y _ _ η h θ ht T m a S
  have := (Cardinal.countable_Iio_of_lt_omega_one ht).to_subtype
  let L := fun i : Iio θ => ⋃ j : Iio i, T j.val
  let U := fun i => if i ∈ S then T i else L i
  have l (i) : Additive η (L i) := countUnion h _ fun j : Iio i => a j.val
  have sub (i) : L i ⊆ T i := iUnion_subset fun j => m (le_of_lt j.property)
  have sub' (i) : U i ⊆ T i := by unfold U; split; exact Subset.rfl; exact sub i
  apply (parity η _).mpr
  refine ⟨θ,ht,L,U,fun i => ⟨l i,?_,?_⟩,fun i j e =>
    (sub' i).trans (subset_iUnion (fun k : Iio j => T k.val) ⟨i,e⟩),?_⟩
  · unfold U
    split
    · exact a _
    · exact l _
  · unfold U
    split
    · exact sub _
    · exact Subset.rfl
  intro x
  constructor
  · rintro ⟨i,si,hi,hn⟩
    refine ⟨i,by simpa [U,si] using hi,?_,fun j e hj => hn j e (sub' j hj)⟩
    intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact hn j j.property hj
  · rintro ⟨i,hi,hn,_⟩
    have si : i ∈ S := by
      by_contra en
      exact hn (by simpa [U,en] using hi)
    exact ⟨i,si,sub' i hi,fun j e hj => hn (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)⟩

private theorem countInter {ι : Type*} [Countable ι] (h : 1 ≤ ξ)
    (a : ι → Set X) (ha : ∀ i, Multiplicative ξ (a i)) : Multiplicative ξ (⋂ i, a i) := by
  unfold BorelLevels.Multiplicative
  rw [compl_iInter]
  exact countUnion h _ ha

theorem upper (h : 1 ≤ ξ) (ha : Hierarchy ξ A) : Ambiguous (ξ + 1) A := by
  obtain ⟨θ,ht,F,H,b,d,rfl⟩ := ha
  have := (Cardinal.countable_Iio_of_lt_omega_one ht).to_subtype
  have e : ξ < ξ + 1 := Order.lt_add_one_iff.mpr le_rfl
  have p := h.trans e.le
  have diff {s t : Set X} (hs : Multiplicative ξ s) (ht : Multiplicative ξ t) :
      Additive (ξ + 1) (s \ t) :=
    additive_inter p (of_lower_mult h e hs) (additive_raise h e ht)
  refine ⟨countUnion p _ fun i => diff (b i).1 (b i).2.1,?_⟩
  let P := fun i : Iio θ => ⋂ j : Iio i, H j.val
  have eq : (⋃ i, F i \ H i)ᶜ = (⋂ i, H i) ∪ ⋃ i, P i \ F i := by
    ext x
    constructor
    · intro hx
      let S := {i | x ∉ H i}
      by_cases hn : S.Nonempty
      · let i := wellFounded_lt.min S hn
        have hi : x ∉ H i := wellFounded_lt.min_mem S hn
        refine Or.inr (mem_iUnion.mpr ⟨i,mem_iInter.mpr fun j => ?_,
          fun hf => hx (mem_iUnion.mpr ⟨i,hf,hi⟩)⟩)
        by_contra hj
        exact wellFounded_lt.not_lt_min S (show j.val ∈ S from hj) j.property
      · exact Or.inl (mem_iInter.mpr fun i => by by_contra hi; exact hn ⟨i,hi⟩)
    · intro hx hmem
      obtain ⟨j,hf,hh⟩ := mem_iUnion.mp hmem
      rcases hx with hx | hx
      · exact hh (mem_iInter.mp hx j)
      obtain ⟨i,hi,hn⟩ := mem_iUnion.mp hx
      rcases lt_trichotomy j i with l | rfl | l
      · exact hh (mem_iInter.mp hi ⟨j,l⟩)
      · exact hn hf
      · exact hn ((b i).2.2 (d i j l hf))
  unfold BorelLevels.Multiplicative
  rw [eq]
  exact additive_union p (of_lower_mult h e (countInter h H fun i => (b i).2.1))
    (countUnion p _ fun i => diff (countInter h _ fun j : Iio i => (b j.val).2.1) (b i).1)

private theorem pieces (h : 1 ≤ ξ) (ha : Additive (ξ + 1) A) :
    ∃ a : ℕ → Set X, (∀ i, Multiplicative ξ (a i)) ∧ (⋃ i, a i) = A := by
  obtain ⟨a,b,c⟩ := (additive_iff (h.trans_lt (Order.lt_add_one_iff.mpr le_rfl))).mp ha
  refine ⟨a,fun i => ?_,c⟩
  obtain ⟨η,p,q,r⟩ := b i
  rcases (Order.lt_add_one_iff.mp q).eq_or_lt with rfl | l
  · exact r
  exact (higher p l (.inr r)).2
end Metric

private theorem noDenseSides [PolishSpace X] (ha : IsGδ A) (hb : IsGδ Aᶜ)
    (K : Closeds X) (l : (K : Set X) ⊆ _root_.closure ((K : Set X) ∩ A))
    (r : (K : Set X) ⊆ _root_.closure ((K : Set X) ∩ Aᶜ)) : ∀ x, x ∉ K := by
  intro x hx
  let Y := (K : Set X)
  have : PolishSpace Y := K.isClosed.polishSpace
  let := upgradeIsCompletelyMetrizable Y
  have : Nonempty Y := ⟨⟨x,hx⟩⟩
  have aux (B : Set X) (g : IsGδ B) (d : (K : Set X) ⊆ _root_.closure ((K : Set X) ∩ B)) :
      ∃ f : ℕ → Set Y, (∀ i, IsOpen (f i)) ∧ (∀ i, Dense (f i)) ∧
        Subtype.val ⁻¹' B = ⋂ i, f i := by
    have den : Dense ((Subtype.val : Y → X) ⁻¹' B) := by
      rw [Subtype.dense_iff, image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
      exact d
    obtain ⟨f,o,e⟩ := (g.preimage (continuous_subtype_val (p := fun z => z ∈ Y))).eq_iInter_nat
    exact ⟨f,o,fun i => den.mono (by rw [e]; exact iInter_subset _ i),e⟩
  obtain ⟨f,of',df,ef⟩ := aux A ha l
  obtain ⟨g,og,dg,eg⟩ := aux Aᶜ hb r
  obtain ⟨y,hy⟩ := (TOP01.completeMetricBaire (G := Sum.elim f g)
    (Sum.forall.mpr ⟨of',og⟩) (Sum.forall.mpr ⟨df,dg⟩)).nonempty
  have a : y ∈ Subtype.val ⁻¹' A := by
    rw [ef]
    exact mem_iInter.mpr fun i => mem_iInter.mp hy (.inl i)
  have b : y ∈ Subtype.val ⁻¹' Aᶜ := by
    rw [eg]
    exact mem_iInter.mpr fun i => mem_iInter.mp hy (.inr i)
  exact b a

private theorem closedRepresentation [PolishSpace X] (ha : IsGδ A) (hb : IsGδ Aᶜ) :
    ∃ θ : Ordinal.{u}, θ < ω₁ ∧ ∃ F H : Iio θ → Closeds X,
      (∀ i, H i ≤ F i) ∧ (∀ i j, i < j → F j ≤ H i) ∧
      A = ⋃ i, (F i : Set X) \ (H i : Set X) := by
  let C := fun (B : Set X) (K : Closeds X) =>
    (⟨_root_.closure ((K : Set X) ∩ B), isClosed_closure⟩ : Closeds X)
  have mono (B) : Monotone (C B) := fun _ _ e =>
    closure_mono (inter_subset_inter e Subset.rfl)
  have sub (B) (K : Closeds X) : C B K ≤ K :=
    closure_minimal inter_subset_left K.isClosed
  let D : Closeds X →o Closeds X :=
    ⟨fun K => C A K ⊓ C Aᶜ K,fun _ _ e => inf_le_inf (mono A e) (mono Aᶜ e)⟩
  have dec (K) : D K ≤ K := inf_le_of_left_le (sub A K)
  let F := gfpApprox D ⊤
  obtain ⟨θ,ht,fix⟩ := ClosedStability.exists_fixed_stage D dec ⊤
  have emp := noDenseSides ha hb (F θ)
    (show F θ ≤ C A (F θ) from le_trans (le_of_eq fix.symm) inf_le_left)
    (show F θ ≤ C Aᶜ (F θ) from le_trans (le_of_eq fix.symm) inf_le_right)
  refine ⟨θ,ht,fun i => F i,fun i => C Aᶜ (F i),fun i => sub _ _,
    fun i j e => le_trans (gfpApprox_le_apply_gfpApprox_of_lt D
      (show i.val < j.val from e)) inf_le_right,?_⟩
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    by_contra hn
    -- A point missed by every difference survives every earlier derivative.
    have survive (a : Ordinal.{u}) (e : a ≤ θ) : x ∈ F a := by
      induction a using WellFoundedLT.induction with
      | ind a ih =>
        change x ∈ ((gfpApprox D ⊤ a : Closeds X) : Set X)
        rw [gfpApprox.eq_1, Closeds.coe_inf, Closeds.coe_iInf]
        refine ⟨trivial,mem_iInter.mpr fun b => ?_⟩
        rw [Closeds.coe_iInf]
        refine mem_iInter.mpr fun l => ?_
        have prev := ih b l (l.le.trans e)
        exact ⟨subset_closure ⟨prev,hx⟩,Classical.byContradiction fun h =>
          hn ⟨⟨b,l.trans_le e⟩,prev,h⟩⟩
    exact emp x (survive θ le_rfl)
  · rintro ⟨i,hf,hn⟩
    by_contra h
    exact hn (subset_closure ⟨hf,h⟩)

private theorem refinedGdelta (a : ℕ → Set X) (e : (⋃ i, a i) = A)
    (o : ∀ i, IsOpen (a i)ᶜ) : IsGδ Aᶜ := by
  rw [← e,compl_iUnion]
  exact IsGδ.iInter_of_isOpen o

theorem lower [PolishSpace X] (h : 1 ≤ ξ) (e : ξ < ω₁) (ha : Ambiguous (ξ + 1) A) :
    Hierarchy ξ A := by
  obtain ⟨a,pa,ea⟩ := pieces h ha.1
  obtain ⟨b,pb,eb⟩ := pieces h (A := Aᶜ) ha.2
  let S := range (fun i => (a i)ᶜ) ∪ range (fun i => (b i)ᶜ)
  have rank : ∀ s ∈ S, Additive ξ s := by
    rintro s (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact pa i
    · exact pb i
  obtain ⟨r,_,pr,o,old⟩ := RankRefinement.refine h e S
    ((countable_range _).union (countable_range _)) rank
  have ga := @refinedGdelta X r A a ea (fun i => o _ (.inl (mem_range_self i)))
  have gb := @refinedGdelta X r Aᶜ b eb (fun i => o _ (.inr (mem_range_self i)))
  rw [compl_compl] at gb
  obtain ⟨θ,ht,F,H,sub,d,eq⟩ := @closedRepresentation X r A pr gb ga
  exact ⟨θ,ht,fun i => F i,fun i => H i,fun i =>
    ⟨old _ (F i).isClosed.isOpen_compl,old _ (H i).isClosed.isOpen_compl,sub i⟩,d,eq⟩

theorem result : Expected.result.{u,v} :=
  ⟨Reduction.higher,Reduction.levelOne,fun h e _ => ⟨upper h,lower h e⟩⟩

end PC2D1.FND06.Difference
