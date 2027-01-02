import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Reduction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelLevels

namespace PC2D1.FND06.Reduction
open Set TopologicalSpace PC2D1.FND06.BorelLevels
universe u v
variable {X : Type u} [TopologicalSpace X] {ξ : Ordinal.{0}}

private theorem dual (h : Expected.reduction.{u,v} X ξ) :
    Expected.enlargement.{u,v} X ξ := by
  intro ι _ a ha e
  obtain ⟨b,hb,sub,d,cov⟩ := h (fun i => (a i)ᶜ) ha
  refine ⟨fun i => (b i)ᶜ, fun i => by simpa [BorelLevels.Multiplicative] using hb i,
    fun i x hx hxb => sub i hxb hx, ?_⟩
  intro x
  rw [← compl_iInter, e, compl_empty] at cov
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, b i by rw [cov]; trivial)
  simp only [mem_compl_iff, not_not]
  exact ⟨i,hi,fun j hj => Classical.byContradiction fun ne =>
    disjoint_left.mp (d ne) hj hi⟩

private theorem reducePieces (hξ : 1 ≤ ξ)
    (inter : ∀ {s t : Set X}, Additive ξ s → Additive ξ t → Additive ξ (s ∩ t))
    (pieces : ∀ s : Set X, Additive ξ s →
      ∃ a : ℕ → Set X, (∀ n, Ambiguous ξ (a n)) ∧ (⋃ n, a n) = s) :
    Expected.reduction.{u,v} X ξ := by
  classical
  intro ι _ a ha
  choose p hp ep using fun i => pieces _ (ha i)
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat (ι × ℕ)
  let f := fun k : ι × ℕ => p k.1 k.2
  let cut := fun (k : ι × ℕ) (s : Set (ι × ℕ)) =>
    {x | x ∈ f k ∧ ∀ j ∈ s, x ∉ f j}
  have good (k : ι × ℕ) (s : Set (ι × ℕ)) (hs : s.Finite) : Additive ξ (cut k s) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa [cut, f] using (hp k.1 k.2).1
    | @insert j s _ _ ih =>
      have eq : cut k (insert j s) = cut k s ∩ (f j)ᶜ := by
        ext x
        constructor
        · rintro ⟨hx, h⟩
          exact ⟨⟨hx, fun l hl => h l (mem_insert_of_mem _ hl)⟩, h j (mem_insert _ _)⟩
        · rintro ⟨⟨hx, h⟩, hj⟩
          refine ⟨hx, fun l hl => ?_⟩
          rcases mem_insert_iff.mp hl with rfl | hl
          · exact hj
          · exact h l hl
      rw [eq]
      exact inter ih (hp j.1 j.2).2
  let r := fun k => cut k (c ⁻¹' {n | n < c k})
  let b := fun i => ⋃ n, r (i,n)
  have sub (i : ι) : b i ⊆ a i := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    rw [← ep i]
    exact mem_iUnion.mpr ⟨n,hn.1⟩
  refine ⟨b,fun i => additive_iUnion hξ _ (fun n =>
    good (i,n) _ ((finite_lt_nat _).preimage hc.injOn)),sub,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy (c (i,m)) (c (j,n)) with lt | eq | gt
    · exact hn.2 (i,m) lt hm.1
    · exact ne (congrArg Prod.fst (hc eq))
    · exact hm.2 (j,n) gt hn.1
  · refine Subset.antisymm (iUnion_mono sub) ?_
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [← ep i] at hi
    obtain ⟨m,hm⟩ := mem_iUnion.mp hi
    have ex : ∃ n, ∃ k, c k = n ∧ x ∈ f k := ⟨_,(i,m),rfl,hm⟩
    obtain ⟨k,ek,hk⟩ := Nat.find_spec ex
    refine mem_iUnion.mpr ⟨k.1,mem_iUnion.mpr ⟨k.2,hk,?_⟩⟩
    intro j hj hjx
    change c j < c k at hj
    exact Nat.find_min ex (hj.trans_eq ek) ⟨j,rfl,hjx⟩

theorem higher : Expected.higher.{u,v} := by
  intro Y _ _ η h _
  suffices r : Expected.reduction.{u,v} Y η from ⟨r,dual r⟩
  apply reducePieces h.le (additive_inter h.le)
  intro s hs
  obtain ⟨a,ha,ea⟩ := (additive_iff h).mp hs
  refine ⟨a,fun n => ?_,ea⟩
  obtain ⟨i,hi,e,hm⟩ := ha n
  exact BorelLevels.higher hi e (.inr hm)

theorem levelOne : Expected.levelOne.{u,v} := by
  intro Y _ _ _
  suffices r : Expected.reduction.{u,v} Y 1 from ⟨r,dual r⟩
  apply reducePieces le_rfl (fun hs ht =>
    additive_one.mpr ((additive_one.mp hs).inter (additive_one.mp ht)))
  intro s hs
  obtain ⟨t,ht,ct,et⟩ :=
    isTopologicalBasis_isClopen.exists_countable_biUnion_of_isOpen (additive_one.mp hs)
  rcases t.eq_empty_or_nonempty with rfl | h
  · refine ⟨fun _ => ∅, fun n => ?_, by simp [et]⟩
    simp [Ambiguous, BorelLevels.Multiplicative, additive_one]
  obtain ⟨a,rfl⟩ := ct.exists_eq_range h
  refine ⟨a,fun n => ?_, by simp [et]⟩
  have cl : IsClopen (a n) := ht (mem_range_self n)
  exact ⟨additive_one.mpr cl.isOpen, additive_one.mpr cl.isClosed.isOpen_compl⟩

end PC2D1.FND06.Reduction
