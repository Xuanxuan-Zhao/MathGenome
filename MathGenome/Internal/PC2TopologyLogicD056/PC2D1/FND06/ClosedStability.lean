import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ClosedStability

namespace PC2D1.FND06.ClosedStability
open TopologicalSpace Ordinal OrdinalApprox Cardinal
universe u

theorem exists_fixed_stage {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    (D : Closeds X →o Closeds X) (hD : ∀ K, D K ≤ K) (F : Closeds X) :
    ∃ a < ω₁, D (gfpApprox D F a) = gfpApprox D F a := by
  classical
  by_contra h
  let A := gfpApprox D F
  -- Each strict step loses a point together with a basic neighborhood.
  have witness (a : Set.Iio (ω₁ : Ordinal.{u})) :
      ∃ U : countableBasis X, (∃ x ∈ A a, x ∈ U.val) ∧ U.val ⊆ (D (A a) : Set X)ᶜ := by
    have hn : ¬ (A a : Set X) ⊆ (D (A a) : Set X) :=
      fun hs => h ⟨a, a.property, le_antisymm (hD _) hs⟩
    obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp hn
    obtain ⟨U, hU, hxU, hu⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show x ∈ (D (A a) : Set X)ᶜ from hnx) (D (A a)).isClosed.isOpen_compl
    exact ⟨⟨U, hU⟩, ⟨x, hx, hxU⟩, hu⟩
  choose U hU using witness
  have sep {a b} (hab : a < b) : U a ≠ U b := by
    intro he
    obtain ⟨x, hx, hxU⟩ := (hU b).1
    rw [← he] at hxU
    exact (hU a).2 hxU (gfpApprox_le_apply_gfpApprox_of_lt D (x := F)
      (show a.val < b.val from hab) hx)
  have inj : Function.Injective U := by
    intro a b he
    exact le_antisymm (le_of_not_gt fun hba => sep hba he.symm)
      (le_of_not_gt fun hab => sep hab he)
  have hc : Countable (Set.Iio (ω₁ : Ordinal.{u})) := inj.countable
  rw [Ordinal.ToType.mk.toEquiv.countable_iff, ← mk_le_aleph0_iff, mk_toType,
    card_omega] at hc
  exact aleph0_lt_aleph_one.not_ge hc

theorem closed_stability : Expected.closed_stability.{u} := by
  intro X _ _ D hD F
  refine ⟨gfpApprox_zero D, gfpApprox_add_one D (hD F), ?_,
    gfpApprox_anti_right D, ?_⟩
  · intro a ha
    rw [gfpApprox_of_isSuccLimit D ha, Closeds.coe_iInf]
  · obtain ⟨a, ha, he⟩ := exists_fixed_stage D hD F
    exact ⟨a, ha, he, fun _ hb => gfpApprox_eq_of_mem_fixedPoints D hb he⟩

end PC2D1.FND06.ClosedStability
