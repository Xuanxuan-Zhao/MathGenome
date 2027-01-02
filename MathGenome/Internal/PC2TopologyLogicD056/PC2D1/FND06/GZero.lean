import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GZero
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SequenceTrees
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Nat.Pairing

namespace PC2D1.FND06.GZero
open PC2D1.FND05.SequenceTrees Filter Set
open scoped Topology

namespace Realization
abbrev Admissible := PC2D1.FND06.GZero.Admissible
abbrev Edge := PC2D1.FND06.GZero.Edge
end Realization

theorem exists_admissible : ∃ s, Admissible s := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (List Bool)
  let k := fun w : List Bool => Nat.pair w.length (e w)
  have hk : Function.Injective k := fun _ _ h => he (Nat.pair_eq_pair.mp h).2
  have aux (n : ℕ) : ∃ v : List Bool, v.length = n ∧ ∀ w, k w = n → w <+: v := by
    by_cases h : ∃ w, k w = n
    · obtain ⟨w, rfl⟩ := h
      refine ⟨w ++ List.replicate (k w - w.length) false, ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, Nat.add_sub_of_le (Nat.left_le_pair _ _)]
      · intro u hu
        rw [hk hu]
        exact ⟨_, rfl⟩
    · exact ⟨List.replicate n false, List.length_replicate, fun w hw => (h ⟨w, hw⟩).elim⟩
  choose s hs ht using aux
  exact ⟨s, hs, fun w => ⟨k w, ht _ w rfl⟩⟩

private def toggle (n : ℕ) (x : Cantor) : Cantor :=
  fun i => if i = n then !(x i) else x i

private def toggleHomeo (n : ℕ) : Cantor ≃ₜ Cantor := by
  have inv : Function.Involutive (toggle n) := by
    intro x
    funext i
    by_cases h : i = n <;> simp [toggle, h]
  have hc : Continuous (toggle n) := by
    apply continuous_pi
    intro i
    by_cases h : i = n
    · simp only [toggle, h, if_true]
      exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply n)
    · simp only [toggle, if_neg h]
      exact continuous_apply i
  exact ⟨⟨toggle n, toggle n, inv, inv⟩, hc, hc⟩

private theorem refine_open {s} (hs : Admissible s) {U : Set Cantor}
    (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ n, (cylinder (s n)).Nonempty ∧ IsOpen (cylinder (s n)) ∧ cylinder (s n) ⊆ U := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨_, ⟨x, m, rfl⟩, -, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open ha ho
  obtain ⟨n, hp⟩ := hs.2 (initial x m)
  let z : Cantor := fun i => (s n)[i]?.getD false
  have hz : initial z (s n).length = s n := by
    apply List.ext_getElem
    · exact length_initial _ _
    intro i hi hi'
    simp [initial, z]
  refine ⟨n, ?_, ?_, ?_⟩
  · exact ⟨z, hz⟩
  · rw [← hz, cylinder_initial]
    exact PiNat.isOpen_cylinder (fun _ => Bool) z _
  · intro y hy
    change initial y (s n).length = s n at hy
    rw [← hy] at hp
    apply hsub
    rw [PiNat.mem_cylinder_iff]
    intro i hi
    have h := hp.getElem (i := i) (by simpa using hi)
    simpa [initial] using h.symm

theorem independent_meagre {s} (hs : Admissible s) {A : Set Cantor}
    (hb : BaireMeasurableSet A) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ Edge s x y) :
    IsMeagre A := by
  obtain ⟨U, ho, h⟩ := hb.residualEq_isOpen
  rw [Filter.eventuallyEqSet_iff] at h
  rcases U.eq_empty_or_nonempty with rfl | hu
  · exact h.mono fun _ hx hxA => hx.mp hxA
  obtain ⟨n, hn, hop, hsub⟩ := refine_open hs ho hu
  have ht : Tendsto (toggle n) (residual Cantor) (residual Cantor) :=
    tendsto_residual_of_isOpenMap (toggleHomeo n).continuous (toggleHomeo n).isOpenMap
  have hr : {x | (x ∈ A ↔ x ∈ U) ∧ (toggle n x ∈ A ↔ toggle n x ∈ U)} ∈ residual Cantor :=
    h.and (ht.eventually h)
  obtain ⟨x, hx, hxA, hyA⟩ := (dense_of_mem_residual hr).inter_open_nonempty _ hop hn
  have hx' : initial x n = s n := by
    change initial x (s n).length = s n at hx
    rwa [hs.1 n] at hx
  have hy' : initial (toggle n x) n = s n := by
    rw [← hx']
    unfold initial
    congr 1
    funext i
    simp [toggle, i.isLt.ne]
  have hy : toggle n x ∈ cylinder (s n) := by
    change initial (toggle n x) (s n).length = s n
    rwa [hs.1 n]
  exfalso
  apply hi x (hxA.mpr (hsub hx)) _ (hyA.mpr (hsub hy))
  refine ⟨n, hx', hy', ?_, fun i hni => ?_⟩
  · simp [toggle]
  · simp [toggle, hni.ne']

theorem no_countable_borel_coloring {s} (hs : Admissible s) {ι : Type*} [Countable ι] :
    ¬ ∃ c : Cantor → ι, (∀ i, @MeasurableSet Cantor (borel Cantor) {x | c x = i}) ∧
      ∀ x y, Edge s x y → c x ≠ c y := by
  rintro ⟨c, hb, hc⟩
  borelize Cantor
  have hm (i : ι) : IsMeagre {x | c x = i} := by
    apply independent_meagre hs (hb i).baireMeasurableSet
    intro x hx y hy he
    exact hc x y he ((show c x = i from hx).trans (show c y = i from hy).symm)
  apply not_isMeagre_of_isOpen (isOpen_univ : IsOpen (univ : Set Cantor)) univ_nonempty
  exact (isMeagre_iUnion hm).mono fun x _ => mem_iUnion.mpr ⟨c x, rfl⟩

end PC2D1.FND06.GZero
