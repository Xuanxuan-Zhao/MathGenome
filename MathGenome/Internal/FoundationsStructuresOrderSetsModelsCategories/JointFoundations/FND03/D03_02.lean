import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SmallSat
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C03_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D03_02
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

open FirstOrder FirstOrder.Language Cardinal
universe u v w z t
namespace JointFoundations.FND03

/-- In the compact Hausdorff type space, Baire lets us avoid all
nonisolated singletons simultaneously in every nonempty open set. -/
theorem countableTypesDense :
    ∀ {L : Language.{u,v}} {T : L.Theory} {n : ℕ}, Countable (TypeSpace T n) →
      Dense {p : TypeSpace T n | IsIsolatedType p} := by
  intro L T n hc
  let I := {p : TypeSpace T n // ¬ IsIsolatedType p}
  let U : I → Set (TypeSpace T n) := fun p => {p.val}ᶜ
  have ho (p : I) : IsOpen (U p) := isClosed_singleton.isOpen_compl
  have hd (p : I) : Dense (U p) :=
    dense_compl_singleton_iff_not_open.mpr fun h => p.property ((isolated_iff_open _).mpr h)
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro p hp
  by_contra hn
  exact Set.mem_iInter.mp hp (⟨p, hn⟩ : I) rfl

theorem smallTheories :
  ∀ {L : Language.{u,v}} (T : L.Theory), T.IsComplete → L.card ≤ ℵ₀ →
    (∃ M : Theory.ModelType.{u,v,t} T, Infinite M) →
    ((∀ n, Countable (TypeSpace T n)) ↔
      ∀ (M : Theory.ModelType.{u,v,w} T) (A : Set M), A.Finite → Countable (TypesOver L A 1)) ∧
    ((∀ n, Countable (TypeSpace T n)) ↔
      ∃ M : Theory.ModelType.{u,v,w} T, #M = ℵ₀ ∧ IsSaturated L M (ℵ₀ : Cardinal.{0})) ∧
    (∀ (M : Theory.ModelType.{u,v,w} T) (N : Theory.ModelType.{u,v,z} T),
      #M = ℵ₀ → #N = ℵ₀ → IsSaturated L M (ℵ₀ : Cardinal.{0}) → IsSaturated L N (ℵ₀ : Cardinal.{0}) →
      Nonempty (M ≃[L] N)) ∧
    ((∀ n, Countable (TypeSpace T n)) →
      ∃ M : Theory.ModelType.{u,v,max u v} T, #M = ℵ₀ ∧ IsPrimeModel T M ∧ IsAtomicModel T M) := by
  intro L T ht hL hi
  obtain ⟨h₁, h₂, hu⟩ := smallSat.{u,v,w,z,t} T ht hL hi
  refine ⟨h₁, h₂, hu, ?_⟩
  intro hs
  have : Countable L.Symbols := mk_le_aleph0_iff.mp hL
  obtain ⟨A, hc, ha⟩ := (isolated_atomic_prime ht).1.mp fun n => countableTypesDense (hs n)
  obtain ⟨M, hm⟩ := hi
  have hinf := (ht.models_elementarily_equivalent M A).infinite_iff.mp hm
  exact ⟨A, le_antisymm (mk_le_aleph0_iff.mpr hc) (aleph0_le_mk_iff.mpr hinf),
    fun B => atomic_embedding ht ha, ha⟩

end JointFoundations.FND03
