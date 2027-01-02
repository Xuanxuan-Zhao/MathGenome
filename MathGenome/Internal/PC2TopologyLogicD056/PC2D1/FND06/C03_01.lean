import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ClosedStability
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CantorInOpen

namespace PC2D1.FND06.C03_01
open TopologicalSpace Ordinal OrdinalApprox PC2D1.FND05.SequenceTrees
universe u

variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

/-- A missed relatively open piece would put a Cantor copy in the remainder. -/
theorem perfect_subset_of_countable_compl {K L : Set X}
    (hK : Perfect K) (hL : IsClosed L) (hc : Lᶜ.Countable) : K ⊆ L := by
  intro x hx
  by_contra hn
  obtain ⟨f, he, hf⟩ := CantorInOpen.exists_embedding_inter hK hL.isOpen_compl
    ⟨x, hn, hx⟩
  let g : Cantor → ↥(Lᶜ : Set X) := fun y => ⟨f y, (hf (Set.mem_range_self y)).1⟩
  have hi : Function.Injective g := fun _ _ h => he.injective (congrArg Subtype.val h)
  haveI : Countable ↥(Lᶜ : Set X) := hc
  haveI : Countable Cantor := hi.countable
  obtain ⟨e, hs⟩ := exists_surjective_nat Cantor
  obtain ⟨n, h⟩ := hs (fun i => !(e i i))
  have hd : e n n = !(e n n) := congrFun h n
  cases hval : e n n <;> simp [hval] at hd

theorem perfect_kernel : Expected.perfect_kernel.{u} := by
  intro X _ _
  let D : Closeds X →o Closeds X :=
    ⟨fun F => ⟨derivedSet F, isClosed_derivedSet _⟩, fun _ _ h => derivedSet_mono _ _ h⟩
  have hD (F : Closeds X) : D F ≤ F :=
    (isClosed_iff_derivedSet_subset _).mp F.isClosed
  let A := gfpApprox D ⊤
  obtain ⟨hz, hs, hl, _, a, ha, he, ht⟩ :=
    ClosedStability.closed_stability D hD ⊤
  let K : Set X := A a
  have hp : Perfect K := perfect_iff_eq_derivedSet.mpr
    (congrArg (fun F : Closeds X => (F : Set X)) he.symm)
  -- A perfect part of any countable/perfect cover survives every stage.
  obtain ⟨V, P, hv, hP, hcover⟩ :=
    exists_countable_union_perfect_of_isClosed (isClosed_univ : IsClosed (Set.univ : Set X))
  let F : Closeds X := ⟨P, hP.closed⟩
  have hfix : D F = F := Closeds.ext (perfect_iff_eq_derivedSet.mp hP).symm
  have hsub : P ⊆ K := le_gfpApprox_of_mem_fixedPoints D (a := F) hfix le_top a
  have hc : Kᶜ.Countable := by
    apply hv.mono
    intro x hx
    have hx' : x ∈ V ∪ P := hcover ▸ Set.mem_univ x
    exact hx'.resolve_right fun h => hx (hsub h)
  refine ⟨K, hp, hc, fun L hL hcl => Set.Subset.antisymm
    (perfect_subset_of_countable_compl hL hp.closed hc)
    (perfect_subset_of_countable_compl hp hL.closed hcl), fun b => A b, ?_,
    fun b => (A b).isClosed, ?_, hl, a, ha, ?_⟩
  · exact congrArg (fun F : Closeds X => (F : Set X)) hz
  · intro b
    exact congrArg (fun F : Closeds X => (F : Set X)) (hs b)
  · intro b hb
    exact congrArg (fun F : Closeds X => (F : Set X)) (ht b hb)

theorem cantor_copy : Expected.cantor_copy.{u} := by
  intro X _ _ _ _
  obtain ⟨f, he, _⟩ := CantorInOpen.exists_embedding
    (isOpen_univ : IsOpen (Set.univ : Set X)) Set.univ_nonempty
  exact ⟨f, he⟩

end PC2D1.FND06.C03_01
