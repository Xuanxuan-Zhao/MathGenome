import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_08
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SequenceTrees

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_08
namespace PC2D1.FND06.C01_08
open Ordinal BorelLevels TopologicalSpace
open PC2D1.FND05.SequenceTrees (Baire initial length_initial cylinder_initial body)
universe u v

private theorem lifted_zero : ZeroDimensionalSpace (ULift.{v} Baire) := by
  let e : ULift.{v} Baire ≃ₜ Baire := Homeomorph.ulift
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (e.isInducing.isTopologicalBasis (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)))
  rintro _ ⟨_, ⟨x, n, rfl⟩, rfl⟩
  apply IsClopen.preimage _ e.continuous
  refine ⟨?_, PiNat.isOpen_cylinder _ x n⟩
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

private theorem tree_model (X : Type u) [TopologicalSpace X] [PolishSpace X]
    [ZeroDimensionalSpace X] [Nonempty X] :
    ∃ T : FND05.SequenceTrees.Tree ℕ, [] ∈ T.val ∧ GameRules.Pruned T ∧ Nonempty (X ≃ₜ body T) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := C01_01.closed_baire_model X
  let nodes : Set (List ℕ) := {s | ∃ x ∈ D, initial x s.length = s}
  have ht : FND05.SequenceTrees.IsTree nodes := by
    intro s t h ht
    obtain ⟨x, hx, he⟩ := ht
    refine ⟨x, hx, ?_⟩
    have hp : List.IsPrefix s (initial x t.length) := by rw [he]; exact h
    apply List.ext_getElem (length_initial _ _)
    intro i hi hi'
    rw [hp.getElem hi']
    simp [initial]
  let T : FND05.SequenceTrees.Tree ℕ := ⟨nodes, ht⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · obtain ⟨y⟩ := ‹Nonempty X›
    exact ⟨(e y).val, (e y).property, by simp [initial]⟩
  · intro s hs
    obtain ⟨x, hx, he⟩ := hs
    refine ⟨x s.length, x, hx, ?_⟩
    rw [List.length_append, List.length_singleton]
    have h : initial x (s.length + 1) = initial x s.length ++ [x s.length] := by
      unfold initial
      rw [List.ofFn_succ_last]
      rfl
    rw [h, he]
  · have hb : body T = D := by
      ext x
      constructor
      · intro hx
        by_contra h
        obtain ⟨_, ⟨y, n, rfl⟩, hxy, hsub⟩ :=
          (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
            (show x ∈ Dᶜ from h) hD.isOpen_compl
        rw [← PiNat.mem_cylinder_iff_eq.mp hxy, ← cylinder_initial] at hsub
        obtain ⟨z, hz, he⟩ := hx n
        exact hsub he hz
      · intro hx n
        exact ⟨x, hx, by rw [length_initial]⟩
    rw [hb]
    exact ⟨e⟩

theorem complete_iff_conditional (game : C06_08.Expected.dichotomy) :
    Expected.complete_iff.{u,v} := by
  intro Y _ _ _ ξ hp hc B hB
  constructor
  · intro hall hm
    have : Uncountable Baire := by
      apply uncountable_iff_forall_not_surjective.mpr
      intro f hf
      obtain ⟨n, hn⟩ := hf (fun i => f i i + 1)
      exact Nat.ne_of_lt (Nat.lt_succ_self (f n n)) (congrFun hn n)
    have : PolishSpace (ULift.{v} Baire) :=
      (Homeomorph.ulift : ULift.{v} Baire ≃ₜ Baire).isClosedEmbedding.polishSpace
    have : ZeroDimensionalSpace (ULift.{v} Baire) := lifted_zero
    obtain ⟨A, hA, hnot⟩ := (C01_04.strict (ULift.{v} Baire) ξ hp hc).2
    obtain ⟨f, hf, he⟩ := hall _ A hA
    apply hnot
    rw [he]
    exact additive_preimage hf (show Additive ξ Bᶜ from hm)
  · intro hnot X _ _ _ A hA
    cases isEmpty_or_nonempty X with
    | inl h =>
      exact ⟨isEmptyElim, continuous_of_discreteTopology, Set.ext fun x => isEmptyElim x⟩
    | inr h =>
      have : Nonempty Y := by
        by_contra! he
        apply hnot
        have eq : Bᶜ = B := Set.ext fun y => isEmptyElim y
        unfold BorelLevels.Multiplicative
        rwa [eq]
      obtain ⟨S, hs, ps, ⟨e⟩⟩ := tree_model X
      obtain ⟨T, ht, pt, ⟨d⟩⟩ := tree_model Y
      have ha := additive_preimage e.symm.continuous hA
      have hb := additive_preimage d.symm.continuous hB
      rcases game S T hs ps ht pt _ _ (additive_borel ha) (additive_borel hb) with
        ⟨f, hf, he⟩ | ⟨g, hg, he⟩
      · refine ⟨d.symm ∘ f ∘ e, d.symm.continuous.comp (hf.comp e.continuous), ?_⟩
        ext x
        simpa using Set.ext_iff.mp he (e x)
      · exfalso
        apply hnot
        have eq : Bᶜ = d ⁻¹' (g ⁻¹' (e.symm ⁻¹' A)) := by
          ext y
          simpa using not_congr (Set.ext_iff.mp he (d y))
        unfold BorelLevels.Multiplicative
        rw [eq]
        exact additive_preimage d.continuous (additive_preimage hg ha)

end PC2D1.FND06.C01_08

universe v8_closure_c153259f7bc7ee10_u0 v8_closure_c153259f7bc7ee10_u1
theorem _root_.«PC2D1».«FND06».«C01_08».«complete_iff» : _root_.«PC2D1».«FND06».«C01_08».«Expected».«complete_iff».{v8_closure_c153259f7bc7ee10_u0, v8_closure_c153259f7bc7ee10_u1} :=
  @_root_.«PC2D1».«FND06».«C01_08».«complete_iff_conditional».{v8_closure_c153259f7bc7ee10_u0, v8_closure_c153259f7bc7ee10_u1} (@_root_.«PC2D1».«FND06».«C06_08».«dichotomy»)
