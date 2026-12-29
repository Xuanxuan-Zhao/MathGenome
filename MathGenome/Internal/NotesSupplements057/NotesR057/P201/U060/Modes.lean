import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Modes
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Lift
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Components
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Resolution

import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Graph
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Lift
/-! R057-P2-01-060. Eigenmodes and multiplicity under complexification. -/
open P201 P201.DirichletResolvent P201Specs.DirichletEigenbasis
open NotesR057.P201.U059
namespace NotesR057.P201.U060

private theorem modeRank {K E : Type} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] (b : HilbertBasis ℕ K E) (s : Set ℕ) :
    Module.finrank K (Submodule.span K (b '' s)) = s.ncard := by
  have hi := b.orthonormal.linearIndependent
  exact (finrank_span_set_eq_ncard (hi.linearIndepOn_id.mono
    (Set.image_subset_range b s))).trans (Set.ncard_image_of_injective s hi.injective)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem liftModes_conditional
    (graph : Specs.NotesR057.P201.U059.graph_components)
    (liftB : Specs.NotesR057.P201.U060.liftBasis) :
    Specs.NotesR057.P201.U060.liftModes := by
  intro m Ω A hA a ha b ev v data
  obtain ⟨hp, hm, ht, hv, hs, _⟩ := data
  obtain ⟨e, he⟩ := liftB Ω b
  have paired (x : Hℂ Ω) (r : ℝ) :
      x ∈ operatorEigenspaceC Ω a r ↔
      reH Ω x ∈ operatorEigenspace (coefficientForm Ω A hA).associatedOperator r ∧
      imH Ω x ∈ operatorEigenspace (coefficientForm Ω A hA).associatedOperator r := by
    have h := graph Ω A hA a ha x (r • x)
    rw [map_smul, map_smul] at h
    exact h
  have mode (i : ℕ) : e i ∈ operatorEigenspaceC Ω a (ev i) := by
    apply (paired _ _).mpr
    have eq : e i = pairH Ω (b i) 0 := by
      simp [he, pairH, Specs.NotesR057.P201.U059.pairH]
    rw [eq, reH_pair, imH_pair]
    exact ⟨(hv i).2, Submodule.zero_mem _⟩
  refine ⟨e, he, hp, hm, ht, fun i => ⟨?_, mode i⟩, ?_⟩
  · rw [J_ofReal, he, show Jℝ Ω (v i) = b i from (hv i).1]
  intro r hr
  obtain ⟨hfin, hreal⟩ := hs r hr
  let s := {i | ev i = r}
  let W := Submodule.span ℂ (e '' s)
  -- Each real finite combination lifts to the same combination in W.
  have liftSpan : Submodule.span ℝ (b '' s) ≤
      (W.restrictScalars ℝ).comap (ofRealH Ω).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change ofRealH Ω (b i) ∈ W
    rw [← he]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hcomplex : operatorEigenspaceC Ω a r = W := by
    apply le_antisymm
    · intro x hx
      obtain ⟨hu, hw⟩ := (paired x r).mp hx
      rw [hreal] at hu hw
      rw [reconstructH Ω x]
      exact W.add_mem (liftSpan hu) (W.smul_mem Complex.I (liftSpan hw))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change ev i = r at hi
      rw [← hi]
      exact mode i
  refine ⟨hfin, hcomplex, ?_, ?_⟩
  · change Module.finrank ℂ (operatorEigenspaceC Ω a r) = s.ncard
    rw [hcomplex]
    exact modeRank e s
  · rw [hreal]
    exact modeRank b s

end NotesR057.P201.U060

theorem _root_.«NotesR057».«P201».«U060».«liftModes» : _root_.«Specs».«NotesR057».«P201».«U060».«liftModes» :=
  @_root_.«NotesR057».«P201».«U060».«liftModes_conditional» (@_root_.«NotesR057».«P201».«U059».«graph_components») (@_root_.«NotesR057».«P201».«U060».«liftBasis»)
