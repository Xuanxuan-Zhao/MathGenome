import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ParamGeneric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClFinite
import Mathlib.Topology.Baire.Lemmas

noncomputable section

open Set

namespace YeChenII

local instance (d : ℕ) : TopologicalSpace (RatdefsSpec.Rat d) := RatdefsSpec.ratTopology d

private theorem generic_eq_iInter_finiteCriticalLocus (d : ℕ) :
    {f : RatdefsSpec.Rat d | ClHyperSpec.Generic f} =
      ⋂ N : ℕ, ClFiniteSpec.finiteCriticalLocus d N := by
  ext f
  rw [mem_iInter]
  change ClHyperSpec.Generic f ↔ ∀ N, f ∈ ClFiniteSpec.finiteCriticalLocus d N
  constructor
  · intro hf N
    refine ⟨hf.1, ?_⟩
    intro a b hab
    have h := hf.2 (a₁ := (a.1, a.2.val)) (a₂ := (b.1, b.2.val)) hab
    obtain ⟨hc, ht⟩ := Prod.mk.inj h
    exact Prod.ext hc (Fin.val_injective ht)
  · intro hf
    refine ⟨(hf 0).1, ?_⟩
    intro a b hab
    let N := max a.2 b.2
    let i : Fin (N + 1) := ⟨a.2, Nat.lt_succ_of_le (le_max_left _ _)⟩
    let j : Fin (N + 1) := ⟨b.2, Nat.lt_succ_of_le (le_max_right _ _)⟩
    have h := (hf N).2 (a₁ := (a.1, i)) (a₂ := (b.1, j)) hab
    exact congrArg (fun p => (p.1, p.2.val)) h

/-- Lemma 18.3, obtained by applying Baire to the open dense finite-time loci. -/
theorem generic_dense_gdelta : ParamGenericSpec.generic_dense_gdelta_type := by
  intro d hd
  rw [generic_eq_iInter_finiteCriticalLocus]
  let : BaireSpace (RatdefsSpec.Rat d) := (rat_parameter_properties hd).2.2
  have hopen N := (finiteCritical_properties hd N).1
  have hdense N := (finiteCritical_properties hd N).2
  exact ⟨dense_iInter_of_isOpen_nat hopen hdense,
    isGδ_iff_eq_iInter_nat.mpr ⟨ClFiniteSpec.finiteCriticalLocus d, hopen, rfl⟩⟩

end YeChenII
