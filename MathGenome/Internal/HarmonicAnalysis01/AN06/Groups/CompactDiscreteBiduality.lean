import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactAbelianCharacters
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactDiscreteBiduality
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.DiscreteBiduality
import Mathlib.Topology.Algebra.Group.Quotient

import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.DiscreteBiduality
namespace AN06.Groups.CompactDiscreteBiduality

open Topology

universe u

/-- Compact-discrete biduality given canonical biduality for discrete groups. -/
theorem biduality_conditional
    (discreteBiduality : Specs.AN06.Groups.DiscreteBiduality.discreteBiduality.{u}) :
    Specs.AN06.Groups.CompactDiscreteBiduality.biduality.{u} := by
  rintro G _ _ (hdiscrete | ⟨hgroup, hHausdorff, hcompact⟩)
  · let : DiscreteTopology G := hdiscrete
    exact discreteBiduality G
  let : IsTopologicalGroup G := hgroup
  let : T2Space G := hHausdorff
  let : CompactSpace G := hcompact
  let B := PontryaginDual (PontryaginDual G)
  let ev : G →* B := Specs.AN06.Groups.bidualEval
  have hcont : Continuous ev := AN06.Groups.continuous_bidualEval G
  have hinj : Function.Injective ev := by
    intro x y hxy
    by_contra hne
    obtain ⟨χ, hχ⟩ := CompactAbelianCharacters.charactersSeparatePoints G hne
    exact hχ (congrArg (fun ψ : B => ψ χ) hxy)
  have hsurj : Function.Surjective ev := by
    intro b
    by_contra hb
    -- A character of the quotient distinguishes the missed coset from the identity.
    let H : Subgroup B := ev.range
    have hclosed : IsClosed (H : Set B) := (isCompact_range hcont).isClosed
    let : T3Space (B ⧸ H) := QuotientGroup.instT3Space H (hN := hclosed)
    let q : B →ₜ* (B ⧸ H) := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
    have hqb : q b ≠ 1 := fun h => hb ((QuotientGroup.eq_one_iff b).mp h)
    obtain ⟨φ, hφ⟩ := CompactAbelianCharacters.charactersSeparatePoints (B ⧸ H) hqb
    obtain ⟨e, he⟩ := discreteBiduality (PontryaginDual G)
    obtain ⟨χ, hχ⟩ := e.surjective (PontryaginDual.map q φ)
    -- Its pullback is evaluation at χ and equals one on all evaluations from G.
    have hχone : χ = 1 := by
      apply PontryaginDual.ext
      intro x
      have hqx : q (ev x) = 1 := (QuotientGroup.eq_one_iff (ev x)).mpr ⟨x, rfl⟩
      calc
        χ x = φ (q (ev x)) :=
          congrArg (fun ψ : PontryaginDual B => ψ (ev x)) ((he χ).symm.trans hχ)
        _ = 1 := by rw [hqx, map_one]
    have hpull : PontryaginDual.map q φ = 1 := by
      rw [← hχ, he χ, hχone, map_one]
    apply hφ
    calc
      φ (q b) = (PontryaginDual.map q φ) b := rfl
      _ = 1 := by rw [hpull, PontryaginDual.one_apply]
      _ = φ 1 := (map_one φ).symm
  let e := MulEquiv.ofBijective ev ⟨hinj, hsurj⟩
  have hquot := IsQuotientMap.of_surjective_continuous hsurj hcont
  exact ⟨e.toContinuousMulEquiv (fun _ => hquot.isCoinducing.isOpen_preimage), fun _ => rfl⟩

end AN06.Groups.CompactDiscreteBiduality

universe v8_closure_7d6d5ddc02c91cd7_u0
theorem _root_.«AN06».«Groups».«CompactDiscreteBiduality».«biduality» : _root_.«Specs».«AN06».«Groups».«CompactDiscreteBiduality».«biduality».{v8_closure_7d6d5ddc02c91cd7_u0} :=
  @_root_.«AN06».«Groups».«CompactDiscreteBiduality».«biduality_conditional».{v8_closure_7d6d5ddc02c91cd7_u0} (@_root_.«AN06».«Groups».«DiscreteBiduality».«discreteBiduality».{v8_closure_7d6d5ddc02c91cd7_u0})
