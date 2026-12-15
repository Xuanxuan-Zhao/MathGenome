import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCondJensen
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLp
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Topology.Compactness.Lindelof

open MeasureTheory Set Filter
open scoped Topology

namespace OrdinaryV89.ApCondJensen

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : MeasurableSpace Ω} {s : Set ℝ} {φ : ℝ → ℝ} {X : Ω → ℝ}

/-- The epigraph constraints supplied by all affine minorants are closed half-planes
in the second-countable space `ℝ × ℝ`. A countable intersection gives the same set. -/
private theorem interiorJensen (hm : m ≤ mΩ) (hφ : ConvexOn ℝ s φ)
    (hXs : ∀ᵐ x ∂μ, X x ∈ s) (hX : Integrable X μ) (hφX : Integrable (φ ∘ X) μ) :
    ∀ᵐ x ∂μ, μ[X | m] x ∈ interior s → φ (μ[X | m] x) ≤ μ[φ ∘ X | m] x := by
  let L := {p : ℝ × ℝ // ∀ y ∈ s, p.1 * y + p.2 ≤ φ y}
  let C (p : L) : Set (ℝ × ℝ) := {z | p.val.1 * z.1 + p.val.2 ≤ z.2}
  have hC (p : L) : IsClosed (C p) :=
    isClosed_le ((continuous_const.mul continuous_fst).add continuous_const) continuous_snd
  obtain ⟨t, ht, hcover⟩ := eq_closed_inter_countable C hC
  let _ : Countable t := ht.to_subtype
  have hline (p : L) : ∀ᵐ x ∂μ, (μ[X | m] x, μ[φ ∘ X | m] x) ∈ C p := by
    let T : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ p.val.1
    have hmono : μ[(fun x ↦ T (X x) + p.val.2) | m] ≤ᵐ[μ] μ[φ ∘ X | m] :=
      condExp_mono ((T.integrable_comp hX).add (integrable_const _)) hφX
        (hXs.mono fun x hx ↦ p.property (X x) hx)
    filter_upwards [T.comp_condExp_add_const_comm hm hX p.val.2, hmono] with x heq hle
    exact heq.le.trans hle
  have hall : ∀ᵐ x ∂μ, ∀ p : t, (μ[X | m] x, μ[φ ∘ X | m] x) ∈ C p.val :=
    ae_all_iff.2 fun p ↦ hline p.val
  filter_upwards [hall] with x hx hi
  have hxC : (μ[X | m] x, μ[φ ∘ X | m] x) ∈ ⋂ p, C p := by
    rw [← hcover]
    exact mem_iInter.2 fun p ↦ mem_iInter.2 fun hp ↦ hx ⟨p, hp⟩
  obtain ⟨a, ha⟩ := ApLp.supportingLine hφ hi
  let p : L := ⟨(a, φ (μ[X | m] x) - a * μ[X | m] x), fun y hy ↦ by
    dsimp
    linarith only [ha y hy]⟩
  have h := mem_iInter.mp hxC p
  change a * μ[X | m] x + (φ (μ[X | m] x) - a * μ[X | m] x) ≤ μ[φ ∘ X | m] x at h
  linarith only [h]

/-- On the event that the conditional mean hits a one-sided bound of `X`,
the variable equals that bound. Conditioning its image on the same event
therefore gives the corresponding constant, even at a discontinuity. -/
private theorem equalityAtBound (hm : m ≤ mΩ) (hX : Integrable X μ)
    (hφX : Integrable (φ ∘ X) μ) (c : ℝ)
    (hc : (∀ᵐ x ∂μ, c ≤ X x) ∨ (∀ᵐ x ∂μ, X x ≤ c)) :
    ∀ᵐ x ∂μ, μ[X | m] x = c → X x = c ∧ μ[φ ∘ X | m] x = φ c := by
  let A := {x | μ[X | m] x = c}
  have hAm : MeasurableSet[m] A :=
    stronglyMeasurable_condExp.measurableSet_eq_fun stronglyMeasurable_const
  have hA := hm A hAm
  have hmean : ∫ x in A, X x ∂μ = ∫ _ in A, c ∂μ := by
    rw [← setIntegral_condExp hm hX hAm]
    exact setIntegral_congr_fun hA (fun _ hx ↦ hx)
  have hconst : Integrable (fun _ : Ω ↦ c) (μ.restrict A) := integrable_const _
  have hEq : X =ᵐ[μ.restrict A] fun _ ↦ c := by
    rcases hc with hl | hu
    · exact ((integral_eq_iff_of_ae_le hconst hX.restrict (ae_restrict_of_ae hl)).mp
        hmean.symm).symm
    · exact (integral_eq_iff_of_ae_le hX.restrict hconst (ae_restrict_of_ae hu)).mp hmean
  have hImg : (φ ∘ X) =ᵐ[μ.restrict A] fun _ ↦ φ c :=
    hEq.mono fun x hx ↦ congrArg φ hx
  have hCond : μ[φ ∘ X | m] =ᵐ[μ.restrict A] fun _ ↦ φ c :=
    (condExp_restrict_ae_eq_restrict hm hAm hφX).symm.trans <|
      (condExp_congr_ae (m := m) hImg).trans (by rw [condExp_const hm (φ c)])
  exact (ae_restrict_iff' hA).1 (hEq.and hCond)

private theorem boundaryBounds (hs : Convex ℝ s) {c : ℝ} (hc : c ∉ interior s) :
    (∀ y ∈ s, c ≤ y) ∨ (∀ y ∈ s, y ≤ c) := by
  by_cases hbelow : ∃ a ∈ s, a < c
  · obtain ⟨a, ha, hac⟩ := hbelow
    right
    intro b hb
    apply le_of_not_gt
    intro hcb
    exact hc (mem_interior_iff_mem_nhds.mpr (mem_nhds_iff_exists_Ioo_subset.mpr
      ⟨a, b, ⟨hac, hcb⟩, fun y hy ↦ hs.ordConnected.out ha hb ⟨hy.1.le, hy.2.le⟩⟩))
  · exact Or.inl fun y hy ↦ le_of_not_gt fun h ↦ hbelow ⟨y, hy, h⟩

private theorem boundaryCountable (hs : Convex ℝ s) : (frontier s).Countable := by
  refine ((countable_singleton (sInf s)).insert (sSup s)).mono ?_
  intro c hc
  have hc' : c ∈ closure s ∧ c ∉ interior s := hc
  have hne := closure_nonempty_iff.mp ⟨c, hc'.1⟩
  rcases boundaryBounds hs hc'.2 with hl | hu
  · have hb : BddBelow s := ⟨c, hl⟩
    have hsub : closure s ⊆ Ici (sInf s) := closure_minimal (fun y hy ↦ csInf_le hb hy) isClosed_Ici
    exact Or.inr (le_antisymm (le_csInf hne hl) (hsub hc'.1))
  · have hb : BddAbove s := ⟨c, hu⟩
    have hsub : closure s ⊆ Iic (sSup s) := closure_minimal (fun y hy ↦ le_csSup hb hy) isClosed_Iic
    exact Or.inl (le_antisymm (hsub hc'.1) (csSup_le hne hu))

theorem conditionalJensen : Specs.ConditionalJensen := by
  intro Ω mΩ μ hμ m hm s φ X hφ hXs hX hφX
  have hclosure := hφ.1.closure.condExp_mem hm hX isClosed_closure
    (hXs.mono fun _ hx ↦ subset_closure hx)
  let _ : Countable (frontier s) := (boundaryCountable hφ.1).to_subtype
  have hb : ∀ᵐ x ∂μ, ∀ c : frontier s,
      μ[X | m] x = c.val → X x = c.val ∧ μ[φ ∘ X | m] x = φ c.val := by
    apply ae_all_iff.2
    intro c
    refine equalityAtBound (mΩ := mΩ) hm hX hφX c.val ?_
    rcases boundaryBounds hφ.1 c.property.2 with hl | hu
    · exact Or.inl (hXs.mono fun x hx ↦ hl (X x) hx)
    · exact Or.inr (hXs.mono fun x hx ↦ hu (X x) hx)
  filter_upwards [hXs, hclosure, interiorJensen (mΩ := mΩ) hm hφ hXs hX hφX, hb] with x hx hcl hi he
  by_cases h : μ[X | m] x ∈ interior s
  · exact ⟨interior_subset h, hi h⟩
  · obtain ⟨hval, himg⟩ := he ⟨μ[X | m] x, hcl, h⟩ rfl
    change X x = μ[X | m] x at hval
    exact ⟨hval ▸ hx, himg.ge⟩

end OrdinaryV89.ApCondJensen
