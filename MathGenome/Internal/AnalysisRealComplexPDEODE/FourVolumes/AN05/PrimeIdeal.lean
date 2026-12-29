import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PrimeIdeal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_FINITE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import Mathlib.RingTheory.Ideal.GoingUp

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.OrdinarySheets
noncomputable section
open Filter Topology
namespace FourVolumes.AN05.Sheets

variable {n d k : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d}

private lemma zeroLocus (G : Fin k → Rn n) (hG : Ideal.span (Set.range G) = P) :
    ∃ S : AnalyticSetGerm (0 : Cn n), IsZeroGermOf P S ∧
      S.val = ((fun x => x ∈ locus (rep ∘ G)) : Germ (𝓝 (0 : Cn n)) Prop) := by
  let g := rep ∘ G
  have H (i : Fin k) : ∃ U, IsOpen U ∧ (0 : Cn n) ∈ U ∧ HolomorphicOn (g i) U :=
    (G i).property.choose_spec.1
  choose U ho hz hh using H
  let V := ⋂ i, U i
  have vo : IsOpen V := isOpen_iInter_of_finite ho
  have vz : (0 : Cn n) ∈ V := Set.mem_iInter.mpr hz
  have A : IsAnalyticSubset V (V ∩ locus g) := by
    refine ⟨vo, Set.inter_subset_left, fun x hx =>
      ⟨V,vo,hx,Set.Subset.rfl,k,g,?_,fun z h => ⟨fun p => p.2,fun p => ⟨h,p⟩⟩⟩⟩
    exact fun i => (holomorphicIff vo).2 ((powerDifferentiable (hh i)).mono
      (Set.iInter_subset U i))
  let S : AnalyticSetGerm (0 : Cn n) :=
    ⟨((fun x => x ∈ locus g) : Germ (𝓝 (0 : Cn n)) Prop), V, _, vz, A,
      Germ.coe_eq.mpr ((vo.eventually_mem vz).mono fun x hx =>
        propext ⟨fun p => p.2, fun p => ⟨hx,p⟩⟩)⟩
  refine ⟨S, ⟨?_,?_⟩,rfl⟩
  · change P ≤ germVanishingIdeal S
    rw [← hG, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change Germ.LiftRel (fun p c => p → c = 0) S.val (G i).val
    rw [← rep_eq (G i)]
    exact Eventually.of_forall fun x hx => hx i
  · intro T hT
    change P ≤ germVanishingIdeal T at hT
    obtain ⟨_,Z,_,_,e⟩ := T.property
    have H (i : Fin k) : ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → g i x = 0 := by
      have m : G i ∈ P := hG ▸ Ideal.subset_span (Set.mem_range_self i)
      have h := hT m
      change Germ.LiftRel (fun p c => p → c = 0) T.val (G i).val at h
      rw [← e, ← rep_eq (G i)] at h
      exact h
    change T.val ≤ S.val
    rw [← e]
    exact (eventually_all.mpr H).mono fun x hx h => fun i => hx i h


/-- Shrink the transverse radii first, then the base. This works even
if either group of coordinates is empty. -/
private lemma ordinaryImage (a : ProjectionData b)
    (c : Fin n → ℂ) (g : Fin k → Cn n → ℂ)
    (H : ∃ ε : ℝ, 0 < ε ∧ ∀ r : Trans n d → ℝ, (∀ i, 0 < r i ∧ r i < ε) →
        ∃ η : ℝ, 0 < η ∧ ∀ s : Polyradius d, (∀ j, s.val j < η) → Adapted a c g r s)
    {U : Set (Cn n)} (hU : U ∈ 𝓝 (0 : Cn n)) :
    ∀ᶠ z in 𝓝 (0 : Cn d), rep (projectionDelta a.Q) z ≠ 0 →
      ∃ x ∈ U, x ∈ locus g ∧ base b x = z := by
  have ht : Tendsto b.coords.symm (𝓝 0) (𝓝 0) := by
    simpa using b.coords.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt
      (x := 0) |>.tendsto
  obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp (ht hU)
  obtain ⟨ε,hε,H⟩ := H
  let r : Trans n d → ℝ := fun _ => min (ε/2) ρ
  obtain ⟨η,hη,K⟩ := H r (fun _ => ⟨lt_min (half_pos hε) hρ,
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩)
  let s : Polyradius d := ⟨fun _ => min (η/2) ρ, fun _ => lt_min (half_pos hη) hρ⟩
  obtain ⟨_,_,_,_,_,_,_,_,sheets⟩ := K s (fun _ =>
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη))
  filter_upwards [(GermSeries.discOpen s).mem_nhds (GermSeries.discZero s)] with z hz
  intro hn
  obtain ⟨V,hv,_,f,_,hf⟩ := (sheets z hz hn).2
  let j : Fin a.q := ⟨0,a.positive⟩
  let x := f j z
  have hx := (hf z hv).2 ▸ (Set.mem_range_self (f := fun i => f i z) j)
  obtain ⟨⟨⟨hb,hw⟩,hg⟩,he⟩ := hx
  refine ⟨x,?_,hg,he⟩
  have small : ‖b.coords x‖ < ρ := by
    apply (pi_norm_lt_iff hρ).2
    intro i
    by_cases hi : d ≤ i.val
    · exact lt_of_lt_of_le (hw ⟨i,hi⟩) (min_le_right _ _)
    · have m := hb ⟨i.val,lt_of_not_ge hi⟩
      simp only [Pi.zero_apply, sub_zero] at m
      exact lt_of_lt_of_le m (min_le_right _ _)
  have inside : b.coords x ∈ Metric.ball 0 ρ := by
    rwa [Metric.mem_ball, dist_zero_right]
  have h := sub inside
  change b.coords.symm (b.coords x) ∈ U at h
  simpa using h

/-- In the finite domain over the base, any nonzero element of the
image ideal forces a nonzero coefficient into its contraction. This
uses a monic integral equation with any initial powers of X removed. -/
private lemma contraction (b : ProjectionBase P d) (I : Ideal (Rn n)) (h : P ≤ I)
    (hz : ∀ u, b.pull u ∈ I → u = 0) : I = P := by
  let := b.prime
  let π := Ideal.Quotient.mk P
  have ec : (I.map π).comap π = I := by
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, sup_eq_left]
    intro x hx
    exact h ((Ideal.Quotient.eq_zero_iff_mem).mp (Ideal.mem_bot.mp hx))
  have e : (I.map π).comap (projectionInclusion b) = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    apply Ideal.mem_bot.mpr
    apply hz
    rw [← ec]
    exact hu
  refine le_antisymm ?_ h
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  by_contra hn
  obtain ⟨p,hp,he⟩ := b.finite.to_isIntegral (π x)
  exact Ideal.comap_ne_bot_of_root_mem hn (Ideal.mem_map_of_mem π hx) hp.ne_zero he e

theorem primeIdeal : Expected.primeIdeal := by
  intro n P hP
  obtain ⟨d,b,⟨a⟩⟩ := finiteProjectionAlgebra P
  obtain ⟨c,t,ht,et⟩ := a.linearForm
  obtain ⟨k,G,hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (germNoetherian n P)
  obtain ⟨S,hS,eS⟩ := zeroLocus G hG
  have H := (ordinarySheets a c t ht et G (rep ∘ G) hG (fun i => (rep_eq (G i)).symm)).2
  refine ⟨S,hS,contraction b _ hS.1 ?_⟩
  intro u hu
  change Germ.LiftRel (fun p v => p → v = 0) S.val (b.pull u).val at hu
  rw [eS,b.pull_eq u (rep u) (rep_eq u).symm] at hu
  let U := {x | x ∈ locus (rep ∘ G) → rep u (base b x) = 0}
  have hU : U ∈ 𝓝 (0 : Cn n) := hu
  -- Ordinary surjectivity kills u off the discriminant. Multiplication
  -- by the discriminant gives a germ identity on the entire base.
  have van : (fun z => rep (projectionDelta a.Q) z * rep u z) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [ordinaryImage a c (rep ∘ G) H hU] with z hz
    by_cases e : rep (projectionDelta a.Q) z = 0
    · exact mul_eq_zero_of_left e _
    obtain ⟨x,hx,hg,rfl⟩ := hz e
    exact mul_eq_zero_of_right _ (hx hg)
  have m : projectionDelta a.Q * u = 0 := by
    apply Subtype.ext
    change (projectionDelta a.Q).val * u.val = 0
    rw [← rep_eq (projectionDelta a.Q), ← rep_eq u]
    exact Germ.coe_eq.mpr van
  exact (mul_eq_zero.mp m).resolve_left a.nonzero

end FourVolumes.AN05.Sheets
