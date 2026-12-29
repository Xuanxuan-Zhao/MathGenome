import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WeakSource
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive

open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set Filter
open scoped NNReal Topology
open P201.Common.IntegratedMild
noncomputable section
namespace FourVolumes.EQ01.WeakSource
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]
local instance : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
local instance : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X

/-- Integrate the two continuous coordinates together in the complete graph. -/
private theorem integrate_graph (S : C0Semigroup 𝕜 X) (b : ℝ≥0)
    (u w : ℝ → X) (hu : ContinuousOn u (Icc 0 (b : ℝ)))
    (hw : ContinuousOn w (Icc 0 (b : ℝ)))
    (h : ∀ t ∈ Icc 0 (b : ℝ), ∃ ht : u t ∈ (Generator S).domain,
      Generator S ⟨u t, ht⟩ = w t)
    (t : ℝ) (ht : t ∈ Icc 0 (b : ℝ)) :
    ∃ hm : primitive (𝕜 := 𝕜) u t ∈ (Generator S).domain,
      Generator S ⟨primitive (𝕜 := 𝕜) u t, hm⟩ = primitive (𝕜 := 𝕜) w t := by
  classical
  let : CompleteSpace (Unbounded.GraphDomain (Generator S)) := graph_complete S
  let : NormedSpace ℝ (Unbounded.GraphDomain (Generator S)) :=
    NormedSpace.restrictScalars ℝ 𝕜 _
  let : IsScalarTower ℝ 𝕜 (Unbounded.GraphDomain (Generator S)) :=
    IsScalarTower.restrictScalars ℝ 𝕜 _
  have lift : ∀ r : ℝ, ∃ z : Unbounded.GraphDomain (Generator S),
      r ∈ Icc 0 (b : ℝ) → graphInclusion _ z = u r ∧ graphGenerator _ z = w r := by
    intro r
    by_cases hr : r ∈ Icc 0 (b : ℝ)
    · obtain ⟨hm, he⟩ := h r hr
      exact ⟨⟨u r, hm⟩, fun _ => ⟨rfl, he⟩⟩
    · exact ⟨0, fun hx => (hr hx).elim⟩
  choose z hz using lift
  have h₁ : ContinuousOn (fun r => graphInclusion _ (z r)) (Icc 0 (b : ℝ)) :=
    hu.congr (fun r hr => (hz r hr).1)
  have h₂ : ContinuousOn (fun r => graphGenerator _ (z r)) (Icc 0 (b : ℝ)) :=
    hw.congr (fun r hr => (hz r hr).2)
  have hc : ContinuousOn z (Icc 0 (b : ℝ)) := fun r hr =>
    (ClassicalEvolution.tendsto_graph_iff (Generator S)).mpr ⟨h₁ r hr, h₂ r hr⟩
  have hi : IntervalIntegrable z volume 0 t := (hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  let y := ∫ r in (0 : ℝ)..t, z r
  have sub : uIcc 0 t ⊆ Icc 0 (b : ℝ) := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have e₁ : graphInclusion _ y = primitive (𝕜 := 𝕜) u t := by
    unfold y primitive
    rw [← (graphInclusion (Generator S)).intervalIntegral_comp_comm hi]
    exact intervalIntegral.integral_congr fun r hr => (hz r (sub hr)).1
  have e₂ : graphGenerator _ y = primitive (𝕜 := 𝕜) w t := by
    unfold y primitive
    rw [← (graphGenerator (Generator S)).intervalIntegral_comp_comm hi]
    exact intervalIntegral.integral_congr fun r hr => (hz r (sub hr)).2
  have hm : primitive (𝕜 := 𝕜) u t ∈ (Generator S).domain := by
    rw [← e₁]
    exact (Unbounded.GraphDomain.toDomain _ y).property
  refine ⟨hm, ?_⟩
  rw [show (⟨primitive (𝕜 := 𝕜) u t, hm⟩ : (Generator S).domain) =
    Unbounded.GraphDomain.toDomain _ y from Subtype.ext e₁.symm]
  exact e₂

/-- Use integrated uniqueness to identify the primitive of the auxiliary
trajectory with the source convolution. -/
theorem weakSource : Expected.weakSource := by
  intro 𝕜 X _ _ _ _ S b hb f g
  intro hf hg hd
  have hfi := hf.integrableOn_Icc (μ := volume)
  have hgi : IntegrableOn g (Icc 0 (b : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr hg)
  obtain ⟨c, _, _, _, he⟩ := primitiveRepresentative ⟨b, hb⟩ f g
    (hfi.mono_set Ioo_subset_Icc_self) hg hd
  have ef := he f hf (EventuallyEq.refl _ _)
  have ec : f 0 = c := by
    simpa using ef (show (0 : ℝ) ∈ Icc 0 (b : ℝ) from ⟨le_rfl, hb.le⟩)
  let v := mildSolution S (f 0) g
  let u := primitive (𝕜 := 𝕜) v
  have hv : IsIntegratedSolution S b (f 0) g v :=
    (D02_02.primitive_equation S b hb (f 0) g hgi).1
  have hu : ContinuousOn u (Icc 0 (b : ℝ)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hv.1.intervalIntegrable_of_Icc (μ := volume) hb.le) left_mem_uIcc
    rw [uIcc_of_le hb.le] at hc
    exact hc
  have hw := hv.1.sub hf
  have hgraph : ∀ t ∈ Icc 0 (b : ℝ), ∃ hm : u t ∈ (Generator S).domain,
      Generator S ⟨u t, hm⟩ = v t - f t := by
    intro t ht
    obtain ⟨hm, eq⟩ := hv.2 t ht
    refine ⟨hm, ?_⟩
    have ft : f t = f 0 + primitive (𝕜 := 𝕜) g t := by
      rw [ec]
      exact ef ht
    rw [eq, ft]
    unfold u
    abel
  have sol : IsIntegratedSolution S b 0 f u := by
    refine ⟨hu, ?_⟩
    intro t ht
    obtain ⟨hm, eq⟩ := integrate_graph S b u (fun r => v r - f r) hu hw hgraph t ht
    refine ⟨hm, ?_⟩
    rw [eq, zero_add]
    have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
    unfold u primitive
    rw [intervalIntegral.integral_sub
      ((hv.1.mono sub).intervalIntegrable_of_Icc ht.1)
      ((hf.mono sub).intervalIntegrable_of_Icc ht.1), sub_add_cancel]
  have eu := (D02_02.primitive_equation S b hb 0 f hfi).2 u sol
  have hgph : ∀ t : Icc (0 : ℝ) (b : ℝ),
      ∃ hm : mildSolution S 0 f t ∈ (Generator S).domain,
        Generator S ⟨mildSolution S 0 f t, hm⟩ = v t - f t := by
    intro t
    rw [← (show u t = mildSolution S 0 f t from eu t.property)]
    exact hgraph t t.property
  choose hm him using hgph
  refine ⟨hm, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply (ClassicalEvolution.tendsto_graph_iff (Generator S)).mpr
    constructor
    · exact (continuousOn_iff_continuous_restrict.mp
        (hu.congr eu.symm)).continuousAt
    · have cont := continuousOn_iff_continuous_restrict.mp hw
      have hc : Continuous (fun r : Icc (0 : ℝ) (b : ℝ) =>
          Generator S ⟨mildSolution S 0 f r, hm r⟩) := by
        rw [funext him]
        exact cont
      exact hc.continuousAt
  · intro t
    exact (him t).trans (add_sub_right_comm _ _ _)

end FourVolumes.EQ01.WeakSource
