import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D02_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.WeakSource
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GraphSource
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SemigroupFacts
import Batteries.Tactic.OpenPrivate

open ExpandedFA ExpandedFA.Semigroups Unbounded MeasureTheory Set
open scoped NNReal
open P201.Common.IntegratedMild (graphInclusion graphGenerator primitive)
open private integrate_graph from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.WeakSource
namespace FourVolumes.EQ01.D02_06
open Evolution

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

private theorem primitive_deriv (b : ℝ≥0) (f : ℝ → X)
    (hf : ContinuousOn f (Icc 0 (b : ℝ))) (t : ℝ) (ht : t ∈ Icc 0 (b : ℝ)) :
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    HasDerivWithinAt (primitive (𝕜 := 𝕜) f) (f t) (Icc 0 (b : ℝ)) t := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let e := InhomogeneousEvolution.extendForcing b f
  have hc : Continuous e := InhomogeneousEvolution.extendForcing_continuous b hf
  have hd : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, e s) (e t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he (r : ℝ) (hr : r ∈ Icc 0 (b : ℝ)) :
      primitive (𝕜 := 𝕜) f r = ∫ s in (0 : ℝ)..r, e s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.1] at hs
    exact (InhomogeneousEvolution.extendForcing_eq b f ⟨hs.1, hs.2.trans hr.2⟩).symm
  rw [show e t = f t from InhomogeneousEvolution.extendForcing_eq b f ht] at hd
  exact hd.hasDerivWithinAt.congr he (he t ht)

theorem classical_trajectory : Expected.ClassicalTrajectory := by
  intro 𝕜 X _ _ _ _ S b hb x f
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  intro hf
  refine ⟨?_, fun u hu => C02_07.classical_formula S b hb x f u hf hu⟩
  intro hx hreg
  let I := Icc (0 : ℝ) (b : ℝ)
  let A := Generator S
  let u := mildSolution S x f
  have lift : ∃ v : I → GraphDomain A, Continuous v ∧
      ∀ t : I, graphInclusion A (v t) = mildSolution S 0 f t := by
    rcases hreg with ⟨_, g, hg, hd⟩ | ⟨F, hF, he⟩
    · obtain ⟨hm, hc, _⟩ := WeakSource.weakSource S b hb f g hf
        (memLp_one_iff_integrable.mp hg) hd
      exact ⟨fun t => ⟨_, hm t⟩, hc, fun _ => rfl⟩
    · obtain ⟨_, _, _, v, hv, heq⟩ := GraphSource.graph_convolution S b hb f F hF he
      exact ⟨v, hv, fun t => (heq t).1⟩
  obtain ⟨v, hv, he⟩ := lift
  let w := fun r : ℝ => S.operators r.toNNReal (A ⟨x, hx⟩) +
    graphGenerator A (v (projIcc 0 (b : ℝ) hb.le r))
  have hw : ContinuousOn w I :=
    ((S.continuous_real_orbit _).add
      ((graphGenerator A).continuous.comp (hv.comp continuous_projIcc))).continuousOn
  have hg (r : ℝ) (hr : r ∈ I) : ∃ hm : u r ∈ A.domain, A ⟨u r, hm⟩ = w r := by
    let t : I := ⟨r, hr⟩
    have hd := SemigroupFacts.domain_invariant S r.toNNReal x hx
    let y : A.domain := ⟨_, hd⟩
    let z := GraphDomain.toDomain A (v t)
    have hu : u r = ((y + z : A.domain) : X) := by
      change u r = S.operators r.toNNReal x + graphInclusion A (v t)
      rw [he]
      simp only [u, mildSolution, Evolution.Expected.mildSolutionValue,
        P201.Common.IntegratedMild.mildSolution, InhomogeneousEvolutionSpec.solution,
        map_zero, zero_add]
      <;> rfl
    rw [hu]
    refine ⟨(y + z).property, ?_⟩
    change A (y + z) = _
    rw [A.map_add, show A y = S.operators r.toNNReal (A ⟨x, hx⟩) from SemigroupFacts.generator_commutes S r.toNNReal ⟨x, hx⟩ hd]
    unfold w
    rw [projIcc_of_mem _ hr]
    rfl
  have hsol : IsIntegratedSolution S b x f u :=
    (D02_02.primitive_equation S b hb x f hf.integrableOn_Icc).1
  have eq (r : ℝ) (hr : r ∈ I) :
      u r = x + primitive (𝕜 := 𝕜) w r + primitive (𝕜 := 𝕜) f r := by
    obtain ⟨hm, heq⟩ := integrate_graph S b u w hsol.1 hw hg r hr
    exact (hsol.2 r hr).choose_spec.trans (by rw [heq])
  have hd (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt u (w r + f r) I r :=
    (((primitive_deriv (𝕜 := 𝕜) b w hw r hr).const_add x).add
      (primitive_deriv (𝕜 := 𝕜) b f hf r hr)).congr eq (eq r hr)
  choose hm him using fun t : I => hg t t.property
  refine ⟨(C02_07.mild S b hb x f hf.integrableOn_Icc).2.2, hm, ?_, ?_, ?_⟩
  · apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hb)).mpr
    refine ⟨fun r hr => (hd r hr).differentiableWithinAt, ?_⟩
    exact (hw.add hf).congr fun r hr => (hd r hr).derivWithin (uniqueDiffOn_Icc hb r hr)
  · intro t
    change HasDerivWithinAt u (A ⟨u t, hm t⟩ + f t) I t
    rw [him]
    exact hd t t.property
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply (ClassicalEvolution.tendsto_graph_iff A).mpr
    constructor
    · exact hsol.1.domRestrict.continuousAt
    · have hc : Continuous (fun r : I => A ⟨u r, hm r⟩) := by
        rw [funext him]
        exact hw.domRestrict
      exact hc.continuousAt

end FourVolumes.EQ01.D02_06
