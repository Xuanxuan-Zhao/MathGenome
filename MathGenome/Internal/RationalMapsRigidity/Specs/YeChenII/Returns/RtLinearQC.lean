import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.QcIntegration

open Filter MeasureTheory Set
open scoped Topology NNReal

noncomputable section

namespace YeChenII.RtLinearQCSpec

open DiskSpec CoefficientSpec QcIntegrationSpec QcPassSpec

def realLinearFormula (a b z : ℂ) : ℂ :=
  a * z + b * star z

def markedTriple (c : ℂ) : Fin 3 → S :=
  ![sphereFinite 0, sphereFinite c, sphereInfty]

def constantCoefficient (t : ℂ) : SphereCoefficient univ :=
  AEEqFun.const _ t

def extendedCoefficient (r : ℝ) (t : ℂ) (ν : PlaneCoefficient (disk 0 r)) :
    SphereCoefficient univ := by
  let e : MeasurableEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let f := (disk 0 r).indicator (fun z => t * ν z)
  have hf : Measurable f :=
    (measurable_const.mul ν.measurable).indicator Metric.isOpen_ball.measurableSet
  exact AEEqFun.mk (Function.extend sphereFinite f (fun _ => 0))
    (e.measurable_extend hf measurable_const).aestronglyMeasurable

def linear_solution_type : Prop :=
  ∀ (a b c : ℂ), ‖b‖ < ‖a‖ → c ≠ 0 → realLinearFormula a b c = 1 →
    ‖b / a‖ < 1 ∧
    ∃! L : S ≃ₜ S, NormalizedBeltramiSolution (markedTriple c) (markedTriple 1)
      (constantCoefficient (b / a)) L ∧
      (∀ z : ℂ, L (sphereFinite z) = sphereFinite (realLinearFormula a b z))

def reciprocalFormula (a b z : ℂ) : ℂ :=
  z * star z / (a * star z + b * z)

def reciprocal_chart_type : Prop :=
  ∀ (a b c : ℂ), ‖b‖ < ‖a‖ → c ≠ 0 → realLinearFormula a b c = 1 →
    (∃ C : ℝ≥0, LipschitzWith C (reciprocalFormula a b)) ∧
      QcSpec.W12Loc univ (reciprocalFormula a b)

def coefficients_in_measure_type : Prop :=
  ∀ (r : ℕ → ℝ) (ν : ∀ n, PlaneCoefficient (disk 0 (r n))) (t : ℂ),
    (∀ n, ∀ᵐ z ∂(planeArea.restrict (disk 0 (r n))), ‖ν n z‖ ≤ 1) →
    CoefficientTendstoLocallyL1 atTop (fun n => disk 0 (r n)) (fun n z => ν n z) univ
      (fun _ => 1) →
    (∀ n, ∀ᵐ x ∂sphericalArea, ‖extendedCoefficient (r n) t (ν n) x‖ ≤ ‖t‖) ∧
    TendstoInMeasure sphericalArea (fun n x => extendedCoefficient (r n) t (ν n) x)
      atTop (fun x => constantCoefficient t x)

def linear_solution_limit_type : Prop :=
  ∀ (a b c : ℂ) (r : ℕ → ℝ) (ν : ∀ n, PlaneCoefficient (disk 0 (r n))),
    ‖b‖ < ‖a‖ → c ≠ 0 → realLinearFormula a b c = 1 →
    (∀ n, ∀ᵐ z ∂(planeArea.restrict (disk 0 (r n))), ‖ν n z‖ ≤ 1) →
    CoefficientTendstoLocallyL1 atTop (fun n => disk 0 (r n)) (fun n z => ν n z) univ
      (fun _ => 1) →
    ∃ (L : S ≃ₜ S) (J : ℕ → S ≃ₜ S),
      NormalizedBeltramiSolution (markedTriple c) (markedTriple 1)
        (constantCoefficient (b / a)) L ∧
      (∀ z : ℂ, L (sphereFinite z) = sphereFinite (realLinearFormula a b z)) ∧
      (∀ n, NormalizedBeltramiSolution (markedTriple c) (markedTriple 1)
        (extendedCoefficient (r n) (b / a) (ν n)) (J n)) ∧
      UniformSphereLimit (fun n => J n) L ∧
      UniformSphereLimit (fun n => (J n).symm) L.symm ∧
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n z => finiteChart (J n (sphereFinite z)))
          (realLinearFormula a b) atTop K ∧
        TendstoUniformlyOn (fun n z => finiteChart ((J n).symm (sphereFinite z)))
          (fun z => finiteChart (L.symm (sphereFinite z))) atTop K

def coefficients_in_measure_along_type : Prop :=
  ∀ (F : Filter ℕ) (r : ℕ → ℝ) (ν : ∀ n, PlaneCoefficient (disk 0 (r n))) (t : ℂ),
    (∀ n, ∀ᵐ z ∂(planeArea.restrict (disk 0 (r n))), ‖ν n z‖ ≤ 1) →
    CoefficientTendstoLocallyL1 F (fun n => disk 0 (r n)) (fun n z => ν n z) univ
      (fun _ => 1) →
    (∀ n, ∀ᵐ x ∂sphericalArea, ‖extendedCoefficient (r n) t (ν n) x‖ ≤ ‖t‖) ∧
    TendstoInMeasure sphericalArea (fun n x => extendedCoefficient (r n) t (ν n) x)
      F (fun x => constantCoefficient t x)
def linear_solution_limit_along_type : Prop :=
  ∀ (F : Filter ℕ) (a b c : ℂ) (r : ℕ → ℝ) (ν : ∀ n, PlaneCoefficient (disk 0 (r n))),
    ‖b‖ < ‖a‖ → c ≠ 0 → realLinearFormula a b c = 1 →
    (∀ n, ∀ᵐ z ∂(planeArea.restrict (disk 0 (r n))), ‖ν n z‖ ≤ 1) →
    CoefficientTendstoLocallyL1 F (fun n => disk 0 (r n)) (fun n z => ν n z) univ
      (fun _ => 1) →
    ∃ (L : S ≃ₜ S) (J : ℕ → S ≃ₜ S),
      NormalizedBeltramiSolution (markedTriple c) (markedTriple 1)
        (constantCoefficient (b / a)) L ∧
      (∀ z : ℂ, L (sphereFinite z) = sphereFinite (realLinearFormula a b z)) ∧
      (∀ n, NormalizedBeltramiSolution (markedTriple c) (markedTriple 1)
        (extendedCoefficient (r n) (b / a) (ν n)) (J n)) ∧
      (∀ ε > 0, ∀ᶠ n in F, ∀ x : S, sphericalDist (J n x) (L x) < ε) ∧
      (∀ ε > 0, ∀ᶠ n in F, ∀ x : S, sphericalDist ((J n).symm x) (L.symm x) < ε) ∧
      ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n z => finiteChart (J n (sphereFinite z)))
          (realLinearFormula a b) F K ∧
        TendstoUniformlyOn (fun n z => finiteChart ((J n).symm (sphereFinite z)))
          (fun z => finiteChart (L.symm (sphereFinite z))) F K

end YeChenII.RtLinearQCSpec
