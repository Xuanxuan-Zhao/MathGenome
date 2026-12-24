import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTranslations
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLinearQC
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Deform
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Mobius

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace YeChenII.RtDeformationsSpec

open DiskSpec CoefficientSpec DegreeDefsSpec RatdefsSpec LimitSpec
open RtTranslationsSpec RtLinearQCSpec QcIntegrationSpec MobiusSpec

/-- Limits of the two rescaled short directions, with the length dichotomy
taken along the same free ultrafilter. -/
def short_direction_limits_type : Prop :=
  ∀ (u : FreeUltrafilter) (δ D : ℕ → ℝ) (b c : ℕ → ℂ),
    let F := freeFilter u
    (∀ n, 0 < δ n ∧ δ n ≤ D n) →
    ScalesComparable F (fun n => ‖b n‖) δ →
    ScalesComparable F (fun n => ‖c n‖) D →
    ScalesComparable F (fun n => |translationDet (b n) (c n)|) (fun n => δ n * D n) →
    ∃ B C : ℂ, ‖B‖ = 1 ∧ translationDet B C ≠ 0 ∧
      TranslationDirectionsIndependent B C ∧
      Tendsto (fun n => b n / (‖b n‖ : ℂ)) F (𝓝 B) ∧
      Tendsto (fun n => c n / (D n : ℂ)) F (𝓝 C) ∧
      (ScaleIsLittleO F δ D ∨ ScalesComparable F δ D)

/-- The real-linear model at each fixed positive outer index. The Boolean
records whether the shorter length is little-o of the longer length. -/
def transverse_linear_model_type : Prop :=
  ∀ (B C : ℂ) (short : Bool) (l : ℕ),
    translationDet B C ≠ 0 → 1 ≤ l →
    ∃ (a b : ℂ) (L : ℂ ≃L[ℝ] ℂ),
      ‖b‖ < ‖a‖ ∧
      (∀ z, L z = realLinearFormula a b z) ∧ L C = 1 ∧
      (if short then ∀ z, L z = z / C
       else L B = ((-Real.sign (translationDet B C) / (l : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The two fixed critical markings and the common affine coordinate exist
for every map of the degree considered in §9. -/
def critical_markings_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d),
    ∃ p q : MobiusTriple,
      p.val.1 ∈ criticalSet univ f.val ∧ p.val.2.1 ∈ criticalSet univ f.val ∧
      q.val.1 = sphereInfty ∧ q.val.2.1 = sphereFinite 0

/-- Pass from the phase-normalized representative in Lemma 9.3 to a
coefficient class that can be integrated on the sphere. -/
def phase_normalization_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (F : Filter ℕ) (f : Rat d) (μ : SphereCoefficient univ)
    (phase : UnitPhase) (r : ℕ → ℝ) (Y : ℕ → ℂ → S),
    FieldsSpec.NormalizedJuliaField hd f μ →
    let U := fun n => disk 0 (r n)
    (∀ n, PlaneSphereUnivalentOn (U n) (Y n)) →
    CoefficientTendstoLocallyL1 F U
      (fun n => planeSphereBeltramiPull (Y n) (fun x => (phase : ℂ) * μ x)) univ
      (fun _ => 1) →
    ∃ μ₁ : SphereCoefficient univ,
      (μ₁ : S → ℂ) =ᵐ[sphericalArea] (fun x => (phase : ℂ) * μ x) ∧
      (∀ᵐ x ∂sphericalArea, ‖μ₁ x‖ ≤ 1) ∧ sphereCoefficientInvariant f.val μ₁ ∧
      CoefficientTendstoLocallyL1 F U
        (fun n => planeSphereBeltramiPull (Y n) μ₁) univ (fun _ => 1)

/-- The global deformation, for a single value of the Beltrami parameter.
The first two entries of the marking are critical. -/
def marked_deformation_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (μ : SphereCoefficient univ) (p : MobiusTriple) (t : ℂ),
    p.val.1 ∈ criticalSet univ f.val → p.val.2.1 ∈ criticalSet univ f.val →
    (∀ᵐ x ∂sphericalArea, ‖μ x‖ ≤ 1) → sphereCoefficientInvariant f.val μ →
    ‖t‖ < 1 →
    let points : Fin 3 → S := ![p.val.1, p.val.2.1, p.val.2.2]
    ∃ (β : SphereCoefficient univ) (H : S ≃ₜ S) (g : Rat d),
      (β : S → ℂ) =ᵐ[sphericalArea] (fun x => t * μ x) ∧
      NormalizedBeltramiSolution points points β H ∧
      g.val = H ∘ f.val ∘ H.symm ∧
      (∀ x, localDegree g.val (H x) = localDegree f.val x) ∧
      p.val.1 ∈ criticalSet univ g.val ∧ p.val.2.1 ∈ criticalSet univ g.val ∧
      (t = 0 → (H : S → S) = id)

/-- Local coordinates at a fixed deformation. The parameter, marking and
rational conjugate are chosen once, before the inner limit. The field is
already in the unit-phase normalization of Lemma 9.3. -/
def fixed_deformation_coordinates_type : Prop :=
  ∀ {d : ℕ} (F : Filter ℕ) [F.NeBot] (f : Rat d) (μ : SphereCoefficient univ)
    (p q : MobiusTriple) (r : ℕ → ℝ) (Y : ℕ → ℂ → S)
    (u v : ℕ → ℂ) (a b C : ℂ) (L : ℂ ≃L[ℝ] ℂ),
    p.val.1 ∈ criticalSet univ f.val → p.val.2.1 ∈ criticalSet univ f.val →
    q.val.1 = sphereInfty → q.val.2.1 = sphereFinite 0 →
    (∀ᵐ x ∂sphericalArea, ‖μ x‖ ≤ 1) → sphereCoefficientInvariant f.val μ →
    ‖b‖ < ‖a‖ → L C = 1 → (∀ z, L z = realLinearFormula a b z) →
    let U := fun n => disk 0 (r n)
    (∀ n, 0 < r n ∧ PlaneSphereUnivalentOn (U n) (Y n) ∧
      MapsTo (Y n) (U n) (criticalSet univ f.val)ᶜ) →
    CoefficientTendstoLocallyL1 F U (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => 1) →
    let points : Fin 3 → S := ![p.val.1, p.val.2.1, p.val.2.2]
    let M := mobiusNormalization p q
    let t := b / a
    ∃ (β : SphereCoefficient univ) (H : S ≃ₜ S) (g : Rat d)
      (ν : ∀ n, PlaneCoefficient (U n)) (J : ℕ → S ≃ₜ S),
      (β : S → ℂ) =ᵐ[sphericalArea] (fun x => t * μ x) ∧
      NormalizedBeltramiSolution points points β H ∧
      g.val = H ∘ f.val ∘ H.symm ∧
      (∀ x, localDegree g.val (H x) = localDegree f.val x) ∧
      p.val.1 ∈ criticalSet univ g.val ∧ p.val.2.1 ∈ criticalSet univ g.val ∧
      (t = 0 → (H : S → S) = id) ∧
      (∀ n, (ν n : ℂ → ℂ) =ᵐ[planeArea.restrict (U n)] planeSphereBeltramiPull (Y n) μ) ∧
      (∀ n, NormalizedBeltramiSolution (markedTriple C) (markedTriple 1)
        (extendedCoefficient (r n) t (ν n)) (J n)) ∧
      let j := fun n z => finiteChart (J n (sphereFinite z))
      let jinv := fun n z => finiteChart ((J n).symm (sphereFinite z))
      let V := fun n => j n '' U n
      let Z := fun n z => finiteChart (M (H (Y n (jinv n z))))
      let P := fun n z => Z n 0 + deriv (Z n) 0 * z
      let Pinv := fun n z => (z - Z n 0) / deriv (Z n) 0
      let Q := fun n z => Pinv n (Z n z)
      let A := fun n z => Pinv n (finiteChart (M (H (Y n z))))
      let Ainv := fun n => chartInverse (U n) (A n)
      TendstoLocallyUniformlyOn F dist (fun _ => univ) j univ L ∧
      TendstoLocallyUniformlyOn F dist (fun _ => univ) jinv univ L.symm ∧
      (∀ n, UnivalentOn (V n) (Z n) ∧ deriv (Z n) 0 ≠ 0 ∧
        ∀ z ∈ V n, M (H (Y n (jinv n z))) ≠ sphereInfty ∧
          M (H (Y n (jinv n z))) ≠ sphereFinite 0) ∧
      TendstoLocallyUniformlyOn F dist V Q univ id ∧
      TendstoLocallyUniformlyOn F dist V (fun n => deriv (Q n)) univ (fun _ => 1) ∧
      (∀ n, InjOn (A n) (U n) ∧ (∀ z ∈ U n, A n z = Q n (j n z)) ∧
        ∀ z ∈ U n, P n (A n z) = finiteChart (M (H (Y n z)))) ∧
      TendstoLocallyUniformlyOn F dist U A univ L ∧
      TendstoLocallyUniformlyOn F dist (fun n => A n '' U n) Ainv univ L.symm ∧
      ∀ R C₀ : ℝ, 2 ≤ R → (∀ᶠ n in F, ‖u n‖ + ‖v n‖ ≤ C₀) →
        let K := 3 + C₀ + (R + 1) * ‖L.symm.toContinuousLinearMap‖
        ∀ᶠ n in F, disk 0 K ⊆ U n ∧
          ∀ z ∈ Metric.closedBall 0 R,
            z ∈ A n '' U n ∧ Ainv n z ∈ disk 0 K ∧
              Ainv n z + u n ∈ disk 0 K ∧ Ainv n z + v n ∈ disk 0 K

end YeChenII.RtDeformationsSpec
