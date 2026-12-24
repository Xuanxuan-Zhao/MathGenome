import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtDeformations

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace YeChenII.RtJointStepsSpec

open DiskSpec CoefficientSpec DegreeDefsSpec RatdefsSpec LimitSpec
open RtTranslationsSpec RtLinearQCSpec QcIntegrationSpec MobiusSpec

/-- Data of a single deformation. Only the local normalizations are indexed
by the inner index. -/
structure StepCharts (d : ℕ) where
  a : ℂ
  b : ℂ
  L : ℂ ≃L[ℝ] ℂ
  β : SphereCoefficient univ
  H : S ≃ₜ S
  g : Rat d
  J : ℕ → S ≃ₜ S

namespace StepCharts

variable {d : ℕ} (T : StepCharts d) (p q : MobiusTriple) (Y : ℕ → ℂ → S)

def Z (n : ℕ) (z : ℂ) : ℂ :=
  finiteChart (mobiusNormalization p q
    (T.H (Y n (finiteChart ((T.J n).symm (sphereFinite z))))))

def P (n : ℕ) (z : ℂ) : ℂ := T.Z p q Y n 0 + deriv (T.Z p q Y n) 0 * z

def Pinv (n : ℕ) (z : ℂ) : ℂ := (z - T.Z p q Y n 0) / deriv (T.Z p q Y n) 0

def Smap (n : ℕ) (z : ℂ) : ℂ :=
  T.Pinv p q Y n (finiteChart (mobiusNormalization p q (T.H (Y n z))))

def Sinv (r : ℕ → ℝ) (n : ℕ) : ℂ → ℂ :=
  chartInverse (disk 0 (r n)) (T.Smap p q Y n)

/-- The sphere-valued return in the common marked Möbius coordinate. -/
def returnPoint (j n : ℕ) (z : ℂ) : S :=
  mobiusNormalization p q
    (ratIterate T.g j (mobiusNormalization q p (sphereFinite (T.P p q Y n z))))

def returnMap (j n : ℕ) (z : ℂ) : ℂ :=
  T.Pinv p q Y n (finiteChart (T.returnPoint p q Y j n z))

end StepCharts

def stepScale (short : Bool) (l : ℕ) (ρ : ℝ) : ℝ :=
  if short then ρ else ρ / (l : ℝ)

def stepDirection (short : Bool) (B C : ℂ) : ℂ :=
  if short then B / C else ((-Real.sign (translationDet B C) : ℝ) : ℂ) * Complex.I

/-- Fixed-outer-index data and estimates. The two returns are taken only at
points where their values are finite in the common marked coordinate. -/
def FixedStepLimits {d : ℕ} (F : Filter ℕ) (f : Rat d) (μ : SphereCoefficient univ)
    (p q : MobiusTriple) (r : ℕ → ℝ) (Y : ℕ → ℂ → S) (h k : ℕ → ℕ)
    (ρ : ℕ → ℝ) (Bn Cn : ℕ → ℂ) (B C : ℂ) (short : Bool) (l : ℕ)
    (T : StepCharts d) : Prop :=
  let U := fun n => disk 0 (r n)
  let A := T.Smap p q Y
  let Ainv := T.Sinv p q Y r
  let u := fun n => ρ n • Bn n
  let t := T.b / T.a
  let points : Fin 3 → S := ![p.val.1, p.val.2.1, p.val.2.2]
  let eta := fun n => stepScale short l (ρ n)
  let v := stepDirection short B C
  ‖T.b‖ < ‖T.a‖ ∧ (∀ z, T.L z = realLinearFormula T.a T.b z) ∧ T.L C = 1 ∧
  (if short then T.b = 0 ∧ ∀ z, T.L z = z / C
   else T.L B = ((l : ℝ)⁻¹ • v)) ∧
  (T.β : S → ℂ) =ᵐ[sphericalArea] (fun x => t * μ x) ∧
  NormalizedBeltramiSolution points points T.β T.H ∧
  T.g.val = T.H ∘ f.val ∘ T.H.symm ∧
  (∀ x, localDegree T.g.val (T.H x) = localDegree f.val x) ∧
  p.val.1 ∈ criticalSet univ T.g.val ∧ p.val.2.1 ∈ criticalSet univ T.g.val ∧
  (t = 0 → (T.H : S → S) = id) ∧
  (∃ ν : ∀ n, PlaneCoefficient (U n),
    (∀ n, (ν n : ℂ → ℂ) =ᵐ[planeArea.restrict (U n)] planeSphereBeltramiPull (Y n) μ) ∧
    ∀ n, NormalizedBeltramiSolution (markedTriple C) (markedTriple 1)
      (extendedCoefficient (r n) t (ν n)) (T.J n)) ∧
  (∀ n, InjOn (A n) (U n) ∧ A n 0 = 0 ∧ deriv (T.Z p q Y n) 0 ≠ 0) ∧
  TendstoLocallyUniformlyOn F dist U A univ T.L ∧
  TendstoLocallyUniformlyOn F dist (fun n => A n '' U n) Ainv univ T.L.symm ∧
  (∀ R C₀ : ℝ, 2 ≤ R → (∀ᶠ n in F, ‖u n‖ + ‖Cn n‖ ≤ C₀) →
    let K := 3 + C₀ + (R + 1) * ‖T.L.symm.toContinuousLinearMap‖
    ∀ᶠ n in F, disk 0 K ⊆ U n ∧
      ∀ z ∈ Metric.closedBall 0 R,
        z ∈ A n '' U n ∧ Ainv n z ∈ disk 0 K ∧
        Ainv n z + u n ∈ disk 0 K ∧ Ainv n z + Cn n ∈ disk 0 K) ∧
  (∀ R ≥ (2 : ℝ), ∀ᶠ n in F, ∀ z ∈ Metric.closedBall 0 R,
    T.returnPoint p q Y (h n) n z ≠ sphereInfty ∧
    T.returnPoint p q Y (k n) n z ≠ sphereInfty ∧
    T.returnMap p q Y (h n) n z = A n (Ainv n z + u n) ∧
    T.returnMap p q Y (k n) n z = A n (Ainv n z + Cn n)) ∧
  ∀ R ≥ (2 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in F, 0 < eta n ∧
    ∀ z ∈ Metric.closedBall 0 R,
      ‖(T.returnMap p q Y (h n) n z - z) / (eta n : ℂ) - v‖ < ε ∧
      ‖T.returnMap p q Y (k n) n z - (z + 1)‖ < ε

/-- The rescaled steps of Lemma 9.3 in the affine charts of the deformations.
The coefficient in the given charts has already been normalized to one. -/
def joint_transverse_steps_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (outer inner : FreeUltrafilter)
    (f : Rat d) (μ : SphereCoefficient univ)
    (r : ℕ → ℝ) (Y : ℕ → ℂ → S) (h k : ℕ → ℕ)
    (δ D : ℕ → ℝ) (b c : ℕ → ℂ),
    let F := freeFilter inner
    let U := fun n => disk 0 (r n)
    let ρ := fun n => ‖b n‖ / D n
    let Bn := fun n => b n / (‖b n‖ : ℂ)
    let Cn := fun n => c n / (D n : ℂ)
    (∀ᵐ x ∂sphericalArea, ‖μ x‖ ≤ 1) → sphereCoefficientInvariant f.val μ →
    (∀ n, 0 < r n ∧ PlaneSphereUnivalentOn (U n) (Y n) ∧
      MapsTo (Y n) (U n) (criticalSet univ f.val)ᶜ ∧
      0 < k n ∧ k n < h n ∧ 0 < δ n ∧ δ n ≤ D n) →
    CoefficientTendstoLocallyL1 F U (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => 1) →
    ScalesComparable F (fun n => ‖b n‖) δ →
    ScalesComparable F (fun n => ‖c n‖) D →
    ScalesComparable F (fun n => |translationDet (b n) (c n)|) (fun n => δ n * D n) →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in F, ∀ z ∈ K,
      z ∈ U n ∧ z + b n / (D n : ℂ) ∈ U n ∧ z + Cn n ∈ U n ∧
      ratIterate f (h n) (Y n z) = Y n (z + b n / (D n : ℂ)) ∧
      ratIterate f (k n) (Y n z) = Y n (z + Cn n)) →
    ∃ (p q : MobiusTriple) (B C : ℂ) (short : Bool) (T : ℕ → StepCharts d),
      p.val.1 ∈ criticalSet univ f.val ∧ p.val.2.1 ∈ criticalSet univ f.val ∧
      q.val.1 = sphereInfty ∧ q.val.2.1 = sphereFinite 0 ∧
      ‖B‖ = 1 ∧ translationDet B C ≠ 0 ∧ TranslationDirectionsIndependent B C ∧
      Tendsto Bn F (𝓝 B) ∧ Tendsto Cn F (𝓝 C) ∧
      (if short then ScaleIsLittleO F δ D else ScalesComparable F δ D) ∧
      (∀ l, 1 ≤ l → FixedStepLimits F f μ p q r Y h k ρ Bn Cn B C short l (T l)) ∧
      let v := stepDirection short B C
      let η := fun i : ℕ × ℕ => stepScale short i.1 (ρ i.2)
      let joint := jointFilter (freeFilter outer) F
      v.im ≠ 0 ∧ Tendsto η joint (𝓝 0) ∧
      ∀ R ≥ (2 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in joint, 0 < η i ∧
        ∀ z ∈ Metric.closedBall 0 R,
          (T i.1).returnPoint p q Y (h i.2) i.2 z ≠ sphereInfty ∧
          (T i.1).returnPoint p q Y (k i.2) i.2 z ≠ sphereInfty ∧
          ‖((T i.1).returnMap p q Y (h i.2) i.2 z - z) / (η i : ℂ) - v‖ < ε ∧
          ‖(T i.1).returnMap p q Y (k i.2) i.2 z - (z + 1)‖ < ε

end YeChenII.RtJointStepsSpec
