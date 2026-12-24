import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtJointSteps

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.RtJointMinimumSpec

open DiskSpec CoefficientSpec DegreeDefsSpec RatdefsSpec LimitSpec
open RtTranslationsSpec RtLinearQCSpec MobiusSpec RtJointStepsSpec

/-- Every proper positive return is at least `1 - ε` away from the center
in the normalized affine coordinate, with a return to infinity allowed. -/
def EarlierReturnsSeparated {d : ℕ} (joint : Filter (ℕ × ℕ))
    (p q : MobiusTriple) (Y : ℕ → ℂ → S) (h : ℕ → ℕ)
    (T : ℕ → StepCharts d) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in joint, ∀ j : ℕ, 0 < j → j < h i.2 →
    (T i.1).returnPoint p q Y j i.2 0 = sphereInfty ∨
      1 - ε ≤ ‖(T i.1).returnMap p q Y j i.2 0‖

/-- The transverse step charts for the data of Lemma 9.3 can be chosen
with a joint lower bound on all earlier returns in the same charts. -/
def joint_earlier_return_bound_type : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (outer inner : FreeUltrafilter)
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
    Tendsto h F atTop → ScaleIsBigO F D (fun _ => 1) →
    CoefficientTendstoLocallyL1 F U (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => 1) →
    ScalesComparable F (fun n => ‖b n‖) δ →
    ScalesComparable F (fun n => ‖c n‖) D →
    ScalesComparable F (fun n => |translationDet (b n) (c n)|) (fun n => δ n * D n) →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in F, ∀ z ∈ K,
      z ∈ U n ∧ z + b n / (D n : ℂ) ∈ U n ∧ z + Cn n ∈ U n ∧
      ratIterate f (h n) (Y n z) = Y n (z + b n / (D n : ℂ)) ∧
      ratIterate f (k n) (Y n z) = Y n (z + Cn n)) →
    (∀ K : ℝ, ∀ᶠ n in F, ∀ (j : ℕ) (w : ℂ),
      0 < j → j < h n → ‖w‖ ≤ K * D n →
      0 ∈ U n → w / (D n : ℂ) ∈ U n →
      ratIterate f j (Y n 0) = Y n (w / (D n : ℂ)) →
      ∃ a m : ℤ, w = a • b n + m • c n ∧
        (j : ℤ) = a * (h n : ℤ) + m * (k n : ℤ)) →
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
      (∀ R ≥ (2 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in joint, 0 < η i ∧
        ∀ z ∈ Metric.closedBall 0 R,
          (T i.1).returnPoint p q Y (h i.2) i.2 z ≠ sphereInfty ∧
          (T i.1).returnPoint p q Y (k i.2) i.2 z ≠ sphereInfty ∧
          ‖((T i.1).returnMap p q Y (h i.2) i.2 z - z) / (η i : ℂ) - v‖ < ε ∧
          ‖(T i.1).returnMap p q Y (k i.2) i.2 z - (z + 1)‖ < ε) ∧
      EarlierReturnsSeparated joint p q Y h T

end YeChenII.RtJointMinimumSpec
