import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLagChange

noncomputable section

open Filter Metric Set
open scoped Topology

namespace YeChenII.GenCompactSpec

open DiskSpec RatdefsSpec LagSpec RtLagChangeSpec LimitSpec

/-- Compact-local bounds for the normalized displacement of the designated return. -/
def propagatesDisplacementBounds {d : ℕ} (f : Rat d) (U : ℕ → Set ℂ)
    (Y : ℕ → ℂ → S) (p : ℕ → ℕ) : Prop :=
  ∀ θ : ℕ → ℝ, (∀ n, 0 < θ n) → Tendsto θ atTop (𝓝 0) →
    (∃ a : ℂ, ∃ r > 0, LagReturnBounded atTop f U Y p (ball a r) θ) →
    LagReturnBounded atTop f U Y p univ θ

/-- The maximum displacement is eventually attained and positive. The same
scale normalizes the designated return on all plane compacta. -/
def normalizedDisplacementLimit {d : ℕ} (f : Rat d) (U : ℕ → Set ℂ)
    (Y : ℕ → ℂ → S) (p : ℕ → ℕ) : Prop :=
  ∀ (a : ℂ) (r : ℝ), 0 < r →
    ∃ (m : ℕ → ℂ → ℂ) (θ : ℕ → ℝ) (φ : ℕ → ℕ) (V : ℂ → ℂ),
      (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop,
        ∀ z ∈ K, z ∈ U n ∧ m n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (m n z)) ∧
      (∀ n, 0 < θ n) ∧ Tendsto θ atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, IsGreatest ((fun z => ‖m n z - z‖) '' closedBall a r) (θ n)) ∧
      StrictMono φ ∧ HolomorphicOn univ V ∧ V ≠ 0 ∧
      TendstoLocallyUniformlyOn atTop dist (fun n => U (φ n))
        (fun n z => (m (φ n) z - z) / (θ (φ n) : ℂ)) univ V

/-- Lemma 10.2 in the affine convention of Section 10. -/
def genCompactAffine_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (y s : ℕ → ℂ) (p : ℕ → ℕ),
    AffineLagHypotheses f s p →
    let X := fun n z => sphereFinite (y n + s n * z)
    NearDiagonalSeparation atTop f (fun _ => univ) X p →
    LagReturnIdentity atTop f (fun _ => univ) X p univ →
    propagatesDisplacementBounds f (fun _ => univ) X p ∧
      normalizedDisplacementLimit f (fun _ => univ) X p

/-- Lemma 10.2 after a transition to affine coordinates converging to the
identity with its complex derivatives. Both endpoints of each join belong
to the actual chart domain. -/
def genCompactTransition_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (y s : ℕ → ℂ) (p : ℕ → ℕ),
    AffineLagHypotheses f s p →
    ∀ (U : ℕ → Set ℂ) (C : ℕ → ℂ → ℂ), LagTransitionToId atTop U C →
    let Y := fun n z => sphereFinite (y n + s n * C n z)
    NearDiagonalSeparation atTop f U Y p →
    LagReturnIdentity atTop f U Y p univ →
    propagatesDisplacementBounds f U Y p ∧ normalizedDisplacementLimit f U Y p

/-- Lemma 10.2 for univalent charts on expanding disks, in the coordinate
where the omitted critical point is infinity. -/
def genCompactUnivalent_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (p : ℕ → ℕ),
    2 ≤ d → sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val → (∀ n, 1 ≤ p n) →
    ∀ (R : ℕ → ℝ) (Z : ℕ → ℂ → ℂ), Tendsto R atTop atTop →
    (∀ᶠ n in atTop, UnivalentOn (ball 0 (R n)) (Z n)) →
    let U := fun n => ball (0 : ℂ) (R n)
    let Y := fun n z => sphereFinite (Z n z)
    NearDiagonalSeparation atTop f U Y p →
    LagReturnIdentity atTop f U Y p univ →
    propagatesDisplacementBounds f U Y p ∧ normalizedDisplacementLimit f U Y p

/-- Compact-local bounds for the normalized displacement of the designated return. -/
def propagatesDisplacementBoundsAlong (l : Filter ℕ) {d : ℕ} (f : Rat d) (U : ℕ → Set ℂ)
    (Y : ℕ → ℂ → S) (p : ℕ → ℕ) : Prop :=
  ∀ θ : ℕ → ℝ, (∀ n, 0 < θ n) → Tendsto θ l (𝓝 0) →
    (∃ a : ℂ, ∃ r > 0, LagReturnBounded l f U Y p (ball a r) θ) →
    LagReturnBounded l f U Y p univ θ

/-- The maximum displacement is eventually attained and positive. The normalized
displacements converge on plane compacta in the original filter. -/
def normalizedDisplacementLimitAlong (l : Filter ℕ) {d : ℕ} (f : Rat d) (U : ℕ → Set ℂ)
    (Y : ℕ → ℂ → S) (p : ℕ → ℕ) : Prop :=
  ∀ (a : ℂ) (r : ℝ), 0 < r →
    ∃ (m : ℕ → ℂ → ℂ) (θ : ℕ → ℝ) (V : ℂ → ℂ),
      (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l,
        ∀ z ∈ K, z ∈ U n ∧ m n z ∈ U n ∧ ratIterate f (p n) (Y n z) = Y n (m n z)) ∧
      (∀ n, 0 < θ n) ∧ Tendsto θ l (𝓝 0) ∧
      (∀ᶠ n in l, IsGreatest ((fun z => ‖m n z - z‖) '' closedBall a r) (θ n)) ∧
      HolomorphicOn univ V ∧ V ≠ 0 ∧
      TendstoLocallyUniformlyOn l dist U
        (fun n z => (m n z - z) / (θ n : ℂ)) univ V

/-- Lemma 10.2 in the affine convention of Section 10. -/
def genCompactAffineAlong_type : Prop :=
  ∀ u : FreeUltrafilter, let l := freeFilter u;
  ∀ {d : ℕ} (f : Rat d) (y s : ℕ → ℂ) (p : ℕ → ℕ),
    AffineLagHypotheses f s p →
    let X := fun n z => sphereFinite (y n + s n * z)
    NearDiagonalSeparation l f (fun _ => univ) X p →
    LagReturnIdentity l f (fun _ => univ) X p univ →
    propagatesDisplacementBoundsAlong l f (fun _ => univ) X p ∧
      normalizedDisplacementLimitAlong l f (fun _ => univ) X p

/-- Lemma 10.2 after a transition to affine coordinates converging to the
identity with its complex derivatives. Both endpoints of each join belong
to the actual chart domain. -/
def genCompactTransitionAlong_type : Prop :=
  ∀ u : FreeUltrafilter, let l := freeFilter u;
  ∀ {d : ℕ} (f : Rat d) (y s : ℕ → ℂ) (p : ℕ → ℕ),
    AffineLagHypotheses f s p →
    ∀ (U : ℕ → Set ℂ) (C : ℕ → ℂ → ℂ), LagTransitionToId l U C →
    let Y := fun n z => sphereFinite (y n + s n * C n z)
    NearDiagonalSeparation l f U Y p →
    LagReturnIdentity l f U Y p univ →
    propagatesDisplacementBoundsAlong l f U Y p ∧ normalizedDisplacementLimitAlong l f U Y p

/-- Lemma 10.2 for univalent charts on expanding disks, in the coordinate
where the omitted critical point is infinity. -/
def genCompactUnivalentAlong_type : Prop :=
  ∀ u : FreeUltrafilter, let l := freeFilter u;
  ∀ {d : ℕ} (f : Rat d) (p : ℕ → ℕ),
    2 ≤ d → sphereInfty ∈ DegreeDefsSpec.criticalSet univ f.val → (∀ n, 1 ≤ p n) →
    ∀ (R : ℕ → ℝ) (Z : ℕ → ℂ → ℂ), Tendsto R l atTop →
    (∀ᶠ n in l, UnivalentOn (ball 0 (R n)) (Z n)) →
    let U := fun n => ball (0 : ℂ) (R n)
    let Y := fun n z => sphereFinite (Z n z)
    NearDiagonalSeparation l f U Y p →
    LagReturnIdentity l f U Y p univ →
    propagatesDisplacementBoundsAlong l f U Y p ∧ normalizedDisplacementLimitAlong l f U Y p

end YeChenII.GenCompactSpec
