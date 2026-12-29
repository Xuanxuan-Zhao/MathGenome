import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution

/-! EQ01-D03-06, also used for EQ01-D03-08. The totalized resolvents
are used as inverses under the common growth and spectral hypotheses.
The comparison limits only use P, so they also apply before choosing J. -/
noncomputable section
open ExpandedFA ExpandedFA.Semigroups Filter Topology
open scoped NNReal

namespace FourVolumes.EQ01.SpaceComparison.Expected

abbrev RValue {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    (T : C0Semigroup 𝕜 X) (lam : ℝ) : X →L[𝕜] X :=
  Unbounded.OperatorDomainsSpec.resolventValue (algebraMap ℝ 𝕜 lam)
    (Evolution.Expected.GeneratorValue T)

abbrev RSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X],
    C0Semigroup 𝕜 X → ℝ → X →L[𝕜] X

abbrev RnValue {𝕜 : Type*} [RCLike 𝕜] 
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (U : ∀ n, C0Semigroup 𝕜 (Y n)) (lam : ℝ) : ∀ n, Y n →L[𝕜] Y n :=
  fun n => RValue (U n) lam

abbrev RnSignature := ∀ {𝕜 : Type*} [RCLike 𝕜] 
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)],
    (∀ n, C0Semigroup 𝕜 (Y n)) → ℝ → ∀ n, Y n →L[𝕜] Y n

abbrev BValue {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n))
    (P : ∀ n, X →L[𝕜] Y n) (lam : ℝ) : ∀ n, X →L[𝕜] Y n :=
  fun n => (RnValue U lam n).comp (P n) - (P n).comp (RValue T lam)

abbrev BSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)],
    C0Semigroup 𝕜 X → (∀ n, C0Semigroup 𝕜 (Y n)) →
    (∀ n, X →L[𝕜] Y n) → ℝ → ∀ n, X →L[𝕜] Y n

abbrev DValue {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n))
    (P : ∀ n, X →L[𝕜] Y n) : ∀ n, ℝ≥0 → X →L[𝕜] Y n :=
  fun n t => ((U n).operators t).comp (P n) - (P n).comp (T.operators t)

abbrev DSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)],
    C0Semigroup 𝕜 X → (∀ n, C0Semigroup 𝕜 (Y n)) →
    (∀ n, X →L[𝕜] Y n) → ∀ n, ℝ≥0 → X →L[𝕜] Y n

abbrev StrongResolventComparisonValue {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n))
    (P : ∀ n, X →L[𝕜] Y n) (lam : ℝ) : Prop :=
  ∀ x : X, Tendsto (fun n => ‖BValue T U P lam n x‖) atTop (𝓝 0)

abbrev StrongResolventComparisonSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)],
    C0Semigroup 𝕜 X → (∀ n, C0Semigroup 𝕜 (Y n)) →
    (∀ n, X →L[𝕜] Y n) → ℝ → Prop

abbrev StrongOrbitComparisonValue {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n))
    (P : ∀ n, X →L[𝕜] Y n) : Prop :=
  ∀ (x : X) (b : ℝ≥0), 0 < b →
    TendstoUniformlyOn (fun n t => ‖DValue T U P n t x‖) (fun _ => 0)
      atTop (Set.Icc 0 b)

abbrev StrongOrbitComparisonSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)],
    C0Semigroup 𝕜 X → (∀ n, C0Semigroup 𝕜 (Y n)) →
    (∀ n, X →L[𝕜] Y n) → Prop

abbrev ComparisonMapsValue {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (P : ∀ n, X →L[𝕜] Y n) (J : ∀ n, Y n →L[𝕜] X) : Prop :=
  (∃ C : ℝ, ∀ n, ‖P n‖ ≤ C ∧ ‖J n‖ ≤ C) ∧
  (∀ n, (P n).comp (J n) = ContinuousLinearMap.id 𝕜 (Y n)) ∧
  ∀ x : X, Tendsto (fun n => J n (P n x)) atTop (𝓝 x)

abbrev ComparisonMapsSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)],
    (∀ n, X →L[𝕜] Y n) → (∀ n, Y n →L[𝕜] X) → Prop

abbrev CommonBoundAtValue {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n)) (M ω lam : ℝ) : Prop :=
  ω < lam ∧ (∀ t, ‖T.operators t‖ ≤ M * Real.exp (ω * t)) ∧
  ∀ n t, ‖(U n).operators t‖ ≤ M * Real.exp (ω * t)

abbrev CommonBoundAtSignature := ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)],
    C0Semigroup 𝕜 X → (∀ n, C0Semigroup 𝕜 (Y n)) → ℝ → ℝ → ℝ → Prop

end FourVolumes.EQ01.SpaceComparison.Expected
