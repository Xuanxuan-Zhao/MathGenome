import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ManifoldData

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19

/- The base Z is a coordinate vector space, including product coordinates.
All local half-densities are written as coefficients of |dz|^(1/2).
Pairing with another such coefficient uses coordinate Lebesgue measure. -/

def PhaseCone : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → Prop :=
  fun Ω => IsOpen Ω ∧ ∀ q ∈ Ω, q.2 ≠ 0 ∧
    ∀ r : ℝ, 0 < r → (q.1, r • q.2) ∈ Ω

def Expected.PhaseConeType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → Prop

def IsPhase : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → Prop :=
  fun Ω φ => PhaseCone Ω ∧ ContDiffOn ℝ ∞ φ Ω ∧
    ∀ q ∈ Ω, ∀ r : ℝ, 0 < r → φ (q.1, r • q.2) = r * φ q

def Expected.IsPhaseType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → Prop

def phasePartial : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → (Z × E N → ℝ) → Fin N → Z × E N → ℝ :=
  fun φ j q => fderiv ℝ φ q (0, EuclideanSpace.single j 1)

def Expected.phasePartialType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → (Z × E N → ℝ) → Fin N → Z × E N → ℝ

def criticalSet : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → Set (Z × E N) :=
  fun Ω φ => {q ∈ Ω | ∀ j, phasePartial φ j q = 0}

def Expected.criticalSetType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → Set (Z × E N)

def phaseLift : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → (Z × E N → ℝ) → Z × E N → Z × (Z →L[ℝ] ℝ) :=
  fun φ q => (q.1, fderiv ℝ (fun z => φ (z, q.2)) q.1)

def Expected.phaseLiftType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → (Z × E N → ℝ) → Z × E N → Z × (Z →L[ℝ] ℝ)

def NondegeneratePhase : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → Prop :=
  fun Ω φ => IsPhase Ω φ ∧ ∀ q ∈ criticalSet Ω φ,
    LinearIndependent ℝ (fun j => fderiv ℝ (phasePartial φ j) q) ∧
    (phaseLift φ q).2 ≠ 0

def Expected.NondegeneratePhaseType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℝ) → Prop

def twistedRelation : {n m N : ℕ} → Set ((E n × E m) × E N) → ((E n × E m) × E N → ℝ) → Set ((E n × (E n →L[ℝ] ℝ)) × (E m × (E m →L[ℝ] ℝ))) :=
  fun Ω φ => (fun q =>
    ((q.1.1, fderiv ℝ (fun x => φ ((x, q.1.2), q.2)) q.1.1),
     (q.1.2, -fderiv ℝ (fun y => φ ((q.1.1, y), q.2)) q.1.2))) '' criticalSet Ω φ

def Expected.twistedRelationType := {n m N : ℕ} → Set ((E n × E m) × E N) → ((E n × E m) × E N → ℝ) → Set ((E n × (E n →L[ℝ] ℝ)) × (E m × (E m →L[ℝ] ℝ)))

def phaseBounds : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → ℝ → (Z × E N → ℂ) → Prop :=
  fun {Z} _ _ {N} S m a => ∀ (v : List Z) (w : List (E N)), ∃ C : ℝ, 0 ≤ C ∧
    ∀ q ∈ S, ‖partials (v.map (fun x => (x, 0)) ++ w.map (fun t => (0, t))) a q‖ ≤
      C * rho q.2 ^ (m - w.length)

def Expected.phaseBoundsType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → ℝ → (Z × E N → ℂ) → Prop

def phaseSymbol : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set Z → ℝ → (Z × E N → ℂ) → Prop :=
  fun U m a => ContDiffOn ℝ ∞ a (U ×ˢ Set.univ) ∧
    ∀ K ⊆ U, IsCompact K → phaseBounds (K ×ˢ Set.univ) m a

def Expected.phaseSymbolType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set Z → ℝ → (Z × E N → ℂ) → Prop

def classicalPhaseAmplitude : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set Z → ℝ → (Z × E N → ℂ) → Prop :=
  fun {Z} _ _ {N} U m a => phaseSymbol U m a ∧
    ∃ (χ : E N → ℂ) (b : ℕ → Z × E N → ℂ), SymbolCutoff χ ∧
      (∀ j, ContDiffOn ℝ ∞ (b j) (U ×ˢ {t | t ≠ 0}) ∧
        ∀ x ∈ U, ∀ t : E N, t ≠ 0 → ∀ r : ℝ, 0 < r →
          b j (x, r • t) = (r ^ (m - j) : ℝ) • b j (x,t)) ∧
      ∀ k : ℕ, 0 < k → phaseSymbol U (m - k)
        (fun q => a q - ∑ j ∈ Finset.range k, χ q.2 * b j q)

def Expected.classicalPhaseAmplitudeType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set Z → ℝ → (Z × E N → ℂ) → Prop

def phaseEssentialSupport : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → (Z × E N → ℂ) → Set (Z × E N) :=
  fun a => {q | q.2 ≠ 0 ∧ ¬ ∃ V, PhaseCone V ∧ q ∈ V ∧
    ∀ m : ℝ, phaseBounds (V ∩ {p | 1 ≤ ‖p.2‖}) m a}

def Expected.phaseEssentialSupportType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → (Z × E N → ℂ) → Set (Z × E N)

def angularLocalization : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℂ) → Prop :=
  fun Ω a => ∃ K, IsCompact K ∧ K ⊆ Ω ∧
    ∀ q ∈ tsupport a, q.2 ≠ 0 → (q.1, ‖q.2‖⁻¹ • q.2) ∈ K

def Expected.angularLocalizationType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → Set (Z × E N) → (Z × E N → ℂ) → Prop

def phaseOrder : ℕ → ℕ → ℝ → ℝ :=
  fun d N m => m + (d : ℝ) / 4 - (N : ℝ) / 2

def Expected.phaseOrderType := ℕ → ℕ → ℝ → ℝ

def phaseFactor : ℕ → ℕ → ℂ :=
  fun d N => ((2 * Real.pi : ℝ) ^ (-(N : ℝ) / 2 - (d : ℝ) / 4) : ℝ)

def Expected.phaseFactorType := ℕ → ℕ → ℂ

def phaseCutoffKernel : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → [FiniteDimensional ℝ Z] → (Z × E N → ℝ) → (Z × E N → ℂ) → (E N → ℂ) → ℝ → Z → ℂ :=
  fun {Z} _ _ {N} _ φ a χ ε x =>
    phaseFactor (Module.finrank ℝ Z) N *
      ∫ t, Complex.exp (Complex.I * (φ (x,t) : ℂ)) * (a (x,t) * χ (ε • t))
        ∂euclideanVolume N

def Expected.phaseCutoffKernelType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → [FiniteDimensional ℝ Z] → (Z × E N → ℝ) → (Z × E N → ℂ) → (E N → ℂ) → ℝ → Z → ℂ

def phaseRepresentation : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → [FiniteDimensional ℝ Z] → [MeasureSpace Z] → (U : Opens Z) → Set (Z × E N) → (Z × E N → ℝ) → ℝ → (Z × E N → ℂ) → (TestFunction U ℂ ⊤ →L[ℂ] ℂ) → Prop :=
  fun {Z} _ _ {N} _ _ U Ω φ m a K =>
    Ω ⊆ (U : Set Z) ×ˢ Set.univ ∧ NondegeneratePhase Ω φ ∧ angularLocalization Ω a ∧
    classicalPhaseAmplitude U (phaseOrder (Module.finrank ℝ Z) N m) a ∧
    ∀ χ, FrequencyCutoff χ → ∀ v : TestFunction U ℂ ⊤,
      Tendsto (fun ε => ∫ x, phaseCutoffKernel (if N = 0 then fun _ => 0 else φ) a χ ε x * v x)
        (𝓝[>] 0) (𝓝 (K v))

def Expected.phaseRepresentationType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → [FiniteDimensional ℝ Z] → [MeasureSpace Z] → (U : Opens Z) → Set (Z × E N) → (Z × E N → ℝ) → ℝ → (Z × E N → ℂ) → (TestFunction U ℂ ⊤ →L[ℂ] ℂ) → Prop

def phaseAction : {n m : ℕ} → {U : Opens (E n)} → {V : Opens (E m)} → (RectangleTest U V →L[ℂ] ℂ) → TestSpace V → TestSpace U → ℂ :=
  fun K u v => K (productTest v u)

def Expected.phaseActionType := {n m : ℕ} → {U : Opens (E n)} → {V : Opens (E m)} → (RectangleTest U V →L[ℂ] ℂ) → TestSpace V → TestSpace U → ℂ

def phaseKernel : {d N : ℕ} → (U : Opens (E d)) → Set (E d × E N) → (E d × E N → ℝ) → ℝ → (E d × E N → ℂ) → DistributionSpace U → Prop :=
  fun U => phaseRepresentation U

def Expected.phaseKernelType := {d N : ℕ} → (U : Opens (E d)) → Set (E d × E N) → (E d × E N → ℝ) → ℝ → (E d × E N → ℂ) → DistributionSpace U → Prop

def productPhaseKernel : {n m N : ℕ} → (U : Opens (E n)) → (V : Opens (E m)) → Set ((E n × E m) × E N) → ((E n × E m) × E N → ℝ) → ℝ → ((E n × E m) × E N → ℂ) → (RectangleTest U V →L[ℂ] ℂ) → Prop :=
  fun U V => phaseRepresentation (rectangle U V)

def Expected.productPhaseKernelType := {n m N : ℕ} → (U : Opens (E n)) → (V : Opens (E m)) → Set ((E n × E m) × E N) → ((E n × E m) × E N → ℝ) → ℝ → ((E n × E m) × E N → ℂ) → (RectangleTest U V →L[ℂ] ℂ) → Prop

def diagonalPhase : {n : ℕ} → (E n × E n) × E n → ℝ :=
  fun q => dot (q.1.1 - q.1.2) q.2

def Expected.diagonalPhaseType := {n : ℕ} → (E n × E n) × E n → ℝ

def boundedPhaseChange : {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → [FiniteDimensional ℝ Z] → (Z × E N → ℝ) → (Z × E N → ℂ) → (E N → ℂ) → (E N → ℂ) → Z → ℂ :=
  fun {Z} _ _ {N} _ φ a σ τ x =>
    phaseFactor (Module.finrank ℝ Z) N *
      ∫ t, Complex.exp (Complex.I * (φ (x,t) : ℂ)) * (a (x,t) * (σ t - τ t))
        ∂euclideanVolume N

def Expected.boundedPhaseChangeType := {Z : Type} → [NormedAddCommGroup Z] → [NormedSpace ℝ Z] → {N : ℕ} → [FiniteDimensional ℝ Z] → (Z × E N → ℝ) → (Z × E N → ℂ) → (E N → ℂ) → (E N → ℂ) → Z → ℂ

def Expected.diagonal_normalization : Prop :=
  ∀ (n : ℕ) (m : ℝ), phaseOrder (n+n) n m = m ∧
    phaseFactor (n+n) n = ((2 * (Real.pi : ℂ)) ^ n)⁻¹ ∧
    ∀ (p : E n × E n × E n → ℂ) χ ε,
      phaseCutoffKernel diagonalPhase (fun q => p (q.1.1,q.1.2,q.2)) χ ε =
        cutoffKernel p χ ε

def Expected.bounded_change_smooth : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {N : ℕ} {U : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
    {a : Z × E N → ℂ} {σ τ : E N → ℂ},
    IsPhase Ω φ → angularLocalization Ω a → ContDiffOn ℝ ∞ a ((U : Set Z) ×ˢ Set.univ) →
    SymbolCutoff σ → SymbolCutoff τ → ContDiffOn ℝ ∞ (boundedPhaseChange φ a σ τ) U

def Expected.first_cutoff_smooth : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {N : ℕ} {U : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
    {a : Z × E N → ℂ} {τ : E N → ℂ},
    IsPhase Ω φ → angularLocalization Ω a → ContDiffOn ℝ ∞ a ((U : Set Z) ×ˢ Set.univ) →
    SymbolCutoff τ → (N ≠ 0 ∨ ∀ x, φ (x,0) = 0) →
    ContDiffOn ℝ ∞ (boundedPhaseChange φ a (fun _ => 1) τ) U

end JointExpansions.AN19
