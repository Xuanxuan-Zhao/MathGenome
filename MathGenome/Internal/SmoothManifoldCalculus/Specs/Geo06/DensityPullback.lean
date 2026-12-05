import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityLine
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDifferential
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularDomains

/-! The pullback part of GEO-06 D03.02, for ordinary manifolds with or without boundary. -/
namespace Specs.Geo06.DensityPullback

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.MetricVolumeData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.DensityIntegrationData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.RegularDomainData
open Module Set Filter
open scoped Topology

universe u
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

/-- Pullback of the actual absolute dual of the top exterior power, using the
germ differential of the smooth map. -/
def pullbackType :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N), IsSmoothMap S T f → DensityField T → DensityField S

def pullbackValue : pullbackType.{u} :=
  fun S T f hf ρ p =>
    fiberPullback (TangentDifferential.differentialValue S T f hf p) (ρ (f p))

/-- Evaluation on the image of any ordered list, with zero at dependent images. -/
def pullback_evaluationType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f) (ρ : DensityField T) (p : M) (v : Fin n → TangentSpace S p),
    let w := TangentDifferential.differentialValue S T f hf p ∘ v
    tupleEvaluation (pullbackValue S T f hf ρ p) v =
      tupleEvaluation (ρ (f p)) w ∧
    (¬ LinearIndependent ℝ w → tupleEvaluation (pullbackValue S T f hf ρ p) v = 0)

/-- The rule on ordered bases determines a single field independently of coordinates. -/
def pullback_uniqueType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f) (ρ : DensityField T) (σ : DensityField S),
    (∀ (p : M) (v : Basis (Fin n) ℝ (TangentSpace S p)),
      tupleEvaluation (σ p) v =
        tupleEvaluation (ρ (f p)) (TangentDifferential.differentialValue S T f hf p ∘ v)) →
    σ = pullbackValue S T f hf ρ

/-- In any source and target atlas charts, the coefficient uses the full
coordinate derivative, also at ordinary boundary points and at rank drops. -/
def pullback_chart_coefficientType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f) (ρ : DensityField T)
    (K : FiberCoordinates S) (J : FiberCoordinates T)
    (c : ModelChart n a M) (d : ModelChart n b N)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (p : M) (hp : p ∈ c.source) (hq : f p ∈ d.source),
    densityCoefficient K c hc ⟨p, hp⟩ (pullbackValue S T f hf ρ p) =
      densityCoefficient J d hd ⟨f p, hq⟩ (ρ (f p)) *
        |(Matrix.of (fun i j : Fin n => chartDerivative c d f p (Pi.single j 1) i)).det|

/-- The same coefficient rule in compatible charts with possibly different models.
The coordinate frames come from the chart germs and the matrix uses any local
ambient smooth extension of the coordinate map. -/
def pullback_compatible_chart_coefficientType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f) (ρ : DensityField T)
    {a' b' : ModelKind} (p : M) (c : ModelChart n a' M) (d : ModelChart n b' N),
    TangentDerivations.CompatibleChartAt S p c →
    TangentDerivations.CompatibleChartAt T (f p) d →
    ChartContDiffAt (⊤ : ℕ∞) c d f p ∧
    ∃ (xs : Fin n → SmoothGerm S p) (ys : Fin n → SmoothGerm T (f p))
      (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
      (J : TangentSpace T (f p) ≃ₗ[ℝ] Euclidean n),
      (∀ i, (xs i).val = Germ.ofFun (fun q => (c q).val i)) ∧
      (∀ i, (ys i).val = Germ.ofFun (fun q => (d q).val i)) ∧
      (∀ v i, E v i = v.val (xs i)) ∧
      (∀ w i, J w i = w.val (ys i)) ∧
      ∀ (U : Set (Euclidean n)) (H : Euclidean n → Euclidean n),
        IsOpen U → (c p).val ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) H U →
        (fun q => H (c q).val) =ᶠ[𝓝 p] (fun q => (d (f q)).val) →
        tupleEvaluation (pullbackValue S T f hf ρ p)
          ((Pi.basisFun ℝ (Fin n)).map E.symm) =
          tupleEvaluation (ρ (f p)) ((Pi.basisFun ℝ (Fin n)).map J.symm) *
            |(Matrix.of (fun i j : Fin n => fderiv ℝ H (c p).val (Pi.single j 1) i)).det|

def pullback_continuousType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f) (ρ : DensityField T),
  IsContinuousDensity ρ → IsContinuousDensity (pullbackValue S T f hf ρ)

def pullback_smoothType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (ρ : DensityField T)
    (h : _root_.SmoothManifolds.TensorData.IsLocalDiffeomorphism S T f),
    IsSmoothDensity ρ → IsSmoothDensity (pullbackValue S T f h.1 ρ)

def pullback_supportType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f) (ρ : DensityField T),
  sectionSupport (pullbackValue S T f hf ρ) ⊆ f ⁻¹' sectionSupport ρ

def pullback_compact_supportType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f) (ρ : DensityField T),
  _root_.SmoothManifolds.MapClassData.IsProper f → IsCompact (sectionSupport ρ) →
    IsCompact (sectionSupport (pullbackValue S T f hf ρ))

/-- On the ordinary real line the pullback by squaring of the density with
constant coefficient one is continuous and has coefficient `2 * |x|`,
which is not differentiable at zero. -/
def square_counterexampleType : Prop :=
  ∃ (R : SmoothManifold 1 .euclidean ℝ) (hc : realChart ∈ R.smoothStructure.val)
    (K : FiberCoordinates R) (h : IsSmoothMap R R (fun x : ℝ => x ^ 2))
    (ρ : DensityField R),
    let σ := pullbackValue R R (fun x : ℝ => x ^ 2) h ρ
    let coefficient := fun (η : DensityField R) (x : ℝ) =>
      densityCoefficient K realChart hc ⟨x, mem_univ x⟩ (η x)
    IsSmoothDensity ρ ∧ (∀ x, coefficient ρ x = 1) ∧ IsContinuousDensity σ ∧
    (∀ x, coefficient σ x = 2 * |x|) ∧
    (¬ DifferentiableAt ℝ (coefficient σ) 0) ∧ ¬ IsSmoothDensity σ

end

end Specs.Geo06.DensityPullback
