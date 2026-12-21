import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ParallelTransport

open Set Filter
open scoped ContDiff Manifold Topology

namespace Specs.GeoEleven.GeodesicNaturality

open _root_.GeoEleven
open AffineDefs GeodesicDefs LeviCivitaBasic RiemannianDefs

noncomputable section

/-- Naturality of cov on related germs of smooth fields. -/
def localConnectionType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ {f : M → N} {U : Set M}, IsOpen U → IsLocalRiemannianIsometryOnValue g h f U →
    ∀ {x : M}, x ∈ U →
      ∀ (X Y : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E))
        (X' Y' : SmoothVectorFieldValue (M := N) 𝓘(ℝ, F)),
        (∀ᶠ y in 𝓝 x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y (X y) = X' (f y)) →
        (∀ᶠ y in 𝓝 x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y (Y y) = Y' (f y)) →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (C.cov X Y x) = D.cov X' Y' (f x)

/-- Naturality of curvature on related germs of smooth fields. -/
def localCurvatureType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ {f : M → N} {U : Set M}, IsOpen U → IsLocalRiemannianIsometryOnValue g h f U →
    ∀ {x : M}, x ∈ U →
      ∀ (X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E))
        (X' Y' Z' : SmoothVectorFieldValue (M := N) 𝓘(ℝ, F)),
        (∀ᶠ y in 𝓝 x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y (X y) = X' (f y)) →
        (∀ᶠ y in 𝓝 x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y (Y y) = Y' (f y)) →
        (∀ᶠ y in 𝓝 x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y (Z y) = Z' (f y)) →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (affineCurvatureValue C X Y Z x) = affineCurvatureValue D X' Y' Z' (f x)

/-- A smooth isometry intertwines the Levi-Civita connections. -/
def connectionType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N),
      pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) φ h.inner = g.inner →
      PreservesAffineConnectionValue φ C D

/-- A smooth isometry intertwines the curvature operators. -/
def curvatureType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N),
      pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) φ h.inner = g.inner →
      ∀ X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E),
        pushforwardFieldValue φ (affineCurvatureValue C X Y Z) =
          affineCurvatureValue D (pushforwardFieldValue φ X)
            (pushforwardFieldValue φ Y) (pushforwardFieldValue φ Z)

/-- The differential of a local isometry commutes with covariant differentiation along curves, including within derivatives at endpoints. -/
def localCurveDerivativeType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ {f : M → N} {U : Set M}, IsOpen U → IsLocalRiemannianIsometryOnValue g h f U →
    ∀ {γ : ℝ → M} {s : Set ℝ}, MapsTo γ s U →
      ∀ {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)},
      ∀ {t : ℝ}, t ∈ s → ∀ {w : TangentSpace 𝓘(ℝ, E) (γ t)},
        HasCovariantDerivativeWithinAtValue C γ V s t w →
        HasCovariantDerivativeWithinAtValue D (fun r => f (γ r)) (fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ r) (V r)) s t
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t) w)

/-- Local isometries carry geodesics that stay in their domain to geodesics. -/
def localGeodesicType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ {f : M → N} {U : Set M}, IsOpen U → IsLocalRiemannianIsometryOnValue g h f U →
    ∀ {γ : ℝ → M} {s : Set ℝ}, MapsTo γ s U →
      ∀ {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)},
      IsGeodesicOnValue C γ V s →
        IsGeodesicOnValue D (fun r => f (γ r)) (fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ r) (V r)) s

/-- The time-one endpoint of a geodesic staying in the open domain commutes with the local isometry. -/
def localExponentialType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ {f : M → N} {U : Set M}, IsOpen U → IsLocalRiemannianIsometryOnValue g h f U →
    ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (q : M),
      (∃ (s : Set ℝ) (γ : ℝ → M) (V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)),
        IsOpen s ∧ OrdConnected s ∧ 0 ∈ s ∧ 1 ∈ s ∧ MapsTo γ s U ∧
        IsGeodesicOnValue C γ V s ∧ HasGeodesicInitialDataValue γ V p v ∧ γ 1 = q) →
      GeodesicExponentialAtValue D (f p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p v) (f q)

/-- A global isometry identifies the time-one graphs and therefore their natural domains. -/
def exponentialGraphType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N),
      pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) φ h.inner = g.inner →
      ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (q : M),
        GeodesicExponentialAtValue C p v q ↔
        GeodesicExponentialAtValue D (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ p v) (φ q)

/-- An isometry commutes with the time-one exponential on its natural domain. -/
def exponentialType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N),
      pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) φ h.inner = g.inner →
      ∀ (p : M) (v : geodesicExpDomainValue C p),
        ∃ hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ p v.val ∈ geodesicExpDomainValue D (φ p),
          geodesicExpValue D (φ p) ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ p v.val, hv⟩ =
            φ (geodesicExpValue C p v)

/-- The differential intertwines parallel transport along a smooth curve in the open domain. -/
def localParallelType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ {f : M → N} {U : Set M}, IsOpen U → IsLocalRiemannianIsometryOnValue g h f U →
    ∀ {γ : ℝ → M} {s : Set ℝ}, IsOpen s → OrdConnected s →
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ s → MapsTo γ s U →
      ∀ (a b : s) (v : TangentSpace 𝓘(ℝ, E) (γ a)),
        ParallelTransport.transportValue D (fun r => f (γ r)) s a b (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ a) v) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ b) (ParallelTransport.transportValue C γ s a b v)

/-- A smooth isometry carries affinely parametrized geodesics to geodesics. -/
def geodesicType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N),
      pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) φ h.inner = g.inner →
    ∀ {γ : ℝ → M} {s : Set ℝ},
      ∀ {V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t)},
      IsGeodesicOnValue C γ V s →
        IsGeodesicOnValue D (fun r => φ (γ r)) (fun r => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (γ r) (V r)) s

/-- Parallel transport along smooth curves is natural under a global isometry. -/
def parallelType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N),
      pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) φ h.inner = g.inner →
    ∀ {γ : ℝ → M} {s : Set ℝ}, IsOpen s → OrdConnected s →
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ s →
      ∀ (a b : s) (v : TangentSpace 𝓘(ℝ, E) (γ a)),
        ParallelTransport.transportValue D (fun r => φ (γ r)) s a b (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (γ a) v) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (γ b) (ParallelTransport.transportValue C γ s a b v)

/-- A global isometry identifies the natural domains of the two time-one exponentials. -/
def exponentialDomainType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ (φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N),
      pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) φ h.inner = g.inner →
      ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
        v ∈ geodesicExpDomainValue C p ↔
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ p v ∈ geodesicExpDomainValue D (φ p)

/-- A local isometry transports piecewise C¹ curves with their original partition and intertwines their parallel transport. -/
def localPiecewiseParallelType : Prop :=
  ∀ {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : RiemannianMetricData (M := N) 𝓘(ℝ, F)}
    {C : AffineConnectionValue (M := M) 𝓘(ℝ, E)}
    {D : AffineConnectionValue (M := N) 𝓘(ℝ, F)},
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ {f : M → N} {U : Set M}, IsOpen U → IsLocalRiemannianIsometryOnValue g h f U →
    ∀ {n m : ℕ}
      {a : E ≃L[ℝ] SmoothManifolds.ModelData.Euclidean n}
      {b : F ≃L[ℝ] SmoothManifolds.ModelData.Euclidean m}
      {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}
      {T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N},
      GenomeAtlas.Matches a S → GenomeAtlas.Matches b T →
      ∀ {l r : ℝ} (c : P202.CurveData.PiecewiseC1Curve S l r), MapsTo c (Icc l r) U →
      ∃ (hc : ContinuousOn (f ∘ c) (Icc l r))
        (hr : ∀ i : Fin c.pieces, P202.CurveData.CoordinateC1On T (f ∘ c)
            (Icc (c.node i.castSucc) (c.node i.succ))),
        let c' : P202.CurveData.PiecewiseC1Curve T l r :=
          ⟨c.ordered, f ∘ c, hc, c.pieces, c.node, c.monotone_node, c.first_node, c.last_node, hr⟩
        ∀ (s t : Icc l r) (v : TangentSpace 𝓘(ℝ, E) (c s)),
          ParallelTransport.piecewiseTransportValue D c' s t (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (c s) v) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (c t) (ParallelTransport.piecewiseTransportValue C c s t v)

end

end Specs.GeoEleven.GeodesicNaturality
