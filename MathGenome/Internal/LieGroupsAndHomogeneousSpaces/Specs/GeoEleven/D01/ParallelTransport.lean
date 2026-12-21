import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GenomeCurveDerivative
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0104

open Set
open scoped ContDiff Manifold
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.CurveData P202.ConnectionData P202.ParallelData

namespace Specs.GeoEleven.ParallelTransport

open AffineDefs GeodesicDefs LeviCivitaBasic GenomeMetrics
open _root_.GeoEleven _root_.GeoEleven.GenomeAtlas _root_.GeoEleven.GenomeTangent

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E]

local notation "I" => 𝓘(ℝ, E)
local notation "Conn" => AffineConnectionValue (M := M) I
set_option quotPrecheck false in
local notation "FieldAlong" γ => (∀ t : ℝ, TangentSpace I (γ t))

variable {n : ℕ} {S : SmoothManifold n .euclidean M} {a b : ℝ}

/-- Each positive-length piece has its own covariant within derivative. -/
def PiecewiseParallel (C : Conn) (c : PiecewiseC1Curve S a b) (V : FieldAlong c) : Prop :=
  ∀ i : Fin c.pieces, c.node i.castSucc < c.node i.succ →
    ParallelAlongOnValue C c V (Icc (c.node i.castSucc) (c.node i.succ))

/-- Evaluation of the intrinsic parallel IVP, with arbitrary representatives off the domain. -/
def transportValue (C : Conn) (γ : ℝ → M) (J : Set ℝ) (s t : J) :
    TangentSpace I (γ s) → TangentSpace I (γ t) := fun v =>
  open Classical in
  if h : ∃ V : FieldAlong γ, ParallelAlongOnValue C γ V J ∧ V s = v then
    Classical.choose h t
  else 0

def piecewiseTransportValue (C : Conn) (c : PiecewiseC1Curve S a b) (s t : Icc a b) :
    TangentSpace I (c s) → TangentSpace I (c t) := fun v =>
  open Classical in
  if h : ∃ V : FieldAlong c, PiecewiseParallel C c V ∧ V s = v then
    Classical.choose h t
  else 0

/-- A single closed piece of the original parameterization. -/
abbrev segment (c : PiecewiseC1Curve S a b) (i : Fin c.pieces) :
    PiecewiseC1Curve S (c.node i.castSucc) (c.node i.succ) where
  ordered := c.monotone_node (Fin.castSucc_le_succ i)
  toFun := c
  continuousOn := c.continuousOn.mono (Icc_subset_Icc
    (by simpa only [c.first_node] using c.monotone_node (Fin.zero_le i.castSucc))
    (by simpa only [c.last_node] using c.monotone_node (Fin.le_last i.succ)))
  pieces := 1
  node j := if j = 0 then c.node i.castSucc else c.node i.succ
  monotone_node := by
    have hi := c.monotone_node (Fin.castSucc_le_succ i)
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all
  first_node := rfl
  last_node := rfl
  regular := by
    intro j
    fin_cases j
    exact c.regular i

/-- The natural inclusion of a segment's parameter interval. -/
def segmentTime (c : PiecewiseC1Curve S a b) (i : Fin c.pieces)
    (s : Icc (c.node i.castSucc) (c.node i.succ)) : Icc a b :=
  ⟨s, Icc_subset_Icc
    (by simpa only [c.first_node] using c.monotone_node (Fin.zero_le i.castSucc))
    (by simpa only [c.last_node] using c.monotone_node (Fin.le_last i.succ)) s.property⟩

set_option linter.checkUnivs false in
def transportType := type_of% @transportValue

set_option linter.checkUnivs false in
def piecewiseTransportType := type_of% @piecewiseTransportValue

def existsUniqueType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (γ : ℝ → M) (J : Set ℝ), IsOpen J → OrdConnected J →
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ J →
    ∀ (s : J) (v : TangentSpace 𝓘(ℝ, E) (γ s)), ∃ V : (∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (γ t)),
      ParallelAlongOnValue C γ V J ∧ V s = v ∧
      ∀ W : (∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (γ t)), ParallelAlongOnValue C γ W J → W s = v → (∀ t ∈ J, W t = V t)

def smoothType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (γ : ℝ → M) (J : Set ℝ) (V : (∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (γ t))),
    IsOpen J → ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ J → ParallelAlongOnValue C γ V J →
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun t => (⟨γ t, V t⟩ : TangentBundle 𝓘(ℝ, E) M)) J

/-- The evaluation maps are linear equivalences, with the reverse map as
inverse, and successive evaluations compose. -/
def TransportLaws (γ : ℝ → M) (J : Set ℝ)
    (P : ∀ s t : J, TangentSpace 𝓘(ℝ, E) (γ s) → TangentSpace 𝓘(ℝ, E) (γ t)) : Prop :=
  (∀ s t : J, ∃ L : TangentSpace 𝓘(ℝ, E) (γ s) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (γ t),
    (∀ v, L v = P s t v) ∧ (∀ w, L.symm w = P t s w)) ∧
  (∀ s v, P s s v = v) ∧
  ∀ (s t q : J) v, P t q (P s t v) = P s q v

/-- Parallel transport preserves the given metric pairing. -/
def PreservesMetric (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (γ : ℝ → M) (J : Set ℝ)
    (P : ∀ s t : J, TangentSpace 𝓘(ℝ, E) (γ s) → TangentSpace 𝓘(ℝ, E) (γ t)) : Prop :=
  ∀ (s t : J) v w, g.inner (γ t) (P s t v) (P s t w) = g.inner (γ s) v w

def transportLawsType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (γ : ℝ → M) (J : Set ℝ), IsOpen J → OrdConnected J →
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ J → TransportLaws γ J (transportValue C γ J)

def transportIsometryType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
    ∀ (γ : ℝ → M) (J : Set ℝ), IsOpen J → OrdConnected J →
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ J → PreservesMetric g γ J (transportValue C γ J)

def piecewiseExistsUniqueType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches e S → ∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) {a b : ℝ} (c : PiecewiseC1Curve S a b)
      (s : Icc a b) (v : TangentSpace 𝓘(ℝ, E) (c s)), ∃ V : (∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (c t)),
      PiecewiseParallel C c V ∧ V s = v ∧
      ∀ W : (∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (c t)), PiecewiseParallel C c W → W s = v → (∀ t ∈ Icc a b, W t = V t)

def piecewiseComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches e S →
    ∃ (L : FiberComparison E S) (D : AffineConnectionValue (M := M) 𝓘(ℝ, E) ≃ Connection (tangentBundle S))
      (m : RiemannianMetricData (M := M) 𝓘(ℝ, E) ≃ P202.MetricData.RiemannianMetric S),
      (∀ p, Evaluates p (L p)) ∧ (∀ g, PairingsAgree L g (m g)) ∧
      (∀ g C, IsLeviCivitaValue g C → IsMetricConnection (D C) (m g)) ∧
      ∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) {a b : ℝ} (c : PiecewiseC1Curve S a b),
        (∀ V : (∀ t : ℝ, TangentSpace 𝓘(ℝ, E) (c t)), PiecewiseParallel C c V ↔
          ParallelField (D C) c (fun t => L (c t) (V t))) ∧
        ∀ s t : Icc a b, ∀ v,
          L (c t) (piecewiseTransportValue C c s t v) =
            transport (D C) c s t (L (c s) v)

def piecewiseLawsType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches e S → ∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) {a b : ℝ} (c : PiecewiseC1Curve S a b),
    TransportLaws c (Icc a b) (piecewiseTransportValue C c)

def piecewiseIsometryType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches e S →
    ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
    ∀ {a b : ℝ} (c : PiecewiseC1Curve S a b),
      PreservesMetric g c (Icc a b) (piecewiseTransportValue C c)

def compactRestrictionType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches e S → ∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
      {a b : ℝ} (c : PiecewiseC1Curve S a b) (J : Set ℝ),
      IsOpen J → OrdConnected J → ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ c J →
      ∀ (hsub : Icc a b ⊆ J) (s t : Icc a b) (v : TangentSpace 𝓘(ℝ, E) (c s)),
      transportValue C c J ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩ v =
        piecewiseTransportValue C c s t v

/-- On each partition piece, advancing by the individual closed-piece transport
agrees with advancing by the whole-curve transport. Iterating the endpoint case
gives the composition along the partition. -/
def piecewiseAdvanceType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
  ∀ {n : ℕ} {e : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    Matches e S → ∀ (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
      {a b : ℝ} (c : PiecewiseC1Curve S a b) (i : Fin c.pieces)
      (s : Icc a b) (r t : Icc (c.node i.castSucc) (c.node i.succ))
      (v : TangentSpace 𝓘(ℝ, E) (c s)),
      piecewiseTransportValue C (segment c i) r t
        (piecewiseTransportValue C c s (segmentTime c i r) v) =
        piecewiseTransportValue C c s (segmentTime c i t) v

end

end Specs.GeoEleven.ParallelTransport
