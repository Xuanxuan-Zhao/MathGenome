import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics

set_option autoImplicit false

open Set
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.BoundaryData
open P202.MetricData P202.ConnectionData P202.VolumeVariationData
  P202.GeodesicData P202.ExponentialData P202.CurveConnectionData
open Specs.Geo0702.Immersion.ImmersionData (Geometry)
open Specs.Geo0702.Variation.AreaData

namespace Specs.Geo0702.Variation.NormalTests

universe u

/-- Joint chart smoothness before imposing any rank condition on the slices. -/
def JointSmoothOn {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] (S : SmoothManifold n a M)
    (T : SmoothManifold m b N) (I : Set ℝ) (A : ℝ → M → N) : Prop :=
  ∀ s ∈ I, ∀ p : M,
    ∃ (c : ModelChart n a M) (_hc : c ∈ S.smoothStructure.val)
      (d : ModelChart m b N) (_hd : d ∈ T.smoothStructure.val),
      p ∈ c.source ∧ A s p ∈ d.source ∧
      ∃ (U : Set (ℝ × Euclidean n)) (f : ℝ × Euclidean n → Euclidean m),
        IsOpen U ∧ (s, (c p).val) ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
        ∀ t ∈ I, ∀ x : ModelSpace n a,
          (t, x.val) ∈ U → x ∈ c.target →
          A t (c.symm x) ∈ d.source ∧ f (t, x.val) = (d (A t (c.symm x))).val

def ShrinkToImmersions : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {I : Set ℝ} (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I)
    {A : ℝ → M → N} (i : SmoothImmersion S T (A 0))
    (hcont : ContinuousOn (fun z : ℝ × M => A z.1 z.2) (I ×ˢ univ))
    (hsm : JointSmoothOn S T I A)
    {K : Set M} (hK : IsCompact K)
    (hfixed : ∀ t ∈ I, ∀ p ∉ K, A t p = A 0 p),
    ∃ ε : ℝ, 0 < ε ∧ Ioo (-ε) ε ⊆ I ∧
      ∀ t ∈ Ioo (-ε) ε, Nonempty (SmoothImmersion S T (A t))

def RealizeNormalTest : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) .euclidean N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (ν : UnitNormal G) (f : NormalTest S),
    let E := Specs.Geo0702.Core.Geodesics.maximalGeodesicFamilyValue G.ambientLeviCivita
    ∃ (V : SupportedVariation S T F) (ε : ℝ), 0 < ε ∧
      V.variation.domain = Ioo (-ε) ε ∧ HasNormalVelocity V ν f ∧
      (∀ s ∈ V.variation.domain, ∀ p : M,
        (⟨F p, s • (f.val.val p • ambientNormal ν p)⟩ : Phase T) ∈ exponentialDomain E ∧
        V.variation.map s p = fiberExponential E (F p) (s • (f.val.val p • ambientNormal ν p))) ∧
      ∀ s ∈ V.variation.domain, ∀ p ∉ tsupport f.val.val, V.variation.map s p = F p

def RecoverNormalTest : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (ν : UnitNormal G) (V : SupportedVariation S T F)
    (hnormal : ∀ p, ∃ r : ℝ,
      cast (congrArg (TangentSpace T) (congrFun V.initial p))
        (variationVelocity V.variation p) = r • ambientNormal ν p),
    ∃ f : NormalTest S, HasNormalVelocity V ν f ∧
      ∀ p, f.val.val p = pairing h (F p)
        (cast (congrArg (TangentSpace T) (congrFun V.initial p))
          (variationVelocity V.variation p)) (ambientNormal ν p)

def AccelerationVanishesOff : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F)
    (C : Connection (tangentBundle T)) {K : Set M}
    (hfixed : ∀ s ∈ V.variation.domain, ∀ p ∉ K, V.variation.map s p = F p),
    ∀ p ∉ K, HasCovariantDerivativeAt C (fun s => V.variation.map s p)
      (fun s => P202.CurveData.velocity T (fun t => V.variation.map t p) s) 0 0

end Specs.Geo0702.Variation.NormalTests
