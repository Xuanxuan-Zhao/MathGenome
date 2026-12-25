import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO

/-! Metric realizations and the rank-one normalization for the real universal bundle. -/

namespace JointGeometry.BO.BundleGeometry.Specs

open JointGeometry.BO.Specs (TautologicalModel UniversalModel IsProjectiveGenerator
  HasLineNormalization)
open JointGeometry.UniversalBundle (BO UniversalTotal universalProjection)
open JointGeometry.UniversalClassifying (universalVector)
open JointGeometry.CohomologyRing.Specs (F₂ naturalRing)
open JointGeometry.RPInfinite.Specs (Projective space)
open _root_.Specs.JointGeometry.GEO13_UniversalClassifying_Projective (IsRankOneComparison)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (MetricBundleMap)
open P202Specs.CupProduct (H)
open P202Specs.RealProjectiveRing (cupPower)

def tautologicalModelExistsType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {m : ℕ} (f : C(X, BO (m + 1))),
    Nonempty (TautologicalModel f)

def tautologicalModelMapType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {m : ℕ} {f : C(X, BO (m + 1))}
    (A : TautologicalModel f) (B : UniversalModel m),
    ∃ g : MetricBundleMap A.bundle B.bundle f,
      ∀ x v, B.vector (f x) (g.fiber x v) = A.vector x v

def continuousUniversalVectorType : Prop :=
  ∀ n : ℕ, Continuous (universalVector n)

def continuousUniversalTotalOfCoordinatesType : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n : ℕ} (g : X → UniversalTotal n),
    Continuous (universalProjection n ∘ g) →
      Continuous (universalVector n ∘ g) → Continuous g

def universalVectorEqOfSamePlaneType : Prop :=
  ∀ {n : ℕ} {p q : UniversalTotal n},
    universalProjection n p = universalProjection n q →
      universalVector n p = universalVector n q → p = q

def universalLineNormalizationType : Prop :=
  ∀ (B : UniversalModel 0) (e : Projective ≃ₜ BO 1), IsRankOneComparison e →
    ∀ u : H F₂ space 1, IsProjectiveGenerator u → HasLineNormalization B e u

def projectivePowerBasisType : Prop :=
  ∀ (u : H F₂ space 1), IsProjectiveGenerator u → ∀ n : ℕ,
    Function.Bijective (LinearMap.toSpanSingleton F₂ (H F₂ space n)
      (cupPower (naturalRing.ring space) u n))

end JointGeometry.BO.BundleGeometry.Specs
