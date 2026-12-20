import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.FundamentalData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Immersion.EuclideanRigidity

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.MetricSplittingData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.SpaceFormData
  P202.GaussWeingartenData
open P202.Geometry.EuclideanSphericalModels (euclideanModel)
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.FundamentalData

universe v w

variable {n k : ℕ} {M : Type} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {W : M → Type w}
  [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) W)]
  {B : SmoothVectorBundle S k ι W} {g : RiemannianMetric S} {N : NormalData B}

local notation "Q" => euclideanModel (n + k)

/-- The two summands are developed in the fixed Cartesian coordinates. -/
def trivializationValue (R : Realization g (Q).metric N) (p : M) :
    TangentSpace S p × W p →ₗ[ℝ] E (n + k) :=
  letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
  ((Q).coordinates (R.map p)).toLinearMap.comp
    ((R.immersion.differential p).coprod
      ((NormalFiber R.immersion R.geometry.ambientMetric p).subtype.comp
        (R.normalIso.equiv p).toLinearMap))

abbrev TrivializationType := type_of% (@trivializationValue)

/-- Fiberwise metric isomorphisms whose constant vectors lift to smooth
sections, and whose differential on sections is the adapted derivative. -/
def ParallelTrivialization (C : Connection (tangentBundle S))
    (V : SumBundle B) (R : Realization g (Q).metric N) : Prop :=
  letI := V.space.topology
  ∀ (D : Connection V.space.bundle), connectionFormulaValue g C N V D →
    (∀ p, Function.Bijective (trivializationValue R p)) ∧
    (∀ p x y,
      inner ℝ (trivializationValue R p x) (trivializationValue R p y) =
        sumPairingValue g N p x y) ∧
    (∀ z : E (n + k), ∃ s : Section V.space.bundle,
      ∀ p, trivializationValue R p (s.val p) = z) ∧
    (∀ (s : Section V.space.bundle) (j : Fin (n + k)),
      ∃ f : GlobalSmooth S,
        (∀ p, f.val p = trivializationValue R p (s.val p) j) ∧
        ∀ (X : Field S) p, (act S X f).val p =
          trivializationValue R p ((D.cov X s).val p) j)

/-- Every Euclidean realization gives the parallel metric trivialization of
the adapted connection, with no curvature assumption on the data. -/
def ParallelTrivializationType : Prop :=
  ∀ {n k : ℕ} {M : Type} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {W : M → Type w}
    [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) W)]
    {B : SmoothVectorBundle S k ι W} {g : RiemannianMetric S} {N : NormalData B}
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (V : SumBundle B) (R : Realization g (euclideanModel (n + k)).metric N),
      ParallelTrivialization C V R

/-- A single orthogonal linear map compares the two trivializations and,
after adding a single translation, the two realizations. On purely normal
vectors the trivialization equality compares the marked normal maps. -/
def RigidMotion (R₁ R₂ : Realization g (Q).metric N) : Prop :=
  ∃ (A : E (n + k) ≃ₗ[ℝ] E (n + k)) (b : E (n + k)),
    (∀ x y, inner ℝ (A x) (A y) = inner ℝ x y) ∧
    (∀ p, R₂.map p = A (R₁.map p) + b) ∧
    ∀ p z, trivializationValue R₂ p z = A (trivializationValue R₁ p z)

/-- The common domain is an arbitrary preconnected smooth source,
including the empty case. -/
def EuclideanRigidityType : Prop :=
  ∀ {n k : ℕ} {M : Type} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {W : M → Type w}
    [∀ p, AddCommGroup (W p)] [∀ p, Module ℝ (W p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) W)]
    {B : SmoothVectorBundle S k ι W} {g : RiemannianMetric S} {N : NormalData B}
    (R₁ R₂ : Realization g (euclideanModel (n + k)).metric N),
    RigidMotion R₁ R₂ ∧ Congruent R₁ R₂

end Specs.Geo0702.Immersion.EuclideanRigidity
