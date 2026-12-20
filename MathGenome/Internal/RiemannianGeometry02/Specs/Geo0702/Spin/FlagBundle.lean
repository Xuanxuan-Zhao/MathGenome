import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ProjectiveFormula
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.GoodCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.AuxMetric

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Spin.FlagBundle

open Bundle CategoryTheory Set
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open SmoothManifolds.ConstantRankData
open P202.MetricData P202Specs.CupProduct P202Specs.SmallChainHomology
open Specs.Geo0702.Spin.Projectivization
open Geo0702.Augmentation.Spec (GoodCover)

universe u v

/-- A smooth Riemannian base and a smooth metric bundle of fixed rank over it. -/
structure Stage (r : ℕ) where
  Base : Type u
  topology : TopologicalSpace Base
  dim : ℕ
  manifold : @SmoothManifold dim .euclidean Base topology
  riemannian : @RiemannianMetric dim .euclidean Base topology manifold
  Fiber : Base → Type u
  addCommGroup : ∀ p, AddCommGroup (Fiber p)
  module : ∀ p, @Module ℝ (Fiber p) _ (addCommGroup p).toAddCommMonoid
  totalTopology : TopologicalSpace (TotalSpace (Euclidean r) Fiber)
  Index : Type v
  bundle : @SmoothVectorBundle dim .euclidean Base topology manifold r Index Fiber
    addCommGroup module totalTopology
  metric : SmoothFiberMetric bundle

attribute [instance] Stage.topology Stage.addCommGroup Stage.module Stage.totalTopology

abbrev Stage.space {r : ℕ} (A : Stage.{u,v} r) : TopCat.{u} := TopCat.of A.Base

/-- Good covers in the exact form consumed by the projective bundle formula. -/
def HasGoodCover (X : TopCat.{u}) : Prop :=
  ∃ (ι : Type u) (_ : LinearOrder ι) (U : OpenCover X ι), GoodCover U

variable {m : ℕ} (A : Stage.{u,v} (m + 1))

/-- Affine projective coordinates use the original bundle trivialization,
with the nonzero coordinate divided out. -/
def HasProjectiveAtlas
    (B : MetricBundle m A.Index A.Fiber) (T : SmoothManifold (A.dim + m) .euclidean B.Space) :
    Prop :=
  ∃ (C : A.Index → ModelChart A.dim .euclidean A.Base → Fin (m+1) →
      ModelChart (A.dim + m) .euclidean B.Space)
    (e : Euclidean (A.dim + m) ≃L[ℝ] (Euclidean A.dim × Euclidean m)),
    (∀ i c j, c ∈ A.manifold.smoothStructure.val →
      C i c j ∈ T.smoothStructure.val ∧
      (∀ q, q ∈ (C i c j).source ↔
        B.projection q ∈ (B.chart i).baseSet ∩ c.source ∧
        ((B.chart i) ⟨B.projection q, B.unitGenerator q⟩).2 j ≠ 0) ∧
      ∀ q ∈ (C i c j).source,
        let w := ((B.chart i) ⟨B.projection q, B.unitGenerator q⟩).2
        e ((C i c j q).val) =
          ((c (B.projection q)).val, fun k => w (j.succAbove k) / w j))

/-- The geometry of one projectivization. The line and complement live in the
actual pullback. The next stage uses the complement with its restricted metric. -/
structure ProjectiveStep (B : MetricBundle m A.Index A.Fiber) where
  chart_eq : B.chart = A.bundle.trivialization
  metric_eq : B.metric = A.metric.form
  manifold : SmoothManifold (A.dim + m) .euclidean B.Space
  atlas : HasProjectiveAtlas A B manifold
  smoothProjection : IsSmoothMap manifold A.manifold B.projection
  lineSmooth :
    let P := P202.PullbackData.bundle A.bundle manifold B.projection smoothProjection
    letI := P.space.topology
    IsSmoothSubbundle P.space.bundle 1 B.tautological
  complementSmooth :
    let P := P202.PullbackData.bundle A.bundle manifold B.projection smoothProjection
    letI := P.space.topology
    IsSmoothSubbundle P.space.bundle m B.orthogonalComplement
  complementTopology : TopologicalSpace (TotalSpace (Euclidean m) (fun q => ↥(B.orthogonalComplement q)))
  complementIndex : Type v
  complement :
    @SmoothVectorBundle (A.dim + m) .euclidean B.Space _ manifold m complementIndex
      (fun q => ↥(B.orthogonalComplement q)) _ _ complementTopology
  complementInclusion_smooth :
    let P := P202.PullbackData.bundle A.bundle manifold B.projection smoothProjection
    letI := P.space.topology
    IsSmoothMap complement.totalManifold P.space.bundle.totalManifold
      (fun p => ⟨p.proj, p.2.val⟩)
  complementMetric : SmoothFiberMetric complement
  complementMetric_eq : complementMetric.form = B.orthogonalComplementMetric
  complementTopology_eq :
    complementTopology = .induced
      (fun p : TotalSpace (Euclidean m) (fun q => ↥(B.orthogonalComplement q)) =>
        (p.proj, (⟨B.projection p.proj, p.2.val⟩ :
          TotalSpace (Euclidean (m + 1)) A.Fiber))) inferInstance
  riemannian : RiemannianMetric manifold
  goodCover : HasGoodCover (TopCat.of B.Space)

abbrev ProjectiveStep.next {B : MetricBundle m A.Index A.Fiber}
    (P : ProjectiveStep A B) : Stage.{u,v} m where
  Base := B.Space
  topology := inferInstance
  dim := A.dim + m
  manifold := P.manifold
  riemannian := P.riemannian
  Fiber := fun q => ↥(B.orthogonalComplement q)
  addCommGroup := inferInstance
  module := inferInstance
  totalTopology := P.complementTopology
  Index := P.complementIndex
  bundle := P.complement
  metric := P.complementMetric

/-- The pulled-back lines in the original fibers above the final base. -/
abbrev LineFamily {r : ℕ} (A : Stage.{u,v} r) (F : TopCat.{u})
    (f : F ⟶ A.space) :=
  Fin r → (q : F) → Submodule ℝ (A.Fiber (f q))

/-- An iterated projectivization stops when the remaining complement has rank one.
The arrow records the composite of the actual projective projections. At each
step the tautological line comes first, followed by the lines in the complement. -/
inductive Tower : {r : ℕ} → (A : Stage.{u,v} r) → (F : TopCat.{u}) →
    {d : ℕ} → SmoothManifold d .euclidean F → (f : F ⟶ A.space) →
    LineFamily A F f → Type (max (u+1) (v+1))
  | last (A : Stage.{u,v} 1) :
      Tower A A.space A.manifold (𝟙 A.space) (fun _ _ => ⊤)
  | step {m : ℕ} {A : Stage.{u,v} (m + 1 + 1)}
      (B : MetricBundle (m + 1) A.Index A.Fiber) (P : ProjectiveStep A B)
      {F : TopCat.{u}} {d : ℕ} {T : SmoothManifold d .euclidean F}
      {f : F ⟶ (P.next A).space} {L : LineFamily (P.next A) F f}
      (tail : Tower (P.next A) F T f L) :
      Tower A F T (f ≫ Specs.Geo0702.Spin.ProjectiveFormula.projection B)
        (Fin.cases (fun q => B.tautological (f q))
          (fun i q => (L i q).map (B.orthogonalComplement (f q)).subtype))

/-- Convex good covers provide the contractible intersections used in the
cochain proof of the projective bundle formula. -/
def ExistsFormulaGoodCover : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    HasGoodCover (TopCat.of M)

/-- Injectivity is inherited by every composite in the projectivization tower. -/
def TowerPullbackInjective : Prop :=
  ∀ {r : ℕ} {A : Stage.{u,v} r} {F : TopCat.{u}} {d : ℕ}
    {T : SmoothManifold d .euclidean F} {f : F ⟶ A.space} {L : LineFamily A F f},
    Tower A F T f L → Function.Injective (hPullback (ZMod 2) f 2)

def HasProjectiveStep : Prop :=
  ∀ {m : ℕ} (A : Stage.{u,v} (m + 1)),
    ∃ B : MetricBundle m A.Index A.Fiber, Nonempty (ProjectiveStep A B)

/-- The final lines are smooth subbundles of the canonical pullback. Their
orthogonality and spanning imply that summing them is an isometric fiberwise
linear isomorphism from their direct sum. -/
def HasFlagBundle : Prop :=
  ∀ {m : ℕ} (A : Stage.{u,v} (m + 1 + 1)),
    ∃ (F : TopCat.{u}) (f : F ⟶ A.space) (d : ℕ)
      (T : SmoothManifold d .euclidean F)
      (_ : RiemannianMetric T)
      (hf : IsSmoothMap T A.manifold f)
      (L : LineFamily A F f)
      (_ : Tower A F T f L),
      HasGoodCover F ∧ Function.Injective (hPullback (ZMod 2) f 2) ∧
      let P := P202.PullbackData.bundle A.bundle T f hf
      letI := P.space.topology
      (∀ i, IsSmoothSubbundle P.space.bundle 1 (L i)) ∧
      ∀ q, (∀ i, Module.finrank ℝ (L i q) = 1) ∧
        (∀ i j, i ≠ j → ∀ (x : L i q) (y : L j q),
          A.metric.form (f q) x.val y.val = 0) ∧
        (⨆ i, L i q) = ⊤

end Specs.Geo0702.Spin.FlagBundle
