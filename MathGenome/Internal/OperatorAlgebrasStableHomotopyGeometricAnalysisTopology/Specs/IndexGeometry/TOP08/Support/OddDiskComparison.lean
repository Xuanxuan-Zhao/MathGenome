import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum

noncomputable section
namespace IndexGeometry.TOP08.OddDiskComparisonSpec
open Geometry IntersectionSpec FramedSumSpec
open scoped Manifold
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {P : Space} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A}

def cone (S : Sphere P) : C(Time × P, Disk P.dim) :=
  ⟨fun p => ⟨p.1.val • (S.rim p.2).val, by
    have unit : ‖(S.rim p.2).val‖ = 1 := by
      have h := Set.mem_range_self (f := S.rim) p.2
      rwa [S.boundary] at h
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,unit,mul_one,
      Real.norm_of_nonneg p.1.property.1]
    exact p.1.property.2⟩,by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (S.rim.continuous.comp continuous_snd))⟩

def FrameExists {S : Sphere P} {b : R.M} (a : Core S R b) : Prop :=
  let V := NormalSpec.stabilized A R.b.extra
  ∃ (r : ℕ) (q : ∀ y, E r ≃ₗ[ℝ] V.Fiber (a.fill y))
    (B : Disk P.dim → (E (P.dim+1) × E P.dim × E r) ≃ₗ[ℝ] (E R.b.ambient × ℝ))
    (g : Fin P.dim → P → E R.b.ambient),
    (∀ i, Continuous fun y => V.point (a.fill y) (q y (Pi.single i 1))) ∧
    (∀ z, Continuous fun y => B y z) ∧
    (∀ i, Continuous (g i)) ∧
    (∀ i x, g i x ∈ LinearMap.range (NormalSpec.derivative R.M R.b.emb (baseMap a.lift x))) ∧
    ∀ x (w : GEO12.Tangent P x) (t : ℝ) (s : E P.dim)
      (v : NormalSpec.normal R.M R.b.emb (baseMap a.lift x))
      (u : V.Fiber (a.fill (S.rim x))),
      HEq u (R.b.iso (baseMap a.lift x) v) →
      B (S.rim x) (NormalSpec.derivative P S.radial x w + t • S.radial x,s,(q (S.rim x)).symm u) =
        (NormalSpec.derivative R.M R.b.emb (baseMap a.lift x) (derivative a.lift x w) +
          (∑ i, s i • g i x) + v.val,t)

def comparison : Prop :=
  ∀ (k : ℕ) (hk : 3 ≤ k), Odd k → ∀ {X : TopCat.{0}} [ConnectedSpace X]
    {A : NormalSpec.Oriented X} (R : NormalMapSpec.Representative (2*k) A)
    [ConnectedSpace R.M] (b : R.M) (U : MiddleSpec.Sphere k) (S : Sphere U.P),
    HEq S.radial U.e → ∀ (a : Core S R b) (F : MiddleSpec.Family R U.P),
    OddSpec.Framed R U hk F → (∀ x, F.u x = baseMap a.lift x) →
    (∀ t x, F.disk (t,x) = a.fill (cone S (t,x))) → FrameExists a

end IndexGeometry.TOP08.OddDiskComparisonSpec
