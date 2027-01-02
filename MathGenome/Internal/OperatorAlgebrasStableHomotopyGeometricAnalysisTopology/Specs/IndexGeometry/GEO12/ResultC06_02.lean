import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_01
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
open scoped Matrix
namespace IndexGeometry.GEO12.YM
open Gauge Geometry

/-- Hermitian bundle in local unitary coordinates. -/
structure AtlasData (M : Manifold) (r : ℕ) where
  patch : M → Set M
  opened : ∀ i, IsOpen (patch i)
  covers : ∀ i, i ∈ patch i
  t : M → M → M → Mat r
  change : ∀ i j, FrameChange (patch i ∩ patch j) (t i j)
  diagonal : ∀ i x, x ∈ patch i → t i i x = 1
  cocycle : ∀ i j k x, x ∈ patch i ∩ patch j ∩ patch k → t i j x * t j k x = t i k x

variable {M : Manifold} {r : ℕ}
abbrev Fields (M : Manifold) (r q : ℕ) := M → Form M r q
variable (B : AtlasData M r) (g : RiemannianMetric M) (P : ChartPartition M)

def Connection (A : Fields M r 1) : Prop :=
  (∀ i, Potential (B.patch i) (A i)) ∧
  ∀ i j x, x ∈ B.patch i ∩ B.patch j → ∀ v,
    part (A j) x v = transform (A i) (B.t i j) x v

def Variation (a : Fields M r 1) : Prop :=
  (∀ i, Potential (B.patch i) (a i)) ∧
  ∀ i j x, x ∈ B.patch i ∩ B.patch j → ∀ v,
    a j x v = (B.t i j x)ᴴ * a i x v * B.t i j x

open Classical in
def field (A : Fields M r 1) : Fields M r 2 := fun i =>
  if h : ∃ F, Curvature (B.patch i) (A i) F then h.choose else 0

def functional (A : Fields M r 1) := energy g P tracePair (field B A)

def pairing {q : ℕ} (a b : Fields M r q) :=
  integral g P (fun x => formPair g tracePair (a x) (b x) x)

def critical (A : Fields M r 1) : Prop :=
  ∀ a, Variation B a → HasDerivAt (fun t : ℝ => functional B g P (A + t • a)) 0 0

def adjoint (A : Fields M r 1) (i x : M) :=
  adjointTwo g (A i) (field B A i) x

end IndexGeometry.GEO12.YM

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.YM

def firstVariation : Prop :=
  ∀ {M : Manifold} {r : ℕ}, Closed M → ∀ (B : AtlasData M r)
    (g : RiemannianMetric M) (P : ChartPartition M) (A : Fields M r 1),
    YM.Connection B A →
    (∃ J, Variation B J ∧
      (∀ i x, x ∈ B.patch i → ∀ w, Gauge.part (J i) x w = YM.adjoint B g A i x w) ∧
      ∀ a, Variation B a →
        HasDerivAt (fun t : ℝ => functional B g P (A + t • a)) (pairing g P J a) 0) ∧
    (critical B g P A ↔ ∀ i x, x ∈ B.patch i → ∀ w, YM.adjoint B g A i x w = 0)

end Specs.IndexGeometry.GEO12

namespace IndexGeometry.GEO12.YM
open Gauge Geometry
variable {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric} {D : E.Connection}

/-- The transition matrix takes coordinates in frame j to coordinates in frame i. -/
def transition {U V : Set M} (e : UnitaryFrame h U) (f : UnitaryFrame h V)
    (x : M) : Mat E.rank :=
  Matrix.of fun i j => e.coord x ((f.coord x).symm (Pi.single j 1)) i

/-- The same unitary frames trivialize the original connection and its affine path.
A smooth skew endomorphism one-form is given by its matrices in these frames
with the homogeneous overlap law (Variation). -/
def InFrames (L : LocalData h D) (a : Fields M E.rank 1) (t : ℝ)
    (Dt : E.Connection) : Prop :=
  UnitaryConnection h Dt ∧ ∀ i, Represents (L.frame i) Dt ((L.A + t • a) i)

end IndexGeometry.GEO12.YM

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.YM _root_.IndexGeometry.GEO12.Gauge

def bundleFirstVariation : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (E : SmoothBundle M ℂ) (h : E.Metric)
    (D : E.Connection), UnitaryConnection h D →
    ∀ (g : RiemannianMetric M) (P : ChartPartition M),
    ∃ (L : LocalData h D) (B : AtlasData M E.rank),
      B.patch = L.patch ∧ B.t = (fun i j => transition (L.frame i) (L.frame j)) ∧
      YM.Connection B L.A ∧
      (∀ z, UnitaryEnergy h D g P z ↔ z = functional B g P L.A) ∧
      (∃ J, Variation B J ∧
        (∀ i x, x ∈ B.patch i → ∀ w, part (J i) x w = YM.adjoint B g L.A i x w) ∧
        ∀ a, Variation B a →
          (∀ t : ℝ, ∃ Dt, InFrames L a t Dt ∧
            ∀ z, UnitaryEnergy h Dt g P z ↔ z = functional B g P (L.A + t • a)) ∧
          HasDerivAt (fun t : ℝ => functional B g P (L.A + t • a)) (pairing g P J a) 0) ∧
      (critical B g P L.A ↔ UnitaryYangMills h D g)

end Specs.IndexGeometry.GEO12

namespace IndexGeometry.GEO12.YM
open Gauge Geometry
variable {M : Manifold} {E : SmoothBundle M ℂ}

abbrev EndField (E : SmoothBundle M ℂ) :=
  ∀ x, Tangent M x → Module.End ℂ (E.fiber x)

/-- Smoothness is tested on all local smooth vector fields and bundle sections. -/
structure SkewOneForm (h : E.Metric) (b : EndField E) : Prop where
  add : ∀ x u v, b x (u + v) = b x u + b x v
  smul : ∀ x (t : ℝ) u, b x (t • u) = (t : ℂ) • b x u
  skew : ∀ x v s t, h.h x (b x v s) t + h.h x s (b x v t) = 0
  smooth : ∀ U, IsOpen U → ∀ X s, VectorFieldOn M U X → E.SectionOn U s →
    E.SectionOn U (fun x => b x (X x) (s x))

end IndexGeometry.GEO12.YM

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.YM _root_.IndexGeometry.GEO12.Gauge

def intrinsicVariation : Prop :=
  ∀ {M : Manifold} {E : SmoothBundle M ℂ} {h : E.Metric} {D : E.Connection},
    UnitaryConnection h D → ∀ (L : LocalData h D) (B : AtlasData M E.rank),
    B.patch = L.patch → B.t = (fun i j => transition (L.frame i) (L.frame j)) →
    ∀ b, SkewOneForm h b → ∃ a, Variation B a ∧
      (∀ i x, x ∈ L.patch i → ∀ v s, (L.frame i).coord x (b x v s) =
        part (a i) x v *ᵥ (L.frame i).coord x s) ∧
      ∀ t : ℝ, ∃ Dt, InFrames L a t Dt ∧
        ∀ s x v, covD Dt s x v = covD D s x v + (t : ℂ) • b x v (s x)

end Specs.IndexGeometry.GEO12
