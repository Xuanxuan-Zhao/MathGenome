import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ForgetBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12
namespace IndexGeometry.TOP05.IndexNormalSpec

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev TM (M : Manifold) := TangentBundle M.model M
variable {M : Manifold} {n : ℕ} (i : M → V n)

def D (x : M) : Tangent M x →ₗ[ℝ] V n :=
  (mfderiv M.model 𝓘(ℝ, V n) i x).toLinearMap

def Embedded : Prop := ContMDiff M.model 𝓘(ℝ, V n) ∞ i ∧
  (∀ x, Function.Injective (D i x)) ∧ Topology.IsEmbedding i

def di (z : TM M) : V n × V n := (i z.1, D i z.1 z.2)

def DD (z : TM M) :=
  (mfderiv M.model.tangent 𝓘(ℝ, V n × V n) (di i) z).toLinearMap

def properEmbedding : Prop := ∀ {M : Manifold} {n : ℕ} (i : M → V n),
  Closed M → Embedded i →
  ContMDiff M.model.tangent 𝓘(ℝ, V n × V n) ∞ (di i) ∧
  IsProperMap (di i) ∧ Topology.IsEmbedding (di i) ∧ ∀ z, Function.Injective (DD i z)

abbrev EndV (n : ℕ) := V n →L[ℝ] V n

/-- C extends the vertical correction from horizontal tangent vectors to
the first ambient factor. The equality states exactly which vectors the
shear takes to the doubled tangent subspace. -/
def Splitting (C : TM M → EndV n) : Prop :=
  ContMDiff M.model.tangent 𝓘(ℝ, EndV n) ∞ C ∧
  ∀ z (a b : V n), (a,b) ∈ LinearMap.range (DD i z) ↔
    a ∈ LinearMap.range (D i z.1) ∧ b - C z a ∈ LinearMap.range (D i z.1)

def splittingExists : Prop := ∀ {M : Manifold} {n : ℕ} (i : M → V n),
  Closed M → Embedded i → ∃ C, Splitting i C

abbrev Normal (x : M) := V n ⧸ LinearMap.range (D i x)
abbrev DoubleNormal (z : TM M) := Normal i z.1 × Normal i z.1
abbrev TangentNormal (z : TM M) := (V n × V n) ⧸ LinearMap.range (DD i z)

def rot {A : Type} [AddCommGroup A] (p : A × A) := (-p.2,p.1)

def identification : Prop := ∀ {M : Manifold} {n : ℕ} (i : M → V n)
  (C : TM M → EndV n), Splitting i C →
  ∃ e : ∀ z, TangentNormal i z ≃ₗ[ℝ] DoubleNormal i z,
    (∀ z a b, e z ((LinearMap.range (DD i z)).mkQ (a,b)) =
      ((LinearMap.range (D i z.1)).mkQ a, (LinearMap.range (D i z.1)).mkQ (b - C z a))) ∧
    (∀ z w, (e z).symm (rot (e z ((e z).symm (rot (e z w))))) = -w) ∧
    (∀ w : V n × V n, rot (rot w) = -w)

def independent : Prop := ∀ {M : Manifold} {n : ℕ} (i : M → V n)
  (C F : TM M → EndV n), Splitting i C → Splitting i F →
  ∃ H : ℝ → TM M → EndV n, H 0 = C ∧ H 1 = F ∧
    Continuous (Function.uncurry H) ∧ ∀ t, Splitting i (H t)

def metrics : Prop := ∀ {M : Manifold} {n : ℕ} (i : M → V n),
  Closed M → Embedded i →
  Nonempty (RiemannianMetric M) ∧
  (∀ g : RiemannianMetric M, ∀ x, ∃ e : Tangent M x ≃ₗ[ℝ] Cotangent M x,
    ∀ v, e v = g.g x v) ∧
  ∀ g h : RiemannianMetric M, ∃ k : Set.Icc (0 : ℝ) 1 → RiemannianMetric M,
    k ⟨0, by simp⟩ = g ∧ k ⟨1, by simp⟩ = h ∧
    ∀ t x v w, (k t).g x v w = (1 - t.val) * g.g x v w + t.val * h.g x v w

/-- Total quotient presentations after change of base along p. In particular
one can take p to be the projection from the homotopy cylinder. -/
def sourceQ {X : Type} (p : X → TM M) (u : X × V n × V n) :
    Σ x, TangentNormal i (p x) :=
  ⟨u.1, (LinearMap.range (DD i (p u.1))).mkQ u.2⟩

def targetQ {X : Type} (p : X → TM M) (u : X × V n × V n) :
    Σ x, DoubleNormal i (p x) :=
  let q := (LinearMap.range (D i (p u.1).1)).mkQ
  ⟨u.1, q u.2.1, q u.2.2⟩

def bundleIdentification : Prop := ∀ {M : Manifold} {n : ℕ} (i : M → V n)
    {X : Type} [TopologicalSpace X] (p : X → TM M) (C : X → TM M → EndV n),
    Continuous p → Continuous (Function.uncurry C) → (∀ x, Splitting i (C x)) →
    letI : TopologicalSpace (Σ x, TangentNormal i (p x)) :=
      TopologicalSpace.coinduced (sourceQ i p) inferInstance
    letI : TopologicalSpace (Σ x, DoubleNormal i (p x)) :=
      TopologicalSpace.coinduced (targetQ i p) inferInstance
    ∃ e : (Σ x, TangentNormal i (p x)) ≃ₜ (Σ x, DoubleNormal i (p x)),
      (∀ x a b, e (sourceQ i p (x,a,b)) = targetQ i p (x,a,b - C x (p x) a)) ∧
      (∀ x a b, e.symm (targetQ i p (x,a,b)) = sourceQ i p (x,a,b + C x (p x) a)) ∧
      Continuous (fun w : Σ x, DoubleNormal i (p x) =>
        (⟨w.1,rot w.2⟩ : Σ x, DoubleNormal i (p x)))
end IndexGeometry.TOP05.IndexNormalSpec
