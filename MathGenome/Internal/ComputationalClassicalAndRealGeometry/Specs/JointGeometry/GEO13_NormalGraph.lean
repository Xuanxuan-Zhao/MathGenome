import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Tube
import Mathlib.Analysis.Real.Sqrt

namespace Specs.JointGeometry.GEO13_NormalGraph

open JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.EuclideanTubularData (normalFiber)
open Specs.JointGeometry.GEO13_Tube (UniformTube)
open Set
open scoped ContDiff

noncomputable section
open Classical

variable {n q : ℕ} {Q : Set (Euclidean q)} {S : Manifold n .euclidean Q}
  {T : Manifold q .euclidean (Euclidean q)}

def base (U : UniformTube S T) (x : Euclidean q) : Euclidean q :=
  if hx : x ∈ U.neighborhood then (U.base ⟨x, hx⟩).val else x

def projector (U : UniformTube S T) (x : Euclidean q) : Euclidean q →L[ℝ] Euclidean q :=
  if hx : x ∈ U.neighborhood then U.projector (U.base ⟨x, hx⟩) else 0

def displacement (U : UniformTube S T) (x : Euclidean q) : Euclidean q :=
  x - base U x

def closedTube (U : UniformTube S T) (η : ℝ) : Set (Euclidean q) :=
  {x ∈ U.neighborhood | dotProduct (displacement U x) (displacement U x) ≤ η ^ 2}

/-- Uniform distances on the indicated set, for values and ambient derivatives. -/
def C1CloseOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set (Euclidean q)) (δ : ℝ) (f g : Euclidean q → E) : Prop :=
  ∀ x ∈ K, ‖f x - g x‖ < δ ∧ ‖fderiv ℝ f x - fderiv ℝ g x‖ < δ

/-- The restriction of one projector to the image of the other. -/
def restrictProjector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) :
    LinearMap.range A.toLinearMap →ₗ[ℝ] LinearMap.range B.toLinearMap :=
  (B.toLinearMap.comp (LinearMap.range A.toLinearMap).subtype).codRestrict _
    (fun x => ⟨x.val, rfl⟩)

def projectorRestrictionType : Prop :=
  ∀ (q : ℕ) (A B : Euclidean q →L[ℝ] Euclidean q),
    (∀ y, A (A y) = A y) → (∀ y, B (B y) = B y) →
    ‖A - B‖ < 1 → Function.Bijective (restrictProjector A B)

/-- Euclidean length for the dot product that defines the normal disk. -/
def euclideanLength (z : Euclidean q) : ℝ := Real.sqrt (dotProduct z z)

/-- A strict bound on the operator norm induced by the Euclidean length
on both copies of a subspace. -/
def EuclideanOpNormLT (N : Submodule ℝ (Euclidean q)) (L : N →L[ℝ] N) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < r ∧ ∀ u : N,
    euclideanLength (L u).val ≤ c * euclideanLength u.val

/-- The projected equation in a normal fiber. -/
def fiberEquation (U : UniformTube S T)
    (A : Euclidean q → Euclidean q →L[ℝ] Euclidean q) (v : Euclidean q → Euclidean q)
    (p : Q) (z : normalFiber S Subtype.val p) : normalFiber S Subtype.val p :=
  ⟨U.projector p (A (p.val + z.val) (v (p.val + z.val))), U.isProjector.1 p _⟩

/-- An ambient extension of the normal equation in both variables. On the
normal disk the first coordinate can be held fixed at the base point, and
this agrees with the projected equation. -/
def ambientEquation (U : UniformTube S T)
    (A : Euclidean q → Euclidean q →L[ℝ] Euclidean q) (v : Euclidean q → Euclidean q)
    (x z : Euclidean q) : Euclidean q :=
  z + projector U x
    (A (base U x + z) (v (base U x + z)) - displacement U (base U x + z))

/-- The graph is identified on the entire prescribed smaller closed tube.
The section extends smoothly to the ambient tube, with arbitrarily
small values and derivatives along the base. The two partial derivatives
of the ambient equation give the tangent derivative identity for that
extension in local base charts by the chain rule. -/
def normalGraphType : Prop :=
  ∀ {n q : ℕ} {Q : Set (Euclidean q)} (S : Manifold n .euclidean Q)
    (T : Manifold q .euclidean (Euclidean q)),
    IsCompact Q → euclideanChart q ∈ T.smoothStructure.val →
    IsSmoothEmbedding S T Subtype.val →
    ∀ (U : UniformTube S T) (η ε : ℝ), 0 < η → η < U.radius → 0 < ε →
    ∃ δ > 0, ∀ (Ω : Set (Euclidean q)), IsOpen Ω → closedTube U η ⊆ Ω →
      ∀ (A : Euclidean q → Euclidean q →L[ℝ] Euclidean q) (v : Euclidean q → Euclidean q),
      ContDiffOn ℝ (⊤ : ℕ∞) A Ω →
      ContDiffOn ℝ (⊤ : ℕ∞) v Ω →
      (∀ x ∈ Ω, ∀ y, A x (A x y) = A x y) →
      C1CloseOn (closedTube U η) δ A (projector U) →
      C1CloseOn (closedTube U η) δ v (displacement U) →
      (∀ x ∈ closedTube U η, Function.Bijective (restrictProjector (A x) (projector U x))) ∧
      (∀ p : Q, euclideanLength (fiberEquation U A v p 0).val < η / 2 ∧
        ∀ z : normalFiber S Subtype.val p, dotProduct z.val z.val ≤ η ^ 2 →
          let D := fderiv ℝ (fiberEquation U A v p) z
          EuclideanOpNormLT _ (D - ContinuousLinearMap.id ℝ _) (1 / 2) ∧ D.IsInvertible) ∧
      ∃ w : Euclidean q → Euclidean q,
        ContDiffOn ℝ (⊤ : ℕ∞) w U.neighborhood ∧
        ∀ p : Q,
          w p.val ∈ normalFiber S Subtype.val p ∧
          dotProduct (w p.val) (w p.val) < η ^ 2 ∧
          ‖w p.val‖ < ε ∧ ‖fderiv ℝ w p.val‖ < ε ∧
          (∀ (z : Euclidean q) (_ : z ∈ normalFiber S Subtype.val p)
            (_ : dotProduct z z ≤ η ^ 2),
            A (p.val + z) (v (p.val + z)) = 0 ↔ z = w p.val) ∧
          (∀ (z : normalFiber S Subtype.val p), z.val = w p.val →
            LinearMap.range (fderiv ℝ
              (fun u : normalFiber S Subtype.val p => A (p.val + u.val) (v (p.val + u.val))) z).toLinearMap =
              LinearMap.range (A (p.val + w p.val)).toLinearMap) ∧
          (A p.val = U.projector p → v p.val = 0 → w p.val = 0) ∧
          let D := fderiv ℝ (ambientEquation U A v p.val) (w p.val)
          let Dbase := fderiv ℝ (fun x => ambientEquation U A v x (w p.val)) p.val
          D.IsInvertible ∧ ‖D.inverse‖ ≤ 2 ∧ ‖Dbase‖ < ε / 2 ∧
          D.comp (fderiv ℝ w p.val) = -Dbase

end
end Specs.JointGeometry.GEO13_NormalGraph
