import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Exterior

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.FormSymbols
open Geometry Forms Exterior
variable {M : Manifold} {x : M} {K : Type} [RCLike K]

/-- Totality on the indicated fibers, injectivity in degree zero, and
equality of kernel and image in every positive degree. -/
def Exact (θ : Tangent M x →ₗ[ℝ] K) (V : Type) [AddCommGroup V] [Module K V]
    (P : ∀ q, Alt K V x q → Prop) : Prop :=
  (∀ q α, P q α → ∃! β, P (q+1) β ∧ ExteriorMultiply θ α β) ∧
  (∀ α, P 0 α → ExteriorMultiply θ α 0 → α = 0) ∧
  ∀ q α, P (q+1) α → (ExteriorMultiply θ α 0 ↔ ∃ δ, P q δ ∧ ExteriorMultiply θ δ α)

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local instance comm : @SMulCommClass ℝ ℂ V
    (Module.restrictScalars ℝ ℂ V).toSMul _ :=
  ⟨fun r k v => smul_comm (algebraMap ℝ ℂ r) k v⟩

def ofType (A : ComplexAtlas M) (p q : ℕ) (α : Alt ℂ (Alt ℂ V x p) x q) : Prop :=
  ∀ v u,
    (∀ i, α (Function.update v i (complexStructure A x (v i))) u =
      (-Complex.I) • (@id V (α v u))) ∧
    (∀ j, α v (Function.update u j (complexStructure A x (u j))) =
      Complex.I • (@id V (α v u)))

def dolExact (A : ComplexAtlas M) {E : SmoothBundle M ℂ} (_H : HolomorphicBundle A E)
    (p : ℕ) (ξ : Cotangent M x) :=
  Exact (Complex.I • antiPart A ξ) (Alt ℂ (E.fiber x) x p) (ofType A p)

def realPhase (ξ : Cotangent M x) : Prop :=
    ∃ f : M → ℝ, ScalarOn M Set.univ f ∧ f x = 0 ∧
      (∀ v, @id ℝ (mfderiv M.model 𝓘(ℝ, ℝ) f x v) = ξ v) ∧
      (∀ {k} (a : ScalarForm M ℝ k) b, SmoothScalar a → DeRham (fun y => f y • a y) b →
        ExteriorMultiply ξ (a x) (b x)) ∧
      ∀ {E : SmoothBundle M ℝ} (D : E.Connection) {k} (a : BundleForm E k) b,
        SmoothForm a → CovariantExterior D (fun y => f y • a y) b →
          ExteriorMultiply ξ (a x) (b x)

def dolPhase : Prop :=
  ∀ {N : Manifold} {y : N} {ξ : Cotangent N y} {f : N → ℂ}, Phase f ξ →
    ∀ {A : ComplexAtlas N} {E : SmoothBundle N ℂ} (H : HolomorphicBundle A E)
      {p q : ℕ} (α : BiForm E p q) (β : BiForm E p (q+1)),
    Dolbeault H (fun z => f z • α z) β → SmoothBiForm A α →
    ofType (V := E.fiber y) (x := y) A p q (α y) ∧
    ExteriorMultiply (V := Alt ℂ (E.fiber y) y p) (Complex.I • antiPart A ξ) (α y) (β y)

end IndexGeometry.GEO12.FormSymbols

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Forms
open _root_.IndexGeometry.GEO12.FormSymbols

def resultC01_03 : Prop :=
  Exterior.scalarSquare ∧ Exterior.flatSquare ∧ Exterior.dolbeaultSquare ∧
  Exterior.phases ∧ Exterior.scalarSymbol ∧ Exterior.flatSymbol ∧ dolPhase ∧
  ∀ {M : Manifold}, Closed M → ∀ (x : M) (ξ : Cotangent M x), ξ ≠ 0 →
    let θ := Complex.I • Complex.ofRealCLM.toLinearMap.comp ξ
    Exact θ ℂ (fun _ _ => True) ∧
    (∀ {E : SmoothBundle M ℂ} (D : E.Connection), Flat D →
      Exact θ (E.fiber x) (fun _ _ => True)) ∧
    realPhase ξ ∧ Exact ξ ℝ (fun _ _ => True) ∧
    (∀ {E : SmoothBundle M ℝ} (D : E.Connection), Flat D →
      Exact ξ (E.fiber x) (fun _ _ => True) ∧
      Exact θ (Fin E.rank → ℂ) (fun _ _ => True)) ∧
    ∀ (A : ComplexAtlas M), antiPart A ξ ≠ 0 ∧
      ∀ p, dolExact A (trivialHolomorphic A) p ξ ∧
        ∀ {E : SmoothBundle M ℂ} (H : HolomorphicBundle A E), dolExact A H p ξ
end Specs.IndexGeometry.GEO12
