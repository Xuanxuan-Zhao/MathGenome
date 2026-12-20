import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.FormData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.RoughLaplacian

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Curvature.FormAdjoint

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.BoundaryData
open _root_.SmoothManifolds.ModelData (sectionSupport)
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.RicciData (IsOrthonormalBasis)
open Specs.Geo0702.Curvature.FormData
open MeasureTheory
open scoped BigOperators

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

def wedgeCovector (p : M) (k : ℕ) (η : Module.Dual ℝ (TangentSpace S p))
    (ω : Fiber (S := S) p k) : Fiber (S := S) p (k + 1) :=
  Eq.ndrec (motive := fun d => Fiber (S := S) p d)
    (exteriorPower.wedge ℝ _ 1 k ((exteriorPower.oneEquiv ℝ _).symm η) ω)
    (Nat.add_comm 1 k)

/-- The exterior derivative is the alternation of the torsion-free covariant derivative. -/
def ExteriorAlternation : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)), IsLeviCivita g L →
    ∀ (k : ℕ) (α : FormValue S k) (p : M)
      (b : Module.Basis (Fin n) ℝ (TangentSpace S p)),
      (exteriorDerivativeValue S k α).val p =
        ∑ i, wedgeCovector p k (b.dualBasis i) (covariantAtValue L α p (b i))

/-- Wedge multiplication by the metric dual covector is adjoint to insertion. -/
def WedgeInsertionAdjoint : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (p : M) (k : ℕ) (v : TangentSpace S p)
    (α : Fiber (S := S) p k) (β : Fiber (S := S) p (k+1)),
    formPairingValue g p (k+1) (wedgeCovector p k (P202.ScalarData.musical g p v) α) β =
      formPairingValue g p k α (insertValue p k v β)

/-- Formal adjunction for compact interior tests between degrees zero and one
and between degrees one and two. If the target degree exceeds the tangent
dimension, the identity also holds because both integrands vanish. -/
def ExteriorFormalAdjoint : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)), IsLeviCivita g L →
    ∀ (k : ℕ), (k ≤ 1 ∨ n ≤ k) → ∀ (α : FormValue S k) (β : FormValue S (k+1)),
      IsCompact (sectionSupport α.val ∩ sectionSupport β.val) →
      sectionSupport α.val ∩ sectionSupport β.val ⊆ (intrinsicBoundary S)ᶜ →
      letI : MeasurableSpace M := borel M
      let f := fun p => formPairingValue g p (k+1) ((exteriorDerivativeValue S k α).val p) (β.val p)
      let h := fun p => formPairingValue g p k (α.val p) ((codifferentialValue g L k β).val p)
      Integrable f (Specs.Geo0702.Core.Volume.measureValue g) ∧
        Integrable h (Specs.Geo0702.Core.Volume.measureValue g) ∧
        (∫ p, f p ∂Specs.Geo0702.Core.Volume.measureValue g) =
          ∫ p, h p ∂Specs.Geo0702.Core.Volume.measureValue g

/-- On functions, the nonnegative Hodge Laplacian has the opposite sign to div grad. -/
def CodifferentialDifferential : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)), IsLeviCivita g L →
    ∀ (f : GlobalSmooth S) (p : M),
      evaluationEquiv p 0 ((codifferentialValue g L 0
        (exteriorDerivativeValue S 0
          ⟨_root_.SmoothManifolds.FormPullbackData.scalarField S f.val,
            ((Specs.Geo0702.Euler.ExteriorCalculus.canonicalCalculusValue S).val.mem_forms 0 _).2
              (_root_.SmoothManifolds.ExteriorDerivativeResults.scalarField_form
                (Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue S)
                (Specs.Geo0702.Euler.ExteriorCalculus.formBundleValue S 0)
                f.val ((_root_.SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property))⟩)).val p)
        Fin.elim0 = -scalarLaplacianValue g L f p

/-- The one-form rough Laplacian is minus the covariant trace in any orthonormal frame. -/
def RoughOneFormTrace : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (α : CovectorSection S) (p : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) (e : Fin n → Field S),
    IsOrthonormalBasis g p b → (∀ i, (e i).val p = b i) →
    roughOneFormValue g L α p =
      -∑ i, (((dualConnectionValue L).cov (e i) ((dualConnectionValue L).cov (e i) α)).val p -
        ((dualConnectionValue L).cov (L.cov (e i) (e i)) α).val p)

end Specs.Geo0702.Curvature.FormAdjoint
