import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration

/-! Smooth parameter dependence of integration on a fixed compact oriented
fiber in D04.05. -/

set_option autoImplicit false
open scoped ContDiff

namespace Specs.Geo06.CompactFiberParameterIntegrals

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.FormPullbackData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.OrientedIntegration (integralValue)
open Set

universe u

/-- Joint local ambient extensions of the top coefficients yield local ambient
extensions of the oriented integral, even for an arbitrary parameter subset
and a fiber with boundary. -/
def compact_top_form_integral_local_extensionType : Prop :=
  ∀ {m n : ℕ} {a : ModelKind} {F : Type u} [TopologicalSpace F] [CompactSpace F]
    (S : SmoothManifold n a F) (q : Orientation S) (D : Set (Euclidean m))
    (ξ : D → CompactTopForm S),
    (∀ (K : FiberCoordinates S) (c : ModelChart n a F) (hc : c ∈ S.smoothStructure.val)
      (t : D) (p : c.source),
      ∃ W : Set (Euclidean m × Euclidean n),
        IsOpen W ∧ (t.val, (c p.val).val) ∈ W ∧
        ∃ g : Euclidean m × Euclidean n → ℝ, ContDiffOn ℝ ∞ g W ∧
          ∀ (s : D) (z : c.source), (s.val, (c z.val).val) ∈ W →
            g (s.val, (c z.val).val) = topCoefficient K c hc z.val z.property (ξ s).field) →
    ∀ t : D, HasLocalContDiffExtensionAt ⊤ Subtype.val (fun s => integralValue q (ξ s)) t

end Specs.Geo06.CompactFiberParameterIntegrals
