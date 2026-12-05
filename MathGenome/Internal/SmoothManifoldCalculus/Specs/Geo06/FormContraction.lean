import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VectorFieldsAsDerivations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch07.Cartan
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.Tensors

/-! First-slot contraction and its fiberwise identities in GEO-06 C04.03. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FormContraction

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.CovectorData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.VectorFieldData
open _root_.SmoothManifolds.BundleOperationsData
open Filter
open scoped Topology

universe u

abbrev contractionValue := @_root_.SmoothManifolds.CartanData.contraction.{u}
abbrev contractionType := type_of% @contractionValue.{u}

abbrev contraction_applyType := Specs.SmoothManifolds.Ch07.Cartan.contraction_applyType.{u}
abbrev contraction_zeroType := Specs.SmoothManifolds.Ch07.Cartan.contraction_zeroType.{u}
abbrev contraction_linearType := Specs.SmoothManifolds.Ch07.Cartan.contraction_linearType.{u}
abbrev contraction_anticommType := Specs.SmoothManifolds.Ch07.Cartan.contraction_anticommType.{u}

def contraction_smoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (X : SmoothField C.tangent) (k : ℕ) (ω : Field S k), IsForm (B k) ω →
      IsForm (B (k - 1)) (contractionValue C X.val k ω)

/-- Each homogeneous power embeds injectively into the exterior algebra.
The formula in that algebra also covers degree zero, with the contraction
of a scalar contributing zero to the product. -/
def contraction_wedgeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (X : Section S)
    (k l : ℕ) (α : Field S k) (β : Field S l) (p : M),
    (↑(contractionValue C X (k + l) (fieldWedge α β) p) :
        ExteriorAlgebra ℝ (CotangentFiber S p)) =
      (contractionValue C X k α p : ExteriorAlgebra ℝ (CotangentFiber S p)) * ↑(β p) +
        (-1 : ℝ) ^ k • ((α p : ExteriorAlgebra ℝ (CotangentFiber S p)) *
          ↑(contractionValue C X l β p))

/-- Select the preimage under the forward differential. The inverse-germ
theorem identifies this with the differential of any local inverse branch
at the image point. -/
def pullbackVectorValue {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N} (f : M → N) (hf : _root_.SmoothManifolds.TensorData.IsLocalDiffeomorphism S T f)
    (Y : Section T) : Section S := by
  classical
  exact fun p =>
    if h : ∃ v, TangentDifferential.differentialValue S T f hf.1 p v = Y (f p) then
      Classical.choose h
    else 0

abbrev pullbackVectorType := type_of% @pullbackVectorValue.{u}

def pullbackVector_relatedType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (f : M → N) (hf : _root_.SmoothManifolds.TensorData.IsLocalDiffeomorphism S T f) (Y : Section T) (p : M),
    TangentDifferential.differentialValue S T f hf.1 p (pullbackVectorValue f hf Y p) = Y (f p)

/-- The value is computed by the actual inverse branch derivative at the image point.
The cast transports the result from the fiber over the inverse image to the fiber over p. -/
def pullbackVector_inverseType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (f : M → N) (hf : _root_.SmoothManifolds.TensorData.IsLocalDiffeomorphism S T f)
    (p : M) (g : N → M)
    (_hg : ManifoldSmoothAt T.smoothStructure.val S.smoothStructure.val g (f p))
    (hgp : g (f p) = p) (_hgf : (g ∘ f) =ᶠ[𝓝 p] id) (_hfg : (f ∘ g) =ᶠ[𝓝 (f p)] id),
    ∃ K : TangentSpace T (f p) →ₗ[ℝ] TangentSpace S (g (f p)),
      IsDifferential T S g (f p) K ∧
      ∀ Y : Section T, pullbackVectorValue f hf Y p =
        cast (congrArg (TangentSpace S) hgp) (K (Y (f p)))

def contraction_pullbackType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (C : CotangentBundle S) (D : CotangentBundle T)
    (f : M → N) (hf : _root_.SmoothManifolds.TensorData.IsLocalDiffeomorphism S T f)
    (Y : Section T) (k : ℕ) (ω : Field T k),
    FormPullback.smoothPullbackValue S T f hf.1 (contractionValue D Y k ω) =
      contractionValue C (pullbackVectorValue f hf Y) k
        (FormPullback.smoothPullbackValue S T f hf.1 ω)

end Specs.Geo06.FormContraction
