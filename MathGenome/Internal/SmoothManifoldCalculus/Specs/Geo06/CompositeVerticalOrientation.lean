import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleOperations

/-! Quotient-first determinant orientations for smooth exact sequences. -/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open scoped TensorProduct
open Bundle

namespace Specs.Geo06.CompositeVerticalOrientation

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.OrientationData
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.TangentDifferential (differentialValue)

universe u

/-- The determinant map wedges any lifts of the quotient tuple before the
images of the kernel tuple. -/
def IsQuotientFirstDeterminant {K L Q : Type u}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]
    [AddCommGroup Q] [Module ℝ Q] {r s : ℕ}
    (i : K →ₗ[ℝ] L) (j : L →ₗ[ℝ] Q)
    (D : ((⋀[ℝ]^s Q) ⊗[ℝ] (⋀[ℝ]^r K)) ≃ₗ[ℝ] (⋀[ℝ]^(s + r) L)) : Prop :=
  ∀ (v : Fin s → Q) (w : Fin r → K) (lift : Fin s → L),
    (∀ l, j (lift l) = v l) →
    D (exteriorPower.ιMulti ℝ s v ⊗ₜ[ℝ] exteriorPower.ιMulti ℝ r w) =
      exteriorPower.ιMulti ℝ (s + r) (Fin.append lift (fun l => i (w l)))

abbrev IsQuotientFirstDeterminantType := type_of% @IsQuotientFirstDeterminant
abbrev IsQuotientFirstDeterminantValue := @IsQuotientFirstDeterminant

/-- A ray field in the top exterior powers is smooth when its coordinates
in each of the given bundle trivializations are locally constant. -/
def IsSmoothDeterminantRay
    {m r : ℕ} {a : ModelKind} {E ι : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {K : E → Type u}
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℝ (K x)]
    [TopologicalSpace (TotalSpace (Euclidean r) K)]
    (V : SmoothVectorBundle S r ι K)
    (o : ∀ x, Module.Ray ℝ (⋀[ℝ]^r (K x))) : Prop :=
  ∀ j, IsLocallyConstant (fun x : V.baseSet j =>
    letI := V.linear j
    Module.Ray.map (exteriorEquiv r ((V.trivialization j).linearEquivAt ℝ x.val
      ((V.trivialization_baseSet j).symm ▸ x.property))) (o x.val))

abbrev IsSmoothDeterminantRayType := type_of% @IsSmoothDeterminantRay
abbrev IsSmoothDeterminantRayValue := @IsSmoothDeterminantRay

/-- An exact sequence of smooth bundles inherits the quotient-first ray.
Rank comparison and the determinant isomorphism are asserted at each
base point, so the construction also applies over an empty base. -/
def orient_exact_sumType : Prop :=
  ∀ {m r s t : ℕ} {a : ModelKind} {E ι κ τ : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {Q K L : E → Type u}
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℝ (Q x)]
    [∀ x, AddCommGroup (K x)] [∀ x, Module ℝ (K x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)]
    [TopologicalSpace (TotalSpace (Euclidean s) Q)]
    [TopologicalSpace (TotalSpace (Euclidean r) K)]
    [TopologicalSpace (TotalSpace (Euclidean t) L)]
    (Vq : SmoothVectorBundle S s ι Q) (Vk : SmoothVectorBundle S r κ K)
    (Vl : SmoothVectorBundle S t τ L)
    (i : SmoothBundleMorphism Vk Vl) (j : SmoothBundleMorphism Vl Vq),
    (∀ x, Function.Injective (i.linearMap x) ∧
      LinearMap.range (i.linearMap x) = LinearMap.ker (j.linearMap x) ∧
      Function.Surjective (j.linearMap x)) →
    ∀ (oq : ∀ x, Module.Ray ℝ (⋀[ℝ]^s (Q x)))
      (ok : ∀ x, Module.Ray ℝ (⋀[ℝ]^r (K x))),
    IsSmoothDeterminantRay Vq oq → IsSmoothDeterminantRay Vk ok →
    ∃ o : ∀ x, Module.Ray ℝ (⋀[ℝ]^t (L x)), IsSmoothDeterminantRay Vl o ∧
      ∀ x, ∃ (h : s + r = t)
        (D : ((⋀[ℝ]^s (Q x)) ⊗[ℝ] (⋀[ℝ]^r (K x))) ≃ₗ[ℝ]
          (⋀[ℝ]^(s + r) (L x))),
        IsQuotientFirstDeterminant (i.linearMap x) (j.linearMap x) D ∧
        ∀ v w, IsPositive (oq x) v → IsPositive (ok x) w →
          IsPositive (o x) (cast (congrArg (fun k => ↥(⋀[ℝ]^k (L x))) h) (D (v ⊗ₜ[ℝ] w)))

/-- The smooth orientation is on the actual composite vertical kernel.
Positive representatives in degree zero are signed vectors of the
zeroth exterior power, just as in the other degrees. -/
def composite_orientationType : Prop :=
  ∀ {m n d : ℕ} {a b c : ModelKind} {E B C : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {U : SmoothManifold d c C}
    {p : E → B} {q : B → C}
    {hp : IsSmoothMap S T p} {hq : IsSmoothMap T U q}
    {hqp : IsSmoothMap S U (q ∘ p)}
    {Vp : VerticalTangentBundle S T p hp} {Vq : VerticalTangentBundle T U q hq}
    {Vqp : VerticalTangentBundle S U (q ∘ p) hqp},
    letI := Vp.space.topology
    letI := Vq.space.topology
    letI := Vqp.space.topology
    ∀ (P : PullbackBundle Vq.space.bundle S p),
    letI := P.space.topology
    ∀ (i : SmoothBundleMorphism Vp.space.bundle Vqp.space.bundle)
      (j : SmoothBundleMorphism Vqp.space.bundle P.space.bundle),
    (∀ x, Function.Injective (i.linearMap x) ∧
      LinearMap.range (i.linearMap x) = LinearMap.ker (j.linearMap x) ∧
      Function.Surjective (j.linearMap x)) →
    (∀ x v, (i.linearMap x v).val = v.val) →
    (∀ x w, (j.linearMap x w).val = differentialValue S T p hp x w.val) →
    ∀ (op : VerticalOrientation Vp) (oq : VerticalOrientation Vq),
    ∃ o : VerticalOrientation Vqp,
      ∀ x : E, ∃ (h : (n - d) + (m - n) = m - d)
        (D : ((⋀[ℝ]^(n - d) ↥(verticalSpace T U q hq (p x))) ⊗[ℝ]
          (⋀[ℝ]^(m - n) ↥(verticalSpace S T p hp x))) ≃ₗ[ℝ]
          (⋀[ℝ]^((n - d) + (m - n)) ↥(verticalSpace S U (q ∘ p) hqp x))),
        IsQuotientFirstDeterminant (i.linearMap x) (j.linearMap x) D ∧
        ∀ v w, IsPositive (oq.val (p x)) v → IsPositive (op.val x) w →
          IsPositive (o.val x) (cast (congrArg
            (fun k => ↥(⋀[ℝ]^k ↥(verticalSpace S U (q ∘ p) hqp x))) h) (D (v ⊗ₜ[ℝ] w)))

end Specs.Geo06.CompositeVerticalOrientation
