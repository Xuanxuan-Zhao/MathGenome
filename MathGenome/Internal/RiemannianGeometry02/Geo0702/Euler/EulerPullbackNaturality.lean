import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerPullbackNaturality
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerGlobalAssembly
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerFrameComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerGlobalAssembly
/-! Naturality of the normalized Euler form for the actual pullback connection. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.EulerPullbackNaturality

universe u v

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open Geo0702.Euler.EulerFrameComparison (ambientField_pullback pullback_comp_equality)
open Geo0702.Euler.PfaffianLocalAlgebra (eulerForm_pullback curvature_pullback)
open Specs.Geo0702.Euler.EulerGlobalAssembly (positiveDomain_coverType)

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra (IsEulerForm globalEulerType SquareForms)
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.TangentData
open SmoothManifolds.FormPullbackData SmoothManifolds.BundleOperationsData
open _root_.Geo0702.FrameData (BundleOrientation)
open _root_.Geo0702.BundleData (IsMetricCompatible)
open P202.ConnectionData P202.PullbackData
open P202.Geometry.PullbackConnections (pullFrame pullback_isPullback frame_rule_of_isPullback)

section Preimage

variable {l : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N] {T : SmoothManifold l b N}
  {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  (f : N → M) (hf : IsSmoothMap T S f) {U : Set M} (hU : IsOpen U)

include hf hU in
private theorem preimageOpen : IsOpen (f ⁻¹' U) :=
  hU.preimage (continuous_iff_continuousAt.mpr (fun q => (hf q).1))

private def preimageMap (p : f ⁻¹' U) : U := ⟨f p.val, p.property⟩

private theorem preimageMap_smooth :
    IsSmoothMap (frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)).manifold
      (frameDomainValue S U hU).manifold (preimageMap f (U := U)) :=
  Geo06.DeRhamCoverExactSequence.open_subset_map_smooth
    (U := ⟨f ⁻¹' U, preimageOpen f hf hU⟩) (V := ⟨U,hU⟩)
    (frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)) (frameDomainValue S U hU)
    f hf (fun _ h => h)

private theorem preimageComp_smooth :
    IsSmoothMap (frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)).manifold S
      (f ∘ Subtype.val) :=
  SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    T.smoothStructure.property.1.1 _ _
    (frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)).smooth_inclusion hf

private theorem preimage_differential (p : f ⁻¹' U) :
    let V := frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)
    let W := frameDomainValue S U hU
    (SmoothManifolds.differential W.manifold S Subtype.val W.smooth_inclusion (preimageMap f p)).comp
      (SmoothManifolds.differential V.manifold W.manifold (preimageMap f)
        (preimageMap_smooth f hf hU) p) =
      (SmoothManifolds.differential T S f hf p.val).comp
        (SmoothManifolds.differential V.manifold T Subtype.val V.smooth_inclusion p) := by
  let V := frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)
  let W := frameDomainValue S U hU
  have h₁ := SmoothManifolds.differential_comp V.manifold W.manifold S (preimageMap f) Subtype.val
    (preimageMap_smooth f hf hU) W.smooth_inclusion p _ _
    (SmoothManifolds.differential_spec _ _ _ (preimageMap_smooth f hf hU) p)
    (SmoothManifolds.differential_spec _ _ _ W.smooth_inclusion (preimageMap f p))
  have h₂ := SmoothManifolds.differential_comp V.manifold T S Subtype.val f V.smooth_inclusion hf p _ _
    (SmoothManifolds.differential_spec _ _ _ V.smooth_inclusion p)
    (SmoothManifolds.differential_spec _ _ _ hf p.val)
  obtain ⟨L, _, hL⟩ := SmoothManifolds.differential_exists V.manifold S _ (preimageComp_smooth f hf hU) p
  exact (hL _ h₁).trans (hL _ h₂).symm

private theorem preimage_connectionMatrix (C : Connection B) (e : LocalFrame B U hU) :
    let P := P202.PullbackData.bundle B T f hf
    letI := P.space.topology
    let D := P202.Geometry.PullbackConnections.pullback B f hf P C
    Matrix.of (fun i j => pullbackValue (preimageMap f) (preimageMap_smooth f hf hU) 1
      (connectionMatrixValue C e i j)) =
    connectionMatrixValue D (pullFrame B f hf P hU e) := by
  let P := P202.PullbackData.bundle B T f hf
  letI := P.space.topology
  let D := P202.Geometry.PullbackConnections.pullback B f hf P C
  let V := frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)
  let W := frameDomainValue S U hU
  let e' := pullFrame B f hf P hU e
  let L := SmoothManifolds.differential V.manifold W.manifold (preimageMap f) (preimageMap_smooth f hf hU)
  have h := frame_rule_of_isPullback B f hf P C D (pullback_isPullback B f hf P C)
    U hU (preimageOpen f hf hU) e e' (fun _ _ => rfl)
  dsimp only
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext p
  apply (exteriorPower.oneEquiv ℝ (CotangentFiber V.manifold p)).injective
  change exteriorPower.oneEquiv ℝ (CotangentFiber V.manifold p)
    (pullbackField V.manifold W.manifold (preimageMap f) L (connectionMatrixValue C e i j).val p) = _
  rw [Geo06.FormPullback.pullback_one_conditional]
  change (exteriorPower.oneEquiv ℝ _ ((exteriorPower.oneEquiv ℝ _).symm
      ((connectionForm C e (preimageMap f p) i j).comp _))).comp _ =
    exteriorPower.oneEquiv ℝ _ ((exteriorPower.oneEquiv ℝ _).symm
      ((connectionForm D e' p i j).comp _))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_assoc,
    preimage_differential f hf hU p]
  apply LinearMap.ext
  intro v
  exact (h p _ i j).symm

private theorem preimage_pullback_square {k : ℕ} (ω : smoothFormValue S k) :
    let V := frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)
    let W := frameDomainValue S U hU
    pullbackValue Subtype.val V.smooth_inclusion k (pullbackValue f hf k ω) =
      pullbackValue (preimageMap f) (preimageMap_smooth f hf hU) k
        (pullbackValue Subtype.val W.smooth_inclusion k ω) := by
  let V := frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)
  let W := frameDomainValue S U hU
  exact (pullback_comp_equality Subtype.val f V.smooth_inclusion hf (preimageComp_smooth f hf hU) k ω).trans
    (pullback_comp_equality (preimageMap f) Subtype.val (preimageMap_smooth f hf hU) W.smooth_inclusion
      (preimageComp_smooth f hf hU) k ω).symm

private theorem preimage_euler_expression {m : ℕ}
    {ι : Type v} {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (C : Connection B) (e : LocalFrame B U hU) :
    let P := P202.PullbackData.bundle B T f hf
    letI := P.space.topology
    let D := P202.Geometry.PullbackConnections.pullback B f hf P C
    pullbackValue (preimageMap f) (preimageMap_smooth f hf hU) (2*m)
        (eulerFormValue (curvatureMatrixValue (connectionMatrixValue C e))) =
      eulerFormValue (curvatureMatrixValue (connectionMatrixValue D (pullFrame B f hf P hU e))) := by
  let F := preimageMap f (U := U)
  let hF := preimageMap_smooth f hf hU
  let W := frameDomainValue S U hU
  let V := frameDomainValue T (f ⁻¹' U) (preimageOpen f hf hU)
  let A : SquareForms W.manifold (2*m) 1 := connectionMatrixValue C e
  let A' : SquareForms V.manifold (2*m) 1 :=
    Matrix.of fun i j => pullbackValue F hF 1 (A i j)
  have hCurv : (Matrix.of fun i j => pullbackValue F hF 2 (curvatureMatrixValue A i j)) =
      curvatureMatrixValue A' := curvature_pullback F hF A
  have hEuler := eulerForm_pullback F hF (curvatureMatrixValue A)
  have hLocal := preimage_connectionMatrix f hf hU C e
  dsimp only
  exact hEuler.trans ((congrArg (eulerFormValue (S := V.manifold) (m := m)) hCurv).trans
    (congrArg (fun A : SquareForms V.manifold (2*m) 1 =>
        eulerFormValue (curvatureMatrixValue A)) hLocal))

end Preimage

section Detection

variable {l : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold l b N}

private theorem eq_at_of_restriction_eq {V : TopologicalSpace.Opens N}
    (O : _root_.Specs.Geo06.DeRhamComplex.OpenSubset T V V.isOpen)
    {k : ℕ} (α β : smoothFormValue T k)
    (h : pullbackValue Subtype.val O.smooth_inclusion k α =
      pullbackValue Subtype.val O.smooth_inclusion k β) (q : V) :
    α.val q.val = β.val q.val := by
  have ha := ambientField_pullback O α
  have hb := ambientField_pullback O β
  rw [h, hb] at ha
  exact congrFun ha.symm q

end Detection

/-- Naturality follows from the local pullback formulas and the cover by
positive orthonormal frames. -/
theorem naturalEuler_conditional
    (assemble : globalEulerType.{u,v}) (cover : positiveDomain_coverType.{u,v}) :
    Specs.Geo0702.Euler.EulerPullbackNaturality.naturalEulerType.{u,v} := by
  intro n l a b M N _ _ S T m ι E _ _ _ B hm g o C hC f hf
  let P := P202.PullbackData.bundle B T f hf
  letI := P.space.topology
  let D := P202.Geometry.PullbackConnections.pullback B f hf P C
  dsimp only
  intro g' o' hD hg ho ω hω
  obtain ⟨η, hη, _⟩ :=
    @assemble l b N _ T m ι (fun q => E (f q)) _ _ P.space.topology P.space.bundle hm g' o' D hD
  let α : smoothFormValue T (2*m) := pullbackValue f hf (2*m) ω
  have hηEuler : IsEulerForm hm g' o' D hD η := hη.1
  change IsEulerForm hm g' o' D hD α
  have he : η = α := by
    apply Subtype.ext
    funext q
    obtain ⟨i, hi⟩ := cover g o (f q)
    let U : Set M := i.1
    let hU : IsOpen U := i.1.isOpen
    let e : LocalFrame B U hU := i.2.val
    let e' := pullFrame B f hf P hU e
    let hV := preimageOpen f hf hU
    let V := frameDomainValue T (f ⁻¹' U) hV
    let W := frameDomainValue S U hU
    have he' : isPositiveOrthonormalValue g' o' e' := by
      intro p
      change ((∀ i j, g'.form p.val (e.basis ⟨f p.val, p.property⟩ i)
        (e.basis ⟨f p.val, p.property⟩ j) = if i = j then 1 else 0) ∧
        (e.basis ⟨f p.val, p.property⟩).orientation = o'.fiber p.val)
      rw [hg p.val, ho p.val]
      exact i.2.property ⟨f p.val, p.property⟩
    have hsrc : pullbackValue Subtype.val W.smooth_inclusion (2*m) ω =
        eulerFormValue (curvatureMatrixValue (connectionMatrixValue C e)) :=
      hω U hU e i.2.property
    have htgt : pullbackValue Subtype.val V.smooth_inclusion (2*m) η =
        eulerFormValue (curvatureMatrixValue (connectionMatrixValue D e')) :=
      hηEuler (f ⁻¹' U) hV e' he'
    let F := preimageMap f (U := U)
    let hF := preimageMap_smooth f hf hU
    have hp : pullbackValue Subtype.val V.smooth_inclusion (2*m) α =
        pullbackValue F hF (2*m) (pullbackValue Subtype.val W.smooth_inclusion (2*m) ω) :=
      preimage_pullback_square f hf hU ω
    have hl : pullbackValue Subtype.val V.smooth_inclusion (2*m) α =
        eulerFormValue (curvatureMatrixValue (connectionMatrixValue D e')) := by
      rw [hp, hsrc]
      exact preimage_euler_expression f hf hU C e
    exact eq_at_of_restriction_eq (V := ⟨f ⁻¹' U, hV⟩) V η α (htgt.trans hl.symm) ⟨q, hi⟩
  exact he ▸ hηEuler

end Geo0702.Euler.EulerPullbackNaturality

universe v8_closure_40977d3599fc81a9_u0 v8_closure_40977d3599fc81a9_u1
theorem _root_.«Geo0702».«Euler».«EulerPullbackNaturality».«naturalEuler» : _root_.«Specs».«Geo0702».«Euler».«EulerPullbackNaturality».«naturalEulerType».{v8_closure_40977d3599fc81a9_u0, v8_closure_40977d3599fc81a9_u1} :=
  @_root_.«Geo0702».«Euler».«EulerPullbackNaturality».«naturalEuler_conditional».{v8_closure_40977d3599fc81a9_u0, v8_closure_40977d3599fc81a9_u1} (@_root_.«Geo0702».«Euler».«EulerGlobalAssembly».«globalEuler».{v8_closure_40977d3599fc81a9_u0, v8_closure_40977d3599fc81a9_u1}) (@_root_.«Geo0702».«Euler».«EulerGlobalAssembly».«positiveDomain_cover».{v8_closure_40977d3599fc81a9_u0, v8_closure_40977d3599fc81a9_u1})
