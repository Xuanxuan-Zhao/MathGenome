import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ProductIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductOrientations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompositeFiberContraction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberIntegralBaseChange
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompositeVerticalOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.LocalPoincareLemma
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.Submodule.Equiv

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace Geo0702.ProductIntegration

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.OrientationProductData
  _root_.SmoothManifolds.BoundaryOrientationData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.VerticalBundle (VerticalTangentBundle)
open Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.ClosedFiberIntegration (IsClosedFiberSubmersion IsBaseFirstOrientation)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.ProductIntegration
open Set

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

open private product_boundary from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
open private smoothConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces

universe u

variable {d : ℕ} {a b : ModelKind} {M : Type u} [tM : TopologicalSpace M]
  {S : SmoothManifold d a M} {P : SmoothManifold (d+d) b (M × M)}

private theorem product_boundary_empty (hS : intrinsicBoundary S = ∅)
    (hP : IsOrdinaryProduct S S P) : intrinsicBoundary P = ∅ := by
  rcases hP.2 with ⟨_, rfl, F, _, _, C, _, hmax, hnormal⟩ | ⟨_, _, rfl, _⟩
  · rw [product_boundary S F C hnormal P hmax, hS, empty_prod]
  · exact Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean P

theorem properSubmersion : ProperSubmersion.{u} := by
  intro d a b M _ S P hclosed hP
  change IsCompact (univ : Set M) ∧ intrinsicBoundary S = ∅ at hclosed
  refine ⟨product_boundary_empty hclosed.2 hP, hclosed.2, ?_, ?_, fun y => ⟨(y,y), rfl⟩⟩
  · intro x
    obtain ⟨E, hE⟩ := Geo06.ProductTangentSpaces.differential_product S S P hP x
    apply (Geo06.ManifoldMapClasses.smooth_tangent_invariants P S Prod.fst hP.1.1 x).2.2.mpr
    intro v
    obtain ⟨w, hw⟩ := E.surjective (v, 0)
    refine ⟨w, ?_⟩
    change Prod.fst (((differentialValue P S Prod.fst hP.1.1 x).prod
      (differentialValue P S Prod.snd hP.1.2.1 x)) w) = v
    rw [← hE]
    exact congrArg Prod.fst hw
  · intro K hK
    have he : Prod.fst ⁻¹' K = K ×ˢ (univ : Set M) := by ext x; simp
    rw [he]
    exact hK.prod hclosed.1

theorem fiberIdentification : FiberIdentification.{u} := by
  intro d a b M _ S P hP V y G
  constructor
  · apply (G.smoothness S (fun z => (⟨(y,z), rfl⟩ : fiber Prod.fst y))).mpr
    apply (hP.1.2.2 S (fun z => (y,z))).mpr
    exact ⟨smoothConstant S S y, Geo06.ManifoldMaps.manifoldContDiff_id _ _
      S.smoothStructure.property.1⟩
  · intro z
    exact SmoothManifolds.manifoldContDiffAt_comp P.smoothStructure.property.1.1
      (G.tangent.inclusion_smooth z) (hP.1.2.1 z.val)

/-- The exact projection fiber, with its inherited smooth structure, is
diffeomorphic to the second factor by restriction of the second projection. -/
def fiberDiffeomorph (hP : IsOrdinaryProduct S S P)
    {V : Vertical hP} (y : M) (G : FiberGeometry V y) :
    Diffeomorph S.smoothStructure.val G.manifold.smoothStructure.val :=
  ⟨{ toFun := fun z => ⟨(y,z), rfl⟩
     invFun := fun z => z.val.2
     left_inv := fun _ => rfl
     right_inv := fun z => Subtype.ext (Prod.ext z.property.symm rfl) },
   (fiberIdentification hP y G).1, (fiberIdentification hP y G).2⟩


theorem compact_support {e : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    {R : SmoothManifold e c X} {k : ℕ} (h : IsCompact (univ : Set X))
    (ω : Field R k) : IsCompact (sectionSupport ω) :=
  h.of_isClosed_subset isClosed_closure (subset_univ _)

open Specs.Geo06.CompactFormComplex (compactFormsValue)
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)

open private regular_change_cotangent from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompositeFiberContraction

private theorem sameSmoothForms {n : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    {R : SmoothManifold n c X} {C D : CotangentBundle R}
    {A : ∀ k, FormBundle C k} {B : ∀ k, FormBundle D k}
    (K : CanonicalCalculus C A) (J : CanonicalCalculus D B) (k : ℕ) :
    K.val.forms k = J.val.forms k := by
  ext ω
  rw [K.val.mem_forms, J.val.mem_forms,
    Geo06.DifferentialForms.smooth_iff_regular C k (A k) ω,
    Geo06.DifferentialForms.smooth_iff_regular D k (B k) ω]
  exact ⟨regular_change_cotangent C D, regular_change_cotangent D C⟩

private def compactify {n : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    {R : SmoothManifold n c X} {C : CotangentBundle R}
    {A : ∀ k, FormBundle C k} (K : CanonicalCalculus C A)
    (h : IsCompact (univ : Set X)) (k : ℕ) :
    K.val.forms k →ₗ[ℝ] compactFormsValue K k :=
  LinearMap.codRestrict _ LinearMap.id (fun ω => compact_support h ω.val)

private def formsAt {n : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    {R : SmoothManifold n c X} (C : CotangentBundle R) (k : ℕ) : FormBundle C k :=
  (Geo06.DifferentialForms.exists_formBundle C k).choose

private theorem pushforward_shifted (hP : IsOrdinaryProduct S S P)
    {V : Vertical hP} (q : VerticalOrientation V)
    (H : IsClosedFiberSubmersion P S Prod.fst) (hM : IsCompact (univ : Set M)) (l : ℕ) :
    ∃ F : smoothFormValue P (l+((d+d)-d)) →ₗ[ℝ] smoothFormValue S l,
      ∀ ω, (F ω).val = fiberIntegralInDegree q ω.val := by
  let r := (d+d)-d
  let K := Geo06.DeRhamComplex.canonicalCalculus V.source (formsAt V.source)
  let J := Geo06.DeRhamComplex.canonicalCalculus V.target (formsAt V.target)
  obtain ⟨F, hF⟩ := Geo06.ClosedFiberIntegration.compact_fiber_integral q H K J l
  have hp : IsCompact (univ : Set (M × M)) := by
    simpa only [univ_prod_univ] using hM.prod hM
  let i := (LinearEquiv.ofEq _ _ (sameSmoothForms (canonicalCalculusValue P) K (l+r))).toLinearMap
  let j := (LinearEquiv.ofEq _ _ (sameSmoothForms J (canonicalCalculusValue S) l)).toLinearMap
  refine ⟨j.comp ((compactFormsValue J l).subtype.comp
    (F.comp ((compactify K hp (l+r)).comp i))), ?_⟩
  intro ω
  exact hF ((compactify K hp (l+r)) (i ω))

private def regradeLinear {n k l : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] (R : SmoothManifold n c X) (h : k = l) :
    smoothFormValue R k ≃ₗ[ℝ] smoothFormValue R l := by
  subst l
  exact LinearEquiv.refl ℝ _

private theorem regradeLinear_val {n k l : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] (R : SmoothManifold n c X) (h : k = l)
    (ω : smoothFormValue R k) :
    ((regradeLinear R h) ω).val = cast (congrArg (Field R) h) ω.val := by
  subst l
  rfl

/-- The pushforward on all smooth forms of degree l+d. Compactness makes the
compact-support restriction automatic on both manifolds. -/
theorem pushforwardForms (hP : IsOrdinaryProduct S S P)
    {V : Vertical hP} (q : VerticalOrientation V)
    (H : IsClosedFiberSubmersion P S Prod.fst) (hM : IsCompact (univ : Set M)) (l : ℕ) :
    ∃ F : smoothFormValue P (l+d) →ₗ[ℝ] smoothFormValue S l,
      ∀ ω, (F ω).val = fiberIntegralInDegree q
        (cast (congrArg (Field P) (congrArg (l + ·) (projectionRank d)).symm) ω.val) := by
  have eqDegree : l+d = l+((d+d)-d) := (congrArg (l + ·) (projectionRank d)).symm
  let E := regradeLinear P eqDegree
  obtain ⟨F, hF⟩ := pushforward_shifted hP q H hM l
  refine ⟨F.comp E.toLinearMap, fun ω => ?_⟩
  change (F (E ω)).val = _
  exact (hF (E ω)).trans (congrArg (fiberIntegralInDegree q) (regradeLinear_val P eqDegree ω))


open Specs.Geo06.VerticalBundle (verticalSpace)
private theorem vertical_snd_bijective (hP : IsOrdinaryProduct S S P) (x : M × M) :
    Function.Bijective ((differentialValue P S Prod.snd hP.1.2.1 x).comp
      (verticalSpace P S Prod.fst hP.1.1 x).subtype) := by
  obtain ⟨E, hE⟩ := Geo06.ProductTangentSpaces.differential_product S S P hP x
  constructor
  · intro v w h
    apply Subtype.ext
    apply E.injective
    apply Prod.ext
    · change (E.toLinearMap v.val).1 = (E.toLinearMap w.val).1
      rw [hE]
      exact (LinearMap.mem_ker.mp v.property).trans (LinearMap.mem_ker.mp w.property).symm
    · change (E.toLinearMap v.val).2 = (E.toLinearMap w.val).2
      rw [hE]
      exact h
  · intro v
    obtain ⟨w, hw⟩ := E.surjective (0,v)
    have hxy : ((differentialValue P S Prod.fst hP.1.1 x).prod
        (differentialValue P S Prod.snd hP.1.2.1 x)) w = (0,v) := by
      rw [← hE]
      exact hw
    exact ⟨⟨w, LinearMap.mem_ker.mpr (congrArg Prod.fst hxy)⟩, congrArg Prod.snd hxy⟩

private def vertical_snd (hP : IsOrdinaryProduct S S P) (x : M × M) :
    ↥(verticalSpace P S Prod.fst hP.1.1 x) ≃ₗ[ℝ] TangentSpace S x.2 :=
  LinearEquiv.ofBijective ((differentialValue P S Prod.snd hP.1.2.1 x).comp
    (verticalSpace P S Prod.fst hP.1.1 x).subtype) (vertical_snd_bijective hP x)

section Cohomology

open _root_.SmoothManifolds.DeRhamData (Calculus)

variable {n m : ℕ} {a b : ModelKind} {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y]
  {R : SmoothManifold n a X} {T : SmoothManifold m b Y}
  {C : CotangentBundle R} {D : CotangentBundle T}
  {A : ∀ k, FormBundle C k} {B : ∀ k, FormBundle D k}

private def formDegreeCast (K : Calculus C A) {i j : ℕ} (h : i = j)
    (ω : K.forms i) : K.forms j :=
  cast (congrArg (fun k => ↥(K.forms k)) h) ω

private theorem formDegreeCast_zero (K : Calculus C A) {i j : ℕ} (h : i = j) :
    formDegreeCast K h (0 : K.forms i) = 0 := by
  subst j
  rfl

private theorem exact_as_derivative (K : Calculus C A) {k j : ℕ} (h : k+1 = j)
    {ω : K.forms j} (hω : ω ∈ K.exact j) :
    ∃ η : K.forms k, formDegreeCast K h (K.d k η) = ω := by
  subst j
  exact hω

/-- A degree-lowering map on forms that commutes with the differential and
kills derivatives at the rank threshold induces the corresponding map on
the quotient of closed forms by exact forms. -/
theorem quotient_pushforward (K : Calculus C A) (J : Calculus D B)
    {r : ℕ} (hr : 0 < r)
    (F : ∀ l, K.forms (l+r) →ₗ[ℝ] J.forms l)
    (comm : ∀ l (ω : K.forms (l+r)),
      F (l+1) (formDegreeCast K (Nat.add_right_comm l r 1) (K.d (l+r) ω)) =
        J.d l (F l ω))
    (edge : ∀ k, ∀ h : k+1 = 0+r, ∀ ω : K.forms k,
      F 0 (formDegreeCast K h (K.d k ω)) = 0) :
    ∃ Q : ∀ l, K.Cohomology (l+r) →ₗ[ℝ] J.Cohomology l,
      ∀ l (ω : K.closed (l+r)) (hω : F l ω.val ∈ J.closed l),
        Q l (K.classOf (l+r) ω) = J.classOf l ⟨F l ω.val, hω⟩ := by
  let G (l : ℕ) : K.closed (l+r) →ₗ[ℝ] J.closed l :=
    ((F l).comp (K.closed (l+r)).subtype).codRestrict (J.closed l) (fun ω => by
      change J.d l (F l ω.val) = 0
      rw [← comm l, (show K.d (l+r) ω.val = 0 from ω.property),
        formDegreeCast_zero, map_zero])
  have hG (l : ℕ) : K.boundaries (l+r) ≤ (J.boundaries l).comap (G l) := by
    intro ω hω
    change ω.val ∈ K.exact (l+r) at hω
    change F l ω.val ∈ J.exact l
    cases l with
    | zero =>
        obtain ⟨η, hη⟩ := exact_as_derivative K (k := r-1) (by omega) hω
        rw [← hη, edge]
        exact (J.exact 0).zero_mem
    | succ l =>
        obtain ⟨η, hη⟩ := exact_as_derivative K (Nat.add_right_comm l r 1) hω
        rw [← hη, comm]
        exact LinearMap.mem_range_self _ _
  refine ⟨fun l => (K.boundaries (l+r)).mapQ (J.boundaries l) (G l) (hG l), ?_⟩
  intro l ω hω
  rfl

end Cohomology

section Formulas

open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.ClosedFiberIntegration (topDegreeField)

variable (hP : IsOrdinaryProduct S S P) {V : Vertical hP} (q : VerticalOrientation V)
  (H : IsClosedFiberSubmersion P S Prod.fst) (hM : IsCompact (univ : Set M))

private theorem smoothForm_regular {n k : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    {R : SmoothManifold n c X} (C : CotangentBundle R) (ω : smoothFormValue R k) :
    IsRegularField C ⊤ k ω.val := by
  let J := canonicalCalculusValue R
  have hreg := (Geo06.DifferentialForms.smooth_iff_regular (cotangentValue R)
    k (formBundleValue R k) ω.val).mp ((J.val.mem_forms k ω.val).mp ω.property)
  exact regular_change_cotangent (cotangentValue R) C hreg

private theorem regrade_val {n k l : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] (R : SmoothManifold n c X)
    (h : k = l) (ω : smoothFormValue R k) :
    (regrade (R := R) h ω).val = cast (congrArg (Field R) h) ω.val := by
  subst l
  rfl

private theorem field_cast_comp {n i j k : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] {R : SmoothManifold n c X} (h : i = j) (g : j = k) (ω : Field R i) :
    cast (congrArg (Field R) g) (cast (congrArg (Field R) h) ω) =
      cast (congrArg (Field R) (h.trans g)) ω := by
  subst j
  subst k
  rfl

private theorem wedge_cast_right {n j k k' : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] {R : SmoothManifold n c X} (h : k = k')
    (β : Field R j) (ω : Field R k) :
    fieldWedge β (cast (congrArg (Field R) h) ω) =
      cast (congrArg (Field R) (congrArg (j + ·) h)) (fieldWedge β ω) := by
  subst k'
  rfl

private theorem field_cast_eq_transport {n i j : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] {R : SmoothManifold n c X} (h : i = j) (ω : Field R i) :
    (h ▸ ω : Field R j) = cast (congrArg (Field R) h) ω := by
  subst j
  rfl

include hM in
private theorem productCompact : IsCompact (univ : Set (M × M)) := by
  simpa only [univ_prod_univ] using hM.prod hM

variable (F : ∀ l, smoothFormValue P (l+d) →ₗ[ℝ] smoothFormValue S l)
  (hF : ∀ l (ω : smoothFormValue P (l+d)),
    (F l ω).val = fiberIntegralInDegree q
      (cast (congrArg (Field P) (congrArg (l + ·) (projectionRank d)).symm) ω.val))

include H hM hF in
theorem pushforward_projection (j l : ℕ) (β : smoothFormValue S j)
    (ω : smoothFormValue P (l+d)) :
    F (j+l) (regrade (R := P) (Nat.add_assoc j l d).symm
      (wedgeValue (S := P) ((pullbackValue (S := P) (T := S) Prod.fst hP.1.1 j).toFun β) ω)) =
      wedgeValue (S := S) β (F l ω) := by
  let e : l+d = l+((d+d)-d) := congrArg (l + ·) (projectionRank d).symm
  let θ := regrade (R := P) e ω
  have Hθ := smoothForm_regular V.source θ
  have hθ : IsCompact (sectionSupport θ.val) := compact_support (productCompact hM) _
  have he := Geo06.ClosedFiberIntegration.closed_fiber_integral_projection q H β.val θ.val
    (smoothForm_regular V.target β) Hθ hθ
  apply Subtype.ext
  rw [hF]
  change fiberIntegralInDegree q
    (cast (congrArg (Field P) (congrArg ((j+l) + ·) (projectionRank d)).symm)
      (regrade (R := P) _ _).val) = fieldWedge β.val (F l ω).val
  rw [hF, regrade_val, field_cast_comp]
  rw [field_cast_eq_transport] at he
  rw [show θ.val = cast (congrArg (Field P) e) ω.val from regrade_val P e ω,
    wedge_cast_right, field_cast_comp] at he
  exact he
  all_goals omega

include H hM hF in
theorem pushforward_projection_below (j k l : ℕ) (hk : k < d) (h : j+k = l+d)
    (β : smoothFormValue S j) (ω : smoothFormValue P k) :
    F l (regrade (R := P) h
      (wedgeValue (S := P) ((pullbackValue (S := P) (T := S) Prod.fst hP.1.1 j).toFun β) ω)) = 0 := by
  have hk' : k < (d+d)-d := by omega
  have he := Geo06.ClosedFiberIntegration.closed_fiber_integral_projection_below_rank
    q H β.val ω.val (smoothForm_regular V.target β) (smoothForm_regular V.source ω)
    (compact_support (productCompact hM) ω.val) hk'
    (l := l) (by omega)
  apply Subtype.ext
  rw [hF, regrade_val, field_cast_comp]
  rw [field_cast_eq_transport] at he
  exact he
  all_goals omega

open private compactTopForm_ext topFormOfCompactForm from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration

include H hF in
theorem pushforward_integral (o : Orientation S) (oP : Orientation P)
    (ho : IsBaseFirstOrientation q o oP) (ω : smoothFormValue P (d+d))
    (hω : IsCompact (sectionSupport ω.val)) (hβ : IsCompact (sectionSupport (F d ω).val)) :
    integrateValue oP ω hω = integrateValue o (F d ω) hβ := by
  let α := topFormOfCompactForm (canonicalCalculusValue P) rfl ⟨ω, hω⟩
  let β := topFormOfCompactForm (canonicalCalculusValue S) rfl ⟨F d ω, hβ⟩
  obtain ⟨γ, hγ, hI⟩ := Geo06.ClosedFiberIntegration.closed_fiber_integral_top
    q H o oP ho α (smoothForm_regular V.source ω)
  change Specs.Geo06.OrientedIntegration.integralValue oP α =
    Specs.Geo06.OrientedIntegration.integralValue o β
  rw [hI]
  congr 1
  apply compactTopForm_ext
  rw [hγ]
  change topDegreeField q ω.val = (F d ω).val
  rw [hF, topDegreeField, dite_eq_left (show d+((d+d)-d) = d+d by omega), field_cast_eq_transport]

include H hF in
theorem pushforward_evaluation (l : ℕ) (ω : smoothFormValue P (l+d)) :
    IsFiberIntegralInDegree q
      (cast (congrArg (Field P) (congrArg (l + ·) (projectionRank d)).symm) ω.val)
      (F l ω).val := by
  let e := (congrArg (l + ·) (projectionRank d)).symm
  let θ := regrade (R := P) e ω
  have hθ := smoothForm_regular V.source θ
  have h := (Geo06.ClosedFiberIntegration.closed_fiber_integral_intrinsic q H θ.val hθ).1
  rw [hF, ← regrade_val P e ω]
  exact h


end Formulas

section Differential

open _root_.SmoothManifolds.CovectorData (coordinateCovector)
open Specs.Geo06.FiberIntegralStokes (degreeZero degreeDerivative)
open Geo06.FiberStokesProductCalculus (signedDerivative_of_negative degreeField_subsingleton)
open private toField toField_cast signedDerivative_toField signedZero_toField fiberIntegral_toField
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesProductCalculus

private theorem derivative_change_cotangent {n k : ℕ} {c : ModelKind}
    {X : Type u} [TopologicalSpace X] {R : SmoothManifold n c X}
    (C D : CotangentBundle R) (ω : Field R k) :
    Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C k ω =
      Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue D k ω := by
  classical
  have coord (e : ModelChart n c X) (he : e ∈ R.smoothStructure.val) (x : e.source) :
      C.tangent.fiberCoordinates.equiv e he x.val x.property =
        D.tangent.fiberCoordinates.equiv e he x.val x.property :=
    SmoothManifolds.TangentBundle.chartCoordinates_unique
      (C.tangent.fiberCoordinates.isCoordinates e he x.val x.property)
      (D.tangent.fiberCoordinates.isCoordinates e he x.val x.property)
  have coeff (e : ModelChart n c X) (he : e ∈ R.smoothStructure.val) (x : e.source)
      (I : Index n k) : coefficients C k e he ω x I = coefficients D k e he ω x I :=
    congrArg (fun J : TangentSpace R x.val ≃ₗ[ℝ] Euclidean n =>
      (((Pi.basisFun ℝ (Fin n)).map J.symm).dualBasis.exteriorPower k).repr (ω x.val) I)
      (coord e he x)
  have hamb (e : ModelChart n c X) (he : e ∈ R.smoothStructure.val) (I : Index n k) :
      ambientCoefficient C k e he ω I = ambientCoefficient D k e he ω I := by
    funext z
    unfold ambientCoefficient
    split
    · split
      · apply coeff
      · rfl
    · rfl
  funext x
  let h := R.smoothStructure.property.1.1 x
  let e := Classical.choose h
  have he := (Classical.choose_spec h).1
  have hx := (Classical.choose_spec h).2
  change coordinateDerivative C k e he ω x hx = coordinateDerivative D k e he ω x hx
  have hc := coord e he ⟨x, hx⟩
  unfold coordinateDerivative coordinateExpression coordinateCovector
  simp only [hamb e he, hc]

private theorem differential_value {n k : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] {R : SmoothManifold n c X} (C : CotangentBundle R)
    (ω : smoothFormValue R k) :
    ((exteriorDerivativeValue R k).toFun ω).val =
      Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C k ω.val := by
  change (canonicalCalculusValue R).val.D k ω.val = _
  rw [(canonicalCalculusValue R).property]
  exact derivative_change_cotangent _ _ _

variable (hP : IsOrdinaryProduct S S P) {V : Vertical hP} (q : VerticalOrientation V)
  (H : IsClosedFiberSubmersion P S Prod.fst) (hM : IsCompact (univ : Set M))
  (F : ∀ l, smoothFormValue P (l+d) →ₗ[ℝ] smoothFormValue S l)
  (hF : ∀ l (ω : smoothFormValue P (l+d)),
    (F l ω).val = fiberIntegralInDegree q
      (cast (congrArg (Field P) (congrArg (l + ·) (projectionRank d)).symm) ω.val))

include H hM hF in
theorem pushforward_commutes (l : ℕ) (ω : smoothFormValue P (l+d)) :
    F (l+1) (regrade (R := P) (Nat.add_right_comm l d 1)
      ((exteriorDerivativeValue P (l+d)).toFun ω)) =
      (exteriorDerivativeValue S l).toFun (F l ω) := by
  have h₀ : ((l+d : ℕ) : ℤ) - ((d+d-d : ℕ) : ℤ) = (l : ℤ) := by omega
  have h₁ : (((l+d)+1 : ℕ) : ℤ) - ((d+d-d : ℕ) : ℤ) = ((l+1 : ℕ) : ℤ) := by omega
  have he := Geo06.ClosedFiberIntegration.closed_fiber_integral_commutes q H ω.val
    (smoothForm_regular V.source ω) (compact_support (productCompact hM) ω.val)
  have he' := congrArg (toField S h₁) he
  rw [fiberIntegral_toField, toField_cast, signedDerivative_toField, fiberIntegral_toField] at he'
  apply Subtype.ext
  rw [hF, regrade_val, field_cast_comp, differential_value V.source,
    differential_value V.target, hF]
  exact he'
  all_goals omega

include H hM hF in
theorem pushforward_edge (k : ℕ) (h : k+1 = 0+d) (ω : smoothFormValue P k) :
    F 0 (regrade (R := P) h ((exteriorDerivativeValue P k).toFun ω)) = 0 := by
  have h₀ : (k : ℤ) - ((d+d-d : ℕ) : ℤ) < 0 := by omega
  have h₁ : ((k+1 : ℕ) : ℤ) - ((d+d-d : ℕ) : ℤ) = (0 : ℤ) := by omega
  have he := Geo06.ClosedFiberIntegration.closed_fiber_integral_commutes q H ω.val
    (smoothForm_regular V.source ω) (compact_support (productCompact hM) ω.val)
  have he' := congrArg (toField S h₁) he
  simp only [degreeDerivative] at he'
  rw [fiberIntegral_toField, toField_cast] at he'
  erw [signedDerivative_of_negative V.target h₀, signedZero_toField] at he'
  apply Subtype.ext
  rw [hF, regrade_val, field_cast_comp, differential_value V.source]
  exact he'
  all_goals omega

end Differential

section ExteriorProducts

open Specs.Geo06.FiberIntegralStokes (degreeZero)

theorem pushforward_below_rank (hP : IsOrdinaryProduct S S P)
    (o : Orientation S) (I : ProjectionIntegration hP o) :
    BelowRank hP o I := by
  intro k hk
  refine ⟨?_, fun _ => ⟨0, rfl⟩⟩
  intro ω
  exact (Geo06.FiberStokesProductCalculus.degreeField_subsingleton (S := S)
    (by omega)).elim _ _

private theorem wedge_zero_right {j : ℕ} (α : smoothFormValue P j) (k : ℕ) :
    wedgeValue (S := P) α (0 : smoothFormValue P k) = 0 := by
  apply Subtype.ext
  funext x
  change wedge (V := TangentSpace P x) (k := j) (l := k) (α.val x) 0 = 0
  exact map_zero (wedge (V := TangentSpace P x) (k := j) (l := k) (α.val x))

private theorem regrade_zero {i j : ℕ} (h : i = j) :
    regrade (R := P) h (0 : smoothFormValue P i) = 0 := by
  subst j
  rfl

theorem exterior_product_other (hP : IsOrdinaryProduct S S P) (o : Orientation S)
    (I : ProjectionIntegration hP o) (hI : I.projection_below) :
    I.exterior_other := by
  intro j k l hk h α β
  by_cases hlt : k < d
  · exact hI j k l hlt h α ((pullbackValue (S := P) (T := S) Prod.snd hP.1.2.1 k).toFun β)
  · have hz := Geo06.LocalPoincareLemma.forms_above_dimension
      (canonicalCalculusValue S) k (by omega) β
    rw [hz]
    unfold exteriorProductValue
    change I.forms l (regrade (R := P) h (wedgeValue (S := P)
      ((pullbackValue (S := P) (T := S) Prod.fst hP.1.1 j) α)
      ((pullbackValue (S := P) (T := S) Prod.snd hP.1.2.1 k) 0))) = 0
    rw [map_zero, wedge_zero_right, regrade_zero, map_zero]

end ExteriorProducts

section ScalarIntegral

open _root_.SmoothManifolds.FormPullbackData (pullbackField)
open _root_.SmoothManifolds.DifferentialData (IsDifferential)
open Specs.Geo06.OrientedIntegration (integralValue)
open private positive_map_iff from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompositeFiberContraction

private theorem integral_of_positive_pullback {m n : ℕ} {c e : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {R : SmoothManifold m c X}
    {T : SmoothManifold n e Y} (h : m = n)
    (f : Diffeomorph R.smoothStructure.val T.smoothStructure.val)
    (E : ∀ x, TangentSpace R x ≃ₗ[ℝ] TangentSpace T (f.toEquiv x))
    (hE : ∀ x, IsDifferential R T f.toEquiv x (E x).toLinearMap)
    (oR : Orientation R) (oT : Orientation T)
    (hpos : ∀ (x : X) (v : DeterminantLine R x), IsPositive (oR.val x) v →
      IsPositive (oT.val (f.toEquiv x)) (castExterior h (exteriorEquiv (E := TangentSpace R x) (F := TangentSpace T (f.toEquiv x)) m (E x) v)))
    (η : CompactTopForm R) (β : CompactTopForm T)
    (hη : η.field =
      pullbackField R T f.toEquiv (fun x => (E x).toLinearMap)
        (cast (congrArg (Field T) h.symm) β.field)) :
    integralValue oR η = integralValue oT β := by
  subst n
  have hsign (x : X) : orientationSign oR oT E x = true := by
    let ρ := oR.val x
    let v := ρ.someVector
    have hp : IsPositive ρ v := ⟨ρ.someVector_ne_zero, ρ.someVector_ray⟩
    have hp' := hpos x v hp
    have hp'' := (positive_map_iff (exteriorEquiv (E := TangentSpace R x) (F := TangentSpace T (f.toEquiv x)) m (E x)) ρ v).mpr hp
    have hr : Module.Ray.map (determinantMap m (E x)) ρ = oT.val (f.toEquiv x) :=
      hp''.choose_spec.symm.trans hp'.choose_spec
    exact ite_eq_left (show Module.Ray.map (determinantMap m (E x)) (oR.val x) =
      oT.val (f.toEquiv x) from hr)
  have he := Geo06.OrientedIntegration.constant_sign_substitution R T f oR oT E hE
    true hsign _ _ (Geo06.OrientedIntegration.integral_spec oR)
    (Geo06.OrientedIntegration.integral_spec oT) β η hη
  simpa only [signValue, Bool.true_eq, ite_true, one_mul] using he

private theorem cast_pullbackField {m n i j : ℕ} {c e : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {R : SmoothManifold m c X}
    {T : SmoothManifold n e Y} (h : i = j) (f : X → Y)
    (L : ∀ x, TangentSpace R x →ₗ[ℝ] TangentSpace T (f x)) (ω : Field T i) :
    cast (congrArg (Field R) h) (pullbackField R T f L ω) =
      pullbackField R T f L (cast (congrArg (Field T) h) ω) := by
  subst j
  rfl

end ScalarIntegral

section FiberScalar

open SmoothManifolds.FormPullbackData (pullbackField)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open private fiber_form_unique from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
open private asFiberSubmersion topFormOfCompactForm from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration

private theorem fiber_snd_derivative (hP : IsOrdinaryProduct S S P) {V : Vertical hP}
    {y : M} (G : FiberGeometry V y) (z : fiber Prod.fst y)
    (hf : IsSmoothMap G.manifold S (fun z => z.val.2)) :
    differentialValue G.manifold S _ hf z =
      ((G.tangent.equiv z).trans (vertical_snd hP z.val)).toLinearMap := by
  have hchain := (Geo06.TangentDifferential.differential_comp_eq G.manifold P S
    Subtype.val Prod.snd G.tangent.inclusion_smooth hP.1.2.1 z).choose_spec
  rw [show differentialValue G.manifold S _ hf z = _ from hchain]
  apply LinearMap.ext
  intro u
  change differentialValue P S Prod.snd hP.1.2.1 z.val
      (differentialValue G.manifold P Subtype.val G.tangent.inclusion_smooth z u) =
    differentialValue P S Prod.snd hP.1.2.1 z.val (G.tangent.equiv z u).val
  rw [G.tangent.equiv_eq]

private theorem fin_append_empty {r : ℕ} {X : Type u}
    (v : Fin 0 → X) (w : Fin r → X) :
    Fin.append v w = w ∘ Fin.cast (Nat.zero_add r) := by
  funext i
  refine Fin.addCases (fun i => i.elim0) (fun j => ?_) i
  rw [Fin.append_right]
  congr
  apply Fin.ext
  simp

private theorem evaluate_field_regrade {n i j : ℕ} {c : ModelKind} {X : Type u}
    [TopologicalSpace X] {R : SmoothManifold n c X} (h : i = j)
    (ω : Field R j) (x : X) (v : Fin j → TangentSpace R x) :
    evaluate (TangentSpace R x) i
      ((cast (congrArg (Field R) h.symm) ω) x) (v ∘ Fin.cast h) =
    evaluate (TangentSpace R x) j (ω x) v := by
  subst j
  rfl

private theorem scalar_fiber_form (hP : IsOrdinaryProduct S S P) {V : Vertical hP}
    {y : M} (G : FiberGeometry V y) (γ : Field S ((d+d)-d))
    (v : Fin 0 → TangentSpace S y) :
    let T (z : fiber Prod.fst y) := (G.tangent.equiv z).trans (vertical_snd hP z.val)
    IsFiberForm G (l := 0)
      (cast (congrArg (Field P) (Nat.zero_add _).symm)
        (smoothPullbackValue P S Prod.snd hP.1.2.1 γ))
      v (pullbackField G.manifold S (fun z => z.val.2) (fun z => (T z).toLinearMap) γ) := by
  intro T z lift w _
  rw [fin_append_empty, evaluate_field_regrade, Geo06.FormPullback.pullback_apply]
  change evaluate (TangentSpace S z.val.2) ((d+d)-d) (γ z.val.2)
      (fun i => T z (w i)) =
    evaluate (TangentSpace P z.val) ((d+d)-d)
      (smoothPullbackValue P S Prod.snd hP.1.2.1 γ z.val)
      (fun i => (G.tangent.equiv z (w i)).val)
  change _ = evaluate (TangentSpace P z.val) ((d+d)-d)
      (pullbackField P S Prod.snd (differentialValue P S Prod.snd hP.1.2.1) γ z.val)
      (fun i => (G.tangent.equiv z (w i)).val)
  rw [Geo06.FormPullback.pullback_apply]
  rfl

private theorem positive_fiber_scalar (hP : IsOrdinaryProduct S S P)
    {V : Vertical hP} (q : VerticalOrientation V) (o : Orientation S)
    (H : IsClosedFiberSubmersion P S Prod.fst) (ho : CarriesFiberOrientation hP q o)
    (β : smoothFormValue S d) (hβ : IsCompact (sectionSupport β.val))
    (y : M) (v : Fin 0 → TangentSpace S y) :
    let ω := (pullbackValue (S := P) (T := S) Prod.snd hP.1.2.1 d).toFun β
    let e : d = 0 + ((d+d)-d) := by omega
    evaluate (TangentSpace S y) 0
      (fiberIntegralInDegree q (cast (congrArg (Field P) e) ω.val) y) v =
      integrateValue o β hβ := by
  dsimp only
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hP.1.1 (asFiberSubmersion H) V y
  let ω := (pullbackValue (S := P) (T := S) Prod.snd hP.1.2.1 d).toFun β
  let e : d = 0 + ((d+d)-d) := by omega
  let θ := regrade (R := P) e ω
  have hs := (Geo06.ClosedFiberIntegration.closed_fiber_integral_intrinsic q H
    θ.val (smoothForm_regular V.source θ)).1
  obtain ⟨or, η, hRay, hη, hval⟩ := hs y G v
  obtain ⟨hf, hpos⟩ := ho y G
  let f : Diffeomorph G.manifold.smoothStructure.val S.smoothStructure.val :=
    ⟨(fiberDiffeomorph hP y G).toEquiv.symm, hf, (fiberIdentification hP y G).1⟩
  let E (z : fiber Prod.fst y) := (G.tangent.equiv z).trans (vertical_snd hP z.val)
  have hE' (z : fiber Prod.fst y) := fiber_snd_derivative hP G z hf
  have hE (z : fiber Prod.fst y) :
      SmoothManifolds.DifferentialData.IsDifferential G.manifold S f.toEquiv z (E z).toLinearMap := by
    rw [← hE' z]
    exact Geo06.TangentDifferential.differential_spec G.manifold S _ hf z
  let γ := cast (congrArg (Field S) (projectionRank d).symm) β.val
  have hform := scalar_fiber_form hP G γ v
  have hθ : θ.val = cast (congrArg (Field P) (Nat.zero_add _).symm)
        (smoothPullbackValue P S Prod.snd hP.1.2.1 γ) := by
    rw [regrade_val]
    change cast (congrArg (Field P) e)
      (pullbackField P S Prod.snd (differentialValue P S Prod.snd hP.1.2.1) β.val) =
      cast (congrArg (Field P) (Nat.zero_add _).symm)
        (pullbackField P S Prod.snd (differentialValue P S Prod.snd hP.1.2.1) γ)
    rw [← cast_pullbackField, field_cast_comp] <;> omega
  rw [← hθ] at hform
  have heq := fiber_form_unique G θ.val v hη hform
  let β' := topFormOfCompactForm (canonicalCalculusValue S) rfl ⟨β, hβ⟩
  have hpos' (z : fiber Prod.fst y) (w : DeterminantLine G.manifold z)
      (hw : IsPositive (or.val z) w) :
      IsPositive (o.val (f.toEquiv z))
        (castExterior (projectionRank d)
          (exteriorEquiv (E := TangentSpace G.manifold z)
            (F := TangentSpace S z.val.2) ((d+d)-d) (E z) w)) := by
    rw [hRay] at hw
    have hp := hpos z w hw
    rw [hE' z] at hp
    exact hp
  rw [← regrade_val P e ω, hval]
  exact integral_of_positive_pullback (projectionRank d) f E hE or o hpos' η β' heq

end FiberScalar

section ScalarAlgebra

private theorem eval_zero_degree {X : Type u} [AddCommGroup X] [Module ℝ X]
    (ω : Fiber X 0) (v : Fin 0 → X) :
    evaluate X 0 ω v = exteriorPower.zeroEquiv ℝ (Module.Dual ℝ X) ω := by
  let e := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ X)
  have he : ω = e.symm (e ω) := (e.symm_apply_apply ω).symm
  conv_lhs => rw [he]
  rw [exteriorPower.zeroEquiv_symm_apply, map_smul, smul_apply]
  change e ω • exteriorPower.pairingDual ℝ X 0
    (exteriorPower.ιMulti ℝ 0 (Fin.elim0 : Fin 0 → Module.Dual ℝ X))
    (exteriorPower.ιMulti ℝ 0 v) = e ω
  rw [exteriorPower.pairingDual_ιMulti_ιMulti]
  simp

private theorem wedge_degree_zero_right {X : Type u} [AddCommGroup X] [Module ℝ X]
    {k : ℕ} (a : Fiber X k) (b : Fiber X 0) :
    wedge (V := X) (k := k) (l := 0) a b =
      (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ X) b) • a := by
  let e := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ X)
  have hb : e.symm (e b) = b := e.symm_apply_apply b
  apply Subtype.ext
  change a.val * b.val = (e b) • a.val
  conv_lhs => rw [← hb]
  simp only [e, exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul]
  change a.val * (_ • ExteriorAlgebra.ιMulti ℝ 0 _) = _
  rw [ExteriorAlgebra.ιMulti_zero_apply, mul_smul_comm, mul_one]

end ScalarAlgebra

section ExteriorTop

open Specs.Geo06.FormPullback (smoothPullbackValue)

theorem pushforward_exterior_top (hP : IsOrdinaryProduct S S P) (o : Orientation S)
    (I : ProjectionIntegration hP o) (H : IsClosedFiberSubmersion P S Prod.fst)
    (hproj : I.projection) (ho : I.fiber_orientation)
    (hF : ∀ l (ω : smoothFormValue P (l+d)),
      (I.forms l ω).val = fiberIntegralInDegree I.orientation
        (cast (congrArg (Field P) (congrArg (l + ·) (projectionRank d)).symm) ω.val)) :
    I.exterior_top := by
  intro k α β hβ
  let u := (pullbackValue (S := P) (T := S) Prod.fst hP.1.1 k).toFun α
  let ω := (pullbackValue (S := P) (T := S) Prod.snd hP.1.2.1 d).toFun β
  let θ := regrade (R := P) (Nat.zero_add d).symm ω
  have heq : regrade (R := P) (Nat.add_assoc k 0 d).symm (wedgeValue (S := P) u θ) =
      exteriorProductValue hP α β := by
    apply Subtype.ext
    rw [regrade_val]
    change cast (congrArg (Field P) (Nat.add_assoc k 0 d).symm) (fieldWedge u.val θ.val) =
      fieldWedge u.val ω.val
    rw [show θ.val = cast (congrArg (Field P) (Nat.zero_add d).symm) ω.val from
      regrade_val P _ _]
    rw [wedge_cast_right, field_cast_comp] <;> first | rfl | omega
  have hmul := hproj k 0 α θ
  change I.forms k (regrade (R := P) (Nat.add_assoc k 0 d).symm (wedgeValue (S := P) u θ)) =
    wedgeValue (S := S) α (I.forms 0 θ) at hmul
  rw [heq] at hmul
  rw [hmul]
  apply Subtype.ext
  funext y
  change wedge (V := TangentSpace S y) (k := k) (l := 0)
    (α.val y) ((I.forms 0 θ).val y) = integrateValue o β hβ • α.val y
  rw [wedge_degree_zero_right, ← eval_zero_degree _ (Fin.elim0 : Fin 0 → TangentSpace S y)]
  congr 1
  have he := positive_fiber_scalar hP I.orientation o H ho β hβ y Fin.elim0
  rw [hF, regrade_val, field_cast_comp] <;> first | exact he | omega

end ExteriorTop

private theorem projectionIntegration_exists (hP : IsOrdinaryProduct S S P)
    (o : Orientation S) (hd : 0 < d) (hclosed : Specs.Geo0702.Core.Base.closedValue S)
    {V : Vertical hP} (q : VerticalOrientation V)
    (hFiber : CarriesFiberOrientation hP q o)
    (hBase : IsBaseFirstOrientation q o (productOrientationValue hP o o).val) :
    ∃ I : ProjectionIntegration hP o,
      I.fiber_orientation ∧ I.base_first ∧ I.evaluation ∧ I.commutes ∧ I.edge ∧
      I.projection ∧ I.projection_below ∧ I.exterior_top ∧ I.exterior_other ∧ I.top ∧
      I.class_apply ∧ BelowRank hP o I := by
  have H := properSubmersion hclosed hP
  have hc : IsCompact (univ : Set M) := hclosed.1
  choose F hF using pushforwardForms hP q H hc
  have hcomm := pushforward_commutes hP q H hc F hF
  have hedge := pushforward_edge hP q H hc F hF
  obtain ⟨Q, hQ⟩ := quotient_pushforward (canonicalCalculusValue P).val
    (canonicalCalculusValue S).val hd F hcomm hedge
  let I : ProjectionIntegration hP o :=
    { vertical := V, orientation := q, forms := F, classes := Q }
  have hp : I.projection := pushforward_projection hP q H hc F hF
  have hpb : I.projection_below := pushforward_projection_below hP q H hc F hF
  exact ⟨I, hFiber, hBase, pushforward_evaluation hP q H F hF, hcomm, hedge, hp, hpb,
    pushforward_exterior_top hP o I H hp hFiber hF, exterior_product_other hP o I hpb,
    pushforward_integral hP q H F hF o _ hBase, hQ, pushforward_below_rank hP o I⟩
open Specs.Geo06.FiberIntegralBaseChange (RaysMatch)

open private positive_map_iff from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompositeFiberContraction

private theorem positive_of_raysMatch {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {r s : ℕ} (h : r = s) (e : X ≃ₗ[ℝ] Y)
    {rx : Module.Ray ℝ (⋀[ℝ]^r X)} {ry : Module.Ray ℝ (⋀[ℝ]^s Y)}
    (hm : RaysMatch h e rx ry) (w : ⋀[ℝ]^r X) (hw : IsPositive rx w) :
    IsPositive ry (castExterior h (exteriorPower.map r e.toLinearMap w)) := by
  subst s
  change Module.Ray.map (exteriorEquiv r e) rx = ry at hm
  exact hm ▸ (positive_map_iff (exteriorEquiv r e) rx w).mpr hw


open private splitDeterminant ordered_determinant_of_split from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompositeVerticalOrientation
open private wedge_append from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration

private theorem wedge_of_lifts {Q K Z : Type u}
    [AddCommGroup Q] [Module ℝ Q] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup Z] [Module ℝ Z] [Module.Finite ℝ Q] [Module.Finite ℝ K]
    {n r : ℕ} (hQ : Module.finrank ℝ Q = n) (hK : Module.finrank ℝ K = r)
    (E : Z ≃ₗ[ℝ] Q × K) (L : Q →ₗ[ℝ] Z) (hL : ∀ v, (E (L v)).1 = v)
    (v : ⋀[ℝ]^n Q) (w : ⋀[ℝ]^r K) :
    exteriorPower.wedge ℝ Z n r (exteriorPower.map n L v)
      (exteriorPower.map r (E.symm.toLinearMap.comp (LinearMap.inr ℝ Q K)) w) =
      determinantMap (n+r) E.symm (orderedWedge n r Q K v w) := by
  let i := E.symm.toLinearMap.comp (LinearMap.inr ℝ Q K)
  let π := (LinearMap.fst ℝ Q K).comp E.toLinearMap
  let σ := E.symm.toLinearMap.comp (LinearMap.inl ℝ Q K)
  have hker : i.range = π.ker := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      simp [π, i]
    · intro hz
      have hz' : (E z).1 = 0 := LinearMap.mem_ker.mp hz
      refine ⟨(E z).2, E.injective ?_⟩
      change E (E.symm (0, (E z).2)) = E z
      rw [E.apply_symm_apply]
      exact Prod.ext hz'.symm rfl
  have hD := ordered_determinant_of_split i π σ hK hQ
    (E.symm.injective.comp (fun _ _ h => congrArg Prod.snd h)) hker
    (fun z => by change (E (E.symm (z, 0))).1 = z; simp) E.symm
    (fun p => by
      change E.symm p = E.symm (p.1, 0) + E.symm (0, p.2)
      rw [← map_add]
      simp)
  have heq :
      ((exteriorPower.wedge ℝ Z n r).compl₁₂ (exteriorPower.map n L)
        (exteriorPower.map r i)) =
      (orderedWedge n r Q K).compr₂ (determinantMap (n+r) E.symm).toLinearMap := by
    apply exteriorPower.linearMap_ext (M := Q)
      (N := (⋀[ℝ]^r K) →ₗ[ℝ] (⋀[ℝ]^(n+r) Z))
    apply AlternatingMap.ext
    intro a
    apply exteriorPower.linearMap_ext (M := K)
    apply AlternatingMap.ext
    intro b
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply,
      LinearMap.compr₂_apply, exteriorPower.map_apply_ιMulti, wedge_append]
    exact (hD a b (fun j => L (a j)) (fun j => hL (a j))).symm
  exact congrArg (fun f => f v w) heq

private theorem regrade_wedge_map {Q K Z : Type u}
    [AddCommGroup Q] [Module ℝ Q] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup Z] [Module ℝ Z] {X : Type u} [AddCommGroup X] [Module ℝ X]
    {n r s : ℕ} (h : r = s) (e : X ≃ₗ[ℝ] K) (i : K →ₗ[ℝ] Z)
    (L : Q →ₗ[ℝ] Z) (v : ⋀[ℝ]^n Q) (w : ⋀[ℝ]^r X) :
    castExterior (congrArg (n + ·) h)
      (exteriorPower.wedge ℝ Z n r (exteriorPower.map n L v)
        (exteriorPower.map r (i.comp e.toLinearMap) w)) =
      exteriorPower.wedge ℝ Z n s (exteriorPower.map n L v)
        (exteriorPower.map s i (castExterior h (exteriorPower.map r e.toLinearMap w))) := by
  subst s
  rw [exteriorPower.map_comp]
  rfl

theorem base_first_projection (hP : IsOrdinaryProduct S S P) {V : Vertical hP}
    (q : VerticalOrientation V) (o : Orientation S)
    (hm : ∀ x, RaysMatch (projectionRank d) (vertical_snd hP x) (q.val x) (o.val x.2)) :
    IsBaseFirstOrientation q o (productOrientationValue hP o o).val := by
  intro h x L hL v w hv hw
  obtain ⟨E, hE⟩ := Geo06.ProductTangentSpaces.differential_product S S P hP x
  have hfst : ∀ z, (E z).1 = differentialValue P S Prod.fst hP.1.1 x z :=
    fun z => congrArg Prod.fst (LinearMap.congr_fun hE z)
  have hsnd : ∀ z, (E z).2 = differentialValue P S Prod.snd hP.1.2.1 x z :=
    fun z => congrArg Prod.snd (LinearMap.congr_fun hE z)
  have hdiff : IsProductDifferential S S P x E := by
    constructor
    · convert Geo06.TangentDifferential.differential_spec P S Prod.fst hP.1.1 x using 1
      exact LinearMap.ext hfst
    · convert Geo06.TangentDifferential.differential_spec P S Prod.snd hP.1.2.1 x using 1
      exact LinearMap.ext hsnd
  let i := E.symm.toLinearMap.comp (LinearMap.inr ℝ (TangentSpace S x.1) (TangentSpace S x.2))
  have hi : (verticalSpace P S Prod.fst hP.1.1 x).subtype =
      i.comp (vertical_snd hP x).toLinearMap := by
    apply LinearMap.ext
    intro z
    apply E.injective
    change E z.val = E (E.symm (0, vertical_snd hP x z))
    rw [E.apply_symm_apply]
    exact Prod.ext ((hfst z.val).trans (LinearMap.mem_ker.mp z.property)) (hsnd z.val)
  obtain ⟨hQfinite, hQ⟩ := Geo06.TangentDerivations.tangent_dimension S x.1
  obtain ⟨hKfinite, hK⟩ := Geo06.TangentDerivations.tangent_dimension S x.2
  letI := hQfinite
  letI := hKfinite
  let W := ↥(verticalSpace P S Prod.fst hP.1.1 x)
  let Y := TangentSpace S x.2
  let e : W ≃ₗ[ℝ] Y := vertical_snd hP x
  let w' := castExterior (projectionRank d)
    ((exteriorPower.map (M := W) (N := Y) ((d+d)-d) e.toLinearMap) w)
  have hw' := @positive_of_raysMatch W Y
    (Specs.Geo06.VerticalBundle.verticalAddCommGroup P S Prod.fst hP.1.1 x)
    (Specs.Geo06.VerticalBundle.verticalModule P S Prod.fst hP.1.1 x)
    (inferInstanceAs (AddCommGroup (TangentSpace S x.2)))
    (inferInstanceAs (Module ℝ (TangentSpace S x.2)))
    ((d+d)-d) d (projectionRank d) e (q.val x) (o.val x.2) (hm x) w hw
  have hequiv :
      castExterior h
        (exteriorPower.wedge ℝ (TangentSpace P x) d ((d+d)-d)
          (exteriorPower.map d L v)
          (exteriorPower.map ((d+d)-d) (verticalSpace P S Prod.fst hP.1.1 x).subtype w)) =
        productVector E v w' := by
    have hswap := congrArg
      (fun J : ↥(verticalSpace P S Prod.fst hP.1.1 x) →ₗ[ℝ] TangentSpace P x =>
        castExterior h (exteriorPower.wedge ℝ (TangentSpace P x) d ((d+d)-d)
          (exteriorPower.map d L v) (exteriorPower.map ((d+d)-d) J w))) hi
    refine hswap.trans ?_
    change castExterior (congrArg (d + ·) (projectionRank d))
        (exteriorPower.wedge ℝ (TangentSpace P x) d ((d+d)-d)
          (exteriorPower.map d L v)
          (exteriorPower.map ((d+d)-d) (i.comp (vertical_snd hP x).toLinearMap) w)) = _
    have hRegrade := regrade_wedge_map (Q := TangentSpace S x.1) (K := Y)
      (Z := TangentSpace P x) (X := W) (projectionRank d) e i L v w
    have hWedge := wedge_of_lifts (Q := TangentSpace S x.1) (K := Y)
      (Z := TangentSpace P x) hQ hK E L
      (fun z => (hfst (L z)).trans (hL z)) v w'
    exact hRegrade.trans hWedge
  exact hequiv.symm ▸ (productOrientationValue hP o o).property x E hdiff v w' hv hw'
open private ray_inverse_matches from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberIntegralBaseChange

theorem canonical_fiber_orientation (hP : IsOrdinaryProduct S S P) {V : Vertical hP}
    (q : VerticalOrientation V) (o : Orientation S)
    (hm : ∀ x, RaysMatch (projectionRank d) (vertical_snd hP x) (q.val x) (o.val x.2)) :
    CarriesFiberOrientation hP q o := by
  intro y G
  have hf := (fiberIdentification hP y G).2
  refine ⟨hf, ?_⟩
  intro z w hw
  let r := (d+d)-d
  let X := TangentSpace G.manifold z
  let K := ↥(verticalSpace P S Prod.fst hP.1.1 z.val)
  let Y := TangentSpace S z.val.2
  let e : X ≃ₗ[ℝ] K := G.tangent.equiv z
  let f : K ≃ₗ[ℝ] Y := vertical_snd hP z.val
  let iX : AddCommGroup X := inferInstanceAs (AddCommGroup (TangentSpace G.manifold z))
  let mX : Module ℝ X := inferInstanceAs (Module ℝ (TangentSpace G.manifold z))
  let iK : AddCommGroup K :=
    Specs.Geo06.VerticalBundle.verticalAddCommGroup P S Prod.fst hP.1.1 z.val
  let mK : Module ℝ K :=
    Specs.Geo06.VerticalBundle.verticalModule P S Prod.fst hP.1.1 z.val
  let iY : AddCommGroup Y := inferInstanceAs (AddCommGroup (TangentSpace S z.val.2))
  let mY : Module ℝ Y := inferInstanceAs (Module ℝ (TangentSpace S z.val.2))
  have hq := @ray_inverse_matches X K iX mX iK mK r r rfl e (q.val z.val)
  have hw' := @positive_of_raysMatch X K iX mX iK mK r r rfl e
    (fiberRay G q z) (q.val z.val) hq w hw
  have hp := @positive_of_raysMatch K Y iK mK iY mY r d
    (projectionRank d) f (q.val z.val) (o.val z.val.2) (hm z.val)
    ((exteriorPower.map (M := X) (N := K) r e.toLinearMap) w) hw'
  have heq : differentialValue G.manifold S _ hf z = f.toLinearMap.comp e.toLinearMap :=
    fiber_snd_derivative hP G z hf
  have he := congrArg
    (fun B : X →ₗ[ℝ] Y =>
      IsPositive (o.val z.val.2)
        (castExterior (projectionRank d) ((exteriorPower.map (M := X) (N := Y) r B) w))) heq
  apply Eq.mpr he
  have hc := exteriorPower.map_comp (R := ℝ) (n := r) e.toLinearMap f.toLinearMap
  exact (congrArg
    (fun B : (⋀[ℝ]^r X) →ₗ[ℝ] (⋀[ℝ]^r Y) =>
      IsPositive (o.val z.val.2) (castExterior (projectionRank d) (B w))) hc).symm ▸ hp

open Specs.Geo06.FiberIntegralBaseChange (castRayDegree)
open private IsBundleRayField pullback_bundle_ray_field transport_bundle_ray_field
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberIntegralBaseChange
open private tangent_map_smooth from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle
private theorem tangent_bundle_ray {n : ℕ} {c : ModelKind} {X : Type u} [TopologicalSpace X]
    {R : SmoothManifold n c X} (C : CotangentBundle R) (o : Orientation R) :
    letI := C.realization.space.topology
    @IsBundleRayField n n c X _ R (TangentIndex R) (TangentSpace R)
      (fun _ => inferInstance) (fun _ => inferInstance) C.realization.space.topology
      C.realization.space.bundle o.val := by
  letI := C.realization.space.topology
  intro i
  let f (x : C.realization.space.bundle.baseSet i) : i.val.source :=
    ⟨x.val, C.realization.baseSet i ▸ x.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let F (x : C.realization.space.bundle.baseSet i) :=
    Module.Ray.map (exteriorEquiv (E := TangentSpace R x.val) (F := Euclidean n) n
      (C.realization.space.bundle.fiberCoordinates i x.val x.property)) (o.val x.val)
  let G (x : C.realization.space.bundle.baseSet i) :=
    Module.Ray.map (determinantCoordinates C.tangent.fiberCoordinates i.val i.property (f x))
      (o.val x.val)
  change IsLocallyConstant F
  have H : IsLocallyConstant G :=
    (o.property C.tangent.fiberCoordinates i.val i.property).comp_continuous hf
  have heq : F = G := by
    funext x
    have hcoord : C.realization.space.bundle.fiberCoordinates i x.val x.property =
        C.tangent.fiberCoordinates.equiv i.val i.property x.val (f x).property :=
      LinearEquiv.ext fun v => C.realization.coordinates i x.val (f x).property v
    change Module.Ray.map (exteriorEquiv (E := TangentSpace R x.val) (F := Euclidean n) n
      (C.realization.space.bundle.fiberCoordinates i x.val x.property)) (o.val x.val) =
      Module.Ray.map (exteriorEquiv (E := TangentSpace R x.val) (F := Euclidean n) n
        (C.tangent.fiberCoordinates.equiv i.val i.property x.val (f x).property)) (o.val x.val)
    exact congrArg (fun L => Module.Ray.map (exteriorEquiv (E := TangentSpace R x.val) (F := Euclidean n) n L) (o.val x.val)) hcoord
  exact heq ▸ H

private theorem vertical_snd_smooth (hP : IsOrdinaryProduct S S P) (V : Vertical hP) :
    letI := V.space.topology
    letI := V.target.realization.space.topology
    IsSmoothMap V.space.bundle.totalManifold V.target.realization.space.bundle.totalManifold
      (fun z : Bundle.TotalSpace (Euclidean ((d+d)-d))
        (fun x => ↥(verticalSpace P S Prod.fst hP.1.1 x)) =>
        (⟨z.proj.2, vertical_snd hP z.proj z.snd⟩ :
          Bundle.TotalSpace (Euclidean d) (TangentSpace S))) := by
  letI := V.space.topology
  letI := V.source.realization.space.topology
  letI := V.target.realization.space.topology
  have hd := tangent_map_smooth V.source.realization V.target.realization Prod.snd hP.1.2.1
  intro z
  let F := V.inclusion
  have hg := SmoothManifolds.manifoldContDiffAt_comp
    V.source.realization.space.bundle.totalManifold.smoothStructure.property.1.1
    (F.smooth z) (hd ⟨z.proj, F.linearMap z.proj z.snd⟩)
  exact SmoothManifolds.manifoldContDiffAt_congr hg
    (Filter.Eventually.of_forall (fun x => by
      change (⟨x.proj.2, differentialValue P S Prod.snd hP.1.2.1 x.proj
        (V.inclusion.linearMap x.proj x.snd)⟩ :
        Bundle.TotalSpace (Euclidean d) (TangentSpace S)) =
        ⟨x.proj.2, vertical_snd hP x.proj x.snd⟩
      have hx : V.inclusion.linearMap x.proj x.snd = x.snd.val :=
        LinearMap.congr_fun (V.inclusion_eq x.proj) x.snd
      exact congrArg (fun u : TangentSpace P x.proj =>
        (⟨x.proj.2, differentialValue P S Prod.snd hP.1.2.1 x.proj u⟩ :
          Bundle.TotalSpace (Euclidean d) (TangentSpace S))) hx))

/-- Orient the actual vertical kernel by the tangent orientation of the second factor. -/
theorem verticalOrientation (hP : IsOrdinaryProduct S S P)
    (V : Vertical hP) (o : Orientation S) :
    ∃ q : VerticalOrientation V, ∀ x,
      RaysMatch (projectionRank d) (vertical_snd hP x) (q.val x) (o.val x.2) := by
  let tP : TopologicalSpace (M × M) := inferInstance
  let tg (x : M) : AddCommGroup (TangentSpace S x) := inferInstance
  let tm (x : M) : Module ℝ (TangentSpace S x) := inferInstance
  let kg := Specs.Geo06.VerticalBundle.verticalAddCommGroup P S Prod.fst hP.1.1
  let km := Specs.Geo06.VerticalBundle.verticalModule P S Prod.fst hP.1.1
  let r := (d+d)-d
  let K (x : M × M) := ↥(verticalSpace P S Prod.fst hP.1.1 x)
  let Y (x : M × M) := TangentSpace S x.2
  letI := V.space.topology
  letI := V.target.realization.space.topology
  let W := V.target.realization.space.bundle
  let B : PullbackBundle W P Prod.snd := Classical.choice
    (@Geo06.SmoothBundleOperations.exists_pullback d (d+d) d a b M (M × M)
      tM tP S (TangentIndex S) (TangentSpace S) tg tm V.target.realization.space.topology
      W P Prod.snd hP.1.2.1)
  letI := B.space.topology
  let A := V.space.bundle
  let ep (x : M × M) : K x ≃ₗ[ℝ] Y x := vertical_snd hP x
  have hlift := @SmoothManifolds.BundleOperations.pullback_smooth_lift
    d (d+d) d ((d+d)+r) a b
    (SmoothManifolds.ProductData.productKind (d+d) b r .euclidean)
    M (M × M) (Bundle.TotalSpace (Euclidean r) K) tM tP V.space.topology
    S (TangentIndex S) (TangentSpace S) tg tm V.target.realization.space.topology
    W P Prod.snd B A.totalManifold Bundle.TotalSpace.proj
    (fun z => ep z.proj z.snd) A.projection_smooth (vertical_snd_smooth hP V)
  have hinv := @SmoothManifolds.MetricSplittings.inverse_smooth (d+d) r d b (M × M) tP
    P (M × M) (TangentIndex S) K Y kg km (fun x => tg x.2) (fun x => tm x.2) V.space.topology B.space.topology
    A B.space.bundle ep hlift
  have hor := @pullback_bundle_ray_field d d a M tM S (TangentIndex S) (TangentSpace S)
    tg tm V.target.realization.space.topology (d+d) b (M × M) tP P W Prod.snd continuous_snd
    B o.val (tangent_bundle_ray V.target o)
  have hr : d = r := (projectionRank d).symm
  let ρ (x : M × M) :=
    Module.Ray.map (exteriorEquiv (E := Y x) (F := K x) r (ep x).symm)
      (castRayDegree hr (o.val x.2))
  have hρ : @IsBundleRayField (d+d) r b (M × M) tP P (M × M) K kg km V.space.topology A ρ :=
    @transport_bundle_ray_field (d+d) d r b (M × M) tP P (TangentIndex S) (M × M)
      Y K (fun x => tg x.2) (fun x => tm x.2) kg km B.space.topology V.space.topology B.space.bundle A hr
      (fun x => (ep x).symm) hinv (fun x => o.val x.2) hor
  refine ⟨⟨ρ, hρ⟩, fun x => ?_⟩
  exact @ray_inverse_matches (K x) (Y x) (kg x) (km x) (tg x.2) (tm x.2) d r
    (projectionRank d) (ep x) (o.val x.2)


theorem productPushforward : ProductPushforward.{u} := by
  intro d a b M _ S P hd _ hclosed hP o
  have H := properSubmersion hclosed hP
  obtain ⟨V⟩ := Geo06.VerticalBundle.exists_verticalBundle P S Prod.fst
    H.base_boundary hP.1.1 H.submersion
  obtain ⟨q, hq⟩ := verticalOrientation hP V o
  exact projectionIntegration_exists hP o hd hclosed q
    (canonical_fiber_orientation hP q o hq) (base_first_projection hP q o hq)

end Geo0702.ProductIntegration
