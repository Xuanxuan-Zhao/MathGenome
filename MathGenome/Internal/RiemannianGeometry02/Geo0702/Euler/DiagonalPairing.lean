import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalPairing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.ProductIntegration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalTube
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamHomotopyInvariance
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.OrientedTopDegree
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalForm
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.DiagonalPairing

open Set
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.OrientationData SmoothManifolds.ExteriorData
  SmoothManifolds.DeRhamData SmoothManifolds.BoundaryData SmoothManifolds.CompactSupportData
open SmoothManifolds.BundleOperationsData (CotangentFiber)
open SmoothManifolds.CompactSupportResults
open SmoothManifolds.OrientedTopDegreeResults.LocalTransport
open P202.MetricData P202.GeodesicData P202.ExponentialData P202.ConvexNormalData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo06.DeRhamComplex (Pullback)
open Specs.Geo0702.Euler.DiagonalPairing
open Specs.Geo0702.Euler.DiagonalForm
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.ProductIntegration

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

open scoped CategoryTheory

universe u

variable {d k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold d .euclidean M} {P : SmoothManifold (d+d) .euclidean (M × M)}

open private smoothConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
open private productMapProperty from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts

private theorem endpointProduct (S : SmoothManifold d .euclidean M)
    (hS : intrinsicBoundary S = ∅) :
    ∃ P : SmoothManifold (d+d) .euclidean (M × M),
      IsOrdinaryProduct S S P ∧ P.smoothStructure.val = maximalExtension ⊤ (endpointAtlas S) := by
  let C := (tangentStructure S).productCoordinates
  obtain ⟨P, hPa, hPs⟩ := SmoothManifolds.exists_product_smoothManifold S S C
  have hId : IsSmoothMap S S id :=
    SmoothManifolds.manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  exact ⟨P, ⟨productMapProperty S S C P hPs,
    Or.inr ⟨hS, hS, rfl, S, S, hId, hId, hId, hId, C, hPa, hPs⟩⟩, hPs⟩

section Extension

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {R : SmoothManifold n .euclidean X}

/-- Extend a primitive supported inside the open submanifold, using the
isomorphism between its compact complex and ambient forms supported there. -/
private theorem extendPrimitive (W : TopologicalSpace.Opens X)
    (T : SmoothManifold n .euclidean W)
    (hT : T.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas R.smoothStructure.val W W.isOpen))
    (hi : IsSmoothMap T R Subtype.val) (j : ℕ)
    (ω : smoothFormValue R (j+1)) (hω : IsCompact (sectionSupport ω.val))
    (hW : sectionSupport ω.val ⊆ W)
    (β : smoothFormValue T j) (hβ : IsCompact (sectionSupport β.val))
    (hd : exteriorDerivativeValue T j β =
      pullbackValue (S := T) (T := R) Subtype.val hi (j+1) ω) :
    ∃ ξ : smoothFormValue R j, exteriorDerivativeValue R j ξ = ω := by
  classical
  let K := (canonicalCalculusValue R).val
  let J := (canonicalCalculusValue T).val
  obtain ⟨D⟩ := open_complex_exists K W
  obtain ⟨G⟩ := open_complex_exists J (⊤ : TopologicalSpace.Opens W)
  obtain ⟨L, hL⟩ := Classical.skolem.mp
    (open_inclusion_differential_equiv R W W.isOpen T hT hi)
  let F := supportedPullChain W T (cotangentValue T) (formBundleValue T) J D G hi L hL
  have hsurj := supportedPullChain_surjective W T (cotangentValue T) (formBundleValue T)
    J D G hi L hL (fun k α hα => restricted_form_of_open_form R W T hT hi
      (cotangentValue R) (cotangentValue T) k (formBundleValue R k) (formBundleValue T k)
      L hL α hα) j
  have hinj := supportedPullChain_injective W T (cotangentValue T) (formBundleValue T)
    J D G hi L hL (j+1)
  obtain ⟨a, ha⟩ := (D.range (j+1) ω).mp ⟨hω, hW⟩
  obtain ⟨b, hb⟩ := (G.range j β).mp ⟨hβ, subset_univ _⟩
  obtain ⟨c, hc⟩ := hsurj b
  have hp (i : ℕ) (x : D.complex.Obj i) :
      G.inclusion.map i (F.map i x) =
        pullbackValue (S := T) (T := R) Subtype.val hi i (D.inclusion.map i x) := by
    apply Subtype.ext
    rw [supportedPullChain_field]
    change _ = SmoothManifolds.FormPullbackData.pullbackField T R Subtype.val
      (Specs.Geo06.TangentDifferential.differentialValue T R Subtype.val hi) (D.inclusion.map i x).val
    congr 1
    funext p
    obtain ⟨_, _, huniq⟩ := Geo06.TangentDifferential.differential_exists T R Subtype.val hi p
    exact (huniq _ (hL p)).trans
      (huniq _ (Geo06.TangentDifferential.differential_spec T R Subtype.val hi p)).symm
  have hca : D.complex.d j c = a := by
    apply hinj
    change F.map (j+1) (D.complex.d j c) = F.map (j+1) a
    rw [← F.comm j c, show F.map j c = b from hc]
    apply G.injective (j+1)
    rw [← G.inclusion.comm, hb, hp, ha]
    exact hd
  exact ⟨D.inclusion.map j c, (D.inclusion.comm j c).trans ((congrArg (D.inclusion.map (j+1)) hca).trans ha)⟩

end Extension

open private closedWedge closedWedgeLinear closedWedge_comm mul_class cast_class form_cast_coe
  closed_pullback_wedge from MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamAlgebra

private theorem wedgeWithDiagonal_class (U : ClosedForm P d) (η : ClosedForm P k)
    (he : Even d) :
    wedgeWithDiagonal U k (deRhamClassValue P k η) =
      deRhamClassValue P (k+d) (closedWedge (canonicalCalculusValue P).val η U) := by
  let K := (canonicalCalculusValue P).val
  change cast (congrArg (fun j => K.Cohomology j) (Nat.add_comm d k))
    ((deRhamAlgebraValue P).val.mul (Int.ofNat d) (Int.ofNat k)
      (K.classOf d U) (K.classOf k η)) = K.classOf (k+d) (closedWedge K η U)
  apply (congrArg (fun x => cast (congrArg K.Cohomology (Nat.add_comm d k)) x)
    (mul_class K (deRhamAlgebraValue P).property d k U η)).trans
  apply (cast_class K (Nat.add_comm d k) (closedWedge K U η)).trans
  apply congrArg (K.classOf (k+d))
  have hsign : (-1 : ℝ) ^ (d*k) = 1 := (he.mul_right k).neg_one_pow
  let v : K.closed (d+k) := cast (congrArg (fun j => ↥(K.closed j)) (Nat.add_comm k d))
    (closedWedge K η U)
  have h : closedWedge K U η = v := (closedWedge_comm K U η).trans
    ((congrArg (fun t : ℝ => t • v) hsign).trans (one_smul ℝ v))
  have cancel {a b : ℕ} (hab : a = b) (x : K.closed a) (y : K.closed b)
      (e : x = cast (congrArg (fun j => ↥(K.closed j)) hab.symm) y) :
      cast (congrArg (fun j => ↥(K.closed j)) hab) x = y := by
    subst b
    exact e
  exact cancel (Nat.add_comm d k) _ _ h

private theorem diagonalSecondPullback (hP : IsOrdinaryProduct S S P)
    (hΔ : IsSmoothMap S P (fun x : M => (x,x))) (k : ℤ)
    (α : deRhamValue S k) :
    deRhamPullbackValue (S := S) (T := P) (fun x : M => (x,x)) hΔ k
      (deRhamPullbackValue (S := P) (T := S) (@Prod.snd M M) hP.1.2.1 k α) = α := by
  let K := canonicalCalculusValue S
  let L := canonicalCalculusValue P
  let F := Geo06.DeRhamComplex.pullback K L (fun x : M => (x,x)) hΔ
  let G := Geo06.DeRhamComplex.pullback L K (@Prod.snd M M) hP.1.2.1
  let hId : IsSmoothMap S S id :=
    SmoothManifolds.manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  let J := Geo06.DeRhamComplex.pullback K K id hId
  have h := Geo06.DeRhamAlgebra.pullback_comp F G J k
  rw [Geo06.DeRhamAlgebra.pullback_id J k] at h
  exact (congrArg (fun e => ModuleCat.Hom.hom e α) h).symm

section LocalPairing

variable {n l : ℕ} {X : Type u} [TopologicalSpace X] {R : SmoothManifold n .euclidean X}

private theorem wedgeSupport (α : smoothFormValue R k) (β : smoothFormValue R l) :
    sectionSupport (wedgeValue α β).val ⊆ sectionSupport β.val := by
  apply closure_mono
  intro x hx
  change β.val x ≠ 0
  intro hz
  apply hx
  change wedge (V := TangentSpace R x) (α.val x) (β.val x) = 0
  rw [hz, map_zero]

private theorem compactOnClosedBase [CompactSpace X] (α : smoothFormValue R k) :
    IsCompact (sectionSupport α.val) := isClosed_closure.isCompact

private theorem wedgeDerivativeRightClosed (β : smoothFormValue R k) (U : ClosedForm R l) :
    regrade (R := R) (Nat.add_right_comm k l 1) (exteriorDerivativeValue R (k+l)
      (wedgeValue β U.val)) = wedgeValue (exteriorDerivativeValue R k β) U.val := by
  let K := (canonicalCalculusValue R).val
  apply Subtype.ext
  funext p
  apply Subtype.ext
  change ((cast (congrArg (fun j => ↥(K.forms j)) (Nat.add_right_comm k l 1))
    (K.d (k+l) (wedgeValue β U.val))).val p :
    ExteriorAlgebra ℝ (CotangentFiber R p)) = _
  rw [form_cast_coe K (Nat.add_right_comm k l 1) (K.d (k+l) (wedgeValue β U.val)) p]
  change (K.D (k+l) (fieldWedge β.val U.val.val) p).val =
    (wedge (V := TangentSpace R p) (k := k+1) (l := l)
      (K.D k β.val p) (U.val.val p)).val
  have hU : K.D l U.val.val = 0 := congrArg Subtype.val U.property
  have h := K.axioms.leibniz k l β.val U.val.val
    ((K.mem_forms _ _).mp β.property) ((K.mem_forms _ _).mp U.val.property) p
  simpa only [hU, Pi.zero_apply, map_zero, ZeroMemClass.coe_zero, smul_zero, add_zero] using h

private theorem pullbackRegrade {W : TopologicalSpace.Opens X}
    {T : SmoothManifold n .euclidean W} (hi : IsSmoothMap T R Subtype.val)
    {a b : ℕ} (h : a = b) (α : smoothFormValue R a) :
    pullbackValue (S := T) (T := R) Subtype.val hi b (regrade (R := R) h α) =
      regrade (R := T) h (pullbackValue (S := T) (T := R) Subtype.val hi a α) := by
  subst b
  rfl

private theorem regradeSupport {a b : ℕ} (h : a = b) (ω : smoothFormValue R a) :
    sectionSupport (regrade (R := R) h ω).val = sectionSupport ω.val := by
  subst b
  rfl

private theorem zero_of_supported_restriction_zero (W : TopologicalSpace.Opens X)
    (T : SmoothManifold n .euclidean W)
    (hT : T.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas R.smoothStructure.val W W.isOpen))
    (hi : IsSmoothMap T R Subtype.val) (ω : smoothFormValue R k)
    (hω : sectionSupport ω.val ⊆ W)
    (hz : pullbackValue (S := T) (T := R) Subtype.val hi k ω = 0) :
    ω = 0 := by
  choose E hE using open_inclusion_differential_equiv R W W.isOpen T hT hi
  let D := Specs.Geo06.TangentDifferential.differentialValue T R Subtype.val hi
  have hD (p : W) : D p = (E p).toLinearMap := by
    obtain ⟨_, _, hu⟩ := Geo06.TangentDifferential.differential_exists T R Subtype.val hi p
    exact (hu _ (Geo06.TangentDifferential.differential_spec T R Subtype.val hi p)).trans
      (hu _ (hE p)).symm
  have hp : sectionSupport (pullbackValue (S := T) (T := R) Subtype.val hi k ω).val =
      Subtype.val ⁻¹' sectionSupport ω.val :=
    (congrArg (fun L => sectionSupport
      (SmoothManifolds.FormPullbackData.pullbackField T R Subtype.val L ω.val))
      (funext hD)).trans (pullback_open_support W T E k ω.val)
  have he : sectionSupport (0 : Field T k) = ∅ := by
    change closure {p : W | (0 : Field T k) p ≠ 0} = ∅
    simp
  have hpre : Subtype.val ⁻¹' sectionSupport ω.val = (∅ : Set W) :=
    hp.symm.trans ((congrArg (fun v : smoothFormValue T k => sectionSupport v.val) hz).trans he)
  apply Subtype.ext
  funext x
  change ω.val x = 0
  by_contra hn
  have hx : x ∈ sectionSupport ω.val := subset_closure hn
  have hx' : (⟨x,hω hx⟩ : W) ∈ Subtype.val ⁻¹' sectionSupport ω.val := hx
  exact Set.notMem_empty _ (hpre ▸ hx')

set_option maxHeartbeats 4500000 in
/-- Equality of the restricted classes gives equality after multiplication
by a global closed form with compact support in the open set. -/
private theorem wedgeClassOfRestriction [CompactSpace X]
    (W : TopologicalSpace.Opens X) (T : SmoothManifold n .euclidean W)
    (hT : T.smoothStructure.val = maximalExtension ⊤
      (openSubsetAtlas R.smoothStructure.val W W.isOpen))
    (hi : IsSmoothMap T R Subtype.val) (U : ClosedForm R l)
    (hU : sectionSupport U.val.val ⊆ W) (α β : ClosedForm R k)
    (hr : deRhamPullbackValue (S := T) (T := R) Subtype.val hi (.ofNat k)
      (deRhamClassValue R k α) =
      deRhamPullbackValue (S := T) (T := R) Subtype.val hi (.ofNat k)
      (deRhamClassValue R k β)) :
    (canonicalCalculusValue R).val.classOf (k+l)
      (closedWedge (canonicalCalculusValue R).val α U) =
    (canonicalCalculusValue R).val.classOf (k+l)
      (closedWedge (canonicalCalculusValue R).val β U) := by
  let K := (canonicalCalculusValue R).val
  let J := (canonicalCalculusValue T).val
  let F := Geo06.DeRhamComplex.pullback (canonicalCalculusValue T) (canonicalCalculusValue R)
    Subtype.val hi
  let γ : K.closed (k+l) := closedWedge K (α - β) U
  change J.classOf k (F.closed k α) = J.classOf k (F.closed k β) at hr
  have hz : J.classOf k (F.closed k (α - β)) = 0 := by
    exact (map_sub ((J.classOf k).comp (F.closed k)) α β).trans (sub_eq_zero.mpr hr)
  have hex := (Geo06.DeRhamComplex.class_zero_iff_exact J k _).mp hz
  have hs : sectionSupport γ.val.val ⊆ sectionSupport U.val.val :=
    wedgeSupport (α - β).val U.val
  have proveEq (he : γ.val ∈ K.exact (k+l)) :
      K.classOf (k+l) (closedWedge K α U) = K.classOf (k+l) (closedWedge K β U) := by
    have hz' := (Geo06.DeRhamComplex.class_zero_iff_exact K (k+l) γ).mpr he
    let f := (LinearMap.compr₂ (closedWedgeLinear K k l) (K.classOf (k+l))).flip U
    exact sub_eq_zero.mp ((map_sub f α β).symm.trans hz')
  apply proveEq
  have hrestrict : F.forms (k+l) γ.val =
      wedgeValue (F.closed k (α - β)).val (F.closed l U).val := by
    exact congrArg Subtype.val (closed_pullback_wedge F k l (α - β) U)
  cases k with
  | zero =>
    have hzclosed : F.closed 0 (α - β) = 0 :=
      Subtype.ext (show (F.closed 0 (α - β)).val = 0 from hex)
    let L := (closedWedgeLinear J 0 l).flip (F.closed l U)
    have hw : closedWedge J (F.closed 0 (α - β)) (F.closed l U) = 0 :=
      (congrArg L hzclosed).trans (map_zero L)
    have hzero : pullbackValue (S := T) (T := R) Subtype.val hi (0+l) γ.val = 0 :=
      congrArg Subtype.val ((closed_pullback_wedge F 0 l (α - β) U).trans hw)
    have hγ := zero_of_supported_restriction_zero W T hT hi γ.val (hs.trans hU) hzero
    exact hγ.symm ▸ Submodule.zero_mem (K.exact (0+l))
  | succ k =>
    obtain ⟨b, hb⟩ := hex
    let δ : smoothFormValue T (k+l) := wedgeValue b (F.closed l U).val
    let e : k+1+l = k+l+1 := (Nat.add_right_comm k l 1).symm
    have hcompact : IsCompact (sectionSupport (F.closed l U).val.val) := by
      choose L hL using open_inclusion_differential_equiv R W W.isOpen T hT hi
      have hD (p : W) : Specs.Geo06.TangentDifferential.differentialValue T R Subtype.val hi p =
          (L p).toLinearMap := by
        obtain ⟨_, _, hu⟩ := Geo06.TangentDifferential.differential_exists T R Subtype.val hi p
        exact (hu _ (Geo06.TangentDifferential.differential_spec T R Subtype.val hi p)).trans
          (hu _ (hL p)).symm
      change IsCompact (sectionSupport (SmoothManifolds.FormPullbackData.pullbackField T R
        Subtype.val (Specs.Geo06.TangentDifferential.differentialValue T R Subtype.val hi)
        U.val.val))
      rw [show Specs.Geo06.TangentDifferential.differentialValue T R Subtype.val hi =
        (fun p => (L p).toLinearMap) from funext hD]
      exact pullback_open_compact W T L l U.val.val (compactOnClosedBase U.val) hU
    have hc : IsCompact (sectionSupport δ.val) :=
      hcompact.of_isClosed_subset isClosed_closure (wedgeSupport b (F.closed l U).val)
    have hδ : exteriorDerivativeValue T (k+l) δ =
        pullbackValue (S := T) (T := R) Subtype.val hi (k+l+1) (regrade (R := R) e γ.val) := by
      rw [pullbackRegrade]
      change _ = regrade (R := T) e (F.forms (k+1+l) γ.val)
      have hw := (congrArg
        (fun v : smoothFormValue T (k+1) => wedgeValue (S := T) v (F.closed l U).val) hb).trans
        hrestrict.symm
      have hd := wedgeDerivativeRightClosed (R := T) b (F.closed l U)
      have hdd := congrArg (regrade (R := T) e) (hd.trans hw)
      have hcancel {a b : ℕ} (e : a = b) (v : smoothFormValue T b) :
          regrade (R := T) e (regrade (R := T) e.symm v) = v := by
        subst b
        rfl
      exact (hcancel e (exteriorDerivativeValue T (k+l) δ)).symm.trans hdd
    have hω : sectionSupport (regrade (R := R) e γ.val).val ⊆ W := by
      exact (regradeSupport (R := R) e γ.val).le.trans (hs.trans hU)
    obtain ⟨ξ, hξ⟩ := extendPrimitive W T hT hi (k+l) (regrade (R := R) e γ.val)
      (compactOnClosedBase (regrade (R := R) e γ.val)) hω δ hc hδ
    have castExact {a b : ℕ} (e : a = b) (ω : smoothFormValue R a) :
        regrade (R := R) e ω ∈ K.exact b → ω ∈ K.exact a := by
      subst b
      exact id
    apply castExact e _
    exact ⟨ξ, hξ⟩

end LocalPairing

open SmoothManifolds.LocalIntegrationData (CompactTopForm)
open SmoothManifolds.ExteriorDerivativeData (HasExteriorDerivative)
open private topFormOfCompactForm from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration

/-- Stokes on the closed base makes the integral descend to cohomology. -/
private theorem integralsAgree [CompactSpace M] (hd : 0 < d)
    (hS : intrinsicBoundary S = ∅) (o : Orientation S)
    (α β : ClosedForm S d) (hα : IsCompact (sectionSupport α.val.val))
    (hβ : IsCompact (sectionSupport β.val.val))
    (h : deRhamClassValue S d α = deRhamClassValue S d β) :
    integrateValue o α.val hα = integrateValue o β.val hβ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  let K := (canonicalCalculusValue S).val
  let integral := Specs.Geo06.OrientedIntegration.integralValue o
  have hI := Geo06.OrientedIntegration.integral_spec o
  have hz : K.classOf (j+1) (α - β) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨ξ, hξ⟩ := (Geo06.DeRhamComplex.class_zero_iff_exact K (j+1) _).mp hz
  let η := (α - β).val
  let A := topFormOfCompactForm (canonicalCalculusValue S) rfl ⟨α.val, hα⟩
  let B := topFormOfCompactForm (canonicalCalculusValue S) rfl ⟨β.val, hβ⟩
  let Z := topFormOfCompactForm (canonicalCalculusValue S) rfl
    ⟨η, compactOnClosedBase η⟩
  have hξs := (K.mem_forms j ξ.val).mp ξ.property
  have hD : HasExteriorDerivative (cotangentValue S) ξ.val Z.field := by
    have hd' : HasExteriorDerivative (cotangentValue S) ξ.val (K.d j ξ).val :=
      K.coordinates j ξ.val hξs
    have he' : (K.d j ξ).val = Z.field := congrArg Subtype.val hξ
    exact he' ▸ hd' 
  have hzero : integral Z = 0 :=
    SmoothManifolds.OrientedTopDegreeResults.derivative_integral_zero S hS o
      (cotangentValue S) integral hI ξ.val
      (SmoothManifolds.ExteriorDerivativeResults.smooth_regular
        (cotangentValue S) j (formBundleValue S j) ξ.val 1 hξs)
      (compactOnClosedBase ξ) Z hD
  have hfield : A.field = Z.field + B.field := by
    change α.val.val = α.val.val - β.val.val + β.val.val
    exact (sub_add_cancel _ _).symm
  have he := hI.1 Z B A hfield
  change integral A = integral B
  exact he.trans ((congrArg (· + integral B) hzero).trans (zero_add _))

private theorem closedPushforward {hP : IsOrdinaryProduct S S P} {o : Orientation S}
    (I : ProjectionIntegration hP o) (hcomm : I.commutes)
    (ω : ClosedForm P (k+d)) :
    I.forms k ω.val ∈ (canonicalCalculusValue S).val.closed k := by
  have h := hcomm k ω.val
  change exteriorDerivativeValue S k (I.forms k ω.val) = 0
  refine h.symm.trans ?_
  have hz : (exteriorDerivativeValue P (k+d)).toFun ω.val = 0 := ω.property
  have hzero {a b : ℕ} (e : a = b) : regrade (R := P) e 0 = 0 := by
    subst b
    rfl
  exact (congrArg (fun x => I.forms (k+1) (regrade (R := P) (Nat.add_right_comm k d 1) x)) hz).trans
    ((congrArg (I.forms (k+1)).toFun (hzero _)).trans (map_zero (I.forms (k+1))))

private theorem pairingConsequences [CompactSpace M] (hd : 0 < d)
    (hS : intrinsicBoundary S = ∅) (hP : IsOrdinaryProduct S S P) (o : Orientation S)
    (I : ProjectionIntegration hP o) (hcomm : I.commutes)
    (happly : I.class_apply) (htop : I.top)
    (U : ClosedForm P d) (hΔ : IsSmoothMap S P (fun x : M => (x,x)))
    (hpair : ∀ (k : ℕ) (η : deRhamValue P (.ofNat k)),
      I.classes k (wedgeWithDiagonal U k η) =
        deRhamPullbackValue (S := S) (T := P) (fun x : M => (x,x)) hΔ (.ofNat k) η) :
    IsDiagonalPairing hP o I U hΔ := by
  refine ⟨hpair, ?_, fun k α => (hpair k _).trans (diagonalSecondPullback hP hΔ (.ofNat k) α)⟩
  intro η
  let γ := closedWedge (canonicalCalculusValue P).val U η
  let β := (Geo06.DeRhamComplex.pullback (canonicalCalculusValue S) (canonicalCalculusValue P)
    (fun x : M => (x,x)) hΔ).closed d η
  let ξ : ClosedForm S d := ⟨I.forms d γ.val, closedPushforward I hcomm γ⟩
  have hγ : wedgeWithDiagonal U d (deRhamClassValue P d η) =
      deRhamClassValue P (d+d) γ :=
    mul_class (canonicalCalculusValue P).val (deRhamAlgebraValue P).property _ _ _ _
  have h := hpair d (deRhamClassValue P d η)
  rw [hγ, happly d γ ξ.property] at h
  have he := integralsAgree hd hS o ξ β (compactOnClosedBase ξ.val)
    (compactOnClosedBase β.val) h
  exact ⟨compactOnClosedBase γ.val, compactOnClosedBase β.val,
    (htop γ.val (compactOnClosedBase γ.val) (compactOnClosedBase ξ.val)).trans he⟩


open Specs.Geo0702.Euler.DiagonalTube (scale)
open SmoothManifolds.InteriorHomotopyData (HomotopyTime timeZero timeOne)
open Specs.Geo0702.Core.Geodesics
open P202.Geometry.ConvexNormalNeighborhoods (endpointMap_zero inverse_base)
open private scale_smoothAt from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalTube
open private regrade_val wedge_cast_right field_cast_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.ProductIntegration

/-- Contract the very tube supporting the cutoff form, by scaling the
inverse endpoint vector before applying the endpoint map again. -/
private theorem endpointContraction (g : RiemannianMetric S)
    (ε : ℝ) (hε : 0 < ε) (h : OpenPartialHomeomorph (Phase S) (M × M))
    (hs : h.source = {w | tangentNorm g w.1 w.2 < ε})
    (he : EqOn h (endpointMap S (riemannianGeodesicFamilyValue g)) h.source) :
    ∃ H : HomotopyTime × h.target → M × M, Continuous H ∧
      (∀ z, H (timeZero, z) = (z.val.1, z.val.1)) ∧
      (∀ z, H (timeOne, z) = z.val) := by
  let F := riemannianGeodesicFamilyValue g
  let lift : HomotopyTime × h.target → Phase S :=
    fun z => scale z.1.val (h.symm z.2.val)
  have hlift (z : HomotopyTime × h.target) : lift z ∈ h.source := by
    have hw := h.map_target z.2.property
    rw [hs] at hw ⊢
    change P202.MetricData.tangentNorm g (h.symm z.2.val).1 (z.1.val • (h.symm z.2.val).2) < ε
    rw [P202.Geometry.SmoothMetrics.tangentNorm_smul, abs_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left
      (P202.Geometry.SmoothMetrics.tangentNorm_nonneg g _ _) z.1.property.2).trans_lt hw
  have hinv : Continuous (fun z : h.target => h.symm z.val) :=
    continuousOn_iff_continuous_domRestrict.mp h.symm.continuousOn
  have hscale : Continuous (fun z : ℝ × Phase S => scale z.1 z.2) :=
    continuous_iff_continuousAt.mpr fun z => (scale_smoothAt S z).1
  have hl : Continuous lift :=
    hscale.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hinv.comp continuous_snd))
  refine ⟨h ∘ lift, continuousOn_univ.mp
    (h.continuousOn.comp hl.continuousOn fun z _ => hlift z), ?_, ?_⟩
  · intro z
    change h ⟨(h.symm z.val).1, (0 : ℝ) • (h.symm z.val).2⟩ = _
    rw [zero_smul, he (show (⟨(h.symm z.val).1, 0⟩ : Phase S) ∈ h.source by
      rw [hs]
      simpa only [mem_ofPred_eq, P202.Geometry.SmoothMetrics.tangentNorm_zero] using hε)]
    rw [endpointMap_zero (leviCivitaConnectionValue g) F
      (riemannianGeodesicFamily_spec g), inverse_base F h he z.property]
  · intro z
    change h ⟨(h.symm z.val).1, (1 : ℝ) • (h.symm z.val).2⟩ = _
    rw [one_smul, Sigma.eta, h.right_inv z.property]

open Specs.Geo0702.Euler.Pfaffian (frameDomainValue)

private theorem projectedWedge (hP : IsOrdinaryProduct S S P) (o : Orientation S)
    (I : ProjectionIntegration hP o) (hproj : I.projection)
    (U : smoothFormValue P d) (β : smoothFormValue S k)
    (hnorm : regrade (R := S) (Nat.add_zero k) (wedgeValue β
      (I.forms 0 (regrade (R := P) (Nat.zero_add d).symm U))) = β) :
    I.forms k (wedgeValue (S := P)
      (pullbackValue (S := P) (T := S) Prod.fst hP.1.1 k β) U) = β := by
  let u := pullbackValue (S := P) (T := S) Prod.fst hP.1.1 k β
  let γ := wedgeValue (S := P) u U
  have hp := hproj k 0 β (regrade (R := P) (Nat.zero_add d).symm U)
  have hω : regrade (R := P) (Nat.add_assoc k 0 d).symm
      (wedgeValue (S := P) u (regrade (R := P) (Nat.zero_add d).symm U)) =
      regrade (R := P) (congrArg (· + d) (Nat.add_zero k)).symm γ := by
    apply Subtype.ext
    rw [regrade_val P, regrade_val P]
    change cast (congrArg (Field P) (Nat.add_assoc k 0 d).symm)
      (fieldWedge (S := P) u.val (regrade (R := P) (Nat.zero_add d).symm U).val) =
        cast _ (fieldWedge (S := P) u.val U.val)
    rw [regrade_val P, wedge_cast_right (Nat.zero_add d).symm,
      field_cast_comp (congrArg (k + ·) (Nat.zero_add d).symm) (Nat.add_assoc k 0 d).symm]
  have hp' := (congrArg (I.forms (k+0)) hω).symm.trans hp
  have hc {a b : ℕ} (e : a = b) (ω : smoothFormValue P (a+d)) :
      regrade (R := S) e.symm
        (I.forms b (regrade (R := P) (congrArg (· + d) e) ω)) = I.forms a ω := by
    subst b
    rfl
  exact (hc (Nat.add_zero k).symm γ).symm.trans
    ((congrArg (regrade (R := S) (Nat.add_zero k)) hp').trans hnorm)

private theorem pairingFromContraction [CompactSpace M]
    (hP : IsOrdinaryProduct S S P) (o : Orientation S) (I : ProjectionIntegration hP o)
    (hΔ : IsSmoothMap S P (fun x : M => (x,x))) (U : ClosedForm P d)
    (he : Even d) (hcomm : I.commutes) (happly : I.class_apply) (hproj : I.projection)
    (hnorm : ∀ (k : ℕ) (β : smoothFormValue S k),
      regrade (R := S) (Nat.add_zero k) (wedgeValue β
        (I.forms 0 (regrade (R := P) (Nat.zero_add d).symm U.val))) = β)
    (W : TopologicalSpace.Opens (M × M)) (hU : sectionSupport U.val.val ⊆ W)
    (hH : ∃ H : HomotopyTime × W → M × M, Continuous H ∧
      (∀ z, H (timeZero, z) = (z.val.1, z.val.1)) ∧
      (∀ z, H (timeOne, z) = z.val)) :
    ∀ (k : ℕ) (η : deRhamValue P (.ofNat k)),
      I.classes k (wedgeWithDiagonal U k η) =
        deRhamPullbackValue (S := S) (T := P) (fun x : M => (x,x)) hΔ (.ofNat k) η := by
  intro k η
  let A := canonicalCalculusValue S
  let B := canonicalCalculusValue P
  have hsurj : Function.Surjective (B.val.classOf k) :=
    Submodule.mkQ_surjective (B.val.boundaries k)
  obtain ⟨α, hα⟩ := hsurj η
  change B.val.classOf k α = η at hα
  subst η
  let D := frameDomainValue P W W.isOpen
  let C := canonicalCalculusValue D.manifold
  let j : W → M × M := Subtype.val
  let r : W → M := Prod.fst ∘ j
  let Δ : M → M × M := fun x => (x,x)
  have hj : IsSmoothMap D.manifold P j := D.smooth_inclusion
  have hr : IsSmoothMap D.manifold S r := fun z =>
    SmoothManifolds.manifoldContDiffAt_comp P.smoothStructure.property.1.1 (hj z) (hP.1.1 (j z))
  have hdr : IsSmoothMap D.manifold P (Δ ∘ r) := fun z =>
    SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hr z) (hΔ (r z))
  let J := Geo06.DeRhamComplex.pullback C B j hj
  let R := Geo06.DeRhamComplex.pullback C A r hr
  let L := Geo06.DeRhamComplex.pullback C B (Δ ∘ r) hdr
  let F := Geo06.DeRhamComplex.pullback B A Prod.fst hP.1.1
  let G := Geo06.DeRhamComplex.pullback A B Δ hΔ
  let β := G.closed k α
  have hhom := Geo06.DeRhamHomotopyInvariance.homotopy_invariance C B _ _ hdr hj hH
    L J (.ofNat k)
  have hcomp₁ := Geo06.DeRhamAlgebra.pullback_comp R G L (.ofNat k)
  have hcomp₂ := Geo06.DeRhamAlgebra.pullback_comp J F R (.ofNat k)
  have hmaps : J.cohomologyZValue (.ofNat k) =
      G.cohomologyZValue (.ofNat k) ≫
        (F.cohomologyZValue (.ofNat k) ≫ J.cohomologyZValue (.ofNat k)) :=
    hhom.symm.trans (hcomp₁.trans (congrArg (fun h => G.cohomologyZValue (.ofNat k) ≫ h) hcomp₂))
  have hres : deRhamPullbackValue j hj (.ofNat k) (B.val.classOf k α) =
      deRhamPullbackValue j hj (.ofNat k) (B.val.classOf k (F.closed k β)) := by
    have h := congrArg (fun e => ModuleCat.Hom.hom e (B.val.classOf k α)) hmaps
    change (J.cohomologyValue k) (B.val.classOf k α) =
      (J.cohomologyValue k) (F.cohomologyValue k (G.cohomologyValue k (B.val.classOf k α))) at h
    have hG := Geo06.DeRhamComplex.pullback_class G k α
    have hF := Geo06.DeRhamComplex.pullback_class F k β
    exact h.trans (congrArg (J.cohomologyValue k)
      ((congrArg (F.cohomologyValue k) hG).trans hF))
  have hw := wedgeClassOfRestriction W D.manifold D.induced hj U hU α (F.closed k β) hres
  let γ := closedWedge B.val (F.closed k β) U
  have hγ : I.forms k γ.val = β.val :=
    projectedWedge hP o I hproj U.val β.val (hnorm k β.val)
  change I.classes k (wedgeWithDiagonal U k (deRhamClassValue P k α)) =
    A.val.classOf k β
  have hclass : wedgeWithDiagonal U k (deRhamClassValue P k α) =
      deRhamClassValue P (k+d) γ := (wedgeWithDiagonal_class U α he).trans hw
  exact (congrArg (I.classes k) hclass).trans
    ((happly k γ (closedPushforward I hcomm γ)).trans
      (congrArg (A.val.classOf k) (Subtype.ext hγ)))


open SmoothManifolds (ModelKind)
open SmoothManifolds.BoundaryOrientationData (castExterior)
open SmoothManifolds.FormPullbackData (pullbackField)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Geo0702.ProductIntegration (fiberDiffeomorph properSubmersion)
open private integral_of_positive_pullback eval_zero_degree wedge_degree_zero_right
  fin_append_empty evaluate_field_regrade cast_pullbackField fiber_snd_derivative vertical_snd
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.ProductIntegration
open private asFiberSubmersion from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.ClosedFiberIntegration
open private fiber_form_unique from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

private theorem pullbackFieldCongr
    {a b : ℕ} {i j : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : SmoothManifold a i X} {B : SmoothManifold b j Y}
    {f g : X → Y} (e : f = g) (hf : IsSmoothMap A B f) (hg : IsSmoothMap A B g)
    (ω : Field B k) :
    pullbackField A B f (differentialValue A B f hf) ω =
      pullbackField A B g (differentialValue A B g hg) ω := by
  subst g
  rfl

private theorem formsPullbackComp
    {a b c : ℕ} {i j l : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : SmoothManifold a i X} {B : SmoothManifold b j Y} {C : SmoothManifold c l Z}
    (f : X → Y) (g : Y → Z) (hf : IsSmoothMap A B f) (hg : IsSmoothMap B C g)
    (hgf : IsSmoothMap A C (g ∘ f)) (ω : smoothFormValue C k) :
    pullbackValue (g ∘ f) hgf k ω = pullbackValue f hf k (pullbackValue g hg k ω) := by
  apply Subtype.ext
  exact Geo06.FormPullback.pullback_comp A B C f g hf hg _ _ _
    (Geo06.TangentDifferential.differential_spec A B f hf)
    (Geo06.TangentDifferential.differential_spec B C g hg)
    (Geo06.TangentDifferential.differential_spec A C (g ∘ f) hgf) k ω.val

/-- A normalized restriction to each oriented fibre is the scalar one
after pushforward in degree zero. -/
private theorem normalizedProjection (hP : IsOrdinaryProduct S S P)
    (o : Orientation S) (I : ProjectionIntegration hP o) (hclosed : _root_.Geo0702.IsClosedManifold S)
    (ho : I.fiber_orientation) (hev : I.evaluation) (U : smoothFormValue P d)
    (hU : ∀ x : M, ∃ hf : IsSmoothMap S P (fun y : M => (x,y)),
      let β := (pullbackValue (S := S) (T := P) (fun y : M => (x,y)) hf d).toFun U
      ∃ hc : IsCompact (sectionSupport β.val), integrateValue o β hc = 1) :
    ∀ (k : ℕ) (β : smoothFormValue S k),
      regrade (R := S) (Nat.add_zero k) (wedgeValue β
        (I.forms 0 (regrade (R := P) (Nat.zero_add d).symm U))) = β := by
  intro k α
  let W := I.forms 0 (regrade (R := P) (Nat.zero_add d).symm U)
  suffices hscalar : ∀ y : M, evaluate (TangentSpace S y) 0 (W.val y) Fin.elim0 = 1 by
    apply Subtype.ext
    funext y
    change wedge (V := TangentSpace S y) (k := k) (l := 0) (α.val y) (W.val y) = α.val y
    rw [wedge_degree_zero_right, ← eval_zero_degree _ (Fin.elim0 : Fin 0 → TangentSpace S y),
      hscalar, one_smul]
  intro y
  obtain ⟨hf, hβ, hOne⟩ := hU y
  let β := pullbackValue (fun z : M => (y,z)) hf d U
  let B := topFormOfCompactForm (canonicalCalculusValue S) rfl ⟨β, hβ⟩
  have H := properSubmersion hclosed hP
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hP.1.1
    (asFiberSubmersion H) I.vertical y
  obtain ⟨q, η, hq, hη, hval⟩ := hev 0 (regrade (Nat.zero_add d).symm U) y G Fin.elim0
  obtain ⟨hg, hpos⟩ := ho y G
  let s : fiber (@Prod.fst M M) y → M := fun z => z.val.2
  let f : Diffeomorph G.manifold.smoothStructure.val S.smoothStructure.val :=
    ⟨(fiberDiffeomorph hP y G).toEquiv.symm, hg, (fiberDiffeomorph hP y G).contDiff_toFun⟩
  let E (z : fiber (@Prod.fst M M) y) := (G.tangent.equiv z).trans (vertical_snd hP z.val)
  have hE' (z : fiber (@Prod.fst M M) y) := fiber_snd_derivative hP G z hg
  have hE (z : fiber (@Prod.fst M M) y) :
      SmoothManifolds.DifferentialData.IsDifferential G.manifold S s z (E z).toLinearMap := by
    rw [← hE' z]
    exact Geo06.TangentDifferential.differential_spec G.manifold S s hg z
  let e := projectionRank d
  let u := cast (congrArg (Field P) e.symm) U.val
  let γ := pullbackField G.manifold S s (fun z => (E z).toLinearMap)
    (cast (congrArg (Field S) e.symm) B.field)
  have hfield : γ = pullbackField G.manifold P Subtype.val
      (differentialValue G.manifold P Subtype.val G.tangent.inclusion_smooth) u := by
    have hfun : (fun z : M => (y,z)) ∘ s = (Subtype.val : fiber (@Prod.fst M M) y → M × M) := by
      funext z
      exact Prod.ext z.property.symm rfl
    have hgf : IsSmoothMap G.manifold P ((fun z : M => (y,z)) ∘ s) :=
      hfun.symm ▸ G.tangent.inclusion_smooth
    have hcomp := Geo06.FormPullback.pullback_comp G.manifold S P s (fun z : M => (y,z))
      hg hf (fun z => (E z).toLinearMap) _ _ hE
      (Geo06.TangentDifferential.differential_spec S P _ hf)
      (Geo06.TangentDifferential.differential_spec G.manifold P _ hgf) _ u
    rw [show pullbackField S P (fun z : M => (y,z))
        (differentialValue S P (fun z => (y,z)) hf) u = cast (congrArg (Field S) e.symm) B.field
      from (cast_pullbackField e.symm _ _ U.val).symm] at hcomp
    exact hcomp.symm.trans (pullbackFieldCongr (A := G.manifold) (B := P) hfun hgf G.tangent.inclusion_smooth u)
  have hinput : cast (congrArg (Field P) (congrArg (0 + ·) e).symm)
        (regrade (R := P) (Nat.zero_add d).symm U).val =
      cast (congrArg (Field P) (Nat.zero_add _).symm) u := by
    rw [regrade_val, field_cast_comp (Nat.zero_add d).symm (congrArg (0 + ·) e).symm]
    change _ = cast (congrArg (Field P) (Nat.zero_add _).symm)
      (cast (congrArg (Field P) e.symm) U.val)
    rw [field_cast_comp e.symm (Nat.zero_add _).symm]
  rw [hinput] at hη
  have hγ : IsFiberForm G (cast (congrArg (Field P) (Nat.zero_add _).symm) u)
      (Fin.elim0 : Fin 0 → TangentSpace S y) γ := by
    intro z lift w _
    have hL (i : Fin ((d+d)-d)) :
        differentialValue G.manifold P Subtype.val G.tangent.inclusion_smooth z (w i) =
          (G.tangent.equiv z (w i)).val := (G.tangent.equiv_eq z (w i)).symm
    rw [hfield, fin_append_empty, evaluate_field_regrade, Geo06.FormPullback.pullback_apply]
    exact congrArg (evaluate (TangentSpace P z.val) _ (u z.val)) (funext hL)
  have hηeq : η.field = γ := fiber_form_unique G _ _ hη hγ
  have hpos' (z : fiber (@Prod.fst M M) y) (w : DeterminantLine G.manifold z)
      (hw : IsPositive (q.val z) w) :
      IsPositive (o.val (f.toEquiv z))
        (castExterior e (exteriorEquiv (E := TangentSpace G.manifold z)
          (F := TangentSpace S z.val.2) ((d+d)-d) (E z) w)) := by
    have hw' : IsPositive (fiberRay G I.orientation z) w :=
      hq ▸ hw
    have hz := hpos z w hw'
    rw [hE' z] at hz
    exact hz
  exact hval.trans ((integral_of_positive_pullback e f E hE q o hpos' η B hηeq).trans hOne)


private theorem supportOfIdentityPullback {Q : SmoothManifold (d+d) .euclidean (M × M)}
    (hi : IsSmoothMap P Q id) (ω : smoothFormValue Q k) :
    sectionSupport (pullbackValue (S := P) (T := Q) id hi k ω).val ⊆ sectionSupport ω.val := by
  apply closure_mono
  intro x hx hzero
  apply hx
  change SmoothManifolds.FormPullbackData.fiberPullback
    (V := TangentSpace P x) (W := TangentSpace Q x) k (differentialValue P Q id hi x) (ω.val x) = 0
  rw [hzero, map_zero]

private theorem transportFibreNormalization
    {Q : SmoothManifold (d+d) .euclidean (M × M)}
    (hP : IsOrdinaryProduct S S P) (hi : IsSmoothMap P Q id) (o : Orientation S)
    (ω : smoothFormValue Q d)
    (hQ : ∀ x : M, ∃ hf : IsSmoothMap S Q (fun y : M => (x,y)),
      let β := (pullbackValue (S := S) (T := Q) (fun y : M => (x,y)) hf d).toFun ω
      ∃ hc : IsCompact (sectionSupport β.val), integrateValue o β hc = 1) :
    ∀ x : M, ∃ hf : IsSmoothMap S P (fun y : M => (x,y)),
      let β := (pullbackValue (S := S) (T := P) (fun y : M => (x,y)) hf d).toFun
        (pullbackValue (S := P) (T := Q) id hi d ω)
      ∃ hc : IsCompact (sectionSupport β.val), integrateValue o β hc = 1 := by
  intro x
  obtain ⟨hf₀, hβ⟩ := hQ x
  let f : M → M × M := fun y => (x,y)
  have hf : IsSmoothMap S P f := (hP.1.2.2 S f).mpr
    ⟨smoothConstant S S x, SmoothManifolds.manifoldContDiff_id ⊤ _ S.smoothStructure.property.1⟩
  have hcomp := formsPullbackComp (A := S) (B := P) (C := Q) f id hf hi hf₀ ω
  let normalized (β : smoothFormValue S d) : Prop :=
    ∃ hc : IsCompact (sectionSupport β.val), integrateValue o β hc = 1
  exact ⟨hf, (congrArg normalized hcomp).mp hβ⟩

set_option maxHeartbeats 6000000 in
/-- Conditional diagonal pairing using the normalized cutoff-form construction. -/
theorem diagonalPairing_conditional (cutoff : diagonalFormType.{u}) : diagonalPairingType.{u} := by
  intro m M _ S hm g o hclosed
  have hd : 0 < 2*m := by omega
  have he : Even (2*m) := ⟨m, by omega⟩
  let _ : CompactSpace M := ⟨hclosed.1⟩
  obtain ⟨b, hC, e, hb, heuler, h0, hp, ψ, hψ, hperiod, hcut⟩ := cutoff hm g o hclosed
  obtain ⟨ε, r₀, r₁, h, P₀, χ, ρ, θ, U₀, hr₀, hr₀₁, hr₁ε, hs, hdom,
    hh, hP₀, hχ, hrange, hnear, hfar, hρ, hθ₀, hθ₁, hθform, hθ, hsupport, hU₀,
    htube, hrestr, hfib₀⟩ := hcut
  have hε := hr₀.trans (hr₀₁.trans hr₁ε)
  clear htube hθ hθform hθ₀ hθ₁ hρ hfar hnear hrange hχ hperiod hψ θ ρ χ ψ hp h0
  obtain ⟨P, hP, hPa⟩ := endpointProduct S hclosed.2
  have hId : IsSmoothMap P P₀ id := by
    change ManifoldContDiff ⊤ P.smoothStructure.val P₀.smoothStructure.val id
    rw [hP₀, ← hPa]
    exact SmoothManifolds.manifoldContDiff_id ⊤ _ P.smoothStructure.property.1
  let Δ : M → M × M := fun x => (x,x)
  have hΔ : IsSmoothMap S P Δ := (hP.1.2.2 S Δ).mpr
    ⟨SmoothManifolds.manifoldContDiff_id ⊤ _ S.smoothStructure.property.1,
      SmoothManifolds.manifoldContDiff_id ⊤ _ S.smoothStructure.property.1⟩
  let F := Geo06.DeRhamComplex.pullback (canonicalCalculusValue P)
    (canonicalCalculusValue P₀) id hId
  let U : ClosedForm P (2*m) := F.closed (2*m) ⟨U₀, hU₀⟩
  have hUs : sectionSupport U.val.val ⊆ h.target :=
    (supportOfIdentityPullback (P := P) (Q := P₀) hId U₀).trans hsupport
  obtain ⟨hΔ₀, hΔeq⟩ := hrestr
  have hΔU : pullbackValue (S := S) (T := P) Δ hΔ (2*m) U.val = e :=
    (formsPullbackComp (A := S) (B := P) (C := P₀) Δ id hΔ hId hΔ₀ U₀).symm.trans hΔeq
  have hfib := transportFibreNormalization hP hId o U₀ hfib₀
  obtain ⟨I, ho, hbase, hev, hcomm, hedge, hproj, _, _, _, htop, happly, _⟩ :=
    Geo0702.ProductIntegration.productPushforward hd he hclosed hP o
  let W : TopologicalSpace.Opens (M × M) := ⟨h.target, h.open_target⟩
  have hH : ∃ H : HomotopyTime × W → M × M, Continuous H ∧
      (∀ z, H (timeZero, z) = (z.val.1, z.val.1)) ∧
      (∀ z, H (timeOne, z) = z.val) := endpointContraction g ε hε h hs hh
  have hpair := pairingFromContraction hP o I hΔ U he hcomm happly hproj
    (normalizedProjection hP o I hclosed ho hev U.val hfib) W hUs hH
  have hresult : IsDiagonalPairing hP o I U hΔ :=
    pairingConsequences hd hclosed.2 hP o I hcomm happly htop U hΔ hpair
  exact ⟨P₀, P, hP, hId, hΔ, I, ε, h, e, U₀, U, hε, hs, hdom, hh, hP₀, hPa, hsupport,
    ⟨b, hC, hb, heuler⟩, rfl, hΔU, hfib, ho, hbase, hev, hcomm, hedge, hproj, htop, happly,
    hresult⟩

end Geo0702.Euler.DiagonalPairing

universe v8_closure_3c9e31eb7dc0f692_u0
theorem _root_.«Geo0702».«Euler».«DiagonalPairing».«diagonalPairing» : _root_.«Specs».«Geo0702».«Euler».«DiagonalPairing».«diagonalPairingType».{v8_closure_3c9e31eb7dc0f692_u0} :=
  @_root_.«Geo0702».«Euler».«DiagonalPairing».«diagonalPairing_conditional».{v8_closure_3c9e31eb7dc0f692_u0} (@_root_.«Geo0702».«Euler».«DiagonalForm».«diagonalForm».{v8_closure_3c9e31eb7dc0f692_u0})
