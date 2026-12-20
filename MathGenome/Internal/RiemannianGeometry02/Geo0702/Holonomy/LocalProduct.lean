import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussLemma
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LocalProduct
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductMetric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductGeometry
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.CommutingFields
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.PlaqueOverlap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.SplittingLeaves
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureAlgebra

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Geo0702.Holonomy.LocalProduct

open Specs.Geo0702.Holonomy.LocalProduct
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)
open Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
open P202.Geometry.ConnectionForms (local_frame_representative covOn_global section_smul_apply)
open Set Filter
open scoped Topology

universe u

theorem two_adapted_charts : TwoAdaptedCharts.{u} := by
  intro n k l M _ S C E F hC hE hF
  exact ⟨(Geo06.FrobeniusCoordinates.adapted_coordinates (tangentDistribution E)).mp
      (SplittingLeaves.parallel_involutive C E hC hE),
    (Geo06.FrobeniusCoordinates.adapted_coordinates (tangentDistribution F)).mp
      (SplittingLeaves.parallel_involutive C F hC hF)⟩

section LocalGeometry

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M}

open SmoothManifolds.ModelData SmoothManifolds.FrobeniusData
open Specs.Geo0702.Holonomy.SplittingLeaves (canonicalCotangent)
open SmoothManifolds.GlobalLeaves (transverseLinear)

private theorem transverse_surjective (n k : ℕ) :
    Function.Surjective (transverseLinear (n := n) k) := by
  intro w
  let v : Euclidean n := fun i =>
    if h : k ≤ i.val then w ⟨i.val - k, by omega⟩ else 0
  refine ⟨v, ?_⟩
  funext j
  change v ⟨k + j.val, by omega⟩ = w j
  simp only [v, dite_eq_left (show k ≤ k + j.val by omega), Nat.add_sub_cancel_left]

private theorem ker_transverseCoordinates
    (E : SmoothSubbundle (tangentBundle S) k) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (had : IsAdaptedChart (tangentDistribution E) e he)
    (p : M) (hp : p ∈ e.source) :
    LinearMap.ker ((transverseLinear (n := n) k).toLinearMap.comp
      ((canonicalCotangent S).tangent.fiberCoordinates.equiv e he p hp).toLinearMap) =
      E.fiber p := by
  ext v
  rw [LinearMap.mem_ker]
  change _ ↔ v ∈ (tangentDistribution E).fiber p
  rw [had p hp v]
  let Q := (canonicalCotangent S).tangent.fiberCoordinates.equiv e he p hp
  change transverseCoordinates k (Q v) = 0 ↔ Q v ∈ CoordinatePlane k
  constructor
  · intro hv i hi
    have h := congrFun hv (⟨i.val - k, by omega⟩ : Fin (n - k))
    change Q v ⟨k + (i.val - k), by omega⟩ = 0 at h
    rwa [show (⟨k + (i.val - k), by omega⟩ : Fin n) = i from
      Fin.ext (by change k + (i.val-k) = i.val; omega)] at h
  · intro hv
    funext j
    exact hv ⟨k + j.val, by omega⟩ (by change k ≤ k + j.val; omega)

/-- Combining the transverse derivatives in opposite order gives the
differential of the local product coordinates. -/
theorem transverse_pair_bijective
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (e d : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val)
    (hE : IsAdaptedChart (tangentDistribution E) e he)
    (hF : IsAdaptedChart (tangentDistribution F) d hd)
    (p : M) (hpe : p ∈ e.source) (hpd : p ∈ d.source)
    (hc : IsCompl (E.fiber p) (F.fiber p)) :
    let K := (transverseLinear (n := n) k).toLinearMap.comp
      ((canonicalCotangent S).tangent.fiberCoordinates.equiv e he p hpe).toLinearMap
    let L := (transverseLinear (n := n) l).toLinearMap.comp
      ((canonicalCotangent S).tangent.fiberCoordinates.equiv d hd p hpd).toLinearMap
    Function.Bijective (L.prod K) := by
  intro K L
  have hK : LinearMap.ker K = E.fiber p := ker_transverseCoordinates E e he hE p hpe
  have hL : LinearMap.ker L = F.fiber p := ker_transverseCoordinates F d hd hF p hpd
  have hker : LinearMap.ker (L.prod K) = ⊥ := by
    rw [LinearMap.ker_prod, hK, hL, inf_comm, hc.disjoint.eq_bot]
  have hinj : Function.Injective (L.prod K) := by
    intro v w hvw
    have h : v - w ∈ LinearMap.ker (L.prod K) := by
      apply LinearMap.mem_ker.mpr
      calc
        (L.prod K) (v - w) = (L.prod K) v - (L.prod K) w := map_sub (L.prod K) v w
        _ = 0 := sub_eq_zero.mpr hvw
    rw [hker, Submodule.mem_bot] at h
    exact sub_eq_zero.mp h
  refine ⟨hinj, ?_⟩
  have hKs : Function.Surjective K := (transverse_surjective n k).comp
    ((canonicalCotangent S).tangent.fiberCoordinates.equiv e he p hpe).surjective
  have hLs : Function.Surjective L := (transverse_surjective n l).comp
    ((canonicalCotangent S).tangent.fiberCoordinates.equiv d hd p hpd).surjective
  rintro ⟨a, b⟩
  obtain ⟨v, hv⟩ := hLs a
  obtain ⟨w, hw⟩ := hKs b
  have hsplit (x : TangentSpace S p) : x ∈ E.fiber p ⊔ F.fiber p :=
    hc.codisjoint.eq_top.symm ▸ Submodule.mem_top
  obtain ⟨vE, hvE, vF, hvF, hvsum⟩ := Submodule.mem_sup.mp (hsplit v)
  obtain ⟨wE, hwE, wF, hwF, hwsum⟩ := Submodule.mem_sup.mp (hsplit w)
  have hLv : L vF = 0 := LinearMap.mem_ker.mp (hL ▸ hvF)
  have hLw : L wF = 0 := LinearMap.mem_ker.mp (hL ▸ hwF)
  have hKv : K vE = 0 := LinearMap.mem_ker.mp (hK ▸ hvE)
  have hKw : K wE = 0 := LinearMap.mem_ker.mp (hK ▸ hwE)
  refine ⟨vE + wF, Prod.ext ?_ ?_⟩
  · change L (vE + wF) = a
    rw [← hv, ← hvsum, map_add, map_add, hLv, hLw]
  · change K (vE + wF) = b
    rw [← hw, ← hwsum, map_add, map_add, hKv, hKw]

open SmoothManifolds.PlaqueOverlap
  (transitionDomain transitionMap transitionDomain_isOpen transitionMap_contDiffOn)
open SmoothManifolds.Frobenius (modelPoint)

/-- The opposite transverse functions in the first adapted chart. -/
private def combinedCoordinates (e d : ModelChart n .euclidean M) (k l : ℕ) :
    Euclidean n → Euclidean (n - l) × Euclidean (n - k) :=
  fun x => (transverseLinear l (transitionMap e d x), transverseLinear k x)

private theorem combinedCoordinates_hasFDerivAt
    (e d : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (k l : ℕ) (x : Euclidean n)
    (hx : x ∈ transitionDomain e d) :
    HasFDerivAt (combinedCoordinates e d k l)
      (((transverseLinear l).comp (fderiv ℝ (transitionMap e d) x)).prod
        (transverseLinear k)) x :=
  ((transverseLinear l).hasFDerivAt.comp x
    (((transitionMap_contDiffOn e d he hd).contDiffAt
      ((transitionDomain_isOpen e d).mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt).prodMk (transverseLinear k).hasFDerivAt

private theorem combinedCoordinates_derivative_bijective
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (e d : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val)
    (hE : IsAdaptedChart (tangentDistribution E) e he)
    (hF : IsAdaptedChart (tangentDistribution F) d hd)
    (hEF : ∀ q, IsCompl (E.fiber q) (F.fiber q))
    (x : Euclidean n) (hx : x ∈ transitionDomain e d) :
    Function.Bijective (((transverseLinear l).comp
      (fderiv ℝ (transitionMap e d) x)).prod (transverseLinear k)) := by
  let q := e.symm (modelPoint x)
  have hqe : q ∈ e.source := e.map_target hx.1
  have hqd : q ∈ d.source := hx.2
  have heq : (e q).val = x := congrArg Subtype.val (e.right_inv hx.1)
  let B := (canonicalCotangent S).tangent.fiberCoordinates
  let A := B.equiv e he q hqe
  have hrep : (fun y => transitionMap e d (e y).val) =ᶠ[𝓝 q] (fun y => (d y).val) := by
    filter_upwards [e.open_source.mem_nhds hqe] with y hy
    change (d (e.symm (modelPoint (e y).val))).val = (d y).val
    rw [show modelPoint (e y).val = e y from Subtype.ext rfl, e.left_inv hy]
  have hj (v : TangentSpace S q) := SmoothManifolds.TangentBundle.transition_jacobian
    S B e d he hd q hqe hqd (transitionDomain e d) (transitionMap e d)
    (transitionDomain_isOpen e d) (by rwa [heq])
    (transitionMap_contDiffOn e d he hd) hrep v
  have hb := transverse_pair_bijective E F e d he hd hE hF q hqe hqd (hEF q)
  let J := ((transverseLinear l).comp (fderiv ℝ (transitionMap e d) x)).prod
    (transverseLinear k)
  change Function.Bijective J
  have hJ (v : TangentSpace S q) :
      J (A v) = (transverseLinear l (B.equiv d hd q hqd v), transverseLinear k (A v)) := by
    apply Prod.ext
    · change transverseLinear l (fderiv ℝ (transitionMap e d) x (A v)) = _
      rw [hj v, heq]
    · rfl
  have hcomp : Function.Bijective (J ∘ A) := by
    convert hb using 1
    funext v
    exact hJ v
  have hout := hcomp.comp A.symm.bijective
  convert hout using 1
  funext v
  exact (congrArg J (A.apply_symm_apply v)).symm

/-- On the overlap of two adapted charts the transverse pair is a smooth
coordinate system on a neighborhood of every point. -/
theorem exists_transverse_coordinates
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (e d : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val)
    (hE : IsAdaptedChart (tangentDistribution E) e he)
    (hF : IsAdaptedChart (tangentDistribution F) d hd)
    (hEF : ∀ q, IsCompl (E.fiber q) (F.fiber q))
    (x : Euclidean n) (hx : x ∈ transitionDomain e d) :
    ∃ j : OpenPartialHomeomorph (Euclidean n) (Euclidean (n - l) × Euclidean (n - k)),
      x ∈ j.source ∧ j.source ⊆ transitionDomain e d ∧
      (∀ y ∈ j.source, j y =
        (transverseCoordinates l (transitionMap e d y), transverseCoordinates k y)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) j j.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) j.symm j.target := by
  let f := combinedCoordinates e d k l
  let U := transitionDomain e d
  have hU : IsOpen U := transitionDomain_isOpen e d
  have hdata (y : Euclidean n) (hy : y ∈ U) :
      let L := ((transverseLinear l).comp
        (fderiv ℝ (transitionMap e d) y)).prod (transverseLinear k)
      HasFDerivAt f L y ∧ Function.Bijective L :=
    ⟨combinedCoordinates_hasFDerivAt e d he hd k l y hy,
      combinedCoordinates_derivative_bijective E F e d he hd hE hF hEF y hy⟩
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    ((transverseLinear l).contDiff.comp_contDiffOn (transitionMap_contDiffOn e d he hd)).prodMk
      (transverseLinear k).contDiff.contDiffOn
  let L := ((transverseLinear l).comp (fderiv ℝ (transitionMap e d) x)).prod (transverseLinear k)
  let A := (LinearEquiv.ofBijective L.toLinearMap (hdata x hx).2).toContinuousLinearEquiv
  have hA : HasFDerivAt f (A : _ →L[ℝ] _) x := (hdata x hx).1
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  let j₀ := hfx.toOpenPartialHomeomorph f hA (by simp)
  let j := j₀.restrOpen U hU
  refine ⟨j, ⟨hfx.mem_toOpenPartialHomeomorph_source hA (by simp), hx⟩,
    inter_subset_right, fun _ _ => rfl, hf.mono inter_subset_right, ?_⟩
  intro y hy
  have hyU : j.symm y ∈ U := (j.map_target hy).2
  let D := ((transverseLinear l).comp
    (fderiv ℝ (transitionMap e d) (j.symm y))).prod (transverseLinear k)
  let B := (LinearEquiv.ofBijective D.toLinearMap (hdata (j.symm y) hyU).2).toContinuousLinearEquiv
  have hB : HasFDerivAt f (B : _ →L[ℝ] _) (j.symm y) := (hdata _ hyU).1
  exact (j.contDiffAt_symm hy hB (hf.contDiffAt (hU.mem_nhds hyU))).contDiffWithinAt

open SmoothManifolds (appendCoordinates)
open SmoothManifolds.CommutingFields (parameterChart parameterChart_mem)
open SmoothManifolds.LeafData (longitudinalCoordinates)

/-- A chart which is simultaneously longitudinal for the first distribution
and transverse for the second. -/
theorem exists_joint_chart
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F) (p : M) :
    ∃ (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val) (hk : k ≤ n),
      k + l = n ∧ p ∈ c.source ∧ IsAdaptedChart (tangentDistribution E) c hc ∧
      ∀ (q : M) (hq : q ∈ c.source) (v : TangentSpace S q),
        v ∈ F.fiber q ↔ longitudinalCoordinates hk
          ((canonicalCotangent S).tangent.fiberCoordinates.equiv c hc q hq v) = 0 := by
  obtain ⟨hEchart, hFchart⟩ := two_adapted_charts C E F hC.1 hE hF
  obtain ⟨e, he, hpe, hae⟩ := hEchart p
  obtain ⟨d, hd, hpd, had⟩ := hFchart p
  let x := (e p).val
  have hx : x ∈ transitionDomain e d := by
    change modelPoint (e p).val ∈ (e.symm.trans d).source
    rw [show modelPoint (e p).val = e p from Subtype.ext rfl]
    exact ⟨e.map_source hpe, by change e.symm (e p) ∈ d.source; rwa [e.left_inv hpe]⟩
  have hcompl : ∀ q, IsCompl (E.fiber q) (F.fiber q) := fun q => (hEF q).1
  let D := ((transverseLinear l).comp (fderiv ℝ (transitionMap e d) x)).prod
    (transverseLinear k)
  have hD := combinedCoordinates_derivative_bijective E F e d he hd hae had hcompl x hx
  have hdim : n = (n - l) + (n - k) := by
    have h := LinearEquiv.finrank_eq (LinearEquiv.ofBijective D.toLinearMap hD)
    simpa [Module.finrank_prod] using h
  have hk := (E.smooth p).1
  have hl := (F.smooth p).1
  have hkl : k + l = n := by omega
  subst n
  obtain ⟨j, hjx, hsub, hj, hjs, hji⟩ :=
    exists_transverse_coordinates E F e d he hd hae had hcompl x hx
  -- Reindex the output blocks from the codimensions to the corresponding ranks.
  let A : (Euclidean (k + l - l) × Euclidean (k + l - k)) ≃L[ℝ] Euclidean (k + l) :=
    ((SmoothManifolds.castCoordinates (by omega : k + l - l = k)).prodCongr
      (SmoothManifolds.castCoordinates (by omega : k + l - k = l))).trans
      (appendCoordinates k l)
  let j' := j.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hj's : j'.source = j.source := by simp [j']
  have hj't : j'.target = A.symm ⁻¹' j.target := by ext y; simp [j']
  have hj'd : ContDiffOn ℝ (⊤ : ℕ∞) j' j'.source := by
    rw [hj's]
    exact A.contDiff.comp_contDiffOn hjs
  have hj'i : ContDiffOn ℝ (⊤ : ℕ∞) j'.symm j'.target := by
    rw [hj't]
    exact hji.comp A.symm.contDiff.contDiffOn fun _ hy => hy
  have htarget (y : Euclidean (k + l)) (hy : y ∈ j'.symm.source) :
      SmoothManifolds.MaximalFlow.euclideanModelPoint (j'.symm y) ∈ e.target :=
    (hsub (hj's ▸ j'.map_target hy)).1
  let c := parameterChart e j'.symm htarget
  have hc := parameterChart_mem S e he j'.symm htarget hj'i hj'd
  have hpc : p ∈ c.source := ⟨hpe, (show x ∈ j'.source by rwa [hj's])⟩
  have hsource (q : M) (hq : q ∈ c.source) : (e q).val ∈ transitionDomain e d :=
    hsub (hj's ▸ (show (e q).val ∈ j'.source from hq.2))
  have hdsource (q : M) (hq : q ∈ c.source) : q ∈ d.source := by
    have h := (hsource q hq).2
    change e.symm (modelPoint (e q).val) ∈ d.source at h
    rwa [show modelPoint (e q).val = e q from Subtype.ext rfl, e.left_inv hq.1] at h
  let B := (canonicalCotangent S).tangent.fiberCoordinates
  have hcoord (q : M) (hq : q ∈ c.source) (v : TangentSpace S q) :
      B.equiv c hc q hq v =
        A (transverseLinear l (B.equiv d hd q (hdsource q hq) v),
          transverseLinear k (B.equiv e he q hq.1 v)) := by
    have heq : (e q).val ∈ j'.source := hq.2
    have hqd := hdsource q hq
    have hrep : (fun y => transitionMap e d (e y).val) =ᶠ[𝓝 q] (fun y => (d y).val) := by
      filter_upwards [e.open_source.mem_nhds hq.1] with y hy
      change (d (e.symm (modelPoint (e y).val))).val = (d y).val
      rw [show modelPoint (e y).val = e y from Subtype.ext rfl, e.left_inv hy]
    have hde := SmoothManifolds.TangentBundle.transition_jacobian S B e d he hd q hq.1 hqd
      (transitionDomain e d) (transitionMap e d) (transitionDomain_isOpen e d)
      (hsub (hj's ▸ heq)) (transitionMap_contDiffOn e d he hd) hrep v
    have hce := SmoothManifolds.TangentBundle.transition_jacobian S B e c he hc q hq.1 hq
      j'.source j' j'.open_source heq hj'd (Eventually.of_forall fun _ => rfl) v
    have hder := A.toContinuousLinearMap.hasFDerivAt.comp _ (combinedCoordinates_hasFDerivAt
      e d he hd k l (e q).val (hsub (hj's ▸ heq)))
    have hfEq : (fun w => A (combinedCoordinates e d k l w)) =ᶠ[𝓝 (e q).val] j' := by
      filter_upwards [j.open_source.mem_nhds (hj's ▸ heq)] with w hw
      change A (combinedCoordinates e d k l w) = A (j w)
      rw [hj w hw]
      rfl
    rw [hce, (hder.congr_of_eventuallyEq hfEq.symm).fderiv]
    change A (transverseLinear l (fderiv ℝ (transitionMap e d) (e q).val
      (B.equiv e he q hq.1 v)), transverseLinear k (B.equiv e he q hq.1 v)) = _
    rw [← hde]
  refine ⟨c, hc, hk, rfl, hpc, ?_, ?_⟩
  · intro q hq v
    change v ∈ E.fiber q ↔ _
    rw [hcoord]
    rw [← SmoothManifolds.Frobenius.transverseCoordinates_eq_zero_iff]
    rw [← ker_transverseCoordinates E e he hae q hq.1, LinearMap.mem_ker]
    change transverseLinear k (B.equiv e he q hq.1 v) = 0 ↔ _
    simp only [A, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    rw [show ∀ (u : Euclidean k) (w : Euclidean l),
      transverseCoordinates k (appendCoordinates k l (u, w)) =
        SmoothManifolds.castCoordinates (by omega : l = k + l - k) w by
      intro u w
      funext j
      change appendCoordinates k l (u, w) ⟨k + j.val, by omega⟩ = _
      rw [show (⟨k + j.val, by omega⟩ : Fin (k + l)) =
        (j.cast (by omega : k + l - k = l)).natAdd k from Fin.ext rfl]
      simp]
    simp
  · intro q hq v
    rw [hcoord]
    have hqd := hdsource q hq
    rw [← ker_transverseCoordinates F d hd had q hqd, LinearMap.mem_ker]
    change transverseLinear l (B.equiv d hd q hqd v) = 0 ↔ _
    simp only [A, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply]
    rw [show ∀ (u : Euclidean k) (w : Euclidean l),
      longitudinalCoordinates hk (appendCoordinates k l (u, w)) = u by
      intro u w
      funext j
      exact SmoothManifolds.appendCoordinates_castAdd k l (u, w) j]
    simp

/-- A vector of a smooth subbundle extends to a smooth ambient field tangent
to that subbundle near the point. -/
private theorem exists_field_mem_near
    (E : SmoothSubbundle (tangentBundle S) k) (p : M)
    (v : TangentSpace S p) (hv : v ∈ E.fiber p) :
    ∃ Z : Field S, Z.val p = v ∧ ∀ᶠ q in 𝓝 p, Z.val q ∈ E.fiber q := by
  classical
  obtain ⟨_, U, hU, hp, b, hb⟩ := E.smooth p
  let pU : U := ⟨p, hp⟩
  obtain ⟨s, hs⟩ := local_frame_representative (tangentBundle S) b pU
  let a : Fin n → ℝ := (b.basis pU).equivFun v
  let Z : Field S := ∑ i : Fin n, a i • s i
  have hZ : ∀ᶠ q in 𝓝 p, ∀ hq : q ∈ U,
      Z.val q = ∑ i : Fin n, a i • b.basis ⟨q, hq⟩ i := by
    filter_upwards [Filter.eventually_all.mpr hs] with q hq₀
    intro hq
    simp only [Z, Submodule.coe_sum, Finset.sum_apply, section_smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hq₀ i, b.basis_eq]
    congr 1
    exact SmoothManifolds.SectionExtension.totalSection_of_mem
      (b.section_ i : (r : U) → TangentSpace S r.val) q hq
  refine ⟨Z, (hZ.self_of_nhds hp).trans ((b.basis pU).sum_equivFun v), ?_⟩
  filter_upwards [hZ, hU.mem_nhds hp] with q heq hq
  rw [heq hq]
  apply (hb ⟨q, hq⟩ _).mpr
  intro j hj
  simp only [Module.Basis.equivFun_apply, Module.Basis.repr_sum_self]
  exact (hb pU v).mp hv j hj


private theorem cov_mem_on
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    (hE : IsParallelSubbundle C E) {U : Set M} (hU : IsOpen U)
    (X Z : Field S) (hZ : ∀ q ∈ U, Z.val q ∈ E.fiber q) :
    ∀ q ∈ U, (C.cov X Z).val q ∈ E.fiber q := by
  intro q hq
  have h := hE U hU (restrictGlobalSection X U hU) (restrictGlobalSection Z U hU)
    (fun r => hZ r.val r.property) ⟨q, hq⟩
  change covOn C U hU (restrictGlobalSection X U hU)
    (restrictGlobalSection Z U hU) ⟨q, hq⟩ ∈ E.fiber q at h
  have heq : covOn C U hU (restrictGlobalSection X U hU)
      (restrictGlobalSection Z U hU) ⟨q, hq⟩ = (C.cov X Z).val q :=
    covOn_global (tangentBundle S) C U hU X Z ⟨q, hq⟩
  exact heq ▸ h

/-- Commuting fields from opposite parallel distributions have vanishing
mixed covariant derivatives at a point where both are locally adapted. -/
theorem cov_eq_zero_of_commuting
    (C : Connection (tangentBundle S)) (hC : IsTorsionFree C)
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {U : Set M} (hU : IsOpen U) (p : M) (hp : p ∈ U)
    (X Y : Field S) (hX : ∀ q ∈ U, X.val q ∈ E.fiber q)
    (hY : ∀ q ∈ U, Y.val q ∈ F.fiber q)
    (hEF : Disjoint (E.fiber p) (F.fiber p))
    (hbr : (P202.TorsionMetricData.bracket X Y).val p = 0) :
    (C.cov X Y).val p = 0 ∧ (C.cov Y X).val p = 0 := by
  rw [P202.Geometry.CurvatureAlgebra.bracket_cov C hC] at hbr
  simp only [P202.Geometry.ConnectionForms.section_add_apply, section_smul_apply,
    neg_one_smul, ← sub_eq_add_neg] at hbr
  have heq := sub_eq_zero.mp hbr
  have hXY := cov_mem_on C F hF hU X Y hY p hp
  have hYX := cov_mem_on C E hE hU Y X hX p hp
  have hz : (C.cov X Y).val p ∈ E.fiber p ⊓ F.fiber p := ⟨heq ▸ hYX, hXY⟩
  rw [hEF.eq_bot, Submodule.mem_bot] at hz
  exact ⟨hz, heq ▸ hz⟩

/-- Metric coefficients of one block have zero differential in a commuting
direction in the other block. -/
theorem scalarDerivative_pairing_eq_zero
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    {U : Set M} (hU : IsOpen U) (p : M) (hp : p ∈ U)
    (X X' Y : Field S)
    (hX : ∀ q ∈ U, X.val q ∈ E.fiber q) (hX' : ∀ q ∈ U, X'.val q ∈ E.fiber q)
    (hY : ∀ q ∈ U, Y.val q ∈ F.fiber q)
    (hEF : Disjoint (E.fiber p) (F.fiber p))
    (hbr : (P202.TorsionMetricData.bracket X Y).val p = 0)
    (hbr' : (P202.TorsionMetricData.bracket X' Y).val p = 0) :
    P202.ConnectionData.scalarDerivative S (fun q => pairing g q (X.val q) (X'.val q))
      p (Y.val p) = 0 := by
  have h₁ := (cov_eq_zero_of_commuting C hC.1 E F hE hF hU p hp X Y hX hY hEF hbr).2
  have h₂ := (cov_eq_zero_of_commuting C hC.1 E F hE hF hU p hp X' Y hX' hY hEF hbr').2
  rw [hC.2 Y X X' p, h₁, h₂]
  simp

open SmoothManifolds.BundleOperationsData (TangentIndex)
open SmoothManifolds.SectionExtension (totalSection totalSection_of_mem)
open SmoothManifolds.LieBracketData (coefficients)
open SmoothManifolds.FiniteRegularityData (HasCoordinateDerivative)

private def chartConstantSection (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (v : Euclidean n) :
    LocalSection (tangentBundle S) e.source e.open_source := by
  let B := (canonicalCotangent S).tangent.fiberCoordinates
  let s (q : e.source) := (B.equiv e he q.val q.property).symm v
  let i : TangentIndex S := ⟨e, he⟩
  refine ⟨s, ?_⟩
  intro q
  have hi : q.val ∈ (tangentBundle S).baseSet i := by
    rw [(tangentRealization S).baseSet i]
    exact q.property
  apply SmoothManifolds.Frames.smoothAt_of_sectionCoordinates (tangentBundle S)
    e.source e.open_source i s q hi
  have hs : SmoothManifolds.Frames.sectionCoordinates (tangentBundle S) e.source i s =
      (fun _ : e.source => v) := by
    funext r
    change (((tangentBundle S).trivialization i) ⟨r.val, s r⟩).2 = v
    rw [(tangentRealization S).coordinates i r.val r.property]
    exact (B.equiv e he r.val r.property).apply_symm_apply v
  rw [hs]
  exact SmoothManifolds.FrameData.VectorSmoothAt.const _ _ _

private theorem section_germ (e : ModelChart n .euclidean M)
    (s : LocalSection (tangentBundle S) e.source e.open_source) (p : e.source) :
    ∃ X : Field S, ∀ᶠ q in 𝓝 p.val, X.val q = totalSection s.val q :=
  P202.Geometry.ConnectionForms.exists_section_representative (tangentBundle S)
    e.source e.open_source (totalSection s.val)
    (SmoothManifolds.SectionExtension.totalSection_smooth (tangentBundle S)
      e.open_source _ s.property) p.val p.property

private theorem chartConstant_coefficients (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (v : Euclidean n) (p : e.source)
    (X : Field S) (hX : ∀ᶠ q in 𝓝 p.val,
      X.val q = totalSection (chartConstantSection e he v).val q) :
    coefficients (tangentStructure S) X.val e he =ᶠ[𝓝 p.val] fun _ => v := by
  filter_upwards [hX, e.open_source.mem_nhds p.property] with q hq hqe
  rw [SmoothManifolds.LieBrackets.coefficients_eq _ e he q hqe, hq,
    totalSection_of_mem _ q hqe]
  exact ((tangentStructure S).fiberCoordinates.equiv e he q hqe).apply_symm_apply v

private theorem bracket_eq_zero_of_const_coefficients
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (p : M) (hp : p ∈ e.source) (X Y : Field S) (v w : Euclidean n)
    (hX : coefficients (tangentStructure S) X.val e he =ᶠ[𝓝 p] fun _ => v)
    (hY : coefficients (tangentStructure S) Y.val e he =ᶠ[𝓝 p] fun _ => w) :
    (P202.TorsionMetricData.bracket X Y).val p = 0 := by
  let B := tangentStructure S
  have hDX : HasCoordinateDerivative e (coefficients B X.val e he) p 0 :=
    ⟨fun _ => v, hasFDerivAt_const _ _, hX.symm⟩
  have hDY : HasCoordinateDerivative e (coefficients B Y.val e he) p 0 :=
    ⟨fun _ => w, hasFDerivAt_const _ _, hY.symm⟩
  apply (B.fiberCoordinates.equiv e he p hp).injective
  rw [map_zero, ← SmoothManifolds.LieBrackets.coefficients_eq _ e he p hp]
  funext j
  have h := (SmoothManifolds.LieBrackets.bracket_coordinates S B _
    (P202.Geometry.TorsionAndMetric.originalBracket_rule (S := S))
    (P202.ConnectionData.originalField S X) (P202.ConnectionData.originalField S Y)).2
      e he p hp 0 0 hDX hDY j
  simpa only [zero_apply, Pi.zero_apply, mul_zero, sub_zero,
    Finset.sum_const_zero, P202.TorsionMetricData.bracket, P202.TorsionMetricData.realizedField] using h

theorem parallel_frames_along_plaques : ParallelFramesAlongPlaques.{u} := by
  classical
  intro n k l M _ S g C E F hC hEF hE hF p
  obtain ⟨e, he, hk, hkl, hp, hEd, hFd⟩ := exists_joint_chart g C E F hC hEF hE hF p
  subst n
  let B := (canonicalCotangent S).tangent.fiberCoordinates
  let s (j : Fin l) := chartConstantSection e he (Pi.single (j.natAdd k) 1)
  have hs (q : e.source) (j : Fin l) :
      B.equiv e he q.val q.property ((s j).val q) = Pi.single (j.natAdd k) 1 :=
    (B.equiv e he q.val q.property).apply_symm_apply _
  have hsF (q : e.source) (j : Fin l) : (s j).val q ∈ F.fiber q.val := by
    rw [hFd q.val q.property, hs]
    funext i
    have hne : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin (k + l)) ≠ j.natAdd k := by
      intro h
      have := congrArg Fin.val h
      change i.val = k + j.val at this
      omega
    exact Pi.single_eq_of_ne (M := fun _ : Fin (k + l) => ℝ) hne 1
  refine ⟨e.source, e.open_source, hp, s, ?_, ?_⟩
  · intro q
    let Q := B.equiv e he q.val q.property
    let b := (Pi.basisFun ℝ (Fin (k + l))).map Q.symm
    have hb (i : Fin l) : b (i.natAdd k) = (s i).val q := by
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
      rfl
    constructor
    · simp_rw [← hb]
      exact b.linearIndependent.comp _ (Fin.natAdd_injective l k)
    · apply le_antisymm
      · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hsF q i)
      · intro z hz
        have hhead : longitudinalCoordinates hk (Q z) = 0 := (hFd q.val q.property z).mp hz
        have hzsum := b.sum_equivFun z
        rw [Fin.sum_univ_add] at hzsum
        have hzero (i : Fin k) : b.equivFun z (i.castAdd l) = 0 := by
          have hi := congrFun hhead i
          change Q z (i.castAdd l) = 0 at hi
          rw [Module.Basis.equivFun_apply]
          change ((Pi.basisFun ℝ (Fin (k + l))).repr (Q z)) (i.castAdd l) = 0
          rwa [Pi.basisFun_repr]
        simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add, hb] at hzsum
        rw [← hzsum]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · intro X q j hXq
    let Q := B.equiv e he q.val q.property
    let a := Q (X.val q)
    obtain ⟨Y, hY⟩ := section_germ e (chartConstantSection e he a) q
    obtain ⟨Z, hZ⟩ := section_germ e (s j) q
    have hYq : Y.val q.val = X.val q := by
      rw [hY.self_of_nhds, totalSection_of_mem _ q.val q.property]
      exact Q.symm_apply_apply _
    have hqe : ∀ᶠ r in 𝓝 q.val, r ∈ e.source := e.open_source.mem_nhds q.property
    obtain ⟨U, hsub, hU, hqU⟩ := mem_nhds_iff.mp (hqe.and (hY.and hZ))
    have hYE (r : M) (hr : r ∈ U) : Y.val r ∈ E.fiber r := by
      obtain ⟨hre, hyv, _⟩ := hsub hr
      rw [hyv, totalSection_of_mem _ r hre]
      have ha := (hEd q.val q.property _).mp hXq
      exact (hEd r hre _).mpr (by
        change B.equiv e he r hre ((B.equiv e he r hre).symm a) ∈ CoordinatePlane k
        rwa [LinearEquiv.apply_symm_apply])
    have hZF (r : M) (hr : r ∈ U) : Z.val r ∈ F.fiber r := by
      obtain ⟨hre, _, hzv⟩ := hsub hr
      rw [hzv, totalSection_of_mem _ r hre]
      exact hsF ⟨r, hre⟩ j
    have hbr := bracket_eq_zero_of_const_coefficients e he q.val q.property Y Z a _
      (chartConstant_coefficients e he a q Y hY)
      (chartConstant_coefficients e he _ q Z hZ)
    have hcov := (cov_eq_zero_of_commuting C hC.1 E F hE hF hU q.val hqU Y Z hYE hZF
      (hEF q.val).1.disjoint hbr).1
    have hd := P202.Geometry.ConnectionForms.pointDerivative_congr (tangentBundle S) C
      Z.val (totalSection (s j).val) q.val ⟨Z, Eventually.of_forall fun _ => rfl⟩ hZ
    have hon : covOn C e.source e.open_source X (s j) q =
        pointDerivative C (totalSection (s j).val) q.val (X.val q) :=
      P202.Geometry.ConnectionForms.covOn_pointDerivative (tangentBundle S) C X (s j) q
    calc
      _ = pointDerivative C (totalSection (s j).val) q.val (X.val q) := hon
      _ = pointDerivative C Z.val q.val (X.val q) :=
        congrArg (fun L : TangentSpace S q.val →ₗ[ℝ] TangentSpace S q.val => L (X.val q)) hd.symm
      _ = pointDerivative C Z.val q.val (Y.val q.val) := congrArg _ hYq.symm
      _ = (C.cov Y Z).val q.val :=
        P202.Geometry.ConnectionForms.pointDerivative_global (tangentBundle S) C Z q.val Y
      _ = 0 := hcov

/-- Metric pairing of constant coordinate vectors on the target of a chart. -/
def chartPairing (g : RiemannianMetric S) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (v w : Euclidean n) (x : Euclidean n) : ℝ :=
  let q := e.symm (modelPoint x)
  pairing g q (totalSection (chartConstantSection e he v).val q)
    (totalSection (chartConstantSection e he w).val q)

private theorem differentiableAt_chartPairing
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    (hcompl : ∀ q, Disjoint (E.fiber q) (F.fiber q))
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (v w z : Euclidean n)
    (hv : ∀ q : e.source, (chartConstantSection e he v).val q ∈ E.fiber q.val)
    (hw : ∀ q : e.source, (chartConstantSection e he w).val q ∈ E.fiber q.val)
    (hz : ∀ q : e.source, (chartConstantSection e he z).val q ∈ F.fiber q.val)
    (x : Euclidean n) (hx : modelPoint x ∈ e.target) :
    DifferentiableAt ℝ (chartPairing g e he v w) x ∧
      fderiv ℝ (chartPairing g e he v w) x z = 0 := by
  let q : e.source := ⟨e.symm (modelPoint x), e.map_target hx⟩
  have hqx : (e q.val).val = x := congrArg Subtype.val (e.right_inv hx)
  obtain ⟨X, hX⟩ := section_germ e (chartConstantSection e he v) q
  obtain ⟨Y, hY⟩ := section_germ e (chartConstantSection e he w) q
  obtain ⟨Z, hZ⟩ := section_germ e (chartConstantSection e he z) q
  let f := P202.Geometry.LeviCivita.fieldPairing g X Y
  have hg := ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property q.val)).2
      e he q.property
  obtain ⟨V, hV, hqV, G, hG, hGf⟩ := hg
  have heqAt : ContinuousAt (fun y => e.symm (modelPoint y)) x :=
    (e.symm.continuousAt hx).comp (SmoothManifolds.Frobenius.continuous_modelPoint n).continuousAt
  have ht : {y : Euclidean n | modelPoint y ∈ e.target} ∈ 𝓝 x :=
    (e.open_target.preimage (SmoothManifolds.Frobenius.continuous_modelPoint n)).mem_nhds hx
  have heq : chartPairing g e he v w =ᶠ[𝓝 x] G := by
    have hnear := ((hX.and hY).and hGf).filter_mono heqAt
    filter_upwards [hnear, ht] with y hy hyt
    obtain ⟨⟨hv', hw'⟩, hG'⟩ := hy
    change G (e (e.symm (modelPoint y))).val = f.val (e.symm (modelPoint y)) at hG'
    rw [e.right_inv hyt] at hG'
    change pairing g (e.symm (modelPoint y)) _ _ = G y
    rw [← hv', ← hw']
    exact hG'.symm
  have hdiff : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hV.mem_nhds (hqx ▸ hqV))).differentiableAt (by simp)
  refine ⟨hdiff.congr_of_eventuallyEq heq, ?_⟩
  have hqNear : ∀ᶠ r in 𝓝 q.val, r ∈ e.source := e.open_source.mem_nhds q.property
  obtain ⟨U, hsub, hU, hqU⟩ := mem_nhds_iff.mp (hqNear.and (hX.and (hY.and hZ)))
  have hXE (r : M) (hr : r ∈ U) : X.val r ∈ E.fiber r := by
    obtain ⟨hre, hx', _, _⟩ := hsub hr
    rw [hx', totalSection_of_mem _ r hre]
    exact hv ⟨r, hre⟩
  have hYE (r : M) (hr : r ∈ U) : Y.val r ∈ E.fiber r := by
    obtain ⟨hre, _, hy', _⟩ := hsub hr
    rw [hy', totalSection_of_mem _ r hre]
    exact hw ⟨r, hre⟩
  have hZF (r : M) (hr : r ∈ U) : Z.val r ∈ F.fiber r := by
    obtain ⟨hre, _, _, hz'⟩ := hsub hr
    rw [hz', totalSection_of_mem _ r hre]
    exact hz ⟨r, hre⟩
  have hZc := chartConstant_coefficients e he z q Z hZ
  have hbrX := bracket_eq_zero_of_const_coefficients e he q.val q.property X Z v z
    (chartConstant_coefficients e he v q X hX) hZc
  have hbrY := bracket_eq_zero_of_const_coefficients e he q.val q.property Y Z w z
    (chartConstant_coefficients e he w q Y hY) hZc
  have hz₀ := scalarDerivative_pairing_eq_zero g C hC E F hE hF hU q.val hqU
    X Y Z hXE hYE hZF (hcompl q.val) hbrX hbrY
  have hD := SmoothManifolds.VectorFields.tangent_action_coordinates S
    (tangentStructure S).fiberCoordinates q.val e he q.property (Z.val q.val)
    (SmoothManifolds.globalToGerm S q.val f) G
    ⟨⟨V, hV, hqV, hG⟩, Germ.coe_eq.mpr hGf⟩
  have hzcoord := hZc.self_of_nhds
  rw [SmoothManifolds.LieBrackets.coefficients_eq _ e he q.val q.property] at hzcoord
  rw [hzcoord, hqx] at hD
  rw [heq.fderiv_eq, ← hD]
  exact (P202.Geometry.ConnectionForms.scalarDerivative_global f Z q.val).symm.trans hz₀

/-- Restriction to a convex set in the other block makes each coefficient
constant in that block. The translating linear map can be either coordinate
inclusion of the product. -/
theorem chartPairing_eq_of_transverse_segment
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    (hcompl : ∀ q, Disjoint (E.fiber q) (F.fiber q))
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (v w : Euclidean n)
    (hv : ∀ q : e.source, (chartConstantSection e he v).val q ∈ E.fiber q.val)
    (hw : ∀ q : e.source, (chartConstantSection e he w).val q ∈ E.fiber q.val)
    {m : ℕ} (L : Euclidean m →L[ℝ] Euclidean n) (a : Euclidean n)
    (hL : ∀ z, ∀ q : e.source, (chartConstantSection e he (L z)).val q ∈ F.fiber q.val)
    (U : Set (Euclidean m)) (hU : IsOpen U) (hcU : Convex ℝ U)
    (hchart : ∀ y ∈ U, modelPoint (a + L y) ∈ e.target)
    (x y : Euclidean m) (hx : x ∈ U) (hy : y ∈ U) :
    chartPairing g e he v w (a + L x) = chartPairing g e he v w (a + L y) := by
  let H := fun r => chartPairing g e he v w (a + L r)
  have hder (r : Euclidean m) (hr : r ∈ U) : HasFDerivAt H (0 : Euclidean m →L[ℝ] ℝ) r := by
    have h := fun z => differentiableAt_chartPairing g C E F hC hE hF hcompl
      e he v w (L z) hv hw (hL z) (a + L r) (hchart r hr)
    have hin : HasFDerivAt (fun z => a + L z) L r := L.hasFDerivAt.const_add a
    have hout : HasFDerivAt (chartPairing g e he v w)
        (fderiv ℝ (chartPairing g e he v w) (a + L r)) (a + L r) := (h 0).1.hasFDerivAt
    have hdiff : HasFDerivAt H
        ((fderiv ℝ (chartPairing g e he v w) (a + L r)).comp L) r :=
      HasFDerivAt.comp (f := fun z => a + L z) (g := chartPairing g e he v w) r hout hin
    have hzero : (fderiv ℝ (chartPairing g e he v w) (a + L r)).comp L = 0 := by
      ext z
      exact (h z).2
    rw [hzero] at hdiff
    exact hdiff
  exact hU.is_const_of_fderiv_eq_zero hcU.isPreconnected
    (fun r hr => (hder r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hder r hr).fderiv) hx hy

/-- The two metric blocks on a convex product box are precisely the
restrictions to its two central plaques. -/
theorem chartPairing_product
    {S : SmoothManifold (k + l) .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hC : IsLeviCivita g C) (hE : IsParallelSubbundle C E) (hF : IsParallelSubbundle C F)
    (hEF : IsOrthogonalSplitting g E F)
    (e : ModelChart (k + l) .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hEd : IsAdaptedChart (tangentDistribution E) e he)
    (hFd : ∀ (q : M) (hq : q ∈ e.source) (v : TangentSpace S q),
      v ∈ F.fiber q ↔ longitudinalCoordinates (Nat.le_add_right k l)
        ((tangentStructure S).fiberCoordinates.equiv e he q hq v) = 0)
    (U : Set (Euclidean k)) (V : Set (Euclidean l))
    (hU : IsOpen U) (hV : IsOpen V) (hcU : Convex ℝ U) (hcV : Convex ℝ V)
    (hchart : ∀ x ∈ U, ∀ y ∈ V, modelPoint (appendCoordinates k l (x, y)) ∈ e.target)
    (x₀ x : Euclidean k) (y₀ y : Euclidean l)
    (hx₀ : x₀ ∈ U) (hx : x ∈ U) (hy₀ : y₀ ∈ V) (hy : y ∈ V)
    (v w : Euclidean k × Euclidean l) :
    chartPairing g e he (appendCoordinates k l v) (appendCoordinates k l w)
        (appendCoordinates k l (x, y)) =
      chartPairing g e he (appendCoordinates k l (v.1, 0)) (appendCoordinates k l (w.1, 0))
        (appendCoordinates k l (x, y₀)) +
      chartPairing g e he (appendCoordinates k l (0, v.2)) (appendCoordinates k l (0, w.2))
        (appendCoordinates k l (x₀, y)) := by
  let A := appendCoordinates k l
  let L := A.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euclidean k) (Euclidean l))
  let K := A.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euclidean k) (Euclidean l))
  have hL (z : Euclidean k) (q : e.source) :
      (chartConstantSection e he (L z)).val q ∈ E.fiber q.val := by
    apply (hEd q.val q.property _).mpr
    change (tangentStructure S).fiberCoordinates.equiv e he q.val q.property
      (((tangentStructure S).fiberCoordinates.equiv e he q.val q.property).symm (A (z, 0)))
        ∈ CoordinatePlane k
    rw [LinearEquiv.apply_symm_apply]
    intro j hj
    let i : Fin l := ⟨j.val - k, by omega⟩
    have hi : i.natAdd k = j := Fin.ext (by change k + (j.val - k) = j.val; omega)
    rw [← hi, SmoothManifolds.appendCoordinates_natAdd]
    rfl
  have hK (z : Euclidean l) (q : e.source) :
      (chartConstantSection e he (K z)).val q ∈ F.fiber q.val := by
    apply (hFd q.val q.property _).mpr
    change longitudinalCoordinates _ ((tangentStructure S).fiberCoordinates.equiv e he
      q.val q.property (((tangentStructure S).fiberCoordinates.equiv e he q.val q.property).symm
        (A (0, z)))) = 0
    rw [LinearEquiv.apply_symm_apply]
    funext j
    exact SmoothManifolds.appendCoordinates_castAdd k l (0, z) j
  have hsum (a : Euclidean k) (b : Euclidean l) : L a + K b = A (a, b) := by
    change A (a, 0) + A (0, b) = A (a, b)
    rw [← A.map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hblock₁ := chartPairing_eq_of_transverse_segment g C E F hC hE hF
    (fun q => (hEF q).1.disjoint) e he (L v.1) (L w.1) (hL _) (hL _) K (L x) hK
    V hV hcV (fun z hz => by rw [hsum]; exact hchart x hx z hz)
    y y₀ hy hy₀
  have hblock₂ := chartPairing_eq_of_transverse_segment g C F E hC hF hE
    (fun q => (hEF q).1.disjoint.symm) e he (K v.2) (K w.2) (hK _) (hK _) L (K y) hL
    U hU hcU (fun z hz => by rw [add_comm (K y) (L z), hsum]; exact hchart z hz y hy)
    x x₀ hx hx₀
  rw [hsum, hsum] at hblock₁
  rw [add_comm (K y) (L x), add_comm (K y) (L x₀), hsum, hsum] at hblock₂
  change chartPairing g e he (A v) (A w) (A (x, y)) =
    chartPairing g e he (L v.1) (L w.1) (A (x, y₀)) +
      chartPairing g e he (K v.2) (K w.2) (A (x₀, y))
  rw [← hblock₁, ← hblock₂]
  let q : e.source := ⟨e.symm (modelPoint (A (x, y))), e.map_target (hchart x hx y hy)⟩
  let Q := (tangentStructure S).fiberCoordinates.equiv e he q.val q.property
  have horth (a : Euclidean k) (b : Euclidean l) :
      pairing g q.val (Q.symm (L a)) (Q.symm (K b)) = 0 :=
    (hEF q.val).2 _ (hL a q) _ (hK b q)
  have hEval (a b : Euclidean (k + l)) :
      chartPairing g e he a b (A (x, y)) =
        pairing g q.val (Q.symm a) (Q.symm b) := by
    change pairing g q.val (totalSection (chartConstantSection e he a).val q.val)
      (totalSection (chartConstantSection e he b).val q.val) = _
    rw [totalSection_of_mem _ q.val q.property, totalSection_of_mem _ q.val q.property]
    rfl
  simp only [hEval]
  change pairing g q.val (Q.symm (A v)) (Q.symm (A w)) =
    pairing g q.val (Q.symm (L v.1)) (Q.symm (L w.1)) +
      pairing g q.val (Q.symm (K v.2)) (Q.symm (K w.2))
  rw [← hsum v.1 v.2, ← hsum w.1 w.2]
  simp only [map_add, LinearMap.add_apply, horth, zero_add]
  rw [show pairing g q.val (Q.symm (K v.2)) (Q.symm (L w.1)) = 0 from
    (g.symmetric _ _ _).trans (horth w.1 v.2), add_zero]

open SmoothManifolds (differential differential_spec)
open SmoothManifolds.MapData

private def axisSet {m : ℕ} (e : ModelChart n .euclidean M) (U : Set (Euclidean m))
    (r : Euclidean n →L[ℝ] Euclidean m) (L : Euclidean m →L[ℝ] Euclidean n)
    (b : Euclidean n) : Set M :=
  {q ∈ e.source | r (e q).val ∈ U ∧ b + L (r (e q).val) = (e q).val}

private theorem axisSet_mem {m : ℕ} (e : ModelChart n .euclidean M) (U : Set (Euclidean m))
    (r : Euclidean n →L[ℝ] Euclidean m) (L : Euclidean m →L[ℝ] Euclidean n)
    (b : Euclidean n) (hr : ∀ x, r (b + L x) = x)
    (hUe : ∀ x ∈ U, modelPoint (b + L x) ∈ e.target) (x : Euclidean m) (hx : x ∈ U) :
    e.symm (modelPoint (b + L x)) ∈ axisSet e U r L b := by
  have h := e.right_inv (hUe x hx)
  refine ⟨e.map_target (hUe x hx), ?_, ?_⟩
  · rw [h]
    change r (b + L x) ∈ U
    rwa [hr]
  · rw [h]
    change b + L (r (b + L x)) = b + L x
    rw [hr]

/-- A product axis carries the subspace topology and the affine-slice chart.
The derivative formula is for the actual inclusion of this plaque. -/
private theorem exists_axis_chart {m : ℕ} (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (U : Set (Euclidean m))
    (hU : IsOpen U) (hcU : IsConnected U)
    (r : Euclidean n →L[ℝ] Euclidean m) (L : Euclidean m →L[ℝ] Euclidean n)
    (b : Euclidean n) (hr : ∀ x, r (b + L x) = x)
    (hUe : ∀ x ∈ U, modelPoint (b + L x) ∈ e.target) :
    let A := axisSet e U r L b
    ∃ (T : SmoothManifold m .euclidean A) (c : ModelChart m .euclidean A)
      (hc : c ∈ T.smoothStructure.val) (hcSource : c.source = univ)
      (hi : IsSmoothMap T S Subtype.val),
      ConnectedSpace A ∧ c.target = Subtype.val ⁻¹' U ∧
      (∀ q : A, (c q).val = r (e q.val).val) ∧
      (∀ (q : A) (v : TangentSpace T q),
        (tangentStructure S).fiberCoordinates.equiv e he q.val q.property.1
          (differential T S Subtype.val hi q v) =
        L ((tangentStructure T).fiberCoordinates.equiv c hc q
          (hcSource.symm ▸ mem_univ q) v)) := by
  classical
  intro A
  obtain ⟨x₀, hx₀⟩ := hcU.nonempty
  let q₀ : A := ⟨_, axisSet_mem e U r L b hr hUe x₀ hx₀⟩
  let inv : ModelSpace m .euclidean → A := fun x =>
    if h : x.val ∈ U then ⟨_, axisSet_mem e U r L b hr hUe x.val h⟩ else q₀
  have hinv (x : ModelSpace m .euclidean) (hx : x.val ∈ U) :
      (inv x).val = e.symm (modelPoint (b + L x.val)) := by
    simp only [inv, dite_eq_left hx]
  let c : ModelChart m .euclidean A :=
    { toFun := fun q => modelPoint (r (e q.val).val)
      invFun := inv
      source := univ
      target := Subtype.val ⁻¹' U
      map_source' := fun q _ => q.property.2.1
      map_target' := fun _ _ => mem_univ _
      left_inv' := by
        intro q _
        apply Subtype.ext
        rw [hinv _ q.property.2.1]
        change e.symm (modelPoint (b + L (r (e q.val).val))) = q.val
        rw [q.property.2.2, show modelPoint (e q.val).val = e q.val from Subtype.ext rfl,
          e.left_inv q.property.1]
      right_inv' := by
        intro x hx
        apply Subtype.ext
        change r (e (inv x).val).val = x.val
        rw [hinv _ hx, e.right_inv (hUe x.val hx)]
        exact hr x.val
      open_source := isOpen_univ
      open_target := hU.preimage continuous_subtype_val
      continuousOn_toFun := (SmoothManifolds.Frobenius.continuous_modelPoint m).comp_continuousOn
        (r.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
          (e.continuousOn.comp continuous_subtype_val.continuousOn (fun q _ => q.property.1))))
      continuousOn_invFun := by
        apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        refine (e.symm.continuousOn.comp ?_ (fun x hx => hUe x.val hx)).congr hinv
        exact ((SmoothManifolds.Frobenius.continuous_modelPoint n).comp
          (continuous_const.add (L.continuous.comp continuous_subtype_val))).continuousOn }
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  obtain ⟨T, hc⟩ := SmoothManifolds.Frobenius.smoothManifold_of_fullChart c rfl
  have hcoord (q : A) : b + L (c q).val = (e q.val).val := q.property.2.2
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => b + L x) := contDiff_const.add L.contDiff
  have hi : IsSmoothMap T S (Subtype.val : A → M) := by
    intro p
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
      T.smoothStructure.property.1 S.smoothStructure.property.1 _ p).mpr
    exact ⟨continuous_subtype_val.continuousAt, c, hc, e, he, mem_univ p, p.property.1,
      univ, isOpen_univ, mem_univ _, _, hF.contDiffOn, Eventually.of_forall hcoord⟩
  have hconn : ConnectedSpace A := by
    let h₁ := Homeomorph.Set.univ A
    have h₂ : ConnectedSpace c.target := by
      have hset : IsConnected c.target := by
        change IsConnected (Subtype.val ⁻¹' U : Set (ModelSpace m .euclidean))
        rw [show (Subtype.val ⁻¹' U : Set (ModelSpace m .euclidean)) = modelPoint '' U by
          ext x; exact ⟨fun hx => ⟨x.val, hx, Subtype.ext rfl⟩, by rintro ⟨_, hx, rfl⟩; exact hx⟩]
        exact hcU.image modelPoint (SmoothManifolds.Frobenius.continuous_modelPoint m).continuousOn
      exact isConnected_iff_connectedSpace.mp hset
    exact h₁.connectedSpace_iff.mp (c.toHomeomorphSourceTarget.connectedSpace_iff.mpr h₂)
  refine ⟨T, c, hc, rfl, hi, hconn, rfl, fun _ => rfl, ?_⟩
  intro q v
  let B := (tangentStructure S).fiberCoordinates
  let D := (tangentStructure T).fiberCoordinates
  have h := SmoothManifolds.differential_jacobian T S Subtype.val hi q
    (differential T S Subtype.val hi q) (differential_spec T S Subtype.val hi q)
    c e hc he (mem_univ q) q.property.1
    (D.equiv c hc q (mem_univ q)) (B.equiv e he q.val q.property.1)
    (D.isCoordinates c hc q (mem_univ q)) (B.isCoordinates e he q.val q.property.1)
    univ (fun x => b + L x) isOpen_univ (mem_univ _) hF.contDiffOn
    (Eventually.of_forall hcoord) v
  rwa [(L.hasFDerivAt.const_add b).fderiv] at h

private theorem smooth_of_chart_affine
    {m : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    (c : ModelChart m .euclidean N) (hc : c ∈ T.smoothStructure.val)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (f : N → M) (hf : Continuous f) (hcs : c.source = univ)
    (hfe : ∀ q, f q ∈ e.source) (L : Euclidean m →L[ℝ] Euclidean n) (b : Euclidean n)
    (h : ∀ q, b + L (c q).val = (e (f q)).val) : IsSmoothMap T S f := by
  intro q
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    T.smoothStructure.property.1 S.smoothStructure.property.1 _ q).mpr
  exact ⟨hf.continuousAt, c, hc, e, he, hcs.symm ▸ mem_univ _, hfe q,
    univ, isOpen_univ, mem_univ _, _, (contDiff_const.add L.contDiff).contDiffOn,
    Eventually.of_forall h⟩

private theorem chart_affine_differential
    {m : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    (c : ModelChart m .euclidean N) (hc : c ∈ T.smoothStructure.val)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (f : N → M) (hf : IsSmoothMap T S f) (hcs : c.source = univ)
    (hfe : ∀ q, f q ∈ e.source) (L : Euclidean m →L[ℝ] Euclidean n) (b : Euclidean n)
    (h : ∀ q, b + L (c q).val = (e (f q)).val)
    (q : N) (v : TangentSpace T q) :
    (tangentStructure S).fiberCoordinates.equiv e he (f q) (hfe q)
      (differential T S f hf q v) =
      L ((tangentStructure T).fiberCoordinates.equiv c hc q (hcs.symm ▸ mem_univ q) v) := by
  let B := (tangentStructure S).fiberCoordinates
  let D := (tangentStructure T).fiberCoordinates
  have hq : q ∈ c.source := hcs.symm ▸ mem_univ q
  have hh := SmoothManifolds.differential_jacobian T S f hf q
    (differential T S f hf q) (differential_spec T S f hf q)
    c e hc he hq (hfe q)
    (D.equiv c hc q hq) (B.equiv e he (f q) (hfe q))
    (D.isCoordinates c hc q hq) (B.isCoordinates e he (f q) (hfe q))
    univ (fun x => b + L x) isOpen_univ (mem_univ _)
    (contDiff_const.add L.contDiff).contDiffOn (Eventually.of_forall h) v
  rwa [(L.hasFDerivAt.const_add b).fderiv] at hh

private def linearModelHomeomorph (L : Euclidean n ≃L[ℝ] Euclidean n) :
    ModelSpace n .euclidean ≃ₜ ModelSpace n .euclidean :=
  ((Homeomorph.Set.univ (Euclidean n)).trans L.toHomeomorph).trans
    (Homeomorph.Set.univ (Euclidean n)).symm

private theorem localDiffeomorphism_of_chart_linear
    {N : Type u} [TopologicalSpace N] {T : SmoothManifold n .euclidean N}
    (c : ModelChart n .euclidean N) (hc : c ∈ T.smoothStructure.val)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (L : Euclidean n ≃L[ℝ] Euclidean n)
    (hcs : c.source = univ) (hLe : ∀ q, modelPoint (L (c q).val) ∈ e.target) :
    let f := fun q => e.symm (modelPoint (L (c q).val))
    Topology.IsOpenEmbedding f ∧ SmoothManifolds.TensorData.IsLocalDiffeomorphism T S f := by
  intro f
  let H := linearModelHomeomorph L
  let j := (c.transHomeomorph H).trans e.symm
  have hH (x : ModelSpace n .euclidean) : H x = modelPoint (L x.val) := Subtype.ext rfl
  have hjf : (j : N → M) = f := by
    funext q
    exact congrArg e.symm (hH (c q))
  have hjs : j.source = univ := by
    ext q
    refine ⟨fun _ => mem_univ _, fun h => ?_⟩
    change q ∈ c.source ∧ H (c q) ∈ e.target
    exact ⟨hcs.symm ▸ h, (hH (c q)).symm ▸ hLe q⟩
  have hfe (q : N) : f q ∈ e.source := e.map_target (hLe q)
  have hcont : Continuous f := hjf ▸ (j.isOpenEmbedding hjs).continuous
  have hlin (q : N) : 0 + L (c q).val = (e (f q)).val := by
    change 0 + L (c q).val = (e (e.symm (modelPoint (L (c q).val)))).val
    rw [zero_add, e.right_inv (hLe q)]
    rfl
  refine ⟨hjf ▸ j.isOpenEmbedding hjs,
    smooth_of_chart_affine c hc e he f hcont hcs hfe L.toContinuousLinearMap 0 hlin, ?_⟩
  intro p
  have hpj : p ∈ j.source := hjs.symm ▸ mem_univ _
  have hfpj : f p ∈ j.target := hjf ▸ j.map_source hpj
  have hinv (q : M) (hq : q ∈ j.target) : L.symm (e q).val = (c (j.symm q)).val := by
    have heq : f (j.symm q) = q := hjf ▸ j.right_inv hq
    calc
      L.symm (e q).val = L.symm (e (f (j.symm q))).val :=
        congrArg (fun x => L.symm (e x).val) heq.symm
      _ = (c (j.symm q)).val := by
        rw [← hlin (j.symm q), zero_add, L.symm_apply_apply]
  have hg : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val j.symm (f p) := by
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1 _ (f p)).mpr
    refine ⟨j.symm.continuousAt hfpj, e, he, c, hc, hfe p, hcs.symm ▸ mem_univ _,
      univ, isOpen_univ, mem_univ _, L.symm, L.symm.contDiff.contDiffOn, ?_⟩
    filter_upwards [j.open_target.mem_nhds hfpj] with q hq using hinv q hq
  refine ⟨j.symm, hg, hjf ▸ j.left_inv hpj, ?_, ?_⟩
  · exact Eventually.of_forall (fun q => hjf ▸ j.left_inv (hjs.symm ▸ mem_univ q))
  · filter_upwards [j.open_target.mem_nhds hfpj] with q hq
    exact hjf ▸ j.right_inv hq

open SmoothManifolds.ProductData (productChart productAtlas ProductCoordinates)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open private product_atlas from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductGeometry

theorem local_product : LocalProductNeighborhoods.{u} := by
  classical
  intro n k l M _ S g C E F hC hEF hE hF p
  obtain ⟨e, he, hk, hkl, hp, hEd, hFd⟩ := exists_joint_chart g C E F hC hEF hE hF p
  subst n
  let A := appendCoordinates k l
  let L := A.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euclidean k) (Euclidean l))
  let K := A.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euclidean k) (Euclidean l))
  let pr₁ := (ContinuousLinearMap.fst ℝ (Euclidean k) (Euclidean l)).comp A.symm.toContinuousLinearMap
  let pr₂ := (ContinuousLinearMap.snd ℝ (Euclidean k) (Euclidean l)).comp A.symm.toContinuousLinearMap
  let x₀ := (A.symm (e p).val).1
  let y₀ := (A.symm (e p).val).2
  have hsum (x : Euclidean k) (y : Euclidean l) : L x + K y = A (x, y) := by
    change A (x, 0) + A (0, y) = A (x, y)
    rw [← A.map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hsum' (y : Euclidean l) (x : Euclidean k) : K y + L x = A (x, y) :=
    (add_comm _ _).trans (hsum x y)
  have hproj₁ (x y) : pr₁ (K y + L x) = x := by
    rw [hsum']
    change (A.symm (A (x, y))).1 = x
    rw [A.symm_apply_apply]
  have hproj₂ (x y) : pr₂ (L x + K y) = y := by
    rw [hsum]
    change (A.symm (A (x, y))).2 = y
    rw [A.symm_apply_apply]
  have hcenter : A (x₀, y₀) = (e p).val := A.apply_symm_apply _
  let W : Set (Euclidean k × Euclidean l) := (fun z => modelPoint (A z)) ⁻¹' e.target
  have hW : IsOpen W := e.open_target.preimage
    ((SmoothManifolds.Frobenius.continuous_modelPoint _).comp A.continuous)
  have hpW : (x₀, y₀) ∈ W := by
    change modelPoint (A (x₀, y₀)) ∈ e.target
    rw [hcenter, show modelPoint (e p).val = e p from Subtype.ext rfl]
    exact e.map_source hp
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW (x₀, y₀) hpW
  let U := Metric.ball x₀ r
  let V := Metric.ball y₀ r
  have hx₀ : x₀ ∈ U := Metric.mem_ball_self hr
  have hy₀ : y₀ ∈ V := Metric.mem_ball_self hr
  have hbox (x : Euclidean k) (hx : x ∈ U) (y : Euclidean l) (hy : y ∈ V) :
      modelPoint (A (x, y)) ∈ e.target := hrW (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hx, hy⟩)
  have hUe (x : Euclidean k) (hx : x ∈ U) : modelPoint (K y₀ + L x) ∈ e.target := by
    rw [hsum']; exact hbox x hx y₀ hy₀
  have hVe (y : Euclidean l) (hy : y ∈ V) : modelPoint (L x₀ + K y) ∈ e.target := by
    rw [hsum]; exact hbox x₀ hx₀ y hy
  let X := axisSet e U pr₁ L (K y₀)
  let Y := axisSet e V pr₂ K (L x₀)
  obtain ⟨T, c, hc, hcsrc, hi, hX, hctgt, hcx, hcd⟩ := exists_axis_chart e he U
    Metric.isOpen_ball ⟨⟨x₀, hx₀⟩, (convex_ball x₀ r).isPreconnected⟩
    pr₁ L (K y₀) (fun x => hproj₁ x y₀) hUe
  obtain ⟨R, d, hd, hdsrc, hj, hY, hdtgt, hdy, hdd⟩ := exists_axis_chart e he V
    Metric.isOpen_ball ⟨⟨y₀, hy₀⟩, (convex_ball y₀ r).isPreconnected⟩
    pr₂ K (L x₀) (hproj₂ x₀) hVe
  have hpx : p ∈ X := by
    have h := axisSet_mem e U pr₁ L (K y₀) (fun x => hproj₁ x y₀) hUe x₀ hx₀
    rwa [hsum', hcenter, show modelPoint (e p).val = e p from Subtype.ext rfl, e.left_inv hp] at h
  have hpy : p ∈ Y := by
    have h := axisSet_mem e V pr₂ K (L x₀) (hproj₂ x₀) hVe y₀ hy₀
    rwa [hsum, hcenter, show modelPoint (e p).val = e p from Subtype.ext rfl, e.left_inv hp] at h
  let a : X := ⟨p, hpx⟩
  let b : Y := ⟨p, hpy⟩
  let B := (tangentStructure S).fiberCoordinates
  have hLinj : Function.Injective L := A.injective.comp (fun x y h => congrArg Prod.fst h)
  have hKinj : Function.Injective K := A.injective.comp (fun x y h => congrArg Prod.snd h)
  have hEL (q : M) (hq : q ∈ e.source) (v : TangentSpace S q) :
      v ∈ E.fiber q ↔ B.equiv e he q hq v ∈ LinearMap.range L.toLinearMap := by
    change v ∈ (tangentDistribution E).fiber q ↔ _
    rw [hEd q hq v]
    change B.equiv e he q hq v ∈ CoordinatePlane k ↔ _
    generalize B.equiv e he q hq v = z
    constructor
    · intro hz
      let t := A.symm z
      have ht : t.2 = 0 := by
        funext j
        have h := hz (j.natAdd k) (by change k ≤ k + j.val; omega)
        rw [← A.apply_symm_apply z, SmoothManifolds.appendCoordinates_natAdd] at h
        exact h
      exact ⟨t.1, by change A (t.1, 0) = z; rw [← ht]; exact A.apply_symm_apply z⟩
    · rintro ⟨x, rfl⟩ j hj
      let i : Fin l := ⟨j.val-k, by omega⟩
      have hi : i.natAdd k = j := Fin.ext (by change k + (j.val-k) = j.val; omega)
      change A (x, 0) j = 0
      rw [← hi, SmoothManifolds.appendCoordinates_natAdd]
      rfl
  have hFK (q : M) (hq : q ∈ e.source) (v : TangentSpace S q) :
      v ∈ F.fiber q ↔ B.equiv e he q hq v ∈ LinearMap.range K.toLinearMap := by
    rw [hFd q hq v]
    change longitudinalCoordinates hk (B.equiv e he q hq v) = 0 ↔ _
    generalize B.equiv e he q hq v = z
    constructor
    · intro hz
      let t := A.symm z
      have ht : t.1 = 0 := by
        funext j
        have h := congrFun hz j
        change z (j.castAdd l) = 0 at h
        rw [← A.apply_symm_apply z, SmoothManifolds.appendCoordinates_castAdd] at h
        exact h
      exact ⟨t.2, by change A (0, t.2) = z; rw [← ht]; exact A.apply_symm_apply z⟩
    · rintro ⟨y, rfl⟩
      funext j
      exact SmoothManifolds.appendCoordinates_castAdd k l (0, y) j
  let Qi (q : X) := (tangentStructure T).fiberCoordinates.equiv c hc q (hcsrc.symm ▸ mem_univ _)
  let Qj (q : Y) := (tangentStructure R).fiberCoordinates.equiv d hd q (hdsrc.symm ▸ mem_univ _)
  let Ii : SmoothImmersion T S Subtype.val :=
    ⟨hi, differential T S Subtype.val hi, differential_spec T S Subtype.val hi,
      fun q v w hvw => (Qi q).injective (hLinj (by rw [← hcd q v, ← hcd q w, hvw]))⟩
  let Ij : SmoothImmersion R S Subtype.val :=
    ⟨hj, differential R S Subtype.val hj, differential_spec R S Subtype.val hj,
      fun q v w hvw => (Qj q).injective (hKinj (by rw [← hdd q v, ← hdd q w, hvw]))⟩
  let h := P202.Geometry.SmoothMetrics.pullbackMetric g Subtype.val Ii
  let j := P202.Geometry.SmoothMetrics.pullbackMetric g Subtype.val Ij
  obtain ⟨P, hP, _, G, hG⟩ := Geo0702.Holonomy.ProductMetric.exists_product h j
    (SmoothManifolds.intrinsicBoundary_euclidean T) (SmoothManifolds.intrinsicBoundary_euclidean R)
  obtain ⟨J, hJ⟩ := product_atlas hP
  let t := productChart J c d
  have ht : t ∈ P.smoothStructure.val := by
    rw [hJ]
    exact Geo06.SmoothAtlases.subset_maximalExtension
      (SmoothManifolds.productAtlas_isContDiffAtlas J ⊤ T.smoothStructure.val R.smoothStructure.val
        T.smoothStructure.property.1 R.smoothStructure.property.1)
      ⟨c, hc, d, hd, rfl⟩
  have hts : t.source = univ := by
    rw [SmoothManifolds.productChart_source, hcsrc, hdsrc, univ_prod_univ]
  let W' := J.linearEquiv.symm.trans A
  have htpos (q : X × Y) : (t q).val = J.linearEquiv ((c q.1).val, (d q.2).val) :=
    (SmoothManifolds.productChart_source_apply J c d).2 q
  have hpos (q : X × Y) : W' (t q).val = A ((c q.1).val, (d q.2).val) := by
    rw [htpos]
    change A (J.linearEquiv.symm (J.linearEquiv _)) = _
    rw [J.linearEquiv.symm_apply_apply]
  have hcu (x : X) : (c x).val ∈ U := by
    have hx := c.map_source (hcsrc.symm ▸ mem_univ x)
    rwa [hctgt] at hx
  have hdv (y : Y) : (d y).val ∈ V := by
    have hy := d.map_source (hdsrc.symm ▸ mem_univ y)
    rwa [hdtgt] at hy
  have hW' (q : X × Y) : modelPoint (W' (t q).val) ∈ e.target := by
    rw [hpos]
    exact hbox _ (hcu q.1) _ (hdv q.2)
  let f : X × Y → M := fun q => e.symm (modelPoint (W' (t q).val))
  obtain ⟨hfopen, hf⟩ := localDiffeomorphism_of_chart_linear t ht e he W' hts hW'
  have hfe (q : X × Y) : f q ∈ e.source := e.map_target (hW' q)
  have hfp (q : X × Y) : (e (f q)).val = A ((c q.1).val, (d q.2).val) := by
    change (e (e.symm (modelPoint (W' (t q).val)))).val = _
    rw [e.right_inv (hW' q)]
    exact hpos q
  have hfa (x : X) : f (x, b) = x.val := by
    have hb : (d b).val = y₀ := hdy b
    apply e.injOn (hfe _) x.property.1
    apply Subtype.ext
    rw [hfp, hb, ← hsum']
    exact (congrArg (fun z => K y₀ + L z) (hcx x)).trans x.property.2.2
  have hfb (y : Y) : f (a, y) = y.val := by
    have ha : (c a).val = x₀ := hcx a
    apply e.injOn (hfe _) y.property.1
    apply Subtype.ext
    rw [hfp, ha, ← hsum]
    exact (congrArg (fun z => L x₀ + K z) (hdy y)).trans y.property.2.2
  have hRangeX (q : X) :
      LinearMap.range (differential T S Subtype.val hi q) = E.fiber q.val := by
    ext v
    rw [hEL q.val q.property.1 v]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨Qi q w, (hcd q w).symm⟩
    · rintro ⟨w, hw⟩
      refine ⟨(Qi q).symm w, (B.equiv e he q.val q.property.1).injective ?_⟩
      rw [hcd]
      exact (congrArg L ((Qi q).apply_symm_apply w)).trans hw
  have hRangeY (q : Y) :
      LinearMap.range (differential R S Subtype.val hj q) = F.fiber q.val := by
    ext v
    rw [hFK q.val q.property.1 v]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨Qj q w, (hdd q w).symm⟩
    · rintro ⟨w, hw⟩
      refine ⟨(Qj q).symm w, (B.equiv e he q.val q.property.1).injective ?_⟩
      rw [hdd]
      exact (congrArg K ((Qj q).apply_symm_apply w)).trans hw
  have hPlaqueX : IsInducedPlaque g E h hi := ⟨hX, hRangeX, fun _ _ _ => rfl⟩
  have hPlaqueY : IsInducedPlaque g F j hj := ⟨hY, hRangeY, fun _ _ _ => rfl⟩
  have hiso : IsLocalIsometry G g f := by
    refine ⟨hf, differential P S f hf.1, differential_spec P S f hf.1, ?_⟩
    intro q v w
    let Qt := (tangentStructure P).fiberCoordinates.equiv t ht q (hts.symm ▸ mem_univ _)
    let Qe := B.equiv e he (f q) (hfe q)
    have hdf := chart_affine_differential t ht e he f hf.1 hts hfe W'.toContinuousLinearMap 0
      (fun z => (zero_add _).trans ((hpos z).trans (hfp z).symm)) q
    let L' := (ContinuousLinearMap.fst ℝ (Euclidean k) (Euclidean l)).comp
      J.linearEquiv.symm.toContinuousLinearMap
    let K' := (ContinuousLinearMap.snd ℝ (Euclidean k) (Euclidean l)).comp
      J.linearEquiv.symm.toContinuousLinearMap
    have hd₁ := chart_affine_differential t ht c hc Prod.fst hP.1.1 hts
      (fun z => hcsrc.symm ▸ mem_univ z.1) L' 0
      (fun z => by
        rw [zero_add, htpos]
        change (J.linearEquiv.symm (J.linearEquiv ((c z.1).val, (d z.2).val))).1 = _
        rw [J.linearEquiv.symm_apply_apply]) q
    have hd₂ := chart_affine_differential t ht d hd Prod.snd hP.1.2.1 hts
      (fun z => hdsrc.symm ▸ mem_univ z.2) K' 0
      (fun z => by
        rw [zero_add, htpos]
        change (J.linearEquiv.symm (J.linearEquiv ((c z.1).val, (d z.2).val))).2 = _
        rw [J.linearEquiv.symm_apply_apply]) q
    let vv := J.linearEquiv.symm (Qt v)
    let ww := J.linearEquiv.symm (Qt w)
    have hcomp (a b : Euclidean (k + l)) (z : M) (hz : z ∈ e.source) :
        chartPairing g e he a b (e z).val =
          pairing g z ((B.equiv e he z hz).symm a) ((B.equiv e he z hz).symm b) := by
      unfold chartPairing
      dsimp only
      rw [show modelPoint (e z).val = e z from Subtype.ext rfl, e.left_inv hz,
        totalSection_of_mem _ z hz, totalSection_of_mem _ z hz]
      rfl
    have hmain := chartPairing_product g C E F hC hE hF hEF e he hEd
      (fun z hz u => by
        change u ∈ F.fiber z ↔ longitudinalCoordinates hk
          ((canonicalCotangent S).tangent.fiberCoordinates.equiv e he z hz u) = 0
        exact hFd z hz u) U V Metric.isOpen_ball Metric.isOpen_ball
      (convex_ball x₀ r) (convex_ball y₀ r) hbox x₀ (c q.1).val y₀ (d q.2).val
      hx₀ (hcu q.1) hy₀ (hdv q.2) vv ww
    have he₁ : (e q.1.val).val = A ((c q.1).val, y₀) := by
      rw [← hsum', hcx]
      exact q.1.property.2.2.symm
    have he₂ : (e q.2.val).val = A (x₀, (d q.2).val) := by
      rw [← hsum, hdy]
      exact q.2.property.2.2.symm
    rw [← hfp, ← he₁, ← he₂, hcomp _ _ _ (hfe q),
      hcomp _ _ _ q.1.property.1, hcomp _ _ _ q.2.property.1] at hmain
    rw [hG q v w]
    change pairing g (f q) (differential P S f hf.1 q v) (differential P S f hf.1 q w) =
      pairing g q.1.val (differential T S Subtype.val hi q.1 (differential P T Prod.fst hP.1.1 q v))
        (differential T S Subtype.val hi q.1 (differential P T Prod.fst hP.1.1 q w)) +
      pairing g q.2.val (differential R S Subtype.val hj q.2 (differential P R Prod.snd hP.1.2.1 q v))
        (differential R S Subtype.val hj q.2 (differential P R Prod.snd hP.1.2.1 q w))
    have hvw (v : TangentSpace P q) :
        differential P S f hf.1 q v = Qe.symm (A (J.linearEquiv.symm (Qt v))) :=
      Qe.injective ((hdf v).trans (Qe.apply_symm_apply _).symm)
    have hxw (v : TangentSpace P q) :
        differential T S Subtype.val hi q.1 (differential P T Prod.fst hP.1.1 q v) =
        (B.equiv e he q.1.val q.1.property.1).symm (L (J.linearEquiv.symm (Qt v)).1) :=
      (B.equiv e he q.1.val q.1.property.1).injective
        ((hcd q.1 _).trans ((congrArg L (hd₁ v)).trans
          ((B.equiv e he q.1.val q.1.property.1).apply_symm_apply _).symm))
    have hyw (v : TangentSpace P q) :
        differential R S Subtype.val hj q.2 (differential P R Prod.snd hP.1.2.1 q v) =
        (B.equiv e he q.2.val q.2.property.1).symm (K (J.linearEquiv.symm (Qt v)).2) :=
      (B.equiv e he q.2.val q.2.property.1).injective
        ((hdd q.2 _).trans ((congrArg K (hd₂ v)).trans
          ((B.equiv e he q.2.val q.2.property.1).apply_symm_apply _).symm))
    rw [hvw v, hvw w, hxw v, hxw w, hyw v, hyw w]
    exact hmain
  refine ⟨X, Y, a, b, T, R, h, j, hi, hj, P, hP, G, f, rfl, rfl,
    hPlaqueX, hPlaqueY, hG, hfopen, hiso, hfa, hfb, ?_, ?_⟩
  · intro y
    have hlinear (x : X) : K (d y).val + L (c x).val = (e (f (x, y))).val :=
      (hsum' _ _).trans (hfp (x, y)).symm
    have hs := smooth_of_chart_affine c hc e he _ (hfopen.continuous.comp
      (continuous_id.prodMk continuous_const)) hcsrc (fun x => hfe (x, y)) L _ hlinear
    refine ⟨hs, fun x => ?_⟩
    let Bx := B.equiv e he (f (x, y)) (hfe (x, y))
    have hD := chart_affine_differential c hc e he _ hs hcsrc (fun x => hfe (x, y)) L _ hlinear x
    ext v
    rw [hEL _ (hfe (x, y))]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨Qi x w, (hD w).symm⟩
    · rintro ⟨w, hw⟩
      exact ⟨(Qi x).symm w, Bx.injective
        ((hD _).trans ((congrArg L ((Qi x).apply_symm_apply w)).trans hw))⟩
  · intro x
    have hlinear (y : Y) : L (c x).val + K (d y).val = (e (f (x, y))).val :=
      (hsum _ _).trans (hfp (x, y)).symm
    have hs := smooth_of_chart_affine d hd e he _ (hfopen.continuous.comp
      (continuous_const.prodMk continuous_id)) hdsrc (fun y => hfe (x, y)) K _ hlinear
    refine ⟨hs, fun y => ?_⟩
    let By := B.equiv e he (f (x, y)) (hfe (x, y))
    have hD := chart_affine_differential d hd e he _ hs hdsrc (fun y => hfe (x, y)) K _ hlinear y
    ext v
    rw [hFK _ (hfe (x, y))]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨Qj y w, (hD w).symm⟩
    · rintro ⟨w, hw⟩
      exact ⟨(Qj y).symm w, By.injective
        ((hD _).trans ((congrArg K ((Qj y).apply_symm_apply w)).trans hw))⟩

private theorem curvature_mem
    (C : Connection (tangentBundle S)) (E : SmoothSubbundle (tangentBundle S) k)
    (hE : IsParallelSubbundle C E) (R : CurvatureTensor S)
    (hR : RepresentsCurvature C R) (p : M) (x y z : TangentSpace S p)
    (hz : z ∈ E.fiber p) : R.val p x y z ∈ E.fiber p := by
  obtain ⟨Z, hZp, hZ⟩ := exists_field_mem_near E p z hz
  obtain ⟨U, hsub, hU, hp⟩ := mem_nhds_iff.mp hZ
  let X := P202.Geometry.CurvatureAlgebra.fieldLift p x
  let Y := P202.Geometry.CurvatureAlgebra.fieldLift p y
  have hX : X.val p = x := P202.Geometry.CurvatureAlgebra.fieldLift_value p x
  have hY : Y.val p = y := P202.Geometry.CurvatureAlgebra.fieldLift_value p y
  rw [← hX, ← hY, ← hZp, hR, P202.Geometry.CurvatureAlgebra.curvature_apply]
  have h := cov_mem_on C E hE hU
  exact (E.fiber p).sub_mem
    ((E.fiber p).sub_mem (h X _ (h Y Z hsub) p hp) (h Y _ (h X Z hsub) p hp))
    (h _ Z hsub p hp)

private theorem curvature_mixed_first
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (E : SmoothSubbundle (tangentBundle S) k) (F : SmoothSubbundle (tangentBundle S) l)
    (hEF : IsOrthogonalSplitting g E F)
    (hE : IsParallelSubbundle C E)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (p : M) (x y z : TangentSpace S p) (hx : x ∈ E.fiber p) (hy : y ∈ F.fiber p) :
    R.val p x y z = 0 := by
  have hp (v w : TangentSpace S p) : pairing g p (R.val p x y v) w = 0 := by
    change curvatureForm g R p x y v w = 0
    rw [(P202.Geometry.CurvatureAlgebra.symmetries g C hC R hR p x y v w).2.2]
    exact (hEF p).2 _ (curvature_mem C E hE R hR p v w x hx) _ hy
  by_contra h
  exact (ne_of_gt (g.positive p _ h)) (hp z (R.val p x y z))

theorem mixed_curvature : MixedCurvature.{u} := by
  intro n k l M _ S g C E F hC hEF hE hF R hR p x y z hm
  have h₁ := curvature_mixed_first g C hC E F hEF hE R hR p
  have hFE : IsOrthogonalSplitting g F E := by
    intro q
    refine ⟨(hEF q).1.symm, ?_⟩
    intro v hv w hw
    exact (g.symmetric q v w).trans ((hEF q).2 w hw v hv)
  have h₂ := curvature_mixed_first g C hC F E hFE hF R hR p
  rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · exact h₁ x y z hx hy
  · exact h₂ x y z hx hy
  · simpa only [h₁ y z x hy hz, h₂ z x y hz hx, add_zero] using
      P202.Geometry.CurvatureAlgebra.first_bianchi g C hC R hR p x y z
  · simpa only [h₂ y z x hy hz, h₁ z x y hz hx, add_zero] using
      P202.Geometry.CurvatureAlgebra.first_bianchi g C hC R hR p x y z

section Geodesy

open P202.GeodesicData P202.CurveConnectionData
open SmoothManifolds.DifferentialData
open P202.Geometry.ConnectionForms (section_evaluation_surjective mulSection_apply)
open P202.Geometry

variable {N : Type u} [TopologicalSpace N] {T : SmoothManifold k .euclidean N}

private theorem connection_related_in_parallel_distribution
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T))
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D)
    (E : SmoothSubbundle (tangentBundle S) k) (hE : IsParallelSubbundle C E)
    (f : N → M) (hf : IsSmoothMap T S f)
    (hm : IsMetricPreserving h g f (differential T S f hf))
    (hRan : ∀ p, LinearMap.range (differential T S f hf p) = E.fiber (f p))
    (p : N)
    (hrel : ∀ Y : Field T, ∃ Y' : Field S,
      (∀ᶠ q in 𝓝 (f p), Y'.val q ∈ E.fiber q) ∧
      ∀ᶠ q in 𝓝 p, differential T S f hf q (Y.val q) = Y'.val (f q))
    (X Y : Field T) (X' Y' : Field S)
    (hX : ∀ᶠ q in 𝓝 p, differential T S f hf q (X.val q) = X'.val (f q))
    (hY : ∀ᶠ q in 𝓝 p, differential T S f hf q (Y.val q) = Y'.val (f q))
    (hY' : ∀ᶠ q in 𝓝 (f p), Y'.val q ∈ E.fiber q) :
    differential T S f hf p ((D.cov X Y).val p) = (C.cov X' Y').val (f p) := by
  let L := differential T S f hf
  let w := L p ((D.cov X Y).val p) - (C.cov X' Y').val (f p)
  obtain ⟨U, hUsub, hU, hp⟩ := mem_nhds_iff.mp hY'
  have hw : w ∈ E.fiber (f p) := (E.fiber (f p)).sub_mem
    (hRan p ▸ LinearMap.mem_range_self _ _) (cov_mem_on C E hE hU X' Y' hUsub _ hp)
  obtain ⟨v, hv⟩ : w ∈ LinearMap.range (L p) := hRan p ▸ hw
  obtain ⟨Z, hZ⟩ := section_evaluation_surjective (tangentBundle T) p v
  obtain ⟨Z', _, hZ'⟩ := hrel Z
  have htest : Z'.val (f p) = w := by rw [← hZ'.self_of_nhds, hZ]; exact hv
  have hkoszul := LeviCivita.koszulFunction_related_at f hf L (differential_spec T S f hf)
    h g hm X Y Z X' Y' Z' p hX hY hZ'
  have hd := LeviCivita.koszul_of_leviCivita TorsionAndMetric.torsion_apply h D hD X Y Z p
  have hc := LeviCivita.koszul_of_leviCivita TorsionAndMetric.torsion_apply g C hC X' Y' Z' (f p)
  rw [LeviCivita.koszulFunction_apply, LeviCivita.koszulFunction_apply] at hkoszul
  have heq : pairing g (f p) (L p ((D.cov X Y).val p)) (Z'.val (f p)) =
      pairing g (f p) ((C.cov X' Y').val (f p)) (Z'.val (f p)) := by
    rw [← hZ'.self_of_nhds]
    rw [hm]
    rw [hZ'.self_of_nhds]
    linarith only [hd, hc, hkoszul]
  rw [htest] at heq
  have hzero : pairing g (f p) w w = 0 := by
    change pairing g (f p) (L p ((D.cov X Y).val p) - (C.cov X' Y').val (f p)) w = _
    have hz := congrArg (fun F : TangentSpace S (f p) →ₗ[ℝ] ℝ => F w)
      (map_sub (pairing g (f p)) (L p ((D.cov X Y).val p)) ((C.cov X' Y').val (f p)))
    exact hz.trans (sub_eq_zero.mpr heq)
  have hw₀ : w = 0 := by
    by_contra hne
    exact (ne_of_gt (g.positive _ _ hne)) hzero
  exact sub_eq_zero.mp hw₀

/-- Connection intertwining on ambient representatives of leaf tangent
fields passes to actual curves by a finite smooth frame expansion. -/
private theorem geodesic_of_ambient_representatives
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T))
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D)
    (E : SmoothSubbundle (tangentBundle S) k) (hE : IsParallelSubbundle C E)
    (f : N → M) (hf : IsSmoothMap T S f)
    (hm : IsMetricPreserving h g f (differential T S f hf))
    (hRan : ∀ p, LinearMap.range (differential T S f hf p) = E.fiber (f p))
    (hrel : ∀ (p : N) (Y : Field T), ∃ Y' : Field S,
      (∀ᶠ q in 𝓝 (f p), Y'.val q ∈ E.fiber q) ∧
      ∀ᶠ q in 𝓝 p, differential T S f hf q (Y.val q) = Y'.val (f q))
    (I : Set ℝ) (q : ℝ → Phase T) (hq : IsGeodesicOn T D I q) :
    IsGeodesicOn S C I (fun t => ⟨f (q t).1, differential T S f hf (q t).1 (q t).2⟩) := by
  classical
  intro t ht
  obtain ⟨hv, ha⟩ := hq t ht
  let c : ℝ → N := fun s => (q s).1
  let v : (s : ℝ) → TangentSpace T (c s) := fun s => (q s).2
  let L := differential T S f hf
  have hv' := GaussLemma.velocity_smooth_postcomposition f hf (mem_univ t) hv
  refine ⟨hv', ?_⟩
  obtain ⟨Z, hZ⟩ := section_evaluation_surjective (tangentBundle T) (c t) (v t)
  have hVZ : HasVelocityWithinAt T c univ t (Z.val (c t)) := hZ.symm ▸ hv
  obtain ⟨Z', _, hZ'⟩ := hrel (c t) Z
  have hV' : HasVelocityWithinAt S (f ∘ c) univ t (Z'.val (f (c t))) := by
    rw [← hZ'.self_of_nhds]
    exact GaussLemma.velocity_smooth_postcomposition f hf (mem_univ t) hVZ
  obtain ⟨a, a', e, ha', he, hDF⟩ :=
    InducedConnections.curve_derivative_representation D Z (mem_univ t)
      uniqueDiffWithinAt_univ hVZ ha
  choose e' he't he' using fun i => hrel (c t) (e i)
  have hconn (i : Fin k) : L (c t) ((D.cov Z (e i)).val (c t)) =
      (C.cov Z' (e' i)).val (f (c t)) :=
    connection_related_in_parallel_distribution g h C D hC hD E hE f hf hm hRan
      (c t) (hrel (c t)) Z (e i) Z' (e' i) hZ' (he' i) (he't i)
  have hsum := InducedConnections.curve_derivative_sum C Z' (mem_univ t)
    uniqueDiffWithinAt_univ hV' Finset.univ
    (fun i s => a i s • (e' i).val (f (c s)))
    (fun i => a' i • (e' i).val (f (c t)) + a i t • (C.cov Z' (e' i)).val (f (c t)))
    (fun i _ => CurveCovariantDerivative.derivative_smul C
      (CurveCovariantDerivative.derivative_section_field C (e' i) Z' (mem_univ t) hV') (ha' i))
  have hvalue : L (c t) 0 = ∑ i, (a' i • (e' i).val (f (c t)) +
      a i t • (C.cov Z' (e' i)).val (f (c t))) := by
    rw [hDF, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add, map_smul, map_smul, (he' i).self_of_nhds, hconn i]
  change HasCovariantDerivativeAt C (f ∘ c) (fun s => L (c s) (v s)) t 0
  rw [← (L (c t)).map_zero, hvalue]
  apply InducedConnections.curve_derivative_congr C (mem_univ t) hsum
  filter_upwards [he, hv.1 (Filter.eventually_all.mpr he')] with s hs heq
  change (∑ i, a i s • (e' i).val (f (c s))) = L (c s) (v s)
  change v s = ∑ i, a i s • (e i).val (c s) at hs
  rw [hs, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, heq i]

open SmoothManifolds.Frobenius
  (longitudinalInclusion longitudinalProjection range_longitudinalInclusion
    longitudinalProjection_inclusion)
open private euclidean_inverse from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction

private theorem exists_local_retraction
    (E : SmoothSubbundle (tangentBundle S) k)
    (f : N → M) (hf : IsSmoothMap T S f)
    (hRan : ∀ p, LinearMap.range (differential T S f hf p) = E.fiber (f p))
    (hinj : ∀ p, Function.Injective (differential T S f hf p)) (p : N)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hep : f p ∈ e.source) (hEd : IsAdaptedChart (tangentDistribution E) e he) :
    ∃ r : M → N, ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val r (f p) ∧
      (r ∘ f) =ᶠ[𝓝 p] id := by
  obtain ⟨d, hd, hdp⟩ := T.smoothStructure.property.1.1 p
  obtain ⟨U, hU, hup, F, hF, hrep⟩ := (hf p).2 d hd e he hdp hep
  let B := (tangentStructure S).fiberCoordinates
  let Q := B.equiv e he (f p) hep
  let D := (tangentStructure T).fiberCoordinates
  let A := D.equiv d hd p hdp
  let L := differential T S f hf p
  let J := fderiv ℝ F (d p).val
  let P := longitudinalProjection (E.smooth (f p)).1
  let j := longitudinalInclusion (E.smooth (f p)).1
  have hj (v : TangentSpace T p) : Q (L v) = J (A v) :=
    SmoothManifolds.differential_jacobian T S f hf p L (differential_spec T S f hf p)
      d e hd he hdp hep A Q (D.isCoordinates d hd p hdp) (B.isCoordinates e he (f p) hep)
      U F hU hup hF hrep v
  have hple (v : TangentSpace T p) : Q (L v) ∈ LinearMap.range j.toLinearMap := by
    rw [range_longitudinalInclusion]
    apply (hEd (f p) hep (L v)).mp
    change differential T S f hf p v ∈ E.fiber (f p)
    rw [← hRan p]
    exact LinearMap.mem_range_self _ _
  have hproj (v : TangentSpace T p) : j (P (Q (L v))) = Q (L v) := by
    obtain ⟨u, hu⟩ := hple v
    rw [← hu]
    exact congrArg j (longitudinalProjection_inclusion _ u)
  have hc : Function.Bijective (P.comp J) := by
    constructor
    · intro x y hxy
      apply A.symm.injective
      apply hinj p
      apply Q.injective
      rw [← hproj (A.symm x), ← hproj (A.symm y), hj, hj,
        A.apply_symm_apply, A.apply_symm_apply]
      exact congrArg j hxy
    · intro y
      have hmem : Q.symm (j y) ∈ E.fiber (f p) := by
        apply (hEd (f p) hep _).mpr
        change Q (Q.symm (j y)) ∈ CoordinatePlane k
        rw [Q.apply_symm_apply, ← range_longitudinalInclusion (E.smooth (f p)).1]
        exact ⟨y, rfl⟩
      obtain ⟨v, hv⟩ : Q.symm (j y) ∈ LinearMap.range L := (hRan p).symm ▸ hmem
      refine ⟨A v, ?_⟩
      change P (J (A v)) = y
      rw [← hj, hv, Q.apply_symm_apply]
      exact longitudinalProjection_inclusion _ y
  let G := fun x => P (F x)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G U := P.contDiff.comp_contDiffOn hF
  have hdG : HasFDerivAt G (P.comp J) (d p).val := P.hasFDerivAt.comp _
    (((hF.contDiffAt (hU.mem_nhds hup)).differentiableAt (by simp)).hasFDerivAt)
  obtain ⟨K, hpK, hKG, hKi⟩ := euclidean_inverse ⊤ (by simp) G U hU hG (d p).val hup
    _ hdG hc
  let r := fun y => d.symm (modelPoint (K.symm (P (e y).val)))
  have hpcoord : K (d p).val = P (e (f p)).val := by
    rw [hKG]
    exact congrArg P hrep.self_of_nhds
  have hrcoord : K.symm (P (e (f p)).val) = (d p).val := by
    rw [← hpcoord, K.left_inv hpK]
  have hrp : r (f p) = p := by
    change d.symm (modelPoint (K.symm (P (e (f p)).val))) = p
    rw [hrcoord, show modelPoint (d p).val = d p from Subtype.ext rfl, d.left_inv hdp]
  have hleft : (r ∘ f) =ᶠ[𝓝 p] id := by
    have hcont := continuous_subtype_val.continuousAt.comp (d.continuousAt hdp)
    filter_upwards [hrep, d.open_source.mem_nhds hdp,
      hcont.preimage_mem_nhds (K.open_source.mem_nhds hpK)] with q hq hqd hqK
    change d.symm (modelPoint (K.symm (P (e (f q)).val))) = q
    have hqK' : (d q).val ∈ K.source := hqK
    rw [← hq, ← show K (d q).val = P (F (d q).val) from congrFun hKG _, K.left_inv hqK',
      show modelPoint (d q).val = d q from Subtype.ext rfl, d.left_inv hqd]
  have hpT : P (e (f p)).val ∈ K.target := hpcoord ▸ K.map_source hpK
  have hcontInv := K.symm.continuousAt hpT
  have hcontE : ContinuousAt (fun y : M => P (e y).val) (f p) :=
    P.continuous.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hep))
  have hcontD : ContinuousAt (fun x : Euclidean k => d.symm (modelPoint x)) (d p).val :=
    (d.symm.continuousAt (d.map_source hdp)).comp_of_eq
      (SmoothManifolds.Frobenius.continuous_modelPoint k).continuousAt (Subtype.ext rfl)
  have hinvE : ContinuousAt (fun y : M => K.symm (P (e y).val)) (f p) :=
    ContinuousAt.comp (g := K.symm) hcontInv hcontE
  refine ⟨r, ?_, hleft⟩
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 _ (f p)).mpr
  have hcont : ContinuousAt r (f p) := hcontD.comp_of_eq hinvE hrcoord
  have hV : IsOpen (P ⁻¹' K.target) := K.open_target.preimage P.continuous
  refine ⟨hcont, e, he, d, hd, hep, hrp.symm ▸ hdp,
    P ⁻¹' K.target, hV, hpT, K.symm ∘ P,
    hKi.comp P.contDiff.contDiffOn (fun _ h => h), ?_⟩
  have hW : {x : Euclidean k | modelPoint x ∈ d.target} ∈ 𝓝 (d p).val := by
    apply (d.open_target.preimage (SmoothManifolds.Frobenius.continuous_modelPoint k)).mem_nhds
    change modelPoint (d p).val ∈ d.target
    rw [show modelPoint (d p).val = d p from Subtype.ext rfl]
    exact d.map_source hdp
  have hnear := hinvE.preimage_mem_nhds (hrcoord.symm ▸ hW)
  filter_upwards [hnear] with q hq
  change K.symm (P (e q).val) =
    (d (d.symm (modelPoint (K.symm (P (e q).val))))).val
  rw [d.right_inv hq]
  rfl

private theorem exists_related_field_mem_near
    (E : SmoothSubbundle (tangentBundle S) k)
    (f : N → M) (hf : IsSmoothMap T S f)
    (hRan : ∀ p, LinearMap.range (differential T S f hf p) = E.fiber (f p))
    (hinj : ∀ p, Function.Injective (differential T S f hf p))
    (hcharts : HasAdaptedCoordinates (tangentDistribution E))
    (p : N) (Y : Field T) :
    ∃ Y' : Field S, (∀ᶠ q in 𝓝 (f p), Y'.val q ∈ E.fiber q) ∧
      ∀ᶠ q in 𝓝 p, differential T S f hf q (Y.val q) = Y'.val (f q) := by
  classical
  obtain ⟨e, he, hp, hEd⟩ := hcharts (f p)
  obtain ⟨r, hr, hrf⟩ := exists_local_retraction E f hf hRan hinj p e he hp hEd
  have hrp : r (f p) = p := hrf.self_of_nhds
  let i : TangentIndex S := ⟨e, he⟩
  let B := tangentBundle S
  have hbase : B.baseSet i = e.source := (tangentRealization S).baseSet i
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame B i
  obtain ⟨u, hu⟩ := local_frame_representative B b ⟨f p, hbase.symm ▸ hp⟩
  let L := differential T S f hf
  let push : M → Bundle.TotalSpace (Euclidean n) (TangentSpace S) :=
    fun q => ⟨f (r q), L (r q) (Y.val (r q))⟩
  have hYr := SmoothManifolds.manifoldContDiffAt_comp T.smoothStructure.property.1.1
    hr (Y.property (r (f p)))
  have hdf := P202.Geometry.SmoothMetrics.differential_totalMap_smooth f hf L
    (differential_spec T S f hf)
  have hpush : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      push (f p) := SmoothManifolds.manifoldContDiffAt_comp
    (tangentBundle T).totalManifold.smoothStructure.property.1.1 hYr
    (hdf ⟨r (f p), Y.val (r (f p))⟩)
  let v : M → Euclidean n := fun q => ((B.trivialization i) (push q)).2
  have hv : SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val v (f p) :=
    (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B i (push (f p))
      (by change f (r (f p)) ∈ B.baseSet i; rw [hrp, hbase]; exact hp)).comp
      (g := push) B.totalManifold.smoothStructure.property.1.1 hpush
  have hcoeff (j : Fin n) : ∃ F : GlobalSmooth S, F.val =ᶠ[𝓝 (f p)] (fun q => v q j) := by
    have hj := hv.postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff
    obtain ⟨F, hF, hFe⟩ := SmoothManifolds.exists_global_representative S (f p) _
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hj)
    exact ⟨⟨F, (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr hF⟩, hFe⟩
  choose F hF using hcoeff
  let Y' : Field S := ∑ j, mulSection (F j) (u j)
  have hframes : ∀ᶠ q in 𝓝 (f p), ∀ j, (u j).val q = totalSection (b.section_ j) q :=
    Filter.eventually_all.mpr hu
  have hscalars : ∀ᶠ q in 𝓝 (f p), ∀ j, (F j).val q = v q j :=
    Filter.eventually_all.mpr hF
  have hnear (q : M) (hq : q ∈ e.source) (huq : ∀ j, (u j).val q = totalSection (b.section_ j) q)
      (hFq : ∀ j, (F j).val q = v q j) :
      (tangentStructure S).fiberCoordinates.equiv e he q hq (Y'.val q) = v q := by
    have hqb : q ∈ B.baseSet i := hbase.symm ▸ hq
    have heval (j : Fin n) : (u j).val q = coordinateVector i j q := by
      rw [huq j, totalSection_of_mem _ q hqb]
      exact LeviCivita.trivializationFrame_section i j ⟨q, hqb⟩
    have hval : Y'.val q = (B.fiberCoordinates i q hqb).symm (v q) := by
      change (∑ j : Fin n, mulSection (F j) (u j)).val q = _
      simp only [Submodule.coe_sum, Finset.sum_apply, mulSection_apply, heval, hFq]
      obtain h := LeviCivita.coordinate_expansion i q hqb ((B.fiberCoordinates i q hqb).symm (v q))
      rwa [LinearEquiv.apply_symm_apply] at h
    rw [hval]
    have heq : B.fiberCoordinates i q hqb = (tangentStructure S).fiberCoordinates.equiv e he q hq := by
      ext z j
      exact congrFun ((tangentRealization S).coordinates i q hq z) j
    rw [← heq, LinearEquiv.apply_symm_apply]
  have hevent : ∀ᶠ q in 𝓝 (f p), q ∈ e.source := e.open_source.mem_nhds hp
  have hfrcont : ContinuousAt (f ∘ r) (f p) := (hf (r (f p))).1.comp hr.1
  have hfrevent : ∀ᶠ q in 𝓝 (f p), f (r q) ∈ e.source := by
    apply hfrcont.preimage_mem_nhds
    change e.source ∈ 𝓝 (f (r (f p)))
    rwa [hrp]
  refine ⟨Y', ?_, ?_⟩
  · filter_upwards [hevent, hfrevent, hframes, hscalars] with q hq hrq huq hFq
    apply (hEd q hq _).mpr
    change (tangentStructure S).fiberCoordinates.equiv e he q hq (Y'.val q) ∈ CoordinatePlane k
    rw [hnear q hq huq hFq]
    have hmem : L (r q) (Y.val (r q)) ∈ E.fiber (f (r q)) :=
      hRan (r q) ▸ LinearMap.mem_range_self _ _
    have hcoord := (hEd (f (r q)) hrq _).mp hmem
    change ((B.trivialization i) ⟨f (r q), L (r q) (Y.val (r q))⟩).2 ∈ CoordinatePlane k
    rwa [(tangentRealization S).coordinates i (f (r q)) hrq]
  · filter_upwards [hrf, (hf p).1.eventually hevent, (hf p).1.eventually hframes,
      (hf p).1.eventually hscalars] with q hrq hq huq hFq
    apply ((tangentStructure S).fiberCoordinates.equiv e he (f q) hq).injective
    rw [hnear (f q) hq huq hFq]
    change _ = ((B.trivialization i) ⟨f (r (f q)), L (r (f q)) (Y.val (r (f q)))⟩).2
    change r (f q) = q at hrq
    rw [hrq, (tangentRealization S).coordinates i (f q) hq]

theorem leaves_totally_geodesic : LeavesTotallyGeodesic.{u} := by
  intro n k M N _ _ S T g h C D E f hf hC hD hE hRan hm I _ q hq
  have hinj (p : N) : Function.Injective (differential T S f hf p) := by
    intro v w he
    have hz : differential T S f hf p (v - w) = 0 :=
      (map_sub (differential T S f hf p) v w).trans (sub_eq_zero.mpr he)
    have h0 := hm p (v - w) (v - w)
    rw [hz] at h0
    have hzero : pairing h p (v - w) (v - w) = 0 := by simpa using h0.symm
    apply sub_eq_zero.mp
    by_contra hne
    exact (ne_of_gt (h.positive p _ hne)) hzero
  have hcharts := (Geo06.FrobeniusCoordinates.adapted_coordinates (tangentDistribution E)).mp
    (SplittingLeaves.parallel_involutive C E hC.1 hE)
  exact geodesic_of_ambient_representatives g h C D hC hD E hE f hf hm hRan
    (fun p Y => exists_related_field_mem_near E f hf hRan hinj hcharts p Y) I q hq

end Geodesy

end LocalGeometry
end Geo0702.Holonomy.LocalProduct
