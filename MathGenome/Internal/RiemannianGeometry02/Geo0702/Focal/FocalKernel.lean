import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalKernel
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.NormalDifferential
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.SegmentExtension
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Geo0702.Focal.FocalKernel

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.DifferentialData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open SmoothManifolds (differential differential_spec differential_exists differential_comp)
open P202.MetricData P202.GeodesicData P202.ExponentialJacobiData P202.JacobiData
  P202.CurveConnectionData P202.ConnectionData P202.CurvatureData
open P202.Geometry
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
  Specs.Geo0702.Focal.NormalDifferential Specs.Geo0702.Focal.FocalKernel
open Set Filter
open scoped Topology

open private normal_radial smooth_representative differential_of_germ
    scaled_smooth_representative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.NormalDifferential

universe u

private theorem jacobi_unique {m : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold m .euclidean N} {h : RiemannianMetric T}
    {C : Connection (tangentBundle T)} (hC : P202.LeviCivitaData.IsLeviCivita h C)
    {R : CurvatureTensor T} (hR : RepresentsCurvature C R)
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase T}
    (hq : IsGeodesicOn T C I.carrier q) (h0 : 0 ∈ I.carrier)
    {J K : (s : ℝ) → TangentSpace T (q s).1}
    (hJ : IsJacobiField C R I.carrier q J) (hK : IsJacobiField C R I.carrier q K)
    (he : J 0 = K 0) {w : TangentSpace T (q 0).1}
    (hDJ : HasCovariantDerivativeAt C (fun s => (q s).1) J 0 w)
    (hDK : HasCovariantDerivativeAt C (fun s => (q s).1) K 0 w) :
    ∀ s ∈ I.carrier, J s = K s := by
  obtain ⟨U, _, _, _, hu⟩ :=
    Geo0701.C0205.exists_unique T h C hC R hR I q hq 0 h0 (K 0) w
  exact fun s hs => (hu J hJ he hDJ s hs).trans (hu K hK rfl hDK s hs).symm

private def jacobiRestriction {m : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold m .euclidean N} {h : RiemannianMetric T}
    {C : Connection (tangentBundle T)} (hC : P202.LeviCivitaData.IsLeviCivita h C)
    {R : CurvatureTensor T} (hR : RepresentsCurvature C R)
    {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase T}
    (hq : IsGeodesicOn T C I.carrier q) (h0 : 0 ∈ I.carrier)
    {b : ℝ} (hsub : Icc 0 b ⊆ I.carrier)
    {X : Type u} [AddCommGroup X] [Module ℝ X]
    (J : X → (s : ℝ) → TangentSpace T (q s).1)
    (W V : X →ₗ[ℝ] TangentSpace T (q 0).1)
    (hJ : ∀ x, IsJacobiField C R I.carrier q (J x))
    (hJ₀ : ∀ x, J x 0 = W x)
    (hJ₁ : ∀ x, HasCovariantDerivativeAt C (fun s => (q s).1) (J x) 0 (V x)) :
    X →ₗ[ℝ] ((s : Icc (0 : ℝ) b) → TangentSpace T (q s.val).1) where
  toFun x s := J x s.val
  map_add' v w := by
    funext s
    exact jacobi_unique hC hR hq h0 (hJ (v + w))
      (JacobiIVP.jacobi_add C R (hJ v) (hJ w))
      (by rw [hJ₀, hJ₀, hJ₀, map_add]) (hJ₁ (v + w))
      (by
        rw [map_add]
        exact CurveCovariantDerivative.derivative_add C (mem_univ _)
          uniqueDiffWithinAt_univ (hJ₁ v) (hJ₁ w)) s.val (hsub s.property)
  map_smul' r v := by
    funext s
    exact jacobi_unique hC hR hq h0 (hJ (r • v))
      (JacobiIVP.jacobi_smul C R (hJ v) r)
      (by rw [hJ₀, hJ₀, map_smul]) (hJ₁ (r • v))
      (by
        rw [map_smul]
        exact CurveCovariantDerivative.derivative_const_smul C (hJ₁ v) r)
      s.val (hsub s.property)

private theorem derivative_eq_of_eqOn_segment {m : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold m .euclidean N} (C : Connection (tangentBundle T))
    {q : ℝ → N} {J K : (s : ℝ) → TangentSpace T (q s)}
    {b : ℝ} (hb : 0 < b) {v w : TangentSpace T (q 0)}
    (hJ : HasCovariantDerivativeAt C q J 0 v)
    (hK : HasCovariantDerivativeAt C q K 0 w)
    (he : ∀ s ∈ Icc (0 : ℝ) b, J s = K s) : v = w := by
  have h0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hJ' := SecondVariation.hasCovariantDerivativeWithinAt_mono C hJ (subset_univ (Icc 0 b))
  have hK' := SecondVariation.hasCovariantDerivativeWithinAt_mono C hK (subset_univ (Icc 0 b))
  exact CurveCovariantDerivative.covariantDerivative_unique C h0 (uniqueDiffOn_Icc hb 0 h0)
    (SecondVariation.hasCovariantDerivativeWithinAt_congr_field C h0 hJ'
      (fun s hs => (he s hs).symm)) hK'

section
variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h}

local instance : TopologicalSpace (NormalVector D) := (normalBundle D).topology

private theorem differential_scaling (L : Splitting D) (hL : IsSplitting D L)
    (z : NormalVector D) (t : ℝ) (ht : t ≠ 0)
    (hd : fiberScale D t z ∈ normalExponentialDomain D) :
    ∃ (E : NormalTangent D z ≃ₗ[ℝ] NormalTangent D (fiberScale D t z))
      (A : NormalTangent D (fiberScale D t z) →ₗ[ℝ]
        TangentSpace T (normalExp D (fiberScale D t z))),
      IsDifferential (normalManifold D) T (normalExp D) (fiberScale D t z) A ∧
      IsDifferential (normalManifold D) T (normalExp D ∘ fiberScale D t) z
        (A.comp E.toLinearMap) := by
  obtain ⟨hs, hscale⟩ := Geo0702.Focal.NormalSplitting.scaling_differential D L hL t
  let B := differential (normalManifold D) (normalManifold D) (fiberScale D t) hs z
  have hB : Function.Bijective B := by
    constructor
    · intro v w he
      have hpair := (hscale z v).symm.trans ((congrArg (L (fiberScale D t z)) he).trans (hscale z w))
      apply (L z).injective
      have hx := congrArg (fun x : SplitFiber D z => x.1) hpair
      have hw := congrArg (fun x : SplitFiber D z => x.2) hpair
      exact Prod.ext hx (smul_right_injective _ ht hw)
    · intro v
      let xw := L (fiberScale D t z) v
      refine ⟨(L z).symm (xw.1, t⁻¹ • xw.2), (L (fiberScale D t z)).injective ?_⟩
      rw [hscale, LinearEquiv.apply_symm_apply]
      change (xw.1, t • (t⁻¹ • xw.2)) = xw
      rw [smul_inv_smul₀ ht xw.2]
  let E := LinearEquiv.ofBijective B hB
  have hsm := Geo0702.Focal.NormalDifferential.exp_smooth D
  obtain ⟨G, hG, hGeq⟩ := smooth_representative (normalManifold D) T (normalExp D)
    hsm.1 hsm.2 (fiberScale D t z) hd
  let G' := differential (normalManifold D) T G hG (fiberScale D t z)
  have hG' := differential_spec (normalManifold D) T G hG (fiberScale D t z)
  have hcomp := differential_comp (normalManifold D) (normalManifold D) T
    (fiberScale D t) G hs hG z B G' (differential_spec _ _ _ hs z) hG'
  have he : G ∘ fiberScale D t =ᶠ[𝓝 z] normalExp D ∘ fiberScale D t :=
    (hs z).1.tendsto.eventually hGeq
  refine ⟨E, _, differential_of_germ (normalManifold D) T hGeq hG', ?_⟩
  exact differential_of_germ (normalManifold D) T he hcomp

private theorem initialFiber_cast {b : ℝ} (c : NormalSegment D b)
    (e : f c.point = (c.segment.phase c.segment.left).1) :
    c.initialFiber = (castTangent T e).symm := by
  have cast_symm {p q : N} (r : p = q) :
      castTangent T r.symm = (castTangent T r).symm := by
    subst q
    rfl
  exact cast_symm e

private theorem scaled_differential_unique (z : NormalVector D) (t : ℝ)
    (hd : fiberScale D t z ∈ normalExponentialDomain D)
    {A B : NormalTangent D z →ₗ[ℝ] TangentSpace T (normalExp D (fiberScale D t z))}
    (hA : IsDifferential (normalManifold D) T (normalExp D ∘ fiberScale D t) z A)
    (hB : IsDifferential (normalManifold D) T (normalExp D ∘ fiberScale D t) z B) : A = B := by
  obtain ⟨G, hG, he⟩ := scaled_smooth_representative D z t hd
  have hU := (differential_exists (normalManifold D) T G hG z).unique
    (differential_of_germ (normalManifold D) T he.symm hA)
    (differential_of_germ (normalManifold D) T he.symm hB)
  apply LinearMap.ext
  intro v
  exact (castTangent T he.symm.eq_of_nhds).injective (LinearMap.congr_fun hU v)

private theorem segment_eq_of_phase_eq {a b : ℝ} {C : Connection (tangentBundle T)}
    (A B : Segment C a b) (h : A.phase = B.phase) : A = B := by
  cases A
  cases B
  congr

private theorem equal_dimension_bijective {z : NormalVector D} {p : N}
    (L : Splitting D) (A : NormalTangent D z →ₗ[ℝ] TangentSpace T p)
    (hinj : Function.Injective A) : Function.Bijective A := by
  let P := Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion
  letI := P.space.topology
  letI := D.geometry.splitting.orthogonal.right.topology
  letI := D.geometry.splitting.sum.space.topology
  let G := selectedCoordinates T p
  let Q : NormalTangent D z ≃ₗ[ℝ] TangentSpace T p :=
    (((L z).trans (D.geometry.splitting.iso.equiv z.proj)).trans
      (selectedCoordinates T (f z.proj))).trans G.symm
  letI : FiniteDimensional ℝ (TangentSpace T p) := G.symm.finiteDimensional
  let B : TangentSpace T p →ₗ[ℝ] TangentSpace T p := A.comp Q.symm.toLinearMap
  have hB : Function.Injective B := hinj.comp Q.symm.injective
  refine ⟨hinj, fun y => ?_⟩
  obtain ⟨w, hw⟩ := (LinearEquiv.ofInjectiveEndo B hB).surjective y
  exact ⟨Q.symm w, hw⟩

private theorem nonzero_kernel_of_not_injective (z : NormalVector D) (t : ℝ)
    (A : NormalTangent D (fiberScale D t z) →ₗ[ℝ]
      TangentSpace T (normalExp D (fiberScale D t z)))
    (hn : ¬ Function.Injective A) :
    ∃ v ∈ LinearMap.ker A, v ≠ 0 := by
  classical
  by_contra hnone
  apply hn
  intro x y hxy
  by_contra hne
  let v : NormalTangent D (fiberScale D t z) := x + (-1 : ℝ) • y
  have hv : A v = 0 := by
    change A (x + (-1 : ℝ) • y) = 0
    rw [map_add, map_smul, hxy]
    apply Subtype.ext
    apply LinearMap.ext
    intro k
    change (A y).val k + (-1 : ℝ) * (A y).val k = 0
    ring
  apply hnone
  refine ⟨v, hv, ?_⟩
  intro hv₀
  apply hne
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  have hadd := congrArg (fun w : NormalTangent D (fiberScale D t z) => w.val k) hv₀
  change x.val k + (-1 : ℝ) * y.val k = 0 at hadd
  rw [neg_one_mul, ← sub_eq_add_neg] at hadd
  exact sub_eq_zero.mp hadd

end

set_option maxHeartbeats 8000000 in
theorem focal_kernel : FocalKernelType.{u} := by
  classical
  intro n m M N _ _ S T f g h D b c t ht
  letI := (normalBundle D).topology
  rcases c with ⟨p, ν, seg, hstart, hspeed⟩
  let z : NormalVector D := ⟨p, ν⟩
  let C := D.geometry.ambientLeviCivita
  let R := ambientCurvature D
  let F := ambientFamily D
  let I := F.interval (normalPhase D z)
  let q := F.curve (normalPhase D z)
  have hF := Geo0702.maximalGeodesicFamily_spec C (normalPhase D z)
  have hq : IsGeodesicOn T C I.carrier q := hF.2.2.1
  have h0 : 0 ∈ I.carrier := hF.1
  have hR : RepresentsCurvature C R := P202.Geometry.CurvatureAlgebra.curvatureFiber_apply _
  have hC := D.geometry.isAmbientLeviCivita
  have hb : 0 < b := seg.ordered
  -- The maximal geodesic agrees with the given segment in both phase components.
  obtain ⟨I', q', hsub', hq', heq⟩ := seg.extends_geodesic
  have hinit' : q' 0 = normalPhase D z := (heq seg.left).trans hstart
  obtain ⟨hsubI, hqq'⟩ := hF.2.2.2 I' q' (hsub' (left_mem_Icc.mpr hb.le)) hinit' hq'
  have hsub : Icc (0 : ℝ) b ⊆ I.carrier := hsub'.trans hsubI
  let seg' := restrictSegmentValue C I q hq hb hsub
  have hseg : seg = seg' := segment_eq_of_phase_eq seg seg' (funext fun s =>
    ((hqq' (hsub' s.property)).trans (heq s)).symm)
  have hd : fiberScale D t.val z ∈ normalExponentialDomain D :=
    (normal_radial D z t.val).1.mp (hsub t.property)
  have hz : squaredLength D z = 1 := by
    have he := hspeed seg.left
    rw [hstart] at he
    exact he
  clear hinit' heq hsub' hq' hqq' hsubI
  revert hstart hspeed
  rw [hseg]
  intro hstart hspeed
  let c : NormalSegment D b := ⟨p, ν, seg', hstart, hspeed⟩
  change fiberScale D t.val z ∈ normalExponentialDomain D ∧
    ∃ A : NormalTangent D (fiberScale D t.val z) →ₗ[ℝ] TangentSpace T (normalExp D (fiberScale D t.val z)),
      IsDifferential (normalManifold D) T (normalExp D) (fiberScale D t.val z) A ∧
      ∃ K : Submodule ℝ c.segment.Field,
        (∀ U, U ∈ K ↔ c.IsNormalJacobi U ∧ U t = 0) ∧
        Nonempty (LinearMap.ker A ≃ₗ[ℝ] K) ∧
        Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker A) ∧
        (¬ Function.Bijective A ↔ c.IsFocalAt t)
  obtain ⟨L, hL⟩ := Geo0702.Focal.NormalSplitting.splitting_exists D
  obtain ⟨E, A, hA, hcomp⟩ := differential_scaling L hL z t.val ht.ne' hd
  obtain ⟨hp, hterminal, B, hB, hfield⟩ :=
    Geo0702.Focal.NormalDifferential.exp_jacobi_differential D L hL z hz t.val ht hd
  have hBA : B = A.comp E.toLinearMap := scaled_differential_unique z t.val hd hB hcomp
  let P := Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion
  letI := P.space.topology
  letI := D.geometry.splitting.orthogonal.right.topology
  letI := D.geometry.splitting.sum.space.topology
  let e := castTangent T hp
  let d := D.immersion.differential p
  let a := D.geometry.shape p ν
  let split := D.geometry.splitting.iso.equiv p
  let π := Specs.Geo0702.Immersion.ImmersionData.tangentProjection D.immersion
    D.geometry.ambientMetric D.geometry.splitting p
  have hdec (x : SplitFiber D z) : split x = d x.1 + x.2.val :=
    D.geometry.splitting.canonical p x
  have hπ (v : TangentSpace T (f p)) : π v = (split.symm v).1 := rfl
  have hπd (x : TangentSpace S p) : π (d x) = x := by
    have he : split (x, 0) = d x := by simpa using hdec (x, 0)
    rw [hπ, ← he, split.symm_apply_apply]
  have hinit (U : c.segment.Field) : c.initialValue U = e.symm (U c.segment.left) := by
    change c.initialFiber (U c.segment.left) = _
    rw [initialFiber_cast c hp]
    rfl
  let W : NormalTangent D z →ₗ[ℝ] TangentSpace T (q 0).1 :=
    e.toLinearMap.comp (d.comp ((LinearMap.fst ℝ _ _).comp (L z).toLinearMap))
  let initialDerivative : SplitFiber D z →ₗ[ℝ] SplitFiber D z :=
    LinearMap.prod (((-1 : ℝ) • a).comp (LinearMap.fst ℝ _ _)) (LinearMap.snd ℝ _ _)
  let V : NormalTangent D z →ₗ[ℝ] TangentSpace T (q 0).1 :=
    e.toLinearMap.comp (split.toLinearMap.comp (initialDerivative.comp (L z).toLinearMap))
  have hW (v : NormalTangent D z) : W v = e (d (L z v).1) := rfl
  have hV (v : NormalTangent D z) : V v = e (split (-a (L z v).1, (L z v).2)) := by
    change e (split ((-1 : ℝ) • a (L z v).1, (L z v).2)) = _
    rw [← GaussWeingarten.tangent_neg_as_smul]
  choose J hJ hJ0 hDJ hJt hpair _ using hfield
  have hJ₀ (v : NormalTangent D z) : J v 0 = W v := hJ0 v
  have hJ₁ (v : NormalTangent D z) :
      HasCovariantDerivativeAt C (fun s => (q s).1) (J v) 0 (V v) := by
    have heq : V v = e (-d (a (L z v).1) + (L z v).2.val) := by
      rw [hV]
      apply congrArg e
      have hh := hdec (-a (L z v).1, (L z v).2)
      have hn : d (-a (L z v).1) = -d (a (L z v).1) := calc
        _ = d ((-1 : ℝ) • a (L z v).1) :=
          congrArg d (GaussWeingarten.tangent_neg_as_smul p _)
        _ = (-1 : ℝ) • d (a (L z v).1) := d.map_smul (-1 : ℝ) _
        _ = _ := (GaussWeingarten.tangent_neg_as_smul (f p) _).symm
      exact hh.trans (congrArg (fun y : TangentSpace T (f p) => y + (L z v).2.val) hn)
    exact heq.symm ▸ hDJ v
  have hjuniq := @jacobi_unique _ _ _ _ _ _ hC _ hR _ _ hq h0
  let Φ : NormalTangent D z →ₗ[ℝ] c.segment.Field :=
    jacobiRestriction hC hR hq h0 hsub J W V hJ hJ₀ hJ₁
  have hend (v : NormalTangent D z) : castTangent T hterminal (B v) = Φ v t := hJt v
  have hend' (v : NormalTangent D z) : Φ v t = 0 ↔ B v = 0 := by
    rw [← hend, ← map_zero (castTangent T hterminal)]
    exact (castTangent T hterminal).injective.eq_iff
  have hzero : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hinj : Function.Injective Φ := by
    intro v w he
    have heqJ : ∀ s ∈ Icc 0 b, J v s = J w s :=
      fun s hs => congrFun he ⟨s, hs⟩
    have hEq0 : e (d (L z v).1) = e (d (L z w).1) :=
      (hJ₀ v).symm.trans ((heqJ 0 hzero).trans (hJ₀ w))
    have hx : (L z v).1 = (L z w).1 := by
      exact (hπd _).symm.trans ((congrArg π (e.injective hEq0)).trans (hπd _))
    have hEq1 := (hV v).symm.trans
      ((derivative_eq_of_eqOn_segment C hb (hJ₁ v) (hJ₁ w) heqJ).trans (hV w))
    have hw := congrArg (fun x : SplitFiber D z => x.2) (split.injective (e.injective hEq1))
    exact (L z).injective (Prod.ext hx hw)
  have hvalue (v : NormalTangent D z) : c.initialValue (Φ v) = d (L z v).1 :=
    (hinit (Φ v)).trans ((congrArg e.symm (hJ₀ v)).trans (e.symm_apply_apply _))
  -- Vanishing at a positive parameter forces the radial coefficient to vanish.
  let K := LinearMap.range (Φ.comp (LinearMap.ker B).subtype)
  have hK₀ : ∀ U ∈ K, c.IsNormalJacobi U ∧ U t = 0 := by
    intro U hU
    obtain ⟨v, rfl⟩ := hU
    let v₀ := v.val
    have hv₀ : B v₀ = 0 := v.property
    change c.IsNormalJacobi (Φ v₀) ∧ Φ v₀ t = 0
    have hvan := (hend' v₀).mpr hv₀
    have horth := hpair v₀ t.val (hsub t.property)
    change pairing h (q t.val).1 (Φ v₀ t) (q t.val).2 = _ at horth
    rw [hvan, LinearMap.BilinForm.zero_left] at horth
    have hscalar := (mul_eq_zero.mp horth.symm).resolve_left ht.ne'
    obtain ⟨Y, hY⟩ := hJ v₀
    let Yr : c.segment.Field := fun s => Y s.val
    have hjets := Geo0702.jacobiJet_extends h C hC R hR I q hq hb hsub (Φ v₀) Yr
    have hδ := CurveCovariantDerivative.covariantDerivative_unique C (mem_univ 0)
      uniqueDiffWithinAt_univ (hY 0 h0).1 (hJ₁ v₀)
    refine ⟨⟨Yr, hjets.mpr ⟨J v₀, Y, hY, fun _ => ⟨rfl, rfl⟩⟩, ?_, ?_⟩, hvan⟩
    · apply (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c _).mpr
      refine ⟨?_, ?_⟩
      · intro s
        exact (h.symmetric (q s.val).1 (q s.val).2 (J v₀ s.val)).trans
          ((hpair v₀ s.val (hsub s.property)).trans (by rw [hscalar, mul_zero]))
      · rw [hvalue v₀]
        exact ⟨(L z v₀).1, rfl⟩
    · change π (c.initialValue Yr) = -a (π (c.initialValue (Φ v₀)))
      rw [hvalue v₀, hπd (L z v₀).1]
      have hY0 : c.initialValue Yr = split (-a (L z v₀).1, (L z v₀).2) :=
        (hinit Yr).trans ((congrArg e.symm (hδ.trans (hV v₀))).trans (e.symm_apply_apply _))
      exact (congrArg π hY0).trans
        ((hπ _).trans (congrArg Prod.fst (split.symm_apply_apply _)))
  -- Recover a variation vector from the tangent initial value and normal derivative.
  have hK₁ : ∀ U : c.segment.Field, c.IsNormalJacobi U → U t = 0 → U ∈ K := by
    intro U hU hUt
    obtain ⟨Y, hY, hnormal, hshape⟩ := hU
    obtain ⟨Jo, Vo, hJo, hagree⟩ :=
      (Geo0702.jacobiJet_extends h C hC R hR I q hq hb hsub U Y).mp hY
    obtain ⟨x, hx⟩ :=
      ((Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c U).mp hnormal).2
    change d x = c.initialValue U at hx
    have hshape' : π (c.initialValue Y) = -a x := by
      change π (c.initialValue Y) = -a (π (c.initialValue U)) at hshape
      rwa [← hx, hπd] at hshape
    let w := (split.symm (c.initialValue Y)).2
    let v := (L z).symm (x, w)
    have hv : L z v = (x, w) := (L z).apply_symm_apply _
    have hV' : V v = Vo 0 := by
      rw [hV, hv]
      have he : (-a x, w) = split.symm (c.initialValue Y) := by
        exact Prod.ext (hshape'.symm.trans (hπ _)) rfl
      rw [he, split.apply_symm_apply, hinit, e.apply_symm_apply]
      exact (hagree c.segment.left).2.symm
    have hW' : W v = Jo 0 := by
      rw [hW, hv, hx, hinit, e.apply_symm_apply]
      exact (hagree c.segment.left).1.symm
    have hfun : Φ v = U := by
      funext s
      exact (hjuniq (hJ v) ⟨Vo, hJo⟩ ((hJ₀ v).trans hW') (hJ₁ v)
        (hV'.symm ▸ (hJo 0 h0).1) s.val (hsub s.property)).trans (hagree s).1
    have hker : v ∈ LinearMap.ker B := (hend' v).mp (hfun.symm ▸ hUt)
    exact ⟨⟨v, hker⟩, hfun⟩
  have hK (U : c.segment.Field) : U ∈ K ↔ c.IsNormalJacobi U ∧ U t = 0 :=
    ⟨hK₀ U, fun hu => hK₁ U hu.1 hu.2⟩
  have hΦinj : Function.Injective (Φ.comp (LinearMap.ker B).subtype) :=
    hinj.comp Subtype.coe_injective
  have eKB : LinearMap.ker (A.comp E.toLinearMap) ≃ₗ[ℝ] K := by
    rw [← hBA]
    exact LinearEquiv.ofInjective (Φ.comp (LinearMap.ker B).subtype) hΦinj
  let eAB : LinearMap.ker (A.comp E.toLinearMap) ≃ₗ[ℝ] LinearMap.ker A :=
    { toFun := fun v => ⟨E v.val, v.property⟩
      invFun := fun v => ⟨E.symm v.val, by
        change A (E (E.symm v.val)) = 0
        rw [E.apply_symm_apply]
        exact v.property⟩
      left_inv := fun v => Subtype.ext (E.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (E.apply_symm_apply v.val)
      map_add' := fun v w => Subtype.ext (E.map_add v.val w.val)
      map_smul' := fun r v => Subtype.ext (E.map_smul r v.val) }
  let eK : LinearMap.ker A ≃ₗ[ℝ] K := eAB.symm.trans eKB
  refine ⟨hd, A, hA, K, hK, ⟨eK⟩, eK.finrank_eq.symm, ?_⟩
  constructor
  · intro hsing
    have hn : ¬ Function.Injective A := fun hi => hsing (equal_dimension_bijective L A hi)
    obtain ⟨v, hv, hv₀⟩ := nonzero_kernel_of_not_injective z t.val A hn
    let U := eK ⟨v, hv⟩
    have hu := hK₀ U.val U.property
    refine ⟨ht, U.val, hu.1, fun he => hv₀ ?_, hu.2⟩
    have hu₀ : U = 0 := Subtype.ext he
    exact congrArg Subtype.val (eK.injective (hu₀.trans (map_zero eK).symm))
  · rintro ⟨_, U, hU, hu₀, hut⟩ hbij
    let v := eK.symm ⟨U, hK₁ U hU hut⟩
    have hv : A v.val = 0 := v.property
    have hv₀ : v = 0 := Subtype.ext (hbij.1 (hv.trans (map_zero A).symm))
    apply hu₀
    exact congrArg Subtype.val ((eK.apply_symm_apply _).symm.trans ((congrArg eK hv₀).trans (map_zero eK)))

end Geo0702.Focal.FocalKernel
