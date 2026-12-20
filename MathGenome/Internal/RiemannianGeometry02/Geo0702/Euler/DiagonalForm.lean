import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalSliceMass
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTangentCutoff
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalTangentOrientation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.Pfaffian
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCurvature
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormSupport
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.AngularPeriod
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalSliceMass
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalTangentCutoff
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DiagonalTubeTransfer
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.DiagonalForm

open Set Bundle TopologicalSpace
open SmoothManifolds.BundleMetricData
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.OrientationData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.ExponentialData P202.ConvexNormalData
open Geo0702.FrameData (BundleOrientation)
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
  Specs.Geo0702.Euler.PfaffianAlgebra Specs.Geo0702.Euler.AngularForm
open Specs.Geo0702.Euler.AngularPeriod Specs.Geo0702.Euler.DiagonalForm

universe u

private theorem leviCivita_metric {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) :
    _root_.Geo0702.BundleData.IsMetricCompatible (leviCivitaConnectionValue g) g.form := by
  have h : IsLeviCivita g (leviCivitaConnectionValue g) :=
    Classical.choose_spec (Geo0701.C0103.exists_unique g).exists
  exact h.2

universe v

set_option maxHeartbeats 900000 in
private theorem angular_data
    (period : angularPeriodType.{u,v})
    {n m : ℕ} {a : SmoothManifolds.ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (b : BundleOrientation B)
    (C : Connection B) (hC : _root_.Geo0702.BundleData.IsMetricCompatible C g.form) :
    ∃ e : smoothFormValue S (2*m), IsEulerForm hm g b C hC e ∧
      ∃ (h0 : IsOpen (nonzeroSet (2*m) E))
        (hp : IsSmoothMap (angularDomain B h0) S (projection (r := 2*m) (E := E)))
        (ψ : smoothFormValue (angularDomain B h0) (2*m-1)),
        let T₀ := angularDomain B h0
        let p := projection (r := 2*m) (E := E)
        cast (congrArg (smoothFormValue T₀)
            (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos Nat.zero_lt_two hm))))
          ((exteriorDerivativeValue T₀ (2*m-1)).toFun ψ) =
            -((pullbackValue (S := T₀) (T := S) p hp (2*m)).toFun e) ∧
        (∀ x : M, baseRestriction (B := B) x e ∧
          (∃ q, IsPositiveOrthonormalBasis g b x q) ∧
          ∀ q, IsPositiveOrthonormalBasis g b x q →
            spherePeriod (hU := h0) hm g x q ψ ∧ affineSimplexPeriod (hU := h0) hm x q e ψ) := by
  unfold angularPeriodType at period
  have h := @period n m a M _ S ι E _ _ _ B hm g b C hC
  obtain ⟨h0, h⟩ := h
  obtain ⟨hp, h⟩ := h
  obtain ⟨g', o', s, D₁, hD, hD₁, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, ⟨e, ψ, he, _, hψ, _, _, hf⟩⟩ := h
  exact ⟨e, he, h0, hp, ψ, hψ, hf⟩

private theorem cutoff_support {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (r : ℝ)
    (θ : smoothFormValue (tangentBundle S).totalManifold n)
    (hzero : ∀ w, r ≤ radius g w → θ.val w = 0) :
    sectionSupport θ.val ⊆ {w | radius g w ≤ r} := by
  let f : TotalSpace (Euclidean n) (TangentSpace S) → Phase S := fun w => ⟨w.1, w.2⟩
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    (fun w => ((tangentRealization S).smooth_to_original w).1)
  have hRadius : Continuous (radius g) :=
    (P202.Geometry.ConvexNormalNeighborhoods.phaseNorm_continuous g).comp hf
  change closure {w | θ.val w ≠ 0} ⊆ _
  apply (isClosed_le hRadius continuous_const).closure_subset_iff.mpr
  intro w hw
  exact le_of_lt (lt_of_not_ge fun h => hw (hzero w h))

private theorem cutoff_radii (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ s r₁ : ℝ, 0 < r₀ ∧ r₀ < s ∧ s < r₁ ∧
      r₁ < ε / (4 * (2 * (m : ℝ) + 1)) ∧ r₁ < ε := by
  let width := ε / (4 * (2 * (m : ℝ) + 1))
  have hwidth : 0 < width := div_pos hε (by positivity)
  have hwidth_le : width ≤ ε := div_le_self hε.le (by
    have hm_nonneg : (0 : ℝ) ≤ m := by positivity
    linarith only [hm_nonneg])
  have hr₁width : 3 * width / 4 < width := by linarith only [hwidth]
  refine ⟨width / 4, width / 2, 3 * width / 4, div_pos hwidth (by norm_num), ?_, ?_,
    hr₁width, hr₁width.trans_le hwidth_le⟩
  · linarith only [hwidth]
  · linarith only [hwidth]

set_option maxHeartbeats 1600000 in
/-- Assemble the cutoff and its transfer using the same Euler form and angular
form throughout, with the normalized integral on the oriented second slice. -/
theorem diagonalForm_conditional
    (angularPeriod : angularPeriodType.{u,u})
    (tangentCutoff : Specs.Geo0702.Euler.DiagonalTangentCutoff.tangentCutoffType.{u})
    (tubeTransfer : Specs.Geo0702.Euler.DiagonalTubeTransfer.diagonalTubeTransferType.{u})
    (sliceMass : Specs.Geo0702.Euler.DiagonalSliceMass.diagonalSliceMassType.{u}) :
    diagonalFormType.{u} := by
  intro m M topology S hm g o hM C B
  have hn : 0 < 2*m := Nat.mul_pos Nat.zero_lt_two hm
  have orientationExists : Specs.Geo0702.Euler.DiagonalTangentOrientation.tangentOrientationType.{u} :=
    @Geo0702.Euler.DiagonalTangentOrientation.tangentOrientation.{u}
  unfold Specs.Geo0702.Euler.DiagonalTangentOrientation.tangentOrientationType at orientationExists
  have horientation := @orientationExists (2*m) M topology S hn o
  obtain ⟨b, hb⟩ := horientation
  have hC := @leviCivita_metric (2*m) M topology S g
  have hangular := @angular_data.{u,u} angularPeriod (2*m) m .euclidean M topology S
    (TangentIndex S) (TangentSpace S) _ _ _ B hm g b C hC
  obtain ⟨e, he, h₀, hp, Ψ, hΨ, hfibre⟩ := hangular
  refine ⟨b, hC, e, hb, he, h₀, hp, Ψ, hΨ, ?_, ?_⟩
  · intro x
    obtain ⟨_, hbasis, hq⟩ := hfibre x
    exact ⟨hbasis, fun q hqpos => (hq q hqpos).1⟩
  unfold Specs.Geo0702.Euler.DiagonalTubeTransfer.diagonalTubeTransferType at tubeTransfer
  have htubeExists := @tubeTransfer m M topology S hm g hM
  obtain ⟨ε, h, P, htube, htransfer⟩ := htubeExists
  unfold Specs.Geo0702.Euler.DiagonalTubeTransfer.IsDiagonalTube at htube
  -- The slice premise places the cutoff ball inside a simplex in the tube.
  obtain ⟨r₀, s, r₁, hr₀, hr₀s, hsr₁, hr₁bound, hr₁ε⟩ := cutoff_radii m htube.1
  have hr₀r₁ := hr₀s.trans hsr₁
  unfold Specs.Geo0702.Euler.DiagonalTangentCutoff.tangentCutoffType at tangentCutoff
  have hcutoff := @tangentCutoff m M topology S hm g e h₀ hp Ψ hΨ r₀ s r₁ hr₀ hr₀s hsr₁
  obtain ⟨χ, ρ, θ, hχ, hχrange, hχone, hχs, hρ, hnear, hzero, hmodel, hclosed⟩ := hcutoff
  have hχzero (r : ℝ) (hr : r₁ ≤ r) : χ r = 0 := hχs r (hsr₁.le.trans hr)
  have hsupport := @cutoff_support (2*m) M topology S g r₁ θ hzero
  obtain ⟨U, hU⟩ := htransfer r₀ r₁ hr₀ hr₀r₁ hr₁ε θ e hsupport hclosed hnear
  unfold Specs.Geo0702.Euler.DiagonalSliceMass.diagonalSliceMassType at sliceMass
  have hmass := @sliceMass m M topology S hm g o hM b hb e h₀ hp Ψ hΨ hfibre
    ε r₀ r₁ h P χ ρ θ U hr₀ hr₀r₁ hr₁bound hχone hχzero hρ hnear hzero hmodel hU
  unfold Specs.Geo0702.Euler.DiagonalTubeTransfer.IsDiagonalTubeTransfer at hU
  obtain ⟨_, hUsupport, hUclosed, hpullback, hdiag, _⟩ := hU
  obtain ⟨_, hsource, hexp, hmap, _, _, hP, _, _⟩ := htube
  exact ⟨ε, r₀, r₁, h, P, χ, ρ, θ, U, hr₀, hr₀r₁, hr₁ε, hsource, hexp, hmap, hP,
    hχ, hχrange, hχone, hχzero, hρ, hnear, hzero, hmodel, hclosed, hUsupport, hUclosed,
    hpullback, hdiag, hmass⟩

/-- For a positive surface frame the connection form for the first vector
is the lower-left matrix entry, so the upper-right curvature is its
negative exterior derivative. -/
private theorem surface_connection_entry {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold 2 .euclidean M}
    (g : RiemannianMetric S) (o : BundleOrientation (tangentBundle S))
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    {W : Set M} {hW : IsOpen W} (e : LocalFrame (tangentBundle S) W hW)
    (he : isPositiveOrthonormalValue g o e) :
    let A := connectionMatrixValue C e
    curvatureMatrixValue A 0 1 =
      -((exteriorDerivativeValue (frameDomainValue S W hW).manifold 1).toFun (A 1 0)) :=
  _root_.Geo0702.Euler.Pfaffian.curvatureMatrix_rankTwo _
    (_root_.Geo0702.Euler.Pfaffian.connectionMatrix_skew g o C hC.2 e he)

open P202.CurvatureData
open SmoothManifolds.ExteriorData (evaluate)

private theorem volume_on_positive_frame {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (o : Orientation S)
    (x : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S x))
    (hpos : IsPositive (o.val x) (exteriorPower.ιMulti ℝ n e))
    (hon : ∀ i j, pairing g x (e i) (e j) = if i = j then 1 else 0) :
    evaluate (TangentSpace S x) n ((P202.VolumeData.volumeForm g o).field x) e = 1 := by
  rw [SmoothManifolds.FormPullbackResults.evaluate_eq_pairing]
  change SmoothManifolds.OrientationData.pairing x ((P202.VolumeData.volumeForm g o).field x)
    (exteriorPower.ιMulti ℝ n e) = 1
  rw [SmoothManifolds.MetricVolumeResults.metricVolume_evaluate_positive
    (P202.VolumeData.libraryMetric g) o _ (P202.Geometry.RiemannianVolume.volumeForm_normalization g o)
    x _ hpos]
  unfold SmoothManifolds.MetricVolumeData.determinantNorm
    SmoothManifolds.MetricVolumeData.determinantMetric
  simp only [LinearMap.BilinForm.exteriorPower, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
  change Real.sqrt (Matrix.of fun i j : Fin n =>
    SmoothManifolds.MetricVolumeData.metricForm (P202.VolumeData.libraryMetric g) x (e j) (e i)).det = 1
  have hg : (Matrix.of fun i j : Fin n =>
      SmoothManifolds.MetricVolumeData.metricForm (P202.VolumeData.libraryMetric g) x (e j) (e i)) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_apply]
    change pairing g x (e j) (e i) = (if i = j then 1 else 0)
    exact (hon j i).trans (if_congr (eq_comm) rfl rfl)
  rw [hg, Matrix.det_one, Real.sqrt_one]

set_option maxHeartbeats 850000 in
/-- The curvature evaluation convention implies the full surface form identity
by testing on the positive orthonormal frame of the same metric. -/
private theorem surface_from_curvature
    (hcurvature : curvatureConventionType.{u}) : surfaceCurvatureType.{u} := by
  intro M _ S g o b₀ ho C hC R hR V hV b hb O x hi X L
  let U : Opens M := ⟨V, hV⟩
  have hOpen : O.manifold.smoothStructure.val =
      maximalExtension ⊤ (openSubsetAtlas S.smoothStructure.val U U.isOpen) := O.induced
  obtain ⟨E, hE⟩ := _root_.Geo06.FormSupport.open_tangent
    (U := U) O.smooth_inclusion hOpen
  let e := b.basis x
  let f := e.map (E x).symm
  have hLf (i : Fin 2) : L (f i) = e i := by
    exact (congrArg (fun D : TangentSpace O.manifold x →ₗ[ℝ] TangentSpace S x.val =>
      D.toFun (f i)) (hE x).symm).trans ((E x).apply_symm_apply (e i))
  let K := sectionalCurvature g R x.val (e 0) (e 1) hi
  have hon : ∀ i j, pairing g x.val (e i) (e j) = if i = j then 1 else 0 := (hb x).1
  have hdiag₀ : pairing g x.val (e 0) (e 0) = 1 := by simpa using hon 0 0
  have hdiag₁ : pairing g x.val (e 1) (e 1) = 1 := by simpa using hon 1 1
  have hoff : pairing g x.val (e 0) (e 1) = 0 := by simpa using hon 0 1
  have hK : K = pairing g x.val (R.val x.val (e 0) (e 1) (e 1)) (e 0) := by
    change _ / (pairing g x.val (e 0) (e 0) * pairing g x.val (e 1) (e 1) -
      pairing g x.val (e 0) (e 1)^2) = _
    simp [hdiag₀, hdiag₁, hoff, curvatureForm]
  let A := evaluate (TangentSpace O.manifold x) 2
    ((curvatureMatrixValue (connectionMatrixValue C b) 0 1).val x)
  let B := AlternatingMap.compLinearMap
    (evaluate (TangentSpace S x.val) 2 ((P202.VolumeData.volumeForm g o).field x.val)) L
  have hA : A f = K := by
    have h := hcurvature g b₀ C hC R hR V hV b hb x f 0 1
    change A f = pairing g x.val (R.val x.val (L (f 0)) (L (f 1)) (e 1)) (e 0) at h
    rw [h, hLf, hLf, hK]
  have hB : B f = 1 := by
    change evaluate (TangentSpace S x.val) 2 ((P202.VolumeData.volumeForm g o).field x.val)
      (fun i => L (f i)) = 1
    have hLe : (fun i => L (f i)) = ⇑e := funext hLf
    rw [hLe]
    exact volume_on_positive_frame g o x.val e ((ho x.val e).mp (hb x).2) hon
  have hAB : A = K • B := by
    classical
    have htest : A f = (K • B) f := by
      change A f = K * B f
      rw [hA, hB, mul_one]
    let B' : AlternatingMap ℝ (TangentSpace O.manifold x) ℝ (Fin 2) := K • B
    let Z : AlternatingMap ℝ (TangentSpace O.manifold x) ℝ (Fin 2) := A - B'
    have hz : Z f = 0 := sub_eq_zero.mpr htest
    have hcriterion : Z f = 0 ↔ Z = 0 :=
      @AlternatingMap.map_basis_eq_zero_iff ℝ _ (TangentSpace O.manifold x) _ _ (Fin 2) _ f Z
    have hzero : Z = 0 := hcriterion.mp hz
    exact sub_eq_zero.mp hzero
  exact congrArg (fun F : AlternatingMap ℝ (TangentSpace O.manifold x) ℝ (Fin 2) => F X) hAB

section CurvatureComparison

open Filter SmoothManifolds.CovectorData SmoothManifolds.ExteriorData
open P202.TorsionMetricData (bracket)
open scoped Topology
open private formField formField_bracket wedge_evaluate_fiber from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameCurvature

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem scalarDerivative_of_germ (f F : M → ℝ) (p : M)
    (hF : SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val F)
    (h : F =ᶠ[𝓝 p] f) (v : TangentSpace S p) :
    scalarDerivative S f p v = v.val (functionGerm S F hF p) := by
  classical
  have hsm : SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val F p :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hF p)
  have hf := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hsm.congr h)
  have hg : scalarGerm S f p = functionGerm S F hF p := by
    unfold scalarGerm
    rw [dite_eq_left hf]
    apply Subtype.ext
    exact Filter.Germ.coe_eq.mpr h.symm
  exact congrArg v.val hg

set_option maxHeartbeats 650000 in
/-- The invariant formula for the derivative evaluated on two smooth fields.
Only the germs of the two scalar coefficient functions enter the result. -/
private theorem one_form_derivative (α : smoothFormValue S 1) (X Y : Field S)
    (p : M) (aX aY : M → ℝ)
    (hx : (fun q => evaluate (TangentSpace S q) 1 (α.val q) (fun _ => X.val q))
      =ᶠ[𝓝 p] aX)
    (hy : (fun q => evaluate (TangentSpace S q) 1 (α.val q) (fun _ => Y.val q))
      =ᶠ[𝓝 p] aY) :
    evaluate (TangentSpace S p) 2 (((exteriorDerivativeValue S 1).toFun α).val p)
      ![X.val p, Y.val p] =
      scalarDerivative S aY p (X.val p) - scalarDerivative S aX p (Y.val p) -
        evaluate (TangentSpace S p) 1 (α.val p) (fun _ => (bracket X Y).val p) := by
  let K := cotangentValue S
  let D := (canonicalCalculusValue S).val
  have hα := (D.mem_forms 1 α.val).mp α.property
  let hb := SmoothManifolds.LieBrackets.bracket_exists S K.tangent
  let B := hb.choose
  let Z : Fin 2 → SmoothManifolds.VectorFieldData.SmoothField K.tangent :=
    ![formField K X, formField K Y]
  obtain ⟨f, hf, hfval, hd⟩ := SmoothManifolds.InvariantExteriorFormulaResults.invariant_positive
    K 0 (formBundleValue S 1) α.val (D.D 1 α.val) hα
    (D.coordinates 1 α.val hα) B hb.choose_spec.1 Z
  have hf0 : f 0 =ᶠ[𝓝 p] aY := by
    refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun q => ?_)) hy
    rw [hfval]
    congr 1
    funext l
    fin_cases l
    rfl
  have hf1 : f 1 =ᶠ[𝓝 p] aX := by
    refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun q => ?_)) hx
    rw [hfval]
    congr 1
    funext l
    fin_cases l
    rfl
  have hZ : (fun i : Fin 2 => (Z i).val p) = ![X.val p, Y.val p] := by
    funext i
    fin_cases i <;> rfl
  change evaluate (TangentSpace S p) 2 (D.D 1 α.val p) _ = _
  rw [← hZ, hd p, Fin.sum_univ_two, Fin.sum_univ_one]
  have hI : Finset.Ici (0 : Fin 1) = Finset.univ := by ext i; simp
  rw [hI, Fin.sum_univ_one]
  have hbr : (B (Z ((0 : Fin 1).castSucc)) (Z ((0 : Fin 1).succ))).val p =
      (bracket X Y).val p := formField_bracket K B hb.choose_spec.1 X Y p
  rw [hbr]
  have hv : Matrix.vecCons ((bracket X Y).val p)
      ((0 : Fin 1).removeNth ((0 : Fin 1).castSucc.removeNth fun l => (Z l).val p)) =
      (fun _ : Fin 1 => (bracket X Y).val p) := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  change (-1 : ℝ)^0 * (X.val p).val (functionGerm S (f 0) (hf 0) p) +
      (-1 : ℝ)^1 * (Y.val p).val (functionGerm S (f 1) (hf 1) p) +
      (-1 : ℝ)^1 * evaluate (TangentSpace S p) 1 (α.val p)
        (fun _ => (bracket X Y).val p) = _
  rw [← scalarDerivative_of_germ aY (f 0) p (hf 0) hf0,
    ← scalarDerivative_of_germ aX (f 1) p (hf 1) hf1]
  ring

open SmoothManifolds.FrameData (totalize totalize_of_mem)
open private connectionCotangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.Pfaffian
open private coefficient_eq_pairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.Pfaffian

private theorem evaluate_pullback {m k : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold m .euclidean N} (f : N → M) (hf : IsSmoothMap T S f)
    (α : smoothFormValue S k) (x : N) (v : Fin k → TangentSpace T x) :
    evaluate (TangentSpace T x) k (((pullbackValue f hf k).toFun α).val x) v =
      evaluate (TangentSpace S (f x)) k (α.val (f x))
        (fun i => SmoothManifolds.differential T S f hf x (v i)) := by
  exact SmoothManifolds.FormPullbackResults.evaluate_fiberPullback k _ _ _

private theorem derivative_germ {k : ℕ} (α β : smoothFormValue S k) (x : M)
    (h : ∀ᶠ y in 𝓝 x, α.val y = β.val y) :
    ((exteriorDerivativeValue S k).toFun α).val x =
      ((exteriorDerivativeValue S k).toFun β).val x := by
  let K := (canonicalCalculusValue S).val
  have hreg (ω : smoothFormValue S k) :=
    SmoothManifolds.ExteriorDerivativeResults.smooth_regular
      (cotangentValue S) k (formBundleValue S k) ω.val 1
        ((K.mem_forms k ω.val).mp ω.property)
  exact _root_.Geo06.ExteriorDerivative.locality (cotangentValue S) k α.val β.val
    (hreg α) (hreg β) x h

private theorem connection_entry_evaluation (C : Connection (tangentBundle S))
    {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
    (x : U) (i j : Fin n) (v : TangentSpace (frameDomainValue S U hU).manifold x) :
    let O := frameDomainValue S U hU
    evaluate (TangentSpace O.manifold x) 1 ((connectionMatrixValue C b i j).val x)
      (fun _ => v) =
      connectionForm C b x i j (SmoothManifolds.differential O.manifold S
        Subtype.val O.smooth_inclusion x v) := by
  simp only [connectionMatrixValue, Matrix.of_apply,
    SmoothManifolds.CartanResults.evaluate_degree_one, LinearEquiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 1700000 in
private theorem connection_entry_derivative (C : Connection (tangentBundle S))
    {U : Set M} {hU : IsOpen U} (b : LocalFrame (tangentBundle S) U hU)
    (x : U) (i j : Fin n) (X Y : Field S)
    (v w : TangentSpace (frameDomainValue S U hU).manifold x)
    (hv : SmoothManifolds.differential (frameDomainValue S U hU).manifold S
      Subtype.val (frameDomainValue S U hU).smooth_inclusion x v = X.val x.val)
    (hw : SmoothManifolds.differential (frameDomainValue S U hU).manifold S
      Subtype.val (frameDomainValue S U hU).smooth_inclusion x w = Y.val x.val) :
    let O := frameDomainValue S U hU
    evaluate (TangentSpace O.manifold x) 2
      (((exteriorDerivativeValue O.manifold 1).toFun (connectionMatrixValue C b i j)).val x)
      ![v,w] =
      scalarDerivative S (totalize fun q : U => connectionForm C b q i j (Y.val q.val))
        x.val (X.val x.val) -
      scalarDerivative S (totalize fun q : U => connectionForm C b q i j (X.val q.val))
        x.val (Y.val x.val) -
      connectionForm C b x i j ((bracket X Y).val x.val) := by
  let O := frameDomainValue S U hU
  let T := O.manifold
  let L := SmoothManifolds.differential T S Subtype.val O.smooth_inclusion
  let A := fun q : U => connectionForm C b q i j
  let Aext := SmoothManifolds.SectionExtension.totalSection
    (E := fun y => CotangentFiber S y) (V := U) A
  obtain ⟨s, hs⟩ := P202.Geometry.ConnectionForms.exists_section_representative
    (cotangentBundle S) U hU Aext
    (P202.Geometry.ConnectionForms.connectionForm_smooth (tangentBundle S) C hU b i j)
    x.val x.property
  have hid : IsSmoothMap S S id := SmoothManifolds.manifoldContDiff_id _
    _ S.smoothStructure.property.1
  have hbase : IsOneForm (cotangentValue S) s.val := by
    have h := SmoothManifolds.Covectors.pullback_smooth S S (connectionCotangent S)
      (cotangentValue S) id hid (fun _ => LinearMap.id)
      (SmoothManifolds.differential_id S) s.val s.property
    exact h
  let α : smoothFormValue S 1 := ⟨fun q => (exteriorPower.oneEquiv ℝ _).symm (s.val q),
    ((canonicalCalculusValue S).val.mem_forms _ _).mpr
      (SmoothManifolds.ExteriorDerivativeResults.oneForm_isForm
        (cotangentValue S) (formBundleValue S 1) s.val hbase)⟩
  let β := (pullbackValue (S := T) (T := S) Subtype.val O.smooth_inclusion 1).toFun α
  have hsU : ∀ᶠ q : U in 𝓝 x, s.val q.val = A q := by
    filter_upwards [Filter.Tendsto.eventually continuous_subtype_val.continuousAt hs] with q hq
    exact hq.trans (SmoothManifolds.SectionExtension.totalSection_of_mem
      (E := fun y => CotangentFiber S y) (V := U) A q.val q.property)
  have hαeval (q : M) (z : TangentSpace S q) :
      evaluate (TangentSpace S q) 1 (α.val q) (fun _ => z) = s.val q z := by
    simp [α, SmoothManifolds.CartanResults.evaluate_degree_one]
  have hβ : ∀ᶠ y in 𝓝 x, (connectionMatrixValue C b i j).val y = β.val y := by
    filter_upwards [hsU] with q hq
    apply (exteriorPower.oneEquiv ℝ (CotangentFiber T q)).injective
    ext z
    have he {ω : Fiber (TangentSpace T q) 1} :
        evaluate (TangentSpace T q) 1 ω (fun _ => z) =
          (exteriorPower.oneEquiv ℝ (CotangentFiber T q)) ω z :=
      SmoothManifolds.CartanResults.evaluate_degree_one ω (fun _ => z)
    refine he.symm.trans (Eq.trans ?_ he)
    exact (connection_entry_evaluation C b q i j z).trans
      ((evaluate_pullback Subtype.val O.smooth_inclusion α q (fun _ => z)).trans
        ((hαeval q.val (L q z)).trans (congrArg (fun a : CotangentFiber S q.val => a (L q z)) hq))).symm
  have hd := derivative_germ (connectionMatrixValue C b i j) β x hβ
  have hcomm : (pullbackValue (S := T) (T := S) Subtype.val O.smooth_inclusion 2).toFun
      ((exteriorDerivativeValue S 1).toFun α) = (exteriorDerivativeValue T 1).toFun β :=
    (_root_.Geo06.DeRhamComplex.pullback (canonicalCalculusValue T) (canonicalCalculusValue S)
      Subtype.val O.smooth_inclusion).comm 1 α
  change evaluate (TangentSpace T x) 2
    (((exteriorDerivativeValue T 1).toFun (connectionMatrixValue C b i j)).val x) ![v,w] = _
  rw [hd, ← hcomm, evaluate_pullback]
  have hvec : (fun z => L x (![v,w] z)) = ![X.val x.val,Y.val x.val] := by
    funext z
    fin_cases z
    · exact hv
    · exact hw
  rw [hvec]
  have heval (Z : Field S) :
      (fun q => evaluate (TangentSpace S q) 1 (α.val q) (fun _ => Z.val q))
      =ᶠ[𝓝 x.val] totalize (fun q : U => A q (Z.val q.val)) := by
    filter_upwards [hs, hU.mem_nhds x.property] with q hq hmem
    rw [hαeval, hq]
    dsimp only [Aext]
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem
      (E := fun y => CotangentFiber S y) (V := U) A q hmem,
      totalize_of_mem _ _ hmem]
  rw [one_form_derivative α X Y x.val _ _ (heval X) (heval Y), hαeval, hsU.self_of_nhds]

set_option maxHeartbeats 1700000 in
theorem curvatureConvention_conditional : curvatureConventionType.{u} := by
  intro n M _ S g o C _ R hR U hU b hb O x z i j L
  let T := O.manifold
  let v := z 0
  let w := z 1
  obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) x.val (L v)
  obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle S) x.val (L w)
  obtain ⟨R', hR', _⟩ := Geo0702.BundleCurvature.tensor_exists_unique C
  have hval := (Geo0702.BundleCurvature.tangent_represents C R' R hR').mp hR
  have hframe := Geo0702.BundleCurvature.frame_formula C R' hR' b X Y x i j
  rw [← hval] at hframe
  rw [coefficient_eq_pairing g b x (hb x).1] at hframe
  have hz : ![v,w] = z := by
    funext l
    fin_cases l <;> rfl
  let F : smoothFormValue T 2 →ₗ[ℝ] ℝ := {
    toFun α := evaluate (TangentSpace T x) 2 (α.val x) ![v,w]
    map_add' α β := by
      change evaluate (TangentSpace T x) 2 (α.val x + β.val x) _ = _
      rw [map_add]
      rfl
    map_smul' r α := by
      change evaluate (TangentSpace T x) 2 (r • α.val x) _ = _
      rw [map_smul]
      rfl }
  let A := connectionMatrixValue C b
  change evaluate (TangentSpace T x) 2 ((curvatureMatrixValue A i j).val x) z = _
  rw [← hz]
  change F ((exteriorDerivativeValue T 1).toFun (A i j) +
    ∑ l, wedgeValue (A i l) (A l j)) = _
  rw [map_add, map_sum]
  have hd := connection_entry_derivative C b x i j X Y v w hX.symm hY.symm
  change F ((exteriorDerivativeValue T 1).toFun (A i j)) = _ at hd
  rw [hd]
  have hentry (a d : Fin n) (y : TangentSpace T x) :
      evaluate (TangentSpace T x) 1 ((A a d).val x) (fun _ => y) =
        connectionForm C b x a d (L y) := connection_entry_evaluation C b x a d y
  have hwedge (l : Fin n) : F (wedgeValue (A i l) (A l j)) =
      connectionForm C b x i l (X.val x.val) * connectionForm C b x l j (Y.val x.val) -
      connectionForm C b x i l (Y.val x.val) * connectionForm C b x l j (X.val x.val) := by
    change evaluate (TangentSpace T x) 2
      (exteriorPower.wedge ℝ (CotangentFiber T x) 1 1 ((A i l).val x) ((A l j).val x))
      ![v,w] = _
    rw [wedge_evaluate_fiber]
    rw [hentry i l v, hentry l j w, hentry i l w, hentry l j v, ← hX, ← hY]
  simp only [hwedge]
  change _ = pairing g x.val (R.val x.val (L v) (L w) (b.basis x j)) (b.basis x i)
  rw [← hX, ← hY]
  exact hframe.symm

theorem surfaceCurvature_conditional : surfaceCurvatureType.{u} :=
  surface_from_curvature curvatureConvention_conditional

end CurvatureComparison


end Geo0702.Euler.DiagonalForm

universe v8_closure_93f92adbfea068ec_u0
theorem _root_.«Geo0702».«Euler».«DiagonalForm».«curvatureConvention» : _root_.«Specs».«Geo0702».«Euler».«DiagonalForm».«curvatureConventionType».{v8_closure_93f92adbfea068ec_u0} :=
  @_root_.«Geo0702».«Euler».«DiagonalForm».«curvatureConvention_conditional».{v8_closure_93f92adbfea068ec_u0}
theorem _root_.«Geo0702».«Euler».«DiagonalForm».«diagonalForm» : _root_.«Specs».«Geo0702».«Euler».«DiagonalForm».«diagonalFormType».{v8_closure_93f92adbfea068ec_u0} :=
  @_root_.«Geo0702».«Euler».«DiagonalForm».«diagonalForm_conditional».{v8_closure_93f92adbfea068ec_u0} (@_root_.«Geo0702».«Euler».«AngularPeriod».«angularPeriod».{v8_closure_93f92adbfea068ec_u0, v8_closure_93f92adbfea068ec_u0}) (@_root_.«Geo0702».«Euler».«DiagonalTangentCutoff».«tangentCutoff».{v8_closure_93f92adbfea068ec_u0}) (@_root_.«Geo0702».«Euler».«DiagonalTubeTransfer».«diagonalTubeTransfer».{v8_closure_93f92adbfea068ec_u0}) (@_root_.«Geo0702».«Euler».«DiagonalSliceMass».«diagonalSliceMass».{v8_closure_93f92adbfea068ec_u0})
theorem _root_.«Geo0702».«Euler».«DiagonalForm».«surfaceCurvature» : _root_.«Specs».«Geo0702».«Euler».«DiagonalForm».«surfaceCurvatureType».{v8_closure_93f92adbfea068ec_u0} :=
  @_root_.«Geo0702».«Euler».«DiagonalForm».«surfaceCurvature_conditional».{v8_closure_93f92adbfea068ec_u0}
