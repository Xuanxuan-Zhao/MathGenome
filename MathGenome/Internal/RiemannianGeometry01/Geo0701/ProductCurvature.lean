import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductCurvature
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.FlatLocalEuclidean
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicIVP
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SecondVariation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.ProductCurvature

open Set Filter
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.TangentBundleData
open SmoothManifolds.AtlasData SmoothManifolds.ProductData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
open P202.Geometry.LeviCivita (fieldPairing)
open P202.GeodesicData P202.CurveConnectionData P202.TorsionMetricData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData P202.RicciData
open Geo0701Specs.RealProduct Geo0701Specs.ProductCurvature

universe u

variable {m : ℕ} {N : Type u} [TopologicalSpace N]
  {S : SmoothManifold m .euclidean N} {g : RiemannianMetric S}
  {P : SmoothManifold (1 + m) .euclidean (ℝ × N)} {h : RiemannianMetric P}

private theorem productChart_mem
    (L : SmoothManifold 1 .euclidean ℝ)
    (A : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas A L.smoothStructure.val S.smoothStructure.val))
    (c : TangentIndex L) (d : TangentIndex S) :
    productChart A c.val d.val ∈ P.smoothStructure.val := by
  rw [hP]
  exact SmoothManifolds.subset_maximalExtension (SmoothManifolds.productAtlas_isContDiffAtlas A _ _ _
    L.smoothStructure.property.1 S.smoothStructure.property.1)
    ⟨c.val, c.property, d.val, d.property, rfl⟩

private theorem productChart_mem_base
    (L : SmoothManifold 1 .euclidean ℝ)
    (A : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (hP : P.smoothStructure.val = maximalExtension ⊤
      (productAtlas A L.smoothStructure.val S.smoothStructure.val))
    (c : TangentIndex L) (d : TangentIndex S) (p : ℝ × N)
    (hc : p.1 ∈ c.val.source) (hd : p.2 ∈ (tangentBundle S).baseSet d) :
    p ∈ (tangentBundle P).baseSet
      ⟨productChart A c.val d.val, productChart_mem L A hP c d⟩ := by
  rw [(tangentRealization P).baseSet]
  rw [(tangentRealization S).baseSet] at hd
  rw [(SmoothManifolds.productChart_source_apply A c.val d.val).1]
  exact ⟨hc, hd⟩

/-- The tangent coordinates of a product chart intertwine the actual
projection differential and the scalar time derivative with coordinate
projections. -/
private theorem tangentProjections_productChart
    (L : SmoothManifold 1 .euclidean ℝ)
    (A : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (c : TangentIndex L) (d : TangentIndex S) (e : TangentIndex P)
    (he : e.val = productChart A c.val d.val) (hc : ∀ t, (c.val t).val 0 = t)
    (hsnd : IsSmoothMap P S Prod.snd)
    (p : ℝ × N) (hp : p ∈ (tangentBundle P).baseSet e)
    (hd : p.2 ∈ (tangentBundle S).baseSet d) (v : TangentSpace P p) :
    let w := A.linearEquiv.symm ((tangentBundle P).fiberCoordinates e p hp v)
    (tangentProjections S P hsnd p v).1 = w.1 0 ∧
    (tangentBundle S).fiberCoordinates d p.2 hd
      (tangentProjections S P hsnd p v).2 = w.2 := by
  dsimp
  let F : Euclidean (1 + m) →L[ℝ] Euclidean m :=
    (ContinuousLinearMap.snd ℝ (Euclidean 1) (Euclidean m)).comp
      A.linearEquiv.symm.toContinuousLinearMap
  let G : Euclidean (1 + m) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Euclidean 1) (Euclidean m)).comp
        A.linearEquiv.symm.toContinuousLinearMap)
  have hcoord (q : ℝ × N) :
      A.linearEquiv.symm (e.val q).val = ((c.val q.1).val, (d.val q.2).val) := by
    rw [he, (SmoothManifolds.productChart_source_apply A c.val d.val).2,
      A.linearEquiv.symm_apply_apply]
  constructor
  · change scalarDerivative P Prod.fst p v = _
    rw [P202.Geometry.FlatLocalEuclidean.scalarDerivative_eq_fderiv e p hp Prod.fst G
      univ isOpen_univ (mem_univ _) G.contDiff.contDiffOn
        (Eventually.of_forall fun q => by
          change (A.linearEquiv.symm (e.val q).val).1 0 = q.1
          rw [hcoord]
          exact hc q.1) v, G.fderiv]
    rfl
  · have hp' : p ∈ e.val.source := (tangentRealization P).baseSet e ▸ hp
    have hd' : p.2 ∈ d.val.source := (tangentRealization S).baseSet d ▸ hd
    let BP := (tangentStructure P).fiberCoordinates
    let BS := (tangentStructure S).fiberCoordinates
    have hF := SmoothManifolds.differential_jacobian P S Prod.snd hsnd p
      (SmoothManifolds.differential P S Prod.snd hsnd p)
      (SmoothManifolds.differential_spec P S Prod.snd hsnd p)
      e.val d.val e.property d.property hp' hd'
      (BP.equiv e.val e.property p hp') (BS.equiv d.val d.property p.2 hd')
      (BP.isCoordinates e.val e.property p hp') (BS.isCoordinates d.val d.property p.2 hd')
      univ F isOpen_univ (mem_univ _) F.contDiff.contDiffOn
      (Eventually.of_forall fun q => by
        change (A.linearEquiv.symm (e.val q).val).2 = (d.val q.2).val
        rw [hcoord]) v
    change (tangentBundle S).fiberCoordinates d p.2 hd
      (SmoothManifolds.differential P S Prod.snd hsnd p v) = _
    simp only [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply,
      (tangentRealization S).coordinates d p.2 hd',
      (tangentRealization P).coordinates e p hp']
    rw [F.fderiv] at hF
    exact hF

section CoordinateMetric

open SmoothManifolds.FrameData SmoothManifolds.PartitionData
open scoped BigOperators

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {Q : SmoothManifold n .euclidean M}

private noncomputable def coordinateLift
    (c : TangentIndex Q) (p : M) : Euclidean n →ₗ[ℝ] TangentSpace Q p :=
  ∑ i : Fin n, ((LinearMap.proj i : Euclidean n →ₗ[ℝ] ℝ).smulRight
    (coordinateVector c i p))

private theorem coordinateLift_apply (c : TangentIndex Q) (p : M) (v : Euclidean n) :
    coordinateLift c p v = ∑ i, v i • coordinateVector c i p := by
  simp [coordinateLift]

private theorem coordinateLift_eq (c : TangentIndex Q)
    (p : (tangentBundle Q).baseSet c) (v : Euclidean n) :
    coordinateLift c p.val v =
      ((tangentBundle Q).fiberCoordinates c p.val p.property).symm v := by
  rw [coordinateLift_apply]
  simpa only [LinearEquiv.apply_symm_apply] using
    P202.Geometry.LeviCivita.coordinate_expansion c p.val p.property
      (((tangentBundle Q).fiberCoordinates c p.val p.property).symm v)

private noncomputable def coordinateMetric (g : RiemannianMetric Q)
    (c : TangentIndex Q) (v w : Euclidean n) (p : M) : ℝ :=
  pairing g p (coordinateLift c p v) (coordinateLift c p w)

private theorem coordinateFields (c : TangentIndex Q) (p : (tangentBundle Q).baseSet c) :
    ∃ e : Fin n → Field Q,
      (∀ i, ∀ᶠ q in 𝓝 p.val, (e i).val q = coordinateVector c i q) ∧
      ∀ a : Euclidean n,
        ∀ᶠ q in 𝓝 p.val, (∑ i, a i • e i : Field Q).val q = coordinateLift c q a := by
  let B := tangentBundle Q
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame B c
  have hU : IsOpen (B.baseSet c) := (tangentRealization Q).baseSet c ▸ c.val.open_source
  obtain ⟨e, he⟩ := P202.Geometry.ConnectionForms.local_frame_representative B b p
  have hec (i : Fin n) : ∀ᶠ q in 𝓝 p.val, (e i).val q = coordinateVector c i q := by
    filter_upwards [he i, hU.mem_nhds p.property] with q hq hq'
    rw [hq, SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq']
    exact P202.Geometry.LeviCivita.trivializationFrame_section c i ⟨q, hq'⟩
  refine ⟨e, hec, fun a => ?_⟩
  filter_upwards [Filter.eventually_all.mpr hec] with q hq
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    coordinateLift_apply, hq]

private theorem coordinateMetric_germ (g : RiemannianMetric Q) (c : TangentIndex Q)
    (p : (tangentBundle Q).baseSet c) (v w : Euclidean n) (X Y : Field Q)
    (hX : ∀ᶠ q in 𝓝 p.val, X.val q = coordinateLift c q v)
    (hY : ∀ᶠ q in 𝓝 p.val, Y.val q = coordinateLift c q w) :
    (fieldPairing g X Y).val =ᶠ[𝓝 p.val] coordinateMetric g c v w := by
  filter_upwards [hX, hY] with q hv hw
  change pairing g q (X.val q) (Y.val q) = _
  rw [hv, hw]
  rfl

private theorem coordinateMetric_smooth (g : RiemannianMetric Q) (c : TangentIndex Q)
    (p : (tangentBundle Q).baseSet c) (v w : Euclidean n) :
    VectorSmoothAt Q.smoothStructure.val (coordinateMetric g c v w) p.val := by
  obtain ⟨e, _, he⟩ := coordinateFields c p
  let X (a : Euclidean n) : Field Q := ∑ i, a i • e i
  have hg := (SmoothManifolds.mem_globalSmoothAlgebra_iff Q _).mp
    (fieldPairing g (X v) (X w)).property p.val
  exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    (SmoothManifolds.ScalarContDiffAt.congr hg
      (coordinateMetric_germ g c p v w (X v) (X w) (he v) (he w)))

private theorem coordinateFields_bracket (c : TangentIndex Q) (p : (tangentBundle Q).baseSet c)
    (e : Fin n → Field Q)
    (he : ∀ i, ∀ᶠ q in 𝓝 p.val, (e i).val q = coordinateVector c i q)
    (a b : Euclidean n) :
    (bracket (∑ i, a i • e i) (∑ j, b j • e j)).val p.val = 0 := by
  let br : Field Q →ₗ[ℝ] Field Q →ₗ[ℝ] Field Q :=
    LinearMap.mk₂ ℝ bracket P202.Geometry.LeviCivita.bracket_add_left
      P202.Geometry.LeviCivita.bracket_smul_left P202.Geometry.LeviCivita.bracket_add_right
      P202.Geometry.LeviCivita.bracket_smul_right
  have hz (i j : Fin n) : (bracket (e i) (e j)).val p.val = 0 :=
    P202.Geometry.LeviCivita.coordinate_bracket_zero c p.val p.property i j _ _ (he i) (he j)
  change (br (∑ i, a i • e i) (∑ j, b j • e j)).val p.val = 0
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
  change (∑ j : Fin n, b j • ∑ i : Fin n, a i • (bracket (e i) (e j)).val p.val) = 0
  simp only [hz, smul_zero, Finset.sum_const_zero]

private theorem coordinateFields_cov (D : Connection (tangentBundle Q))
    (c : TangentIndex Q) (p : (tangentBundle Q).baseSet c) (e : Fin n → Field Q)
    (he : ∀ i, ∀ᶠ q in 𝓝 p.val, (e i).val q = coordinateVector c i q)
    (v w : Euclidean n) :
    (tangentBundle Q).fiberCoordinates c p.val p.property
      ((D.cov (∑ i, v i • e i) (∑ j, w j • e j)).val p.val) = christoffelTerm D c p v w := by
  have hDcoord (i j k : Fin n) :
      (tangentBundle Q).fiberCoordinates c p.val p.property
        ((D.cov (e i) (e j)).val p.val) k = christoffel D c p k i j := by
    have H := (P202.Geometry.SecondVariation.christoffel_field_coefficient_germ
      D c p (e i) (e j) i j k (he i) (he j)).self_of_nhds
    simpa only [P202.Geometry.SecondVariation.tangentFieldCoefficient, totalize_of_mem _ p.val p.property]
      using H
  funext k
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    christoffelTerm, Finset.mul_sum, hDcoord]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem christoffelTerm_pairing (g : RiemannianMetric Q)
    (D : Connection (tangentBundle Q)) (hD : IsLeviCivita g D)
    (c : TangentIndex Q) (p : (tangentBundle Q).baseSet c) (v w z : Euclidean n) :
    2 * coordinateMetric g c (christoffelTerm D c p v w) z p.val =
      scalarDerivative Q (coordinateMetric g c w z) p.val (coordinateLift c p.val v) +
      scalarDerivative Q (coordinateMetric g c v z) p.val (coordinateLift c p.val w) -
      scalarDerivative Q (coordinateMetric g c v w) p.val (coordinateLift c p.val z) := by
  obtain ⟨e, he, hlocal⟩ := coordinateFields c p
  let X (a : Euclidean n) : Field Q := ∑ i, a i • e i
  have hx (a : Euclidean n) : (X a).val p.val = coordinateLift c p.val a :=
    (hlocal a).self_of_nhds
  have hbr (a b : Euclidean n) : (bracket (X a) (X b)).val p.val = 0 :=
    coordinateFields_bracket c p e he a b
  let E := (tangentBundle Q).fiberCoordinates c p.val p.property
  have hterm := coordinateFields_cov D c p e he v w
  have hcov : (D.cov (X v) (X w)).val p.val =
      coordinateLift c p.val (christoffelTerm D c p v w) := by
    rw [coordinateLift_eq c p]
    apply E.injective
    exact hterm.trans (E.apply_symm_apply _).symm
  have hf (a b : Euclidean n) :=
    coordinateMetric_germ g c p a b (X a) (X b) (hlocal a) (hlocal b)
  have hkos := P202.Geometry.LeviCivita.koszul_formula g D hD (X v) (X w) (X z) p.val
  change 2 * pairing g p.val ((D.cov (X v) (X w)).val p.val) ((X z).val p.val) =
      scalarDerivative Q (fieldPairing g (X w) (X z)).val p.val ((X v).val p.val) +
      scalarDerivative Q (fieldPairing g (X z) (X v)).val p.val ((X w).val p.val) -
      scalarDerivative Q (fieldPairing g (X v) (X w)).val p.val ((X z).val p.val) -
      pairing g p.val ((X v).val p.val) ((bracket (X w) (X z)).val p.val) +
      pairing g p.val ((X w).val p.val) ((bracket (X z) (X v)).val p.val) +
      pairing g p.val ((X z).val p.val) ((bracket (X v) (X w)).val p.val) at hkos
  rw [P202.Geometry.LeviCivita.fieldPairing_symm g (X z) (X v),
    P202.Geometry.LeviCivita.scalarDerivative_of_germ _ _ _ (hf w z),
    P202.Geometry.LeviCivita.scalarDerivative_of_germ _ _ _ (hf v z),
    P202.Geometry.LeviCivita.scalarDerivative_of_germ _ _ _ (hf v w),
    hbr w z, hbr z v, hbr v w, hcov, hx v, hx w, hx z] at hkos
  simpa only [coordinateMetric, pairing, map_zero, sub_zero, add_zero] using hkos

/-- Differentiation of a local scalar representative commutes with pullback
under the actual projection differential. Adding a constant makes no
contribution. -/
private theorem scalarDerivative_add_comp
    {j : ℕ} {K : Type u} [TopologicalSpace K] {U : SmoothManifold j .euclidean K}
    (f : M → K) (hf : IsSmoothMap Q U f) (p : M)
    (r : K → ℝ) (hr : ScalarContDiffAt ⊤ U.smoothStructure.val r (f p))
    (a : ℝ) (v : TangentSpace Q p) :
    scalarDerivative Q (fun q => a + r (f q)) p v =
      scalarDerivative U r (f p) (SmoothManifolds.differential Q U f hf p v) := by
  obtain ⟨F, hF, he⟩ := SmoothManifolds.exists_global_representative U (f p) r hr
  let F' : GlobalSmooth U := ⟨F, (SmoothManifolds.mem_globalSmoothAlgebra_iff U F).mpr hF⟩
  let G := SmoothManifolds.VectorFields.composeGlobal Q U f hf F'
  let A : GlobalSmooth Q := algebraMap ℝ _ a
  have hG : (A + G).val =ᶠ[𝓝 p] fun q => a + r (f q) := by
    filter_upwards [(hf p).1.eventually he] with q hq
    change a + F (f q) = a + r (f q)
    rw [hq]
  rw [← P202.Geometry.LeviCivita.scalarDerivative_of_germ _ _ _ hG,
    ← P202.Geometry.LeviCivita.scalarDerivative_of_germ _ F' _ he]
  rw [P202.Geometry.ConnectionForms.scalarDerivative_representative _ _ p EventuallyEq.rfl,
    P202.Geometry.ConnectionForms.scalarDerivative_representative _ _ (f p) EventuallyEq.rfl]
  have hadd : SmoothManifolds.globalToGerm Q p (A + G) =
      algebraMap ℝ _ a + SmoothManifolds.globalToGerm Q p G := by
    apply Subtype.ext
    rfl
  change v.val (SmoothManifolds.globalToGerm Q p (A + G)) =
    (SmoothManifolds.differential Q U f hf p v).val (SmoothManifolds.globalToGerm U (f p) F')
  obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle Q) p v
  have hconst : v.val (algebraMap ℝ _ a) = 0 := by
    have hak := congrArg (fun k : GlobalSmooth Q => k.val p) ((act Q X).map_algebraMap a)
    rw [P202.Geometry.ConnectionForms.act_apply, hX] at hak
    exact hak
  rw [hadd, map_add, hconst, zero_add]
  exact ((SmoothManifolds.differential_spec Q U f hf p) v
    (SmoothManifolds.globalToGerm U (f p) F') (SmoothManifolds.globalToGerm Q p G)
    F rfl rfl).symm

open P202.Geometry.FlatLocalEuclidean
  (euclideanChartDomain euclideanChartDomain_open euclideanChristoffel
    euclideanChristoffel_entry_contDiffOn euclideanChristoffel_entry_at scalarDerivative_eq_fderiv)
open P202.Geometry.SecondVariation
  (tangentFieldCoefficient tangentField_covariant_coordinates)

private noncomputable def ambientChristoffelTerm (D : Connection (tangentBundle Q))
    (c : TangentIndex Q) (w z : Euclidean n) (x : Euclidean n) : Euclidean n :=
  fun k => ∑ i : Fin n, ∑ j : Fin n, euclideanChristoffel D c i x k j * w i * z j

private theorem ambientChristoffelTerm_smooth (D : Connection (tangentBundle Q))
    (c : TangentIndex Q) (w z : Euclidean n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ambientChristoffelTerm D c w z) (euclideanChartDomain c) := by
  apply contDiffOn_pi.mpr
  intro k
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((euclideanChristoffel_entry_contDiffOn D c i k j).mul contDiffOn_const).mul contDiffOn_const

private theorem ambientChristoffelTerm_at (D : Connection (tangentBundle Q))
    (c : TangentIndex Q) (p : (tangentBundle Q).baseSet c) (w z : Euclidean n) :
    ambientChristoffelTerm D c w z (c.val p.val).val = christoffelTerm D c p w z := by
  funext k
  simp only [ambientChristoffelTerm, christoffelTerm, euclideanChristoffel_entry_at]

private theorem covariant_coordinates (D : Connection (tangentBundle Q))
    (c : TangentIndex Q) (p : (tangentBundle Q).baseSet c) (X Z : Field Q)
    (v : Euclidean n) (hv : X.val p.val = coordinateLift c p.val v) (k : Fin n) :
    let E := (tangentBundle Q).fiberCoordinates c p.val p.property
    E ((D.cov X Z).val p.val) k =
      scalarDerivative Q (tangentFieldCoefficient c Z k) p.val (X.val p.val) +
        christoffelTerm D c p v (E (Z.val p.val)) k := by
  dsimp only
  rw [tangentField_covariant_coordinates D c p X Z k]
  congr 1
  simp only [hv, coordinateLift_apply, map_sum, map_smul, smul_eq_mul,
    christoffelTerm, Finset.sum_mul, christoffel]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem curvature_coordinates (D : Connection (tangentBundle Q))
    (T : CurvatureTensor Q) (hT : RepresentsCurvature D T)
    (c : TangentIndex Q) (p : (tangentBundle Q).baseSet c) (v w z : Euclidean n) :
    (tangentBundle Q).fiberCoordinates c p.val p.property
        (T.val p.val (coordinateLift c p.val v) (coordinateLift c p.val w) (coordinateLift c p.val z)) =
      fderiv ℝ (ambientChristoffelTerm D c w z) (c.val p.val).val v -
      fderiv ℝ (ambientChristoffelTerm D c v z) (c.val p.val).val w +
      christoffelTerm D c p v (christoffelTerm D c p w z) -
      christoffelTerm D c p w (christoffelTerm D c p v z) := by
  obtain ⟨e, he, hlocal⟩ := coordinateFields c p
  let X (a : Euclidean n) : Field Q := ∑ i, a i • e i
  have hx (a : Euclidean n) : (X a).val p.val = coordinateLift c p.val a :=
    (hlocal a).self_of_nhds
  have hp : (c.val p.val).val ∈ euclideanChartDomain c :=
    c.val.map_source ((tangentRealization Q).baseSet c ▸ p.property)
  have hU : IsOpen ((tangentBundle Q).baseSet c) :=
    (tangentRealization Q).baseSet c ▸ c.val.open_source
  have hD (a b f : Euclidean n) (k : Fin n) :
      (tangentBundle Q).fiberCoordinates c p.val p.property
        ((D.cov (X a) (D.cov (X b) (X f))).val p.val) k =
        (fderiv ℝ (ambientChristoffelTerm D c b f) (c.val p.val).val a) k +
          christoffelTerm D c p a (christoffelTerm D c p b f) k := by
    rw [covariant_coordinates D c p _ _ a (hx a) k, coordinateFields_cov D c p e he b f]
    congr 1
    have hnear : (fun q => ambientChristoffelTerm D c b f (c.val q).val k) =ᶠ[𝓝 p.val]
        tangentFieldCoefficient c (D.cov (X b) (X f)) k := by
      filter_upwards [hU.mem_nhds p.property,
        Filter.eventually_all.mpr (fun i => (he i).eventually_nhds)] with q hq heq
      rw [ambientChristoffelTerm_at D c ⟨q, hq⟩, tangentFieldCoefficient,
        totalize_of_mem _ q hq]
      exact (congrFun (coordinateFields_cov D c ⟨q, hq⟩ e heq b f) k).symm
    have hsm := ambientChristoffelTerm_smooth D c b f
    have hdiff := (hsm.contDiffAt ((euclideanChartDomain_open c).mem_nhds hp)).differentiableAt
      (by simp)
    rw [scalarDerivative_eq_fderiv c p.val p.property _
      (fun x => ambientChristoffelTerm D c b f x k) (euclideanChartDomain c)
      (euclideanChartDomain_open c) hp (contDiffOn_pi.mp hsm k) hnear,
      hx a, coordinateLift_eq c p, LinearEquiv.apply_symm_apply, fderiv_apply hdiff]
    rfl
  have hb : (D.cov (bracket (X v) (X w)) (X z)).val p.val = 0 := by
    rw [← P202.Geometry.ConnectionForms.pointDerivative_global,
      coordinateFields_bracket c p e he v w, map_zero]
  funext k
  rw [← hx v, ← hx w, ← hx z, hT (X v) (X w) (X z)]
  simp only [P202.CurvatureData.curvature, Submodule.coe_add, Pi.add_apply, Submodule.coe_smul,
    Pi.smul_apply, map_add, map_smul, hb, smul_zero, add_zero, smul_eq_mul,
    hD v w z k, hD w v z k, Pi.sub_apply]
  ring

end CoordinateMetric

section ProductCoordinates

open SmoothManifolds.FrameData

variable
    (L : SmoothManifold 1 .euclidean ℝ)
    (A : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (c : TangentIndex L) (d : TangentIndex S) (e : TangentIndex P)
    (he : e.val = productChart A c.val d.val) (hc : ∀ t, (c.val t).val 0 = t)
    (hsnd : IsSmoothMap P S Prod.snd)

include he hc in
private theorem tangentProjections_coordinateLift
    (p : (tangentBundle P).baseSet e) (hd : p.val.2 ∈ (tangentBundle S).baseSet d)
    (v : Euclidean 1 × Euclidean m) :
    tangentProjections S P hsnd p.val (coordinateLift e p.val (A.linearEquiv v)) =
      (v.1 0, coordinateLift d p.val.2 v.2) := by
  have hw := tangentProjections_productChart L A c d e he hc hsnd p.val p.property hd
    (coordinateLift e p.val (A.linearEquiv v))
  rw [coordinateLift_eq e p, LinearEquiv.apply_symm_apply, A.linearEquiv.symm_apply_apply] at hw
  rw [coordinateLift_eq e p]
  apply Prod.ext
  · exact hw.1
  · apply ((tangentBundle S).fiberCoordinates d p.val.2 hd).injective
    rw [coordinateLift_eq d ⟨p.val.2, hd⟩, LinearEquiv.apply_symm_apply]
    exact hw.2

variable (hmetric : ∀ (p : ℝ × N) (v w : TangentSpace P p),
    pairing h p v w = (tangentProjections S P hsnd p v).1 *
      (tangentProjections S P hsnd p w).1 +
      pairing g p.2 (tangentProjections S P hsnd p v).2
        (tangentProjections S P hsnd p w).2)

include he hc hmetric in
private theorem coordinateMetric_product
    (p : (tangentBundle P).baseSet e) (hd : p.val.2 ∈ (tangentBundle S).baseSet d)
    (v w : Euclidean 1 × Euclidean m) :
    coordinateMetric h e (A.linearEquiv v) (A.linearEquiv w) p.val =
      v.1 0 * w.1 0 + coordinateMetric g d v.2 w.2 p.val.2 := by
  unfold coordinateMetric
  rw [hmetric, tangentProjections_coordinateLift L A c d e he hc hsnd p hd v,
    tangentProjections_coordinateLift L A c d e he hc hsnd p hd w]

include he hc hmetric in
private theorem coordinateMetric_product_derivative
    (p : (tangentBundle P).baseSet e) (hd : p.val.2 ∈ (tangentBundle S).baseSet d)
    (v w z : Euclidean 1 × Euclidean m) :
    scalarDerivative P (coordinateMetric h e (A.linearEquiv w) (A.linearEquiv z)) p.val
      (coordinateLift e p.val (A.linearEquiv v)) =
      scalarDerivative S (coordinateMetric g d w.2 z.2) p.val.2
        (coordinateLift d p.val.2 v.2) := by
  have hU : IsOpen ((tangentBundle P).baseSet e) :=
    (tangentRealization P).baseSet e ▸ e.val.open_source
  have hV : IsOpen ((tangentBundle S).baseSet d) :=
    (tangentRealization S).baseSet d ▸ d.val.open_source
  have hgerm : coordinateMetric h e (A.linearEquiv w) (A.linearEquiv z) =ᶠ[𝓝 p.val]
      fun q => w.1 0 * z.1 0 + coordinateMetric g d w.2 z.2 q.2 := by
    filter_upwards [hU.mem_nhds p.property, continuous_snd.continuousAt.preimage_mem_nhds
      (hV.mem_nhds hd)] with q hqe hqd
    exact coordinateMetric_product L A c d e he hc hsnd hmetric ⟨q, hqe⟩ hqd w z
  rw [P202.Geometry.ScalarCalculus.scalarDerivative_congr
    (coordinateMetric_smooth h e p _ _) hgerm,
    scalarDerivative_add_comp Prod.snd hsnd p.val _
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
        (coordinateMetric_smooth g d ⟨p.val.2, hd⟩ w.2 z.2))]
  have hproj := congrArg Prod.snd
    (tangentProjections_coordinateLift L A c d e he hc hsnd p hd v)
  exact congrArg (scalarDerivative S (coordinateMetric g d w.2 z.2) p.val.2) hproj

end ProductCoordinates

theorem christoffel : christoffelType.{u} := by
  intro m N _ S g P h hprod D C hD hC L A hP c hcs hct d
  obtain ⟨_, _, _, _, _, _, hsnd, _, hmetric⟩ := hprod
  let e : TangentIndex P := ⟨productChart A c.val d.val, productChart_mem L A hP c d⟩
  refine ⟨e, rfl, fun t y => ?_⟩
  have ht : t ∈ c.val.source := hcs ▸ mem_univ t
  have hp := productChart_mem_base L A hP c d (t, y.val) ht y.property
  let p : (tangentBundle P).baseSet e := ⟨(t, y.val), hp⟩
  refine ⟨hp, fun v w => ?_⟩
  let a := A.linearEquiv.symm (christoffelTerm D e p (A.linearEquiv v) (A.linearEquiv w))
  let b : Euclidean 1 × Euclidean m := (0, christoffelTerm C d y v.2 w.2)
  change a = b
  have hpair (z : Euclidean 1 × Euclidean m) :
      coordinateMetric h e (A.linearEquiv a) (A.linearEquiv z) p.val =
      coordinateMetric h e (A.linearEquiv b) (A.linearEquiv z) p.val := by
    have hpKos := christoffelTerm_pairing h D hD e p
      (A.linearEquiv v) (A.linearEquiv w) (A.linearEquiv z)
    have hyKos := christoffelTerm_pairing g C hC d y v.2 w.2 z.2
    have hderiv := coordinateMetric_product_derivative L A c d e rfl hct hsnd hmetric
      p y.property
    rw [hderiv v w z, hderiv w v z, hderiv z v w, ← hyKos] at hpKos
    rw [show A.linearEquiv a =
      christoffelTerm D e p (A.linearEquiv v) (A.linearEquiv w) from A.linearEquiv.apply_symm_apply _]
    rw [coordinateMetric_product L A c d e rfl hct hsnd hmetric p y.property b z]
    change _ = 0 * z.1 0 + _
    rw [zero_mul, zero_add]
    linarith only [hpKos]
  by_contra hab
  let x := coordinateLift e p.val (A.linearEquiv (a - b))
  have hx : x ≠ 0 := by
    intro hx
    have hzero : coordinateLift e p.val (A.linearEquiv (a - b)) =
        coordinateLift e p.val (A.linearEquiv 0) := by
      rw [map_zero, map_zero]
      exact hx
    rw [coordinateLift_eq e p, coordinateLift_eq e p] at hzero
    exact hab (sub_eq_zero.mp (A.linearEquiv.injective
      (((tangentBundle P).fiberCoordinates e p.val p.property).symm.injective hzero)))
  have hzero : pairing h p.val x x = 0 := by
    have htest := hpair (a - b)
    unfold coordinateMetric at htest
    change pairing h p.val (coordinateLift e p.val (A.linearEquiv (a - b))) x = 0
    rw [map_sub, map_sub]
    simp only [pairing, map_sub, LinearMap.sub_apply]
    change pairing h p.val _ x - pairing h p.val _ x = 0
    rw [htest, sub_self]
  exact (ne_of_gt (h.positive p.val x hx)) hzero

/-- The coordinate connection identity gives the geodesic equation for
a curve at constant factor coordinate. Its speed uses the actual product
pairing through the tangent projections. -/
theorem unitGeodesics_of_christoffel (hchristoffel : christoffelType.{u}) :
    unitGeodesicsType.{u} := by
  intro m N _ S g P h hprod D hD y
  obtain ⟨C, hC, _⟩ := P202.Geometry.LeviCivita.exists_unique g
  have hsplit := hchristoffel S g P h hprod D C hD hC
  obtain ⟨L, gL, A, hL, hP, _, hsnd, _, hmetric⟩ := hprod
  obtain ⟨c, hc, hcs, _, hct⟩ := hL.1
  obtain ⟨d, hd, hdy⟩ := S.smoothStructure.property.1.1 y
  let c' : TangentIndex L := ⟨c, hc⟩
  let d' : TangentIndex S := ⟨d, hd⟩
  have hdy' : y ∈ (tangentBundle S).baseSet d' := by
    rw [(tangentRealization S).baseSet]
    exact hdy
  obtain ⟨e, he, hTerm⟩ := hsplit L A hP c' hcs hct d'
  have ht (t : ℝ) : (t, y) ∈ (tangentBundle P).baseSet e := by
    rw [(tangentRealization P).baseSet, he, SmoothManifolds.productChart_source, hcs]
    exact ⟨mem_univ _, hdy⟩
  let a : Euclidean 1 × Euclidean m := (fun _ => 1, 0)
  let z : Euclidean (1 + m) := A.linearEquiv a
  let v (t : ℝ) : TangentSpace P (t, y) :=
    ((tangentBundle P).fiberCoordinates e (t, y) (ht t)).symm z
  let q : ℝ → Phase P := fun t => ⟨(t, y), v t⟩
  have hv (t : ℝ) : chartVelocity P e q t = z := by
    unfold chartVelocity
    rw [P202.Geometry.CurveCovariantDerivative.coefficientsAlong_of_mem _ _ _ t (ht t)]
    rw [P202.Geometry.GeodesicIVP.trivializationFrame_equivFun]
    exact LinearEquiv.apply_symm_apply _ _
  have hx (t : ℝ) : HasDerivAt (fun s => (e.val (s, y)).val) z t := by
    have heq : (fun s => (e.val (s, y)).val) =
        fun s : ℝ => A.linearEquiv (s • a + (0, (d y).val)) := by
      funext s
      rw [he, SmoothManifolds.productChart_val]
      congr 1
      apply Prod.ext
      · funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simpa [a, c'] using hct s
      · simp [a, d']
    rw [heq]
    have hd := A.linearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const a).add_const (0, (d y).val))
    rw [one_smul] at hd
    exact hd
  refine ⟨v, ?_, ?_⟩
  · intro t _
    obtain ⟨ht', hsplit'⟩ := hTerm t ⟨y, hdy'⟩
    have hz := hsplit' a a
    have hzero : christoffelTerm D e ⟨(t, y), ht t⟩ z z = 0 := by
      have hb : christoffelTerm C d' ⟨y, hdy'⟩ a.2 a.2 = 0 := by
        funext k
        simp [a, christoffelTerm]
      rw [hb] at hz
      exact A.linearEquiv.symm.injective (hz.trans (map_zero A.linearEquiv.symm).symm)
    have hacc : coordinateAcceleration P D e ⟨(t, y), ht t⟩ z = 0 := by
      funext k
      have hk := congrFun hzero k
      change -(christoffelTerm D e ⟨(t, y), ht t⟩ z z k) = 0
      simp only [hk, Pi.zero_apply, neg_zero]
    exact P202.Geometry.GeodesicIVP.coordinate_equation_implies_geodesic_at
      D q t e (ht t) (continuousAt_id.prodMk continuousAt_const)
      (by rw [hv]; exact hx t)
      (by rw [hv, hacc, show chartVelocity P e q = fun _ => z from funext hv]
          exact hasDerivAt_const t z)
  · intro t
    have hproj := tangentProjections_productChart L A c' d' e he hct hsnd
      (t, y) (ht t) hdy' (v t)
    have hvz : (tangentBundle P).fiberCoordinates e (t, y) (ht t) (v t) = z :=
      LinearEquiv.apply_symm_apply _ _
    rw [hvz] at hproj
    have htime : (tangentProjections S P hsnd (t, y) (v t)).1 = 1 := by
      simpa [z, a] using hproj.1
    have hfactor : (tangentProjections S P hsnd (t, y) (v t)).2 = 0 := by
      apply ((tangentBundle S).fiberCoordinates d' y hdy').injective
      rw [map_zero]
      simpa [z, a] using hproj.2
    rw [tangentNorm, hmetric, htime, hfactor]
    simp

theorem unitGeodesics : unitGeodesicsType.{u} :=
  unitGeodesics_of_christoffel christoffel

section ProductCurvatureCoordinates

open P202.Geometry.FlatLocalEuclidean (euclideanModelPoint euclideanChartDomain euclideanChartDomain_open)

private theorem productCurvature_derivative
    (L : SmoothManifold 1 .euclidean ℝ)
    (A : ProductCoordinates 1 .euclidean m .euclidean .euclidean)
    (c : TangentIndex L) (d : TangentIndex S) (e : TangentIndex P)
    (he : e.val = productChart A c.val d.val)
    (D : Connection (tangentBundle P)) (C : Connection (tangentBundle S))
    (hTerm : ∀ (t : ℝ) (y : (tangentBundle S).baseSet d),
          ∃ hp : (t, y.val) ∈ (tangentBundle P).baseSet e,
            ∀ (v w : Euclidean 1 × Euclidean m),
              A.linearEquiv.symm
                (christoffelTerm D e ⟨(t, y.val), hp⟩ (A.linearEquiv v) (A.linearEquiv w)) =
                (0, christoffelTerm C d y v.2 w.2))
    (p : (tangentBundle P).baseSet e) (hd : p.val.2 ∈ (tangentBundle S).baseSet d)
    (v w z : Euclidean 1 × Euclidean m) :
    A.linearEquiv.symm
      (fderiv ℝ (ambientChristoffelTerm D e (A.linearEquiv w) (A.linearEquiv z))
        (e.val p.val).val (A.linearEquiv v)) =
      (0, fderiv ℝ (ambientChristoffelTerm C d w.2 z.2) (d.val p.val.2).val v.2) := by
  let B : Euclidean (1 + m) →L[ℝ] Euclidean m :=
    (ContinuousLinearMap.snd ℝ (Euclidean 1) (Euclidean m)).comp A.linearEquiv.symm.toContinuousLinearMap
  let I : Euclidean m →L[ℝ] Euclidean (1 + m) :=
    A.linearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euclidean 1) (Euclidean m))
  let F := ambientChristoffelTerm D e (A.linearEquiv w) (A.linearEquiv z)
  let G := ambientChristoffelTerm C d w.2 z.2
  have hp : (e.val p.val).val ∈ euclideanChartDomain e :=
    e.val.map_source ((tangentRealization P).baseSet e ▸ p.property)
  have hdp : (d.val p.val.2).val ∈ euclideanChartDomain d :=
    d.val.map_source ((tangentRealization S).baseSet d ▸ hd)
  have hB (q : ℝ × N) : B (e.val q).val = (d.val q.2).val := by
    change (A.linearEquiv.symm (e.val q).val).2 = _
    rw [he, SmoothManifolds.productChart_val, A.linearEquiv.symm_apply_apply]
  have hnear : F =ᶠ[𝓝 (e.val p.val).val] (fun x => I (G (B x))) := by
    filter_upwards [(euclideanChartDomain_open e).mem_nhds hp] with x hx
    let q := e.val.symm (euclideanModelPoint x)
    have hq : q ∈ e.val.source := e.val.map_target hx
    have hqx : (e.val q).val = x := congrArg Subtype.val (e.val.right_inv hx)
    have hdq : q.2 ∈ (tangentBundle S).baseSet d := by
      rw [(tangentRealization S).baseSet]
      rw [he, SmoothManifolds.productChart_source] at hq
      exact hq.2
    obtain ⟨hq', hΓ⟩ := hTerm q.1 ⟨q.2, hdq⟩
    rw [← hqx, hB]
    change ambientChristoffelTerm D e (A.linearEquiv w) (A.linearEquiv z) (e.val q).val =
      A.linearEquiv (0, ambientChristoffelTerm C d w.2 z.2 (d.val q.2).val)
    rw [ambientChristoffelTerm_at D e ⟨q, hq'⟩, ambientChristoffelTerm_at C d ⟨q.2, hdq⟩]
    exact A.linearEquiv.symm.injective (by rw [A.linearEquiv.symm_apply_apply]; exact hΓ w z)
  have hdiff : DifferentiableAt ℝ G (B (e.val p.val).val) := by
    rw [hB]
    exact ((ambientChristoffelTerm_smooth C d w.2 z.2).contDiffAt
      ((euclideanChartDomain_open d).mem_nhds hdp)).differentiableAt (by simp)
  have hderiv := I.hasFDerivAt.comp (e.val p.val).val
    (hdiff.hasFDerivAt.comp (e.val p.val).val B.hasFDerivAt)
  have hderivF := (hderiv.congr_of_eventuallyEq hnear).fderiv
  change A.linearEquiv.symm (fderiv ℝ F (e.val p.val).val (A.linearEquiv v)) = _
  rw [hderivF]
  change A.linearEquiv.symm (A.linearEquiv (0,
    fderiv ℝ G (B (e.val p.val).val) (A.linearEquiv.symm (A.linearEquiv v)).2)) = _
  rw [A.linearEquiv.symm_apply_apply, A.linearEquiv.symm_apply_apply, hB]

set_option maxHeartbeats 4000000 in
theorem curvature : curvatureType.{u} := by
  intro m N _ S g P h hprod D C hD hC T R hT hR hsnd p x y z
  have hsplit := christoffel S g P h hprod D C hD hC
  obtain ⟨L, gL, A, hL, hP, _, _, _, _⟩ := hprod
  obtain ⟨c, hc, hcs, _, hct⟩ := hL.1
  obtain ⟨d, hd, hdp⟩ := S.smoothStructure.property.1.1 p.2
  let c' : TangentIndex L := ⟨c, hc⟩
  let d' : TangentIndex S := ⟨d, hd⟩
  let pS : (tangentBundle S).baseSet d' :=
    ⟨p.2, (tangentRealization S).baseSet d' ▸ hdp⟩
  obtain ⟨e, he, hTerm⟩ := hsplit L A hP c' hcs hct d'
  obtain ⟨hp, hΓ⟩ := hTerm p.1 pS
  let pP : (tangentBundle P).baseSet e := ⟨p, hp⟩
  let E := (tangentBundle P).fiberCoordinates e p hp
  let v := A.linearEquiv.symm (E x)
  let w := A.linearEquiv.symm (E y)
  let u := A.linearEquiv.symm (E z)
  have hLift (a : TangentSpace P p) :
      coordinateLift e p (A.linearEquiv (A.linearEquiv.symm (E a))) = a := by
    rw [coordinateLift_eq e pP, A.linearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  let F := tangentProjections S P hsnd p
  have hProj (a : TangentSpace P p) :
      (F a).2 = coordinateLift d' p.2 (A.linearEquiv.symm (E a)).2 := by
    have H := tangentProjections_coordinateLift L A c' d' e he hct hsnd pP pS.property
      (A.linearEquiv.symm (E a))
    rw [hLift] at H
    exact congrArg Prod.snd H
  have hcoords := curvature_coordinates D T hT e pP (A.linearEquiv v) (A.linearEquiv w) (A.linearEquiv u)
  rw [hLift x, hLift y, hLift z] at hcoords
  have hOut := congrArg A.linearEquiv.symm hcoords
  simp only [map_sub, map_add] at hOut
  rw [productCurvature_derivative L A c' d' e he D C hTerm pP pS.property v w u,
    productCurvature_derivative L A c' d' e he D C hTerm pP pS.property w v u] at hOut
  have hΓ' (a b : Euclidean 1 × Euclidean m) :
      christoffelTerm D e pP (A.linearEquiv a) (A.linearEquiv b) =
        A.linearEquiv (0, christoffelTerm C d' pS a.2 b.2) :=
    A.linearEquiv.symm.injective ((hΓ a b).trans (A.linearEquiv.symm_apply_apply _).symm)
  have hNested (a b f : Euclidean 1 × Euclidean m) :
      A.linearEquiv.symm
        (christoffelTerm D e pP (A.linearEquiv a)
          (christoffelTerm D e pP (A.linearEquiv b) (A.linearEquiv f))) =
      (0, christoffelTerm C d' pS a.2 (christoffelTerm C d' pS b.2 f.2)) :=
    (congrArg (fun k => A.linearEquiv.symm (christoffelTerm D e pP (A.linearEquiv a) k))
      (hΓ' b f)).trans (hΓ a (0, christoffelTerm C d' pS b.2 f.2))
  have hOutSplit := hOut.trans (congrArg₂ (· - ·)
    (congrArg (fun q => _ + q) (hNested v w u)) (hNested w v u))
  have hRcoord := (curvature_coordinates C R hR d' pS v.2 w.2 u.2).symm
  have hOut' : A.linearEquiv.symm (E (T.val p x y z)) =
      (0, (tangentBundle S).fiberCoordinates d' p.2 pS.property
        (R.val p.2 (F x).2 (F y).2 (F z).2)) := by
    rw [hOutSplit, hProj x, hProj y, hProj z]
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.fst_add, sub_zero, add_zero]
    · exact hRcoord
  have hproj := tangentProjections_productChart L A c' d' e he hct hsnd p hp pS.property
    (T.val p x y z)
  change F (T.val p x y z) = (0, R.val p.2 (F x).2 (F y).2 (F z).2)
  apply Prod.ext
  · rw [hproj.1]
    exact congrArg (fun a : Euclidean 1 × Euclidean m => a.1 0) hOut'
  · apply ((tangentBundle S).fiberCoordinates d' p.2 pS.property).injective
    rw [hproj.2]
    exact congrArg Prod.snd hOut'

end ProductCurvatureCoordinates

/-- Contract the product curvature by conjugating the traced endomorphism
to the direct sum of the zero map on ℝ and the factor curvature endomorphism. -/
theorem ricci_of_curvature_splits
    (T : CurvatureTensor P) (R : CurvatureTensor S) (hsnd : IsSmoothMap P S Prod.snd)
    (hbij : ∀ p, Function.Bijective (tangentProjections S P hsnd p))
    (hsplit : CurvatureSplits S P T R hsnd)
    (p : ℝ × N) (v w : TangentSpace P p) :
    ricci T p v w =
      ricci R p.2 (tangentProjections S P hsnd p v).2 (tangentProjections S P hsnd p w).2 := by
  let : AddCommGroup (TangentSpace P p) := Module.addCommMonoidToAddCommGroup ℝ
  let : AddCommGroup (TangentSpace S p.2) := Module.addCommMonoidToAddCommGroup ℝ
  let : Module.Finite ℝ (TangentSpace S p.2) :=
    SmoothManifolds.ConstantRankBundles.finite_fiber (tangentBundle S) p.2
  let E := LinearEquiv.ofBijective (tangentProjections S P hsnd p) (hbij p)
  let A : TangentSpace P p →ₗ[ℝ] TangentSpace P p :=
    (LinearMap.applyₗ (R := ℝ) (M₂ := TangentSpace P p) w).comp
      ((LinearMap.applyₗ (R := ℝ) (M₂ := TangentSpace P p →ₗ[ℝ] TangentSpace P p) v).comp
        (T.val p))
  let B : TangentSpace S p.2 →ₗ[ℝ] TangentSpace S p.2 :=
    (LinearMap.applyₗ (R := ℝ) (M₂ := TangentSpace S p.2) (E w).2).comp
      ((LinearMap.applyₗ (R := ℝ) (M₂ := TangentSpace S p.2 →ₗ[ℝ] TangentSpace S p.2)
        (E v).2).comp (R.val p.2))
  have hAB : E.conj A = (0 : ℝ →ₗ[ℝ] ℝ).prodMap B := by
    apply LinearMap.ext
    intro x
    have hx := hsplit p (E.symm x) v w
    change E (T.val p (E.symm x) v w) =
      (0, R.val p.2 (E (E.symm x)).2 (E v).2 (E w).2) at hx
    rw [E.apply_symm_apply] at hx
    exact hx
  change LinearMap.trace ℝ _ A = LinearMap.trace ℝ _ B
  calc
    _ = LinearMap.trace ℝ _ (E.conj A) := by
      exact (LinearMap.trace_conj' (R := ℝ) A E).symm
    _ = _ := by
      rw [hAB]
      simpa only [map_zero, zero_add] using
        (LinearMap.trace_prodMap' (R := ℝ) (0 : ℝ →ₗ[ℝ] ℝ) B)

/-- Surjectivity of the actual tangent projection supplies a lift with zero
real component for each vector at the point (0,y). -/
theorem nonnegativeRicci_of_ricci_splits
    (T : CurvatureTensor P) (R : CurvatureTensor S) (hsnd : IsSmoothMap P S Prod.snd)
    (hbij : ∀ p, Function.Bijective (tangentProjections S P hsnd p))
    (hRic : ∀ (p : ℝ × N) (v w : TangentSpace P p),
      ricci T p v w =
        ricci R p.2 (tangentProjections S P hsnd p v).2 (tangentProjections S P hsnd p w).2)
    (hnonnegative : ∀ (p : ℝ × N) (v : TangentSpace P p), 0 ≤ ricci T p v v)
    (y : N) (w : TangentSpace S y) : 0 ≤ ricci R y w w := by
  obtain ⟨v, hv⟩ := (hbij (0, y)).2 (0, w)
  simpa only [hRic, hv] using hnonnegative (0, y) v

theorem ricci_of_curvature (curvature : curvatureType.{u}) : ricciType.{u} := by
  intro m N _ S g P h hprod D C hD hC T R hT hR hsnd p v w
  obtain ⟨L, gL, A, hL, hP, hfst, hsnd', hbij, hmetric⟩ := hprod
  exact ricci_of_curvature_splits T R hsnd hbij
    (curvature S g P h ⟨L, gL, A, hL, hP, hfst, hsnd', hbij, hmetric⟩
      D C hD hC T R hT hR hsnd) p v w

theorem nonnegativeRicci_of_ricci (productRicci : ricciType.{u}) : nonnegativeRicciType.{u} := by
  intro m N _ S g P h hprod D C hD hC T R hT hR hnonnegative
  obtain ⟨L, gL, A, hL, hP, hfst, hsnd, hbij, hmetric⟩ := hprod
  exact nonnegativeRicci_of_ricci_splits T R hsnd hbij
    (productRicci S g P h ⟨L, gL, A, hL, hP, hfst, hsnd, hbij, hmetric⟩
      D C hD hC T R hT hR hsnd) hnonnegative

theorem ricci : ricciType.{u} := ricci_of_curvature curvature

theorem nonnegativeRicci : nonnegativeRicciType.{u} := nonnegativeRicci_of_ricci ricci

end Geo0701.ProductCurvature
