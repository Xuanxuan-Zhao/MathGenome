import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0202
noncomputable section
open scoped Manifold ContDiff Topology
open Filter P202.ConnectionData P202.LeviCivitaData
open SmoothManifolds.BundleOperationsData
open P202.CurvatureData (CurvatureTensor RepresentsCurvature curvatureForm)
open P202.SecondBianchiData P202.InducedConnectionData P202.TensorCommutatorData
open P202.RicciData (scalarCurvature ricciDerivative divergenceRicci)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace IndexGeometry.GEO12.Transport
open Geometry Atlas
variable {M : Manifold}
open P202.Geometry.ConnectionForms (pointDerivative_congr pointDerivative_global)

theorem representative : Specs.IndexGeometry.GEO12.CurvatureTransport.representative := by
  intro M g h C hm hc
  exact Geo0701.C0201.curvature_and_commutators.2.1 C

theorem germ_extend (x : M) (u : Tangent M x) : ∃ A, Germ (extend x u) A x :=
  (smooth_iff (isOpen_extChartAt_source x) _).mp (Native.extend_smooth x u) x
    (mem_extChartAt_source x)

theorem germ_near {X : TangentField M} {A : Field M.presentation} {x : M}
    (ha : Germ X A x) : ∀ᶠ y in 𝓝 x, Germ X A y :=
  eventually_eventually_nhds.mpr ha

section
variable {g : RiemannianMetric M} {h : P202.MetricData.RiemannianMetric M.presentation}
  {C : Connection (TB M)} (hm : Matches g h) (hc : IsLeviCivita h C)
  {T : CurvatureTensor M.presentation} (ht : RepresentsCurvature C T)
  {X Y Z : TangentField M} {A B D : Field M.presentation} {x : M}
include hm hc

theorem cov_germ (ha : Germ X A x) (hb : Germ Y B x) :
    Germ (nabla g X Y) (C.cov A B) x := by
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (germ_near hb)
  have hy := (smooth_iff ho Y).mpr (fun y hY => ⟨B,hu hY⟩)
  filter_upwards [ho.mem_nhds hx,ha] with y hY he
  rw [← pointDerivative_global (TB M) C B y A,
    pointDerivative_congr (TB M) C B.val (field Y) y
      ⟨B,Eventually.of_forall fun _ => rfl⟩ (hu hY), he]
  exact nabla_eq g h C hm hc ho hy hY (X y)

include ht
theorem tensor_germ (ha : Germ X A x) (hb : Germ Y B x) (hd : Germ Z D x) :
    T.val x (A.val x) (B.val x) (D.val x) = field (curvature g X Y Z) x := by
  have hab : Germ (bracket X Y) (P202.TorsionMetricData.bracket A B) x := by
    filter_upwards [germ_near ha,germ_near hb] with y h1 h2
    exact bracket_eq h1 h2
  rw [ht]
  rw [P202.Geometry.CurvatureAlgebra.curvature_apply]
  rw [germ_val (cov_germ hm hc ha (cov_germ hm hc hb hd)),
    germ_val (cov_germ hm hc hb (cov_germ hm hc ha hd)),
    germ_val (cov_germ hm hc hab hd)]
  unfold field curvature
  rw [map_sub, map_sub]
end

theorem curvature_eq : Specs.IndexGeometry.GEO12.CurvatureTransport.curvature_eq := by
  intro M g h C hm hc T ht U ho X Y Z hx hy hz x hU
  obtain ⟨A,ha⟩ := (smooth_iff ho X).mp hx x hU
  obtain ⟨B,hb⟩ := (smooth_iff ho Y).mp hy x hU
  obtain ⟨D,hd⟩ := (smooth_iff ho Z).mp hz x hU
  have e := tensor_germ hm hc ht ha hb hd
  rw [germ_val ha, germ_val hb, germ_val hd] at e
  exact e

theorem RAt_eq : Specs.IndexGeometry.GEO12.CurvatureTransport.RAt_eq := by
  intro M g h C hm hc T ht x u v w
  have e := curvature_eq g h C hm hc T ht (isOpen_extChartAt_source x)
    (Native.extend_smooth x u) (Native.extend_smooth x v) (Native.extend_smooth x w)
    x (mem_extChartAt_source x)
  unfold field at e
  rw [Native.extend_self, Native.extend_self, Native.extend_self] at e
  exact e

theorem rm_eq : Specs.IndexGeometry.GEO12.CurvatureTransport.rm_eq := by
  intro M g h C hm hc T ht x u v w z
  unfold curvatureForm
  rw [RAt_eq g h C hm hc T ht, hm]
  rfl

theorem coordinate_curvature : Specs.IndexGeometry.GEO12.CurvatureTransport.coordinate_curvature := by
  intro M g h C hm hc T ht a x hx i j k
  have eq (y : M) (hy : y ∈ (chart M a).source) :
      ((TB M).trivialization (index a)
        ⟨y, T.val y (coordinateVector (index a) i y) (coordinateVector (index a) j y)
          (coordinateVector (index a) k y)⟩).2 =
      components a y (curvature g (coordField a i) (coordField a j) (coordField a k) y) := by
    rw [← frame_eq a y hy, ← frame_eq a y hy, ← frame_eq a y hy, coordField, coordField, coordField,
      curvature_eq g h C hm hc T ht (isOpen_extChartAt_source a)
        (Native.extend_smooth a _) (Native.extend_smooth a _) (Native.extend_smooth a _)
        y (by simpa using hy)]
    exact coordinates a y hy _
  refine ⟨eq x hx, ?_⟩
  have hs := Geo0701.C0201.curvature_and_commutators.2.2.1 T (index a) i j k x
    (show x ∈ (TB M).baseSet (index a) by rwa [base])
  have he := ((chart M a).open_source.eventually_mem hx).mono eq
  refine ⟨hs.1.congr he, ?_⟩
  intro c hc' hx'
  obtain ⟨W,ho,hw,F,hf,he'⟩ := hs.2 c hc' hx'
  exact ⟨W,ho,hw,F,hf,he'.trans he⟩

theorem symmetries : Specs.IndexGeometry.GEO12.CurvatureTransport.symmetries := by
  intro M g h C hm hc T ht x u v w z
  have e := Geo0701.C0201.curvature_and_commutators.2.2.2.1 h C hc T ht x
    (tangentEquiv M x u) (tangentEquiv M x v) (tangentEquiv M x w) (tangentEquiv M x z)
  simp only [rm_eq g h C hm hc T ht] at e
  refine ⟨e.1,e.2.1,e.2.2,?_⟩
  apply (tangentEquiv M x).injective
  simp only [map_add, map_zero, ← RAt_eq g h C hm hc T ht]
  exact Geo0701.C0201.curvature_and_commutators.2.2.2.2.1 h C hc T ht x _ _ _

theorem dual_action : Specs.IndexGeometry.GEO12.CurvatureTransport.dual_action := by
  intro M g h C hm hc T ht D K hk X Y lam x u v w hx hy
  rw [Geo0701.C0201.curvature_and_commutators.2.2.2.2.2.2.2.1 C T ht D K hk X Y lam x,
    hx, hy, RAt_eq g h C hm hc T ht]

theorem mixed_action : Specs.IndexGeometry.GEO12.CurvatureTransport.mixed_action := by
  intro M g h C hm hc T ht B
  obtain ⟨mixed,induced⟩ := Geo0701.C0201.curvature_and_commutators.{0}.2.2.2.2.2.2.2.2
  obtain ⟨D,K,hk,hr,_⟩ := induced C T ht
  refine ⟨⟨D,K,hk,hr⟩,?_⟩
  intro D' K' hk' l X Y s x u v hx hy
  refine ⟨T.val x (X.val x) (Y.val x), ?_, mixed C T ht D' K' hk' l X Y s x⟩
  rw [hx,hy]
  exact RAt_eq g h C hm hc T ht x u v

theorem metricTrace_eq {g : RiemannianMetric M}
    {h : P202.MetricData.RiemannianMetric M.presentation} (hm : Matches g h)
    (x : M) (B : LinearMap.BilinForm ℝ (SmoothManifolds.TangentData.TangentSpace M.presentation x)) :
    P202.RicciData.metricTrace h x B = traceMetric g x
      (fun u v => B (tangentEquiv M x u) (tangentEquiv M x v)) := by
  have hx : x ∈ (chart M x).source := mem_chart_source _ _
  have hb : x ∈ (TB M).baseSet (index x) := by rwa [base]
  have e (i) : coordinateVector (index x) i x = tangentEquiv M x (basis x i) := by
    rw [← frame_eq x x hx, field, coordField, Native.extend_self]
  have eg : metricMatrix h (index x) x = gram g x (basis x) := by
    ext i j
    unfold metricMatrix
    rw [e,e,hm]
    rfl
  rw [P202.Geometry.RicciScalarBianchi.metricTrace_coordinates h (index x) x hb, eg]
  simp only [traceMetric,e]

theorem ricci_eq : Specs.IndexGeometry.GEO12.CurvatureTransport.ricci_eq := by
  intro M g h C hm hc T ht x v w
  let V := SmoothManifolds.TangentData.TangentSpace M.presentation x
  let A : Module.End ℝ V :=
    { toFun := fun u => T.val x u (tangentEquiv M x v) (tangentEquiv M x w)
      map_add' := by intros; simp only [map_add, LinearMap.add_apply]
      map_smul' := by intros; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let E := SmoothManifolds.MetricSplittings.metricEquiv (TB M) h x
  have he : E.symm.toLinearMap.comp (E.toLinearMap.comp A) = A := by
    ext u
    simp
  change LinearMap.trace ℝ V A = _
  have ht' := metricTrace_eq hm x (E.toLinearMap.comp A)
  unfold P202.RicciData.metricTrace at ht'
  rw [he] at ht'
  refine ht'.trans ?_
  unfold ricci
  apply congrArg (traceMetric g x)
  funext u z
  exact rm_eq g h C hm hc T ht x u v w z

theorem scalar_eq : Specs.IndexGeometry.GEO12.CurvatureTransport.scalar_eq := by
  intro M g h C hm hc T ht
  funext x
  unfold scalarCurvature scalar
  rw [metricTrace_eq hm]
  simp only [ricci_eq g h C hm hc T ht]

theorem contractions : Specs.IndexGeometry.GEO12.CurvatureTransport.contractions := by
  intro M g h C hm hc T ht x b hb
  let e := b.map (tangentEquiv M x)
  have he : P202.RicciData.IsOrthonormalBasis h x e := by
    intro i j
    change P202.MetricData.pairing h x (tangentEquiv M x (b i)) (tangentEquiv M x (b j)) = _
    rw [hm]
    change gram g x b i j = _
    rw [hb, Matrix.one_apply]
  obtain ⟨hr,hs⟩ := Geo0701.C0202.orthonormalContractions h T x e he
  constructor
  · intro v w
    have r := hr (tangentEquiv M x v) (tangentEquiv M x w)
    simpa only [e,Module.Basis.map_apply,ricci_eq g h C hm hc T ht,
      rm_eq g h C hm hc T ht] using r
  · simpa only [e,Module.Basis.map_apply,scalar_eq g h C hm hc T ht,
      ricci_eq g h C hm hc T ht] using hs

theorem DRic_eq {g : RiemannianMetric M}
    {h : P202.MetricData.RiemannianMetric M.presentation} {C : Connection (TB M)}
    (hm : Matches g h) (hc : IsLeviCivita h C) {T : CurvatureTensor M.presentation}
    (ht : RepresentsCurvature C T) (x : M) (u v z : Tangent M x) :
    ricciDerivative C T x (tangentEquiv M x u) (tangentEquiv M x v) (tangentEquiv M x z) =
      DRic g x u v z := by
  obtain ⟨A,ha⟩ := germ_extend x u
  obtain ⟨B,hb⟩ := germ_extend x v
  obtain ⟨D,hd⟩ := germ_extend x z
  let f : Global M := ⟨_, P202.Geometry.RicciScalarBianchi.ricci_smooth T B D⟩
  have he : f.val =ᶠ[𝓝 x] (fun y => ricci g y (extend x v y) (extend x z y)) := by
    filter_upwards [hb,hd] with y hy hz
    change P202.RicciData.ricci T y (B.val y) (D.val y) = _
    rw [hy,hz]
    exact ricci_eq g h C hm hc T ht y _ _
  have e := P202.Geometry.RicciScalarBianchi.ricci_derivative_rule C T A B D x
  rw [germ_val ha,germ_val hb,germ_val hd,germ_val (cov_germ hm hc ha hb),
    germ_val (cov_germ hm hc ha hd), Native.extend_self, Native.extend_self, Native.extend_self,
    ricci_eq g h C hm hc T ht, ricci_eq g h C hm hc T ht] at e
  have de := derivative_eq isOpen_univ (global_smooth f) (Set.mem_univ x) u
  unfold d at de
  rw [he.mfderiv_eq] at de
  refine e.trans ?_
  unfold DRic nabla
  rw [Native.extend_self]
  exact congrArg (fun r => r - ricci g x (leviCivita g (extend x v) x u) z -
    ricci g x v (leviCivita g (extend x z) x u)) de

theorem contracted_bianchi : Specs.IndexGeometry.GEO12.CurvatureTransport.contracted_bianchi := by
  intro M g h C hm hc T ht x z
  have div : divergenceRicci h C T x (tangentEquiv M x z) =
      traceMetric g x (fun u v => DRic g x u v z) := by
    unfold divergenceRicci
    rw [metricTrace_eq hm]
    apply congrArg (traceMetric g x)
    funext u v
    exact DRic_eq hm hc ht x u v z
  refine ⟨fun u v => DRic_eq hm hc ht x u v z,div,?_⟩
  rw [← div, Geo0701.C0202.contractedBianchi h C hc T ht]
  have hs : ScalarOn M Set.univ (scalarCurvature h T) :=
    global_smooth ⟨_, P202.Geometry.RicciScalarBianchi.scalar_smooth h T⟩
  rw [derivative_eq isOpen_univ hs (Set.mem_univ x), scalar_eq g h C hm hc T ht]

open P202.Geometry.ConnectionForms (section_add_apply section_smul_apply)
open P202.Geometry.SecondBianchi (tensorSection_apply)

theorem DR_eq {g : RiemannianMetric M}
    {h : P202.MetricData.RiemannianMetric M.presentation} {C : Connection (TB M)}
    (hm : Matches g h) (hc : IsLeviCivita h C) {T : CurvatureTensor M.presentation}
    (ht : RepresentsCurvature C T) (x : M) (u v w z : Tangent M x) :
    covariantDerivative C T x (tangentEquiv M x u) (tangentEquiv M x v)
      (tangentEquiv M x w) (tangentEquiv M x z) = tangentEquiv M x (DR g x u v w z) := by
  obtain ⟨A,ha⟩ := germ_extend x u
  obtain ⟨B,hb⟩ := germ_extend x v
  obtain ⟨D,hd⟩ := germ_extend x w
  obtain ⟨E,he⟩ := germ_extend x z
  have hs : Germ (curvature g (extend x v) (extend x w) (extend x z))
      (tensorSection T B D E) x := by
    filter_upwards [germ_near hb,germ_near hd,germ_near he] with y hy hz hw
    exact tensor_germ hm hc ht hy hz hw
  have e := (Geo0701.C0201.curvature_and_commutators.2.2.2.2.2.1 C T x).1 A B D E
  simp only [tensorDerivativeField,section_add_apply,section_smul_apply,neg_one_smul,
    tensorSection_apply] at e
  rw [germ_val (cov_germ hm hc ha hs),germ_val (cov_germ hm hc ha hb),
    germ_val (cov_germ hm hc ha hd),germ_val (cov_germ hm hc ha he),
    germ_val ha,germ_val hb,germ_val hd,germ_val he] at e
  simp only [nabla,Native.extend_self,RAt_eq g h C hm hc T ht] at e
  unfold DR
  rw [map_sub,map_sub,map_sub]
  simpa only [sub_eq_add_neg] using e

theorem second_bianchi : Specs.IndexGeometry.GEO12.CurvatureTransport.second_bianchi := by
  intro M g h C hm hc T ht x u v w z
  refine ⟨DR_eq hm hc ht x u v w z,?_⟩
  apply (tangentEquiv M x).injective
  simp only [map_add,map_zero,← DR_eq hm hc ht]
  have e := Geo0701.C0201.curvature_and_commutators.2.2.2.2.2.2.1 h C hc T ht x
    (tangentEquiv M x u) (tangentEquiv M x v) (tangentEquiv M x w)
  exact DFunLike.congr_fun e (tangentEquiv M x z)

/-- The canonical connection realizes the comparison for every metric. -/
theorem canonical_representative (g : RiemannianMetric M) :
    ∃! T : CurvatureTensor M.presentation, RepresentsCurvature (connection g) T :=
  representative g (metric g) (connection g) (pairing_eq g) (isLeviCivita g)

theorem ricci_symmetric (g : RiemannianMetric M) (x : M) (v w : Tangent M x) :
    ricci g x v w = ricci g x w v := by
  obtain ⟨T,ht,_⟩ := canonical_representative g
  have e := ricci_eq g (metric g) (connection g) (pairing_eq g) (isLeviCivita g) T ht x
  rw [← e, ← e]
  exact Geo0701.C0202.ricciSymmetric (metric g) (connection g) (isLeviCivita g) T ht x _ _

end IndexGeometry.GEO12.Transport
