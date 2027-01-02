import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryChartCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.SupportDistribution IndexGeometry.GEO12.MetricVariation
open IndexGeometry.GEO12.Transport.Native IndexGeometry.GEO12.TensorCalculus
namespace IndexGeometry.GEO12.OrdinaryChartCalculus
variable {M : Manifold} {a x : M} {y : Model M}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem target_mem (hc : Closed M) (hy : y ∈ (extChartAt M.model a).target) :
    (extChartAt M.model a).target ∈ 𝓝 y := by
  let E := extChartAt M.model a
  have hi : M.model.IsInteriorPoint (E.symm y) := by
    apply (M.model.isInteriorPoint_or_isBoundaryPoint _).resolve_right
    change E.symm y ∉ M.model.boundary M
    simp [hc.2]
  have ht : E (E.symm y) ∈ interior E.target :=
    (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by simpa only [E, extChartAt_source] using E.map_target hy)).mp hi
  rw [E.right_inv hy] at ht
  exact mem_interior_iff_mem_nhds.mp ht

theorem symm_smooth (hc : Closed M) (hy : y ∈ (extChartAt M.model a).target) :
    ContMDiffAt 𝓘(ℝ, Model M) M.model ∞ (extChartAt M.model a).symm y :=
  (contMDiffOn_extChartAt_symm a).contMDiffAt (target_mem hc hy)

theorem patch_open (hc : Closed M) (p a : M) (b : ℝ) : IsOpen (patch p a b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨ht,hy,hp⟩ := hz
  let E := extChartAt M.model a
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (target_mem hc hy)
  have hcon := (convex_ball z.2 r).isPreconnected.image E.symm
    ((continuousOn_extChartAt_symm a).mono hs)
  have htime : Continuous (fun w : Domain 1 M.dim => w.1 0) :=
    (continuous_apply _).comp continuous_fst
  filter_upwards [htime.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht),
    continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds z.2 hr)] with w hw hball
  refine ⟨hw,hs hball,?_⟩
  change E.symm w.2 ∈ connectedComponent p
  rw [connectedComponent_eq hp]
  exact hcon.subset_connectedComponent
    (mem_image_of_mem _ (Metric.mem_ball_self hr)) (mem_image_of_mem _ hball)

theorem dx_pull (hc : Closed M) (hy : y ∈ (extChartAt M.model a).target)
    {f : M → ℝ} (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f ((extChartAt M.model a).symm y))
    (i : Fin M.dim) :
    dx (f ∘ (extChartAt M.model a).symm) y i =
      d f ((extChartAt M.model a).symm y) (coordField a i ((extChartAt M.model a).symm y)) := by
  let E := extChartAt M.model a
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy
  rw [mfderivWithin_of_mem_nhds (mem_of_superset (target_mem hc hy)
    (extChartAt_target_subset_range a))] at h
  have hv : mfderiv 𝓘(ℝ, Model M) M.model E.symm y (e i) = coordField a i (E.symm y) := by
    symm
    apply (isInvertible_mfderiv_extChartAt (E.map_target hy)).inverse_apply_eq.mpr
    rw [coord_basis, Pi.basisFun_apply]
    exact (DFunLike.congr_fun h (e i)).symm
  have he := mfderiv_comp y hf ((symm_smooth hc hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  unfold d
  rw [← hv]
  exact DFunLike.congr_fun he (e i)

def matrixAt (G : RiemannianMetric M) (a x : M) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => G.g x (coordField a i x) (coordField a j x)

theorem positive (G : RiemannianMetric M) (hx : x ∈ (extChartAt M.model a).source) :
    (matrixAt G a x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [Matrix.conjTranspose_apply, matrixAt, G.symm x (coordField a j x) (coordField a i x)]
  intro v hv
  let w := ∑ i, v i • coordField a i x
  have hw : w ≠ 0 := by
    intro h
    apply hv
    funext i
    simpa [w, map_sum, coframe_basis hx] using congrArg (coframe a i x) h
  have eq : G.g x w w = ∑ i, v i * ∑ j, matrixAt G a x i j * v j := by
    simp only [w, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, matrixAt, Matrix.of_apply, Finset.mul_sum, mul_comm, G.symm]
  simpa only [eq, Matrix.mulVec, dotProduct, star_trivial] using G.positive x w hw

theorem regular : Specs.IndexGeometry.GEO12.OrdinaryChartCalculus.regular := by
  intro M g T C hc _ hg _ b p hb a
  refine ⟨patch_open hc p a b, fun z hz =>
    positive (g (z.1 0)) ((extChartAt M.model a).map_target hz.2.1), ?_⟩
  intro i j z hz
  let E := extChartAt M.model a
  have htime : ContMDiff 𝓘(ℝ, Domain 1 M.dim) 𝓘(ℝ, ℝ) ∞
      (fun w : Domain 1 M.dim => w.1 0) :=
    ((ContinuousLinearMap.proj 0 : V 1 →L[ℝ] ℝ).contDiff.comp contDiff_fst).contMDiff
  have hs := (symm_smooth hc hz.2.1).comp z
    (contDiffAt_snd (𝕜 := ℝ)).contMDiffAt
  have hg' := hg.1 _ (isOpen_extChartAt_source a) (coordField a i) (coordField a j)
    (extend_smooth a _) (extend_smooth a _)
  have hm : MapsTo (fun w : Domain 1 M.dim => (w.1 0,E.symm w.2)) (patch p a b)
      (Ico 0 T ×ˢ E.source) := fun _ hw =>
    ⟨⟨hw.1.1.le,hw.1.2.trans hb.2⟩,E.map_target hw.2.1⟩
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  exact (hg' _ (hm hz)).comp z (htime.contMDiffAt.prodMk hs).contMDiffWithinAt hm

theorem coframe_inverse (G : RiemannianMetric M) (hx : x ∈ (extChartAt M.model a).source)
    (v : Tangent M x) (i : Fin M.dim) :
    coframe a i x v = ∑ j, (matrixAt G a x)⁻¹ i j * G.g x (coordField a j x) v := by
  let c := fun j => coframe a j x v
  have he : (fun j => G.g x (coordField a j x) v) = (matrixAt G a x).mulVec c := by
    funext j
    conv_lhs => rhs; rw [← coframe_span hx v]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, c, matrixAt,
      Matrix.of_apply, mul_comm]
  have h := Matrix.mulVec_mulVec c (matrixAt G a x)⁻¹ (matrixAt G a x)
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (positive G hx).det_pos.ne'),
    Matrix.one_mulVec, ← he] at h
  exact (congrFun h i).symm

theorem dual (G : RiemannianMetric M) (f : M → ℝ) (x : M) (v : Tangent M x) :
    G.g x v (gradient G f x) = d f x v :=
  metricDual M G x (mfderiv M.model 𝓘(ℝ, ℝ) f x).toLinearMap v

theorem pairing_eq : Specs.IndexGeometry.GEO12.OrdinaryChartCalculus.pairing_eq := by
  intro M g a z hc hy F H t x hf hh
  have hx := (extChartAt M.model a).map_target hy
  change (∑ i, ∑ j, (matrixAt (g t) a x)⁻¹ i j *
    dx (F t ∘ (extChartAt M.model a).symm) z.2 i *
    dx (H t ∘ (extChartAt M.model a).symm) z.2 j) = _
  simp_rw [dx_pull hc hy hf, dx_pull hc hy hh]
  rw [← dual (g t) (H t), (g t).symm, dual]
  conv_rhs => rhs; rw [← coframe_span hx (gradient (g t) (H t) x)]
  dsimp only [x]
  unfold d
  simp only [map_sum, map_smul, smul_eq_mul, coframe_inverse (g t) hx, dual,
    Finset.mul_sum, d, mul_comm, mul_left_comm, mul_assoc]

theorem grad_smooth (G : RiemannianMetric M) {f : M → ℝ} {U : Set M}
    (ho : IsOpen U) (hf : ScalarOn M U f) : VectorFieldOn M U (gradient G f) := by
  apply smooth_of_metric G ho
  intro B hb hsub Z hz
  exact (directional_smooth hb (hf.mono hsub) hz).congr (fun y _ => dual G f y _)

theorem hess_dir (G : RiemannianMetric M) {f : M → ℝ} {U : Set M}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M U f) {X Y : TangentField M}
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    hess G f x (X x) (Y x) =
      act X (act Y f) x - d f x (nabla G X Y x) := by
  have h := compatible M G U ho X Y _ hX hY (grad_smooth G ho hf) x hx
  simp only [dual] at h
  rw [G.symm x (Y x), add_comm] at h
  exact eq_sub_of_add_eq h.symm

theorem polar (G : RiemannianMetric M) {f : M → ℝ} {U : Set M}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M U f) (u v : Tangent M x) :
    2 * hess G f x u v =
      hess G f x (u+v) (u+v) - hess G f x u u - hess G f x v v := by
  let W := U ∩ (extChartAt M.model x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source x)
  have hy : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
  have hF : ScalarOn M W f := hf.mono inter_subset_left
  have he (w : Tangent M x) : VectorFieldOn M W (Geometry.extend x w) :=
    (extend_smooth x w).mono inter_subset_right
  have hc := act_commute hw hy hF (he u) (he v)
  rw [show act (bracket (Geometry.extend x u) (Geometry.extend x v)) f x = 0 by
    unfold act d
    rw [bracket_extend x u v x hy.2, map_zero]] at hc
  have hh (r s : Tangent M x) := hess_dir G hw hy hF (he r) (he s)
  simp only [nabla, extend_self] at hh
  have hs : hess G f x u v = hess G f x v u := by
    rw [hh u v, hh v u, sub_eq_zero.mp hc, coordinate_symmetry G x u v]
  let L := leviLinear G (diff_of_smooth ho hx (grad_smooth G ho hf))
  have add : leviCivita G (gradient G f) x (u+v) = L u + L v := map_add L u v
  change G.g x (L u) v = G.g x (L v) u at hs
  unfold hess
  simp only [add, map_add, LinearMap.add_apply]
  change 2 * G.g x (L u) v = _ - G.g x (L u) u - G.g x (L v) v
  rw [hs]
  ring

theorem gamma_eq (g : ℝ → RiemannianMetric M) (a : M) (z : Domain 1 M.dim)
    (hc : Closed M) (hy : z.2 ∈ (extChartAt M.model a).target) (k i j : Fin M.dim) :
    let x := (extChartAt M.model a).symm z.2
    gamma (field g a) z k i j =
      coframe a k x (nabla (g (z.1 0)) (coordField a i) (coordField a j) x) := by
  intro x
  let G := g (z.1 0)
  let X := coordField a
  let E := extChartAt M.model a
  have hx : x ∈ E.source := E.map_target hy
  have ho : IsOpen E.source := isOpen_extChartAt_source a
  have hv (r) : VectorFieldOn M E.source (X r) := extend_smooth a _
  have hd (r) := diff_of_smooth ho hx (hv r)
  have dm (r s q : Fin M.dim) :
      dx (fun y => field g a (z.1,y) r s) z.2 q =
        d (fun w => G.g w (X r w) (X s w)) x (X q x) :=
    dx_pull hc hy (((G.smooth _ ho _ _ (hv r) (hv s)).contMDiffAt
      (ho.mem_nhds hx)).mdifferentiableAt (by simp)) q
  have kos (l) := koszul_field G (hd i) (hd j) (hd l)
  have br (r s) : bracket (X r) (X s) x = 0 := bracket_extend a _ _ x hx
  have sym (l) : (fun w => G.g w (X l w) (X i w)) = (fun w => G.g w (X i w) (X l w)) :=
    funext fun w => G.symm w _ _
  simp only [expression, br, map_zero, sub_zero, add_zero] at kos
  unfold gamma
  dsimp only
  rw [coframe_inverse G hx, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dm,dm,dm,kos l,sym l]
  exact mul_div_assoc _ _ _

theorem second (g : ℝ → RiemannianMetric M) (a : M) (z : Domain 1 M.dim)
    (hc : Closed M) (hy : z.2 ∈ (extChartAt M.model a).target)
    {f : M → ℝ} {U : Set M} (ho : IsOpen U) (hx : (extChartAt M.model a).symm z.2 ∈ U)
    (hf : ScalarOn M U f) (i j : Fin M.dim) :
    let x := (extChartAt M.model a).symm z.2
    let h := f ∘ (extChartAt M.model a).symm
    dx (fun y => dx h y j) z.2 i - ∑ k, gamma (field g a) z k i j * dx h z.2 k =
      hess (g (z.1 0)) f x (coordField a i x) (coordField a j x) := by
  intro x h
  let E := extChartAt M.model a
  let W := U ∩ E.source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source a)
  have hs : x ∈ E.source := E.map_target hy
  have hmem : x ∈ W := ⟨hx,hs⟩
  have hv (r) : VectorFieldOn M W (coordField a r) :=
    (extend_smooth a _).mono inter_subset_right
  have hF : ScalarOn M W f := hf.mono inter_subset_left
  rw [hess_dir _ hw hmem hF (hv i) (hv j)]
  congr 1
  · have he : (fun y => dx h y j) =ᶠ[𝓝 z.2] (act (coordField a j) f ∘ E.symm) := by
      filter_upwards [target_mem hc hy,
        (symm_smooth hc hy).continuousAt.preimage_mem_nhds (ho.mem_nhds hx)] with y h₁ h₂
      exact dx_pull hc h₁ ((hf.contMDiffAt (ho.mem_nhds h₂)).mdifferentiableAt (by simp)) j
    rw [dx]
    rw [he.fderiv_eq]
    exact dx_pull hc hy (((directional_smooth hw hF (hv j)).contMDiffAt
      (hw.mem_nhds hmem)).mdifferentiableAt (by simp)) i
  · have hd := (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
    have dh (k) : dx h z.2 k = d f x (coordField a k x) := dx_pull hc hy hd k
    simp_rw [dh, gamma_eq g a z hc hy]
    conv_rhs => rhs; rw [← coframe_span hs (nabla (g (z.1 0)) (coordField a i) (coordField a j) x)]
    simp only [x,d,map_sum,map_smul,smul_eq_mul]

theorem pullback : Specs.IndexGeometry.GEO12.OrdinaryChartCalculus.pullback := by
  intro M g a z hc hy f U ho x h B hx hf
  have h₂ := second g a z hc hy ho hx hf
  refine ⟨?_, h₂, ?_, polar _ ho hx hf⟩
  · filter_upwards [target_mem hc hy,
      (symm_smooth hc hy).continuousAt.preimage_mem_nhds (ho.mem_nhds hx)] with y h₁ h₂'
    exact contMDiffAt_iff_contDiffAt.mp
      ((hf.contMDiffAt (ho.mem_nhds h₂')).comp y (symm_smooth hc h₁))
  · let G := g (z.1 0)
    let L := leviLinear G (diff_of_smooth ho hx (grad_smooth G ho hf))
    have hs : x ∈ (extChartAt M.model a).source := (extChartAt M.model a).map_target hy
    change _ = traceMetric G x (fun u v => G.g x (L u) v)
    rw [trace_chart G hs L]
    unfold traceHess
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coframe_inverse G hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h₂ i j, G.symm x (coordField a j x)]
    rfl

end IndexGeometry.GEO12.OrdinaryChartCalculus
