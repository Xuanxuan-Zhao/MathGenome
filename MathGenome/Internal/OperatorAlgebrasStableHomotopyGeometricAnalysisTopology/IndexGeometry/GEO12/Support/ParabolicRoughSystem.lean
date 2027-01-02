import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ParabolicRoughSystem
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatSpectrum

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff Manifold
namespace IndexGeometry.GEO12.Parabolic.Reference
open Systems Sobolev Geometry Flat IndexGeometry.GEO12.Localization Localization.Charts
open Localization.Bundle Localization.Bundle.MetricFormula
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {a x : M} {U : Set M} {s : Field E}
set_option maxHeartbeats 1200000

lemma local_smooth (G : Background E) (hx : x ∈ patch E a) (ho : IsOpen U)
    (hu : x ∈ U) (hs : E.SectionOn U s) (i : Fin E.rank) :
    ContDiffAt ℝ ∞ (localField a s i) (chart a x) := by
  have hn : (chart a).target ∈ 𝓝 (chart a x) :=
    mem_of_superset (chart_domain_nhds G.closed hx) fun _ h => (domain_target h).1
  have h := (hs a i ((chart a).symm (chart a x)) (by rw [(chart a).left_inv hx.1]; exact ⟨hu,hx.2⟩)).contMDiffAt
      ((ho.inter (E.opened a)).mem_nhds (by rw [(chart a).left_inv hx.1]; exact ⟨hu,hx.2⟩))
  exact (h.comp _ ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt hn)).contDiffAt

lemma first_cov (G : Background E) (ho : IsOpen U) (hu : x ∈ U) (hs : E.SectionOn U s)
    (v : Tangent M x) : first G.conn s x v = covD G.conn s x v := by
  have hx : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
  have hd (i) := (local_smooth G hx ho hu hs i).differentiableAt (by simp)
  have he (i) : first G.conn s x (axis x x i) = covD G.conn s x (axis x x i) := by
    rw [first_in_frame G hx s hd,cov_expansion G.conn (ho.inter (E.opened x))
      (show x ∈ U ∩ E.patch x from ⟨hu,hx.2⟩) _ x inter_subset_right _
      (fun b j => (hs b j).mono fun _ h => ⟨h.1.1,h.2⟩)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => congrArg (fun c : K => c • unitSection E x j x)
        (chart_differential hx.1 (fun z => E.coord x z (s z) j) (hd j) i).symm
    · have hh (w) : localField x s w (chart x x) = E.coord x x (s x) w :=
        congrArg (fun y => E.coord x y (s y) w) ((chart x).left_inv hx.1)
      simp only [hh]
  apply (E.coord x x).injective
  funext u
  have hD (c : X M) : covD G.conn s x (lift x x c) =
      ∑ i, (c i : K) • covD G.conn s x (axis x x i) :=
    (map_sum (G.conn.D s x) (fun i => c i • axis x x i) Finset.univ).trans
      (Finset.sum_congr rfl fun i _ => map_smul (G.conn.D s x) _ _)
  rw [← lift_components hx.1 v,hD]
  unfold lift
  rw [first_linear]
  simp only [he,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

lemma target_nhds (G : Background E) (hx : x ∈ patch E a) :
    (chart a).target ∈ 𝓝 (chart a x) :=
  mem_of_superset (chart_domain_nhds G.closed hx) fun _ h => (domain_target h).1

lemma koszul_general (G : Background E) (hx : x ∈ patch E a)
    {Y : TangentField M} (hY : SmoothAt x Y) (v w : Tangent M x) :
    koszul G.metric Y x v w =
      G.metric.g x w (lift a x (fderiv ℝ (pulled a Y) (chart a x) (components a x v))) +
      rhs M (fderiv ℝ (matrix G.metric a) (chart a x)) (components a x v)
        (components a x (Y x)) (components a x w) := by
  have hn := target_nhds G hx
  have hX := extend_smooth x v
  have hZ := extend_smooth x w
  unfold koszul
  dsimp only
  rw [metric_deriv G hx hY hZ,metric_deriv G hx hZ hX,metric_deriv G hx hX hY,
    ← matrix_g G.metric hx.1 v,← matrix_g G.metric hx.1 (Y x),
    ← matrix_g G.metric hx.1 w,← matrix_g G.metric hx.1 w,components_lift hx.1,
    bracket_components hx.1 hn hY hZ, bracket_components hx.1 hn hZ hX,
    bracket_components hx.1 hn hX hY,rhs_apply]
  simp only [extend_self,map_sub]
  rw [matrix_symm G.metric hx.1 (fderiv ℝ (pulled a (extend x w)) (chart a x) (components a x (Y x)))
      (components a x v),matrix_symm G.metric hx.1
      (fderiv ℝ (pulled a (extend x v)) (chart a x) (components a x w)) (components a x (Y x)),
      matrix_symm G.metric hx.1 (fderiv ℝ (pulled a Y) (chart a x) (components a x v))
        (components a x w)]
  ring

lemma coord_sum (z : X M) : ∑ i, z i • axisVec M i = z := by
  funext i
  simp [axisVec,Finset.sum_apply,Pi.single_apply]

lemma levi_general (G : Background E) (hx : x ∈ patch E a)
    {Y : TangentField M} (hY : SmoothAt x Y) (v : Tangent M x) :
    leviCivita G.metric Y x v =
      lift a x (fderiv ℝ (pulled a Y) (chart a x) (components a x v)) +
      ∑ i, ∑ j, (components a x v i * components a x (Y x) j) •
        leviCivita G.metric (coordField a j) x (axis a x i) := by
  apply metric_ext G.metric
  intro k
  simp only [leviCivita,map_add,map_sum,map_smul,smul_eq_mul,sharp_test,
    koszul_general G hx hY,koszul_formula G hx,axis_component hx.1]
  congr 1
  let A := fderiv ℝ (matrix G.metric a) (chart a x)
  let w := components a x (basis x k)
  let u := components a x v
  let z := components a x (Y x)
  change rhs M A u z w = ∑ i, ∑ j, (u i * z j) * rhs M A (axisVec M i) (axisVec M j) w
  conv_lhs => rw [← coord_sum u,← coord_sum z]
  simp only [rhs_apply,map_sum,map_smul,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_sub,mul_add,mul_div_assoc',mul_assoc,mul_left_comm]
  congr 2
  · congr 1
    exact Finset.sum_comm
  exact Finset.sum_comm

lemma cov_lift (D : E.Connection) (s : Field E) (a x : M) (c : X M) :
    covD D s x (lift a x c) = ∑ i, (c i : K) • covD D s x (axis a x i) :=
  (map_sum (D.D s x) (fun i => c i • axis a x i) Finset.univ).trans
    (Finset.sum_congr rfl fun _ _ => map_smul (D.D s x) _ _)

def coef (K : Type) [RCLike K] (a : M) (Y : TangentField M) (j : Ix M) (y : M) : K :=
  (components a y (Y y) j : K)

lemma coef_chart (G : Background E) (hx : x ∈ patch E a)
    {Y : TangentField M} (hY : SmoothAt x Y) (j : Ix M) :
    ContMDiffAt M.model 𝓘(ℝ,K) ∞ (coef K a Y j) x ∧
    ∀ v : Tangent M x, (@id K (mfderiv M.model 𝓘(ℝ,K) (coef K a Y j) x v)) =
      ((fderiv ℝ (pulled a Y) (chart a x) (components a x v) j : ℝ) : K) := by
  let L := (RCLike.ofRealCLM (K := K)).comp (proj M j)
  have hp := pulled_smooth hx.1 (target_nhds G hx) hY
  have hf := (L.contDiff.contDiffAt.comp _ hp)
  have he : coef K a Y j =ᶠ[𝓝 x] (L ∘ pulled a Y) ∘ chart a := by
    filter_upwards [(patch_open E a).mem_nhds hx] with y hy
    simp only [Function.comp_apply,pulled_at hy.1 (target_nhds G hy)]
    rfl
  refine ⟨(hf.contMDiffAt.comp x (chart_smooth hx.1)).congr_of_eventuallyEq he,?_⟩
  intro v
  rw [he.mfderiv_eq,mfderiv_comp x (hf.differentiableAt (by simp)).mdifferentiableAt
    ((chart_smooth hx.1).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    fderiv_comp _ L.differentiableAt (hp.differentiableAt (by simp)),L.fderiv]
  rfl

lemma cov_second (G : Background E) (ho : IsOpen U) (hu : x ∈ U)
    (hs : E.SectionOn U s) {Y : TangentField M} (hy : VectorFieldOn M U Y)
    (v : Tangent M x) :
    first G.conn (fun y => first G.conn s y (Y y)) x v =
    covD G.conn (bundleNabla G.conn Y s) x v := by
  have he : ∀ y ∈ U, first G.conn s y (Y y) = bundleNabla G.conn Y s y :=
    fun _ h => first_cov G ho h hs _
  have h1 : E.SectionOn U (bundleNabla G.conn Y s) := G.conn.smooth _ ho _ _ hs hy
  have h2 : E.SectionOn U (fun y => first G.conn s y (Y y)) :=
    fun b i => (h1 b i).congr fun y h => congrArg (fun z => E.coord b y z i) (he y h.1)
  rw [first_cov G ho hu h2]
  exact DFunLike.congr_fun (G.conn.locality _ ho _ _ h2 h1 he x hu) v

lemma hessian (G : Background E) (ho : IsOpen U) (hu : x ∈ U)
    (ha : U ⊆ patch E a) (hs : E.SectionOn U s) {Y : TangentField M}
    (hy : VectorFieldOn M U Y) (v : Tangent M x) :
    covD G.conn (bundleNabla G.conn Y s) x v -
      covD G.conn s x (leviCivita G.metric Y x v) =
    ∑ i, ∑ j, ((components a x v i * components a x (Y x) j : ℝ) : K) •
      second G.metric G.conn a s x i j := by
  let D := G.conn
  let b := fun j => bundleNabla D (coordField a j) s
  have hv (j) : VectorFieldOn M U (coordField a j) :=
    (axis_smooth a j).mono fun _ h => (ha h).1
  have hb (j) : E.SectionOn U (b j) := D.smooth _ ho _ _ hs (hv j)
  have hc (j) : ScalarOn M U (coef K a Y j) :=
    fun y h => (coef_chart G (ha h) (hy.contMDiffAt (ho.mem_nhds h)) j).1.contMDiffWithinAt
  let t : Ix M → Field E := fun j y => coef K a Y j y • b j y
  obtain ⟨ht,he⟩ := cov_sum D ho hu v t (fun j => section_smul (hc j) (hb j)) Finset.univ
  have eq (y) (h : y ∈ U) : bundleNabla D Y s y = (∑ j, t j) y := by
    rw [Finset.sum_apply]
    exact (congrArg (covD D s y) (lift_components (ha h).1 (Y y))).symm.trans
      (cov_lift D s a y _)
  have hd : covD D (bundleNabla D Y s) x v = ∑ j, covD D (t j) x v :=
    (DFunLike.congr_fun (D.locality _ ho _ _ (D.smooth _ ho _ _ hs hy) ht eq x hu) v).trans he
  let r := fderiv ℝ (pulled a Y) (chart a x) (components a x v)
  have hj (j) : covD D (t j) x v =
      (r j : K) • covD D s x (axis a x j) +
      (components a x (Y x) j : K) • covD D (b j) x v := by
    have h := D.leibniz U ho _ _ (hc j) (hb j) x hu v
    rw [(coef_chart (K := K) G (ha hu) (hy.contMDiffAt (ho.mem_nhds hu)) j).2 v] at h
    exact h
  let c := fun i j => components a x v i * components a x (Y x) j
  let Z := fun i j => leviCivita G.metric (coordField a j) x (axis a x i)
  have hl : covD D s x (leviCivita G.metric Y x v) =
      (∑ j, (r j : K) • covD D s x (axis a x j)) +
      ∑ i, ∑ j, (c i j : K) • covD D s x (Z i j) := by
    rw [levi_general G (ha hu) (hy.contMDiffAt (ho.mem_nhds hu))]
    refine (map_add (D.D s x) _ _).trans (congrArg₂ (· + ·) (cov_lift D s a x r) ?_)
    exact (map_sum (D.D s x) (fun i => ∑ j, c i j • Z i j) Finset.univ).trans
      (Finset.sum_congr rfl fun i _ => (map_sum (D.D s x) (fun j => c i j • Z i j) Finset.univ).trans
        (Finset.sum_congr rfl fun _ _ => map_smul (D.D s x) _ _))
  have h2 (i j) : second G.metric G.conn a s x i j =
      covD D (b j) x (axis a x i) - covD D s x (Z i j) := by
    unfold second
    exact congrArg₂ (· - ·) (cov_second G ho hu hs (hv j) _) (first_cov G ho hu hs _)
  have hv' (j) : covD D (b j) x v =
      ∑ i, (components a x v i : K) • covD D (b j) x (axis a x i) :=
    (congrArg (covD D (b j) x) (lift_components (ha hu).1 v)).symm.trans (cov_lift D _ a x _)
  change covD D _ _ _ - covD D _ _ _ = _
  rw [hd,hl]
  simp only [hj,Finset.sum_add_distrib,add_sub_add_left_eq_sub,h2,smul_sub,
    Finset.sum_sub_distrib,hv',Finset.smul_sum,smul_smul,c,RCLike.ofReal_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

lemma compact_cost {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S W : Set (X M)} (hc : IsCompact S) (ho : IsOpen W) (hs : S ⊆ W)
    {f : X M → V} (hf : ContDiffOn ℝ ∞ f W) {α : ℝ} (ha : 0 < α) (ha' : α < 1)
    (I : Set ℝ) :
    supCost (M := M) (S ×ˢ I) (fun p => f p.1) < ⊤ ∧
    seminorm (M := M) (S ×ˢ I) α (fun p => f p.1) < ⊤ := by
  have hl : LocallyLipschitzOn S f := by
    intro x hx
    obtain ⟨L,t,ht,h⟩ := ((hf.contDiffAt (ho.mem_nhds (hs hx))).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨B,hB⟩ := hl.exists_lipschitzOnWith_of_compact hc
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono hs)
  let L := |A| + |A| + B
  have hL : 0 ≤ L := by unfold L; positivity
  have hx (x) (h : x ∈ S) := (hA _ h).trans (le_abs_self A)
  have h : HB M S I α L (fun p => f p.1) := by
    refine ⟨hL,fun p hp => (hx _ hp.1).trans ?_,?_⟩
    · unfold L; linarith [abs_nonneg A,B.coe_nonneg]
    intro p hp q hq
    by_cases e : p = q
    · subst q; rw [sub_self,norm_zero]
      exact mul_nonneg hL (Real.rpow_nonneg (distance_nonneg _ _) _)
    by_cases hd : distance (M := M) p q ≤ 1
    · rw [← dist_eq_norm]
      refine (hB.dist_le_mul _ hp.1 _ hq.1).trans ?_
      apply mul_le_mul (le_add_of_nonneg_left (by positivity)) _ dist_nonneg hL
      exact le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg |p.2-q.2|))
        ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge (par_pos e) hd ha'.le))
    refine (norm_sub_le _ _).trans ((add_le_add (hx _ hp.1) (hx _ hq.1)).trans ?_)
    exact le_trans (by unfold L; linarith [B.coe_nonneg] : |A| + |A| ≤ L)
      (le_mul_of_one_le_right hL (Real.one_le_rpow (le_of_not_ge hd) ha.le))
  exact ⟨lt_of_le_of_lt h.sup ENNReal.ofReal_lt_top, lt_of_le_of_lt h.semi ENNReal.ofReal_lt_top⟩

def sq (z : X M) := ∑ i, z i ^ 2

lemma sq_pos {z : X M} (hz : z ≠ 0) : 0 < sq (M := M) z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma elliptic_compact {S : Set (Mat M)} (hc : IsCompact S)
    (hp : ∀ A ∈ S, Positive A) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ A ∈ S, ∀ z : X M,
      l * sq z ≤ quad A z ∧ quad A z ≤ L * sq z := by
  let C := S ×ˢ Metric.sphere (0 : X M) 1
  let f (p : Mat M × X M) := quad p.1 p.2 / sq p.2
  have hn (p) (h : p ∈ C) : p.2 ≠ 0 := by
    have h1 := h.2
    intro he
    simp [he] at h1
  have hf : ContinuousOn f C := by
    unfold f
    apply ContinuousOn.div
    · unfold quad
      fun_prop
    · unfold sq
      fun_prop
    · exact fun p h => (sq_pos (hn p h)).ne'
  have hC : IsCompact (insert 1 (f '' C)) :=
    ((hc.prod (isCompact_sphere _ _)).image_of_continuousOn hf).insert _
  obtain ⟨l,hl,hm⟩ := hC.exists_isMinOn (insert_nonempty _ _) continuousOn_id
  obtain ⟨L,hL,hM⟩ := hC.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
  refine ⟨l,L,?_,hm hL,?_⟩
  · rcases hl with rfl | ⟨p,h,rfl⟩
    · exact one_pos
    exact div_pos ((hp _ h.1).2 _ (hn p h)) (sq_pos (hn p h))
  intro A hA z
  by_cases hz : z = 0
  · simp [hz,sq,quad]
  let r := ‖z‖⁻¹
  have hr : r ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hz)
  have h : (A,r • z) ∈ C := ⟨hA,by simp [r,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
  have he : f (A,r • z) = f (A,z) := by
    have eq : quad A (r • z) = r^2 * quad A z := by
      simp only [quad,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have es : sq (M := M) (r • z) = r^2 * sq z := by
      simp only [sq,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_pow]
    simp only [f,eq,es,mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
  have h' : f (A,z) ∈ insert 1 (f '' C) := Or.inr ⟨_,h,he⟩
  exact ⟨(le_div_iff₀ (sq_pos hz)).mp (hm h'),(div_le_iff₀ (sq_pos hz)).mp (hM h')⟩

def invMetric (g : RiemannianMetric M) (a : M) (y : X M) : Mat M :=
  fun i j => (gram g ((chart a).symm y) (chartBasis a ((chart a).symm y)))⁻¹ i j

lemma gram_pos (g : RiemannianMetric M) (a x : M) :
    (gram g x (chartBasis a x)).PosDef :=
  SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x)
    (g.positive x) (chartBasis a x)

lemma inv_pos (g : RiemannianMetric M) (a : M) (y : X M) :
    Positive (M := M) (invMetric g a y) := by
  have h := (gram_pos g a ((chart a).symm y)).inv
  refine ⟨fun i j => h.isHermitian.apply j i, fun z hz => ?_⟩
  simpa only [quad,invMetric,dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul,
    Pi.star_apply,star_trivial,mul_assoc,mul_left_comm,mul_comm] using h.dotProduct_mulVec_pos hz

open scoped Matrix.Norms.Operator in
lemma inv_smooth (G : Background E) (a : M) :
    ContDiffOn ℝ ∞ (invMetric G.metric a) (domain E a univ) := by
  let V := Ix M
  let T := fun y => gram G.metric ((chart a).symm y) (chartBasis a ((chart a).symm y))
  let L : (V → V → ℝ) →L[ℝ] Matrix V V ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  have ht : ContDiffOn ℝ ∞ (fun y i j => T y i j) (domain E a univ) := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    exact ((G.metric.smooth _ (isOpen_extChartAt_source a) _ _
      (SymbolRules.chartFrame a i) (SymbolRules.chartFrame a j)).comp
      ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono
        (fun _ h => (domain_target h).1)) (fun _ h => (domain_target h).2.1)).contDiffOn
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  let R : Matrix V V ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ i j)
  intro y hy
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (T y) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det (T y)).mpr
      (isUnit_iff_ne_zero.mpr (gram_pos G.metric a _).det_pos.ne')
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have h : ContDiffAt ℝ ∞ (R ∘ Ring.inverse ∘ L) (fun i j => T y i j) :=
    R.contDiff.contDiffAt.comp _ (ContDiffAt.comp (f := L) _ hinv L.contDiff.contDiffAt)
  simp only [invMetric,Matrix.nonsing_inv_eq_ringInverse]
  exact h.comp_contDiffWithinAt y (ht y hy)

lemma core_sub (G : Background E) (j : Fin G.atlas.count) :
    core G.atlas j ⊆ domain E (G.atlas.center j) univ := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨x,⟨G.atlas.subordinate j h,trivial⟩,rfl⟩

lemma bounds (G : Background E) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ j, ∀ y ∈ core G.atlas j, ∀ z : X M,
      l * sq z ≤ quad (invMetric G.metric (G.atlas.center j) y) z ∧
      quad (invMetric G.metric (G.atlas.center j) y) z ≤ L * sq z := by
  let S := ⋃ j, invMetric G.metric (G.atlas.center j) '' core G.atlas j
  have hc : IsCompact S := isCompact_iUnion fun j => (core_compact G j).image_of_continuousOn
    ((inv_smooth G _).continuousOn.mono (core_sub G j))
  have hp : ∀ A ∈ S, Positive (M := M) A := by
    intro A h
    obtain ⟨j,y,_,rfl⟩ := mem_iUnion.mp h
    exact inv_pos _ _ _
  obtain ⟨l,L,hl,hL,h⟩ := elliptic_compact hc hp
  exact ⟨l,L,hl,hL,fun j y hy => h _ (mem_iUnion.mpr ⟨j,y,hy,rfl⟩)⟩

lemma cometric (g : RiemannianMetric M) (hx : x ∈ (chart a).source) (k r : Ix M) :
    ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j *
      (components a x (basis x i) k * components a x (basis x j) r) =
    invMetric g a (chart a x) k r := by
  let b (i : Ix M) := (proj M i).toLinearMap.comp
    (mfderiv M.model 𝓘(ℝ,X M) (chart a) x).toLinearMap
  let B : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => b k u * b r v)
      (by intros; rw [map_add,add_mul]) (by intros; simp [mul_assoc])
      (by intros; rw [map_add,mul_add]) (by intros; simp [mul_left_comm])
  have h (i) : components a x (chartBasis a x i) = Pi.single i 1 := by
    rw [← HeatCoordinateConnection.coord_eq a i x hx]
    exact axis_component hx i
  refine (Heat.Spectrum.realContraction g x (basis x) (chartBasis a x) B).trans ?_
  change (∑ i, ∑ j, (gram g x (chartBasis a x))⁻¹ i j *
    (components a x (chartBasis a x i) k * components a x (chartBasis a x j) r)) = _
  unfold invMetric
  rw [(chart a).left_inv hx]
  simp [h,Pi.single_apply,mul_ite]

lemma principal_eq (G : Background E) (hx : x ∈ patch E a) (ho : IsOpen U)
    (hu : x ∈ U) (hs : E.SectionOn U s) :
    Systems.principal G.metric G.conn a (invMetric G.metric a (chart a x)) s x =
      -roughLaplacian G.metric G.conn s x := by
  let W := U ∩ patch E a ∩ (chart x).source
  have hw : IsOpen W := (ho.inter (patch_open E a)).inter (isOpen_extChartAt_source x)
  have h : x ∈ W := ⟨⟨hu,hx⟩,mem_extChartAt_source x⟩
  have hs' : E.SectionOn W s := fun b j => (hs b j).mono fun _ z => ⟨z.1.1.1,z.2⟩
  have hh (i j : Ix M) := hessian G hw h (a := a) (fun _ z => z.1.2) hs'
    (Y := coordField x j) ((axis_smooth x j).mono inter_subset_right) (basis x i)
  have he (j) : coordField x j x = basis x j := extend_self _ _
  apply (E.coord a x).injective
  funext u
  simp only [Systems.principal,roughLaplacian,neg_neg,hh,he,map_sum,Finset.sum_apply,
    map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← mul_assoc]
  rw [sum_swap_four (fun i j k r => ((gram G.metric x (basis x))⁻¹ i j : K) *
    ((components a x (basis x i) k * components a x (basis x j) r : ℝ) : K) *
    E.coord a x (second G.metric G.conn a s x k r) u)]
  simp only [← Finset.sum_mul,← RCLike.ofReal_mul,← RCLike.ofReal_sum,cometric G.metric hx.1]

lemma cov_scale (D : E.Connection) (ho : IsOpen U) (hu : x ∈ U) (hs : E.SectionOn U s)
    (c : K) (v : Tangent M x) : covD D (c • s) x v = c • covD D s x v := by
  have e := D.leibniz U ho (fun _ => c) s contMDiffOn_const hs x hu v
  have hz : @id K (mfderiv M.model 𝓘(ℝ,K) (fun _ : M => c) x v) = 0 := by
    rw [mfderiv_const]; rfl
  rw [hz,zero_smul,zero_add] at e
  exact e

lemma rough_scale (g : RiemannianMetric M) (D : E.Connection) (hs : E.SectionOn univ s)
    (c : K) : roughLaplacian g D (c • s) = c • roughLaplacian g D s := by
  funext x
  have hx : x ∈ (chart x).source := mem_extChartAt_source x
  have ho : IsOpen (chart x).source := isOpen_extChartAt_source x
  have h (j) : E.SectionOn (chart x).source (bundleNabla D (coordField x j) s) :=
    D.smooth _ ho _ _ (fun a i => (hs a i).mono fun _ z => ⟨trivial,z.2⟩) (axis_smooth x j)
  have he (j) : bundleNabla D (coordField x j) (c • s) = c • bundleNabla D (coordField x j) s :=
    funext fun y => cov_scale D isOpen_univ (mem_univ y) hs c _
  have hh (j v) := cov_scale D ho hx (h j) c v
  simp only [roughLaplacian,he,hh,cov_scale D isOpen_univ (mem_univ x) hs,
    Pi.smul_apply,smul_neg,Finset.smul_sum,smul_sub,smul_comm c]

lemma formulas (G : Background E) : ∃ W : M → Correction E, ∀ a, ChartFormula G a (W a) := by
  choose Γ h using metric_law G
  exact ⟨_,fun a => formula_of_laws (frame_law G a) (h a)⟩

def gradTerm (g : RiemannianMetric M) (W : M → Correction E) (a : M) (y : X M)
    (k : Ix M) (u w : Fin E.rank) : K :=
  ∑ i, ∑ r, (invMetric g a y i r : K) * (W a).gradient i r k u w y

def valTerm (g : RiemannianMetric M) (W : M → Correction E) (a : M) (y : X M)
    (u w : Fin E.rank) : K :=
  ∑ i, ∑ r, (invMetric g a y i r : K) * (W a).value i r u w y

def drift (g : RiemannianMetric M) (W V : M → Correction E) (a : M) (y : X M)
    (k : Ix M) (u w : Fin E.rank) : K :=
  gradTerm g V a y k u w - gradTerm g W a y k u w

def reaction (g : RiemannianMetric M) (W V : M → Correction E) (a : M) (y : X M)
    (u w : Fin E.rank) : K :=
  valTerm g V a y u w - (∑ i, ∑ z, drift g W V a y i u z * (W a).firstOrder i z w y)
    - valTerm g W a y u w

def modelData (g : RiemannianMetric M) (W V : M → Correction E) : LinearData E where
  A a p := invMetric g a p.1
  B a p := drift g W V a p.1
  C a p := reaction g W V a p.1

lemma data_smooth (G : Background E) (W V : M → Correction E) (a : M)
    (hw : (W a).smooth (domain E a univ)) (hv : (V a).smooth (domain E a univ)) :
    ContDiffOn ℝ ∞ (drift G.metric W V a) (domain E a univ) ∧
    ContDiffOn ℝ ∞ (reaction G.metric W V a) (domain E a univ) := by
  have ha (i r) : ContDiffOn ℝ ∞ (fun y => (invMetric G.metric a y i r : K))
      (domain E a univ) := (RCLike.ofRealCLM (K := K)).contDiff.comp_contDiffOn
        (contDiffOn_pi.mp (contDiffOn_pi.mp (inv_smooth G a) i) r)
  have hb (k u w) : ContDiffOn ℝ ∞ (fun y => drift G.metric W V a y k u w)
      (domain E a univ) :=
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun r _ =>
      (ha i r).mul (hv.2.1 i r k u w)).sub (ContDiffOn.sum fun i _ =>
        ContDiffOn.sum fun r _ => (ha i r).mul (hw.2.1 i r k u w))
  refine ⟨contDiffOn_pi.mpr fun k => contDiffOn_pi.mpr fun u => contDiffOn_pi.mpr (hb k u),
    contDiffOn_pi.mpr fun u => contDiffOn_pi.mpr fun w => ?_⟩
  exact ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun r _ =>
    (ha i r).mul (hv.2.2 i r u w)).sub (ContDiffOn.sum fun i _ =>
      ContDiffOn.sum fun z _ => (hb i u z).mul (hw.1 i z w))).sub
        (ContDiffOn.sum fun i _ => ContDiffOn.sum fun r _ => (ha i r).mul (hw.2.2 i r u w))

lemma cost_finite (G : Background E) (W V : M → Correction E)
    (hw : ∀ a, (W a).smooth (domain E a univ)) (hv : ∀ a, (V a).smooth (domain E a univ))
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) (I : Set ℝ) :
    coefficientNorm G.atlas I α (modelData G.metric W V) < ⊤ := by
  apply ENNReal.sum_lt_top.mpr
  intro j _
  let a := G.atlas.center j
  have h := data_smooth G W V a (hw a) (hv a)
  have H {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X M → Z}
      (hf : ContDiffOn ℝ ∞ f (domain E a univ)) :=
    compact_cost (core_compact G j) (domain_open G.closed a) (core_sub G j) hf ha ha' I
  obtain ⟨h1,h2⟩ := H (inv_smooth G a)
  obtain ⟨h3,h4⟩ := H h.1
  obtain ⟨h5,h6⟩ := H h.2
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩

lemma model_at (G : Background E) (D : E.Connection) (W V : M → Correction E)
    (hw : ChartFormula G a (W a)) (hv : ChartFormula {G with conn := D} a (V a))
    (hx : x ∈ patch E a) (ho : IsOpen U) (hu : x ∈ U) (hs : E.SectionOn U s) (t : ℝ) :
    linearAt G (modelData G.metric W V) a t s x = -roughLaplacian G.metric D s x := by
  let H : Background E := {G with conn := D}
  let y := chart a x
  have hy : y ∈ domain E a univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  have hd (i) := (local_smooth G hx ho hu hs i).of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have e := hw.2 y hy s hd
  have f := hv.2 y hy s hd
  unfold Expansion at e f
  dsimp only [y] at e f
  rw [(chart a).left_inv hx.1] at e f
  refine Eq.trans ?_ (principal_eq H hx ho hu hs)
  apply (E.coord a x).injective
  funext u
  have he : E.coord a x (s x) = fun w => localField a s w (chart a x) :=
    (congrArg (fun z => E.coord a z (s z)) ((chart a).left_inv hx.1)).symm
  let A := fun i r => (invMetric G.metric a y i r : K)
  let b := fun i => drift G.metric W V a y i u
  let c := reaction G.metric W V a y u
  have alg (Q : Correction E) (B : Ix M → Fin E.rank → K) (C : Fin E.rank → K) :=
    expand_sums A B C (fun i r k w => Q.gradient i r k u w y)
      (fun i r w => Q.value i r u w y) (fun i z w => Q.firstOrder i z w y)
      (d2 (M := M) (localField a s u) y) (spatialPartial a s y) (fun w => localField a s w y)
  have h1 := alg (W a) b c
  have h2 := alg (V a) 0 0
  simp only [Pi.zero_apply,MulZeroClass.zero_mul,Finset.sum_const_zero,zero_add,add_zero] at h2
  simp only [linearAt,modelData,Systems.principal,map_add,map_sum,map_smul,
    LinearEquiv.apply_symm_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,act,
    e.1,e.2,he,H,f.2]
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [b,c,reaction,drift,valTerm,gradTerm,A,sub_add_cancel]

theorem rough_system :
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K},
    0 < M.dim → 0 < E.rank → ∀ (G : Background E) (D : E.Connection) (α T : ℝ),
    0 < α → α < 1 → 0 < T →
    ∃ (A : LinearData E) (l L : ℝ), LinearSystem G (Icc 0 T) α l L A ∧
      ∀ z : Sobolev.Field E, E.SectionOn univ z → ∀ t ∈ Icc (0 : ℝ) T, ∀ c : K,
        linearOperator G A (fun _ => c • z) t = c • (-Geometry.roughLaplacian G.metric D z) := by
  intro M K _ E _ _ G D α T ha ha' _
  obtain ⟨W,hw⟩ := formulas G
  obtain ⟨V,hv⟩ := formulas {G with conn := D}
  obtain ⟨l,L,hl,hL,hb⟩ := bounds G
  have eq {a x : M} (hx : x ∈ patch E a) {U : Set M} (ho : IsOpen U) (hu : x ∈ U)
      {s : Field E} (hs : E.SectionOn U s) (t : ℝ) :=
    model_at G D W V (hw a) (hv a) hx ho hu hs t
  have self (x : M) : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
  refine ⟨modelData G.metric W V,l,L,⟨ha,ha',hl,hL,?_,?_,?_⟩,?_⟩
  · exact cost_finite G W V (fun a => (hw a).1) (fun a => (hv a).1) ha ha' _
  · intro j p hp
    exact ⟨inv_pos _ _ _,hb j p.1 hp.1⟩
  · intro a x hx t _ s U ho hu hs
    exact (eq hx ho hu hs t).trans (eq (self x) ho hu hs t).symm
  intro z hz t _ c
  have hc : E.SectionOn univ (c • z) := E.sections.smul_mem c (show z ∈ E.sections from hz)
  rw [smul_neg,← rough_scale G.metric D hz]
  exact funext fun x => eq (self x) isOpen_univ (mem_univ x) hc t

end IndexGeometry.GEO12.Parabolic.Reference
