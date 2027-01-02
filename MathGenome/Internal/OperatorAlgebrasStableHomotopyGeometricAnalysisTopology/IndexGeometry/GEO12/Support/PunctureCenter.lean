import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureMagnitude
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureCenter

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff InnerProductSpace Topology Manifold Matrix
namespace IndexGeometry.GEO12.YM.Puncture.Data
open Geometry Gauge CurvatureRegularityD0202 CurvatureEstimate
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : StructureGroup n} {p : Patch}

private lemma tensor_cont (p : Patch) (u v : V) :
    ContinuousOn (fun z => p.metric z u v) p.e.source := by
  classical
  let X := fun (w : V) (x : p.M) => p.push (p.e.symm x) w
  -- identify tangent fibers via the differential at the inverse point
  let Y := fun (w : V) (x : p.M) =>
    if h : x ∈ p.e.target then (p.e.right_inv h) ▸ X w x else (0 : Tangent p.M x)
  have eq (w : V) (z) (hz : z ∈ p.e.source) : Y w (p.e z) = p.push z w := by
    have aux (y : V) (e : y = z) (h : p.e y = p.e z) :
        (h ▸ p.push y w : Tangent p.M (p.e z)) = p.push z w := by subst y; rfl
    simp only [Y,dite_eq_left (p.e.map_source hz),X]
    exact aux _ (p.e.left_inv hz) _
  have sm (w : V) : VectorFieldOn p.M p.e.target (Y w) := by
    intro x hx
    have hy := p.e.map_target hx
    have t := (p.smooth.contMDiffAt (p.e.open_source.mem_nhds hy)).contMDiffAt_tangentMap
      (X := (⟨p.e.symm x,w⟩ : TangentBundle 𝓘(ℝ,V) V)) (m := ∞) (by simp)
    have c := contMDiff_vectorSpace_iff_contDiff.mpr
      (show ContDiff ℝ ∞ (fun _ : V => w) from contDiff_const)
    apply ContMDiffAt.contMDiffWithinAt
    apply (t.comp x (c.contMDiffAt.comp x
      (p.invSmooth.contMDiffAt (p.e.open_target.mem_nhds hx)))).congr_of_eventuallyEq
    filter_upwards [p.e.open_target.mem_nhds hx] with y hy'
    obtain ⟨z,hz,rfl⟩ := p.e.image_source_eq_target.symm.subset hy'
    rw [Function.comp_apply,Function.comp_apply,p.e.left_inv hz,eq w z hz]
    rfl
  apply ((p.g.smooth _ p.e.open_target _ _ (sm u) (sm v)).continuousOn.comp
    p.e.continuousOn p.e.mapsTo).congr
  intro z hz
  simp [eq _ z hz,Patch.metric]

private def form (p : Patch) (z : V) : LinearMap.BilinForm ℝ V :=
  (p.g.g (p.e z)).compl₁₂ (p.push z).toLinearMap (p.push z).toLinearMap

private lemma positive (p : Patch) {z : V} (hz : z ∈ p.e.source) (u : V) (hu : u ≠ 0) :
    0 < form p z u u := by
  apply p.g.positive
  intro h
  let l := InnerProductSpace.toDual ℝ V u
  let f := l ∘ p.e.symm
  have sf : ScalarOn p.M p.e.target f := l.contDiff.contMDiff.comp_contMDiffOn p.invSmooth
  have eq : f ∘ p.e =ᶠ[𝓝 z] l := by
    filter_upwards [p.e.open_source.mem_nhds hz] with y hy
    simp [f,p.e.left_inv hy]
  have e := p.scalar hz (p.e.open_target.mem_nhds (p.e.map_source hz)) sf u
  change p.push z u = 0 at h
  rw [inner_gradient_left,eq.fderiv_eq,l.fderiv,h,Geometry.d,map_zero] at e
  exact hu (inner_self_eq_zero.mp (show ⟪u,u⟫_ℝ = 0 from e))

private def op (p : Patch) (z : V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((InnerProductSpace.toDual ℝ V).symm.toLinearEquiv.toLinearMap.comp
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (form p z)))

private lemma pair (p : Patch) (z u v : V) :
    ⟪op p z u,v⟫_ℝ = form p z u v := by
  change InnerProductSpace.toDual ℝ V ((InnerProductSpace.toDual ℝ V).symm
    (LinearMap.toContinuousLinearMap (form p z u))) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private lemma unit_op (p : Patch) {z : V} (hz : z ∈ p.e.source) : IsUnit (op p z) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  suffices hi : Function.Injective (op p z).toLinearMap from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  by_contra hu
  have hh := positive p hz u hu
  change op p z u = 0 at h
  rw [← pair,h,inner_zero_left] at hh
  exact lt_irrefl _ hh

private def invOp (p : Patch) (z : V) := Ring.inverse (op p z)

private lemma dual (p : Patch) {z : V} (hz : z ∈ p.e.source) (u v : V) :
    p.metric z (invOp p z u) v = ⟪u,v⟫_ℝ := by
  change form p z _ _ = _
  rw [← pair]
  change ⟪(op p z * Ring.inverse (op p z)) u,v⟫_ℝ = _
  rw [Ring.mul_inverse_cancel _ (unit_op p hz)]
  rfl

private lemma inv_cont (p : Patch) : ContinuousOn (invOp p) p.e.source := by
  have c : ContinuousOn (op p) p.e.source := by
    apply continuousOn_clm_apply.mpr
    intro u
    apply (InnerProductSpace.toDual ℝ V).toHomeomorph.isInducing.continuousOn_iff.mpr
    apply continuousOn_clm_apply.mpr
    intro v
    apply (tensor_cont p u v).congr
    intro z _
    exact pair p z u v
  intro z hz
  have h : ContinuousAt Ring.inverse (op p z) := NormedRing.inverse_continuousAt (unit_op p hz).unit
  exact h.comp_continuousWithinAt (c z hz)

private lemma density_cont (p : Patch) : ContinuousOn p.density p.e.source := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let H := fun z : p.e.source => Matrix.of fun i j =>
    p.metric z.val (unitVec i) (unitVec j)
  have cH : Continuous H := continuous_matrix fun i j =>
    continuousOn_iff_continuous_domRestrict.mp (tensor_cont p (unitVec i) (unitVec j))
  exact cH.matrix_det.sqrt

private lemma density_pos (p : Patch) {z : V} (hz : z ∈ p.e.source) : 0 < p.density z :=
  Real.sqrt_pos.mpr (SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
    (form p z) (fun _ _ => p.g.symm _ _ _) (positive p hz) unitVec).det_pos

private def coeff (p : Patch) (z : V) := p.density z • invOp p z

private lemma coeff_cont (p : Patch) : ContinuousOn (coeff p) p.e.source :=
  (density_cont p).smul (inv_cont p)

private lemma elliptic_pos (p : Patch) {z : V} (hz : z ∈ p.e.source)
    (u : V) (hu : u ≠ 0) : 0 < ⟪coeff p z u,u⟫_ℝ := by
  have hn : invOp p z u ≠ 0 := by
    intro h
    have q := dual p hz u u
    rw [h,Patch.metric,map_zero,map_zero,LinearMap.zero_apply] at q
    exact hu (inner_self_eq_zero.mp q.symm)
  rw [coeff,smul_apply,real_inner_smul_left,real_inner_comm,
    ← dual p hz u (invOp p z u)]
  exact mul_pos (density_pos p hz) (positive p hz _ hn)

private lemma bounds (p : Patch) :
    ∃ a B : ℝ, 0 < a ∧ a ≤ p.R ∧ 1 ≤ B ∧
    ∀ z ∈ ball (0 : V) a, B⁻¹ ≤ p.density z ∧ p.density z ≤ B ∧ ‖coeff p z‖ ≤ B ∧
      (∀ ξ, B⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪coeff p z ξ, ξ⟫_ℝ) ∧
      ∀ r : ℝ, 0 < r → r < a → r^2 * rmNorm p.g (p.e z) ≤ B := by
  let a := p.R/2
  have ha : 0 < a := half_pos p.pos
  have ar := half_lt_self p.pos
  let K := closedBall (0 : V) a
  have ck : IsCompact K := isCompact_closedBall _ _
  have ks : K ⊆ p.e.source := by rw [p.src]; exact closedBall_subset_ball ar
  have cd := (density_cont p).mono ks
  have ca := (coeff_cont p).mono ks
  have cm : ContinuousOn (fun z => rmNorm p.g (p.e z)) K :=
    (rmNorm_continuous p.g p.e.open_target).comp (p.e.continuousOn.mono ks)
      (p.e.mapsTo.mono_left ks)
  obtain ⟨b,hb⟩ := ck.bddAbove_image
    (((cd.inv₀ (fun z hz => (density_pos p (ks hz)).ne')).sup cd).sup
      (ca.norm.sup (continuousOn_const.mul cm : ContinuousOn
        (fun z => a^2 * rmNorm p.g (p.e z)) K)))
  let S := sphere (0 : V) 1
  let q := fun x : V × V => ⟪coeff p x.1 x.2,x.2⟫_ℝ
  have cq : ContinuousOn q (K ×ˢ S) :=
    ((ca.comp continuous_fst.continuousOn (fun _ h => h.1)).clm_apply
      continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have nq : ∀ x ∈ K ×ˢ S, q x ≠ 0 := by
    intro x hx
    exact (elliptic_pos p (ks hx.1) _ (norm_pos_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hx.2]; norm_num))).ne'
  obtain ⟨b',hb'⟩ := (ck.prod (isCompact_sphere (0 : V) 1)).bddAbove_image (cq.inv₀ nq)
  let B := max 1 (max b b')
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨a,B,ha,ar.le,le_max_left _ _,?_⟩
  intro z hz
  have h : z ∈ K := ball_subset_closedBall hz
  have h1 := (hb (mem_image_of_mem _ h)).trans
    (show b ≤ B from (le_max_left _ _).trans (le_max_right _ _))
  simp only [sup_le_iff] at h1
  refine ⟨(inv_le_comm₀ bp (density_pos p (ks h))).mpr h1.1.1,h1.1.2,h1.2.1,?_,?_⟩
  · intro u
    by_cases hu : u = 0
    · simp [hu]
    let v := ‖u‖⁻¹ • u
    have hv : v ∈ S := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hu)
    have l := (hb' (mem_image_of_mem _ (show (z,v) ∈ K ×ˢ S from ⟨h,hv⟩))).trans
      (show b' ≤ B from (le_max_right _ _).trans (le_max_right _ _))
    have ev : B⁻¹ ≤ ⟪coeff p z v,v⟫_ℝ :=
      (inv_le_comm₀ bp (elliptic_pos p (ks h) v
        (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num)))).mpr l
    have e : ‖u‖ • v = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) _
    have t := mul_le_mul_of_nonneg_right ev (sq_nonneg ‖u‖)
    convert t using 1
    calc
      _ = ⟪coeff p z (‖u‖ • v),‖u‖ • v⟫_ℝ := by rw [e]
      _ = _ := by rw [map_smul,real_inner_smul_left,real_inner_smul_right]; ring
  · intro r hr ra
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le ra.le 2)
      (show 0 ≤ rmNorm p.g (p.e z) from Real.sqrt_nonneg _)).trans h1.2.2

private lemma translated (p : Patch) {c : V} {r : ℝ} (sub : ball c r ⊆ p.e.source) :
    Nonempty (Coordinates p.g (p.e '' ball c r) c r p.e p.density (coeff p)) := by
  obtain ⟨P⟩ := chartPartition (p.e 0)
  let b := p.e.restrOpen (ball c r) isOpen_ball
  have bs : b.source = ball c r := inter_eq_self_of_subset_right sub
  have bt : b.target = p.e '' ball c r := by rw [← b.image_source_eq_target,bs]; rfl
  have t := (p.e.mapsTo.mono_left sub).image_subset
  refine ⟨coordinatesOfChart b bs bt (p.inside.mono_left t)
    (p.smooth.mono sub) (p.invSmooth.mono t) ((density_cont p).mono sub)
    ((coeff_cont p).mono sub) P ?_ ?_⟩
  · intro f cf kf tf
    have sr : ball c r ⊆ ball (0 : V) p.R := sub.trans p.src.subset
    rw [p.volume_change P le_rfl ((density_cont p).mono (p.sub le_rfl)) f cf kf
      (tf.trans (image_mono sr))]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball sr
    intro z hz
    apply mul_eq_zero_of_right
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨w,hw,he⟩ := tf h
    exact hz.2 ((p.e.injOn (sub hw) (p.sub le_rfl hz.1) he) ▸ hw)
  intro u v hu hv z hz
  have m : p.e '' ball c r ∈ 𝓝 (p.e z) := by
    rw [← bt]
    exact b.open_target.mem_nhds (b.map_source (bs.symm ▸ hz))
  change ⟪(p.density z • invOp p z) (_root_.gradient (u ∘ p.e) z),
    _root_.gradient (v ∘ p.e) z⟫_ℝ = _
  rw [smul_apply,real_inner_smul_left,real_inner_comm,
    p.scalar (sub hz) m hv]
  erw [← p.duality (sub hz) m hu (invOp p z) (dual p (sub hz))]
  exact congrArg (p.density z * ·) (TensorCalculus.metricDual p.M p.g _
    (mfderiv p.M.model 𝓘(ℝ,ℝ) v (p.e z)).toLinearMap _).symm

private lemma lap_eq {M : Manifold} (g : RiemannianMetric M) {x : M}
    {u v : M → ℝ} (e : u =ᶠ[𝓝 x] v) :
    Geometry.laplacian g u x = Geometry.laplacian g v x := by
  have eg : Geometry.gradient g u =ᶠ[𝓝 x] Geometry.gradient g v := by
    filter_upwards [eventually_eventually_nhds.mpr e] with y hy
    exact congrArg (sharp g y) (funext (TensorCalculus.d_congr hy))
  have el (w : Tangent M x) : leviCivita g (Geometry.gradient g u) x w =
      leviCivita g (Geometry.gradient g v) x w := by
    have h := TensorCalculus.nabla_congr g (Geometry.extend x w) eg
    rwa [nabla,nabla,Transport.Native.extend_self] at h
  simp only [Geometry.laplacian,divergence,el]

variable (d : Data p G)

private lemma local_data {x : p.M} (hx : x ∈ p.e '' (ball 0 p.R \ {0})) :
    ∃ i, x ∈ d.U i ∧ Disjoint (d.U i) (p.M.model.boundary p.M) ∧
      d.magnitude =ᶠ[𝓝 x] size p.g (d.F i) G := by
  rw [← d.cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have s : d.U i ⊆ p.e.target := by
    apply (subset_iUnion d.U i).trans
    rw [d.cover]
    exact (p.e.mapsTo.mono_left (sdiff_subset.trans (p.sub le_rfl))).image_subset
  exact ⟨i,hi,p.inside.mono_left s,eventuallyEq_of_mem ((d.opened i).mem_nhds hi)
    (fun {y} h => d.magnitude_eq i y h)⟩

private lemma regularity {U : Set p.M} (s : U ⊆ p.e '' (ball 0 p.R \ {0})) :
    ContinuousOn d.magnitude U ∧
    ∀ δ : ℝ, 0 < δ → ScalarOn p.M U (regularize d.magnitude δ) := by
  constructor
  · intro x hx
    obtain ⟨i,hi,_,e⟩ := d.local_data (s hx)
    exact (((size_continuous p.g G (d.opened i) (d.curv i).1).continuousAt
      ((d.opened i).mem_nhds hi)).congr e.symm).continuousWithinAt
  intro δ hd x hx
  obtain ⟨i,hi,_,e⟩ := d.local_data (s hx)
  have h := regularize_smooth (d.opened i)
    (halfSquare_smooth p.g G (d.opened i) (d.potential i) (d.lie i) (d.curv i)) hd
  apply ContMDiffAt.contMDiffWithinAt
  apply (h.contMDiffAt ((d.opened i).mem_nhds hi)).congr_of_eventuallyEq
  exact e.mono fun y hy => by simp [regularize,hy]

private lemma green {M : Manifold} (g : RiemannianMetric M) {U : Set M}
    (o : IsOpen U) (bd : Disjoint U (M.model.boundary M)) (P : ChartPartition M)
    {u : M → ℝ} (hu : ScalarOn M U u) (ψ : M → ℝ) (hψ : ScalarOn M Set.univ ψ)
    (kψ : HasCompactSupport ψ) (tψ : tsupport ψ ⊆ U) :
    ∃ h : M → ℝ, Continuous h ∧ HasCompactSupport h ∧ tsupport h ⊆ tsupport ψ ∧
      Gauge.integral g P h = 0 ∧
      ∀ x ∈ U, h x = g.g x (Geometry.gradient g u x) (Geometry.gradient g ψ x) +
        ψ x * Geometry.laplacian g u x := by
  let X := ψ • Geometry.gradient g u
  have gu := gradient_smooth g o hu
  have off : ∀ x ∉ tsupport ψ, X x = 0 := fun x hx => by
    simp [X,image_eq_zero_of_notMem_tsupport hx]
  have sx : VectorFieldOn M univ X := by
    intro x _
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hx : x ∈ U
    · have sm : VectorFieldOn M U X := (hψ.mono (subset_univ U)).smul_section gu
      exact sm.contMDiffAt (o.mem_nhds hx)
    have sz : VectorFieldOn M univ (0 : TangentField M) := Bundle.contMDiffOn_zeroSection _ _
    apply (sz.contMDiffAt (isOpen_univ.mem_nhds (mem_univ x))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds
      (show x ∈ (tsupport ψ)ᶜ from fun h => hx (tψ h))] with y hy
    simp only [off y hy,Pi.zero_apply]
  have sub : tsupport (divergence g X) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (div_off g sx ((isClosed_tsupport ψ).isOpen_compl.eventually_mem hn
      |>.mono fun y hy => off y hy))
  exact ⟨divergence g X,
    continuousOn_univ.mp (divergence_smooth g isOpen_univ sx).continuousOn,
    kψ.of_isClosed_subset (isClosed_tsupport _) sub,sub,
    divergence_zero_integral g P sx kψ (Disjoint.mono_left tψ bd) off,
    fun _ hx => divergence_mul g o (hψ.mono (subset_univ _)) gu hx⟩

/-- A center estimate uniform over translated balls in the deleted neighborhood. -/
theorem center : Specs.IndexGeometry.GEO12.punctureCenter := by
  intro n G p d hi
  obtain ⟨a,B,ha,ar,hb,bounds'⟩ := bounds p
  obtain ⟨k,hk,ineq⟩ := Support.curvatureInequality G
  let L := max B (k*(B+4))
  have bl : B ≤ L := le_max_left _ _
  obtain ⟨H,hH,mv⟩ := Support.MeanValue.l2 4 (.inr rfl) L (hb.trans bl)
  let K := H / (1-(1:ℝ)/2)^2
  have kp : 0 < K := div_pos hH (by norm_num)
  refine ⟨64*K,(K⁻¹)^2,a,by positivity,by positivity,ha,?_⟩
  intro c r hr ra sub he
  rw [min_eq_left ar] at sub
  have sa : ball c r ⊆ ball 0 a := sub.trans sdiff_subset
  have sr := sa.trans (ball_subset_ball ar)
  obtain ⟨q⟩ := translated p (sr.trans (p.sub le_rfl))
  have cov : p.e '' ball c r ⊆ p.e '' (ball 0 p.R \ {0}) :=
    image_mono fun _ h => ⟨sr h,(sub h).2⟩
  obtain ⟨cf,reg⟩ := d.regularity cov
  let f := d.magnitude ∘ p.e
  have fc : ContinuousOn f (ball c r) := cf.comp (econt q) (emaps q)
  have fn : ∀ z, 0 ≤ f z := by
    intro z
    simp only [f,Function.comp_apply,magnitude]
    split
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have hp : ∀ z ∈ ball c r, 0 ≤ p.density z := fun z hz =>
    (density_pos p (p.sub le_rfl (sr hz))).le
  have small : K * Real.sqrt (∫ z in ball c r, d.energy z) < 1 := by
    rw [mul_comm,← lt_div_iff₀ kp,one_div]
    exact (Real.sqrt_lt' (by positivity)).mpr he
  rw [mul_assoc 64]
  refine weighted hr (by positivity) small fc fn ?_ c (mem_ball_self (half_pos hr))
  intro y s hs syr sy cap
  have sb := ball_subset_closedBall.trans sy
  have ab := scaled_bounds q hs sb bp bl (by
    intro w hw
    obtain ⟨l,b,n,e,m⟩ := bounds' w (sa hw)
    exact ⟨l,b,n,e,m r hr ra⟩)
  apply center_bound kp (L := L) (a := coeff p) (fun v hv iv =>
    mv 0 _ _ ab L le_rfl v hv (1/2) 1 (by norm_num) (by norm_num) le_rfl iv)
    hs sy fc q.density fn hp (hi.mono_set sr)
  intro δ hδ
  apply scalar_scaled q (u := regularize d.magnitude δ) hs sy (reg δ hδ)
    (fun _ => Real.sqrt_nonneg _) hp
  · intro w hw
    obtain ⟨i,hi',bd,e⟩ := d.local_data (cov (emaps q (sb hw)))
    have h := (ineq p.dim p.g (d.U i) (d.opened i) bd (d.A i) (d.potential i)
      (d.lie i) (d.ym i) (d.F i) (d.curv i)).2.1 δ hδ _ hi'
    have er : regularize d.magnitude δ =ᶠ[𝓝 (p.e w)] regularize (size p.g (d.F i) G) δ :=
      e.mono fun x hx => by simp [regularize,hx]
    apply scaled_lap (δ := δ) hs syr hk (Real.sqrt_nonneg _) (fn w)
      ((bounds' w (sa (sb hw))).2.2.2.2 r hr ra) (cap w hw) (le_max_right _ _)
    unfold f
    rw [Function.comp_apply,lap_eq p.g er,e.self_of_nhds]
    exact h
  · intro ψ hψ kψ tψ
    obtain ⟨h,ch,kh,th,zh,eh⟩ := green p.g (domain_open q) q.interior q.partition
      (reg δ hδ) ψ hψ kψ (tψ.trans ((emaps q).mono_left sb).image_subset)
    exact ⟨h,ch,kh,th.trans tψ,zh,eh⟩

end IndexGeometry.GEO12.YM.Puncture.Data
