import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Twist
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D02.Covariance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Homomorphisms

noncomputable section
namespace IndexGeometry.AN10.Twist
open MeasureTheory Covariance Haar
open scoped CStarAlgebra InnerProductSpace
universe u v w
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type*} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

abbrev convolution : Spec.convolutionType.{u,v} := Spec.convolution
abbrev involution : Spec.involutionType.{u,v} := Spec.involution
variable {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {α : System A G}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (hμ : LeftHaar μ) (p : CovariantPair α H)
    (f g : CompactlySupportedContinuousMap G A)

theorem joint : Spec.joint.{u,v} := by
  intro A _ G _ _ _ _ _ α
  exact continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun s => (StarAlgEquiv.isometry (α.val s)).lipschitzWith) α.property

private def kernel (α : System A G) (f g : CompactlySupportedContinuousMap G A)
    (x : G × G) := f x.2 * α.val x.2 (g (x.2⁻¹ * x.1))

private theorem kernel_cont (α : System A G) : Continuous (kernel α f g) :=
  (f.continuous.comp continuous_snd).mul ((joint α).comp (continuous_snd.prodMk
    (g.continuous.comp (continuous_snd.inv.mul continuous_fst))))

private theorem kernel_compact (α : System A G) : HasCompactSupport (kernel α f g) := by
  apply HasCompactSupport.intro ((f.hasCompactSupport.prod g.hasCompactSupport).image
    (show Continuous (fun x : G × G => (x.1 * x.2, x.1)) from
      (continuous_fst.mul continuous_snd).prodMk continuous_fst))
  rintro ⟨s,t⟩ hs
  by_cases ht : f t = 0
  · simp [kernel, ht]
  have hg : g (t⁻¹ * s) = 0 := by
    by_contra hn
    exact hs ⟨(t,t⁻¹ * s), ⟨subset_tsupport f ht, subset_tsupport g hn⟩, by simp⟩
  simp [kernel, hg]

theorem closed : Spec.closed.{u,v} := by
  intro A _ G _ _ _ _ _ α μ hμ f g
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  have hc := kernel_compact f g α
  constructor
  · have h : Continuous (convolution α μ f g) :=
      continuousOn_univ.mp (continuousOn_integral_of_compact_support
        (μ := μ) (f := fun s t => kernel α f g (s,t))
        (hc.image continuous_snd) (kernel_cont f g α).continuousOn (by
          intro s t _ ht
          by_contra hn
          exact ht ⟨(s,t), subset_tsupport _ hn, rfl⟩))
    refine ⟨⟨⟨_, h⟩, ?_⟩, rfl⟩
    apply HasCompactSupport.intro (hc.image continuous_fst)
    intro s hs
    have hz (t : G) : kernel α f g (s,t) = 0 := by
      by_contra hn
      exact hs ⟨(s,t), subset_tsupport _ hn, rfl⟩
    change (∫ t, kernel α f g (s,t) ∂μ) = 0
    simp only [hz, integral_zero]
  · have h : Continuous (involution α μ f) :=
      ((D11.Ch21.ModularProperties.continuous μ hμ).inv₀
        (fun s => (delta_spec μ hμ s).1.ne')).smul
          ((joint α).comp (continuous_id.prodMk (f.continuous.comp continuous_inv).star))
    refine ⟨⟨⟨_, h⟩, ?_⟩, rfl⟩
    apply HasCompactSupport.intro (f.hasCompactSupport.image continuous_inv)
    intro s hs
    have hz : f s⁻¹ = 0 := by
      by_contra hn
      exact hs ⟨s⁻¹, subset_tsupport _ hn, inv_inv _⟩
    change involution α μ f s = 0
    simp [involution, Spec.involution, hz]

private theorem bound (ξ : H) :
    ‖integrated μ hμ p f ξ‖ ≤ (∫ s, ‖f s‖ ∂μ) * ‖ξ‖ := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (Covariance.integrable μ hμ p f ξ).norm
      ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.mul_const _) ?_)
  intro s
  refine ((p.val.1 (f s)).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _)

private def op : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := integrated μ hμ p f
       map_add' := by
         intro x y
         simp only [integrated, Covariance.Spec.integrated, map_add]
         exact integral_add (Covariance.integrable μ hμ p f x) (Covariance.integrable μ hμ p f y)
       map_smul' := by
         intro c x
         simp only [integrated, Covariance.Spec.integrated, map_smul, integral_smul,
           RingHom.id_apply] } : H →ₗ[ℂ] H)
    _ (bound μ hμ p f)

private def transform : CompactlySupportedContinuousMap G A →ₗ[ℂ] (H →L[ℂ] H) where
  toFun := op μ hμ p
  map_add' := by
    intro f g
    apply ContinuousLinearMap.ext
    intro x
    change integrated μ hμ p (f + g) x = integrated μ hμ p f x + integrated μ hμ p g x
    simp only [integrated, Covariance.Spec.integrated, CompactlySupportedContinuousMap.add_apply,
      map_add, add_apply]
    exact integral_add (Covariance.integrable μ hμ p f x) (Covariance.integrable μ hμ p g x)
  map_smul' := by
    intro c f
    apply ContinuousLinearMap.ext
    intro x
    change integrated μ hμ p (c • f) x = c • integrated μ hμ p f x
    simp only [integrated, Covariance.Spec.integrated, CompactlySupportedContinuousMap.smul_apply,
      map_smul, smul_apply, integral_smul]

private theorem intertwine (s : G) (a : A) (x : H) :
    p.val.1 (α.val s a) (p.val.2.val s x) = p.val.2.val s (p.val.1 a x) := by
  rw [← p.property.2, LinearIsometryEquiv.symm_apply_apply]

private theorem star_op (h : CompactlySupportedContinuousMap G A)
    (hh : ⇑h = involution α μ f) :
    op μ hμ p h = star (op μ hμ p f) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (op μ hμ p f y) x]
  change ⟪y, integrated μ hμ p h x⟫_ℂ = starRingEnd ℂ ⟪x, integrated μ hμ p f y⟫_ℂ
  unfold integrated Covariance.Spec.integrated
  rw [← integral_inner (Covariance.integrable μ hμ p h x),
    ← integral_inner (Covariance.integrable μ hμ p f y), ← integral_conj]
  let F := fun s : G => ⟪p.val.1 (f s⁻¹) (p.val.2.val s⁻¹ y), x⟫_ℂ
  refine Eq.trans ?_ ((HaarIntegration.changes μ hμ F).2.2.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with s
    rw [hh]
    simp only [involution, Spec.involution, ← Complex.coe_smul, map_smul, smul_apply,
      inner_smul_right, smul_eq_mul]
    rw [intertwine, map_star, ContinuousLinearMap.star_eq_adjoint]
    unfold F
    rw [map_inv p.val.2.val, LinearIsometryEquiv.inv_def, ← ContinuousLinearMap.adjoint_inner_right,
      LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  · apply integral_congr_ae
    filter_upwards with s
    simp only [F, inv_inv, inner_conj_symm]

private def evalRep (x : H) : A →L[ℂ] H where
  toFun a := p.val.1 a x
  map_add' a b := by rw [map_add, add_apply]
  map_smul' c a := by rw [map_smul, smul_apply, RingHom.id_apply]
  cont := (map_continuous p.val.1).clm_apply continuous_const

private theorem mul_op (h : CompactlySupportedContinuousMap G A)
    (hh : ⇑h = convolution α μ f g) :
    op μ hμ p h = op μ hμ p f * op μ hμ p g := by
  apply ContinuousLinearMap.ext
  intro x
  let K := fun z : G × G => p.val.1 (kernel α f g z) (p.val.2.val z.1 x)
  have hK : Continuous K :=
    ((map_continuous p.val.1).comp (kernel_cont f g α)).clm_apply
      ((p.val.2.property x).comp continuous_fst)
  have hc : HasCompactSupport K := by
    apply HasCompactSupport.intro (kernel_compact f g α)
    intro z hz
    have he : kernel α f g z = 0 := by
      by_contra hn
      exact hz (subset_tsupport _ hn)
    simp [K, he]
  have hi := (HaarIntegration.fubini μ hμ μ hμ (kernel α f g)
    (kernel_cont f g α) (kernel_compact f g α)).1
  have swap := (HaarIntegration.fubini μ hμ μ hμ K hK hc).2.2.2.2
  change integrated μ hμ p h x = integrated μ hμ p f (integrated μ hμ p g x)
  unfold integrated Covariance.Spec.integrated
  refine Eq.trans ?_ (swap.trans ?_)
  · apply integral_congr_ae
    filter_upwards with s
    rw [hh]
    exact ((evalRep p (p.val.2.val s x)).integral_comp_comm (hi s)).symm
  · apply integral_congr_ae
    filter_upwards with t
    let L := (p.val.1 (f t)).comp (p.val.2.val t).toContinuousLinearEquiv.toContinuousLinearMap
    refine ((HaarIntegration.changes μ hμ (fun s => K (s,t))).1 t).symm.trans ?_
    refine Eq.trans ?_ (L.integral_comp_comm (Covariance.integrable μ hμ p g x))
    apply integral_congr_ae
    filter_upwards with r
    simp only [K, kernel, inv_mul_cancel_left, map_mul, mul_apply_eq_comp]
    change p.val.1 (f t) (p.val.1 (α.val t (g r)) (p.val.2.val t (p.val.2.val r x))) = _
    rw [intertwine]
    rfl

theorem integratedRep : Spec.integratedRep.{u,v,w} := by
  intro A _ G _ _ _ _ _ α H _ _ _ μ hμ p
  refine ⟨transform μ hμ p, fun _ _ => rfl, mul_op μ hμ p, star_op μ hμ p, ?_⟩
  intro f
  exact (op μ hμ p f).opNorm_le_bound (integral_nonneg fun _ => norm_nonneg _)
    (bound μ hμ p f)

end IndexGeometry.AN10.Twist
