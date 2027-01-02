import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.HaarIntegration
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
namespace IndexGeometry.AN10.Convolution
open MeasureTheory Haar HaarIntegration D11.Ch21
universe u
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

private theorem zeroOff (f : Cc G) {x : G} (hx : x ∉ tsupport f) : f x = 0 :=
  Classical.byContradiction fun h => hx (subset_tsupport f h)

private def conv (h : LeftHaar μ) (f g : Cc G) : Cc G where
  toFun s := ∫ t, f t * g (t⁻¹ * s) ∂μ
  continuous_toFun := by
    let := (D11.Ch18.isRadon_iff_regular μ).mp h.2.1
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (f := fun s t => f t * g (t⁻¹ * s))
      f.hasCompactSupport
    · exact (f.continuous.comp continuous_snd |>.mul
        (g.continuous.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
    · intro s t _ ht
      rw [zeroOff f ht, zero_mul]
  hasCompactSupport' := by
    apply HasCompactSupport.intro ((f.hasCompactSupport.prod g.hasCompactSupport).image
      (continuous_fst.mul continuous_snd))
    intro s hs
    refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero _ _)
    filter_upwards with t
    by_cases ht : f t = 0
    · rw [ht, zero_mul]
    rw [zeroOff g (fun hg => hs ⟨(t,t⁻¹*s), ⟨subset_tsupport f ht,hg⟩, mul_inv_cancel_left t s⟩), mul_zero]

private def adj (h : LeftHaar μ) (f : Cc G) : Cc G where
  toFun s := (delta μ s)⁻¹ • star (f s⁻¹)
  continuous_toFun := ((ModularProperties.continuous μ h).inv₀
    (fun s => (ModularProperties.positive μ h s).ne')).smul
      (f.continuous.comp continuous_inv).star
  hasCompactSupport' := by
    apply HasCompactSupport.intro (f.hasCompactSupport.image continuous_inv)
    intro x hx
    rw [zeroOff f (fun hy => hx ⟨x⁻¹,hy,inv_inv x⟩), star_zero, smul_zero]

private lemma adj_apply (f : Cc G) (s : G) :
    adj μ hμ f s = (ModularFunction.modularFunction μ s)⁻¹ • star (f s⁻¹) := rfl

private lemma conv_apply (f g : Cc G) (s : G) :
    conv μ hμ f g s = ∫ t, f t * g (t⁻¹ * s) ∂μ := rfl

private lemma adj_adj (f : Cc G) : adj μ hμ (adj μ hμ f) = f := by
  ext s : 1
  rw [adj_apply, adj_apply, ModularProperties.map_inv μ hμ, inv_inv, inv_inv,
    star_smul, star_trivial, star_star, inv_smul_smul₀ (ModularProperties.positive μ hμ s).ne']

private lemma reverse (f g : Cc G) :
    adj μ hμ (conv μ hμ f g) = conv μ hμ (adj μ hμ g) (adj μ hμ f) := by
  ext s : 1
  rw [adj_apply, conv_apply, conv_apply, ← (changes μ hμ
    (fun t => adj μ hμ g t * adj μ hμ f (t⁻¹ * s))).1 s]
  simp only [← starRingEnd_apply, ← integral_conj, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [adj_apply, adj_apply, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
    ModularProperties.map_mul μ hμ, ModularProperties.map_inv μ hμ, inv_inv,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_rev, mul_comm _ ((ModularFunction.modularFunction μ s)⁻¹),
    mul_assoc, inv_mul_cancel₀ (ModularProperties.positive μ hμ t).ne', mul_one]
  simp [mul_comm]

private lemma kernel {E : Type*} [Zero E] (f g : Cc G) (F : G × G → E)
    (hz : ∀ x y, f y * g (y⁻¹*x) = 0 → F (x,y) = 0) : HasCompactSupport F := by
  apply HasCompactSupport.intro ((f.hasCompactSupport.prod g.hasCompactSupport).image
    ((continuous_fst.mul continuous_snd).prodMk continuous_fst))
  rintro ⟨x,y⟩ h
  apply hz
  by_cases hy : f y = 0
  · rw [hy, zero_mul]
  rw [zeroOff g (fun hg => h ⟨(y,y⁻¹*x), ⟨subset_tsupport f hy,hg⟩,
    Prod.ext (mul_inv_cancel_left y x) rfl⟩), mul_zero]

private lemma assoc (f g k : Cc G) :
    conv μ hμ (conv μ hμ f g) k = conv μ hμ f (conv μ hμ g k) := by
  ext s : 1
  let F := fun p : G × G => f p.2 * g (p.2⁻¹*p.1) * k (p.1⁻¹*s)
  have hc : Continuous F := by unfold F; fun_prop
  have hs := kernel f g F (fun x y h => by simp [F,h])
  have he := (fubini μ hμ μ hμ F hc hs).2.2.2.2
  simp only [conv_apply, ← integral_mul_const, ← integral_const_mul]
  refine he.trans (integral_congr_ae ?_)
  filter_upwards with y
  rw [← (changes μ hμ (fun x => F (x,y))).1 y]
  simp [F, mul_assoc]

private lemma mem (h : LeftHaar μ) (f : Cc G) : MemLp f 1 μ :=
  memLp_one_iff_integrable.mpr (vectorIntegral.{u,0,0} μ h f f.continuous f.hasCompactSupport).1

private def inc (h : LeftHaar μ) : Cc G →ₗ[ℂ] ScalarLp μ 1 where
  toFun f := (mem μ h f).toLp f
  map_add' f g := MemLp.toLp_add (mem μ h f) (mem μ h g)
  map_smul' r f := MemLp.toLp_const_smul r (mem μ h f)

private lemma rep (f : Cc G) : ⇑(inc μ hμ f) =ᵐ[μ] ⇑f := (mem μ hμ f).coeFn_toLp

private lemma nrm (f : Cc G) : ‖inc μ hμ f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [rep μ hμ f] with x hx
  rw [hx]

private lemma iso (f : Cc G) : ‖inc μ hμ (adj μ hμ f)‖ = ‖inc μ hμ f‖ := by
  rw [nrm, nrm]
  have he := (changes μ hμ (fun x => ‖f x⁻¹‖)).2.2
  simp only [inv_inv] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  rw [adj_apply, norm_smul, norm_star, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (ModularProperties.positive μ hμ x)), smul_eq_mul]
  
private lemma bound (f g : Cc G) :
    ‖inc μ hμ (conv μ hμ f g)‖ ≤ ‖inc μ hμ f‖ * ‖inc μ hμ g‖ := by
  let F := fun p : G × G => ‖f p.2 * g (p.2⁻¹*p.1)‖
  have hc : Continuous F := by unfold F; fun_prop
  have hs := kernel f g F (fun x y h => by exact (congrArg norm h).trans norm_zero)
  obtain ⟨_,_,hi,_,he⟩ := fubini μ hμ μ hμ F hc hs
  rw [nrm, nrm, nrm]
  refine (integral_mono (memLp_one_iff_integrable.mp (mem μ hμ _)).norm hi
    (fun x => norm_integral_le_integral_norm _)).trans_eq (he.trans ?_)
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [F, norm_mul, integral_const_mul, (changes μ hμ (fun x => ‖g x‖)).1 y⁻¹]

private lemma denseInc : DenseRange (inc μ hμ) := by
  apply (scalarDense μ hμ 1 (by simp)).mono
  rintro x ⟨f,hf⟩
  exact ⟨f,Lp.ext ((rep μ hμ f).trans hf.symm)⟩

private def invol (h : LeftHaar μ) : Cc G →ₗ⋆[ℂ] ScalarLp μ 1 where
  toFun f := inc μ h (adj μ h f)
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext s : 1
    simp [adj_apply, smul_add]
  map_smul' r f := by
    rw [← map_smul]
    congr 1
    ext s : 1
    simp [adj_apply, mul_left_comm]

private lemma intKernel (h : LeftHaar μ) (f g : Cc G) (s : G) :
    Integrable (fun t => f t * g (t⁻¹*s)) μ := by
  let := (D11.Ch18.isRadon_iff_regular μ).mp h.2.1
  exact (f.continuous.mul (g.continuous.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro f.hasCompactSupport (fun x hx => by change f x * g (x⁻¹*s) = 0; rw [zeroOff f hx, zero_mul]))

private def left (h : LeftHaar μ) (f : Cc G) : Cc G →ₗ[ℂ] ScalarLp μ 1 where
  toFun g := inc μ h (conv μ h f g)
  map_add' g k := by
    rw [← map_add]
    congr 1
    ext s : 1
    simp [conv_apply, mul_add, integral_add (intKernel μ h f g s) (intKernel μ h f k s)]
  map_smul' r g := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext s : 1
    simp [conv_apply, mul_left_comm (f _ ) r, integral_const_mul]

private lemma left_bound (f g : Cc G) :
    ‖left μ hμ f g‖ ≤ ‖inc μ hμ f‖ * ‖inc μ hμ g‖ := bound μ hμ f g

private def L (h : LeftHaar μ) (f : Cc G) := (left μ h f).extendOfNorm (inc μ h)

private lemma L_eq (f g : Cc G) :
    L μ hμ f (inc μ hμ g) = inc μ hμ (conv μ hμ f g) :=
  LinearMap.extendOfNorm_eq (f := left μ hμ f) (denseInc μ hμ) ⟨_,left_bound μ hμ f⟩ g

private lemma extL {A B : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1}
    (e : ∀ g, A (inc μ hμ g) = B (inc μ hμ g)) : A = B :=
  DFunLike.coe_injective ((denseInc μ hμ).equalizer A.continuous B.continuous (funext e))

private def prodMap (h : LeftHaar μ) :
    Cc G →ₗ[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 where
  toFun := L μ h
  map_add' f g := by
    apply extL μ h
    intro k
    rw [add_apply, L_eq, L_eq, L_eq, ← map_add]
    congr 1
    ext s : 1
    simp [conv_apply, add_mul, integral_add (intKernel μ h f k s) (intKernel μ h g k s)]
  map_smul' r f := by
    apply extL μ h
    intro k
    rw [smul_apply, L_eq, L_eq, RingHom.id_apply, ← map_smul]
    congr 1
    ext s : 1
    simp [conv_apply, mul_assoc, integral_const_mul]

private lemma prodBound (f : Cc G) : ‖prodMap μ hμ f‖ ≤ 1 * ‖inc μ hμ f‖ := by
  rw [one_mul]
  exact LinearMap.opNorm_extendOfNorm_le (f := left μ hμ f) (denseInc μ hμ)
    (norm_nonneg _) (left_bound μ hμ f)

theorem groupAlgebra : Spec.groupAlgebra.{u} := by
  intro G _ _ _ _ _ μ hμ
  let i := inc μ hμ
  have d : DenseRange i := denseInc μ hμ
  let m := (prodMap μ hμ).extendOfNorm i
  let j := (invol μ hμ).extendOfIsometry d (iso μ hμ)
  have hm (f g : Cc G) : m (i f) (i g) = i (conv μ hμ f g) := by
    unfold m
    rw [LinearMap.extendOfNorm_eq d ⟨1,prodBound μ hμ⟩]
    exact L_eq μ hμ f g
  have hj (f : Cc G) : j (i f) = i (adj μ hμ f) :=
    LinearMap.extendOfIsometry_eq _ d (iso μ hμ) f
  refine ⟨i, conv μ hμ, adj μ hμ, m, j, inferInstance, d, rep μ hμ,
    conv_apply μ hμ, adj_apply μ hμ, adj_adj μ hμ, reverse μ hμ, hm, hj, ?_, ?_,
    j.norm_map, ?_, ?_⟩
  · intro x y z
    induction x using d.induction with
    | mem x hx =>
      obtain ⟨f,rfl⟩ := hx
      induction y using d.induction with
      | mem y hy =>
        obtain ⟨g,rfl⟩ := hy
        induction z using d.induction with
        | mem z hz =>
          obtain ⟨k,rfl⟩ := hz
          rw [hm, hm, hm, hm, assoc]
        | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x y
    apply (m x).le_of_opNorm_le
    simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le (f := prodMap μ hμ)
      d 1 (prodBound μ hμ) x
  · refine d.induction ?_ (isClosed_eq (by fun_prop) continuous_id)
    rintro _ ⟨f,rfl⟩
    rw [hj, hj, adj_adj]
  · intro x y
    induction x using d.induction with
    | mem x hx =>
      obtain ⟨f,rfl⟩ := hx
      induction y using d.induction with
      | mem y hy =>
        obtain ⟨g,rfl⟩ := hy
        rw [hm, hj, hj, hj, hm, reverse]
      | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)

end IndexGeometry.AN10.Convolution
