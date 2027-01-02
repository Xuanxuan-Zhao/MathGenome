import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MeanApproximation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Amenability
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.Convolution
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.MeanApproximation
open MeasureTheory Filter Haar Amenability D11.Ch21
open scoped Topology ComplexOrder
open Spec (Probability)
universe u
local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    (m : X G →ₗ[ℂ] ℂ) (pos : ∀ f : X G, (∀ x, 0 ≤ f.val x) → 0 ≤ m f)
    (unit : m (Amenability.Spec.unitFunction G) = 1)
    (inv : ∀ s f, m (Amenability.Spec.translate s f) = m f)

include pos unit in
private lemma upper (f : X G) (r : ℝ) (h : ∀ x, (f.val x).re ≤ r) :
    (m f).re ≤ r := by
  let g : X G := ⟨star f.val, (show Continuous (Amenability.Spec.orbit f.val) from f.property).star⟩
  have aux (a : X G) (b : ℝ) (ha : ∀ x, (a.val x).im = 0) (hb : ∀ x, (a.val x).re ≤ b) :
      (m a).re ≤ b ∧ (m a).im = 0 := by
    have e := pos ((b : ℂ) • Amenability.Spec.unitFunction G - a) (fun x => by
      change 0 ≤ (b : ℂ) * 1 - a.val x
      simp [Complex.le_def, ha, sub_nonneg, hb])
    simpa [map_sub, map_smul, unit, Complex.le_def, sub_nonneg] using e
  have u := aux (f + g) (2*r) (fun x => by
    change (f.val x + star (f.val x)).im = 0
    simp) (fun x => by
    change (f.val x + star (f.val x)).re ≤ _
    simp
    linarith [h x])
  let a := Complex.I • (f - g)
  have v := aux a ‖a.val‖ (fun x => by
    change (Complex.I * (f.val x - star (f.val x))).im = 0
    simp) (fun x => (Complex.re_le_norm _).trans (a.val.norm_coe_le_norm x))
  simp [a] at u v
  linarith [u.1,v.2]

include pos unit in
private lemma meanBound (f : X G) : ‖m f‖ ≤ 2 * ‖f‖ := by
  have b (a : X G) := upper m pos unit a ‖a‖
    (fun x => (Complex.re_le_norm _).trans (a.val.norm_coe_le_norm x))
  have h (a : X G) : |(m a).re| ≤ ‖a‖ := by
    have hn := b (-a)
    rw [map_neg,Complex.neg_re,norm_neg] at hn
    exact abs_le.mpr ⟨by linarith, b a⟩
  have hi := h (Complex.I • f)
  rw [norm_smul,Complex.norm_I,one_mul] at hi
  rw [map_smul,smul_eq_mul,Complex.I_mul_re,abs_neg] at hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [h f])

include hμ in
private lemma ci {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : G → E) (hc : Continuous f) (hs : HasCompactSupport f) : Integrable f μ :=
  (HaarIntegration.vectorIntegral.{u,_,0} μ hμ f hc hs).1

private def left (x : G) (p : Cc G) : Cc G :=
  ⟨⟨fun t => p (x⁻¹*t), by fun_prop⟩, p.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x⁻¹)⟩

set_option backward.isDefEq.respectTransparency false in
private lemma weakLimit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : Type*} (A : P → WeakDual ℂ E) (b : WeakDual ℂ E)
    (hc : Convex ℝ (Set.range A))
    (hb : ∀ f : E, ∀ r : ℝ, (∀ p, (A p f).re < r) → (b f).re ≤ r) :
    ∃ l : Filter P, l.NeBot ∧ ∀ f, Tendsto (fun p => A p f) l (𝓝 (b f)) := by
  letI : LocallyConvexSpace ℝ (WeakDual ℂ E) := WeakBilin.locallyConvexSpace (B := topDualPairing ℂ E)
  letI : IsScalarTower ℝ ℂ (WeakDual ℂ E) := inferInstanceAs (IsScalarTower ℝ ℂ (E →L[ℂ] ℂ))
  letI : ContinuousConstSMul ℝ (WeakDual ℂ E) := WeakDual.instContinuousConstSMul ℝ
  have h : b ∈ closure (Set.range A) := by
    by_contra hn
    obtain ⟨L,r,hl,hr⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      hc.closure isClosed_closure hn
    obtain ⟨f,rfl⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℂ E) L
    exact hr.not_ge (hb f r (fun p => hl _ (subset_closure (Set.mem_range_self p))))
  refine ⟨comap A (𝓝 b), comap_neBot_iff.mpr ?_,
    tendsto_iff_forall_eval_tendsto_topDualPairing.mp tendsto_comap⟩
  intro t ht
  obtain ⟨_,ht',p,rfl⟩ := mem_closure_iff_nhds.mp h t ht
  exact ⟨p,ht'⟩

include hμ in
private lemma pairInt (p : Cc G) (f : X G) :
    Integrable (fun x => p x * f.val x) μ :=
  ci μ hμ _ (p.continuous.mul f.val.continuous) p.hasCompactSupport.mul_right

private def average (hμ : LeftHaar μ) (p : Cc G) : WeakDual ℂ (X G) :=
  let L : X G →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ x, p x * f.val x ∂μ
    map_add' := by
      intro f g
      change (∫ x, p x * (f.val x + g.val x) ∂μ) = _
      simp only [mul_add, integral_add (pairInt μ hμ p f) (pairInt μ hμ p g)]
    map_smul' := by
      intro a f
      change (∫ x, p x * (a * f.val x) ∂μ) = a * _
      simp_rw [mul_left_comm (p _) a,integral_const_mul]
  }
  StrongDual.toWeakDual (L.mkContinuous (∫ x, ‖p x‖ ∂μ) (by
    intro f
    have hi := ci μ hμ p p.continuous p.hasCompactSupport
    refine (norm_integral_le_integral_norm (fun x => p x * f.val x)).trans ?_
    rw [← integral_mul_const]
    apply integral_mono (pairInt μ hμ p f).norm (hi.norm.mul_const _)
    intro x
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.val.norm_coe_le_norm x) (norm_nonneg _)))
include hμ pos unit in
private lemma pointwise :
    ∃ l : Filter {p : Cc G // Probability μ p}, l.NeBot ∧
      ∀ f : X G, Tendsto (fun p => ∫ z, p.val z * f.val z ∂μ) l (𝓝 (m f)) := by
  let A := fun p : {p : Cc G // Probability μ p} => average μ hμ p.val
  refine weakLimit A (StrongDual.toWeakDual (m.mkContinuous 2 (meanBound m pos unit))) ?_ ?_
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
    let w := (a : ℂ) • p.val + (b : ℂ) • q.val
    have hp := ci μ hμ p.val p.val.continuous p.val.hasCompactSupport
    have hq := ci μ hμ q.val q.val.continuous q.val.hasCompactSupport
    have hw : Probability μ w := by
      constructor
      · intro x
        change 0 ≤ (a : ℂ) * p.val x + (b : ℂ) * q.val x
        exact add_nonneg (mul_nonneg (Complex.nonneg_iff.mpr ⟨ha,rfl⟩) (p.property.1 x))
          (mul_nonneg (Complex.nonneg_iff.mpr ⟨hb,rfl⟩) (q.property.1 x))
      · change (∫ x, (a : ℂ) * p.val x + (b : ℂ) * q.val x ∂μ) = 1
        rw [integral_add (hp.const_mul _) (hq.const_mul _), integral_const_mul,
          integral_const_mul,p.property.2,q.property.2,mul_one,mul_one,← Complex.ofReal_add,hab,
          Complex.ofReal_one]
    refine ⟨⟨w,hw⟩,?_⟩
    apply WeakDual.toStrongDual.injective
    apply ContinuousLinearMap.ext
    intro f
    change (∫ x, ((a : ℂ) * p.val x + (b : ℂ) * q.val x) * f.val x ∂μ) =
      a • (∫ x, p.val x * f.val x ∂μ) + b • (∫ x, q.val x * f.val x ∂μ)
    simp only [add_mul,mul_assoc, integral_add ((pairInt μ hμ p.val f).const_mul _)
      ((pairInt μ hμ q.val f).const_mul _), integral_const_mul,Complex.real_smul]
  · intro f r hr
    apply upper m pos unit
    intro x
    by_contra! hn
    obtain ⟨w,hw⟩ := Translations.cutoffs μ hμ
    have hv : {t : G | r < (f.val (x*t)).re} ∈ 𝓝 (1 : G) :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp (f.val.continuous.comp (continuous_const_mul x)))).mem_nhds
        (by simpa)
    let V := OrderDual.toDual (⟨_,hv⟩ : {s : Set G // s ∈ 𝓝 (1 : G)})
    let p := left x (w V)
    have hp : Probability μ p := by
      refine ⟨fun y => ?_, (HaarIntegration.changes μ hμ (w V)).1 x⁻¹ |>.trans (hw V).2.2⟩
      obtain ⟨a,ha,e⟩ := (hw V).2.1 (x⁻¹*y)
      change 0 ≤ w V (x⁻¹*y)
      rw [e]
      exact Complex.nonneg_iff.mpr ⟨ha,rfl⟩
    have hi := ci μ hμ p p.continuous p.hasCompactSupport
    have low : (∫ y, (p y).re * r ∂μ) ≤ ∫ y, (p y * f.val y).re ∂μ := by
      apply integral_mono (hi.re.mul_const _) (pairInt μ hμ p f).re
      intro y
      by_cases hz : p y = 0
      · simp [hz]
      have ht : r < (f.val (x*(x⁻¹*y))).re := (hw V).1 (subset_tsupport (w V) hz)
      rw [mul_inv_cancel_left] at ht
      obtain ⟨h1,h2⟩ := Complex.nonneg_iff.mp (hp.1 y)
      change (p y).re * r ≤ (p y * f.val y).re
      simp only [Complex.mul_re,← h2,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left ht.le h1
    rw [integral_mul_const, show (∫ y, (p y).re ∂μ) = (∫ y, p y ∂μ).re from integral_re hi,
      hp.2,Complex.one_re,one_mul,
      show (∫ y, (p y * f.val y).re ∂μ) = (∫ y, p y * f.val y ∂μ).re from
        integral_re (pairInt μ hμ p f)] at low
    exact (hr ⟨p,hp⟩).not_ge low

private lemma rightAE (t : G) (v : ScalarLp μ 1) (f : G → ℂ) (hf : ⇑v =ᵐ[μ] f) :
    ⇑(rightTranslation μ hμ t v) =ᵐ[μ] fun x => (delta μ t)⁻¹ • f (x*t⁻¹) := by
  have hp : QuasiMeasurePreserving (fun x => x*t⁻¹) μ μ := by
    refine ⟨(continuous_id.mul_const t⁻¹).measurable, ?_⟩
    change ModularFunction.rightTranslatedMeasure μ t ≪ μ
    rw [((ModularFunction.factor_iff_measure_eq μ t _).mp
      (ModularFunction.modularFunction_spec μ hμ t)).2]
    exact Measure.smul_absolutelyContinuous
  exact (rightTranslation_ae μ hμ t v).trans
    ((hp.ae_eq_comp hf).fun_comp (fun z => (delta μ t)⁻¹ • z))

private lemma rightMul (s t : G) (v : ScalarLp μ 1) :
    rightTranslation μ hμ (s*t) v =
      rightTranslation μ hμ t (rightTranslation μ hμ s v) := by
  apply Lp.ext
  refine (rightTranslation_ae μ hμ _ v).trans (EventuallyEq.symm ?_)
  refine (rightAE μ hμ t _ _ (rightTranslation_ae μ hμ s v)).trans ?_
  filter_upwards with x
  simp [delta,ModularProperties.map_mul μ hμ,smul_smul,mul_assoc]

private lemma testMap (ℓ : ScalarLp μ 1 →L[ℂ] ℂ) :
    ∃ T : ScalarLp μ 1 →L[ℂ] X G,
      (∀ k z, (T k).val z = ℓ (rightTranslation μ hμ z k)) ∧
      ∀ k, ‖(T k).val‖ ≤ ‖ℓ‖ * ‖k‖ := by
  let R := rightTranslation μ hμ
  have ha (t : G) (k l : ScalarLp μ 1) : R t (k+l) = R t k + R t l := by
    apply Lp.ext
    filter_upwards [rightAE μ hμ t _ _ (Lp.coeFn_add k l),Lp.coeFn_add (R t k) (R t l),
      rightTranslation_ae μ hμ t k,rightTranslation_ae μ hμ t l] with x h e hk hl
    exact h.trans (by rw [Pi.add_apply,smul_add,← hk,← hl]; exact e.symm)
  have hs (t : G) (a : ℂ) (k : ScalarLp μ 1) : R t (a • k) = a • R t k := by
    apply Lp.ext
    filter_upwards [rightAE μ hμ t _ _ (Lp.coeFn_smul a k),Lp.coeFn_smul a (R t k),
      rightTranslation_ae μ hμ t k] with x h e hk
    exact h.trans (by rw [Pi.smul_apply,smul_comm,← hk]; exact e.symm)
  have hb (k : ScalarLp μ 1) (z : G) : ‖ℓ (R z k)‖ ≤ ‖ℓ‖ * ‖k‖ := by
    have hz : R z 0 = 0 := by simpa using hs z 0 k
    have he := (Translations.rightOrbits μ hμ).1 z |>.dist_eq k 0
    change dist (R z k) (R z 0) = _ at he
    rw [hz,dist_zero_right,dist_zero_right] at he
    exact (ℓ.le_opNorm _).trans_eq (by rw [he])
  let L : ScalarLp μ 1 →ₗ[ℂ] BoundedContinuousFunction G ℂ := {
    toFun := fun k => .ofNormedAddCommGroup (fun z => ℓ (R z k))
      (ℓ.continuous.comp ((Translations.rightOrbits μ hμ).2 k)) _ (hb k)
    map_add' := by
      intro k l
      ext1 z
      change ℓ (R z (k+l)) = ℓ (R z k) + ℓ (R z l)
      rw [ha,map_add]
    map_smul' := by
      intro a k
      ext1 z
      change ℓ (R z (a • k)) = a • ℓ (R z k)
      rw [hs,map_smul]
  }
  have bound (k) : ‖L k‖ ≤ ‖ℓ‖ * ‖k‖ :=
    (BoundedContinuousFunction.norm_le (by positivity)).mpr (hb k)
  let B := L.mkContinuous ‖ℓ‖ bound
  have mem (k) : B k ∈ X G := by
    have e : Amenability.Spec.orbit (B k) = fun t => B (R t k) := by
      ext1 t
      ext1 z
      exact congrArg ℓ (rightMul μ hμ t z k)
    rw [mem_X_iff,e]
    exact B.continuous.comp ((Translations.rightOrbits μ hμ).2 k)
  exact ⟨B.codRestrict (X G) mem,fun _ _ => rfl,bound⟩

include hμ in

/- Restrict the continuous slices to a common compact set. The graph of extension by
   zero into L¹ is closed by a.e. subsequence convergence, so integrating in the
   graph identifies the pointwise and Bochner integrals without σ-finiteness. -/
private lemma kernelIntegral (K : Set G) (hk : IsCompact K)
    (F : G × G → ℂ) (hc : Continuous F)
    (v : G → ScalarLp μ 1) (hv : Continuous v)
    (ha : ∀ t, ⇑(v t) =ᵐ[μ] fun x => F (t,x))
    (hz : ∀ t x, x ∉ K → F (t,x) = 0)
    (D : Set G) (hd : IsCompact D) (hs : ∀ t, t ∉ D → ∀ x, F (t,x) = 0) :
    ⇑(∫ t, v t ∂μ) =ᵐ[μ] fun x => ∫ t, F (t,x) ∂μ := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let W : C(G, C(K,ℂ)) := ContinuousMap.curry
    ⟨fun p => F (p.1,p.2.val), hc.comp (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  let e := fun (f : C(K,ℂ)) (x : G) => if h : x ∈ K then f ⟨x,h⟩ else 0
  let S : Submodule ℝ (C(K,ℂ) × ScalarLp μ 1) := {
    carrier := {p | ⇑p.2 =ᵐ[μ] e p.1}
    zero_mem' := by
      filter_upwards [Lp.coeFn_zero ℂ 1 μ] with x hx
      change (0 : ScalarLp μ 1) x = e 0 x
      rw [hx]
      simp [e]
    add_mem' := by
      intro a b ha hb
      change ⇑a.2 =ᵐ[μ] e a.1 at ha
      change ⇑b.2 =ᵐ[μ] e b.1 at hb
      change ⇑(a.2+b.2) =ᵐ[μ] e (a.1+b.1)
      filter_upwards [Lp.coeFn_add a.2 b.2,ha,hb] with x hx h1 h2
      rw [hx,Pi.add_apply,h1,h2]
      by_cases h : x ∈ K <;> simp [e,h]
    smul_mem' := by
      intro r a ha
      change ⇑a.2 =ᵐ[μ] e a.1 at ha
      change ⇑(r • a.2) =ᵐ[μ] e (r • a.1)
      filter_upwards [Lp.coeFn_smul r a.2,ha] with x hx h1
      by_cases h : x ∈ K <;> simp [hx,h1,e,h]
  }
  have closed : IsClosed (S : Set (C(K,ℂ) × ScalarLp μ 1)) := by
    apply isSeqClosed_iff_isClosed.mp
    intro a b ha hab
    obtain ⟨n,hn,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hab.snd_nhds).exists_seq_tendsto_ae
    have he : ∀ i, ⇑(a i).2 =ᵐ[μ] e (a i).1 := ha
    change ⇑b.2 =ᵐ[μ] e b.1
    filter_upwards [ht,ae_all_iff.mpr he] with x hx hy
    have ec : Continuous (fun f : C(K,ℂ) => e f x) := by
      by_cases h : x ∈ K <;> simp [e,h] <;> fun_prop
    apply tendsto_nhds_unique hx
    exact ((ec.continuousAt.tendsto.comp hab.fst_nhds).comp hn.tendsto_atTop).congr'
      (Eventually.of_forall (fun i => (hy (n i)).symm))
  letI : CompleteSpace S := closed.completeSpace_coe
  let B : G → S := fun t => ⟨(W t,v t),by
    change ⇑(v t) =ᵐ[μ] e (W t)
    filter_upwards [ha t] with x hx
    rw [hx]
    by_cases h : x ∈ K
    · rw [show e (W t) x = _ from dite_eq_left h]
      rfl
    · simp [e,h,hz t x h]⟩
  have bi : Integrable B μ := by
    refine ci μ hμ B ((W.continuous.prodMk hv).subtype_mk _) (HasCompactSupport.intro hd ?_)
    intro t ht
    apply Subtype.ext
    apply Prod.ext
    · change W t = 0
      ext1 x
      exact hs t ht x
    · change v t = 0
      apply Lp.ext
      filter_upwards [ha t,Lp.coeFn_zero ℂ 1 μ] with x hx hy
      exact hx.trans ((hs t ht x).trans hy.symm)
  let P := (ContinuousLinearMap.fst ℝ C(K,ℂ) (ScalarLp μ 1)).comp S.subtypeL
  let Q := (ContinuousLinearMap.snd ℝ C(K,ℂ) (ScalarLp μ 1)).comp S.subtypeL
  have hp : (∫ t, W t ∂μ) = P (∫ t, B t ∂μ) := P.integral_comp_comm bi
  have hq : (∫ t, v t ∂μ) = Q (∫ t, B t ∂μ) := Q.integral_comp_comm bi
  have wi : Integrable (⇑W) μ := P.integrable_comp bi
  have he : ⇑(∫ t, v t ∂μ) =ᵐ[μ] e (∫ t, W t ∂μ) := by
    rw [hp,hq]
    exact (∫ t, B t ∂μ).property
  filter_upwards [he] with x hx
  rw [hx]
  by_cases h : x ∈ K
  · simp only [e,dite_eq_left h,ContinuousMap.integral_apply wi]
    rfl
  · simp [e,h,fun t => hz t x h]

open private rightFormula from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.Convolution

variable (i : Cc G →ₗ[ℂ] ScalarLp μ 1) (rep : ∀ f, ⇑(i f) =ᵐ[μ] ⇑f)
    (c : Cc G → Cc G → Cc G)
    (cv : ∀ f g x, c f g x = ∫ t, f t * g (t⁻¹*x) ∂μ)

include rep cv hμ in
private lemma pairConv (L : ScalarLp μ 1 →L[ℂ] ℂ) (k p : Cc G) :
    L (i (c k p)) = ∫ t, p t * L (rightTranslation μ hμ t (i k)) ∂μ := by
  let F := fun z : G × G => p z.1 * ((delta μ z.1)⁻¹ • k (z.2*z.1⁻¹))
  let v := fun t => p t • rightTranslation μ hμ t (i k)
  have hv : Continuous v := p.continuous.smul ((Translations.rightOrbits μ hμ).2 (i k))
  have hi := ci μ hμ v hv (p.hasCompactSupport.smul_right (f' := fun t => rightTranslation μ hμ t (i k)))
  have hc : Continuous F := (p.continuous.comp continuous_fst).mul
    ((((ModularProperties.continuous μ hμ).comp continuous_fst).inv₀
      (fun z => (delta_spec μ hμ z.1).1.ne')).smul
        (k.continuous.comp (continuous_snd.mul continuous_fst.inv)))
  have ha (t) : ⇑(v t) =ᵐ[μ] fun x => F (t,x) := by
    filter_upwards [Lp.coeFn_smul (p t) (rightTranslation μ hμ t (i k)),
      rightAE μ hμ t _ _ (rep k)] with x hx hy
    exact hx.trans (congrArg (fun a => p t * a) hy)
  let K := (fun z : G × G => z.1 * z.2) '' (tsupport k ×ˢ tsupport p)
  have hk : IsCompact K := (k.hasCompactSupport.prod p.hasCompactSupport).image
    (continuous_fst.mul continuous_snd)
  have hz (t x : G) (hx : x ∉ K) : F (t,x) = 0 := by
    by_cases h : p t = 0
    · simp [F,h]
    have h' : k (x*t⁻¹) = 0 := by
      by_contra hn
      exact hx ⟨(x*t⁻¹,t),⟨subset_tsupport k hn,subset_tsupport p h⟩,inv_mul_cancel_right x t⟩
    simp [F,h']
  have eq : i (c k p) = ∫ t, v t ∂μ := by
    apply Lp.ext
    have e := kernelIntegral μ hμ K hk F hc v hv ha hz _ p.hasCompactSupport
      (fun t ht x => by
        have h : p t = 0 := by by_contra hn; exact ht (subset_tsupport p hn)
        simp [F,h])
    filter_upwards [rep (c k p),e] with x hx hy
    exact hx.trans ((cv k p x).trans ((rightFormula μ hμ p k x).trans hy.symm))
  rw [eq,← L.integral_comp_comm hi]
  simp only [v,map_smul,smul_eq_mul]

include hμ in
private lemma invariantIntegral (L : ScalarLp μ 1 →L[ℂ] ℂ)
    (hL : ∀ t k, L (rightTranslation μ hμ t k) = L k)
    (g : Cc G) (hg : Probability μ g) (k : ScalarLp μ 1) :
    L k = L (Amenability.Spec.ccToLp μ hμ 1 g) * ∫ x, k x ∂μ := by
  obtain ⟨j,d,_,M,_,_,hd,r,e,_,_,_,prod,_,_,_,_,_,_,w,_,limit⟩ :=
    C04.convolution.2 μ hμ
  have eq (p q : Cc G) : L (M (j p) (j q)) = L (j p) * ∫ x, q x ∂μ := by
    rw [prod,pairConv μ hμ j r d e]
    simp only [hL,integral_mul_const,mul_comm]
  have ge : j g = Amenability.Spec.ccToLp μ hμ 1 g :=
    Lp.ext ((r g).trans (ccToLp_ae μ hμ 1 g).symm)
  rw [← ge]
  have lim (q : Cc G) : Tendsto (fun V => L (j (w V)) * ∫ x, q x ∂μ) atTop (𝓝 (L (j q))) := by
    simp_rw [← eq]
    exact L.continuous.continuousAt.tendsto.comp (limit (j q)).1
  have lg : Tendsto (fun V => L (j (w V))) atTop (𝓝 (L (j g))) := by
    simpa only [hg.2,mul_one] using lim g
  refine congrFun (hd.equalizer L.continuous
    (show Continuous (fun y : ScalarLp μ 1 => L (j g) * ∫ x, y x ∂μ) from
      continuous_const.mul continuous_integral) ?_) k
  funext q
  change L (j q) = L (j g) * ∫ x, (j q) x ∂μ
  rw [integral_congr_ae (r q)]
  haveI : NeBot (atTop : Filter (OrderDual {V : Set G // V ∈ 𝓝 (1 : G)})) := by
    refine atTop_neBot_iff.mpr ⟨⟨OrderDual.toDual ⟨Set.univ,univ_mem⟩⟩,⟨?_⟩⟩
    intro a b
    exact ⟨OrderDual.toDual ⟨_,inter_mem (OrderDual.ofDual a).property (OrderDual.ofDual b).property⟩,
      Set.inter_subset_left,Set.inter_subset_right⟩
  exact tendsto_nhds_unique (lim q) (lg.mul_const _)

include pos unit inv in
private lemma tests (ℓ : ScalarLp μ 1 →L[ℂ] ℂ) :
    ∃ T : ScalarLp μ 1 →L[ℂ] X G,
      (∀ k z, (T k).val z = ℓ (rightTranslation μ hμ z k)) ∧
      (∀ k, ‖(T k).val‖ ≤ ‖ℓ‖ * ‖k‖) ∧
      ∀ g : Cc G, Probability μ g → ∀ k : ScalarLp μ 1,
        m (T k) = m (T (Amenability.Spec.ccToLp μ hμ 1 g)) * ∫ x, k x ∂μ := by
  obtain ⟨T,ht,hb⟩ := testMap μ hμ ℓ
  refine ⟨T,ht,hb,?_⟩
  apply invariantIntegral μ hμ ((m.mkContinuous 2 (meanBound m pos unit)).comp T)
  intro t k
  have e : T (rightTranslation μ hμ t k) = Amenability.Spec.translate t (T k) := by
    apply Subtype.ext
    ext1 z
    rw [translate_apply,ht,ht,rightMul]
  exact (congrArg m e).trans (inv t (T k))

include rep cv hμ in
private lemma leftConv (g p : Cc G) (s : G) :
    leftTranslation μ hμ 1 s (i (c g p)) = i (c (left s g) p) := by
  have hp : MeasurePreserving (fun x => s⁻¹*x) μ μ :=
    ⟨(continuous_const_mul _).measurable,
      HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
  apply Lp.ext
  refine ((leftTranslation_ae μ hμ 1 s _).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (rep _))).trans ?_
  filter_upwards [rep (c (left s g) p)] with x hx
  change c g p (s⁻¹*x) = _
  rw [hx,cv,cv,← (HaarIntegration.changes μ hμ (fun t => g t * p (t⁻¹*(s⁻¹*x)))).1 s⁻¹]
  apply integral_congr_ae
  filter_upwards with t
  change g (s⁻¹*t) * _ = g (s⁻¹*t) * _
  simp [mul_assoc]


/-- A single probability filter approximates the mean and works for all smoothing
functions, translations and weak tests. -/
theorem approximation : Spec.approximation.{u} := by
  intro G _ _ _ _ _ μ hμ m pos unit inv
  constructor
  · intro ℓ k
    obtain ⟨T,ht,hb,he⟩ := tests μ hμ m pos unit inv ℓ
    exact ⟨T k,ht k,hb k,fun g hg => ⟨_,ht _,he g hg k⟩⟩
  obtain ⟨l,hl,hm⟩ := pointwise μ hμ m pos unit
  refine ⟨l,hl,hm,?_⟩
  intro c cv g hg s
  let E := fun p : {p : Cc G // Probability μ p} =>
    let v := Amenability.Spec.ccToLp μ hμ 1 (c g p.val)
    leftTranslation μ hμ 1 s v - v
  have weak (ℓ : ScalarLp μ 1 →L[ℂ] ℂ) : Tendsto (fun p => ℓ (E p)) l (𝓝 0) := by
    obtain ⟨i,_,_,_,_,_,_,rep,_⟩ := C04.convolution.2 μ hμ
    have ri (f) : Amenability.Spec.ccToLp μ hμ 1 f = i f :=
      Lp.ext ((ccToLp_ae μ hμ 1 f).trans (rep f).symm)
    obtain ⟨T,ht,_,he⟩ := tests μ hμ m pos unit inv ℓ
    have lim (k : Cc G) (hk : (∫ x, k x ∂μ) = 1) :
        Tendsto (fun p => ℓ (i (c k p.val))) l (𝓝 (m (T (i g)))) := by
      have t := hm (T (i k))
      rw [he g hg,ri,integral_congr_ae (rep k),hk,mul_one] at t
      simp only [ht] at t
      simp only [pairConv μ hμ i rep c cv]
      exact t
    have hs : (∫ x, left s g x ∂μ) = 1 :=
      ((HaarIntegration.changes μ hμ g).1 s⁻¹).trans hg.2
    have t := (lim (left s g) hs).sub (lim g hg.2)
    rw [sub_self] at t
    simpa only [E,ri,leftConv μ hμ i rep c cv,map_sub] using t
  refine ⟨weak,?_⟩
  intro ℓ
  let L : StrongDual ℝ (ScalarLp μ 1) := ℓ.comp (Complex.reCLM.compLpL 1 μ)
  have h := (Complex.continuous_re.tendsto 0).comp (weak (L.extendRCLike (𝕜 := ℂ)))
  have e (x : ScalarLp μ 1) : (L.extendRCLike (𝕜 := ℂ) x).re = L x :=
    StrongDual.re_extendRCLike_apply (𝕜 := ℂ) L x
  simp only [Function.comp_def,e,Complex.zero_re] at h
  exact h
end IndexGeometry.AN10.MeanApproximation
