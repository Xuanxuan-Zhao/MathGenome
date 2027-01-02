import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.Integrated
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IntegrateUnitary

noncomputable section
namespace IndexGeometry.AN10.C04
open MeasureTheory Haar HaarIntegration Filter D11.Ch21
open scoped Topology InnerProductSpace
universe u v
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma gram {I : Type*} (x y : I → H)
-- Equal Gram matrices give equal norms on all finitely supported combinations.
    (hd : Dense (Submodule.span ℂ (Set.range x) : Set H))
    (hg : ∀ i j, ⟪y i,y j⟫_ℂ = ⟪x i,x j⟫_ℂ) :
    ∃ T : H →ₗᵢ[ℂ] H, ∀ i, T (x i) = y i := by
  let A := Finsupp.linearCombination ℂ x
  let B := Finsupp.linearCombination ℂ y
  have ha : DenseRange A := by
    change Dense (LinearMap.range A : Set H)
    unfold A
    rwa [Finsupp.range_linearCombination]
  have eq (p : I →₀ ℂ) : ‖B p‖ = ‖A p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [A,B,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,hg]
  let T := B.extendOfNorm A
  have ht (p) : T (A p) = B p :=
    LinearMap.extendOfNorm_eq ha ⟨1,fun q => by rw [one_mul, eq]⟩ p
  have hn (z) : ‖T z‖ = ‖z‖ := by
    induction z using ha.induction with
    | mem z hz => obtain ⟨p,rfl⟩ := hz; rw [ht,eq]
    | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨⟨T.toLinearMap, hn⟩,fun i => ?_⟩
  simpa [A,B] using ht (Finsupp.single i 1)

omit [CompleteSpace H] in
private lemma uniqueOn {I : Type*} {x : I → H}
    (hd : Dense (Submodule.span ℂ (Set.range x) : Set H))
    (A B : H →ₗᵢ[ℂ] H) (h : ∀ i, A (x i) = B (x i)) : A = B := by
  have e : A.toContinuousLinearMap = B.toContinuousLinearMap :=
    ContinuousLinearMap.ext_on hd (by rintro _ ⟨i,rfl⟩; exact h i)
  ext z
  exact DFunLike.congr_fun e z

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    (i : Cc G →ₗ[ℂ] ScalarLp μ 1)
    (rep : ∀ f, ⇑(i f) =ᵐ[μ] ⇑f)

private def shift (t : G) (f : Cc G) : Cc G where
  toFun s := f (t⁻¹*s)
  continuous_toFun := f.continuous.comp (continuous_const_mul _)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft t⁻¹)

include rep in
private lemma shift_eq (t : G) (f : Cc G) :
    leftTranslation μ hμ 1 t (i f) = i (shift t f) := by
  have hm : MeasurePreserving (fun x => t⁻¹ * x) μ μ :=
    ⟨(continuous_const_mul _).measurable,
      HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩
  exact Lp.ext (((leftTranslation_ae μ hμ 1 t (i f)).trans
    (hm.quasiMeasurePreserving.ae_eq_comp (rep f))).trans (rep (shift t f)).symm)

include rep in
private lemma cross (c : Cc G → Cc G → Cc G) (a : Cc G → Cc G)
    (m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1)
    (j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1) (hd : DenseRange i)
    (cv : ∀ f g s, c f g s = ∫ t, f t * g (t⁻¹ * s) ∂μ)
    (ad : ∀ f s, a f s = (delta μ s)⁻¹ • star (f s⁻¹))
    (mi : ∀ f g, m (i f) (i g) = i (c f g)) (ji : ∀ f, j (i f) = i (a f))
    (t : G) (f g : ScalarLp μ 1) :
    m (j (leftTranslation μ hμ 1 t f)) (leftTranslation μ hμ 1 t g) = m (j f) g := by
  have formula (b d : Cc G) (s : G) :
      c (a b) d s = ∫ y, star (b y) * d (y*s) ∂μ := by
    rw [cv]
    have h := (changes μ hμ (fun y => star (b y⁻¹) * d (y⁻¹*s))).2.2
    simp only [inv_inv] at h
    rw [h]
    simp only [ad, smul_mul_assoc]
  induction f using hd.induction with
  | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | mem f hf =>
    obtain ⟨b,rfl⟩ := hf
    induction g using hd.induction with
    | isClosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | mem g hg =>
      obtain ⟨d,rfl⟩ := hg
      rw [shift_eq μ hμ i rep, shift_eq μ hμ i rep,ji,ji,mi,mi]
      congr 1
      ext s : 1
      rw [formula,formula,← (changes μ hμ
        (fun y => star (shift t b y) * shift t d (y*s))).1 t]
      apply integral_congr_ae
      filter_upwards with y
      change star (b (t⁻¹*(t*y))) * d (t⁻¹*(t*y*s)) = _
      rw [mul_assoc t,inv_mul_cancel_left,inv_mul_cancel_left]


include hμ in
private lemma zeroExtension (K : Set G) [CompactSpace K] (hk : IsCompact K) :
    ∃ L : C(K,ℂ) →L[ℂ] ScalarLp μ 1, ∀ (b : C(K,ℂ)) (w : G → ℂ),
      (∀ x : K, b x = w x) → (∀ x ∉ K, w x = 0) → ⇑(L b) =ᵐ[μ] w := by
  classical
  let := (D11.Ch18.isRadon_iff_regular μ).mp hμ.2.1
  let F := fun (b : C(K,ℂ)) (x : G) => if hx : x ∈ K then b ⟨x,hx⟩ else 0
  have ms := hk.measurableSet
  have dom (b : C(K,ℂ)) : Integrable (K.indicator (fun _ => ‖b‖)) μ :=
    (integrable_indicator_iff ms).mpr (integrableOn_const hk.measure_lt_top.ne)
  have bd (b : C(K,ℂ)) (x : G) : ‖F b x‖ ≤ K.indicator (fun _ => ‖b‖) x := by
    by_cases hx : x ∈ K
    · simpa [F,hx] using b.norm_coe_le_norm ⟨x,hx⟩
    · simp [F,hx]
  have hi (b : C(K,ℂ)) : MemLp (F b) 1 μ := by
    apply memLp_one_iff_integrable.mpr
    apply (dom b).mono' _ (Eventually.of_forall (bd b))
    exact (b.continuous.measurable.dite (measurable_const (a := (0 : ℂ))) ms).aestronglyMeasurable
  let A : C(K,ℂ) →ₗ[ℂ] ScalarLp μ 1 := {
    toFun := fun b => (hi b).toLp _
    map_add' := fun b d => by
      apply Lp.ext
      filter_upwards [(hi (b+d)).coeFn_toLp, Lp.coeFn_add ((hi b).toLp _) ((hi d).toLp _),
        (hi b).coeFn_toLp,(hi d).coeFn_toLp] with x ha hb hc hd
      rw [ha,hb,Pi.add_apply,hc,hd]
      by_cases hx : x ∈ K <;> simp [F,hx]
    map_smul' := fun r b => by
      apply Lp.ext
      filter_upwards [(hi (r • b)).coeFn_toLp, Lp.coeFn_smul r ((hi b).toLp _),
        (hi b).coeFn_toLp] with x ha hb hc
      rw [ha,RingHom.id_apply,hb,Pi.smul_apply,hc]
      by_cases hx : x ∈ K <;> simp [F,hx]
  }
  have ae (b) : ⇑(A b) =ᵐ[μ] F b := (hi b).coeFn_toLp
  have bound (b) : ‖A b‖ ≤ μ.real K * ‖b‖ := by
    rw [L1.norm_eq_integral_norm, ← smul_eq_mul, ← integral_indicator_const _ ms]
    apply integral_mono_ae (L1.integrable_coeFn (A b)).norm (dom b)
    filter_upwards [ae b] with x hx
    rw [hx]
    exact bd b x
  refine ⟨A.mkContinuous _ bound,fun b w e z => (ae b).trans ?_⟩
  filter_upwards with x
  by_cases hx : x ∈ K
  · simpa [F,hx] using e ⟨x,hx⟩
  · simp [F,hx,z x hx]

-- Integrate on the compact product of supports before extending by zero to L¹.
include rep in
private lemma kernelIntegral (f g b : Cc G)
    (he : ∀ s, b s = ∫ t, f t * g (t⁻¹ * s) ∂μ)
    (D : ScalarLp μ 1 →L[ℂ] H) :
    D (i b) = ∫ t, f t • D (leftTranslation μ hμ 1 t (i g)) ∂μ := by
  let K := (fun p : G × G => p.1 * p.2) '' (tsupport f ×ˢ tsupport g)
  have hk : IsCompact K := (f.hasCompactSupport.prod g.hasCompactSupport).image
    (continuous_fst.mul continuous_snd)
  let := isCompact_iff_compactSpace.mp hk
  obtain ⟨L,hl⟩ := zeroExtension μ hμ K hk
  let W : C(G × K,ℂ) := ⟨fun p => f p.1 * g (p.1⁻¹*p.2.val),
    (f.continuous.comp continuous_fst).mul (g.continuous.comp
      (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)))⟩
  let B := W.curry
  have e (t : G) (s : K) : B t s = f t * g (t⁻¹*s.val) := rfl
  have zero (t s : G) (hs : s ∉ K) : f t * g (t⁻¹*s) = 0 := by
    by_contra h
    exact hs ⟨(t,t⁻¹*s),⟨subset_tsupport f (left_ne_zero_of_mul h),
      subset_tsupport g (right_ne_zero_of_mul h)⟩,mul_inv_cancel_left t s⟩
  have hs : HasCompactSupport B := by
    apply HasCompactSupport.intro f.hasCompactSupport
    intro t ht
    ext s
    rw [e,show f t = 0 from Classical.byContradiction fun h => ht (subset_tsupport f h),zero_mul]
    rfl
  have hi := (vectorIntegral.{u,u,0} μ hμ B B.continuous hs).1
  have hb : i b = L (∫ t, B t ∂μ) := by
    apply Lp.ext
    refine (rep b).trans (hl _ b ?_ ?_).symm
    · intro s
      rw [ContinuousMap.integral_apply hi,he]
      rfl
    · intro s h
      simp [he,fun t => zero t s h]
  have ht (t) : L (B t) = f t • leftTranslation μ hμ 1 t (i g) := by
    rw [shift_eq μ hμ i rep]
    apply Lp.ext
    refine (hl _ (fun s => f t * g (t⁻¹*s)) (e t) (zero t)).trans ?_
    filter_upwards [Lp.coeFn_smul (f t) (i (shift t g)),rep (shift t g)] with s ha hd
    rw [ha,Pi.smul_apply,hd]
    rfl
  rw [hb]
  refine ((D.comp L).integral_comp_comm hi).symm.trans ?_
  simp only [ContinuousLinearMap.comp_apply,ht,map_smul]

private lemma inverseAction (R : ScalarLp μ 1 →L[ℂ] H →L[ℂ] H)
    (hd : Dense (Submodule.span ℂ (Set.range fun p : ScalarLp μ 1 × H => R p.1 p.2) : Set H))
    (hg : ∀ t f g x y, ⟪R (leftTranslation μ hμ 1 t f) x,
      R (leftTranslation μ hμ 1 t g) y⟫_ℂ = ⟪R f x,R g y⟫_ℂ) :
    ∃ U : Haar.Spec.Representation G H, ∀ t f x,
      U.val t (R f x) = R (leftTranslation μ hμ 1 t f) x := by
  let L := leftTranslation μ hμ 1
  have one (f) : L 1 f = f := by
    apply Lp.ext
    refine (leftTranslation_ae μ hμ 1 1 f).trans ?_
    filter_upwards with x
    simp
  have mul (s t : G) (f) : L (s*t) f = L s (L t f) := by
    change Lp.compMeasurePreserving _ _ f =
      Lp.compMeasurePreserving (fun x => s⁻¹ * x) _
        (Lp.compMeasurePreserving (fun x => t⁻¹ * x) _ f)
    rw [← Lp.compMeasurePreserving_comp_apply]
    congr 2
    funext x
    simp [Function.comp, mul_assoc]
  choose T ht using fun t => gram (fun p : ScalarLp μ 1 × H => R p.1 p.2)
    (fun p => R (L t p.1) p.2) hd (fun p q => hg t p.1 q.1 p.2 q.2)
  have act (t f x) : T t (R f x) = R (L t f) x := ht t (f,x)
  have idT : T 1 = LinearIsometry.id := by
    apply uniqueOn hd
    rintro ⟨f,x⟩
    change T 1 (R f x) = R f x
    rw [act,one]
  have mult (s t) : T (s*t) = (T s).comp (T t) := by
    apply uniqueOn hd
    rintro ⟨f,x⟩
    change T (s*t) (R f x) = T s (T t (R f x))
    rw [act,act,act,mul]
  have surj (t) : Function.Surjective (T t) := by
    intro x
    refine ⟨T t⁻¹ x,?_⟩
    change ((T t).comp (T t⁻¹)) x = x
    rw [← mult,mul_inv_cancel,idT]
    rfl
  let U : UnitaryRep G H := {
    toFun := fun t => LinearIsometryEquiv.ofSurjective (T t) (surj t)
    map_one' := by
      ext x
      exact DFunLike.congr_fun idT x
    map_mul' := by
      intro s t
      ext x
      exact DFunLike.congr_fun (mult s t) x
  }
  refine ⟨⟨U,?_⟩,act⟩
  have hc : Continuous (fun p : H × G => T p.2 p.1) := by
    apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 hd _
      (fun t => (T t).isometry.lipschitzWith)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨f,y⟩,rfl⟩ := hz
      change Continuous fun t => T t (R f y)
      simp only [act]
      exact (R.continuous.comp ((Translations.leftOrbits μ hμ 1 (by simp)).2 f)).clm_apply
        continuous_const
    | zero => simp only [map_zero]; exact continuous_const
    | add x y _ _ a b => simp only [map_add]; exact a.add b
    | smul r x _ a => simp only [map_smul]; exact continuous_const.smul a
  intro x
  exact hc.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 1600000 in
theorem integrated : Spec.integrated.{u,v} := by
  classical
  intro G _ _ _ _ _ μ hμ i c a m j hd rep cv ad mi ji H _ _ _
  let B := {R : ScalarLp μ 1 →L[ℂ] H →L[ℂ] H //
        (∀ f, R (j f) = (R f).adjoint) ∧
        (∀ f g, R (m f g) = (R f).comp (R g)) ∧
        Dense (Submodule.span ℂ (Set.range fun p : ScalarLp μ 1 × H => R p.1 p.2) : Set H)}
  have forward (U : Haar.Spec.Representation G H) :
      ∃ S : B, (∀ (f : ScalarLp μ 1) ξ, Integrable (fun t => f t • U.val t ξ) μ ∧
        S.val f ξ = ∫ t, f t • U.val t ξ ∂μ) ∧
        (∀ t f ξ, U.val t (S.val f ξ) = S.val (leftTranslation μ hμ 1 t f) ξ) ∧
        (∀ f, ‖S.val f‖ ≤ ‖f‖) := by
    obtain ⟨S,hi,_,ht,hs,hm,hb,_,hdn⟩ := IntegrateUnitary.integrate μ hμ i c a m j
      hd rep cv ad mi ji U.val U.property
    exact ⟨⟨S,hs,hm,hdn⟩,hi,ht,hb⟩
  choose F hf using forward
  have inj : Function.Injective F := by
    intro U V e
    apply Subtype.ext
    apply MonoidHom.ext
    intro t
    have ht := (hf U).2.1 t
    rw [e] at ht
    have he := uniqueOn (F V).property.2.2 (U.val t).toLinearIsometry
      (V.val t).toLinearIsometry (fun p => (ht p.1 p.2).trans ((hf V).2.1 t p.1 p.2).symm)
    ext x
    exact DFunLike.congr_fun he x
  have surj : Function.Surjective F := by
    rintro ⟨R,hs,hm,hn⟩
    have pair (f g x y) : ⟪R f x,R g y⟫_ℂ = ⟪x,R (m (j f) g) y⟫_ℂ := by
      rw [hm,hs,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    obtain ⟨U,hu⟩ := inverseAction μ hμ R hn (by
      intro t f g x y
      rw [pair,pair,cross μ hμ i rep c a m j hd cv ad mi ji])
    refine ⟨U,Subtype.ext ?_⟩
    change (F U).val = R
    apply ContinuousLinearMap.ext
    intro f
    induction f using hd.induction with
    | isClosed => exact isClosed_eq (F U).val.continuous R.continuous
    | mem f h =>
      obtain ⟨b,rfl⟩ := h
      apply ContinuousLinearMap.ext_on hn
      rintro _ ⟨⟨g,x⟩,rfl⟩
      change (F U).val (i b) (R g x) = R (i b) (R g x)
      induction g using hd.induction with
      | isClosed =>
        exact isClosed_eq (((F U).val (i b)).continuous.comp (R.flip x).continuous)
          ((R (i b)).continuous.comp (R.flip x).continuous)
      | mem g hg =>
        obtain ⟨d,rfl⟩ := hg
        have h := kernelIntegral μ hμ i rep b d (c b d) (cv b d) (R.flip x)
        simp only [ContinuousLinearMap.flip_apply,← mi,hm,ContinuousLinearMap.comp_apply] at h
        rw [((hf U).1 _ _).2,h]
        apply integral_congr_ae
        filter_upwards [rep b] with t ht
        rw [ht,hu]
  exact ⟨Equiv.ofBijective F ⟨inj,surj⟩,hf⟩

end IndexGeometry.AN10.C04
