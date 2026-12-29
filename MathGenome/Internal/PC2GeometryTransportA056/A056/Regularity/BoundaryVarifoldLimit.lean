import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.BoundaryVarifoldLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterTransport
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal CompactlySupported RealInnerProductSpace
namespace A056
namespace BoundaryLimit
variable {n m : ℕ} {U O s : Set (E n)} {V : Varifold U m}
  {ν : U → E n} {X : E n → E n}

def proj (v : E n) : E n →L[ℝ] E n := 1 - InnerProductSpace.rankOne ℝ v v

lemma extendTest (F : C_c(E n × G n m, ℝ)) :
    ∃ H : C(E n × E n, ℝ), ∀ x v (P : G n m), P.val = proj v → H (x,v) = F (x,P) := by
  have he := (IsClosed.isClosedEmbedding_subtypeVal (plane_closed_bounded n m).1)
  obtain ⟨g,hg⟩ := F.toContinuousMap.exists_extension
    ((IsClosedEmbedding.id (X := E n)).prodMap he)
  have hc : Continuous (proj (n := n)) := by
    exact continuous_const.sub ((InnerProductSpace.rankOne ℝ (E := E n) (F := E n)).continuous.clm_apply continuous_id)
  refine ⟨⟨fun p => g (p.1,proj p.2), g.continuous.comp
    (continuous_fst.prodMk (hc.comp continuous_snd))⟩, fun x v P hp => ?_⟩
  change g (x,proj v) = _
  rw [← hp]
  exact DFunLike.congr_fun hg (x,P)


lemma estimate (H : C(E n × E n, ℝ)) {K : Set (E n)} (hk : IsCompact K)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ u v : E n, ‖u‖ ≤ 1 → ‖v‖ = 1 →
      ‖H (x,v) - H (x,u)‖ ≤ a + C * (1 - ⟪u,v⟫) := by
  have hc := hk.prod (isCompact_closedBall (0 : E n) 1)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn H.continuous.continuousOn
  obtain ⟨d,hd,ht⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous H.continuous.continuousOn) a ha
  let C := (4 * |B| + 1) / d^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun x hx u v hu hv => ?_⟩
  have hv' : (x,v) ∈ K ×ˢ closedBall (0 : E n) 1 := ⟨hx,by simp [hv]⟩
  have hu' : (x,u) ∈ K ×ˢ closedBall (0 : E n) 1 := ⟨hx,by simpa using hu⟩
  have hi := real_inner_le_norm u v
  rw [hv,mul_one] at hi
  by_cases h : dist u v < d
  · have t := ht _ hv' _ hu' (by simpa [Prod.dist_eq,hd,dist_comm v u] using h)
    rw [dist_eq_norm] at t
    exact t.le.trans (le_add_of_nonneg_right (mul_nonneg hC.le (by linarith)))
  rw [dist_eq_norm,not_lt] at h
  have hl : d^2 ≤ 2 * (1 - ⟪u,v⟫) := by
    refine (pow_le_pow_left₀ hd.le h 2).trans ?_
    rw [norm_sub_sq_real,hv]
    nlinarith [norm_nonneg u]
  have he : C * d^2 = 4 * |B| + 1 := div_mul_cancel₀ _ (by positivity)
  apply (norm_sub_le _ _).trans
  linarith [hB _ hv', hB _ hu', le_abs_self B, mul_le_mul_of_nonneg_left hl hC.le]

lemma compactPull {K : Set (E n)} (hk : IsCompact K) (hs : K ⊆ U) :
    IsCompact (Subtype.val ⁻¹' K : Set U) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
  · exact hk
  · exact fun x hx => ⟨⟨x,hs hx⟩,rfl⟩

lemma flux (hp : IsOutwardPolar s V.weight ν) (hx : IsBVTest U X) :
    BV.action (characteristic s) X = ∫ y, ⟪X y.val,ν y⟫ ∂V.weight := by
  obtain ⟨hs,h⟩ := PerimeterTransport.cutPolar V.property.1 hp
  rw [← (PerimeterScaling.outward_iff V.property.1 hs.2.1 (GrassmannPush.weight_radon V)
    h.1 h.2.1).mp h X hx, ← BV.action_eq _ hx.2.2, ← BV.action_eq _ hx.2.2]
  exact setIntegral_congr_fun V.property.1.measurableSet fun x hy => by
    rw [PerimeterLimit.cutEq hy]


def test (V : Varifold U m) (F : C_c(E n × G n m, ℝ)) :=
  ∫ z, F (z.1.val,z.2) ∂V.val

def mass (V : Varifold U m) (b : E n → ℝ) := ∫ x, b x.val ∂V.weight

lemma intBase {g : E n → ℝ} (hg : Continuous g) (hk : HasCompactSupport g)
    (hs : tsupport g ⊆ U) : Integrable (fun x => g x.val) V.weight := by
  have := (GrassmannPush.weight_radon V).2.1
  apply (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
  exact (compactPull hk hs).of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun _ h => subset_closure h) (isClosed_tsupport g |>.preimage continuous_subtype_val))

lemma compare (hv : V.IsUnitBoundary s) (F : C_c(E n × G n m, ℝ))
    (H : C(E n × E n, ℝ)) (he : ∀ x v (P : G n m), P.val = proj v → H (x,v) = F (x,P))
    (hx : IsBVTest U X) (hu : ∀ x, ‖X x‖ ≤ 1)
    (b : C_c(E n, ℝ)) (hb : tsupport b ⊆ U) (hp : ∀ x, 0 ≤ b x)
    (h1 : EqOn b 1 (Prod.fst '' tsupport F ∪ tsupport X))
    (a C : ℝ) (hest : ∀ x ∈ tsupport b, ∀ u v : E n, ‖u‖ ≤ 1 → ‖v‖ = 1 →
      ‖H (x,v) - H (x,u)‖ ≤ a + C * (1 - ⟪u,v⟫)) :
    ‖test V F - mass V (fun x => b x * H (x,X x))‖ ≤
      a * mass V b + C * (mass V b - BV.action (characteristic s) X) := by
  obtain ⟨_,ν,T,hn,ht,hT,hmap⟩ := hv
  let f := fun x : U => F (x.val,T x)
  let g := fun x : U => b x.val * H (x.val,X x.val)
  let q := fun x : U => ⟪X x.val,ν x⟫
  have ib := intBase (V := V) b.continuous b.hasCompactSupport hb
  have ig : Integrable g V.weight := intBase (g := fun x => b x * H (x,X x))
    (b.continuous.mul (H.continuous.comp (continuous_id.prodMk hx.1.continuous)))
    b.hasCompactSupport.mul_right (tsupport_mul_subset_left.trans hb)
  have bx (x : E n) : b x • X x = X x := by
    by_cases h : X x = 0
    · simp [h]
    rw [show b x = 1 from h1 (Or.inr (subset_tsupport X h)),one_smul]
  have iq : Integrable q V.weight := by
    apply ib.mono' ((hx.1.continuous.comp continuous_subtype_val).aestronglyMeasurable.inner
      hn.1.aestronglyMeasurable)
    filter_upwards [hn.2.1] with x h
    apply (norm_inner_le_norm _ _).trans
    rw [h,mul_one,← bx x.val,norm_smul,Real.norm_of_nonneg (hp _)]
    exact mul_le_of_le_one_right (hp _) (hu _)
  have hi := (ib.const_mul a).add ((ib.sub iq).const_mul C)
  have le : ∀ᵐ x ∂V.weight, ‖f x - g x‖ ≤ a * b x.val + C * (b x.val - q x) := by
    filter_upwards [hn.2.1,hT] with x hn' hT'
    have eq : b x.val * H (x.val,ν x) = f x := by
      rw [he _ _ (T x) (ContinuousLinearMap.ext hT')]
      by_cases h : F (x.val,T x) = 0
      · simp [f,h]
      rw [show b x.val = 1 from h1 (Or.inl ⟨_,subset_tsupport F h,rfl⟩),one_mul]
    have eq' : b x.val * ⟪X x.val,ν x⟫ = q x := by rw [← real_inner_smul_left,bx]
    unfold g
    rw [← eq,← mul_sub,norm_mul,Real.norm_of_nonneg (hp _),← eq']
    by_cases h : b x.val = 0
    · simp [h]
    apply (mul_le_mul_of_nonneg_left (hest _ (subset_tsupport b h) _ _ (hu _) hn') (hp _)).trans
    exact le_of_eq (by ring)
  have mf : AEMeasurable f V.weight :=
    F.continuous.measurable.comp_aemeasurable (measurable_subtype_coe.aemeasurable.prodMk ht)
  have idiff : Integrable (fun x => f x - g x) V.weight :=
    hi.mono' (mf.aestronglyMeasurable.sub ig.aestronglyMeasurable) le
  have if' : Integrable f V.weight := by simpa only [Pi.add_def, sub_add_cancel] using idiff.add ig
  have eq : test V F = ∫ x, f x ∂V.weight := by
    unfold test
    rw [hmap]
    exact integral_map (aemeasurable_id.prodMk ht)
      (F.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).aestronglyMeasurable
  rw [eq,flux hn hx]
  have h := norm_integral_le_of_norm_le hi le
  erw [integral_sub if' ig,integral_add (ib.const_mul a) ((ib.sub iq).const_mul C),
    integral_const_mul,integral_const_mul,integral_sub ib iq] at h
  exact h


lemma finiteMass (V : Varifold U m) (hk : IsCompact (closure O)) (hs : closure O ⊆ U) :
    V.weight (Subtype.val ⁻¹' O) ≠ ⊤ := by
  have := (GrassmannPush.weight_radon V).2.1
  exact ((measure_mono (preimage_mono subset_closure)).trans_lt
    (compactPull hk hs).measure_lt_top).ne

lemma upper (V : Varifold U m) (ho : IsOpen O) (hk : IsCompact (closure O)) (hs : closure O ⊆ U)
    (b : C_c(E n, ℝ)) (hb : tsupport b ⊆ O) (h1 : ∀ x, b x ≤ 1) :
    mass V b ≤ V.weight.real (Subtype.val ⁻¹' O) := by
  have hm := ho.measurableSet.preimage (measurable_subtype_coe (p := fun x => x ∈ U))
  rw [← integral_indicator_one hm]
  apply integral_mono (intBase b.continuous b.hasCompactSupport (hb.trans (subset_closure.trans hs)))
    ((integrable_indicator_iff hm).mpr (integrableOn_const (finiteMass V hk hs)))
  intro x
  by_cases h : x.val ∈ O
  · rw [indicator_of_mem (show x ∈ Subtype.val ⁻¹' O from h)]
    exact h1 _
  rw [indicator_of_notMem (show x ∉ Subtype.val ⁻¹' O from h)]
  exact le_of_eq (notMem_tsupport_iff_eventuallyEq.mp (mt (@hb _) h) |>.eq_of_nhds)

lemma near (hv : V.IsUnitBoundary s) (ho : IsOpen O) (hk : IsCompact (closure O))
    (hs : closure O ⊆ U) {d : ℝ} (hd : 0 < d) :
    ∃ X, IsBVTest O X ∧ (∀ x, ‖X x‖ ≤ 1) ∧
      V.weight.real (Subtype.val ⁻¹' O) - BV.action (characteristic s) X < d := by
  obtain ⟨_,ν,T,⟨_,_,D,hg,he,_⟩,_⟩ := hv
  have eq : bvVariation (characteristic s) O = V.weight (Subtype.val ⁻¹' O) := by
    rw [he]
    exact (bvVariation_theorem V.property.1 hg.1).2.1 D hg |>.2.2 O ho (subset_closure.trans hs)
  by_cases h : V.weight.real (Subtype.val ⁻¹' O) < d
  · refine ⟨0,⟨contDiff_const,HasCompactSupport.zero,by simp⟩,by simp,?_⟩
    simpa [BV.action,divergence] using h
  have hl : ENNReal.ofReal (V.weight.real (Subtype.val ⁻¹' O) - d) < bvVariation (characteristic s) O := by
    rw [eq]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))).mpr
      (sub_lt_self _ hd) |>.trans_eq (ENNReal.ofReal_toReal (finiteMass V hk hs))
  unfold bvVariation at hl
  simp only [lt_iSup_iff] at hl
  obtain ⟨X,hx,hu,hlt⟩ := hl
  rw [BV.action_eq _ hx.2.2, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (sub_nonneg.mpr (le_of_not_gt h))] at hlt
  exact ⟨X,hx,hu,by linarith⟩


lemma actionConverges {u : E n → ℝ} {w : ℕ → E n → ℝ}
    (hl : TendstoL1Loc U w u) (hx : IsBVTest U X) :
    Tendsto (fun i => BV.action (w i) X) atTop (𝓝 (BV.action u X)) := by
  obtain ⟨C,hC⟩ := hx.2.1.isCompact.exists_bound_of_continuousOn
    (BV.divCont hx.1).continuousOn
  have ht := (hl.2.2 _ hx.2.1 hx.2.2).mul_const C
  rw [zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  have hi := ((hl.1 i _ hx.2.1 hx.2.2).sub (hl.2.1 _ hx.2.1 hx.2.2)).norm
  have sub : tsupport X ⊆ tsupport X := Subset.rfl
  rw [← BV.action_eq _ sub,← BV.action_eq _ sub,← integral_mul_const,
    ← integral_sub (BV.intTest (hl.1 i) hx).integrableOn (BV.intTest hl.2.1 hx).integrableOn]
  apply norm_integral_le_of_norm_le (hi.mul_const C)
  filter_upwards [ae_restrict_mem hx.2.1.isCompact.measurableSet] with x hx'
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x hx') (norm_nonneg _)

end BoundaryLimit

open BoundaryLimit in
theorem boundaryVarifoldLimit : BoundaryVarifoldLimitSpec.limit := by
  intro n m U s W t V v hv hv' exhaust hl hw F hf
  obtain ⟨O,ho,hk,hs,hc⟩ := exists_open_between_and_isCompact_closure
    (F.hasCompactSupport.isCompact.image continuous_fst) V.property.1 hf
  obtain ⟨H,he⟩ := extendTest F
  change Tendsto (fun i => test (v i) F) atTop (𝓝 (test V F))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := V.weight.real (Subtype.val ⁻¹' O)
  have hm : 0 ≤ M := measureReal_nonneg
  let a := ε / 8 / (M + 1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,hC,hest⟩ := estimate H hc ha
  obtain ⟨X,hx,hu,hnear⟩ := near hv ho hc hs (show 0 < ε / 8 / C by positivity)
  obtain ⟨b,h1,hbc,hbo,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    ((F.hasCompactSupport.isCompact.image continuous_fst).union hx.2.1.isCompact)
    ho (union_subset hk hx.2.2)
  let B : C_c(E n, ℝ) := ⟨b,hbc⟩
  let g : C_c(E n, ℝ) := ⟨⟨fun x => B x * H (x,X x),
    B.continuous.mul (H.continuous.comp (continuous_id.prodMk hx.1.continuous))⟩,
    B.hasCompactSupport.mul_right⟩
  have hsub : O ⊆ U := subset_closure.trans hs
  have hbu : tsupport B ⊆ U := hbo.trans hsub
  have hgu : tsupport g ⊆ U := tsupport_mul_subset_left.trans hbu
  have hxu : IsBVTest U X := ⟨hx.1,hx.2.1,hx.2.2.trans hsub⟩
  have hmass : mass V B ≤ M := upper V ho hc hs B hbo (fun x => (hb x).2)
  have hsmall : a * mass V B + C * (mass V B - BV.action (characteristic s) X) < ε / 4 := by
    have hA : a * (M + 1) = ε / 8 := div_mul_cancel₀ _ (by positivity)
    have hD : (M - BV.action (characteristic s) X) * C < ε / 8 :=
      (lt_div_iff₀ hC).mp hnear
    linarith [mul_le_mul_of_nonneg_left hmass ha.le,mul_le_mul_of_nonneg_left hmass hC.le]
  have hbound : ∀ {D : Set (E n)} {S : Set (E n)} {R : Varifold D m},
      R.IsUnitBoundary S → O ⊆ D →
      ‖test R F - mass R g‖ ≤ a * mass R B + C * (mass R B - BV.action (characteristic S) X) :=
    fun hR hD => BoundaryLimit.compare hR F H he ⟨hx.1,hx.2.1,hx.2.2.trans hD⟩ hu B
      (hbo.trans hD) (fun x => (hb x).1) h1 a C (fun x h => hest x (subset_closure (hbo h)))
  have h0 := (hbound hv hsub).trans_lt hsmall
  have tb : Tendsto (fun i => mass (v i) B) atTop (𝓝 (mass V B)) := hw B hbu
  have tg : Tendsto (fun i => mass (v i) g) atTop (𝓝 (mass V g)) := hw g hgu
  have te := (tb.const_mul a).add ((tb.sub (actionConverges hl hxu)).const_mul C)
  filter_upwards [exhaust _ hc hs, te.eventually (gt_mem_nhds hsmall),
    Metric.tendsto_nhds.mp tg (ε/2) (by positivity)] with i hi hi' hg
  have h2 := (hbound (hv' i) (subset_closure.trans hi)).trans_lt hi'
  rw [← dist_eq_norm] at h2 h0
  linarith [dist_triangle (test (v i) F) (mass (v i) g) (test V F),
    dist_triangle (mass (v i) g) (mass V g) (test V F), dist_comm (mass V g) (test V F)]

end A056

