import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupportDistribution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompactGeodesicControl
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GeodesicStepIdentity
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch01.CoordinateTimeChanges
import Mathlib.Analysis.Matrix.Order
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ODEDynamics.D13Unified.Ch11.Hamiltonian
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff NNReal
namespace IndexGeometry.GEO12.SupportDistribution

theorem reverseFatou_max {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    {b B : X → ℝ} (hf : ∀ k, Integrable (f k) μ) (hb : Integrable b μ) (hB : Integrable B μ)
    (hle : ∀ k, f k ≤ᵐ[μ] B)
    (hlim : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, f k x ≤ b x + ε) :
    Tendsto (fun k => ∫ x, max (f k x) (b x) ∂μ) atTop (𝓝 (∫ x, b x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |B x| + |b x|)
    · exact fun k => ((hf k).sup hb).aestronglyMeasurable
    · exact hB.abs.add hb.abs
    · intro k
      filter_upwards [hle k] with x hx
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_trans (by linarith [abs_nonneg (B x), neg_le_abs (b x)]) (le_max_right _ _)
      · exact max_le (hx.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
          ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    · filter_upwards [hlim] with x hx
      apply tendsto_order.2
      constructor
      · exact fun a ha => Eventually.of_forall fun k => ha.trans_le (le_max_right _ _)
      · intro a ha
        filter_upwards [hx ((a - b x)/2) (by linarith)] with k hk
        exact max_lt (by linarith) ha

theorem reverseFatou : Specs.IndexGeometry.GEO12.SupportDistribution.reverseFatou := by
  intro X _ μ f b B L hf hb hB hle hlim hL
  have ht := reverseFatou_max hf hb hB hle hlim
  exact le_of_tendsto_of_tendsto hL ht <| Eventually.of_forall fun k =>
    integral_mono (hf k) ((hf k).sup hb) (fun x => le_max_left _ _)

variable {m n : ℕ} {U : Set (Domain m n)} {u : Domain m n → ℝ}

local instance : (volume : Measure (Domain m n)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem ae_diff (hU : IsOpen U) (hu : LocallyLipschitzOn U u) :
    ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ u z := by
  have h : ∀ z ∈ U, ∃ W ∈ 𝓝 z, ∀ᵐ x ∂volume, x ∈ W → DifferentiableAt ℝ u x := by
    intro z hz
    obtain ⟨C, W, hw, hl⟩ := hu hz
    rw [hU.nhdsWithin_eq hz] at hw
    refine ⟨interior W, interior_mem_nhds.mpr hw, ?_⟩
    filter_upwards [hl.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx
    exact fun hxi => (hx (interior_subset hxi)).differentiableAt (mem_interior_iff_mem_nhds.mp hxi)
  choose! W hw hd using h
  obtain ⟨t, ht, htu, hc⟩ := (IsLindelof.of_coe (s := U)).elim_nhds_subcover W hw
  rw [ae_restrict_iff' hU.measurableSet]
  filter_upwards [(ae_ball_iff ht).mpr (fun i hi => hd i (htu i hi))] with x hx
  intro hxu
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hc hxu)
  exact hx i hi hi'

theorem test_global (hU : IsOpen U) (hu : test U u) : ∃ C, LipschitzWith C u := by
  have hl : LocallyLipschitz u := by
    intro x
    by_cases hx : x ∈ U
    · simpa only [hU.nhdsWithin_eq hx] using hu.2.2 hx
    · have hh := notMem_tsupport_iff_eventuallyEq.mp (mt (@hu.2.1 x) hx)
      refine ⟨0, {y | u y = 0}, hh, ?_⟩
      intro y hy z hz
      rw [show u y = 0 from hy, show u z = 0 from hz, edist_self]
      exact bot_le
  have hc : IsCompact (tsupport u) := hu.1
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn hl.continuous.continuousOn
  obtain ⟨R, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isBounded
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Domain m n) (R+1)) hl.locallyLipschitzOn
  let C := max L B.toNNReal
  have aux : ∀ x y, u x ≠ 0 → dist (u x) (u y) ≤ (C : ℝ) * dist x y := by
    intro x y hx
    have hx' := subset_tsupport u hx
    have hxr : dist x 0 ≤ R := hr hx'
    by_cases hy : y ∈ Metric.closedBall (0 : Domain m n) (R+1)
    · exact (hL.dist_le_mul x (Metric.mem_closedBall.mpr (by linarith)) y hy).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
    · have hy' : R+1 < dist y 0 := lt_of_not_ge hy
      have h0 : u y = 0 := by
        by_contra hne
        have : dist y 0 ≤ R := hr (subset_tsupport u hne)
        linarith
      rw [h0, dist_zero_right]
      have he : 1 ≤ dist x y := by linarith [dist_triangle y x 0, dist_comm x y]
      exact (hb x hx').trans <| (Real.le_coe_toNNReal _).trans <|
        (NNReal.coe_le_coe.mpr (le_max_right L B.toNNReal)).trans
          (le_mul_of_one_le_right (NNReal.coe_nonneg C) he)
  refine ⟨C, lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  by_cases hx : u x = 0
  · by_cases hy : u y = 0
    · rw [hx,hy,dist_self]
      positivity
    · rw [dist_comm,dist_comm x]
      exact aux y x hy
  exact aux x y hx

theorem weak_zero (hU : IsOpen U) (hu : test U u) (v : Domain m n) :
    (∫ z in U, fderiv ℝ u z v) = 0 := by
  obtain ⟨C, hl⟩ := test_global hU hu
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have he := (LipschitzWith.const (α := Domain m n) (1 : ℝ)).integral_lineDeriv_mul_eq
      (μ := volume) hl hu.1 (-v)
    have hz : ∀ x : Domain m n, lineDeriv ℝ (fun _ => (1 : ℝ)) x (-v) = 0 := by
      intro x
      rw [(differentiableAt_const _).lineDeriv_eq_fderiv]
      simp
    simp only [hz, zero_mul, integral_zero, neg_neg, mul_one] at he
    refine Eq.trans (integral_congr_ae ?_) he.symm
    filter_upwards [hl.ae_differentiableAt (μ := volume)] with x hx
    exact hx.lineDeriv_eq_fderiv.symm
  · intro x hx
    rw [(notMem_tsupport_iff_eventuallyEq.mp (mt (@hu.2.1 x) hx)).fderiv_eq]
    simp

theorem chain : Specs.IndexGeometry.GEO12.SupportDistribution.chain := by
  intro m n U hU u hu φ hφ F hF h
  have ht : test U h := by
    refine ⟨hφ.1.mul_left (f := F ∘ u), tsupport_mul_subset_right.trans hφ.2.1,
      locallyLipschitzOn_iff_restrict.mpr ?_⟩
    have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
    exact hm.locallyLipschitz.comp ((hF.locallyLipschitz.comp hu.restrict).prodMk hφ.2.2.restrict)
  refine ⟨ht, ?_, weak_zero hU ht⟩
  filter_upwards [ae_diff hU hu, ae_diff hU hφ.2.2] with z hz hp
  refine ⟨hz, hp, ?_⟩
  have hd := (((hF.differentiable one_ne_zero (u z)).hasDerivAt.comp_hasFDerivAt z
    hz.hasFDerivAt).mul hp.hasFDerivAt)
  rw [add_comm, mul_comm (deriv F _), mul_smul]
  exact hd

theorem dx_slice {z : Domain m n} (hu : DifferentiableAt ℝ u z) (i : Fin n) :
    dx (slice u z.1) z.2 i = fderiv ℝ u z (0, e i) := by
  have h := HasFDerivAt.comp (f := fun y : V n => (z.1,y)) z.2 hu.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  exact congrArg (fun L : V n →L[ℝ] ℝ => L (e i)) h.fderiv

theorem pairing_chain (g : MetricField m n) (hU : IsOpen U) (hu : LocallyLipschitzOn U u)
    {φ} (hφ : test U φ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    ∀ᵐ z ∂volume.restrict U,
    pairing g u (fun x => F (u x) * φ x) z =
      deriv F (u z) * φ z * pairing g u u z + F (u z) * pairing g u φ z := by
  filter_upwards [(chain U hU u hu φ hφ F hF).2.1] with z hz
  obtain ⟨h1,h2,h3⟩ := hz
  unfold pairing
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [dx_slice h3.differentiableAt, dx_slice h1, dx_slice h1, dx_slice h2, h3.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

section Reversal
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {R : X → X}

/-- Reversing a segment exchanges the two endpoint evaluations. -/
theorem exchange (hr : Function.Involutive R) (hp : MeasurePreserving R μ μ)
    (f h : X → ℝ) :
    (∫ x, h x * f (R x) ∂μ) = ∫ x, f x * h (R x) ∂μ := by
  have he : MeasurableEmbedding R :=
    (MeasurableEquiv.ofInvolutive R hr hp.measurable).measurableEmbedding
  simpa only [hr _, mul_comm] using hp.integral_comp he (fun x => f x * h (R x))

/-- Symmetrization only requires first differences of the two Lipschitz functions. -/
theorem difference_pairing (hr : Function.Involutive R) (hp : MeasurePreserving R μ μ)
    (f h : X → ℝ) (hi : Integrable (fun x => h x * (f (R x) - f x)) μ) :
    2 * (∫ x, h x * (f (R x) - f x) ∂μ) =
      -(∫ x, (h (R x) - h x) * (f (R x) - f x) ∂μ) := by
  have he : MeasurableEmbedding R :=
    (MeasurableEquiv.ofInvolutive R hr hp.measurable).measurableEmbedding
  let H := fun x => h x * (f (R x) - f x)
  change 2 * (∫ x, H x ∂μ) = _
  rw [two_mul, ← integral_neg]
  conv_lhs => rhs; rw [← hp.integral_comp he H]
  have hi₁ : Integrable H μ := hi
  have hi₂ : Integrable (fun x => H (R x)) μ := hp.integrable_comp_of_integrable hi₁
  rw [← integral_add hi₁ hi₂]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [H, hr x]
  ring
end Reversal

theorem touching_derivative {z : Domain m n} {f : V n → ℝ}
    (hu : DifferentiableAt ℝ u z) (ht : touches u z f) (hf : DifferentiableAt ℝ f z.2) :
    fderiv ℝ f z.2 = fderiv ℝ (slice u z.1) z.2 := by
  have hmin : IsLocalMin (f - slice u z.1) z.2 := by
    filter_upwards [ht.2] with y hy
    simp only [Pi.sub_apply, ht.1]
    change u z - u z ≤ _
    rw [sub_self]
    exact sub_nonneg.mpr hy
  have hd := HasFDerivAt.comp (f := fun y : V n => (z.1,y)) z.2 hu.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  exact sub_eq_zero.mp ((fderiv_sub hf (show DifferentiableAt ℝ (slice u z.1) z.2 from
    hd.differentiableAt)).symm.trans hmin.fderiv_eq_zero)

theorem geodesic_difference {z : Domain m n} {v : V n} {g : MetricField m n} {P : Flow m n}
    (hp : P z v 0 = (z.2,v)) (hs : spray U g P z v 0) (hu : DifferentiableAt ℝ u z) :
    Tendsto (fun r : ℝ => r⁻¹ * (u (z.1,(P z v r).1) - u z)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ u z (0,v))) := by
  have h₁ : HasDerivAt (fun r => (P z v r).1) v 0 := by
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := P z v 0)).comp_hasDerivAt 0 hs.2
    simp only [hp] at hh
    exact hh
  have h₂ := (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 (P z v 0).1).comp_hasDerivAt 0 h₁
  have h₃ := hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₂ (by simp [hp])
  have ht := h₃.tendsto_slope_zero_right
  simp only [Function.comp_apply, zero_add, hp, smul_eq_mul, ContinuousLinearMap.inr_apply, Prod.mk.eta] at ht
  exact ht


/-- Local upper barriers suffice even if their radii shrink with the contact point. -/
theorem midpoint_barrier {w : ℝ → ℝ} {r B : ℝ} (hr : 0 < r)
    (hw : ContinuousOn w (Icc (-r) r))
    (hb : ∀ t ∈ Ioo (-r) r, ∃ f : ℝ → ℝ, f t = w t ∧
      ∀ᶠ s in 𝓝 t, w s ≤ f s ∧ DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧ deriv (deriv f) s < 2 * B) :
    w r + w (-r) - 2 * w 0 ≤ 2 * B * r^2 := by
  let a := (w r - w (-r)) / (2 * r)
  let F := fun s => w s - B * s^2 - a * s
  have hc : ContinuousOn F (Icc (-r) r) := by unfold F; fun_prop
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, by constructor <;> linarith⟩ hc
  have h0 : F t ≤ F 0 := hm (show (0 : ℝ) ∈ Icc (-r) r by constructor <;> linarith)
  have ha : a * (2*r) = w r - w (-r) := div_mul_cancel₀ _ (by positivity)
  by_contra! h
  have hi : t ∈ Ioo (-r) r := by
    constructor
    · exact ht.1.lt_of_ne fun he => by rw [← he] at h0; unfold F at h0; linarith
    · exact ht.2.lt_of_ne fun he => by rw [he] at h0; unfold F at h0; linarith
  obtain ⟨f, he, hf⟩ := hb t hi
  let G := fun s => f s - B * s^2 - a * s
  have hd : ∀ᶠ s in 𝓝 t, deriv G s = deriv f s - B * (2 * s) - a := by
    filter_upwards [hf] with s hs
    have hq := ((hs.2.1.hasDerivAt.fun_sub (((hasDerivAt_id' s).pow 2).const_mul B)).fun_sub
      ((hasDerivAt_id' s).const_mul a))
    simpa [G] using hq.deriv
  have hall : ∀ᶠ s in 𝓝 t, G t ≤ G s ∧ ContinuousAt G s ∧ deriv (deriv G) s < 0 := by
    filter_upwards [hf, eventually_eventually_nhds.mpr hd, Ioo_mem_nhds hi.1 hi.2] with s hs heq hs'
    refine ⟨?_, ?_, ?_⟩
    · have hle : F t ≤ F s := hm (Ioo_subset_Icc_self hs')
      unfold F at hle
      unfold G
      rw [he]
      linarith [hs.1]
    · have := hs.2.1.continuousAt
      unfold G
      fun_prop
    · have hh : deriv G =ᶠ[𝓝 s] fun y => deriv f y - B * (2 * y) - a := heq
      rw [hh.deriv_eq]
      have hdiff := hs.2.2.1
      rw [((hdiff.hasDerivAt.fun_sub (((hasDerivAt_id' s).const_mul 2).const_mul B)).sub_const a).deriv]
      linarith [hs.2.2.2]
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hall
  have hg : StrictConcaveOn ℝ (Metric.ball t δ) G :=
    strictConcaveOn_of_deriv2_neg' (convex_ball _ _)
      (fun x hx => (hsub hx).2.1.continuousWithinAt) (fun x hx => (hsub hx).2.2)
  have h₁ : t - δ/2 ∈ Metric.ball t δ := by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have h₂ : t + δ/2 ∈ Metric.ball t δ := by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hh := @hg.2 _ h₁ _ h₂ (by linarith) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (1:ℝ)/2 * (t - δ/2) + 1/2 * (t + δ/2) = t by ring] at hh
  linarith [(hsub h₁).1, (hsub h₂).1]

theorem expand_derivative (f : V n → ℝ) (x v : V n) :
    fderiv ℝ f x v = ∑ i, v i * dx f x i := by
  have he : ∑ i, v i • e i = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, e] using (Pi.basisFun ℝ (Fin n)).sum_repr v
  calc
    _ = fderiv ℝ f x (∑ i, v i • e i) := by rw [he]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, dx]

def alongHess (f : V n → ℝ) (x v a : V n) :=
  ∑ j, (a j * dx f x j + v j * ∑ i, v i * dx (fun y => dx f y j) x i)

theorem along_second {f : V n → ℝ} {c v : ℝ → V n} {s : ℝ} {a : V n}
    (hc : ∀ᶠ t in 𝓝 s, HasDerivAt c (v t) t)
    (hv : HasDerivAt v a s) (hf : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 f (c t)) :
    HasDerivAt (deriv (f ∘ c)) (alongHess f (c s) (v s) a) s := by
  have he : deriv (f ∘ c) =ᶠ[𝓝 s] fun t => ∑ j, v t j * dx f (c t) j := by
    filter_upwards [hc,hf] with t ht hft
    rw [((hft.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ht).deriv,
      expand_derivative]
  apply he.hasDerivAt_iff.mpr
  unfold alongHess
  apply HasDerivAt.fun_sum
  intro j _
  have hd : ContDiffAt ℝ 1 (fun y => dx f y j) (c s) :=
    (hf.self_of_nhds.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hd' := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hc.self_of_nhds
  rw [expand_derivative] at hd'
  exact ((hasDerivAt_pi.mp hv) j).mul hd'

theorem along_bound {f : V n → ℝ} {x v : V n} {C D : ℝ}
    (hb : ∀ i j, |dx (fun y => dx f y j) x i| ≤ C)
    (hv : ‖v‖ ≤ D) :
    alongHess f x v 0 ≤ n * (D * (n * (D * |C|))) := by
  have hd := (norm_nonneg _).trans hv
  have h : ∀ i, |v i| ≤ D := fun i => by simpa using (norm_le_pi_norm v i).trans hv
  unfold alongHess
  simp only [Pi.zero_apply, zero_mul, zero_add]
  calc
    _ ≤ ∑ _j : Fin n, D * (∑ _i : Fin n, D * |C|) := by
      apply Finset.sum_le_sum
      intro j _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      apply mul_le_mul (h j) _ (abs_nonneg _) hd
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (h i) ((hb i j).trans (le_abs_self C)) (abs_nonneg _) hd
    _ = _ := by simp

theorem compact_uniform {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {P : X → ℝ → ℝ → Prop}
    (mono : ∀ x r R B C, 0 < r → r ≤ R → B ≤ C → P x R B → P x r C)
    (loc : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∃ R > 0, ∃ B, ∀ y ∈ W, P y R B) :
    ∃ R > 0, ∃ B, ∀ y ∈ K, P y R B := by
  apply hK.induction_on (p := fun S => ∃ R > 0, ∃ B, ∀ y ∈ S, P y R B)
  · exact ⟨1,one_pos,0,by simp⟩
  · rintro S T h ⟨R,hr,B,hb⟩
    exact ⟨R,hr,B,fun y hy => hb y (h hy)⟩
  · rintro S T ⟨r,hr,b,hb⟩ ⟨s,hs,c,hc⟩
    have hp := lt_min hr hs
    refine ⟨min r s,hp,max b c,fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact mono y _ _ _ _ hp (min_le_left _ _) (le_max_left _ _) (hb y hy)
    · exact mono y _ _ _ _ hp (min_le_right _ _) (le_max_right _ _) (hc y hy)
  · intro x hx
    obtain ⟨W,hW,hw⟩ := loc x hx
    exact ⟨W,mem_nhdsWithin_of_mem_nhds hW,hw⟩

/-- A bound uniform in the center, the time parameter and bounded directions.
No lower bound on the radii in the definition of touching is needed. -/
theorem compact_second_difference {g : MetricField m n} {b : Domain m n → ℝ}
    (hU : IsOpen U) (hu : LocallyLipschitzOn U u) (hs : supports U g u b)
    {K : Set (Domain m n)} (hK : IsCompact K) (hKU : K ⊆ U) (D : ℝ) :
    ∃ R > 0, ∃ B : ℝ, ∀ z ∈ K, ∀ r : ℝ, 0 < r → r < R → ∀ v : V n, ‖v‖ ≤ D →
      u (z.1,z.2 + r • v) + u (z.1,z.2 + (-r) • v) - 2 * u z ≤ B * r^2 := by
  apply compact_uniform hK
  · intro x r R B C _ hR hB h t ht ht' v hv
    exact (h t ht (ht'.trans_le hR) v hv).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  intro x hx
  obtain ⟨W,hw,C,hC⟩ := hs.1 x (hKU hx)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hw (hU.mem_nhds (hKU hx)))
  let B := (n : ℝ) * (D * (n * (D * |C|)))
  have hB : 0 ≤ B := by
    unfold B
    nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) * D)) (abs_nonneg C)]
  refine ⟨Metric.ball x (δ/2),Metric.ball_mem_nhds _ (by positivity),
    δ/2 / (|D|+1),by positivity,2*(B+1),?_⟩
  intro z hz r hr hr' v hv
  let c : ℝ → V n := fun s => z.2 + s • v
  have hc : Continuous c := by unfold c; fun_prop
  have hmem : ∀ s ∈ Icc (-r) r, (z.1,c s) ∈ W ∩ U := by
    intro s hsr
    apply hball
    rw [Metric.mem_ball]
    have h1 : dist (z.1,c s) z < δ/2 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · simp; positivity
      · change dist (z.2 + s • v) z.2 < _
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_le.mpr hsr) (hv.trans ((le_abs_self D).trans
          (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) hr.le).trans_lt
            ((lt_div_iff₀ (by positivity : 0 < |D| + 1)).mp hr')
    exact (dist_triangle _ z _).trans_lt (by linarith [Metric.mem_ball.mp hz])
  let w := fun s => u (z.1,c s)
  have hwc : ContinuousOn w (Icc (-r) r) :=
    hu.continuousOn.comp (continuous_const.prodMk hc).continuousOn fun s hsr => (hmem s hsr).2
  have hmid := midpoint_barrier (B := B+1) hr hwc
  simp only [w,c,zero_smul,add_zero] at hmid
  apply hmid
  intro t ht
  obtain ⟨f,htouch,hf⟩ := hC (z.1,c t) (hmem t (Ioo_subset_Icc_self ht))
  refine ⟨f ∘ c,htouch.1,?_⟩
  have hall : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ f (c s) ∧
      ∀ i j, |dx (fun y => dx f y j) (c s) i| ≤ C := hc.continuousAt.eventually hf
  have hd : ∀ s, HasDerivAt c v s := fun s => by
    simpa [c] using (((hasDerivAt_id' s).smul_const v).const_add z.2)
  filter_upwards [hc.continuousAt.eventually htouch.2, hall, eventually_eventually_nhds.mpr hall]
    with s hle hfs hn
  have h2 := along_second (v := fun _ => v) (f := f) (Eventually.of_forall hd)
    (hasDerivAt_const s v) (hn.mono fun _ h => h.1.of_le (by simp))
  refine ⟨hle, (hfs.1.differentiableAt (by simp)).comp s (hd s).differentiableAt,
    h2.differentiableAt, ?_⟩
  rw [h2.deriv]
  have hb : alongHess f (c s) v 0 ≤ B := along_bound hfs.2 hv
  linarith

/-- A second order error bound independent of the modulus of continuity of acceleration. -/
theorem curve_error {c v a : ℝ → V n} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (h : ∀ t ∈ Icc (-r) r, HasDerivAt c (v t) t ∧ HasDerivAt v (a t) t ∧ ‖a t‖ ≤ A)
    {s : ℝ} (hs : s ∈ Icc (-r) r) :
    ‖c s - (c 0 + s • v 0)‖ ≤ A * r^2 := by
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have hvel : ∀ t ∈ Icc (-r) r, ‖v t - v 0‖ ≤ A * r := by
    intro t ht
    have hle := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := a) (fun y hy => (h y hy).2.1.hasDerivWithinAt) (fun y hy => (h y hy).2.2) h0 ht
    rw [sub_zero,Real.norm_eq_abs] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hA)
  have hd : ∀ t ∈ Icc (-r) r, HasDerivAt (fun y => c y - y • v 0) (v t - v 0) t :=
    fun t ht => (h t ht).1.fun_sub (by simpa using (hasDerivAt_id' t).smul_const (v 0))
  have hle := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hvel h0 hs
  rw [zero_smul,sub_zero,sub_zero,Real.norm_eq_abs] at hle
  rw [add_comm, ← sub_sub, sq, ← mul_assoc]
  exact hle.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity))

theorem compact_curve_bound {g : MetricField m n} {b : Domain m n → ℝ}
    (hU : IsOpen U) (hu : LocallyLipschitzOn U u) (hs : supports U g u b)
    {K : Set (Domain m n)} (hK : IsCompact K) (hKU : K ⊆ U) (D A : ℝ) (hA : 0 ≤ A) :
    ∃ R > 0, ∃ B : ℝ, ∀ z ∈ K, ∀ r : ℝ, 0 < r → r < R →
      ∀ c v a : ℝ → V n, c 0 = z.2 → ‖v 0‖ ≤ D →
      (∀ s ∈ Icc (-r) r, HasDerivAt c (v s) s ∧ HasDerivAt v (a s) s ∧ ‖a s‖ ≤ A) →
      u (z.1,c r) + u (z.1,c (-r)) - 2 * u z ≤ B * r^2 := by
  obtain ⟨R,hR,B,hB⟩ := compact_second_difference hU hu hs hK hKU D
  obtain ⟨δ,hδ,hS⟩ := hK.exists_thickening_subset_open hU hKU
  let S := Metric.cthickening (δ/2) K
  have hSU : S ⊆ U := (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hS
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hK.cthickening (hu.mono hSU)
  refine ⟨min R (min 1 (δ/2 / (A+|D|+1))),by positivity,B + 2 * L * A,?_⟩
  intro z hz r hr hr' c v a h0 hv ha
  obtain ⟨hrR,hr1,hrδ⟩ := (lt_min_iff.mp hr').imp_right lt_min_iff.mp
  have hδr := (lt_div_iff₀ (by positivity : 0 < A+|D|+1)).mp hrδ
  have hδ' : A*r^2 + r*|D| ≤ δ/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith) hA]
  have aux : ∀ s ∈ Icc (-r) r,
      u (z.1,c s) ≤ u (z.1,z.2 + s • v 0) + L * (A*r^2) := by
    intro s hsr
    let y : Domain m n := (z.1,z.2 + s • v 0)
    have he : dist (z.1,c s) y ≤ A*r^2 := by
      rw [Prod.dist_eq,max_le_iff]
      refine ⟨by simp [y]; positivity,?_⟩
      rw [dist_eq_norm]
      simpa only [h0,y] using curve_error hr hA ha hsr
    have hy : dist y z ≤ r * |D| := by
      rw [Prod.dist_eq,max_le_iff]
      refine ⟨by simp [y]; positivity,?_⟩
      change dist (z.2 + s • v 0) z.2 ≤ _
      rw [dist_eq_norm, add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (abs_le.mpr hsr) (hv.trans (le_abs_self _)) (norm_nonneg _) hr.le
    have hs₁ : (z.1,c s) ∈ S := Metric.mem_cthickening_of_dist_le _ z _ _ hz
      ((dist_triangle _ y _).trans ((add_le_add he hy).trans hδ'))
    have hs₂ : y ∈ S := Metric.mem_cthickening_of_dist_le _ z _ _ hz
      (hy.trans (by linarith [mul_nonneg hA (sq_nonneg r)]))
    have ht := (hL.dist_le_mul _ hs₁ _ hs₂).trans (mul_le_mul_of_nonneg_left he L.coe_nonneg)
    rw [Real.dist_eq] at ht
    exact sub_le_iff_le_add'.mp (abs_le.mp ht).2
  have h1 := aux r ⟨by linarith,le_rfl⟩
  have h2 := aux (-r) ⟨le_rfl,by linarith⟩
  linarith [hB z hz r hr hrR _ hv]

def secondQuotient (w : ℝ → ℝ) (r : ℝ) := (w r + w (-r) - 2*w 0) / r^2

theorem sharp_barrier {w f : ℝ → ℝ} 
    (he : f 0 = w 0) (ht : ∀ᶠ s in 𝓝 0, w s ≤ f s) (hf : ContDiffAt ℝ 2 f 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] 0, secondQuotient w r ≤ deriv (deriv f) 0 + ε := by
  let B := (deriv (deriv f) 0 + ε) / 2
  have hd := hf.derivWithin (m := 1) (by norm_num)
  have hdd := (hd.derivWithin (m := 0) (by simp)).continuousAt
  have hu : ∀ᶠ s in 𝓝 0, deriv (deriv f) s < 2*B :=
    hdd.eventually (gt_mem_nhds (by unfold B; linarith))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (ht.and ((hf.eventually (by simp)).and ((hd.eventually (by simp)).and hu)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hm : ∀ s ∈ Icc (-r) r, dist s 0 < δ := by
    intro s hs
    rw [Real.dist_eq,sub_zero]
    exact (abs_le.mpr hs).trans_lt hr.2
  have hw' : ContinuousOn f (Icc (-r) r) := fun s hs => (h (hm s hs)).2.1.continuousAt.continuousWithinAt
  have hr0 := hr.1
  have hmid := midpoint_barrier (B := B) hr0 hw' (by
    intro t ht'
    refine ⟨f,rfl,?_⟩
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    obtain ⟨h1,h2,h3⟩ := (h (hm s (Ioo_subset_Icc_self hs))).2
    exact ⟨le_rfl,h1.differentiableAt (by simp),h2.differentiableAt one_ne_zero,h3⟩)
  have hp := (h (hm r ⟨by linarith,le_rfl⟩)).1
  have hn := (h (hm (-r) ⟨le_rfl,by linarith⟩)).1
  rw [he] at hmid
  unfold secondQuotient
  apply (div_le_iff₀ (by positivity : 0 < r^2)).mpr
  unfold B at hmid
  linarith

def acceleration (g : MetricField m n) (z : Domain m n) (v : V n) : V n :=
  fun k => -(∑ i, ∑ j, gamma g z k i j * v i * v j)

def directionalHess (g : MetricField m n) (f : V n → ℝ) (z : Domain m n) (v : V n) :=
  alongHess f z.2 v (acceleration g z v)

theorem sharp_geodesic {z : Domain m n} {v : V n} {g : MetricField m n} {P : Flow m n}
    (hp : P z v 0 = (z.2,v)) (hs : ∀ᶠ s in 𝓝 0, spray U g P z v s)
    (hc : ContDiffAt ℝ 2 (fun s => (P z v s).1) 0)
    {f : V n → ℝ} (ht : touches u z f) (hf : ContDiffAt ℝ ∞ f z.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] 0, secondQuotient (fun s => u (z.1,(P z v s).1)) r ≤
      directionalHess g f z v + ε := by
  let c := fun s => (P z v s).1
  let V' := fun s => (P z v s).2
  have he : c 0 = z.2 := by simp [c,hp]
  have hf' : ContDiffAt ℝ 2 f (c 0) := he.symm ▸ hf.of_le (by simp)
  have hvel : ∀ᶠ s in 𝓝 0, HasDerivAt c (V' s) s := by
    filter_upwards [hs] with s h
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := P z v s)).comp_hasDerivAt s h.2
  have ha : HasDerivAt V' (acceleration g z v) 0 := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := P z v 0)).comp_hasDerivAt 0 hs.self_of_nhds.2
    simp only [hp] at h
    exact h
  have hder := (along_second (f := f) hvel ha
    (hc.continuousAt.eventually (hf'.eventually (by simp)))).deriv
  have hv0 : V' 0 = v := by simp [V',hp]
  rw [he,hv0] at hder
  unfold directionalHess
  rw [← hder]
  apply sharp_barrier _ _ (hf'.comp 0 hc) hε
  · simp only [Function.comp_apply,show c 0 = z.2 from he,hp, ht.1]
  · have ht' : ∀ᶠ y in 𝓝 (c 0), slice u z.1 y ≤ f y := by rw [he]; exact ht.2
    exact hc.continuousAt.eventually ht'

theorem gamma_continuous {g : MetricField m n} (hg : Regular U g)
    {z : Domain m n} (hz : z ∈ U) (k i j : Fin n) :
    ContinuousAt (fun y => gamma g y k i j) z := by
  have hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) z :=
    fun i j => (hg.2.2 i j).contDiffAt (hg.1.mem_nhds hz)
  have hgc : ContinuousAt g z := continuousAt_pi.mpr fun a =>
    continuousAt_pi.mpr fun b => (hs a b).continuousAt
  have hin : ContinuousAt (fun y => (g y)⁻¹) z := by
    apply (continuousAt_matrix_inv (g z) _).comp hgc
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hg.2.1 z hz).det_pos.ne'
  have hin' : ∀ a b, ContinuousAt (fun y => (g y)⁻¹ a b) z :=
    fun a b => continuousAt_pi.mp (continuousAt_pi.mp hin a) b
  have hd : ∀ a b l, ContinuousAt (fun y : Domain m n =>
      dx (fun x => g (y.1,x) a b) y.2 l) z := by
    intro a b l
    have hc : ContinuousAt (fun y => fderiv ℝ (fun w => g w a b) y (0,e l)) z :=
      ((hs a b).fderiv_right (m := 1) (by simp) |>.clm_apply contDiffAt_const).continuousAt
    apply hc.congr
    filter_upwards [hg.1.mem_nhds hz] with y hy
    exact (dx_slice (u := fun w => g w a b)
      (((hg.2.2 a b).contDiffAt (hg.1.mem_nhds hy)).differentiableAt (by simp)) l).symm
  unfold gamma
  dsimp only
  apply ContinuousAt.div_const
  apply tendsto_finsetSum
  intro l _
  exact (hin' k l).mul (((hd j l i).add (hd i l j)).sub (hd i j l))

theorem curve_succ {c v : ℝ → V n} {k : ℕ}
    (hc : ∀ᶠ s in 𝓝 0, HasDerivAt c (v s) s) (hv : ContDiffAt ℝ k v 0) :
    ContDiffAt ℝ (k+1) c 0 := by
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun s => ContinuousLinearMap.toSpanSingleton ℝ (v s), ⟨_,hc,fun s h => h.hasFDerivAt⟩,?_⟩
  let L := ContinuousLinearMap.smulRightL ℝ ℝ (V n) (ContinuousLinearMap.id ℝ ℝ)
  exact L.contDiff.contDiffAt.comp 0 hv

theorem spray_twice {z : Domain m n} {v : V n} {g : MetricField m n} {P : Flow m n}
    (hg : Regular U g) (hs : ∀ᶠ s in 𝓝 0, spray U g P z v s) :
    ContDiffAt ℝ 2 (fun s => (P z v s).1) 0 := by
  let c := fun s => (P z v s).1
  let w := fun s => (P z v s).2
  let y := fun s => (z.1,c s)
  let a := fun s => acceleration g (y s) (w s)
  have hd : ∀ᶠ s in 𝓝 0, HasDerivAt c (w s) s ∧ HasDerivAt w (a s) s := by
    filter_upwards [hs] with s h
    exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (p := P z v s)).comp_hasDerivAt s h.2,
      (hasFDerivAt_snd (𝕜 := ℝ) (p := P z v s)).comp_hasDerivAt s h.2⟩
  apply curve_succ (k := 1) (hd.mono fun s h => h.1)
  apply curve_succ (k := 0) (hd.mono fun s h => h.2)
  apply contDiffAt_zero.mpr
  refine ⟨_,inter_mem hs hd, fun s h => ContinuousAt.continuousWithinAt ?_⟩
  have hy : ContinuousAt y s := continuousAt_const.prodMk h.2.1.continuousAt
  have hw : ContinuousAt w s := h.2.2.continuousAt
  have hγ : ∀ k i j, ContinuousAt (fun t => gamma g (y t) k i j) s :=
    fun k i j => (gamma_continuous hg (show y s ∈ U from h.1.1) k i j).comp hy
  unfold a acceleration
  apply continuousAt_pi.mpr
  intro k
  apply ContinuousAt.neg
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((hγ k i j).mul (continuousAt_pi.mp hw i)).mul (continuousAt_pi.mp hw j)

def hessEntry (g : MetricField m n) (f : V n → ℝ) (z : Domain m n) (i j : Fin n) :=
  dx (fun x => dx f x j) z.2 i - ∑ k, gamma g z k i j * dx f z.2 k

theorem directional_expansion (g : MetricField m n) (f : V n → ℝ) (z : Domain m n) (v : V n) :
    directionalHess g f z v = ∑ i, ∑ j, (v i * v j) * hessEntry g f z i j := by
  unfold directionalHess alongHess acceleration hessEntry
  simp only [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
    neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [neg_add_eq_sub]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

section Moments
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {V₀ : X → V n}
    {g : MetricField m n} {z : Domain m n}

theorem integrate_quadratic
    (hi : ∀ i j, Integrable (fun x => V₀ x i * V₀ x j) μ)
    (hm : ∀ i j, (n : ℝ) * (∫ x, V₀ x i * V₀ x j ∂μ) = (g z)⁻¹ i j)
    (A : Fin n → Fin n → ℝ) :
    Integrable (fun x => ∑ i, ∑ j, (V₀ x i * V₀ x j) * A i j) μ ∧
    (n : ℝ) * (∫ x, ∑ i, ∑ j, (V₀ x i * V₀ x j) * A i j ∂μ) =
      ∑ i, ∑ j, (g z)⁻¹ i j * A i j := by
  have h : ∀ i j, Integrable (fun x => (V₀ x i * V₀ x j) * A i j) μ :=
    fun i j => (hi i j).mul_const _
  have h' : ∀ i, Integrable (fun x => ∑ j, (V₀ x i * V₀ x j) * A i j) μ :=
    fun i => integrable_finsetSum _ fun j _ => h i j
  refine ⟨integrable_finsetSum _ fun i _ => h' i,?_⟩
  rw [integral_finsetSum _ fun i _ => h' i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => h i j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const, ← mul_assoc, hm]

theorem integrate_directional
    (hi : ∀ i j, Integrable (fun x => V₀ x i * V₀ x j) μ)
    (hm : ∀ i j, (n : ℝ) * (∫ x, V₀ x i * V₀ x j ∂μ) = (g z)⁻¹ i j)
    (f : V n → ℝ) :
    Integrable (fun x => directionalHess g f z (V₀ x)) μ ∧
    (n : ℝ) * (∫ x, directionalHess g f z (V₀ x) ∂μ) = traceHess g f z := by
  simp only [directional_expansion]
  exact integrate_quadratic hi hm (hessEntry g f z)

theorem integrate_pairing
    (hi : ∀ i j, Integrable (fun x => V₀ x i * V₀ x j) μ)
    (hm : ∀ i j, (n : ℝ) * (∫ x, V₀ x i * V₀ x j ∂μ) = (g z)⁻¹ i j)
    (u φ : Domain m n → ℝ) :
    (n : ℝ) * (∫ x, fderiv ℝ (slice u z.1) z.2 (V₀ x) *
      fderiv ℝ (slice φ z.1) z.2 (V₀ x) ∂μ) = pairing g u φ z := by
  let A := fun i j => dx (slice u z.1) z.2 i * dx (slice φ z.1) z.2 j
  refine Eq.trans ?_ ((integrate_quadratic hi hm A).2.trans ?_)
  · congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [expand_derivative, expand_derivative, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold A
    ring
  · simp only [pairing,A,mul_assoc]

def geodesicQuotient (P : Flow m n) (u : Domain m n → ℝ) (z : Domain m n)
    (r : ℝ) (v : V n) :=
  secondQuotient (fun s => u (z.1,(P z v s).1)) r

theorem averaged_upper [IsFiniteMeasure μ]
    (hi : ∀ i j, Integrable (fun x => V₀ x i * V₀ x j) μ)
    (hm : ∀ i j, (n : ℝ) * (∫ x, V₀ x i * V₀ x j ∂μ) = (g z)⁻¹ i j)
    {P : Flow m n} (hg : Regular U g)
    (hP : ∀ᵐ x ∂μ, P z (V₀ x) 0 = (z.2,V₀ x) ∧ ∀ᶠ s in 𝓝 0, spray U g P z (V₀ x) s)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    {B : ℝ} (hb : ∀ k, ∀ᵐ x ∂μ, geodesicQuotient P u z (r k) (V₀ x) ≤ B)
    (hint : ∀ k, Integrable (fun x => geodesicQuotient P u z (r k) (V₀ x)) μ)
    {f : V n → ℝ} (ht : touches u z f) (hf : ContDiffAt ℝ ∞ f z.2)
    {b : ℝ} (htrace : traceHess g f z ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (n : ℝ) * (∫ x, geodesicQuotient P u z (r k) (V₀ x) ∂μ) ≤ b + ε := by
  obtain ⟨hd,he⟩ := integrate_directional hi hm f
  have hlim := reverseFatou_max hint hd (integrable_const B) hb (by
    filter_upwards [hP] with x hx
    intro δ hδ
    exact hr.eventually (sharp_geodesic hx.1 hx.2 (spray_twice hg hx.2) ht hf hδ))
  have hn := hlim.const_mul (n : ℝ)
  rw [he] at hn
  filter_upwards [hn.eventually (gt_mem_nhds (show traceHess g f z < b + ε by linarith))] with k hk
  exact le_trans (mul_le_mul_of_nonneg_left
    (integral_mono (hint k) ((hint k).sup hd) (fun x => le_max_left _ _))
    (Nat.cast_nonneg n)) (le_of_lt hk)

end Moments

theorem geodesic_uniform {g : MetricField m n} {b : Domain m n → ℝ}
    (hU : IsOpen U) (hu : LocallyLipschitzOn U u) (hs : supports U g u b)
    {K : Set (Domain m n)} (hK : IsCompact K) (hKU : K ⊆ U) (D A : ℝ) (hA : 0 ≤ A) :
    ∃ R > 0, ∃ B : ℝ, ∀ z ∈ K, ∀ r : ℝ, 0 < r → r < R →
      ∀ (P : Flow m n) (v : V n), P z v 0 = (z.2,v) → ‖v‖ ≤ D →
      (∀ s ∈ Icc (-r) r, spray U g P z v s ∧
        ‖acceleration g (z.1,(P z v s).1) (P z v s).2‖ ≤ A) →
      geodesicQuotient P u z r v ≤ B := by
  obtain ⟨R,hR,B,hB⟩ := compact_curve_bound hU hu hs hK hKU D A hA
  refine ⟨R,hR,B,?_⟩
  intro z hz r hr hrR P v hp hv ha
  unfold geodesicQuotient secondQuotient
  dsimp only
  rw [div_le_iff₀ (by positivity : 0 < r^2), hp]
  apply hB z hz r hr hrR (fun s => (P z v s).1) (fun s => (P z v s).2)
    (fun s => acceleration g (z.1,(P z v s).1) (P z v s).2) (by rw [hp]) (by rwa [hp])
  intro s hsr
  obtain ⟨h,hh⟩ := ha s hsr
  exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (p := P z v s)).comp_hasDerivAt s h.2,
    (hasFDerivAt_snd (𝕜 := ℝ) (p := P z v s)).comp_hasDerivAt s h.2, hh⟩
open Matrix
section Ball
variable {g : MetricField m n} {z : Domain m n}
def radial (g : MetricField m n) (z : Domain m n) (v : V n) := (speed g z v)⁻¹ • v
def disk (g : MetricField m n) (z : Domain m n) := {v | speed g z v < 1}

theorem speed_eq (g : MetricField m n) (z : Domain m n) (v : V n) :
    speed g z v = Real.sqrt (v ⬝ᵥ (g z *ᵥ v)) := by
  unfold speed mulVec dotProduct
  simp only [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem speed_pos (hg : (g z).PosDef) {v : V n} (hv : v ≠ 0) : 0 < speed g z v := by
  rw [speed_eq]
  exact Real.sqrt_pos.mpr (by simpa using hg.dotProduct_mulVec_pos hv)

theorem speed_continuous (g : MetricField m n) (z : Domain m n) : Continuous (speed g z) := by
  unfold speed
  fun_prop

theorem speed_smul (g : MetricField m n) (z : Domain m n) (t : ℝ) (v : V n) :
    speed g z (t • v) = |t| * speed g z v := by
  rw [speed_eq, speed_eq, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem radial_unit (hg : (g z).PosDef) {v : V n} (hv : v ≠ 0) :
    speed g z (radial g z v) = 1 := by
  have hp := speed_pos hg hv
  rw [radial,speed_smul,abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

theorem disk_measurable (g : MetricField m n) (z : Domain m n) : MeasurableSet (disk g z) :=
  (isOpen_lt (speed_continuous g z) continuous_const).measurableSet

theorem reflection (hg : (g z).PosDef) {w : V n} (hw : w ≠ 0) :
    ∃ R : V n →ₗ[ℝ] V n, Function.Involutive R ∧
      MeasurePreserving R (volume.restrict (disk g z)) (volume.restrict (disk g z)) ∧
      ∀ x, radial g z (R x) = R (radial g z x) ∧
        w ⬝ᵥ (g z *ᵥ R x) = w ⬝ᵥ (g z *ᵥ x) ∧
        ∀ i j, R x i * w j - R x j * w i = -(x i * w j - x j * w i) := by
  let M := g z
  let q : V n → ℝ := fun x => w ⬝ᵥ (M *ᵥ x)
  have hq : q w ≠ 0 := ne_of_gt (by simpa [q,M] using hg.dotProduct_mulVec_pos hw)
  let l := fun x => 2 * q x / q w
  let R : V n →ₗ[ℝ] V n := {
    toFun := fun x => l x • w - x
    map_add' := by
      intro x y
      have he : l (x+y) = l x + l y := by simp only [l,q,mulVec_add,dotProduct_add]; ring
      rw [he,add_smul]; abel
    map_smul' := by
      intro t x
      have he : l (t • x) = t * l x := by
        simp only [l,q,mulVec_smul,dotProduct_smul,smul_eq_mul]; ring
      rw [he,mul_smul,smul_sub,RingHom.id_apply] }
  have he (x : V n) : R x = l x • w - x := rfl
  have hfix (x : V n) : q (R x) = q x := by
    rw [he]
    change w ⬝ᵥ (M *ᵥ (l x • w - x)) = _
    rw [mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    change l x * q w - q x = q x
    unfold l
    rw [div_mul_cancel₀ _ hq]; ring
  have hr : Function.Involutive R := by
    intro x
    have h : l (R x) = l x := by simp only [l,hfix]
    rw [he,h,he,sub_sub_cancel]
  have hs (x : V n) : speed g z (R x) = speed g z x := by
    rw [speed_eq,speed_eq]
    congr 1
    have sym : x ⬝ᵥ (M *ᵥ w) = q x := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      have ht : Mᵀ = M := by ext i j; simpa [M] using hg.isHermitian.apply i j
      rw [ht,dotProduct_comm]
    change R x ⬝ᵥ (M *ᵥ R x) = x ⬝ᵥ (M *ᵥ x)
    conv_lhs => lhs; rw [he]
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    change l x * q (R x) - _ = _
    rw [hfix,he,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,sym]
    ring
  have hvol : MeasurePreserving R volume volume := by
    have hdet : LinearMap.det R * LinearMap.det R = 1 := by
      rw [← LinearMap.det_comp,show R.comp R = LinearMap.id from LinearMap.ext hr,LinearMap.det_id]
    have hn : LinearMap.det R ≠ 0 := by intro h; simp [h] at hdet
    refine ⟨R.continuous_of_finiteDimensional.measurable,?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn]
    have ha : |LinearMap.det R| = 1 := by
      nlinarith [sq_abs (LinearMap.det R),abs_nonneg (LinearMap.det R)]
    simp [ha]
  have hpre : R ⁻¹' disk g z = disk g z := by ext x; simp [disk,hs]
  refine ⟨R,hr, by simpa only [hpre] using hvol.restrict_preimage (disk_measurable g z),fun x => ⟨?_,hfix x,?_⟩⟩
  · rw [radial,radial,hs,map_smul]
  · intro i j
    rw [he]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring


theorem speed_controls_norm (hg : (g z).PosDef) :
    ∃ D : ℝ, 0 < D ∧ ∀ v, ‖v‖ ≤ D * speed g z v := by
  let S := Metric.sphere (0 : V n) 1
  have normed : ∀ v : V n, v ≠ 0 → ‖v‖⁻¹ • v ∈ S := by
    intro v hv
    simp [S, norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases h : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : V n) 1).exists_isMinOn h
      (speed_continuous g z).continuousOn
    have hp : 0 < speed g z w := speed_pos hg (by intro he; simp [he] at hw)
    refine ⟨_, inv_pos.mpr hp,fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv,speed]
    have hle : speed g z w ≤ speed g z (‖v‖⁻¹ • v) := hmin (normed v hv)
    rw [speed_smul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.mpr hv)] at hle
    rwa [inv_mul_eq_div,le_div_iff₀ hp,mul_comm]
  · refine ⟨1,one_pos,fun v => ?_⟩
    have hv : v = 0 := by by_contra hn; exact h ⟨_,normed v hn⟩
    simp [hv,speed]

theorem disk_finite (hg : (g z).PosDef) : volume (disk g z) ≠ ⊤ := by
  obtain ⟨D,hD,hd⟩ := speed_controls_norm hg
  have h : disk g z ⊆ Metric.closedBall 0 D := by
    intro v hv
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hd v).trans (mul_le_of_le_one_right hD.le (le_of_lt hv))
  exact ne_of_lt ((measure_mono h).trans_lt (isCompact_closedBall _ _).measure_lt_top)

theorem disk_pos (hg : (g z).PosDef) : 0 < volume.real (disk g z) := by
  have hop : IsOpen (disk g z) := isOpen_lt (speed_continuous g z) continuous_const
  have hne : (disk g z).Nonempty := ⟨0,by simp [disk,speed]⟩
  exact ENNReal.toReal_pos (hop.measure_pos volume hne).ne' (disk_finite hg)

theorem moment_integrable (hg : (g z).PosDef) (i j : Fin n) :
    Integrable (fun x => radial g z x i * radial g z x j) (volume.restrict (disk g z)) := by
  obtain ⟨D,hD,hd⟩ := speed_controls_norm hg
  have hb (v : V n) (i : Fin n) : ‖radial g z v i‖ ≤ D := by
    apply (norm_le_pi_norm _ _).trans
    by_cases hv : v = 0
    · simpa [hv,radial] using hD.le
    simpa [radial_unit hg hv] using hd (radial g z v)
  have hm : Measurable (radial g z) :=
    (speed_continuous g z).measurable.inv.smul measurable_id
  apply Integrable.mono' (integrableOn_const (C := D*D) (disk_finite hg))
  · exact (((measurable_pi_apply i).comp hm).mul ((measurable_pi_apply j).comp hm)).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul (hb x i) (hb x j) (norm_nonneg _) hD.le

def crossMoment (g : MetricField m n) (z : Domain m n) (i k : Fin n) :=
  ∫ x in disk g z, radial g z x i * (g z *ᵥ radial g z x) k

theorem cross_integrable (hg : (g z).PosDef) (i k : Fin n) :
    Integrable (fun x => radial g z x i * (g z *ᵥ radial g z x) k)
      (volume.restrict (disk g z)) := by
  simp only [mulVec,dotProduct,Finset.mul_sum]
  apply integrable_finsetSum
  intro j _
  simp_rw [mul_left_comm (radial g z _ i) (g z k j)]
  exact (moment_integrable hg i j).const_mul _

theorem cross_identity (hg : (g z).PosDef) {w : V n} (hw : w ≠ 0) (i j : Fin n) :
    (∑ k, w k * crossMoment g z i k) * w j =
      (∑ k, w k * crossMoment g z j k) * w i := by
  let Z := radial g z
  let μ := volume.restrict (disk g z)
  let F := fun i x => Z x i * (w ⬝ᵥ (g z *ᵥ Z x))
  have hi (l : Fin n) : Integrable (F l) μ ∧
      (∫ x, F l x ∂μ) = ∑ k, w k * crossMoment g z l k := by
    have eq : F l = fun x => ∑ k, w k * (Z x l * (g z *ᵥ Z x) k) := by
      ext x
      simp only [F,dotProduct,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    rw [eq]
    have hint := fun k => (cross_integrable hg l k).const_mul (w k)
    refine ⟨integrable_finsetSum _ (fun k _ => hint k),?_⟩
    rw [integral_finsetSum _ (fun k _ => hint k)]
    simp only [integral_const_mul,crossMoment]
  let H := fun x => F i x * w j - F j x * w i
  obtain ⟨R,hr,hp,hR⟩ := reflection hg hw
  have hneg : ∀ x, H (R x) = -H x := by
    intro x
    have hh := (hR (Z x)).2.2 i j
    unfold H F
    rw [show Z (R x) = R (Z x) from (hR x).1, (hR (Z x)).2.1]
    linear_combination (w ⬝ᵥ (g z *ᵥ Z x)) * hh
  have he : MeasurableEmbedding R :=
    (MeasurableEquiv.ofInvolutive R hr hp.measurable).measurableEmbedding
  have hzero : (∫ x, H x ∂μ) = 0 := by
    have h := hp.integral_comp he H
    simp only [hneg,integral_neg] at h
    change -(∫ x, H x ∂μ) = ∫ x, H x ∂μ at h
    linarith
  unfold H at hzero
  rw [integral_sub ((hi i).1.mul_const _) ((hi j).1.mul_const _),
    integral_mul_const, integral_mul_const, (hi i).2, (hi j).2] at hzero
  exact sub_eq_zero.mp hzero

theorem cross_off (hg : (g z).PosDef) {i k : Fin n} (h : i ≠ k) :
    crossMoment g z i k = 0 := by
  have hk : e k ≠ 0 := by intro he; simpa [e] using congrFun he k
  simpa [e,Pi.single_apply,h,Ne.symm h] using cross_identity hg hk i k

theorem cross_diag (hg : (g z).PosDef) (i j : Fin n) :
    crossMoment g z i i = crossMoment g z j j := by
  by_cases h : i = j
  · rw [h]
  have hw : e i + e j ≠ 0 := by
    intro he
    simpa [e,Pi.single_apply,h,(Ne.symm h)] using congrFun he i
  have he := cross_identity hg hw i j
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib] at he
  simpa [e,Pi.single_apply,h,(Ne.symm h),cross_off hg h,cross_off hg (Ne.symm h)] using he

theorem cross_trace (hg : (g z).PosDef) (i : Fin n) :
    (n : ℝ) * crossMoment g z i i = volume.real (disk g z) := by
  let : Nonempty (Fin n) := ⟨i⟩
  have h : ∀ᵐ x ∂volume.restrict (disk g z), x ≠ (0 : V n) := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  calc
    _ = ∑ k, crossMoment g z k k := by
      simp_rw [fun k => cross_diag hg k i]
      simp
    _ = ∫ x in disk g z, ∑ k, radial g z x k * (g z *ᵥ radial g z x) k :=
      (integral_finsetSum _ fun k _ => cross_integrable hg k k).symm
    _ = ∫ _x in disk g z, (1:ℝ) := by
      apply integral_congr_ae
      filter_upwards [h] with x hx
      have he := radial_unit hg hx
      rw [speed_eq] at he
      change radial g z x ⬝ᵥ (g z *ᵥ radial g z x) = _
      have hn : 0 ≤ radial g z x ⬝ᵥ (g z *ᵥ radial g z x) := by
        simpa using hg.posSemidef.dotProduct_mulVec_nonneg (radial g z x)
      rw [← Real.sq_sqrt hn,he,one_pow]
    _ = _ := by simp

theorem moment_eq (hg : (g z).PosDef) (i j : Fin n) :
    (n : ℝ) * (∫ x in disk g z, radial g z x i * radial g z x j) =
      (g z)⁻¹ i j * volume.real (disk g z) := by
  have h : ∀ v, (g z)⁻¹ *ᵥ (g z *ᵥ v) = v := by
    intro v
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),one_mulVec]
  have he : (fun x => radial g z x i * radial g z x j) =
      fun x => ∑ k, (g z)⁻¹ i k * (radial g z x j * (g z *ᵥ radial g z x) k) := by
    ext x
    conv_lhs => lhs; rw [← h (radial g z x)]
    rw [mulVec,dotProduct,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he, integral_finsetSum _ fun k _ => (cross_integrable hg j k).const_mul _,
    Finset.mul_sum, Finset.sum_eq_single j]
  · rw [integral_const_mul, mul_left_comm,← cross_trace hg j]
    rfl
  · intro k _ hkj
    rw [integral_const_mul]
    change (n : ℝ) * (_ * crossMoment g z j k) = _
    rw [cross_off hg hkj.symm,mul_zero,mul_zero]
  · simp

theorem angular_moment (hg : (g z).PosDef) (i j : Fin n) :
    (n : ℝ) * angular g z (fun v => v i * v j) = (g z)⁻¹ i j := by
  change (n : ℝ) * ((∫ x in disk g z, radial g z x i * radial g z x j) /
    volume.real (disk g z)) = _
  rw [← mul_div_assoc,moment_eq hg,mul_div_cancel_right₀ _ (disk_pos hg).ne']

def ballLaw (g : MetricField m n) (z : Domain m n) :=
  (volume (disk g z))⁻¹ • volume.restrict (disk g z)

theorem ballLaw_probability (hg : (g z).PosDef) : IsProbabilityMeasure (ballLaw g z) := by
  have h := disk_pos hg
  have hn : volume (disk g z) ≠ 0 := by
    intro he
    simp [Measure.real,he] at h
  constructor
  simp [ballLaw,ENNReal.inv_mul_cancel hn (disk_finite hg)]

theorem angular_integral (g : MetricField m n) (z : Domain m n) (F : V n → ℝ) :
    angular g z F = ∫ x, F (radial g z x) ∂ballLaw g z := by
  rw [ballLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,inv_mul_eq_div]
  rfl

theorem ballLaw_moment (hg : (g z).PosDef) (i j : Fin n) :
    (n : ℝ) * (∫ x, radial g z x i * radial g z x j ∂ballLaw g z) = (g z)⁻¹ i j := by
  rw [← angular_moment hg,angular_integral]

theorem ballLaw_integrable (hg : (g z).PosDef) (i j : Fin n) :
    Integrable (fun x => radial g z x i * radial g z x j) (ballLaw g z) := by
  apply (moment_integrable hg i j).smul_measure
  have h := disk_pos hg
  rw [ne_eq,ENNReal.inv_eq_top]
  intro he
  simp [Measure.real,he] at h

theorem angular_trace (hg : (g z).PosDef) (f : V n → ℝ) :
    (n : ℝ) * angular g z (directionalHess g f z) = traceHess g f z := by
  rw [angular_integral]
  exact (integrate_directional (ballLaw_integrable hg) (ballLaw_moment hg) f).2

theorem angular_pairing (hg : (g z).PosDef) (u φ : Domain m n → ℝ) :
    (n : ℝ) * angular g z (fun v => fderiv ℝ (slice u z.1) z.2 v *
      fderiv ℝ (slice φ z.1) z.2 v) = pairing g u φ z := by
  rw [angular_integral]
  exact integrate_pairing (ballLaw_integrable hg) (ballLaw_moment hg) u φ

theorem ballLaw_unit (hn : 0 < n) (hg : (g z).PosDef) :
    ∀ᵐ x ∂ballLaw g z, speed g z (radial g z x) = 1 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold ballLaw; apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  have h : ∀ᵐ x ∂volume, x ≠ (0 : V n) := by simp [ae_iff]
  exact h.mono fun x hx => radial_unit hg hx

theorem angular_upper (hn : 0 < n) (hg : Regular U g) (hz : z ∈ U)
    {P : Flow m n} (hP : ∀ v, speed g z v = 1 →
      P z v 0 = (z.2,v) ∧ ∀ᶠ s in 𝓝 0, spray U g P z v s)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    {B : ℝ} (hb : ∀ k v, speed g z v = 1 → geodesicQuotient P u z (r k) v ≤ B)
    (hint : ∀ k, Integrable (fun x => geodesicQuotient P u z (r k) (radial g z x)) (ballLaw g z))
    {f : V n → ℝ} (ht : touches u z f) (hf : ContDiffAt ℝ ∞ f z.2)
    {b : ℝ} (htrace : traceHess g f z ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (n : ℝ) * angular g z (geodesicQuotient P u z (r k)) ≤ b + ε := by
  have h := hg.2.1 z hz
  let := ballLaw_probability h
  simp only [angular_integral]
  exact averaged_upper (ballLaw_integrable h) (ballLaw_moment h) hg
    ((ballLaw_unit hn h).mono fun x hx => hP _ hx) hr
    (fun k => (ballLaw_unit hn h).mono fun x hx => hb k _ hx) hint ht hf htrace hε

end Ball

theorem distribution_zero {g : MetricField m 0} {U : Set (Domain m 0)}
    {u b φ : Domain m 0 → ℝ} (hU : IsOpen U) (hs : supports U g u b)
    (hφ : ∀ z ∈ U, 0 ≤ φ z) :
    (∫ z in U, -pairing g u φ z * density g z) ≤
      ∫ z in U, b z * φ z * density g z := by
  simp only [pairing, Finset.univ_eq_empty,Finset.sum_empty,neg_zero,zero_mul,integral_zero]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hU.measurableSet,hs.2] with z hz h
  obtain ⟨f,_,_,hf⟩ := h
  have hb : 0 ≤ b z := by simpa [traceHess] using hf
  exact mul_nonneg (mul_nonneg hb (hφ z hz)) (Real.sqrt_nonneg _)

def step (P : Flow m n) (u : Domain m n → ℝ) (z : Domain m n) (r : ℝ) (v : V n) :=
  r⁻¹ * (u (z.1,(P z v r).1) - u z)

def stepProduct (P : Flow m n) (u φ : Domain m n → ℝ) (z : Domain m n) (r : ℝ) (v : V n) :=
  step P u z r v * step P φ z r v

theorem step_limit {z : Domain m n} {v : V n} {g : MetricField m n} {P : Flow m n}
    (hp : P z v 0 = (z.2,v)) (hs : spray U g P z v 0) (hu : DifferentiableAt ℝ u z) :
    Tendsto (fun r => step P u z r v) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (slice u z.1) z.2 v)) := by
  have h₁ : HasDerivAt (fun r => (P z v r).1) v 0 := by
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := P z v 0)).comp_hasDerivAt 0 hs.2
    simp only [hp] at hh
    exact hh
  have hd := HasFDerivAt.comp (f := fun y : V n => (z.1,y)) z.2 hu.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  have hd' : DifferentiableAt ℝ (slice u z.1) z.2 := hd.differentiableAt
  have ht := (hd'.hasFDerivAt.comp_hasDerivAt_of_eq 0 h₁ (by simp [hp])).tendsto_slope_zero
  simp only [Function.comp_apply,zero_add,hp,smul_eq_mul] at ht
  exact ht

theorem angular_product_limit {g : MetricField m n} {P : Flow m n}
    {φ : Domain m n → ℝ} {z : Domain m n} (hn : 0 < n) (hg : (g z).PosDef)
    (hu : DifferentiableAt ℝ u z) (hφ : DifferentiableAt ℝ φ z)
    (hP : ∀ v, speed g z v = 1 → P z v 0 = (z.2,v) ∧ spray U g P z v 0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[≠] 0))
    {B : ℝ} (hb : ∀ k v, speed g z v = 1 → ‖stepProduct P u φ z (r k) v‖ ≤ B)
    (hmeas : ∀ k, AEStronglyMeasurable
      (fun x => stepProduct P u φ z (r k) (radial g z x)) (ballLaw g z)) :
    Tendsto (fun k => (n : ℝ) * angular g z (stepProduct P u φ z (r k))) atTop
      (𝓝 (pairing g u φ z)) := by
  let := ballLaw_probability hg
  rw [← angular_pairing hg]
  simp only [angular_integral]
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun _ => B) hmeas (integrable_const _)
  · exact fun k => (ballLaw_unit hn hg).mono fun x hx => hb k _ hx
  filter_upwards [ballLaw_unit hn hg] with x hx
  obtain ⟨he,hs⟩ := hP _ hx
  exact ((step_limit he hs hu).mul (step_limit he hs hφ)).comp hr

theorem step_bound {P : Flow m n} {z : Domain m n} {r : ℝ} {v : V n}
    {S : Set (Domain m n)} {L : ℝ≥0} (hl : LipschitzOnWith L u S) (hz : z ∈ S)
    (hy : (z.1,(P z v r).1) ∈ S) (hr : r ≠ 0)
    {D : ℝ} (hd : dist (P z v r).1 z.2 ≤ D * |r|) :
    ‖step P u z r v‖ ≤ L * D := by
  have hd' : dist (z.1,(P z v r).1) z ≤ D * |r| := by
    rw [Prod.dist_eq, max_le_iff,dist_self]
    exact ⟨dist_nonneg.trans hd,hd⟩
  rw [step,norm_mul,norm_inv,Real.norm_eq_abs,← dist_eq_norm]
  rw [inv_mul_le_iff₀ (abs_pos.mpr hr)]
  exact (hl.dist_le_mul _ hy _ hz).trans ((mul_le_mul_of_nonneg_left hd' L.coe_nonneg).trans_eq
    (by ring))


theorem weighted_integral_limit {g : MetricField m n} {P : Flow m n}
    {φ : Domain m n → ℝ} {K : Set (Domain m n)}
    (hn : 0 < n) (hg : Regular U g) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : LocallyLipschitzOn U u) (hφ : LocallyLipschitzOn U φ)
    (hP : ∀ z ∈ K, ∀ v, speed g z v = 1 → P z v 0 = (z.2,v) ∧ spray U g P z v 0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[≠] 0))
    {B : ℝ} (hb : ∀ k z, z ∈ K → ∀ v, speed g z v = 1 → ‖stepProduct P u φ z (r k) v‖ ≤ B)
    (hmeas : ∀ k z, z ∈ K → AEStronglyMeasurable
      (fun x => stepProduct P u φ z (r k) (radial g z x)) (ballLaw g z))
    (hbase : ∀ k, AEStronglyMeasurable
      (fun z => (n : ℝ) * angular g z (stepProduct P u φ z (r k)) * density g z)
      (volume.restrict K)) :
    Tendsto (fun k => ∫ z in K, (n : ℝ) * angular g z (stepProduct P u φ z (r k)) * density g z)
      atTop (𝓝 (∫ z in K, pairing g u φ z * density g z)) := by
  have hc : ContinuousOn (density g) K := by
    intro z hz
    have hgc : ContinuousAt g z := continuousAt_pi.mpr fun a =>
      continuousAt_pi.mpr fun b => ((hg.2.2 a b).contDiffAt (hg.1.mem_nhds (hKU hz))).continuousAt
    exact (((continuous_id.matrix_det.sqrt).continuousAt).comp hgc).continuousWithinAt
  apply tendsto_integral_of_dominated_convergence
    (fun z => (n : ℝ) * B * ‖density g z‖) hbase
  · exact (hc.norm.const_mul _).integrableOn_compact hK
  · intro k
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hgz := hg.2.1 z (hKU hz)
    let := ballLaw_probability hgz
    have hbound : ∀ᵐ x ∂ballLaw g z, ‖stepProduct P u φ z (r k) (radial g z x)‖ ≤ B :=
      (ballLaw_unit hn hgz).mono fun x hx => hb k z hz _ hx
    have hle := norm_integral_le_of_norm_le_const hbound
    simp only [probReal_univ,mul_one] at hle
    rw [norm_mul,norm_mul,Real.norm_natCast,angular_integral]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)) (norm_nonneg _)
  · have hsub : volume.restrict K ≤ volume.restrict U := Measure.restrict_mono hKU le_rfl
    filter_upwards [ae_restrict_mem hK.measurableSet,ae_mono hsub (ae_diff hg.1 hu),
      ae_mono hsub (ae_diff hg.1 hφ)] with z hz hdu hdφ
    exact (angular_product_limit hn (hg.2.1 z (hKU hz)) hdu hdφ (hP z hz)
      hr (fun k => hb k z hz) (fun k => hmeas k z hz)).mul_const _

theorem compact_bounded {K : Set (Domain m n)} (hK : IsCompact K)
    {b : Domain m n → ℝ} (hb : ∀ z ∈ K, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, |b w| ≤ C) :
    ∃ B, ∀ z ∈ K, |b z| ≤ B := by
  obtain ⟨_,_,B,hB⟩ := compact_uniform hK (P := fun z _ c => |b z| ≤ c)
    (fun _ _ _ _ _ _ _ h hc => hc.trans h) (by
      intro z hz
      obtain ⟨C,hc⟩ := hb z hz
      exact ⟨_,hc,1,one_pos,C,fun _ hy => hy⟩)
  exact ⟨B,hB⟩

def weightedQuotient (g : MetricField m n) (P : Flow m n) (u φ : Domain m n → ℝ)
    (r : ℝ) (z : Domain m n) :=
  (n : ℝ) * angular g z (geodesicQuotient P u z r) * (φ z * density g z)

theorem compact_fatou {g : MetricField m n} {P : Flow m n}
    {b φ : Domain m n → ℝ} {K : Set (Domain m n)}
    (hn : 0 < n) (hg : Regular U g) (hK : IsCompact K) (hKU : K ⊆ U)
    (hs : supports U g u b) (hb : AEStronglyMeasurable b (volume.restrict U))
    (hl : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, |b w| ≤ C)
    (hφ : ContinuousOn φ U) (hpos : ∀ z ∈ U, 0 ≤ φ z)
    (hP : ∀ z ∈ K, ∀ v, speed g z v = 1 → P z v 0 = (z.2,v) ∧
      ∀ᶠ s in 𝓝 0, spray U g P z v s)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    {B : ℝ} (hB : ∀ k z, z ∈ K → ∀ v, speed g z v = 1 → geodesicQuotient P u z (r k) v ≤ B)
    (hint : ∀ k z, z ∈ K → Integrable
      (fun x => geodesicQuotient P u z (r k) (radial g z x)) (ballLaw g z))
    (hbase : ∀ k, IntegrableOn (weightedQuotient g P u φ (r k)) K)
    {L : ℝ} (hlim : Tendsto (fun k => ∫ z in K, weightedQuotient g P u φ (r k) z) atTop (𝓝 L)) :
    L ≤ ∫ z in K, b z * φ z * density g z := by
  let w := fun z => φ z * density g z
  have hw : ContinuousOn w K := by
    refine (hφ.mono hKU).mul ?_
    intro z hz
    have hgc : ContinuousAt g z := continuousAt_pi.mpr fun a =>
      continuousAt_pi.mpr fun c => ((hg.2.2 a c).contDiffAt (hg.1.mem_nhds (hKU hz))).continuousAt
    exact (((continuous_id.matrix_det.sqrt).continuousAt).comp hgc).continuousWithinAt
  have hw0 : ∀ z ∈ K, 0 ≤ w z := fun z hz => mul_nonneg (hpos z (hKU hz)) (Real.sqrt_nonneg _)
  have hsub : volume.restrict K ≤ volume.restrict U := Measure.restrict_mono hKU le_rfl
  have hib : Integrable (fun z => b z * w z) (volume.restrict K) := by
    obtain ⟨C,hC⟩ := compact_bounded hK (fun z hz => hl z (hKU hz))
    apply Integrable.mono' ((hw.norm.const_mul C).integrableOn_compact hK)
    · exact (hb.mono_measure hsub).mul (hw.aestronglyMeasurable hK.measurableSet)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  simp only [mul_assoc]
  refine reverseFatou (volume.restrict K) _ (fun z => b z * w z)
    (fun z => (n : ℝ) * B * w z) _ hbase hib ((hw.const_mul _).integrableOn_compact hK)
    ?_ ?_ hlim
  · intro k
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hp := hg.2.1 z (hKU hz)
    let := ballLaw_probability hp
    unfold weightedQuotient
    rw [angular_integral]
    apply mul_le_mul_of_nonneg_right _ (hw0 z hz)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hle := integral_mono_ae (hint k z hz) (integrable_const B)
      ((ballLaw_unit hn hp).mono fun x hx => hB k z hz _ hx)
    simpa using hle
  · filter_upwards [ae_restrict_mem hK.measurableSet, ae_mono hsub hs.2] with z hz h
    obtain ⟨f,ht,hf,htf⟩ := h
    intro ε hε
    have hwz := hw0 z hz
    have hw1 : 0 < w z + 1 := by linarith
    filter_upwards [angular_upper hn hg (hKU hz) (hP z hz) hr
      (fun k => hB k z hz) (fun k => hint k z hz) ht hf htf
      (div_pos hε hw1)] with k hk
    apply (mul_le_mul_of_nonneg_right hk hwz).trans
    have he := div_mul_cancel₀ ε hw1.ne'
    nlinarith [div_pos hε hw1]


def energyIntegral (g : MetricField m n) (P : Flow m n) (u φ : Domain m n → ℝ)
    (K : Set (Domain m n)) (r : ℝ) :=
  ∫ z in K, (n : ℝ) * angular g z (stepProduct P u φ z r) * density g z

/-- The analytic passage from a family of reversible geodesic steps to the weak
inequality. The change of variables for the geodesic flow supplies the
finite-step identity in `reversible_steps` below. -/
theorem distribution_of_steps {g : MetricField m n} {P : Flow m n}
    {b φ : Domain m n → ℝ} {K S : Set (Domain m n)}
    (hn : 0 < n) (hg : Regular U g) (hu : LocallyLipschitzOn U u)
    (hb : AEStronglyMeasurable b (volume.restrict U))
    (hl : ∀ z ∈ U, ∃ C : ℝ, ∀ᶠ w in 𝓝 z, |b w| ≤ C)
    (hs : supports U g u b) (hφ : test U φ) (hpos : ∀ z ∈ U, 0 ≤ φ z)
    (hK : IsCompact K) (hS : IsCompact S) (hKS : K ⊆ S) (hSU : S ⊆ U)
    (hsupp : tsupport φ ⊆ K)
    {a D A : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hP : ∀ z ∈ K, ∀ v, speed g z v = 1 → P z v 0 = (z.2,v) ∧
      ∀ t : ℝ, |t| < a → spray U g P z v t ∧ (z.1,(P z v t).1) ∈ S ∧
        ‖(P z v t).2‖ ≤ D ∧ ‖acceleration g (z.1,(P z v t).1) (P z v t).2‖ ≤ A)
    (hqi : ∀ r : ℝ, 0 < r → r < a → ∀ z ∈ K, Integrable
      (fun x => geodesicQuotient P u z r (radial g z x)) (ballLaw g z))
    (hqb : ∀ r : ℝ, 0 < r → r < a → IntegrableOn (weightedQuotient g P u φ r) K)
    (hpm : ∀ r : ℝ, r ≠ 0 → |r| < a → ∀ z ∈ K, AEStronglyMeasurable
      (fun x => stepProduct P u φ z r (radial g z x)) (ballLaw g z))
    (hpb : ∀ r : ℝ, r ≠ 0 → |r| < a → AEStronglyMeasurable
      (fun z => (n : ℝ) * angular g z (stepProduct P u φ z r) * density g z)
      (volume.restrict K))
    (hrev : ∀ r : ℝ, 0 < r → r < a →
      (∫ z in K, weightedQuotient g P u φ r z) =
        -(energyIntegral g P u φ K r + energyIntegral g P u φ K (-r)) / 2) :
    (∫ z in U, -pairing g u φ z * density g z) ≤
      ∫ z in U, b z * φ z * density g z := by
  have hKU := hKS.trans hSU
  have h0 : |(0:ℝ)| < a := by simpa
  have hinit : ∀ z ∈ K, ∀ v, speed g z v = 1 →
      P z v 0 = (z.2,v) ∧ spray U g P z v 0 :=
    fun z hz v hv => ⟨(hP z hz v hv).1, ((hP z hz v hv).2 0 h0).1⟩
  obtain ⟨R,hR,B,hB⟩ := geodesic_uniform hg.1 hu hs hK hKU D A hA
  obtain ⟨r,_,hr,hrlim⟩ := exists_seq_strictAnti_tendsto' (lt_min ha hR)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS (hu.mono hSU)
  obtain ⟨M,hM⟩ := test_global hg.1 hφ
  let I := ∫ z in K, pairing g u φ z * density g z
  have hconv : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝[≠] 0) → (∀ k, t k ≠ 0) →
      (∀ k, |t k| < a) → Tendsto (fun k => energyIntegral g P u φ K (t k)) atTop (𝓝 I) := by
    intro t ht ht0 hta
    refine weighted_integral_limit hn hg hK hKU hu hφ.2.2 hinit ht
      (B := (L * D) * (M * D)) ?_ (fun k => hpm _ (ht0 k) (hta k))
      (fun k => hpb _ (ht0 k) (hta k))
    intro k z hz v hv
    have hvel : ∀ s ∈ Ioo (-a) a, HasDerivAt (fun s => (P z v s).1) (P z v s).2 s ∧
        ‖(P z v s).2‖ ≤ D := by
      intro s hsa
      have hh := (hP z hz v hv).2 s (abs_lt.mpr hsa)
      exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (p := P z v s)).comp_hasDerivAt s hh.1.2,hh.2.2.1⟩
    have hd : dist (P z v (t k)).1 z.2 ≤ D * |t k| := by
      have h := (convex_Ioo (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => (P z v s).1) (f' := fun s => (P z v s).2)
        (fun s hs => (hvel s hs).1.hasDerivWithinAt) (fun s hs => (hvel s hs).2)
        (abs_lt.mp h0) (abs_lt.mp (hta k))
      simpa only [(hinit z hz v hv).1,dist_eq_norm,sub_zero,Real.norm_eq_abs] using h
    have hy := ((hP z hz v hv).2 (t k) (hta k)).2.1
    rw [stepProduct,norm_mul]
    exact mul_le_mul (step_bound hL (hKS hz) hy (ht0 k) hd)
      (step_bound hM.lipschitzOnWith (hKS hz) hy (ht0 k) hd) (norm_nonneg _)
      ((norm_nonneg _).trans (step_bound hL (hKS hz) hy (ht0 k) hd))
  have hrp : ∀ k, 0 < r k := fun k => (hr k).1
  have hra : ∀ k, r k < a := fun k => (lt_min_iff.mp (hr k).2).1
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrlim,Eventually.of_forall hrp⟩
  have hrabs : ∀ k, |r k| < a := fun k => by rw [abs_of_pos (hrp k)]; exact hra k
  have hc1 := hconv r (hr'.mono_right (nhdsGT_le_nhdsNE 0)) (fun k => (hrp k).ne') hrabs
  have hneg : ∀ k, -r k ≠ 0 := fun k => neg_ne_zero.mpr (hrp k).ne'
  have hc2 := hconv (fun k => -r k) (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [neg_zero] using hrlim.neg,Eventually.of_forall hneg⟩)
    hneg (fun k => by rw [abs_neg]; exact hrabs k)
  have hlim : Tendsto (fun k => ∫ z in K, weightedQuotient g P u φ (r k) z) atTop
      (𝓝 (-I)) := by
    rw [show -I = -(I+I)/2 by ring]
    exact ((hc1.add hc2).neg.div_const 2).congr'
      (Eventually.of_forall fun k => (hrev _ (hrp k) (hra k)).symm)
  have hle : -I ≤ ∫ z in K, b z * φ z * density g z := by
    refine compact_fatou hn hg hK hKU hs hb hl hφ.2.2.continuousOn hpos
      ?_ hr' (B := B) ?_ (fun k => hqi _ (hrp k) (hra k))
      (fun k => hqb _ (hrp k) (hra k)) hlim
    · intro z hz v hv
      refine ⟨(hinit z hz v hv).1,?_⟩
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ha) ha] with s hs'
      exact ((hP z hz v hv).2 s (abs_lt.mpr hs')).1
    · intro k z hz v hv
      have hh := hP z hz v hv
      have hv' := (hh.2 0 h0).2.2.1
      rw [hh.1] at hv'
      refine hB z hz _ (hrp k) (lt_min_iff.mp (hr k).2).2 P v hh.1 hv' ?_
      intro s hs'
      have h := hh.2 s ((abs_le.mpr hs').trans_lt (hra k))
      exact ⟨h.1,h.2.2.2⟩
  have hp : ∀ z ∉ K, pairing g u φ z * density g z = 0 := by
    intro z hz
    have hzero := notMem_tsupport_iff_eventuallyEq.mp (mt (@hsupp z) hz)
    have hslice : slice φ z.1 =ᶠ[𝓝 z.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hzero
    simp [pairing,dx,hslice.fderiv_eq]
  have hq : ∀ z ∉ K, b z * φ z * density g z = 0 := by
    intro z hz
    have hzero := notMem_tsupport_iff_eventuallyEq.mp (mt (@hsupp z) hz)
    simp [show φ z = 0 from hzero.self_of_nhds]
  simp only [neg_mul,integral_neg]
  unfold I at hle
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hp,
    setIntegral_eq_integral_of_forall_compl_eq_zero hq] at hle
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hp z (mt (@hKU z) hz)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hq z (mt (@hKU z) hz))]
  exact hle
section Hamilton
open Specs.D13Unified.Ch11.Hamiltonian Specs.D13Unified.Ch11.Flow
open D13Unified.Ch06.StateDerivative D13Unified.Ch11.Hamiltonian
open scoped Matrix.Norms.Elementwise
open private Geo0702.OrthogonalGroup.smooth_matrix_inv from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup

def position (x : Phase n) : V n := fun i => x (Fin.castAdd n i)
def momentum (x : Phase n) : V n := fun i => x (Fin.natAdd n i)

def cotangent (U : Set (Domain m n)) (t : V m) : Set (Phase n) :=
  {x | (t, position x) ∈ U ∧ momentum x ≠ 0}

def dualSpeed (g : MetricField m n) (t : V m) (x : Phase n) :=
  Real.sqrt (momentum x ⬝ᵥ ((g (t,position x))⁻¹ *ᵥ momentum x))

theorem position_smooth : ContDiff ℝ ∞ (position (n := n)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (n+n) => ℝ) (Fin.castAdd n i)

theorem momentum_smooth : ContDiff ℝ ∞ (momentum (n := n)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (n+n) => ℝ) (Fin.natAdd n i)

theorem cotangent_open (hU : IsOpen U) (t : V m) : IsOpen (cotangent U t) :=
  (hU.preimage (continuous_const.prodMk position_smooth.continuous)).inter
    (isOpen_ne_fun momentum_smooth.continuous continuous_const)

theorem dualSpeed_smooth {g : MetricField m n} (hg : Regular U g) (t : V m) :
    ContDiffOn ℝ 2 (dualSpeed g t) (cotangent U t) := by
  intro x hx
  have h : ContDiffAt ℝ ∞ g (t,position x) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hg.2.2 i j).contDiffAt (hg.1.mem_nhds hx.1)
  have hpd := hg.2.1 _ hx.1
  have hin := Geo0702.OrthogonalGroup.smooth_matrix_inv h hpd.det_pos.ne'
  have hm : ContDiffAt ℝ ∞ (fun y : Phase n => (g (t,position y))⁻¹) x :=
    hin.comp (f := fun y : Phase n => (t,position y)) x (contDiffAt_const.prodMk position_smooth.contDiffAt)
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun y : Phase n => momentum y i) x :=
    fun i => contDiffAt_pi.mp momentum_smooth.contDiffAt i
  have hpos : 0 < momentum x ⬝ᵥ ((g (t,position x))⁻¹ *ᵥ momentum x) := by
    simpa using hpd.inv.dotProduct_mulVec_pos hx.2
  have he : ContDiffAt ℝ ∞ (fun y : Phase n =>
      momentum y ⬝ᵥ ((g (t,position y))⁻¹ *ᵥ momentum y)) x := by
    simp only [mulVec,dotProduct]
    exact ContDiffAt.sum fun i _ => (hp i).mul (ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j).mul (hp j))
  exact ((he.sqrt hpos.ne').of_le (by simp)).contDiffWithinAt

theorem phase_exchange {Ω : Set (Phase n)} (hΩ : IsOpen Ω) {H : Phase n → ℝ}
    (hH : ContDiffOn ℝ 2 H Ω) (r : ℝ) (f h : Phase n → ℝ) :
    let F := equation Ω hΩ H hH
    (∫ x in timeDomainValue F r, h x * f (flow F r x)) =
      ∫ y in timeDomainValue F (-r), f y * h (flow F (-r) y) := by
  intro F
  obtain ⟨ho,_,him,⟨e,he,_,heq,hei,hc,_⟩,hdet⟩ := time_maps n Ω hΩ H hH r
  have hd : ∀ x ∈ timeDomainValue F r, HasFDerivWithinAt (flow F r)
      (fderiv ℝ (flow F r) x) (timeDomainValue F r) x := by
    intro x hx
    rw [he,heq] at hc
    exact ((hc.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (flow F r) (timeDomainValue F r) := by
    simpa only [he,heq] using e.injOn
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet hd hinj]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  have hi : flow F (-r) (flow F r x) = x := by
    have hxe : x ∈ e.source := by rw [he]; exact hx
    simpa only [hei,heq] using e.left_inv hxe
  dsimp only
  rw [hi, hdet x hx,abs_one,one_smul,mul_comm]

def cotangentEquation {g : MetricField m n} (hg : Regular U g) (t : V m) :=
  equation _ (cotangent_open hg.1 t) _ (dualSpeed_smooth hg t)

theorem cotangent_energy {g : MetricField m n} (hg : Regular U g) (t : V m)
    {r : ℝ} {x : Phase n} (hx : x ∈ timeDomainValue (cotangentEquation hg t) r) :
    dualSpeed g t (flow (cotangentEquation hg t) r x) = dualSpeed g t x := by
  let F := cotangentEquation hg t
  have h := flow_ivp F (equation_contDiffOn (cotangent_open hg.1 t) (dualSpeed_smooth hg t)) hx.1
  have h' := energy n _ (cotangent_open hg.1 t) _ (dualSpeed_smooth hg t)
    (flowInterval F x) (fun s => flow F s x) h.1 0 h.2.1 r hx.2
  exact h'.trans (congrArg (dualSpeed g t) h.2.2)

/-- Phase-space exchange with any radial cutoff. The two integration domains
are the actual forward and backward survival sets. -/
theorem cotangent_exchange {g : MetricField m n} (hg : Regular U g) (t : V m)
    (r : ℝ) (f h : V n → ℝ) (χ : ℝ → ℝ) :
    let F := cotangentEquation hg t
    (∫ x in timeDomainValue F r,
      χ (dualSpeed g t x) * h (position x) * f (position (flow F r x))) =
    ∫ y in timeDomainValue F (-r),
      χ (dualSpeed g t y) * f (position y) * h (position (flow F (-r) y)) := by
  intro F
  refine (phase_exchange (cotangent_open hg.1 t) (dualSpeed_smooth hg t) r
    (fun x => f (position x)) (fun x => χ (dualSpeed g t x) * h (position x))).trans ?_
  apply setIntegral_congr_fun (time_maps n _ (cotangent_open hg.1 t) _
    (dualSpeed_smooth hg t) r).2.1.measurableSet
  intro y hy
  dsimp only
  change f (position y) * (χ (dualSpeed g t (flow F (-r) y)) * h (position (flow F (-r) y))) = _
  rw [cotangent_energy hg t hy]
  ring
end Hamilton

section FiberVolume
open scoped MatrixOrder
variable {g : MetricField m n} {z : Domain m n}

def unitVolume (n : ℕ) := volume.real {v : V n | Real.sqrt (v ⬝ᵥ v) < 1}

theorem det_action (M : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (toLin' M) = M.det := by
  rw [← LinearMap.det_toMatrix']
  simp

theorem disk_volume (hg : (g z).PosDef) :
    density g z * volume.real (disk g z) = unitVolume n := by
  let A := CFC.sqrt (g z)
  have ha : A * A = g z := CFC.sqrt_mul_sqrt_self _ hg.posSemidef.nonneg
  have hs : A.IsHermitian := (CFC.sqrt_nonneg (g z)).posSemidef.isHermitian
  have ht : Aᵀ = A := by ext i j; simpa using hs.apply i j
  have hd : density g z = |A.det| := by
    unfold density
    rw [← ha,det_mul,← sq,Real.sqrt_sq_eq_abs]
  have hp : 0 < |A.det| := hd ▸ (show 0 < density g z from Real.sqrt_pos.mpr hg.det_pos)
  have hne : LinearMap.det (toLin' A) ≠ 0 := by rw [det_action]; exact abs_pos.mp hp
  have he : disk g z = toLin' A ⁻¹' {v : V n | Real.sqrt (v ⬝ᵥ v) < 1} := by
    ext v
    simp only [disk,mem_ofPred_eq,mem_preimage,speed_eq,toLin'_apply]
    rw [← ha,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,ht]
  rw [hd,he]
  unfold Measure.real unitVolume
  rw [Measure.addHaar_preimage_linearMap volume hne,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),det_action,abs_inv,← mul_assoc,
    mul_inv_cancel₀ hp.ne',one_mul]
  rfl

theorem unitVolume_pos (n : ℕ) : 0 < unitVolume n := by
  let G : MetricField 0 n := fun _ => 1
  have h : (G 0).PosDef := Matrix.PosDef.one
  rw [← disk_volume h]
  exact mul_pos (Real.sqrt_pos.mpr h.det_pos) (disk_pos h)

def codisk (g : MetricField m n) (z : Domain m n) :=
  {p : V n | Real.sqrt (p ⬝ᵥ ((g z)⁻¹ *ᵥ p)) < 1}

theorem codisk_integral (hg : (g z).PosDef) (F : V n → ℝ) :
    (∫ p in codisk g z, F (radial g z ((g z)⁻¹ *ᵥ p))) =
      unitVolume n * (angular g z F * density g z) := by
  let M := g z
  have h1 : M⁻¹ * M = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
  have h2 : M * M⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
  let L := LinearMap.toContinuousLinearMap (toLin' M)
  have hl : ∀ v, L v = M *ᵥ v := fun v => rfl
  have hi (v) : M⁻¹ *ᵥ L v = v := by rw [hl,mulVec_mulVec,h1,one_mulVec]
  have he : codisk g z = L '' disk g z := by
    have hh : ∀ v, L v ∈ codisk g z ↔ v ∈ disk g z := by
      intro v
      change Real.sqrt (L v ⬝ᵥ (M⁻¹ *ᵥ L v)) < 1 ↔ speed g z v < 1
      rw [hi,hl,dotProduct_comm,speed_eq]
    ext p
    constructor
    · intro hp
      have h : L (M⁻¹ *ᵥ p) = p := by rw [hl, mulVec_mulVec, h2, one_mulVec]
      exact ⟨_,(hh _).mp (h.symm ▸ hp),h⟩
    · rintro ⟨v,hv,rfl⟩
      exact (hh v).mpr hv
  have hin : Function.Injective L := Function.LeftInverse.injective (g := fun p => M⁻¹ *ᵥ p) hi
  have hd : |L.det| = (density g z)^2 := by
    change |LinearMap.det (toLin' (g z))| = _
    rw [det_action,abs_of_pos hg.det_pos,density,Real.sq_sqrt hg.det_pos.le]
  rw [he, integral_image_eq_integral_abs_det_fderiv_smul volume (disk_measurable g z)
    (f' := fun _ => L) (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) hin.injOn]
  change (∫ v in disk g z, |L.det| • F (radial g z (M⁻¹ *ᵥ L v))) = _
  simp only [hi,hd,smul_eq_mul,integral_const_mul]
  rw [← disk_volume hg]
  change (density g z)^2 * _ = _ * (((∫ v in disk g z, F (radial g z v)) /
    volume.real (disk g z)) * density g z)
  have hne := (disk_pos hg).ne'
  field_simp
end FiberVolume

section Legendre
open private Geo0702.OrthogonalGroup.smooth_matrix_inv from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup
open Specs.D13Unified.Ch11.Hamiltonian Specs.D13Unified.Ch11.Flow
open D13Unified.Ch06.StateDerivative D13Unified.Ch11.Hamiltonian
open scoped Matrix.Norms.Elementwise
variable {g : MetricField m n} {t : V m} {x : Phase n}

def lifted (g : MetricField m n) (t : V m) (x : Phase n) :=
  (g (t,position x))⁻¹ *ᵥ momentum x

def metricDerivative (g : MetricField m n) (z : Domain m n) (v : V n) :=
  Matrix.of fun i j => fderiv ℝ (fun y => g (z.1,y) i j) z.2 v

theorem lifted_smooth (hg : Regular U g) (hx : x ∈ cotangent U t) :
    ContDiffAt ℝ ∞ (lifted g t) x := by
  have h : ContDiffAt ℝ ∞ g (t,position x) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hg.2.2 i j).contDiffAt (hg.1.mem_nhds hx.1)
  have hin := Geo0702.OrthogonalGroup.smooth_matrix_inv h (hg.2.1 _ hx.1).det_pos.ne'
  have hm : ContDiffAt ℝ ∞ (fun y : Phase n => (g (t,position y))⁻¹) x :=
    hin.comp (f := fun y : Phase n => (t,position y)) x (contDiffAt_const.prodMk position_smooth.contDiffAt)
  apply contDiffAt_pi.mpr
  intro i
  simp only [lifted,mulVec,dotProduct]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j).mul
    (contDiffAt_pi.mp momentum_smooth.contDiffAt j)

theorem lowered_lift (hg : Regular U g) (hx : x ∈ cotangent U t) :
    g (t,position x) *ᵥ lifted g t x = momentum x := by
  rw [lifted,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg.2.1 _ hx.1).det_pos.ne'),
    one_mulVec]

theorem dual_pos (hg : Regular U g) (hx : x ∈ cotangent U t) : 0 < dualSpeed g t x := by
  exact Real.sqrt_pos.mpr (by simpa using (hg.2.1 _ hx.1).inv.dotProduct_mulVec_pos hx.2)

theorem deriv_dot {c d : ℝ → V n} {v w : V n} {s : ℝ}
    (hc : HasDerivAt c v s) (hd : HasDerivAt d w s) :
    HasDerivAt (fun r => c r ⬝ᵥ d r) (v ⬝ᵥ d s + c s ⬝ᵥ w) s := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.mp hc) i).mul ((hasDerivAt_pi.mp hd) i)

theorem deriv_metric_action {c d : ℝ → V n} {v w : V n} {s : ℝ}
    (hg : Regular U g) (hz : (t,c s) ∈ U)
    (hc : HasDerivAt c v s) (hd : HasDerivAt d w s) :
    HasDerivAt (fun r => g (t,c r) *ᵥ d r)
      (metricDerivative g (t,c s) v *ᵥ d s + g (t,c s) *ᵥ w) s := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Pi.add_apply,metricDerivative,of_apply,mulVec,dotProduct,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  have h : DifferentiableAt ℝ (fun y => g (t,y) i j) (c s) :=
    (((hg.2.2 i j).contDiffAt (hg.1.mem_nhds hz)).differentiableAt (by simp)).comp
      (f := fun y => (t,y)) _ (hasFDerivAt_prodMk_right t (c s)).differentiableAt
  exact (h.hasFDerivAt.comp_hasDerivAt _ hc).mul (hasDerivAt_pi.mp hd j)

theorem metric_symm {z : Domain m n} (hg : (g z).PosDef) (v w : V n) :
    v ⬝ᵥ (g z *ᵥ w) = w ⬝ᵥ (g z *ᵥ v) := by
  have ht : (g z)ᵀ = g z := by ext i j; simpa using hg.isHermitian.apply i j
  rw [dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]

theorem dual_derivative (hg : Regular U g) (hx : x ∈ cotangent U t) (d : Phase n) :
    2 * dualSpeed g t x * fderiv ℝ (dualSpeed g t) x d =
      2 * (momentum d ⬝ᵥ lifted g t x) -
      lifted g t x ⬝ᵥ (metricDerivative g (t,position x) (position d) *ᵥ lifted g t x) := by
  let X := fun s : ℝ => x + s • d
  have hX : HasDerivAt X d 0 := by simpa [X] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x)
  have h0 : X 0 = x := by simp [X]
  have hp : HasDerivAt (fun s => momentum (X s)) (momentum d) 0 := by
    apply hasDerivAt_pi.mpr
    exact fun i => hasDerivAt_pi.mp hX (Fin.natAdd n i)
  have hq : HasDerivAt (fun s => position (X s)) (position d) 0 := by
    apply hasDerivAt_pi.mpr
    exact fun i => hasDerivAt_pi.mp hX (Fin.castAdd n i)
  have hv := ((lifted_smooth hg hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hX h0.symm
  have hm := deriv_metric_action (t := t) hg (by rw [h0]; exact hx.1) hq hv
  have hmem := hX.continuousAt.eventually ((cotangent_open hg.1 t).mem_nhds
    (show X 0 ∈ cotangent U t by rwa [h0]))
  have he : (fun s => g (t,position (X s)) *ᵥ (lifted g t ∘ X) s) =ᶠ[𝓝 0]
      fun s => momentum (X s) := hmem.mono fun s h => lowered_lift hg h
  have heq := (he.hasDerivAt_iff.mp hm).unique hp
  have hH := (((dualSpeed_smooth hg t).contDiffAt ((cotangent_open hg.1 t).mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hX h0.symm
  have he' : (fun s => (dualSpeed g t ∘ X) s ^ 2) =ᶠ[𝓝 0]
      fun s => momentum (X s) ⬝ᵥ (lifted g t ∘ X) s := by
    filter_upwards [hmem] with s h
    exact Real.sq_sqrt (by simpa [lifted] using
      (hg.2.1 _ h.1).inv.posSemidef.dotProduct_mulVec_nonneg (momentum (X s)))
  have hsq := (he'.hasDerivAt_iff.mp (hH.pow 2)).unique (deriv_dot hp hv)
  simp only [Function.comp_apply,h0,Nat.cast_ofNat, Nat.reduceSub,pow_one] at heq hsq
  rw [hsq]
  let b := fderiv ℝ (lifted g t) x d
  have haux : momentum x ⬝ᵥ b = lifted g t x ⬝ᵥ (g (t,position x) *ᵥ b) := by
    rw [metric_symm (hg.2.1 _ hx.1),lowered_lift hg hx,dotProduct_comm]
  rw [haux,eq_sub_of_add_eq' heq,dotProduct_sub,dotProduct_comm (lifted g t x) (momentum d)]
  ring


def velocity (g : MetricField m n) (t : V m) (x : Phase n) :=
  (dualSpeed g t x)⁻¹ • lifted g t x

theorem phase_position (hg : Regular U g) (hx : x ∈ cotangent U t) :
    position (vectorField (dualSpeed g t) x) = velocity g t x := by
  ext i
  have hp : position (e (Fin.natAdd n i)) = (0 : V n) := by
    ext j
    have hne : Fin.castAdd n j ≠ Fin.natAdd n i := by intro hh; have := congrArg Fin.val hh; change j.val = n + i.val at this; omega
    simp only [position,e,Pi.single_apply,ite_eq_right hne,Pi.zero_apply]
  have hm : momentum (e (Fin.natAdd n i)) = e i := by
    ext j; simp [momentum,e,Pi.single_apply]
  have hz : metricDerivative g (t,position x) 0 = 0 := by ext; simp [metricDerivative]
  have h := dual_derivative hg hx (e (Fin.natAdd n i))
  rw [hp,hm,hz,zero_mulVec,dotProduct_zero,sub_zero,show e i = Pi.single i (1:ℝ) from rfl,
    single_dotProduct,one_mul] at h
  simp only [position,vectorField,Fin.addCases_left,velocity,Pi.smul_apply,smul_eq_mul]
  rw [inv_mul_eq_div,eq_div_iff (dual_pos hg hx).ne']
  unfold e at h
  linarith

def force (g : MetricField m n) (z : Domain m n) (v : V n) : V n :=
  fun i => (v ⬝ᵥ (metricDerivative g z (e i) *ᵥ v)) / 2

theorem phase_momentum (hg : Regular U g) (hx : x ∈ cotangent U t) :
    momentum (vectorField (dualSpeed g t) x) =
    dualSpeed g t x • force g (t,position x) (velocity g t x) := by
  ext i
  have hp : position (e (Fin.castAdd n i)) = e i := by
    ext j; simp [position,e,Pi.single_apply,(Fin.castAdd_injective n n).eq_iff]
  have hm : momentum (e (Fin.castAdd n i)) = (0 : V n) := by
    ext j
    have hne : Fin.natAdd n j ≠ Fin.castAdd n i := by intro hh; have := congrArg Fin.val hh; change n + j.val = i.val at this; omega
    simp only [momentum,e,Pi.single_apply,ite_eq_right hne,Pi.zero_apply]
  have h := dual_derivative hg hx (e (Fin.castAdd n i))
  rw [hp,hm,zero_dotProduct,mul_zero,zero_sub] at h
  simp only [momentum,vectorField,Fin.addCases_right,velocity,force,Pi.smul_apply,smul_eq_mul,
    mulVec_smul,smul_dotProduct,dotProduct_smul]
  have hn := (dual_pos hg hx).ne'
  field_simp
  unfold e at *
  linarith

theorem acceleration_formula (hg : Regular U g) {z : Domain m n} (hz : z ∈ U) (v : V n) :
    acceleration g z v =
      (g z)⁻¹ *ᵥ (force g z v - metricDerivative g z v *ᵥ v) := by
  let d := fun i j => dx (fun y => g (z.1,y) i j) z.2
  have hsym (i j a : Fin n) : d i j a = d j i a := by
    have h : (fun y => g (z.1,y) i j) =ᶠ[𝓝 z.2] fun y => g (z.1,y) j i := by
      have hc : ContinuousAt (fun y : V n => (z.1,y)) z.2 := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.eventually (hg.1.mem_nhds hz)] with y hy
      simpa using (hg.2.1 _ hy).isHermitian.apply j i
    exact congrArg (fun L : V n →L[ℝ] ℝ => L (e a)) h.fderiv_eq
  have hc (i j : Fin n) : metricDerivative g z v i j = ∑ k, v k * d i j k :=
    expand_derivative _ _ _
  let T := fun l i j => (d j l i + d i l j - d i j l) / 2 * v i * v j
  have hf (l : Fin n) : (force g z v - metricDerivative g z v *ᵥ v) l =
      ∑ i, ∑ j, -T l i j := by
    have h1 : (metricDerivative g z v *ᵥ v) l = ∑ i, ∑ j, v i * d j l i * v j := by
      simp only [mulVec,dotProduct,hc,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym l j]
    have h2 : (metricDerivative g z v *ᵥ v) l = ∑ i, ∑ j, v j * d i l j * v i := by
      rw [h1,Finset.sum_comm]
    have h3 : force g z v l = ∑ i, ∑ j, v i * (d i j l * v j) / 2 := by
      simp only [force,mulVec,dotProduct,Finset.mul_sum,Finset.sum_div]
      rfl
    rw [Pi.sub_apply,h3]
    conv_lhs => rhs; rw [show (metricDerivative g z v *ᵥ v) l =
      (∑ i, ∑ j, v i * d j l i * v j) / 2 + (∑ i, ∑ j, v j * d i l j * v i) / 2 by linarith]
    simp only [Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold T; ring
  ext k
  change -(∑ i, ∑ j, gamma g z k i j * v i * v j) =
    ∑ l, (g z)⁻¹ k l * (force g z v - metricDerivative g z v *ᵥ v) l
  simp only [hf,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold gamma
  simp only [Finset.sum_div,Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold T d
  ring

def trajectory (hg : Regular U g) (t : V m) (x : Phase n) (s : ℝ) :=
  flow (cotangentEquation hg t) s x

theorem trajectory_deriv (hg : Regular U g) {s : ℝ}
    (hx : x ∈ timeDomainValue (cotangentEquation hg t) s) :
    trajectory hg t x s ∈ cotangent U t ∧
    HasDerivAt (trajectory hg t x) (vectorField (dualSpeed g t) (trajectory hg t x s)) s := by
  have h := flow_ivp (cotangentEquation hg t)
    (equation_contDiffOn (cotangent_open hg.1 t) (dualSpeed_smooth hg t)) hx.1
  have hy : trajectory hg t x s ∈ cotangent U t := h.1.2.1 _ hx.2
  refine ⟨hy,?_⟩
  rw [← equation_eval (cotangent_open hg.1 t) (dualSpeed_smooth hg t) hy]
  exact h.1.2.2 _ hx.2

theorem projected_deriv (hg : Regular U g) {s : ℝ}
    (hx : x ∈ timeDomainValue (cotangentEquation hg t) s) :
    let X := trajectory hg t x
    let c := position ∘ X
    let v := velocity g t ∘ X
    HasDerivAt c (v s) s ∧ HasDerivAt v (acceleration g (t,c s) (v s)) s := by
  intro X c v
  obtain ⟨hy,hd⟩ := trajectory_deriv hg hx
  have hc : HasDerivAt c (v s) s := by
    change HasDerivAt c (velocity g t (X s)) s
    rw [← phase_position hg hy]
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp hd (Fin.castAdd n i)
  refine ⟨hc,?_⟩
  let H := dualSpeed g t x
  have hp : HasDerivAt (momentum ∘ X) (H • force g (t,c s) (v s)) s := by
    have h : momentum (vectorField (dualSpeed g t) (X s)) = H • force g (t,c s) (v s) := by
      rw [phase_momentum hg hy,show dualSpeed g t (X s) = H from cotangent_energy hg t hx]
      rfl
    rw [← h]
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp hd (Fin.natAdd n i)
  have hv : DifferentiableAt ℝ v s := by
    have hh := ((dualSpeed_smooth hg t).contDiffAt
      ((cotangent_open hg.1 t).mem_nhds hy)).differentiableAt (by simp)
    have h : DifferentiableAt ℝ (velocity g t) (X s) :=
      (hh.inv (dual_pos hg hy).ne').smul ((lifted_smooth hg hy).differentiableAt (by simp))
    exact h.comp s hd.differentiableAt
  have hnear : ∀ᶠ r in 𝓝 s, x ∈ timeDomainValue (cotangentEquation hg t) r :=
    Filter.Eventually.mono ((flowInterval (cotangentEquation hg t) x).isOpen.mem_nhds hx.2) fun r hr => ⟨hx.1,hr⟩
  have he : (fun r => g (t,c r) *ᵥ v r) =ᶠ[𝓝 s] fun r => H⁻¹ • momentum (X r) := by
    filter_upwards [hnear] with r hr
    have hy' := (trajectory_deriv hg hr).1
    change g (t,position (X r)) *ᵥ ((dualSpeed g t (X r))⁻¹ • lifted g t (X r)) = _
    rw [mulVec_smul,lowered_lift hg hy', show dualSpeed g t (X r) = H from cotangent_energy hg t hr]
  have hq := (he.hasDerivAt_iff.mp (deriv_metric_action (t := t) hg hy.1 hc hv.hasDerivAt)).unique
    (hp.const_smul H⁻¹)
  rw [inv_smul_smul₀ (dual_pos hg (show x ∈ cotangent U t from hx.1)).ne'] at hq
  rw [acceleration_formula hg (show (t,c s) ∈ U from hy.1),← eq_sub_of_add_eq' hq,
    mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg.2.1 (t,c s) hy.1).det_pos.ne'),
    one_mulVec]
  exact hv.hasDerivAt

def joinPhase (q p : V n) : Phase n := Fin.addCases q p

@[simp] theorem position_join (q p : V n) : position (joinPhase q p) = q := by
  ext i; simp [position,joinPhase]

@[simp] theorem momentum_join (q p : V n) : momentum (joinPhase q p) = p := by
  ext i; simp only [momentum,joinPhase,Fin.addCases_right]

def initial (g : MetricField m n) (z : Domain m n) (v : V n) :=
  joinPhase z.2 (g z *ᵥ v)

def geodesic (hg : Regular U g) : Flow m n := fun z v s =>
  let y := trajectory hg z.1 (initial g z v) s
  (position y,velocity g z.1 y)

theorem initial_lift {z : Domain m n} (hp : (g z).PosDef) (v : V n) :
    lifted g z.1 (initial g z v) = v := by
  simp only [lifted,initial,position_join,momentum_join,Prod.mk.eta,mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),one_mulVec]

theorem initial_energy {z : Domain m n} (hp : (g z).PosDef) (v : V n) :
    dualSpeed g z.1 (initial g z v) = speed g z v := by
  change Real.sqrt (momentum (initial g z v) ⬝ᵥ lifted g z.1 (initial g z v)) = _
  rw [initial_lift hp,initial,momentum_join,dotProduct_comm,speed_eq]

theorem geodesic_zero {z : Domain m n} (hg : Regular U g) (hz : z ∈ U)
    {v : V n} (hv : speed g z v = 1) :
    initial g z v ∈ timeDomainValue (cotangentEquation hg z.1) 0 ∧
      geodesic hg z v 0 = (z.2,v) := by
  have hp := hg.2.1 _ hz
  have he := (initial_energy hp v).trans hv
  have hx : initial g z v ∈ cotangent U z.1 := by
    refine ⟨by simpa [initial] using hz,?_⟩
    intro h0
    simp [dualSpeed,h0] at he
  have hh := D13Unified.Ch11.Flow.flow_zero (cotangentEquation hg z.1)
    (equation_contDiffOn _ _) _ hx
  refine ⟨hh.1,?_⟩
  unfold geodesic trajectory
  simp only [hh.2,velocity,he,inv_one,one_smul,initial_lift hp]
  simp [initial]

theorem geodesic_spray {z : Domain m n} (hg : Regular U g) {v : V n} {r : ℝ}
    (hx : initial g z v ∈ timeDomainValue (cotangentEquation hg z.1) r) :
    spray U g (geodesic hg) z v r := by
  obtain ⟨hc,hv⟩ := projected_deriv hg hx
  refine ⟨(trajectory_deriv hg hx).1.1,?_⟩
  exact hc.prodMk hv


theorem geodesic_local {z : Domain m n} (hg : Regular U g) (hz : z ∈ U)
    {v : V n} (hv : speed g z v = 1) :
    geodesic hg z v 0 = (z.2,v) ∧ ∀ᶠ r in 𝓝 0, spray U g (geodesic hg) z v r := by
  obtain ⟨hx,he⟩ := geodesic_zero hg hz hv
  refine ⟨he,?_⟩
  filter_upwards [(flowInterval (cotangentEquation hg z.1) (initial g z v)).isOpen.mem_nhds hx.2]
    with r hr
  exact geodesic_spray hg ⟨hx.1,hr⟩
end Legendre
section Joint
open D13Unified D13Unified.Ch06.StateDerivative D13Unified.Ch11.Hamiltonian
open Specs.D13Unified.Ch11.Hamiltonian Specs.D13Unified.Ch11.Flow
open Specs.D13Unified.Ch01.SolutionConcepts
open scoped Matrix.Norms.Elementwise
open private Geo0702.OrthogonalGroup.smooth_matrix_inv from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.OrthogonalGroup
variable {g : MetricField m n}

def phaseSet (U : Set (Domain m n)) : Set (V m × Phase n) :=
  {y | y.2 ∈ cotangent U y.1}

theorem phase_open (ho : IsOpen U) : IsOpen (phaseSet U) := by
  exact (ho.preimage (continuous_fst.prodMk (position_smooth.continuous.comp continuous_snd))).inter
    (isOpen_ne_fun (momentum_smooth.continuous.comp continuous_snd) continuous_const)

theorem joint_dual_smooth (hg : Regular U g) :
    ContDiffOn ℝ ∞ (fun y : V m × Phase n => dualSpeed g y.1 y.2) (phaseSet U) := by
  intro y hy
  have h : ContDiffAt ℝ ∞ g (y.1,position y.2) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (hg.2.2 i j).contDiffAt (hg.1.mem_nhds hy.1)
  have hin := Geo0702.OrthogonalGroup.smooth_matrix_inv h (hg.2.1 _ hy.1).det_pos.ne'
  have hm := hin.comp (f := fun w : V m × Phase n => (w.1,position w.2)) y
    (contDiffAt_fst.prodMk (position_smooth.contDiffAt.comp _ contDiffAt_snd))
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun w : V m × Phase n => momentum w.2 i) y :=
    fun i => contDiffAt_pi.mp (momentum_smooth.contDiffAt.comp _ contDiffAt_snd) i
  have hpos : 0 < momentum y.2 ⬝ᵥ ((g (y.1,position y.2))⁻¹ *ᵥ momentum y.2) := by
    simpa using (hg.2.1 _ hy.1).inv.dotProduct_mulVec_pos hy.2
  have he : ContDiffAt ℝ ∞ (fun w : V m × Phase n =>
      momentum w.2 ⬝ᵥ ((g (w.1,position w.2))⁻¹ *ᵥ momentum w.2)) y := by
    simp only [mulVec,dotProduct]
    exact ContDiffAt.sum fun i _ => (hp i).mul (ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j).mul (hp j))
  exact (he.sqrt hpos.ne').contDiffWithinAt

def jointField (g : MetricField m n) (y : V m × Phase n) : V m × Phase n :=
  (0,vectorField (dualSpeed g y.1) y.2)

theorem joint_smooth (hg : Regular U g) :
    ContDiffOn ℝ 1 (jointField g) (phaseSet U) := by
  let H := fun y : V m × Phase n => dualSpeed g y.1 y.2
  have hD : ContDiffOn ℝ 1 (fderiv ℝ H) (phaseSet U) :=
    (joint_dual_smooth hg).fderiv_of_isOpen (phase_open hg.1) (by simp)
  have hdir (v : Phase n) :
      ContDiffOn ℝ 1 (fun y : V m × Phase n => fderiv ℝ (dualSpeed g y.1) y.2 v) (phaseSet U) := by
    apply (hD.clm_apply (contDiffOn_const (c := (0,v)))).congr
    intro y hy
    have h := ((joint_dual_smooth hg).contDiffAt ((phase_open hg.1).mem_nhds hy)).differentiableAt
      (by simp)
    have h' := HasFDerivAt.comp (f := fun x : Phase n => (y.1,x)) y.2 h.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2)
    exact congrArg (fun L : Phase n →L[ℝ] ℝ => L v) h'.fderiv
  apply ContDiffOn.prodMk contDiffOn_const
  apply contDiffOn_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [vectorField,Fin.addCases_left]
    exact hdir _
  · simp only [vectorField,Fin.addCases_right]
    exact (hdir _).neg

def jointEquation (hg : Regular U g) : AutonomousODE (V m × Phase n) where
  domain := phaseSet U
  isOpen_domain := phase_open hg.1
  field := fun y => jointField g y.val
  continuous_field := (joint_smooth hg).continuousOn.domRestrict

theorem joint_eval (hg : Regular U g) {y : V m × Phase n} (hy : y ∈ phaseSet U) :
    (jointEquation hg).eval y = jointField g y := by
  simp [AutonomousODE.eval,Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue,jointEquation,hy]

theorem joint_regular (hg : Regular U g) :
    ContDiffOn ℝ 1 (jointEquation hg).eval (jointEquation hg).domain :=
  (joint_smooth hg).congr fun _ hy => joint_eval hg hy


theorem compare_joint (hg : Regular U g) {t : V m} {x : Phase n} {r : ℝ}
    (hx : (t,x) ∈ timeDomainValue (jointEquation hg) r) :
    x ∈ timeDomainValue (cotangentEquation hg t) r ∧
    flow (jointEquation hg) r (t,x) = (t,trajectory hg t x r) := by
  let F := jointEquation hg
  let I := flowInterval F (t,x)
  let Y := fun s => flow F s (t,x)
  have h := flow_ivp F (joint_regular hg) hx.1
  have hy : ∀ s ∈ I.carrier, Y s ∈ phaseSet U := fun s hs => h.1.2.1 _ hs
  have hd : ∀ s ∈ I.carrier, HasDerivAt Y (jointField g (Y s)) s := by
    intro s hs
    rw [← joint_eval hg (hy s hs)]
    exact h.1.2.2 _ hs
  have hfst : ∀ s ∈ I.carrier, (Y s).1 = t := by
    intro s hs
    have he : ∀ a ∈ I.carrier, HasDerivAt (Prod.fst ∘ Y) 0 a :=
      fun a ha => (hasFDerivAt_fst (𝕜 := ℝ) (p := Y a)).comp_hasDerivAt a (hd a ha)
    have hle := (I.ordConnected.convex (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a ha => (he a ha).hasDerivWithinAt) (C := 0) (fun _ _ => by simp) h.2.1 hs
    rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hle
    exact hle.trans (congrArg Prod.fst h.2.2)
  let G := cotangentEquation hg t
  have hG : ContDiffOn ℝ 1 G.eval G.domain :=
    equation_contDiffOn (cotangent_open hg.1 t) (dualSpeed_smooth hg t)
  have hsol : classicalIVPOnValue G.toODE I (Prod.snd ∘ Y) 0 x := by
    have hmem : ∀ s ∈ I.carrier, (Y s).2 ∈ cotangent U t := by
      intro s hs
      rw [← hfst s hs]
      exact hy s hs
    refine ⟨⟨h.1.1.snd,hmem,?_⟩,h.2.1,congrArg Prod.snd h.2.2⟩
    intro s hs
    have hder : HasDerivAt (Prod.snd ∘ Y)
        (vectorField (dualSpeed g (Y s).1) (Y s).2) s :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := Y s)).comp_hasDerivAt s (hd s hs)
    rw [hfst s hs,← equation_eval (cotangent_open hg.1 t) (dualSpeed_smooth hg t) (hmem s hs)] at hder
    exact hder
  have hc := ODE.canonical_solution G.toODE (G.locallyLipschitzInState_of_contDiffOn hG) 0 x hx.1
  have hs := hc.2.2.2.2.2.1 _ _ hsol
  exact ⟨⟨hx.1,hs.1 hx.2⟩, Prod.ext (hfst r hx.2) (hs.2 hx.2).symm⟩


def unitBundle (g : MetricField m n) (K : Set (Domain m n)) :=
  {y : Domain m n × V n | y.1 ∈ K ∧ speed g y.1 y.2 = 1}

theorem metric_cont (hg : Regular U g) {z : Domain m n} (hz : z ∈ U) : ContinuousAt g z :=
  continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    ((hg.2.2 i j).contDiffAt (hg.1.mem_nhds hz)).continuousAt

theorem speed_joint (hg : Regular U g) {y : Domain m n × V n} (hy : y.1 ∈ U) :
    ContinuousAt (fun w : Domain m n × V n => speed g w.1 w.2) y := by
  simp only [speed_eq]
  have hc : ContinuousAt (fun w : Domain m n × V n => g w.1) y :=
    (metric_cont hg hy).comp continuousAt_fst
  apply ContinuousAt.sqrt
  simp only [mulVec,dotProduct]
  apply tendsto_finsetSum
  intro i _
  apply ContinuousAt.mul (continuousAt_pi.mp continuousAt_snd i)
  apply tendsto_finsetSum
  intro j _
  exact (continuousAt_pi.mp (continuousAt_pi.mp hc i) j).mul (continuousAt_pi.mp continuousAt_snd j)

theorem unit_compact (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact (unitBundle g K) := by
  let T := K ×ˢ Metric.sphere (0 : V n) 1
  let N := fun w : Domain m n × V n => (w.1,radial g w.1 w.2)
  have hc : ContinuousOn N T := by
    intro y hy
    have hn : y.2 ≠ 0 := by
      have ht : y.2 ∈ Metric.sphere (0 : V n) 1 := hy.2
      intro he
      simp [he] at ht
    have hp := speed_pos (hg.2.1 _ (hKU hy.1)) hn
    exact (continuousAt_fst.prodMk (((speed_joint hg (hKU hy.1)).inv₀ hp.ne').smul
      continuousAt_snd)).continuousWithinAt
  have he : N '' T = unitBundle g K := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hw.1,radial_unit (hg.2.1 _ (hKU hw.1)) ?_⟩
      have ht : w.2 ∈ Metric.sphere (0 : V n) 1 := hw.2
      intro he
      simp [he] at ht
    · intro hy
      have hv : speed g y.1 y.2 = 1 := hy.2
      have hn : y.2 ≠ 0 := by intro he; simp [he,speed] at hv
      have hnorm := norm_pos_iff.mpr hn
      refine ⟨(y.1,‖y.2‖⁻¹ • y.2),⟨hy.1,?_⟩,?_⟩
      · simp [norm_smul,inv_mul_cancel₀ hnorm.ne']
      · simp [N,radial,speed_smul,hv,smul_inv_smul₀ hnorm.ne']
  rw [← he]
  exact (hK.prod (isCompact_sphere _ _)).image_of_continuousOn hc

def start (g : MetricField m n) (w : Domain m n × V n) :=
  (w.1.1,initial g w.1 w.2)

theorem start_cont (hg : Regular U g) {K : Set (Domain m n)}
    (hKU : K ⊆ U) : ContinuousOn (start g) (unitBundle g K) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.prodMk continuousAt_fst.fst
  apply continuousAt_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [initial,joinPhase,Fin.addCases_left]
    exact continuousAt_pi.mp continuousAt_fst.snd j
  · simp only [initial,joinPhase,Fin.addCases_right,mulVec,dotProduct]
    apply tendsto_finsetSum
    intro k _
    exact (((continuousAt_pi.mp (continuousAt_pi.mp (metric_cont hg (hKU hy.1)) j) k).comp
      continuousAt_fst).mul (continuousAt_pi.mp continuousAt_snd k))

theorem uniform_geodesics (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ a > 0, ∀ z ∈ K, ∀ v, speed g z v = 1 →
      geodesic hg z v 0 = (z.2,v) ∧ ∀ r : ℝ, |r| < a → spray U g (geodesic hg) z v r ∧
        (z.1,initial g z v) ∈ timeDomainValue (jointEquation hg) r := by
  have hc := (unit_compact hg hK hKU).image_of_continuousOn (start_cont hg hKU)
  have ho := (D13Unified.Ch11.Flow.flow_regularity 1 le_rfl _ (joint_regular hg)).1
  have hs : ({0} : Set ℝ) ×ˢ (start g '' unitBundle g K) ⊆ flowDomain (jointEquation hg) := by
    rintro ⟨r,y⟩ ⟨hr,w,hw,rfl⟩
    change r = 0 at hr
    subst r
    have hi : start g w ∈ (jointEquation hg).domain :=
      (geodesic_zero hg (hKU hw.1) hw.2).1.1
    exact (D13Unified.Ch11.Flow.flow_zero _ (joint_regular hg) _ hi).1
  obtain ⟨A,B,hA,_,h0,hB,hab⟩ := generalized_tube_lemma isCompact_singleton hc ho hs
  obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨a,ha,fun z hz v hv => ⟨(geodesic_zero hg (hKU hz) hv).2,fun r hr => ?_⟩⟩
  have h : (z.1,initial g z v) ∈ timeDomainValue (jointEquation hg) r :=
    hab ⟨hsub (by simpa [Metric.mem_ball] using hr),hB ⟨(z,v),⟨hz,hv⟩,rfl⟩⟩
  exact ⟨geodesic_spray hg (compare_joint hg h).1,h⟩

def dilate (a : ℝ) (x : Phase n) := joinPhase (position x) (a • momentum x)

theorem join_eta (x : Phase n) : joinPhase (position x) (momentum x) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [position,joinPhase,Fin.addCases_left]
  · simp only [momentum,joinPhase,Fin.addCases_right]

theorem dilate_member {a : ℝ} (ha : a ≠ 0) {t : V m} {x : Phase n} (hx : x ∈ cotangent U t) :
    dilate a x ∈ cotangent U t := by
  simp only [cotangent,mem_ofPred_eq,dilate,position_join,momentum_join]
  exact ⟨hx.1,smul_ne_zero ha hx.2⟩

theorem dilate_dual (g : MetricField m n) (t : V m) (x : Phase n) (a : ℝ) :
    dualSpeed g t (dilate a x) = |a| * dualSpeed g t x := by
  simp only [dualSpeed,dilate,position_join,momentum_join,mulVec_smul,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem dilate_velocity {t : V m} {x : Phase n}
    {a : ℝ} (ha : 0 < a) :
    velocity g t (dilate a x) = velocity g t x := by
  rw [velocity,velocity,dilate_dual,abs_of_pos ha,_root_.mul_inv_rev]
  have h : lifted g t (dilate a x) = a • lifted g t x := by
    simp only [lifted,dilate,position_join,momentum_join,mulVec_smul]
  rw [h,mul_smul,inv_smul_smul₀ ha.ne']

theorem dilate_field {t : V m} (hg : Regular U g) {x : Phase n}
    (hx : x ∈ cotangent U t) {a : ℝ} (ha : 0 < a) :
    dilate a (vectorField (dualSpeed g t) x) = vectorField (dualSpeed g t) (dilate a x) := by
  have hx' := dilate_member ha.ne' hx
  conv_rhs => rw [← join_eta (vectorField _ _)]
  change joinPhase _ _ = _
  rw [phase_position hg hx,phase_momentum hg hx,phase_position hg hx',phase_momentum hg hx',
    dilate_dual,dilate_velocity (g := g) (t := t) (x := x) ha,abs_of_pos ha,mul_smul]
  simp only [dilate,position_join]

theorem dilate_flow (hg : Regular U g) {t : V m} {x : Phase n} {s a : ℝ}
    (hx : x ∈ timeDomainValue (cotangentEquation hg t) s) (ha : 0 < a) :
    dilate a x ∈ timeDomainValue (cotangentEquation hg t) s ∧
    trajectory hg t (dilate a x) s = dilate a (trajectory hg t x s) := by
  let F := cotangentEquation hg t
  let I := flowInterval F x
  let Y := trajectory hg t x
  have hF : ContDiffOn ℝ 1 F.eval F.domain :=
    equation_contDiffOn (cotangent_open hg.1 t) (dualSpeed_smooth hg t)
  have h := flow_ivp F hF hx.1
  have hmem : ∀ r ∈ I.carrier, Y r ∈ cotangent U t := fun r hr => h.1.2.1 _ hr
  have hc : ContDiff ℝ 1 (dilate (n := n) a) := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [dilate,joinPhase,Fin.addCases_left]
      exact (contDiff_pi.mp position_smooth j).of_le (by simp)
    · simp only [dilate,joinPhase,Fin.addCases_right,Pi.smul_apply]
      exact (contDiff_const (c := a) (𝕜 := ℝ) (n := 1)).smul ((contDiff_pi.mp momentum_smooth j).of_le (by simp))
  have hsol : classicalIVPOnValue F.toODE I (dilate a ∘ Y) 0 (dilate a x) := by
    refine ⟨⟨hc.comp_contDiffOn h.1.1,fun r hr => dilate_member ha.ne' (hmem r hr),?_⟩,
      h.2.1,congrArg (dilate a) h.2.2⟩
    intro r hr
    have hd : HasDerivAt Y (vectorField (dualSpeed g t) (Y r)) r :=
      (trajectory_deriv hg (s := r) (x := x) (t := t) ⟨hx.1,hr⟩).2
    have he : F.toODE.eval r ((dilate a ∘ Y) r) = dilate a (vectorField (dualSpeed g t) (Y r)) :=
      (equation_eval (cotangent_open hg.1 t) (dualSpeed_smooth hg t)
        (dilate_member ha.ne' (hmem r hr))).trans (dilate_field hg (hmem r hr) ha).symm
    rw [he]
    apply hasDerivAt_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply,dilate,joinPhase,Fin.addCases_left]
      exact hasDerivAt_pi.mp hd (Fin.castAdd n j)
    · simp only [Function.comp_apply,dilate,joinPhase,Fin.addCases_right,Pi.smul_apply]
      exact (hasDerivAt_pi.mp hd (Fin.natAdd n j)).const_smul a
  have hx' : dilate a x ∈ F.domain := dilate_member ha.ne' hx.1
  have hcan := ODE.canonical_solution F.toODE (F.locallyLipschitzInState_of_contDiffOn hF) 0 _ hx'
  have hsub := hcan.2.2.2.2.2.1 _ _ hsol
  exact ⟨⟨hx',hsub.1 hx.2⟩,hsub.2 hx.2⟩

theorem negative_field {t : V m} (hg : Regular U g) {x : Phase n} (hx : x ∈ cotangent U t) :
    dilate (-1) (-(vectorField (dualSpeed g t) x)) =
      vectorField (dualSpeed g t) (dilate (-1) x) := by
  have hx' := dilate_member (a := -1) (by norm_num) hx
  have he : velocity g t (dilate (-1) x) = -velocity g t x := by
    simp [velocity,dilate_dual,show lifted g t (dilate (-1) x) = -lifted g t x by
      simp [lifted,dilate,mulVec_neg]]
  have hf : ∀ v, force g (t,position x) (-v) = force g (t,position x) v := by
    intro v; ext; simp [force,mulVec_neg]
  conv_rhs => rw [← join_eta (vectorField _ _)]
  have hn (y : Phase n) : dilate (-1) (-y) = joinPhase (-position y) (momentum y) := by
    unfold dilate
    rw [show momentum (-y) = -momentum y from rfl,neg_one_smul,neg_neg]
    rfl
  rw [hn,phase_position hg hx,phase_momentum hg hx,phase_position hg hx',phase_momentum hg hx',
    he,dilate_dual,abs_neg,abs_one,one_mul]
  simp only [dilate,position_join,hf]

theorem negative_flow (hg : Regular U g) {t : V m} {x : Phase n} {s : ℝ}
    (hx : x ∈ timeDomainValue (cotangentEquation hg t) (-s)) :
    dilate (-1) x ∈ timeDomainValue (cotangentEquation hg t) s ∧
    trajectory hg t (dilate (-1) x) s = dilate (-1) (trajectory hg t x (-s)) := by
  let F := cotangentEquation hg t
  let I := flowInterval F x
  let Y := fun r => trajectory hg t x (-r)
  have hF : ContDiffOn ℝ 1 F.eval F.domain :=
    equation_contDiffOn (cotangent_open hg.1 t) (dualSpeed_smooth hg t)
  have h := flow_ivp F hF hx.1
  have hn : (-1:ℝ) ≠ 0 := by norm_num
  have hmem : ∀ r ∈ I.reflected.carrier, Y r ∈ cotangent U t := fun r hr => h.1.2.1 (-r) hr
  have hc : ContDiff ℝ 1 (dilate (n := n) (-1)) := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [dilate,joinPhase,Fin.addCases_left]
      exact (contDiff_pi.mp position_smooth j).of_le (by simp)
    · simp only [dilate,joinPhase,Fin.addCases_right,neg_one_smul,Pi.neg_apply]
      exact ((contDiff_pi.mp momentum_smooth j).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).neg
  have hsol : classicalIVPOnValue F.toODE I.reflected (dilate (-1) ∘ Y) 0 (dilate (-1) x) := by
    have hy : ContDiffOn ℝ 1 Y I.reflected.carrier :=
      h.1.1.comp (contDiffOn_id.neg) (fun _ ht => ht)
    refine ⟨⟨hc.comp_contDiffOn hy,fun r hr => dilate_member hn (hmem r hr),?_⟩,
      ?_,?_⟩
    · intro r hr
      have hd : HasDerivAt Y (-(vectorField (dualSpeed g t) (Y r))) r := by
        have h' := (trajectory_deriv hg (s := -r) (x := x) (t := t) ⟨hx.1,hr⟩).2
        have hh := h'.scomp r (hasDerivAt_id' r).neg
        simp only [neg_smul,one_smul] at hh
        exact hh
      have he : F.toODE.eval r ((dilate (-1) ∘ Y) r) = dilate (-1) (-(vectorField (dualSpeed g t) (Y r))) :=
        (equation_eval (cotangent_open hg.1 t) (dualSpeed_smooth hg t)
          (dilate_member hn (hmem r hr))).trans (negative_field hg (hmem r hr)).symm
      rw [he]
      apply hasDerivAt_pi.mpr
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Function.comp_apply,dilate,joinPhase,Fin.addCases_left]
        exact hasDerivAt_pi.mp hd (Fin.castAdd n j)
      · simp only [Function.comp_apply,dilate,joinPhase,Fin.addCases_right,Pi.smul_apply]
        exact (hasDerivAt_pi.mp hd (Fin.natAdd n j)).const_smul (-1 : ℝ)
    · change -(0:ℝ) ∈ I.carrier
      rw [neg_zero]; exact h.2.1
    · change dilate (-1) (trajectory hg t x (-0)) = _
      rw [neg_zero]; exact congrArg _ h.2.2
  have hx' : dilate (-1) x ∈ F.domain := dilate_member hn hx.1
  have hcan := ODE.canonical_solution F.toODE (F.locallyLipschitzInState_of_contDiffOn hF) 0 _ hx'
  have hsub := hcan.2.2.2.2.2.1 _ _ hsol
  exact ⟨⟨hx',hsub.1 hx.2⟩,hsub.2 hx.2⟩

theorem geodesic_reverse (hg : Regular U g) {z : Domain m n} {v : V n} {s : ℝ}
    (hx : initial g z v ∈ timeDomainValue (cotangentEquation hg z.1) (-s)) :
    (geodesic hg z v (-s)).1 = (geodesic hg z (-v) s).1 := by
  have he : initial g z (-v) = dilate (-1) (initial g z v) := by
    simp [initial,dilate,mulVec_neg]
  change position (trajectory hg z.1 (initial g z v) (-s)) =
    position (trajectory hg z.1 (initial g z (-v)) s)
  rw [he,(negative_flow hg hx).2,dilate,position_join]

theorem radial_flow (hg : Regular U g) {z : Domain m n} (hz : z ∈ U)
    {s : ℝ} (hs : ∀ v, speed g z v = 1 →
      initial g z v ∈ timeDomainValue (cotangentEquation hg z.1) s)
    {p : V n} (hp : p ≠ 0) :
    joinPhase z.2 p ∈ timeDomainValue (cotangentEquation hg z.1) s ∧
    position (trajectory hg z.1 (joinPhase z.2 p) s) =
      (geodesic hg z (radial g z ((g z)⁻¹ *ᵥ p)) s).1 := by
  let w := (g z)⁻¹ *ᵥ p
  have h := hg.2.1 z hz
  have hw : g z *ᵥ w = p := by
    rw [show w = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
      one_mulVec]
  have hn : w ≠ 0 := by intro he; rw [he,mulVec_zero] at hw; exact hp hw.symm
  have hv := speed_pos h hn
  have he : dilate (speed g z w) (initial g z (radial g z w)) = joinPhase z.2 p := by
    simp only [dilate,initial,position_join,momentum_join,radial,mulVec_smul,hw,
      smul_inv_smul₀ hv.ne']
  obtain ⟨h1,h2⟩ := dilate_flow hg (hs _ (radial_unit h hn)) hv
  rw [he] at h1 h2
  refine ⟨h1,?_⟩
  rw [h2,dilate,position_join]
  rfl


def phaseJoin (n : ℕ) : (V n × V n) ≃ᵐ Phase n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)

theorem phaseJoin_eq (q p : V n) : phaseJoin n (q,p) = joinPhase q p := by
  have h (i : Fin n ⊕ Fin n) :
      phaseJoin n (q,p) (finSumFinEquiv i) =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => ℝ)).symm (q,p) i :=
    Equiv.piCongrLeft_apply_apply (fun _ => ℝ) finSumFinEquiv _ i
  ext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  rw [h]
  cases j with
  | inl j => rw [finSumFinEquiv_apply_left,joinPhase,Fin.addCases_left]; rfl
  | inr j => rw [finSumFinEquiv_apply_right,joinPhase,Fin.addCases_right]; rfl

theorem phaseJoin_volume (n : ℕ) : MeasurePreserving (phaseJoin n) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n => ℝ))

theorem angular_neg (g : MetricField m n) (z : Domain m n) (F : V n → ℝ) :
    angular g z (fun v => F (-v)) = angular g z F := by
  have hs (v : V n) : speed g z (-v) = speed g z v := by
    simpa using speed_smul g z (-1) v
  have he : (Neg.neg : V n → V n) ⁻¹' disk g z = disk g z := by ext; simp [disk,hs]
  have hp := (Measure.measurePreserving_neg (volume : Measure (V n))).restrict_preimage
    (disk_measurable g z)
  rw [he] at hp
  have hh := hp.integral_comp (MeasurableEquiv.neg _).measurableEmbedding (fun v => F (radial g z v))
  simp only [radial,hs,smul_neg] at hh
  unfold angular
  exact congrArg (fun a => a / volume.real (disk g z)) hh

theorem avg_neg (hn : 0 < n) (hg : Regular U g) {z : Domain m n} (hz : z ∈ U)
    {s : ℝ} (hs : ∀ v, speed g z v = 1 →
      initial g z v ∈ timeDomainValue (cotangentEquation hg z.1) (-s)) (f : Domain m n → ℝ) :
    avg g (geodesic hg) (-s) f z = avg g (geodesic hg) s f z := by
  unfold avg
  conv_rhs => rw [← angular_neg]
  rw [angular_integral,angular_integral]
  apply integral_congr_ae
  filter_upwards [ballLaw_unit hn (hg.2.1 z hz)] with x hx
  rw [geodesic_reverse hg (hs _ hx)]

def endpoint (hg : Regular U g) (s : ℝ) (y : Domain m n × V n) :=
  (y.1.1,(geodesic hg y.1 y.2 s).1)

theorem endpoint_cont (hg : Regular U g) {K : Set (Domain m n)} (hKU : K ⊆ U) {s : ℝ}
    (hs : ∀ z ∈ K, ∀ v, speed g z v = 1 →
      (z.1,initial g z v) ∈ timeDomainValue (jointEquation hg) s) :
    ContinuousOn (endpoint hg s) (unitBundle g K) := by
  have hc := (D13Unified.Ch11.Flow.flow_regularity 1 le_rfl _ (joint_regular hg)).2.1.continuousOn
  have h := hc.comp (continuousOn_const (c := s) |>.prodMk (start_cont hg hKU))
    (show MapsTo (fun y => (s,start g y)) (unitBundle g K) _ from fun y hy => hs _ hy.1 _ hy.2)
  refine (continuous_fst.fst.continuousOn.prodMk
    (position_smooth.continuous.comp_continuousOn h.snd)).congr ?_
  intro y hy
  have he := (compare_joint hg (hs _ hy.1 _ hy.2)).2
  simp only [Function.comp_apply,start,he]
  rfl


theorem phase_fubini (F : Phase n → ℝ) (hint : Integrable F) :
    (∫ x, F x) = ∫ q, ∫ p, F (joinPhase q p) := by
  rw [← (phaseJoin_volume n).integral_comp' F]
  have hi := (phaseJoin_volume n).integrable_comp_of_integrable hint
  rw [Measure.volume_eq_prod] at hi
  rw [Measure.volume_eq_prod,integral_prod (fun x => F (phaseJoin n x)) hi]
  simp only [phaseJoin_eq]

theorem fiber_bound (hg : Regular U g) {K : Set (Domain m n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ p ∈ codisk g z, ‖p‖ ≤ C := by
  have hc := (start_cont hg hKU).snd
  obtain ⟨B,hB⟩ := (unit_compact hg hK hKU).exists_bound_of_continuousOn
    (momentum_smooth.continuous.comp_continuousOn hc)
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro z hz p hp
  by_cases h0 : p = 0
  · simp [h0]
  let v := (g z)⁻¹ *ᵥ p
  have he : g z *ᵥ v = p := by
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg.2.1 z (hKU hz)).det_pos.ne'),
      one_mulVec]
  have hn : v ≠ 0 := by intro hv; rw [hv,mulVec_zero] at he; exact h0 he.symm
  have hpos := speed_pos (hg.2.1 z (hKU hz)) hn
  have h1 : speed g z v < 1 := by
    rw [speed_eq,he,dotProduct_comm]
    exact hp
  have h := hB (z,radial g z v) ⟨hz,radial_unit (hg.2.1 z (hKU hz)) hn⟩
  simp only [Function.comp_apply,start,initial,momentum_join,radial,mulVec_smul,he,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)] at h
  apply le_trans _ (le_max_left _ _)
  exact (le_mul_of_one_le_left (norm_nonneg p) (one_le_inv₀ hpos |>.mpr h1.le)).trans h


def ballCut (a : ℝ) : ℝ := if a < 1 then 1 else 0

theorem test_bound {K : Set (Domain m n)} (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Domain m n → ℝ} (hf : ContinuousOn f U) (hs : tsupport f ⊆ K) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKU)
  refine ⟨max C 0,fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC _ hx).trans (le_max_left _ _)
  · rw [show f x = 0 from (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)).self_of_nhds,
      norm_zero]
    exact le_max_right _ _

theorem phase_integrable (hg : Regular U g) {K : Set (Domain m n)} (hK : IsCompact K)
    (hKU : K ⊆ U) (t : V m) (r : ℝ)
    {f h : Domain m n → ℝ} (hf : ContinuousOn f U) (hh : ContinuousOn h U)
    (hsf : tsupport f ⊆ K) (hsh : tsupport h ⊆ K) :
    IntegrableOn (fun x => ballCut (dualSpeed g t x) * h (t,position x) *
      f (t,position (trajectory hg t x r))) (timeDomainValue (cotangentEquation hg t) r) := by
  classical
  let D := timeDomainValue (cotangentEquation hg t) r
  let q := fun x : Phase n => (t,position x)
  let y := fun x : Phase n => (t,position (trajectory hg t x r))
  let T := D ∩ {x | dualSpeed g t x < 1} ∩ q ⁻¹' K
  have hD : IsOpen D := (time_maps n _ (cotangent_open hg.1 t) _ (dualSpeed_smooth hg t) r).1
  have hq : Continuous q := continuous_const.prodMk position_smooth.continuous
  have hd : IsOpen (D ∩ {x | dualSpeed g t x < 1}) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : x ∈ cotangent U t := hx.1.1
    exact inter_mem (hD.mem_nhds hx.1)
      (((dualSpeed_smooth hg t).contDiffAt ((cotangent_open hg.1 t).mem_nhds hx')).continuousAt
        (gt_mem_nhds hx.2))
  have hT : MeasurableSet T := hd.measurableSet.inter (hK.measurableSet.preimage hq.measurable)
  have hy : ContinuousOn y D := by
    have hcont := D13Unified.Ch11.Flow.contDiffOn_timeMap 1 le_rfl (cotangentEquation hg t)
      (equation_contDiffOn _ _) r
    exact continuousOn_const.prodMk (position_smooth.continuous.comp_continuousOn hcont.continuousOn)
  have hc : ContinuousOn (fun x => h (q x) * f (y x)) T := by
    apply ContinuousOn.mul
    · exact hh.comp hq.continuousOn fun x hx => hKU hx.2
    · exact hf.comp (hy.mono fun _ hx => hx.1.1) fun x hx =>
        (trajectory_deriv hg (x := x) (t := t) (s := r) hx.1.1).1.1
  obtain ⟨C,_,hC⟩ := fiber_bound hg hK hKU
  have hjoin : Continuous (fun w : V n × V n => joinPhase w.1 w.2) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [joinPhase,Fin.addCases_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [joinPhase,Fin.addCases_right]
      exact (continuous_apply j).comp continuous_snd
  have hfin : volume T < ⊤ := by
    apply lt_of_le_of_lt _ ((((hK.image continuous_snd).prod
      (isCompact_closedBall (0 : V n) C)).image hjoin).measure_lt_top (μ := volume))
    apply measure_mono
    intro x hx
    refine ⟨(position x,momentum x),⟨⟨q x,hx.2,rfl⟩,?_⟩,join_eta x⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hC _ hx.2 _ hx.1.2
  let := Fact.mk hfin
  obtain ⟨B,hB⟩ := test_bound hK hKU hf hsf
  obtain ⟨A,hA⟩ := test_bound hK hKU hh hsh
  have hi : IntegrableOn (fun x => h (q x) * f (y x)) T :=
    Integrable.of_bound (hc.aestronglyMeasurable hT) (A*B) (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA (q x))))
  rw [← integrable_indicator_iff hD.measurableSet]
  refine ((integrable_indicator_iff hT).mpr hi).congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    by_cases hk : q x ∈ K
    · by_cases hc' : dualSpeed g t x < 1
      · rw [indicator_of_mem (show x ∈ T from ⟨⟨hx,hc'⟩,hk⟩)]
        simp [ballCut,hc',q,y]
      · rw [indicator_of_notMem (show x ∉ T from fun h => hc' h.1.2)]
        simp [ballCut,hc']
    · rw [indicator_of_notMem (show x ∉ T from fun h => hk h.2)]
      have he : h (t,position x) = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsh _) hk)).self_of_nhds
      simp [he]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ T from fun h => hx h.1.1)]

theorem fiber_exchange_value (hn : 0 < n) (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) (t : V m) {r : ℝ}
    (hr : ∀ z ∈ K, ∀ v, speed g z v = 1 →
      initial g z v ∈ timeDomainValue (cotangentEquation hg z.1) r)
    {f h : Domain m n → ℝ} (hf : ContinuousOn f U) (hh : ContinuousOn h U)
    (hsf : tsupport f ⊆ K) (hsh : tsupport h ⊆ K) :
    (∫ x in timeDomainValue (cotangentEquation hg t) r,
      ballCut (dualSpeed g t x) * h (t,position x) * f (t,position (trajectory hg t x r))) =
    unitVolume n * ∫ q, h (t,q) * avg g (geodesic hg) r f (t,q) * density g (t,q) := by
  classical
  let D := timeDomainValue (cotangentEquation hg t) r
  have hD : MeasurableSet D :=
    (time_maps n _ (cotangent_open hg.1 t) _ (dualSpeed_smooth hg t) r).1.measurableSet
  rw [← integral_indicator hD, phase_fubini _
    ((integrable_indicator_iff hD).mpr (phase_integrable hg hK hKU t r hf hh hsf hsh)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : (t,q) ∈ K
  · let F := fun v => f (t,(geodesic hg (t,q) v r).1)
    have he := codisk_integral (hg.2.1 _ (hKU hq)) F
    calc
      _ = ∫ p in codisk g (t,q), h (t,q) * F (radial g (t,q) ((g (t,q))⁻¹ *ᵥ p)) := by
        have hm : MeasurableSet (codisk g (t,q)) := by
          apply IsOpen.measurableSet
          apply isOpen_lt _ continuous_const
          simp only [mulVec,dotProduct]
          fun_prop
        rw [← integral_indicator hm]
        apply integral_congr_ae
        let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
        have hne : ∀ᵐ p ∂volume, p ≠ (0 : V n) := by simp [ae_iff]
        filter_upwards [hne] with p hp
        obtain ⟨h1,h2⟩ := radial_flow hg (hKU hq) (hr _ hq) hp
        change joinPhase q p ∈ D at h1
        dsimp only at h2
        rw [indicator_of_mem h1]
        simp only [position_join,dualSpeed,momentum_join,ballCut,F,h2]
        by_cases hc : p ∈ codisk g (t,q)
        · rw [indicator_of_mem hc]; change Real.sqrt _ < 1 at hc; rw [ite_eq_left hc,one_mul]
        · rw [indicator_of_notMem hc]; change ¬ Real.sqrt _ < 1 at hc; rw [ite_eq_right hc,zero_mul,zero_mul]
      _ = _ := by
        rw [integral_const_mul,he]
        change h (t,q) * (unitVolume n * (avg g (geodesic hg) r f (t,q) * density g (t,q))) = _
        ring
  · have he : h (t,q) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsh _) hq)).self_of_nhds
    simp only [he,zero_mul,mul_zero]
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
    filter_upwards with p
    by_cases hp : joinPhase q p ∈ D
    · rw [indicator_of_mem hp,position_join,he,mul_zero,zero_mul]
    · rw [indicator_of_notMem hp]

theorem slice_exchange (hn : 0 < n) (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) (t : V m) {r : ℝ}
    (hr : ∀ z ∈ K, ∀ v, speed g z v = 1 →
      initial g z v ∈ timeDomainValue (cotangentEquation hg z.1) r)
    (hr' : ∀ z ∈ K, ∀ v, speed g z v = 1 →
      initial g z v ∈ timeDomainValue (cotangentEquation hg z.1) (-r))
    {f h : Domain m n → ℝ} (hf : ContinuousOn f U) (hh : ContinuousOn h U)
    (hsf : tsupport f ⊆ K) (hsh : tsupport h ⊆ K) :
    (∫ q, h (t,q) * avg g (geodesic hg) r f (t,q) * density g (t,q)) =
      ∫ q, f (t,q) * avg g (geodesic hg) r h (t,q) * density g (t,q) := by
  apply mul_left_cancel₀ (unitVolume_pos n).ne'
  rw [← fiber_exchange_value hn hg hK hKU t hr hf hh hsf hsh]
  refine (cotangent_exchange hg t r (slice f t) (slice h t) ballCut).trans ?_
  refine (fiber_exchange_value hn hg hK hKU t hr' hh hf hsh hsf).trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : (t,q) ∈ K
  · rw [avg_neg hn hg (hKU hq) (hr' _ hq)]
  · have he : f (t,q) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsf _) hq)).self_of_nhds
    simp [he]

theorem restricted_measurable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {s : Set X} (hs : MeasurableSet s) {F : X → ℝ}
    (hf : ContinuousOn F s) : Measurable (s.indicator F) := by
  classical
  exact hf.measurable_piecewise (continuousOn_const (c := 0)) hs


theorem density_cont (hg : Regular U g) {K : Set (Domain m n)} (hKU : K ⊆ U) :
    ContinuousOn (density g) K := fun _ hz =>
  (((continuous_id.matrix_det.sqrt).continuousAt).comp (metric_cont hg (hKU hz))).continuousWithinAt

theorem angular_integrable (hn : 0 < n) (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {F : Domain m n → V n → ℝ}
    (hf : ContinuousOn (fun y : Domain m n × V n => F y.1 y.2) (unitBundle g K)) :
    IntegrableOn (fun z => angular g z (F z)) K ∧
    ∀ z ∈ K, Integrable (fun x => F z (radial g z x)) (ballLaw g z) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let W := {y : Domain m n × V n | y.1 ∈ K ∧ y.2 ≠ 0}
  let T := {y : Domain m n × V n | y ∈ W ∧ speed g y.1 y.2 < 1}
  let G := fun y : Domain m n × V n => F y.1 (radial g y.1 y.2)
  have hw : MeasurableSet W :=
    (hK.measurableSet.preimage measurable_fst).inter
      ((measurableSet_singleton (0:V n)).compl.preimage measurable_snd)
  have hT : MeasurableSet T := by
    have hc : ContinuousOn (fun y : Domain m n × V n => speed g y.1 y.2) W :=
      fun y hy => (speed_joint hg (hKU hy.1)).continuousWithinAt
    have h' := hw.inter (measurableSet_lt (restricted_measurable hw hc) (measurable_const (a := 1)))
    convert h' using 1
    ext y
    by_cases hy : y ∈ W <;> simp [T,hy]
  have hc : ContinuousOn G T := by
    have h : ContinuousOn (fun y : Domain m n × V n => (y.1,radial g y.1 y.2)) T := by
      intro y hy
      have hp := speed_pos (hg.2.1 _ (hKU hy.1.1)) hy.1.2
      exact (continuousAt_fst.prodMk (((speed_joint hg (hKU hy.1.1)).inv₀ hp.ne').smul
        continuousAt_snd)).continuousWithinAt
    exact hf.comp h fun y hy => ⟨hy.1.1,radial_unit (hg.2.1 _ (hKU hy.1.1)) hy.1.2⟩
  have hm := restricted_measurable hT hc
  obtain ⟨C,hC⟩ := (unit_compact hg hK hKU).exists_bound_of_continuousOn hf
  have he (z) (hz : z ∈ K) : ∀ᵐ x ∂volume, T.indicator G (z,x) =
      (disk g z).indicator (fun v => F z (radial g z v)) x := by
    have hne : ∀ᵐ x ∂volume, x ≠ (0 : V n) := by simp [ae_iff]
    filter_upwards [hne] with x hx
    by_cases h : speed g z x < 1 <;> simp [T,W,G,hz,hx,disk,h]
  have hb (z) (hz : z ∈ K) : ∀ᵐ x ∂ballLaw g z, ‖F z (radial g z x)‖ ≤ C :=
    (ballLaw_unit hn (hg.2.1 z (hKU hz))).mono fun x hx => hC (z,radial g z x) ⟨hz,hx⟩
  constructor
  · let := Fact.mk (hK.measure_lt_top (μ := volume))
    have hi := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
    have hd := ((density_cont hg hKU).div_const (unitVolume n)).aestronglyMeasurable
      (μ := volume) hK.measurableSet
    refine Integrable.of_bound ?_ C ?_
    · refine (hi.aestronglyMeasurable.mul hd).congr ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have h := hg.2.1 z (hKU hz)
      simp only [Pi.mul_apply]
      rw [integral_congr_ae (he z hz),integral_indicator (disk_measurable g z)]
      change _ * (density g z / unitVolume n) = (∫ v in disk g z, F z (radial g z v)) / volume.real (disk g z)
      have hpos : 0 < density g z := Real.sqrt_pos.mpr h.det_pos
      rw [← disk_volume h]
      have hnz := (disk_pos h).ne'
      field_simp
    · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      let := ballLaw_probability (hg.2.1 z (hKU hz))
      rw [angular_integral]
      simpa using norm_integral_le_of_norm_le_const (hb z hz)
  · intro z hz
    let := ballLaw_probability (hg.2.1 z (hKU hz))
    apply Integrable.of_bound _ C (hb z hz)
    have hh := hm.comp (measurable_const (a := z) |>.prodMk measurable_id)
    apply AEStronglyMeasurable.congr hh.aestronglyMeasurable
    unfold ballLaw
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_of_ae (he z hz), ae_restrict_mem (disk_measurable g z)] with x hx hx'
    exact hx.trans (indicator_of_mem hx' _)

def survives (hg : Regular U g) (K : Set (Domain m n)) (r : ℝ) :=
  ∀ z ∈ K, ∀ v, speed g z v = 1 →
      (z.1,initial g z v) ∈ timeDomainValue (jointEquation hg) r

theorem endpoint_maps (hg : Regular U g) {K : Set (Domain m n)} {r : ℝ}
    (hr : survives hg K r) : MapsTo (endpoint hg r) (unitBundle g K) U :=
  fun _ hy => (geodesic_spray hg (compare_joint hg (hr _ hy.1 _ hy.2)).1).1

theorem avg_integrable (hn : 0 < n) (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {r : ℝ} (hr : survives hg K r)
    {f : Domain m n → ℝ} (hf : ContinuousOn f U) :
    IntegrableOn (avg g (geodesic hg) r f) K :=
  (angular_integrable hn hg hK hKU
    (F := fun z v => f (endpoint hg r (z,v)))
    (hf.comp (endpoint_cont hg hKU hr) (endpoint_maps hg hr))).1

theorem avg_test_integrable (hn : 0 < n) (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {r : ℝ} (hr : survives hg K r)
    {f h : Domain m n → ℝ} (hf : ContinuousOn f U) (hh : ContinuousOn h U)
    (hsh : tsupport h ⊆ K) :
    Integrable (fun z => h z * avg g (geodesic hg) r f z * density g z) := by
  have hi := ((avg_integrable hn hg hK hKU hr hf).continuousOn_mul (hh.mono hKU) hK
    ).mul_continuousOn (density_cont hg hKU) hK
  refine ((integrable_indicator_iff hK.measurableSet).mpr hi).congr (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ K
  · exact indicator_of_mem hz _
  · simp only [indicator_of_notMem hz,show h z = 0 from
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsh z) hz)).self_of_nhds,zero_mul,zero_mul]

theorem global_exchange (hn : 0 < n) (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {r : ℝ} (hr : survives hg K r)
    (hr' : survives hg K (-r))
    {f h : Domain m n → ℝ} (hf : ContinuousOn f U) (hh : ContinuousOn h U)
    (hsf : tsupport f ⊆ K) (hsh : tsupport h ⊆ K) :
    (∫ z, h z * avg g (geodesic hg) r f z * density g z) =
      ∫ z, f z * avg g (geodesic hg) r h z * density g z := by
  have hi := avg_test_integrable hn hg hK hKU hr hf hh hsh
  have hj := avg_test_integrable hn hg hK hKU hr hh hf hsf
  rw [Measure.volume_eq_prod] at hi hj ⊢
  rw [integral_prod _ hi,integral_prod _ hj]
  exact integral_congr_ae (ae_of_all _ fun t => slice_exchange hn hg hK hKU t
    (fun z hz v hv => (compare_joint hg (hr z hz v hv)).1)
    (fun z hz v hv => (compare_joint hg (hr' z hz v hv)).1) hf hh hsf hsh)

theorem sphere : Specs.IndexGeometry.GEO12.SupportDistribution.sphere := by
  intro m n U g hg hn K hK hKU
  obtain ⟨a,ha,h⟩ := uniform_geodesics hg hK hKU
  refine ⟨geodesic hg,a,ha,fun z hz v hv => ⟨(h z hz v hv).1,
    fun r hr => ((h z hz v hv).2 r hr).1⟩,?_⟩
  intro r hr f φ hf hφ hsf hsφ
  have hsurv : ∀ s : ℝ, |s| < a → survives hg K s :=
    fun s hs z hz v hv => ((h z hz v hv).2 s hs).2
  have he := global_exchange hn hg hK hKU (hsurv r hr) (hsurv (-r) (by rwa [abs_neg]))
    hf hφ hsf hsφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact he
  · intro z hz
    rw [show f z = 0 from (notMem_tsupport_iff_eventuallyEq.mp
      (mt (fun h => hKU (hsf h)) hz)).self_of_nhds,zero_mul,zero_mul]
  · intro z hz
    rw [show φ z = 0 from (notMem_tsupport_iff_eventuallyEq.mp
      (mt (fun h => hKU (hsφ h)) hz)).self_of_nhds,zero_mul,zero_mul]

theorem local_exchange (hn : 0 < n) (hg : Regular U g) {K S : Set (Domain m n)}
    (hK : IsCompact K) (hS : IsCompact S) (hKS : K ⊆ S) (hSU : S ⊆ U)
    {η : Domain m n → ℝ} (hη : Continuous η) (hη1 : ∀ z ∈ K, η z = 1)
    (hηs : tsupport η ⊆ S) {r : ℝ} (hr : survives hg S r) (hr' : survives hg S (-r))
    {f h : Domain m n → ℝ} (hf : ContinuousOn f U) (hh : ContinuousOn h U)
    (hsf : tsupport f ⊆ K)
    (hforward : ∀ z ∈ tsupport f, ∀ v, speed g z v = 1 → endpoint hg r (z,v) ∈ K)
    (hback : ∀ z ∈ S, ∀ v, speed g z v = 1 → endpoint hg r (z,v) ∈ tsupport f → z ∈ K) :
    (∫ z in K, h z * avg g (geodesic hg) r f z * density g z) =
      ∫ z in K, f z * avg g (geodesic hg) r h z * density g z := by
  have he := global_exchange hn hg hS hSU hr hr' hf (hh.mul hη.continuousOn) (hsf.trans hKS)
    (tsupport_mul_subset_right.trans hηs)
  have hq (z) (hz : z ∈ S) (hk : z ∉ K) : avg g (geodesic hg) r f z = 0 := by
    unfold avg
    rw [angular_integral]
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
    filter_upwards [ballLaw_unit hn (hg.2.1 z (hSU hz))] with x hx
    exact (notMem_tsupport_iff_eventuallyEq.mp (mt (hback z hz _ hx) hk)).self_of_nhds
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := volume),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := volume)] at he
  · refine Eq.trans (setIntegral_congr_fun hK.measurableSet ?_) (he.trans
      (setIntegral_congr_fun hK.measurableSet ?_))
    · intro z hz
      simp [hη1 z hz]
    · intro z _
      by_cases hz : z ∈ tsupport f
      · have heq : avg g (geodesic hg) r (h * η) z = avg g (geodesic hg) r h z := by
          unfold avg
          rw [angular_integral,angular_integral]
          apply integral_congr_ae
          filter_upwards [ballLaw_unit hn (hg.2.1 z (hSU (hKS (hsf hz))))] with x hx
          change (h * η) (endpoint hg r (z,radial g z x)) = h _
          rw [Pi.mul_apply,hη1 _ (hforward z hz _ hx),mul_one]
          rfl
        simp only [heq]
      · simp [show f z = 0 from (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds]
  · intro z hz
    simp [show f z = 0 from (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsf z) hz)).self_of_nhds]
  · intro z hz
    by_cases hzs : z ∈ S
    · simp [hq z hzs hz]
    · simp [show η z = 0 from (notMem_tsupport_iff_eventuallyEq.mp (mt (@hηs z) hzs)).self_of_nhds]

theorem weighted_integrable (hn : 0 < n) (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {r : ℝ} (hr : survives hg K r)
    {f h : Domain m n → ℝ} (hf : ContinuousOn f U) (hh : ContinuousOn h U) :
    IntegrableOn (fun z => h z * avg g (geodesic hg) r f z * density g z) K :=
  ((avg_integrable hn hg hK hKU hr hf).continuousOn_mul (hh.mono hKU) hK
    ).mul_continuousOn (density_cont hg hKU) hK

theorem fiber_test (hn : 0 < n) (hg : Regular U g) {K : Set (Domain m n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {r : ℝ} (hr : survives hg K r)
    {f : Domain m n → ℝ} (hf : ContinuousOn f U) {z : Domain m n} (hz : z ∈ K) :
    Integrable (fun x => f (endpoint hg r (z,radial g z x))) (ballLaw g z) :=
  (angular_integrable hn hg hK hKU
    (F := fun z v => f (endpoint hg r (z,v)))
    (hf.comp (endpoint_cont hg hKU hr) (endpoint_maps hg hr))).2 z hz

end Joint

section Assembly
open Specs.D13Unified.Ch11.Flow
variable {g : MetricField m n} {φ : Domain m n → ℝ}

/-- Conservation of Hamiltonian energy on a unit initial covector gives
unit metric speed for the projected curve at every surviving time. -/
theorem geodesic_unit (hg : Regular U g) {z : Domain m n} (hz : z ∈ U)
    {v : V n} (hv : speed g z v = 1) {r : ℝ}
    (hs : (z.1,initial g z v) ∈ timeDomainValue (jointEquation hg) r) :
    speed g (z.1,(geodesic hg z v r).1) (geodesic hg z v r).2 = 1 := by
  let y := trajectory hg z.1 (initial g z v) r
  have hx := (compare_joint hg hs).1
  have hy : y ∈ cotangent U z.1 := (trajectory_deriv hg hx).1
  have h : dualSpeed g z.1 y = 1 :=
    (cotangent_energy hg z.1 hx).trans ((initial_energy (hg.2.1 _ hz) v).trans hv)
  change speed g (z.1,position y) (velocity g z.1 y) = 1
  rw [velocity,h,inv_one,one_smul,speed_eq,lowered_lift hg hy,dotProduct_comm]
  exact h

theorem quotient_integrable (hn : 0 < n) (hg : Regular U g)
    {K : Set (Domain m n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : ContinuousOn u U) (hφ : ContinuousOn φ U)
    {r : ℝ} (hr : survives hg K r) (hr' : survives hg K (-r)) (h0 : survives hg K 0) :
    IntegrableOn (weightedQuotient g (geodesic hg) u φ r) K ∧
    ∀ z ∈ K, Integrable (fun x => geodesicQuotient (geodesic hg) u z r (radial g z x))
      (ballLaw g z) := by
  have hc (s : ℝ) (hs : survives hg K s) :
      ContinuousOn (u ∘ endpoint hg s) (unitBundle g K) :=
    hu.comp (endpoint_cont hg hKU hs) (endpoint_maps hg hs)
  have h := angular_integrable hn hg hK hKU
    (F := fun z => geodesicQuotient (geodesic hg) u z r)
    ((((hc r hr).add (hc (-r) hr')).sub ((hc 0 h0).const_mul 2)).div_const (r^2))
  exact ⟨IntegrableOn.mul_continuousOn (h.1.const_mul (n : ℝ))
    ((hφ.mono hKU).mul (density_cont hg hKU)) hK,h.2⟩

theorem product_integrable (hn : 0 < n) (hg : Regular U g)
    {K : Set (Domain m n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : ContinuousOn u U) (hφ : ContinuousOn φ U)
    {r : ℝ} (hr : survives hg K r) :
    IntegrableOn (fun z => (n : ℝ) * angular g z (stepProduct (geodesic hg) u φ z r) *
      density g z) K ∧
    ∀ z ∈ K, Integrable (fun x => stepProduct (geodesic hg) u φ z r (radial g z x))
      (ballLaw g z) := by
  have hc (f : Domain m n → ℝ) (hf : ContinuousOn f U) :
      ContinuousOn (fun y : Domain m n × V n => step (geodesic hg) f y.1 r y.2)
        (unitBundle g K) := by
    have h₁ := hf.comp (endpoint_cont hg hKU hr) (endpoint_maps hg hr)
    have h₂ : ContinuousOn (f ∘ Prod.fst) (unitBundle g K) :=
      hf.comp continuous_fst.continuousOn (fun y hy => hKU hy.1)
    exact (h₁.sub h₂).const_mul r⁻¹
  have h := angular_integrable hn hg hK hKU
    (F := fun z => stepProduct (geodesic hg) u φ z r) ((hc u hu).mul (hc φ hφ))
  exact ⟨IntegrableOn.mul_continuousOn (h.1.const_mul (n : ℝ)) (density_cont hg hKU) hK,h.2⟩

/-- The centered difference paired with a compactly supported test equals
the negative mean of the two signed first-difference energies. -/
theorem reversible_steps (hn : 0 < n) (hg : Regular U g)
    (hu : ContinuousOn u U) (hφ : ContinuousOn φ U)
    {K S : Set (Domain m n)} (hK : IsCompact K) (hS : IsCompact S)
    (hKS : K ⊆ S) (hSU : S ⊆ U) (hsupp : tsupport φ ⊆ K)
    {η : Domain m n → ℝ} (hη : Continuous η) (hη1 : ∀ z ∈ K, η z = 1)
    (hηs : tsupport η ⊆ S) {a : ℝ}
    (hcontrol : ∀ z ∈ S, ∀ v, speed g z v = 1 → ∀ s : ℝ, |s| < a →
      (z.1,initial g z v) ∈ timeDomainValue (jointEquation hg) s ∧
      (z ∈ tsupport φ → endpoint hg s (z,v) ∈ K) ∧
      (endpoint hg s (z,v) ∈ tsupport φ → z ∈ K))
    {r : ℝ} (hr : 0 < r) (hra : r < a) :
    (∫ z in K, weightedQuotient g (geodesic hg) u φ r z) =
      -(energyIntegral g (geodesic hg) u φ K r +
        energyIntegral g (geodesic hg) u φ K (-r)) / 2 := by
  have hKU := hKS.trans hSU
  have hup : ContinuousOn (u * φ) U := hu.mul hφ
  have hsurv (s : ℝ) (hs : |s| < a) : survives hg S s :=
    fun z hz v hv => (hcontrol z hz v hv s hs).1
  refine Eq.trans ?_ (GeodesicStepIdentity.finiteStep g (geodesic hg) u φ K r
    (ballLaw g) (radial g) hK.measurableSet hr.ne'
    (fun z hz => ballLaw_probability (hg.2.1 z (hKU hz)))
    (fun z _ => angular_integral g z)
    (((hup.mono hKU).mul (density_cont hg hKU)).integrableOn_compact hK) ?_)
  · apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    unfold weightedQuotient
    congr 2
    rw [angular_integral,angular_integral]
    apply integral_congr_ae
    filter_upwards [ballLaw_unit hn (hg.2.1 z (hKU hz))] with x hx
    simp only [geodesicQuotient,secondQuotient,(geodesic_zero hg (hKU hz) hx).2,Prod.mk.eta]
  · intro s hs
    have hsa : |s| < a := by
      rcases hs with rfl|rfl <;> simpa only [abs_neg,abs_of_pos hr] using hra
    have hsK : survives hg K s := fun z hz => hsurv s hsa z (hKS hz)
    have exch {f h : Domain m n → ℝ} (hf : ContinuousOn f U) (hh : ContinuousOn h U)
        (hfφ : tsupport f ⊆ tsupport φ) :
        (∫ z in K, h z * avg g (geodesic hg) s f z * density g z) =
          ∫ z in K, f z * avg g (geodesic hg) s h z * density g z :=
      local_exchange hn hg hK hS hKS hSU hη hη1 hηs (hsurv s hsa) (hsurv (-s) (by rwa [abs_neg]))
        hf hh (hfφ.trans hsupp)
        (fun z hz v hv =>
          (hcontrol z (hKS (hsupp (hfφ hz))) v hv s hsa).2.1 (hfφ hz))
        (fun z hz v hv he => (hcontrol z hz v hv s hsa).2.2 (hfφ he))
    refine ⟨fun z hz => ⟨fiber_test hn hg hK hKU hsK hu hz,
      fiber_test hn hg hK hKU hsK hφ hz,fiber_test hn hg hK hKU hsK hup hz⟩,
      (avg_integrable hn hg hK hKU hsK hup).mul_continuousOn (density_cont hg hKU) hK,
      weighted_integrable hn hg hK hKU hsK hφ hu,weighted_integrable hn hg hK hKU hsK hu hφ,
      ?_,exch hφ hu (Subset.refl _)⟩
    have he := exch hup (h := (1 : Domain m n → ℝ)) continuousOn_const tsupport_mul_subset_right
    simp only [Pi.one_apply,one_mul] at he
    refine he.trans (setIntegral_congr_fun hK.measurableSet ?_)
    intro z hz
    have hone : avg g (geodesic hg) s 1 z = 1 := by
      unfold avg
      rw [angular_integral]
      let := ballLaw_probability (hg.2.1 z (hKU hz))
      simp
    simp only [hone,mul_one,Pi.mul_apply]

/-- The spatial distributional bound, with any number of smooth metric
parameters. The upper supports need only exist locally at each contact. -/
theorem distribution : Specs.IndexGeometry.GEO12.SupportDistribution.distribution := by
  intro m n U g hg u b hu hb hl hs φ hφ hpos
  by_cases hn : 0 < n
  · let ok := fun (z : Domain m n) (v : V n) (s : ℝ) =>
      (z.1,initial g z v) ∈ timeDomainValue (jointEquation hg) s
    have hflow : ∀ C : Set (Domain m n), IsCompact C → C ⊆ U →
        ∃ a > (0 : ℝ), ∀ z ∈ C, ∀ v, speed g z v = 1 →
          geodesic hg z v 0 = (z.2,v) ∧ ∀ s : ℝ, |s| < a →
            ok z v s ∧ spray U g (geodesic hg) z v s ∧
            speed g (z.1,(geodesic hg z v s).1) (geodesic hg z v s).2 = 1 := by
      intro C hC hCU
      obtain ⟨a,ha,h⟩ := uniform_geodesics hg hC hCU
      refine ⟨a,ha,fun z hz v hv => ⟨(h z hz v hv).1,fun s hsa => ?_⟩⟩
      obtain ⟨hp,hok⟩ := (h z hz v hv).2 s hsa
      exact ⟨hok,hp,geodesic_unit hg (hCU hz) hv hok⟩
    obtain ⟨K,S,η,a,D,A,hK,hS,hsupp,hKS,hSU,hη,hη1,hηs,ha,_,hA,hcontrol,hP⟩ :=
      CompactGeodesicControl.control U g hg (geodesic hg) (tsupport φ) hφ.1 hφ.2.1
        (fun _ hc hcu => unit_compact hg hc hcu)
        (fun k i j _ hz => (gamma_continuous hg hz k i j).continuousWithinAt) ok hflow
    have hKU := hKS.trans hSU
    have hsurv (s : ℝ) (hsa : |s| < a) : survives hg K s :=
      fun z hz v hv => (hcontrol z (hKS hz) v hv s hsa).1
    have hq (r : ℝ) (hr : 0 < r) (hra : r < a) :=
      quotient_integrable hn hg hK hKU hu.continuousOn hφ.2.2.continuousOn
        (hsurv r (by rwa [abs_of_pos hr])) (hsurv (-r) (by rwa [abs_neg,abs_of_pos hr]))
        (hsurv 0 (by rwa [abs_zero]))
    have hp (r : ℝ) (hra : |r| < a) :=
      product_integrable hn hg hK hKU hu.continuousOn hφ.2.2.continuousOn (hsurv r hra)
    exact distribution_of_steps (P := geodesic hg) (D := D) hn hg hu hb hl hs hφ hpos
      hK hS hKS hSU hsupp ha hA hP
      (fun r hr hra => (hq r hr hra).2)
      (fun r hr hra => (hq r hr hra).1)
      (fun r _ hra z hz => ((hp r hra).2 z hz).aestronglyMeasurable)
      (fun r _ hra => (hp r hra).1.aestronglyMeasurable)
      (fun _ hr hra => reversible_steps hn hg hu.continuousOn hφ.2.2.continuousOn
        hK hS hKS hSU hsupp hη hη1 hηs hcontrol hr hra)
  · have he : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact distribution_zero hg.1 hs hpos

end Assembly
end IndexGeometry.GEO12.SupportDistribution
