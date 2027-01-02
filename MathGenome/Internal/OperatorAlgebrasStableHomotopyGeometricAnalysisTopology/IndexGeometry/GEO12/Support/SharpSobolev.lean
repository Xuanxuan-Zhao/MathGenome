import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SharpSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Conformal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RoundChartCutoff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RoundChartGluing
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SobolevTranslationCharacterization
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.SubcriticalSobolevEmbedding

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal NNReal
namespace IndexGeometry.GEO12.SharpSobolev
open Conformal
variable {n : ℕ} {w : E n → ℝ} {G : E n → E n}

lemma compact_round (hw : CompactH1 w G) : roundH1 w G := by
  refine ⟨⟨fun _ _ => hw.2.1.restrict _, fun i =>
    ⟨fun _ _ => (hw.2.2 i).1.restrict _, (hw.2.2 i).2⟩⟩, ?_⟩
  have hc : Continuous (fun x : E n => x ⬝ᵥ x) := by
    unfold dotProduct
    fun_prop
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn hw.1 hc.continuousOn
  refine ⟨0, 0, (|C| + 1)⁻¹, by positivity, ?_, ?_⟩
  · simp [CompactH1, HasCompactSupport, tsupport, MemLp.zero]
  intro x hx hδ
  symm
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have hb := hC _ hm
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hx.ne',
    mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)] at hb
  exact (not_lt_of_ge (hb.trans (le_abs_self C))) ((lt_add_one _).trans
    ((lt_inv_comm₀ (by positivity) hx).mpr hδ))

open ExpandedFA.Sobolev ExpandedFA.Distributions

lemma compact_estimate (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : E n → ℝ) G, CompactH1 w G →
    Integrable (fun x => |w x| ^ p n) volume ∧
    (∫ x, |w x| ^ p n) ^ (2 / p n) ≤ C * ∫ x, G x ⬝ᵥ G x := by
  have ht : (2 : ℝ≥0) < n := by exact_mod_cast (show 2 < n from hn)
  obtain ⟨C,h⟩ := Subcritical.whole_space_inequality n 2 (by norm_num) ht
  rw [ENNReal.coe_two] at h
  refine ⟨(C : ℝ)^2,sq_nonneg _,?_⟩
  intro w G hw
  let μ := volume.restrict ((⊤ : Opens (E n)) : Set (E n))
  have hm : μ = volume := Measure.restrict_univ
  have hu : MemLp w 2 μ := hm.symm ▸ hw.2.1
  have hg (i : Fin n) : MemLp (fun x => G x i) 2 μ := by rw [hm]; exact (hw.2.2 i).1
  let u := hu.toLp w
  let g := fun i => (hg i).toLp _
  have eu : u =ᵐ[volume] w := hm ▸ hu.coeFn_toLp
  have eg (i) : g i =ᵐ[volume] fun x => G x i := hm ▸ (hg i).coeFn_toLp
  obtain ⟨v,hv,hvj⟩ := Translation.exists_sobolev_of_coordinate_derivatives
    (d := n) (p := 2) (𝕜 := ℝ) u g (by
      intro j φ
      refine Eq.trans (integral_congr_ae ?_) (((hw.2.2 j).2 φ φ.contDiff φ.hasCompactSupport).trans
        (congrArg Neg.neg (integral_congr_ae ?_)))
      · filter_upwards [eg j] with x hx
        rw [hx, mul_comm]
      · filter_upwards [eu] with x hx
        rw [hx, testPartial_single_apply, mul_comm]
        rfl)
  have H := (h ℝ v).1
  rw [hv] at H
  have H' := (memLp_congr_ae eu).mp H
  have he : (Subcritical.criticalExponent n 2 : ℝ) = p n := by
    rw [Subcritical.criticalExponent_coe ht, p, mul_comm]
    norm_num
  have hpos : 0 < p n := by
    have : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
    unfold p
    exact div_pos (by positivity) (by linarith)
  have hne : (Subcritical.criticalExponent n 2 : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show Subcritical.criticalExponent n 2 ≠ 0 from
      ne_of_gt (by exact_mod_cast (he.symm ▸ hpos : (0 : ℝ) < (Subcritical.criticalExponent n 2 : ℝ))))
  constructor
  · simpa only [ENNReal.coe_toReal, he, Real.norm_eq_abs] using
      H'.integrable_norm_rpow hne ENNReal.coe_ne_top
  have hgr := Subcritical.weakGradient_memLp v
  rw [Opens.coe_top, Measure.restrict_univ] at hgr
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hgr.eLpNorm_ne_top)
    (h ℝ v).2
  rw [hv,eLpNorm_congr_ae eu,ENNReal.toReal_mul,ENNReal.coe_toReal,
    toReal_eLpNorm,toReal_eLpNorm] at hb
  have hs := pow_le_pow_left₀ lpNorm_nonneg hb 2
  rw [mul_pow,lpNorm_eq_integral_norm_rpow_toReal hne ENNReal.coe_ne_top
    H'.aestronglyMeasurable, ENNReal.coe_toReal,he,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num) hgr.aestronglyMeasurable] at hs
  have hg' : (∫ x, ‖Subcritical.weakGradient v x‖ ^ (2 : ℝ)) = ∫ x, G x ⬝ᵥ G x := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr eg] with x hx
    rw [Real.rpow_two, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change (v.val (Translation.firstIndex j) x)^2 = _
    rw [hvj, hx, sq]
  rw [ENNReal.toReal_ofNat,hg'] at hs
  simp only [Real.norm_eq_abs] at hs
  rw [← Real.rpow_mul_natCast (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)),
    ← Real.rpow_mul_natCast (integral_nonneg (fun x => show 0 ≤ G x ⬝ᵥ G x from Finset.sum_nonneg fun _ _ => mul_self_nonneg _))] at hs
  norm_num [div_eq_mul_inv,mul_comm] at hs ⊢
  exact hs

lemma compact_mass (hn : 3 ≤ n) (hw : CompactH1 w G) :
    Integrable (fun x => |w x| ^ p n) volume := by
  obtain ⟨_,_,h⟩ := compact_estimate hn
  exact (h w G hw).1

lemma a_pos (hn : 3 ≤ n) : 0 < a n := by
  have : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

lemma dot_nonneg (v : E n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma round_lower (hn : 3 ≤ n) : 0 ∈ lowerBounds (roundValues n) := by
  rintro _ ⟨u,D,_,_,rfl⟩
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  apply div_nonneg
  · apply integral_nonneg
    intro x
    exact mul_nonneg (add_nonneg
      (div_nonneg (mul_nonneg (a_pos hn).le (dot_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)))
      (pow_nonneg (omega_pos x).le _)
  · apply Real.rpow_nonneg
    exact integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (pow_nonneg (omega_pos x).le _)

theorem euclidean : Specs.IndexGeometry.GEO12.SharpSobolev.euclidean := by
  intro n hn w G hw
  refine ⟨compact_mass hn hw, ?_⟩
  have hp : 0 < p n := by
    have : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
    exact div_pos (by positivity) (by linarith)
  have H : 0 ≤ a n * ∫ x, G x ⬝ᵥ G x :=
    mul_nonneg (a_pos hn).le (integral_nonneg fun _ => dot_nonneg _)
  by_cases hz : w =ᵐ[volume] 0
  · have hzero : (∫ x, |w x| ^ p n) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      simp [hx, Real.zero_rpow hp.ne']
    rwa [hzero, Real.zero_rpow (div_pos (by norm_num : (0 : ℝ) < 2) hp).ne', mul_zero]
  have hm : 0 ≤ (∫ x, |w x| ^ p n) ^ (2 / p n) :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
  rcases hm.eq_or_lt with e|e
  · rwa [← e, mul_zero]
  apply (le_div_iff₀ e).mp
  rw [← integral_const_mul]
  obtain ⟨hu,he⟩ := (stereographic n hn).2 w G hw hz
  rw [← he]
  exact csInf_le ⟨0,round_lower hn⟩ ⟨_,_,compact_round hu,stereo_nonzero hz,rfl⟩

section Gluing
variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [Fintype ι]

lemma square_minkowski {r : ℝ} (hr : 2 ≤ r) (u : X → ℝ) (f : ι → X → ℝ)
    (hs : ∀ x, ∑ i, f i x ^ 2 = u x ^ 2)
    (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hi : ∀ i, Integrable (fun x => |f i x| ^ r) μ) :
    Integrable (fun x => |u x| ^ r) μ ∧
    (∫ x, |u x| ^ r ∂μ) ^ (2 / r) ≤
      ∑ i, (∫ x, |f i x| ^ r ∂μ) ^ (2 / r) := by
  let q := ENNReal.ofReal (r / 2)
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  have h0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have ht : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : q.toReal = r / 2 := ENNReal.toReal_ofReal (by linarith)
  have eq (v : X → ℝ) : (fun x => ‖v x ^ 2‖ ^ q.toReal) = fun x => |v x| ^ r := by
    funext x
    rw [he, norm_pow, Real.norm_eq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  let F := fun i x => f i x ^ 2
  have hF (i) (_ : i ∈ Finset.univ) : MemLp (F i) q μ := by
    apply (integrable_norm_rpow_iff ((hm i).pow 2) h0 ht).mp
    simp only [Pi.pow_apply, eq]
    exact hi i
  have hsum : ∑ i, F i = fun x => u x ^ 2 := by
    funext x
    rw [Finset.sum_apply]
    exact hs x
  have hu := memLp_finsetSum' _ hF
  rw [hsum] at hu
  have hnorm (v : X → ℝ) (hv : MemLp (fun x => v x ^ 2) q μ) :
      lpNorm (fun x => v x ^ 2) q μ = (∫ x, |v x| ^ r ∂μ) ^ (2 / r) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal h0 ht hv.aestronglyMeasurable, eq, he, inv_div]
  constructor
  · rw [← eq]
    exact hu.integrable_norm_rpow h0 ht
  · have h := lpNorm_sum_le hF hq
    rw [hsum, hnorm u hu] at h
    exact h.trans_eq (Finset.sum_congr rfl fun i hi => hnorm (f i) (hF i hi))

end Gluing

open Geometry
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma square_cover {M : Manifold} [CompactSpace M] (U : M → Set M)
    (ho : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x) :
    ∃ (s : Finset M) (χ : s → M → ℝ),
      (∀ i, ScalarOn M Set.univ (χ i)) ∧ (∀ i, tsupport (χ i) ⊆ U i) ∧
      ∀ x, ∑ i, χ i x ^ 2 = 1 := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have H : Set.univ ⊆ ⋃ i : s, U i := by
    intro x h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs h)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩
  obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun i : s => U i) (fun i => ho i) H
  let S := fun x => ∑ i, P i x * P i x
  have hp (x) : 0 < S x := by
    have h := P.sum_eq_one (Set.mem_univ x)
    rw [finsum_eq_sum_of_fintype] at h
    obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,hi,mul_self_pos.mpr hn⟩
  have hS : ScalarOn M Set.univ S := by
    apply contMDiffOn_finsetSum
    intro i _
    exact (P i).contMDiff.contMDiffOn.mul (P i).contMDiff.contMDiffOn
  let b := fun x => S x ^ (-(1 / 2 : ℝ))
  refine ⟨s, fun i => (P i : M → ℝ) * b, fun i =>
    (P i).contMDiff.contMDiffOn.mul (pow_smooth hS hp _), fun i =>
    tsupport_mul_subset_left.trans (hP i), ?_⟩
  intro x
  simp only [Pi.mul_apply, mul_pow, sq (P _ x), ← Finset.sum_mul]
  change S x * (S x ^ (-(1 / 2 : ℝ))) ^ 2 = 1
  rw [← Real.rpow_mul_natCast (hp x).le]
  norm_num
  rw [Real.rpow_neg_one]
  exact mul_inv_cancel₀ (hp x).ne'

lemma global_of_local {M : Manifold} [CompactSpace M] (hn : 3 ≤ M.dim)
    (g : RiemannianMetric M) (μ : Measure M) (A : ℝ)
    (hl : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ χ : M → ℝ, ScalarOn M Set.univ χ → tsupport χ ⊆ U →
      ∃ C : ℝ, ∀ u G, H1 g μ u G →
        Integrable (fun y => |χ y * u y| ^ p M.dim) μ ∧
        (∫ y, |χ y * u y| ^ p M.dim ∂μ) ^ (2 / p M.dim) ≤
          A * (∫ y, χ y ^ 2 * g.g y (G y) (G y) ∂μ) + C * ∫ y, u y ^ 2 ∂μ) :
    ∃ C : ℝ, ∀ u G, H1 g μ u G →
      Integrable (fun y => |u y| ^ p M.dim) μ ∧
      (∫ y, |u y| ^ p M.dim ∂μ) ^ (2 / p M.dim) ≤
        A * (∫ y, g.g y (G y) (G y) ∂μ) + C * ∫ y, u y ^ 2 ∂μ := by
  choose U ho hx h using hl
  obtain ⟨s,χ,hχ,hs,h1⟩ := square_cover U ho hx
  choose C hC using fun i : s => h i (χ i) (hχ i) (hs i)
  refine ⟨∑ i, C i, ?_⟩
  intro u G hu
  have hp : 2 ≤ p M.dim := by
    have : (2 : ℝ) < M.dim := by exact_mod_cast (show 2 < M.dim from hn)
    exact (le_div_iff₀ (by linarith : 0 < (M.dim : ℝ) - 2)).mpr (by linarith)
  have he (x) : ∑ i, (χ i x * u x) ^ 2 = u x ^ 2 := by
    simp only [mul_pow, ← Finset.sum_mul, h1, one_mul]
  obtain ⟨hi,hle⟩ := square_minkowski (μ := μ) hp u (fun i x => χ i x * u x) he
    (fun i => (smooth_cont (hχ i)).aestronglyMeasurable.mul hu.1.aestronglyMeasurable)
    (fun i => (hC i u G hu).1)
  refine ⟨hi, hle.trans ((Finset.sum_le_sum fun i _ => (hC i u G hu).2).trans_eq ?_)⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hI (i : s) : Integrable (fun y => χ i y ^ 2 * g.g y (G y) (G y)) μ :=
    bounded_times ((smooth_cont (hχ i)).pow 2) hu.2.1
  rw [← integral_finsetSum _ fun i _ => hI i]
  simp only [← Finset.sum_mul, h1, one_mul]

lemma smooth_compact (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    CompactH1 w (fun x i => fderiv ℝ w x (Pi.single i 1)) := by
  have hu : MemLp w 2 volume := hw.continuous.memLp_of_hasCompactSupport hc
  refine ⟨hc,hu,fun i => ?_⟩
  let e : E n := Pi.single i 1
  have hd : MemLp (fun x => fderiv ℝ w x e) 2 volume :=
    ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ e)
  refine ⟨hd,fun φ hφ hφc => ?_⟩
  have ht : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hg : MemLp (fun x => fderiv ℝ φ x e) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ e)
  symm
  rw [neg_eq_iff_eq_neg]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hd.integrable_mul ht) (hu.integrable_mul hg) (hu.integrable_mul ht)
    (fun x _ => hw.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)

lemma round_nonempty (n : ℕ) : (roundValues n).Nonempty := by
  obtain ⟨f,_,hc,hf,_,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := (0 : E n)) (s := Set.univ) Filter.univ_mem
  refine ⟨_,f,_,compact_round (smooth_compact hf hc),?_,rfl⟩
  intro hz
  have h := Measure.eq_of_ae_eq hz hf.continuous continuous_zero
  simp [h] at h1

lemma positive_of_embedding {C : ℝ} (hC : 0 < C)
    (h : ∀ (u : E n → ℝ) D, roundH1 u D →
      Integrable (fun x => |u x| ^ p n * omega x ^ n) volume ∧
      (∫ x, |u x| ^ p n * omega x ^ n) ^ (2 / p n) ≤
        C * ∫ x, (a n * (D x ⬝ᵥ D x) / omega x ^ 2 +
          (n : ℝ) * (n - 1 : ℝ) * u x ^ 2) * omega x ^ n) :
    0 < sphereY n := by
  refine lt_of_lt_of_le (inv_pos.mpr hC) (le_csInf (round_nonempty n) ?_)
  rintro _ ⟨u,D,hu,hz,rfl⟩
  obtain ⟨hi,hb⟩ := h u D hu
  have hmass : 0 < ∫ x, |u x| ^ p n * omega x ^ n := by
    have hnn : 0 ≤ (fun x => |u x| ^ p n * omega x ^ n) :=
      fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (omega_pos x).le _)
    refine (integral_nonneg hnn).lt_of_ne (Ne.symm ?_)
    intro hzero
    apply hz
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hi).mp hzero] with x hx
    by_contra hnz
    have ha : 0 < |u x| := abs_pos.mpr hnz
    exact (mul_pos (Real.rpow_pos_of_pos ha (p n)) (pow_pos (omega_pos x) n)).ne' hx
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hmass _)).mpr ((inv_mul_le_iff₀ hC).mpr hb)

section LinearChange

lemma direction_mem (hw : CompactH1 w G) (v : E n) :
    MemLp (fun x => G x ⬝ᵥ v) 2 volume := by
  unfold dotProduct
  exact memLp_finsetSum _ fun i _ => (hw.2.2 i).1.mul_const _

lemma weak_direction (hw : CompactH1 w G) (v : E n) (φ : E n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, (G x ⬝ᵥ v) * φ x) = -(∫ x, w x * fderiv ℝ φ x v) := by
  have hv : ∑ i, v i • (Pi.single i 1 : E n) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have he (x) : fderiv ℝ φ x v =
      ∑ i, v i * fderiv ℝ φ x (Pi.single i 1) := by
    conv_lhs => rw [← hv]
    rw [map_sum]
    simp
  have ht : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd (i : Fin n) : MemLp (fun x => fderiv ℝ φ x (Pi.single i 1)) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  simp_rw [he, dotProduct, Finset.sum_mul, Finset.mul_sum]
  erw [integral_finsetSum _ (fun i _ => (((hw.2.2 i).1.mul_const (v i)).integrable_mul ht)),
      integral_finsetSum _ (fun i _ => hw.2.1.integrable_mul ((hd i).const_mul (v i))),
      ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply]
  simp_rw [mul_comm (G _ i) (v i), mul_assoc (v i), mul_left_comm (w _) (v i),
    integral_const_mul, (hw.2.2 i).2 φ hφ hc, mul_neg]

variable (L : E n ≃L[ℝ] E n)
def jac : ℝ := |(LinearMap.det (L : E n →ₗ[ℝ] E n))⁻¹|

lemma jac_pos : 0 < jac L := by
  apply abs_pos.mpr
  exact inv_ne_zero (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

lemma linear_map_volume :
    Measure.map L volume = ENNReal.ofReal (jac L) • volume := by
  exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (f := (L : E n →ₗ[ℝ] E n)) (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

lemma linear_integral (f : E n → ℝ) : (∫ x, f (L x)) = jac L * ∫ x, f x := by
  erw [← L.toHomeomorph.measurableEmbedding.integral_map f]
  change (∫ x, f x ∂Measure.map L volume) = _
  rw [linear_map_volume, integral_smul_measure, ENNReal.toReal_ofReal (jac_pos L).le,
    smul_eq_mul]

def pullD (G : E n → E n) (x : E n) (i : Fin n) := G (L x) ⬝ᵥ L (Pi.single i 1)

lemma linear_compact (hw : CompactH1 w G) : CompactH1 (w ∘ L) (pullD L G) := by
  have hm (f : E n → ℝ) (hf : MemLp f 2 volume) : MemLp (f ∘ L) 2 volume := by
    apply MemLp.comp_of_map _ L.continuous.aemeasurable
    rw [linear_map_volume]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hw.1.comp_homeomorph L.toHomeomorph,hm w hw.2.1,fun i =>
    ⟨hm _ (direction_mem hw _),?_⟩⟩
  intro φ hφ hc
  let ψ := φ ∘ L.symm
  let e : E n := Pi.single i 1
  have hd (x) : fderiv ℝ ψ (L x) (L e) = fderiv ℝ φ x e := by
    unfold ψ
    rw [fderiv_comp _ (hφ.differentiable (by simp) _) L.symm.differentiableAt,
      L.symm.fderiv, ContinuousLinearMap.comp_apply]
    simp
  have h := weak_direction hw (L e) ψ (hφ.comp L.symm.contDiff)
    (hc.comp_homeomorph L.symm.toHomeomorph)
  have hi := congrArg (fun t => jac L * t) h
  rw [mul_neg, ← linear_integral, ← linear_integral] at hi
  simp only [hd, show ∀ x, ψ (L x) = φ x from fun x => by simp [ψ]] at hi
  exact hi


def linearEnergy (G : E n → E n) (x : E n) :=
  ∑ i : Fin n, (G x ⬝ᵥ L (Pi.single i 1)) ^ 2

lemma linear_sobolev (hn : 3 ≤ n) (hw : CompactH1 w G) :
    sphereY n * (jac L * ∫ x, |w x| ^ p n) ^ (2 / p n) ≤
      a n * (jac L * ∫ x, linearEnergy L G x) := by
  rw [← linear_integral, ← linear_integral]
  simpa only [Function.comp_apply, linearEnergy, dotProduct, pullD, sq] using
    (euclidean n hn (w ∘ L) _ (linear_compact L hw)).2

end LinearChange
section ChartMass
open Sobolev WeakEmbedding
variable {M : Manifold} {D : PositiveDensity M} (m : DensityMeasure D) {z : M}

/-- Transfer integrability back from a chart using the prescribed density. -/
lemma chart_back {F : M → ℝ} {P : E M.dim → ℝ}
    (hi : Integrable P) (hs : ∀ x ∉ (chart z).source, F x = 0)
    (he : ∀ x ∈ (chart z).source, P (chart z x) = rho D z x * F x) :
    Integrable F m.μ := by
  let e := chart z
  let r := fun y => ENNReal.ofReal (rho D z (e.symm y))
  have ht := target_meas z
  have hr : AEMeasurable r (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((rho_smooth D z).continuousOn.comp (continuousOn_extChartAt_symm z)
        e.mapsTo_symm)).aemeasurable ht
  have hi' : Integrable (F ∘ e.symm) (Measure.map e (m.μ.restrict e.source)) := by
    rw [m.formula z]
    apply (integrable_withDensity_iff_integrable_smul₀' hr
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply hi.restrict.congr
    filter_upwards [ae_restrict_mem ht] with y hy
    have hx := e.map_target hy
    have h := he _ hx
    change P (e (e.symm y)) = _ at h
    rw [e.right_inv hy] at h
    simpa only [r, Function.comp_apply, ENNReal.toReal_ofReal (rho_positive D z _ hx).le,
      smul_eq_mul] using h
  have ho := (isOpen_extChartAt_source (I := M.model) z).measurableSet
  apply (integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.mpr hs)).mp
  apply (hi'.comp_aemeasurable ((continuousOn_extChartAt z).aemeasurable ho)).congr
  filter_upwards [ae_restrict_mem ho] with x hx
  exact congrArg F (e.left_inv hx)

def weight (D : PositiveDensity M) (z : M) (χ : M → ℝ) (x : M) :=
  χ x * rho D z x ^ ((p M.dim)⁻¹ - 1)

lemma weight_smooth {χ : M → ℝ} (hχ : ScalarOn M Set.univ χ) :
    ScalarOn M (chart z).source (weight D z χ) := by
  apply (hχ.mono (Set.subset_univ _)).mul
  intro x hx
  have h : ContDiffAt ℝ ∞ (fun t => t ^ ((p M.dim)⁻¹ - 1)) (rho D z x) :=
    contDiffAt_id.rpow_const_of_ne (rho_positive D z x hx).ne'
  exact (h.comp_contMDiffAt ((rho_smooth D z).contMDiffAt
    ((isOpen_extChartAt_source z).mem_nhds hx))).contMDiffWithinAt

lemma weight_support (χ : M → ℝ) : tsupport (weight D z χ) ⊆ tsupport χ :=
  tsupport_mul_subset_left (g := fun x => rho D z x ^ ((p M.dim)⁻¹ - 1))

lemma weight_mass (hn : 3 ≤ M.dim) (χ u : M → ℝ) {x : M} (hx : x ∈ (chart z).source) :
    |localRep D z (weight D z χ * u) (chart z x)| ^ p M.dim =
      rho D z x * |χ x * u x| ^ p M.dim := by
  have hr := rho_positive D z x hx
  have hp : 0 < p M.dim := by
    have : (2 : ℝ) < M.dim := by exact_mod_cast (show 2 < M.dim from hn)
    exact div_pos (by positivity) (by linarith)
  rw [rep_eq hx, Pi.mul_apply, weight, Real.rpow_sub_one hr.ne',
    show rho D z x * (χ x * (rho D z x ^ (p M.dim)⁻¹ / rho D z x) * u x) =
      rho D z x ^ (p M.dim)⁻¹ * (χ x * u x) by field_simp,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
    Real.mul_rpow (Real.rpow_pos_of_pos hr _).le (abs_nonneg _),
    ← Real.rpow_mul hr.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]

variable [CompactSpace M] [IsFiniteMeasure m.μ] {g : RiemannianMetric M}
  {χ u : M → ℝ} {G : TangentField M}

def chartDerivative (D : PositiveDensity M) (z : M) (g : RiemannianMetric M)
    (χ u : M → ℝ) (G : TangentField M) (y : E M.dim) (i : Fin M.dim) :=
  localRep D z (flux g u G (weight D z χ • coordField z i)) y

lemma chart_bound (hn : 3 ≤ M.dim) (hχ : ScalarOn M Set.univ χ)
    (hs : tsupport χ ⊆ (chart z).source) (hu : H1 g m.μ u G)
    (L : E M.dim ≃L[ℝ] E M.dim) :
    Integrable (fun x => |χ x * u x| ^ p M.dim) m.μ ∧
    sphereY M.dim * (jac L * ∫ x, |χ x * u x| ^ p M.dim ∂m.μ) ^ (2 / p M.dim) ≤
      a M.dim * (jac L * ∫ y, linearEnergy L (chartDerivative D z g χ u G) y) := by
  have hw : CompactH1 (localRep D z (weight D z χ * u)) (chartDerivative D z g χ u G) :=
    rep_h1 hu (weight_smooth hχ) ((weight_support χ).trans hs)
  have hp : 0 < p M.dim := by
    have : (2 : ℝ) < M.dim := by exact_mod_cast (show 2 < M.dim from hn)
    exact div_pos (by positivity) (by linarith)
  have hz (x) (hx : x ∉ (chart z).source) : |χ x * u x| ^ p M.dim = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx), zero_mul, abs_zero,
      Real.zero_rpow hp.ne']
  have hi := chart_back m (compact_mass hn hw) hz (fun _ hx => weight_mass hn χ u hx)
  have ht (y) (hy : y ∉ (chart z).target) :
      |localRep D z (weight D z χ * u) y| ^ p M.dim = 0 := by
    rw [rep_zero hy, abs_zero, Real.zero_rpow hp.ne']
  refine ⟨hi, ?_⟩
  rw [← (chart_integral m z hi hz ht (fun _ hx => weight_mass hn χ u hx)).2]
  exact linear_sobolev L hn hw

end ChartMass

theorem critical_integrable {M : Manifold} (hc : Closed M) (hn : 3 ≤ M.dim)
    {g : RiemannianMetric M} {μ : Measure M} (hm : Volume g μ)
    {u : M → ℝ} {G : TangentField M} (hu : H1 g μ u G) :
    Integrable (fun x => |u x| ^ p M.dim) μ := by
  have := hc.1
  obtain ⟨D,hD,m,rfl⟩ := hm
  have := finite_volume (g := g) (μ := m.μ) ⟨D,hD,m,rfl⟩
  obtain ⟨s,χ,hχ,hs,h1⟩ := square_cover (M := M) (fun z => (Sobolev.chart z).source)
    (fun _ => isOpen_extChartAt_source _) (fun _ => mem_extChartAt_source _)
  have hp : 2 ≤ p M.dim := by
    have : (2 : ℝ) < M.dim := by exact_mod_cast (show 2 < M.dim from hn)
    exact (le_div_iff₀ (by linarith : 0 < (M.dim : ℝ) - 2)).mpr (by linarith)
  exact (square_minkowski (μ := m.μ) hp u (fun i x => χ i x * u x)
    (fun x => by simp only [mul_pow, ← Finset.sum_mul, h1, one_mul])
    (fun i => (smooth_cont (hχ i)).aestronglyMeasurable.mul hu.1.aestronglyMeasurable)
    (fun i => (chart_bound m hn (hχ i) (hs i) hu (ContinuousLinearEquiv.refl ℝ _)).1)).1

section Comparison
open Sobolev WeakEmbedding
variable {M : Manifold} {D : PositiveDensity M} (m : DensityMeasure D)
  {g : RiemannianMetric M} {z : M} {χ u : M → ℝ} {G : TangentField M}

def energyFactor {n : ℕ} (L : E n ≃L[ℝ] E n) :=
  a n * jac L / (sphereY n * jac L ^ (2 / p n))

lemma linear_energy_int {G₀ : E n → E n} (L : E n ≃L[ℝ] E n) (hw : CompactH1 w G₀) :
    Integrable (linearEnergy L G₀) := by
  unfold linearEnergy
  exact integrable_finsetSum _ fun i _ => (direction_mem hw _).integrable_sq

lemma chart_estimate [CompactSpace M] [IsFiniteMeasure m.μ]
    (hn : 3 ≤ M.dim) (hy : 0 < sphereY M.dim)
    (hχ : ScalarOn M Set.univ χ) (hs : tsupport χ ⊆ (chart z).source)
    (hu : H1 g m.μ u G) (L : E M.dim ≃L[ℝ] E M.dim)
    {A C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ tsupport χ,
      energyFactor L * linearEnergy L (chartDerivative D z g χ u G) (chart z x) /
        rho D z x ≤ A * (χ x ^ 2 * g.g x (G x) (G x)) + C * u x ^ 2) :
    Integrable (fun x => |χ x * u x| ^ p M.dim) m.μ ∧
    (∫ x, |χ x * u x| ^ p M.dim ∂m.μ) ^ (2 / p M.dim) ≤
      A * (∫ x, χ x ^ 2 * g.g x (G x) (G x) ∂m.μ) + C * ∫ x, u x ^ 2 ∂m.μ := by
  obtain ⟨hi,he⟩ := chart_bound m hn hχ hs hu L
  refine ⟨hi, ?_⟩
  let B := chartDerivative D z g χ u G
  let P := fun y => energyFactor L * linearEnergy L B y
  classical
  let F := fun x => if x ∈ tsupport χ then P (chart z x) / rho D z x else 0
  have hw : CompactH1 (localRep D z (weight D z χ * u)) B :=
    rep_h1 hu (weight_smooth hχ) ((weight_support χ).trans hs)
  have hP : Integrable P := (linear_energy_int L hw).const_mul _
  have hzero (y) (hy : B y = 0) : P y = 0 := by
    simp [P, linearEnergy, hy]
  have hF (x) (hx : x ∉ (chart z).source) : F x = 0 := ite_eq_right (mt (@hs x) hx)
  have ht (y) (hy : y ∉ (chart z).target) : P y = 0 :=
    hzero y (funext fun _ => rep_zero hy _)
  have hcoord (x) (hx : x ∈ (chart z).source) :
      P (chart z x) = rho D z x * F x := by
    by_cases h : x ∈ tsupport χ
    · simp [F,h,mul_div_cancel₀ _ (rho_positive D z x hx).ne']
    rw [show F x = 0 from ite_eq_right h, mul_zero]
    apply hzero
    funext i
    change localRep D z _ (chart z x) = 0
    rw [rep_eq hx, flux_zero (vanish_smul (mt (@weight_support M D z χ x) h) _), mul_zero]
  have hFi := chart_back m hP hF hcoord
  have hb : Integrable (fun x => χ x ^ 2 * g.g x (G x) (G x)) m.μ :=
    bounded_times ((smooth_cont hχ).pow 2) hu.2.1
  calc
    _ ≤ ∫ y, P y := by
      unfold P
      rw [integral_const_mul, energyFactor, div_mul_eq_mul_div, le_div_iff₀
        (mul_pos hy (Real.rpow_pos_of_pos (jac_pos L) _))]
      rw [Real.mul_rpow (jac_pos L).le (integral_nonneg fun x =>
        Real.rpow_nonneg (abs_nonneg _) _)] at he
      simpa only [B, mul_assoc, mul_left_comm, mul_comm] using he
    _ = ∫ x, F x ∂m.μ := (chart_integral m z hFi hF ht hcoord).2
    _ ≤ _ := by
      rw [← integral_const_mul, ← integral_const_mul C, ← integral_add
        (hb.const_mul A) (hu.1.integrable_sq.const_mul C)]
      apply integral_mono hFi ((hb.const_mul A).add (hu.1.integrable_sq.const_mul C))
      intro x
      by_cases hx : x ∈ tsupport χ
      · rw [show F x = _ from ite_eq_left hx]
        exact hbound x hx
      rw [show F x = 0 from ite_eq_right hx, Pi.add_apply, image_eq_zero_of_notMem_tsupport hx]
      simpa using mul_nonneg hC (sq_nonneg (u x))

end Comparison

open Sobolev WeakEmbedding
open scoped Topology
section Freeze
variable {M : Manifold} {D : PositiveDensity M} {g : RiemannianMetric M}
  {z x : M}

lemma algebra_basis {V : Type} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ u, u ≠ 0 → 0 < B u u) :
    ∃ c : Module.Basis (Fin n) ℝ V, ∀ i j, B (c i) (c j) = if i = j then 1 else 0 := by
  letI : FiniteDimensional ℝ V := Module.Finite.of_basis b
  letI cd : InnerProductSpace.Core ℝ V := {
    inner := fun u v => B u v
    conj_inner_symm := fun u v => by simpa using hs v u
    re_inner_nonneg := fun u => by
      by_cases hu : u = 0
      · simp [hu]
      exact (hp u hu).le
    add_left := fun u v w => by simp
    smul_left := fun u v r => by simp
    definite := fun u h => Classical.byContradiction fun hu => (hp u hu).ne' h }
  letI := cd.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore cd.toCore
  have he : Module.finrank ℝ V = n := by simp [Module.finrank_eq_card_basis b]
  let c := (stdOrthonormalBasis ℝ V).reindex (finCongr he)
  exact ⟨c.toBasis, orthonormal_iff_ite.mp c.orthonormal⟩

def frameL (b c : Frame M z) : E M.dim ≃L[ℝ] E M.dim :=
  (c.equivFun.symm.trans b.equivFun).toContinuousLinearEquiv

lemma frameL_apply (b c : Frame M z) (i : Fin M.dim) :
    frameL b c (Pi.single i 1) = b.equivFun (c i) := by
  change b.equivFun (c.equivFun.symm _) = _
  simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]

lemma freeze (hD : D.value = volumeDensity g) (z : M) :
    ∃ L : E M.dim ≃L[ℝ] E M.dim, jac L = rho D z z ∧
      ∀ i j, g.g z ((coordinateFrame z z).equivFun.symm (L (Pi.single i 1)))
        ((coordinateFrame z z).equivFun.symm (L (Pi.single j 1))) =
        if i = j then 1 else 0 := by
  let b := coordinateFrame z z
  obtain ⟨c,hc⟩ := algebra_basis b (g.g z) (g.symm z) (g.positive z)
  refine ⟨frameL b c, ?_, ?_⟩
  · have hg : gram g z c = 1 := by
      ext i j
      simp [gram,hc,Matrix.one_apply]
    have hd : D.value z c = 1 := by simp [hD, volumeDensity,hg]
    have h := D.change z b c
    rw [hd] at h
    have he : LinearMap.det (frameL b c : E M.dim →ₗ[ℝ] E M.dim) =
        (b.toMatrix c).det := by
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin M.dim))]
      congr 1
      ext i j
      simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, frameL_apply]
    rw [jac,he,abs_inv,rho_eq_frame D z z (mem_extChartAt_source z)]
    have hn := (b.isUnit_det c).ne_zero
    exact (inv_eq_of_mul_eq_one_right h.symm)
  · intro i j
    simp only [frameL_apply]
    change g.g z (b.equivFun.symm (b.equivFun (c i))) (b.equivFun.symm (b.equivFun (c j))) = _
    simp [hc]
end Freeze

section LocalMetric
variable {M : Manifold} {D : PositiveDensity M} {g : RiemannianMetric M} {z x : M}

def inFrame (z x : M) (v : E M.dim) := (coordinateFrame z x).equivFun.symm v

lemma frame_metric_cont (g : RiemannianMetric M) (z : M) (f h : M × E M.dim → E M.dim)
    (hf : Continuous f) (hh : Continuous h) (hx : x ∈ (chart z).source) (v : E M.dim) :
    ContinuousAt (fun y : M × E M.dim =>
      g.g y.1 (inFrame z y.1 (f y)) (inFrame z y.1 (h y))) (x,v) := by
  simp only [inFrame, Module.Basis.equivFun_symm_apply, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply tendsto_finsetSum
  intro i _
  apply Filter.Tendsto.mul (((continuous_apply i).comp hh).continuousAt)
  apply tendsto_finsetSum
  intro j _
  have hc := (g.smooth _ (isOpen_extChartAt_source z) _ _
    (coordinateFrame_smooth z j) (coordinateFrame_smooth z i)).continuousOn.continuousAt
      ((isOpen_extChartAt_source z).mem_nhds hx)
  have H := hc.comp (continuous_fst.continuousAt (x := (x,v)))
  exact (((continuous_apply j).comp hf).continuousAt.mul H)

def proj (z : M) (g : RiemannianMetric M) (L : E M.dim ≃L[ℝ] E M.dim)
    (x : M) (v : Tangent M x) (i : Fin M.dim) :=
  g.g x v (inFrame z x (L (Pi.single i 1)))

def leading (D : PositiveDensity M) (z : M) (g : RiemannianMetric M)
    (L : E M.dim ≃L[ℝ] E M.dim) (x : M) (v : Tangent M x) :=
  energyFactor L * (rho D z x ^ (p M.dim)⁻¹) ^ 2 / rho D z x *
    ∑ i, proj z g L x v i ^ 2

lemma parseval_frame (g : RiemannianMetric M) (b : Frame M z)
    (hb : ∀ i j, g.g z (b i) (b j) = if i = j then 1 else 0) (v : Tangent M z) :
    ∑ i, (g.g z v (b i)) ^ 2 = g.g z v v := by
  have hv (i) : g.g z v (b i) = b.equivFun v i := by
    have he := b.equivFun.symm_apply_apply v
    rw [Module.Basis.equivFun_symm_apply] at he
    conv_lhs => rw [← he]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,hb]
    simp
  conv_rhs => arg 2; rw [← b.equivFun.symm_apply_apply v, Module.Basis.equivFun_symm_apply]
  simp only [map_sum,map_smul,smul_eq_mul,hv,sq]

lemma freeze_leading (hD : D.value = volumeDensity g) (z : M) :
    ∃ L : E M.dim ≃L[ℝ] E M.dim, ∀ v : Tangent M z,
      leading D z g L z v = (a M.dim / sphereY M.dim) * g.g z v v := by
  obtain ⟨L,hL,hb⟩ := freeze hD z
  let b := (Pi.basisFun ℝ (Fin M.dim)).map
    (L.toLinearEquiv.trans (coordinateFrame z z).equivFun.symm)
  refine ⟨L,fun v => ?_⟩
  have he (i) : b i = inFrame z z (L (Pi.single i 1)) := by
    simp [b,inFrame,Pi.basisFun_apply]
  have h : ∑ i, proj z g L z v i ^ 2 = g.g z v v := by
    simpa only [proj,he] using parseval_frame g b (by simp only [he]; exact hb) v
  have hj := jac_pos L
  rw [leading,h,energyFactor,← hL,← Real.rpow_mul_natCast hj.le,
    show (p M.dim)⁻¹ * (↑(2 : ℕ) : ℝ) = 2 / p M.dim by push_cast; ring]
  have hp := Real.rpow_pos_of_pos hj (2 / p M.dim)
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end LocalMetric

section Tube
variable {M : Manifold} {D : PositiveDensity M} {g : RiemannianMetric M}

lemma leading_near (hD : D.value = volumeDensity g) (z : M)
    {A : ℝ} (hA : a M.dim / sphereY M.dim < A) :
    ∃ (L : E M.dim ≃L[ℝ] E M.dim) (U : Set M), IsOpen U ∧ z ∈ U ∧
      U ⊆ (chart z).source ∧ ∀ x ∈ U, ∀ v : Tangent M x,
        leading D z g L x v ≤ A * g.g x v v := by
  obtain ⟨L,hL⟩ := freeze_leading hD z
  let V := fun y : M × E M.dim => inFrame z y.1 y.2
  let F := fun y : M × E M.dim => leading D z g L y.1 (V y)
  let H := fun y : M × E M.dim => A * g.g y.1 (V y) (V y)
  have hz : z ∈ (chart z).source := mem_extChartAt_source z
  have hsub : ({z} : Set M) ×ˢ Metric.sphere (0 : E M.dim) 1 ⊆
      interior {y | F y < H y} := by
    rintro ⟨x,v⟩ ⟨(rfl : x = z),hv⟩
    have hv' : v ≠ 0 := by
      intro e
      simp [e] at hv
    have hpos : 0 < g.g x (V (x,v)) (V (x,v)) :=
      g.positive _ _ (fun h => hv' ((coordinateFrame x x).equivFun.symm.map_eq_zero_iff.mp h))
    have hr := rho_positive D x x hz
    have hc : ContinuousAt (fun y : M × E M.dim => rho D x y.1) (x,v) :=
      by
        have hρ : ContinuousAt (rho D x) x := (rho_smooth D x).continuousOn.continuousAt
          ((isOpen_extChartAt_source x).mem_nhds hz)
        exact hρ.comp (continuous_fst.continuousAt (x := (x,v)))
    have hf : ContinuousAt F (x,v) := by
      apply ContinuousAt.mul
      · exact (continuousAt_const.mul ((hc.rpow_const (.inl hr.ne')).pow 2)).div hc hr.ne'
      apply tendsto_finsetSum
      intro i _
      exact (frame_metric_cont g x Prod.snd (fun _ => L (Pi.single i 1))
        continuous_snd continuous_const hz v).pow 2
    have hh : ContinuousAt H (x,v) :=
      continuousAt_const.mul (frame_metric_cont g x Prod.snd Prod.snd continuous_snd continuous_snd hz v)
    have he : F (x,v) < H (x,v) := by
      unfold F H
      rw [hL]
      exact mul_lt_mul_of_pos_right hA hpos
    exact mem_interior_iff_mem_nhds.mpr (hf.eventually_lt hh he)
  obtain ⟨U,W,ho,_,hu,hw,huw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hsub
  refine ⟨L,U ∩ (chart z).source, ho.inter (isOpen_extChartAt_source z),
    ⟨hu rfl,hz⟩,Set.inter_subset_right,?_⟩
  intro x hx v
  let t := (coordinateFrame z x).equivFun v
  by_cases h : t = 0
  · have hv : v = 0 := (coordinateFrame z x).equivFun.map_eq_zero_iff.mp h
    simp [hv,leading,proj]
  have ht : ‖t‖⁻¹ • t ∈ Metric.sphere (0 : E M.dim) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hh : F (x,‖t‖⁻¹ • t) < H (x,‖t‖⁻¹ • t) :=
    @interior_subset _ _ {y | F y < H y} (x,‖t‖⁻¹ • t) (huw ⟨hx.1,hw ht⟩)
  have he : V (x,‖t‖⁻¹ • t) = ‖t‖⁻¹ • v := by
    simp only [V,inFrame,t,map_smul,LinearEquiv.symm_apply_apply]
  unfold F H at hh
  rw [he] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)))
  simp only [leading,proj,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_pow,
    ← Finset.mul_sum] at hh
  unfold leading proj
  convert hh.le using 1 <;> ring

end Tube

section ErrorBound
variable {M : Manifold} {D : PositiveDensity M} {g : RiemannianMetric M}
  {z x : M} {χ u : M → ℝ} {G : TangentField M}

def remTerm (D : PositiveDensity M) (z : M) (g : RiemannianMetric M)
    (L : E M.dim ≃L[ℝ] E M.dim) (χ : M → ℝ) (x : M) (i : Fin M.dim) :=
  ∑ j, divergence g (weight D z χ • coordField z j) x * L (Pi.single i 1) j

lemma derivative_split (hx : x ∈ (chart z).source) (L : E M.dim ≃L[ℝ] E M.dim)
    (i : Fin M.dim) :
    chartDerivative D z g χ u G (chart z x) ⬝ᵥ L (Pi.single i 1) =
      rho D z x ^ (p M.dim)⁻¹ * χ x * proj z g L x (G x) i +
      rho D z x * remTerm D z g L χ x i * u x := by
  have hr := rho_positive D z x hx
  unfold dotProduct chartDerivative remTerm proj inFrame
  simp only [rep_eq hx, flux, Pi.smul_apply',map_smul,smul_eq_mul,weight,
    Real.rpow_sub_one hr.ne', Module.Basis.equivFun_symm_apply, map_sum,
    frame_coord hx, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

lemma young_sq {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    (a+b)^2 ≤ (1+d)*a^2 + (1+d⁻¹)*b^2 := by
  apply le_of_mul_le_mul_left _ hd
  field_simp
  nlinarith [sq_nonneg (d*a-b)]

def penalty (D : PositiveDensity M) (z : M) (g : RiemannianMetric M)
    (L : E M.dim ≃L[ℝ] E M.dim) (χ : M → ℝ) (d : ℝ) (x : M) :=
  energyFactor L * rho D z x * (1+d⁻¹) * ∑ i, remTerm D z g L χ x i ^ 2

lemma penalty_cont (hχ : ScalarOn M Set.univ χ)
    (hs : tsupport χ ⊆ (chart z).source) (L : E M.dim ≃L[ℝ] E M.dim) (d : ℝ) :
    ContinuousOn (penalty D z g L χ d) (tsupport χ) := by
  have hv (j : Fin M.dim) : Continuous (divergence g (weight D z χ • coordField z j)) :=
    smooth_cont (div_smooth g (smul_patch (weight_smooth hχ)
      ((weight_support χ).trans hs) (Transport.Native.extend_smooth z (basis z j))))
  have hr := (rho_smooth D z).continuousOn.mono hs
  have hc (i) : Continuous (fun x => remTerm D z g L χ x i) := by
    unfold remTerm
    exact continuous_finsetSum _ fun j _ => (hv j).mul continuous_const
  exact ((continuousOn_const.mul hr).mul continuousOn_const).mul
    (continuous_finsetSum _ fun i _ => (hc i).pow 2).continuousOn


lemma energy_pointwise (hn : 3 ≤ M.dim) (hy : 0 < sphereY M.dim)
    (hx : x ∈ (chart z).source) (L : E M.dim ≃L[ℝ] E M.dim)
    {d : ℝ} (hd : 0 < d) :
    energyFactor L * linearEnergy L (chartDerivative D z g χ u G) (chart z x) / rho D z x ≤
      (1+d) * χ x ^ 2 * leading D z g L x (G x) + penalty D z g L χ d x * u x ^ 2 := by
  have hr := rho_positive D z x hx
  have hl : 0 < energyFactor L := div_pos (mul_pos (a_pos hn) (jac_pos L))
    (mul_pos hy (Real.rpow_pos_of_pos (jac_pos L) _))
  unfold linearEnergy
  simp_rw [derivative_split hx]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => young_sq hd _ _)) hl.le) hr.le).trans_eq ?_
  unfold penalty leading
  rw [div_eq_mul_inv]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  <;> ring

end ErrorBound

theorem sharp_of_positive (hy : Specs.IndexGeometry.GEO12.SharpSobolev.positive) :
    Specs.IndexGeometry.GEO12.SharpSobolev.sharp := by
  intro M hc hn g μ hm ε hε
  have := hc.1
  obtain ⟨D,hD,m,rfl⟩ := hm
  have := finite_volume (g := g) (μ := m.μ) ⟨D,hD,m,rfl⟩
  have hY := hy M.dim hn
  let K := a M.dim / sphereY M.dim
  let A := K + ε / 2
  have hk : 0 < K := div_pos (a_pos hn) hY
  have ha : 0 < A := by unfold A; positivity
  let d := ε / 2 / A
  have hd : 0 < d := by unfold d; positivity
  have he : (1+d) * A = K + ε := by
    rw [add_mul,one_mul,show d * A = ε / 2 from div_mul_cancel₀ _ ha.ne']
    unfold A
    ring
  apply global_of_local hn g m.μ (K + ε)
  intro z
  obtain ⟨L,U,ho,hz,hs,hl⟩ := leading_near hD z (A := A) (lt_add_of_pos_right _ (half_pos hε))
  refine ⟨U,ho,hz,?_⟩
  intro χ hχ ht
  have hs' := ht.trans hs
  obtain ⟨C,hC⟩ := (isClosed_tsupport χ).isCompact.exists_bound_of_continuousOn
    (penalty_cont (D := D) (g := g) hχ hs' L d)
  refine ⟨max C 0,fun u G hu => chart_estimate m hn hY hχ hs' hu L (le_max_right _ _) ?_⟩
  intro x hx
  refine (energy_pointwise hn hY (hs' hx) L hd).trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left (hl x (ht hx) (G x))
      (by positivity : 0 ≤ (1+d) * χ x ^ 2)).trans_eq ?_
    rw [← he]
    ring
  · exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))) (sq_nonneg _)


namespace Stereo
open ContinuousLinearMap
variable {x : E n}

def q (x : E n) := x ⬝ᵥ x
def invPt (x : E n) := (q x)⁻¹ • x
def reflVec (x v : E n) := v - (2 * (x ⬝ᵥ v) / q x) • x

lemma q_pos (hx : x ≠ 0) : 0 < q x :=
  (dot_nonneg x).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

lemma q_inv (x : E n) : q (invPt x) = (q x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx,invPt,q]
  have h := (q_pos hx).ne'
  simp only [invPt,q,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  unfold q at h
  field_simp

@[simp] lemma inv_inv (x : E n) : invPt (invPt x) = x := by
  by_cases hx : x = 0
  · simp [hx,invPt,q]
  rw [invPt,q_inv,_root_.inv_inv,invPt,smul_smul,mul_inv_cancel₀ (q_pos hx).ne',one_smul]

lemma inv_ne (hx : x ≠ 0) : invPt x ≠ 0 := smul_ne_zero (inv_ne_zero (q_pos hx).ne') hx

lemma refl_sq (hx : x ≠ 0) (v : E n) : reflVec x (reflVec x v) = v := by
  have h := (q_pos hx).ne'
  unfold reflVec q
  unfold q at h
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma refl_dot (hx : x ≠ 0) (v : E n) : q (reflVec x v) = q v := by
  have h := (q_pos hx).ne'
  simp only [q,reflVec,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm v x]
  unfold q at h
  field_simp
  ring

lemma smooth_q : ContDiff ℝ ∞ (@q n) := by unfold q dotProduct; fun_prop

lemma smooth_inv (hx : x ≠ 0) : ContDiffAt ℝ ∞ invPt x :=
  (smooth_q.contDiffAt.inv (q_pos hx).ne').smul contDiffAt_id

lemma dq (x v : E n) : fderiv ℝ q x v = 2 * (x ⬝ᵥ v) := by
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin n) _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i x).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) i x)
  rw [show fderiv ℝ q x = _ from hs.fderiv]
  simp only [sum_apply,add_apply,smul_apply,proj_apply,smul_eq_mul,dotProduct,
    Finset.sum_add_distrib]
  ring

lemma dinv (hx : x ≠ 0) (v : E n) :
    fderiv ℝ invPt x v = (q x)⁻¹ • reflVec x v := by
  have h := (q_pos hx).ne'
  have hd := ((hasDerivAt_inv h).comp_hasFDerivAt x
    (smooth_q.differentiable (by simp) x).hasFDerivAt).smul (hasFDerivAt_id (𝕜 := ℝ) x)
  rw [show fderiv ℝ invPt x = _ from hd.fderiv]
  ext i
  simp [reflVec,dq]
  field_simp
  <;> ring

lemma jac_inv (hx : x ≠ 0) :
    |(fderiv ℝ invPt x).det| = (q x)⁻¹ ^ n := by
  let L := (fderiv ℝ invPt x).toLinearMap
  have hh : (q x • L) * (q x • L) = 1 := by
    have he (v) : (q x • L) v = reflVec x v := by
      change q x • fderiv ℝ invPt x v = _
      rw [dinv hx,smul_smul,mul_inv_cancel₀ (q_pos hx).ne',one_smul]
    apply LinearMap.ext
    intro v
    change (q x • L) ((q x • L) v) = v
    rw [he,he,refl_sq hx]
  have h := congrArg LinearMap.det hh
  rw [map_mul,map_one,LinearMap.det_smul,show Module.finrank ℝ (E n) = n by simp [E]] at h
  have he : |q x ^ n * LinearMap.det L| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, sq,h,Real.sqrt_one]
  rw [abs_mul,abs_of_pos (pow_pos (q_pos hx) _)] at he
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_right he


variable [NeZero n]
lemma change (f : E n → ℝ) :
    (Integrable f ↔ Integrable (fun x => (q x)⁻¹ ^ n * f (invPt x))) ∧
    (∫ x, f x) = ∫ x, (q x)⁻¹ ^ n * f (invPt x) := by
  let S := ({0}ᶜ : Set (E n))
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  have hi : Set.InjOn invPt S := (Function.LeftInverse.injective inv_inv).injOn
  have he : invPt '' S = S := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact inv_ne hy,
      fun h => ⟨invPt x,inv_ne h,inv_inv _⟩⟩
  have hd : ∀ x ∈ S, HasFDerivWithinAt invPt (fderiv ℝ invPt x) S x :=
    fun x hx => ((smooth_inv hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd hi f
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hi f
  have hμ : (volume : Measure (E n)).restrict S = volume := restrict_compl_singleton _
  simp only [he,IntegrableOn,hμ,smul_eq_mul] at h e
  have ha : (fun x => |(fderiv ℝ invPt x).det| * f (invPt x)) =ᵐ[volume]
      fun x => (q x)⁻¹ ^ n * f (invPt x) := by
    filter_upwards [Measure.ae_ne volume 0] with x hx
    rw [jac_inv hx]
  exact ⟨h.trans (integrable_congr ha),e.trans (integral_congr_ae ha)⟩

lemma omega_inv (hx : x ≠ 0) : omega (invPt x) = q x * omega x := by
  change 2 / (1 + q (invPt x)) = q x * (2 / (1 + q x))
  rw [q_inv]
  have := q_pos hx
  field_simp
  <;> ring

def mass (u : E n → ℝ) (x : E n) := |u x| ^ p n * omega x ^ n
def energy (u : E n → ℝ) (D : E n → E n) (x : E n) :=
  (a n * q (D x) / omega x ^ 2 + (n : ℝ) * (n - 1 : ℝ) * u x ^ 2) * omega x ^ n
def invGrad (D : E n → E n) (x : E n) :=
  (q x)⁻¹ • reflVec x (D (invPt x))

lemma mass_inv (u : E n → ℝ) (x : E n) (hx : x ≠ 0) :
    (q x)⁻¹ ^ n * mass u (invPt x) = mass (u ∘ invPt) x := by
  have := q_pos hx
  simp only [mass, Function.comp_apply, omega_inv hx,mul_pow,inv_pow]
  field_simp

lemma energy_inv (u : E n → ℝ) (D : E n → E n) (x : E n) (hx : x ≠ 0) :
    (q x)⁻¹ ^ n * energy u D (invPt x) = energy (u ∘ invPt) (invGrad D) x := by
  have := q_pos hx
  have he : q (invGrad D x) = (q x)⁻¹ ^ 2 * q (D (invPt x)) := by
    rw [← refl_dot hx (D (invPt x))]
    simp only [q, invGrad, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]
  simp only [energy,he,Function.comp_apply,omega_inv hx,mul_pow,inv_pow]
  have := omega_pos x
  field_simp

end Stereo

namespace Stereo
open Filter
variable {φ : E n → ℝ} {i : Fin n}

def TestAway (φ : E n → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ 0 ∉ tsupport φ

lemma inv_test (h : TestAway φ) (b : E n → ℝ)
    (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) :
    TestAway (fun x => b x * φ (invPt x)) := by
  let f := fun x => b x * φ (invPt x)
  have hs : ∀ x ∈ tsupport φ, x ≠ (0 : E n) := fun x hx e => h.2.2 (e ▸ hx)
  have hc : IsCompact (invPt '' tsupport φ) :=
    h.2.1.isCompact.image_of_continuousOn fun x hx =>
      (smooth_inv (hs x hx)).continuousAt.continuousWithinAt
  have sub : tsupport f ⊆ invPt '' tsupport φ := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    refine ⟨invPt x,subset_tsupport φ ?_, inv_inv x⟩
    exact fun hz => hx (mul_eq_zero_of_right _ hz)
  have hn : 0 ∉ tsupport f := by
    intro h0
    obtain ⟨y,hy,e⟩ := sub h0
    exact inv_ne (hs y hy) e
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.of_isClosed_subset (isClosed_tsupport f) sub,hn⟩
  intro x
  by_cases hx : x = 0
  · subst x
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)
  exact (hb x hx).mul (h.1.contDiffAt.comp x (smooth_inv hx))

def e (i : Fin n) : E n := Pi.single i 1
def partialAt (i : Fin n) (φ : E n → ℝ) (x : E n) := fderiv ℝ φ x (e i)

lemma test_deriv (h : TestAway φ) (i : Fin n) : TestAway (partialAt i φ) := by
  refine ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const,
    h.2.1.fderiv_apply ℝ _, ?_⟩
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h.2.2] with x hx
  simp [partialAt,fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from hx)]

def adjTest (φ : E n → ℝ) (i j : Fin n) (x : E n) :=
  ((q x)⁻¹ ^ n * (q x * reflVec x (e i) j)) * φ (invPt x)

lemma adj_test (h : TestAway φ) (i j : Fin n) : TestAway (adjTest φ i j) := by
  apply inv_test h
  intro x hx
  have hq := (smooth_q (n := n)).contDiffAt (x := x)
  have hn := (q_pos hx).ne'
  have ht : ContDiff ℝ ∞ (fun y => y ⬝ᵥ e i) := by unfold dotProduct; fun_prop
  simp only [reflVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact ((hq.inv hn).pow _).mul (hq.mul (contDiffAt_const.sub
    (((contDiffAt_const.mul ht.contDiffAt).div hq hn).mul (by fun_prop))))

lemma test_mul_int {f : E n → ℝ} (hf : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K))
    (h : TestAway φ) : Integrable (fun x => f x * φ x) := by
  have hp : MemLp φ 2 volume := h.1.continuous.memLp_of_hasCompactSupport h.2.1
  apply (integrableOn_iff_integrable_of_support_subset
    (s := tsupport φ) (Function.support_subset_iff'.mpr ?_)).mp
  · exact (hf _ h.2.1).integrable_mul (hp.restrict _)
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

lemma inv_refl (hx : x ≠ 0) (v : E n) : reflVec (invPt x) v = reflVec x v := by
  have := q_pos hx
  rw [reflVec,q_inv,invPt,smul_dotProduct,smul_eq_mul,smul_smul,reflVec]
  congr 2
  field_simp

lemma refl_pair (x v w : E n) : reflVec x v ⬝ᵥ w = v ⬝ᵥ reflVec x w := by
  simp only [reflVec,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm v x]
  ring

variable [NeZero n]

def adjDiv (φ : E n → ℝ) (i : Fin n) (x : E n) :=
  ∑ j, partialAt j (adjTest φ i j) x

lemma transfer_test (hw : chartH1 w G) (h : TestAway φ) (i : Fin n) :
    (∫ y, invGrad G y i * φ y) = -(∫ x, w x * adjDiv φ i x) := by
  rw [(change (fun y => invGrad G y i * φ y)).2]
  have he (x : E n) (hx : x ≠ 0) :
      (q x)⁻¹ ^ n * (invGrad G (invPt x) i * φ (invPt x)) =
        ∑ j, G x j * adjTest φ i j x := by
    rw [invGrad,inv_inv,inv_refl hx,q_inv,_root_.inv_inv,Pi.smul_apply,smul_eq_mul,
      show reflVec x (G x) i = G x ⬝ᵥ reflVec x (e i) by
        rw [← refl_pair]; simp [e]]
    simp only [dotProduct,adjTest,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine (integral_congr_ae ((Measure.ae_ne volume 0).mono he)).trans ?_
  unfold adjDiv
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => test_mul_int (hw.2 j).1 (adj_test h i j)),
    integral_finsetSum _ (fun j _ => test_mul_int hw.1 (test_deriv (adj_test h i j) j)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (hw.2 j).2 _ (adj_test h i j).1 (adj_test h i j).2.1


lemma chain_inv {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hx : x ≠ (0 : E n)) (i : Fin n) :
    invGrad (fun x j => partialAt j f x) x i = partialAt i (f ∘ invPt) x := by
  let v := fderiv ℝ f (invPt x)
  have he (w : E n) : (fun j => partialAt j f (invPt x)) ⬝ᵥ w = v w := by
    have hw : ∑ j, w j • e j = w := by ext j; simp [e,Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← hw]
    simp [map_sum, dotProduct, partialAt, v, mul_comm]
  rw [invGrad,Pi.smul_apply,smul_eq_mul]
  have h (a : E n) : reflVec x a i = a ⬝ᵥ reflVec x (e i) := by rw [← refl_pair]; simp [e]
  rw [h,he,partialAt,fderiv_comp _ (hf.differentiable (by simp) _)
    ((smooth_inv hx).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,dinv hx,map_smul]
  rfl

def adjScalar (φ : E n → ℝ) (i : Fin n) (x : E n) :=
  (q x)⁻¹ ^ n * partialAt i φ (invPt x)

lemma piola_test {f : E n → ℝ} (hf : TestAway f) (h : TestAway φ) (i : Fin n) :
    (∫ x, f x * adjDiv φ i x) = ∫ x, f x * adjScalar φ i x := by
  have ht : TestAway (f ∘ invPt) := by
    simpa only [one_mul, Function.comp_def] using
      inv_test hf (fun _ => 1) (fun _ _ => contDiffAt_const)
  have ha := transfer_test (compact_round (smooth_compact hf.1 hf.2.1)).1 h i
  have hb := (smooth_compact ht.1 ht.2.1).2.2 i |>.2 φ h.1 h.2.1
  rw [(change (fun y => (f ∘ invPt) y * fderiv ℝ φ y (Pi.single i 1))).2] at hb
  apply neg_injective
  refine ha.symm.trans ((integral_congr_ae ?_).trans (hb.trans (congrArg Neg.neg
    (integral_congr_ae ?_))))
  · filter_upwards [Measure.ae_ne volume 0] with x hx
    exact congrArg (· * φ x) (chain_inv hf.1 hx i)
  · filter_upwards with x
    simp only [Function.comp_apply,inv_inv,adjScalar,partialAt,e]
    ring

lemma piola (h : TestAway φ) (i : Fin n) :
    adjDiv φ i =ᵐ[volume] adjScalar φ i := by
  have ha : Integrable (adjDiv φ i) := by
    apply integrable_finsetSum
    intro j _
    have hj := test_deriv (adj_test h i j) j
    exact hj.1.continuous.integrable_of_hasCompactSupport hj.2.1
  have hb : Integrable (adjScalar φ i) :=
    (change (partialAt i φ)).1.mp
      ((test_deriv h i).1.continuous.integrable_of_hasCompactSupport (test_deriv h i).2.1)
  have H := (isClosed_singleton (X := E n) (x := 0)).isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((ha.sub hb).locallyIntegrable).locallyIntegrableOn _)
  have H' : ∀ᵐ x ∂volume, x ∈ ({0}ᶜ : Set (E n)) → (adjDiv φ i - adjScalar φ i) x = 0 := by
    apply H
    intro f hf hc hs
    have ht : TestAway f := ⟨hf,hc,fun hz => hs hz rfl⟩
    have hint (a : E n → ℝ) (hi : Integrable a) : Integrable (fun x => f x * a x) := by
      obtain ⟨B,hB⟩ := hc.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
      refine hi.bdd_mul (c := max B 0) hf.continuous.aestronglyMeasurable ?_
      filter_upwards with x
      by_cases hx : x ∈ tsupport f
      · exact (hB x hx).trans (le_max_left _ _)
      simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
    rw [integral_sub (hint _ ha) (hint _ hb),piola_test ht h i,sub_self]
  filter_upwards [H',Measure.ae_ne volume 0] with x hx hn
  exact sub_eq_zero.mp (hx hn)

lemma weak_inv (hw : chartH1 w G) (h : TestAway φ) (i : Fin n) :
    (∫ x, invGrad G x i * φ x) = -(∫ x, w (invPt x) * partialAt i φ x) := by
  rw [transfer_test hw h, (change (fun x => w (invPt x) * partialAt i φ x)).2]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [piola h i] with x hx
  rw [hx,inv_inv,adjScalar]
  ring


lemma compact_mult {f b : E n → ℝ} {K : Set (E n)} (hk : IsCompact K)
    (hf : MemLp f 2 (volume.restrict K)) (hb : ContinuousOn b K) :
    MemLp (fun x => b x * f x) 2 (volume.restrict K) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hb
  apply hf.of_le_mul (c := C)
    ((hb.aestronglyMeasurable hk.measurableSet).mul hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

lemma inv_intOn {f : E n → ℝ} {K : Set (E n)} (hk : IsCompact K) (hn : 0 ∉ K)
    (hf : IntegrableOn f (invPt '' K)) : IntegrableOn (f ∘ invPt) K := by
  have hh (x) (hx : x ∈ K) : x ≠ (0 : E n) := fun e => hn (e ▸ hx)
  have hd : ∀ x ∈ K, HasFDerivWithinAt invPt (fderiv ℝ invPt x) K x :=
    fun x hx => ((smooth_inv (hh x hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hk.measurableSet hd (Function.LeftInverse.injective inv_inv).injOn f).mp hf
  have hc := (smooth_q (n := n)).continuous.pow n
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  have he := hi.bdd_mul (c := C) hc.aestronglyMeasurable
    ((ae_restrict_mem hk.measurableSet).mono hC)
  apply he.congr
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  simp only [Pi.pow_apply,jac_inv (hh x hx),smul_eq_mul,Function.comp_apply,inv_pow]
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ (q_pos (hh x hx)).ne')]

lemma inv_mem {f : E n → ℝ} {K : Set (E n)} (hk : IsCompact K) (hn : 0 ∉ K)
    (hf : ∀ S, IsCompact S → MemLp f 2 (volume.restrict S)) :
    MemLp (f ∘ invPt) 2 (volume.restrict K) := by
  have hc : IsCompact (invPt '' K) := hk.image_of_continuousOn fun x hx =>
    (smooth_inv (show x ≠ 0 from fun e => hn (e ▸ hx))).continuousAt.continuousWithinAt
  haveI : IsFiniteMeasure ((volume : Measure (E n)).restrict (invPt '' K)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  have hi := inv_intOn hk hn ((hf _ hc).integrable (by norm_num))
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    (inv_intOn (f := fun x => f x ^ 2) hk hn (hf _ hc).integrable_sq)

lemma inv_grad_mem (hw : chartH1 w G) (i : Fin n) {K : Set (E n)} (hk : IsCompact K)
    (hn : 0 ∉ K) : MemLp (fun x => invGrad G x i) 2 (volume.restrict K) := by
  have hv (j : Fin n) := inv_mem hk hn (hw.2 j).1
  have hi : ContinuousOn (fun x => (q x)⁻¹) K :=
    smooth_q.continuous.continuousOn.inv₀ (fun _ hx => (q_pos fun e => hn (e ▸ hx)).ne')
  have hs : MemLp (fun x => x ⬝ᵥ G (invPt x)) 2 (volume.restrict K) :=
    memLp_finsetSum _ fun j _ => compact_mult hk (hv j) (continuous_apply j).continuousOn
  have hr := compact_mult hk hs (((continuousOn_const (c := (2 : ℝ))).mul hi).mul
    (continuous_apply i).continuousOn)
  apply compact_mult hk _ hi
  refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp ((hv i).sub hr)
  simp only [Function.comp_apply,Pi.mul_apply,Pi.sub_apply,reflVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma inv_grad_local (hw : chartH1 w G) (i : Fin n) {S : Set (E n)} (hn : 0 ∉ S) :
    LocallyIntegrableOn (fun x => invGrad G x i) S volume := by
  intro x hx
  obtain ⟨K,hK,hs,hk⟩ := local_compact_nhds
    (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0}ᶜ : Set (E n)) from
      fun e => hn ((show x = 0 from e) ▸ hx)))
  haveI : IsFiniteMeasure ((volume : Measure (E n)).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  exact ⟨K,mem_nhdsWithin_of_mem_nhds hK,
    (inv_grad_mem hw i hk (fun h => hs h rfl)).integrable (by norm_num)⟩


variable {v : E n → ℝ} {B : E n → E n} {U : Set (E n)}

lemma inv_agree (hw : chartH1 w G) (hv : CompactH1 v B) (ho : IsOpen U)
    (he : ∀ x ∈ U, x ≠ 0 → v x = w (invPt x)) (i : Fin n) :
    ∀ᵐ x ∂volume, x ∈ U → invGrad G x i = B x i := by
  let S := U \ {0}
  have hn : (0 : E n) ∉ S := fun h => h.2 rfl
  have hS : IsOpen S := ho.sdiff isClosed_singleton
  have ha := inv_grad_local hw i hn
  have hb := ((hv.2.2 i).1.locallyIntegrable (by norm_num)).locallyIntegrableOn S
  have h := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero (ha.sub hb)
  have H : ∀ᵐ x ∂volume, x ∈ S → invGrad G x i - B x i = 0 := by
    apply h
    intro f hf hc hs
    have ht : TestAway f := ⟨hf,hc,fun hh => hn (hs hh)⟩
    have h1 : Integrable (fun x => invGrad G x i * f x) := by
      apply (integrableOn_iff_integrable_of_support_subset
        (s := tsupport f) (Function.support_subset_iff'.mpr ?_)).mp
      · exact (inv_grad_mem hw i hc ht.2.2).integrable_mul
          (((hf.continuous.memLp_of_hasCompactSupport hc : MemLp f 2 volume)).restrict _)
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
    have h2 : Integrable (fun x => B x i * f x) :=
      (hv.2.2 i).1.integrable_mul (hf.continuous.memLp_of_hasCompactSupport hc : MemLp f 2 volume)
    simp only [smul_eq_mul,Pi.sub_apply,mul_comm (f _),sub_mul]
    rw [integral_sub h1 h2,weak_inv hw ht,(hv.2.2 i).2 f hf hc,sub_eq_zero]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport f
    · rw [he x (hs hx).1 (hs hx).2]; rfl
    simp [partialAt,fderiv_of_notMem_tsupport ℝ hx]
  filter_upwards [H,Measure.ae_ne volume 0] with x hx hx0 hu
  exact sub_eq_zero.mp (hx ⟨hu,hx0⟩)

lemma mem_glue {f g : E n → ℝ} (ho : IsOpen U) (hz : 0 ∈ U)
    (hg : MemLp g 2 volume) (he : ∀ᵐ x ∂volume, x ∈ U → f x = g x)
    (ha : ∀ K, IsCompact K → 0 ∉ K → MemLp f 2 (volume.restrict K)) :
    ∀ K, IsCompact K → MemLp f 2 (volume.restrict K) := by
  intro K hk
  have hu : MemLp f 2 (volume.restrict U) :=
    (memLp_congr_ae ((ae_restrict_iff' ho.measurableSet).mpr he)).mpr (hg.restrict _)
  have hd := ha (K \ U) (hk.inter_right ho.isClosed_compl) (fun h => h.2 hz)
  exact (hu.add_measure hd).mono_measure ((Measure.restrict_mono
    (show K ⊆ U ∪ (K \ U) by grind) le_rfl).trans (Measure.restrict_union_le _ _))

lemma small_cutoff (ho : IsOpen U) (hz : 0 ∈ U) :
    ∃ b : E n → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      (∀ᶠ x in 𝓝 0, b x = 1) := by
  obtain ⟨b,hb,hc,hd,_,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hz)
  let c := fun x => Real.smoothTransition (2 * b x)
  have hs : tsupport c ⊆ tsupport b := by
    apply closure_mono
    intro x hx
    exact fun h => hx (by simp [c,show b x = 0 from h])
  refine ⟨c,Real.smoothTransition.contDiff.comp (contDiff_const.mul hd),
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hb,?_⟩
  filter_upwards [hd.continuous.continuousAt.eventually
    (lt_mem_nhds (show (1/2 : ℝ) < b 0 by rw [h1]; norm_num))] with x hx
  exact Real.smoothTransition.one_of_one_le (by change 1 ≤ 2 * b x; linarith)



lemma local_product {f : E n → ℝ} (hf : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) := by
  have hp : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport hc
  apply (integrableOn_iff_integrable_of_support_subset
    (s := tsupport φ) (Function.support_subset_iff'.mpr ?_)).mp
  · exact (hf _ hc).integrable_mul (hp.restrict _)
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

lemma chart_inv (hw : roundH1 w G) : chartH1 (w ∘ invPt) (invGrad G) := by
  obtain ⟨ha,v,B,δ,hδ,hv,he⟩ := hw
  let U := {x : E n | q x < δ}
  have ho : IsOpen U := isOpen_lt smooth_q.continuous continuous_const
  have hz : (0 : E n) ∈ U := by simpa [U,q]
  have he' (x) (hx : x ∈ U) (hn : x ≠ 0) : v x = w (invPt x) :=
    he x (q_pos hn) hx
  have hu := mem_glue (f := w ∘ invPt) ho hz hv.2.1
    ((Measure.ae_ne volume 0).mono fun x hx h => (he' x h hx).symm)
    (fun _ hk hn => inv_mem hk hn ha.1)
  refine ⟨hu,fun i => ?_⟩
  have heB := inv_agree ha hv ho he' i
  have hg := mem_glue ho hz (hv.2.2 i).1 heB (fun _ hk hn => inv_grad_mem ha i hk hn)
  refine ⟨hg,fun φ hφ hc => ?_⟩
  obtain ⟨b,hb,_,hs,hb1⟩ := small_cutoff ho hz
  let ψ := b * φ
  have hd : ContDiff ℝ ∞ ψ := hb.mul hφ
  have hψ : HasCompactSupport ψ := hc.mul_left
  have hsu : tsupport ψ ⊆ U := tsupport_mul_subset_left.trans hs
  have ht : TestAway (φ - ψ) := by
    refine ⟨hφ.sub hd,hc.sub hψ,notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
    filter_upwards [hb1] with x hx
    simp [ψ,hx]
  have near : (∫ x, invGrad G x i * ψ x) = -(∫ x, w (invPt x) * partialAt i ψ x) := by
    refine (integral_congr_ae ?_).trans (((hv.2.2 i).2 ψ hd hψ).trans
      (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [heB] with x hx
      by_cases h : x ∈ tsupport ψ
      · rw [hx (hsu h)]
      simp [image_eq_zero_of_notMem_tsupport h]
    · filter_upwards [Measure.ae_ne volume 0] with x hx
      by_cases h : x ∈ tsupport ψ
      · rw [he' _ (hsu h) hx]; rfl
      simp [partialAt,fderiv_of_notMem_tsupport ℝ h]
  have far := weak_inv ha ht i
  have sub (x) : partialAt i (φ - ψ) x = partialAt i φ x - partialAt i ψ x := by
    simp [partialAt,fderiv_sub (hφ.differentiable (by simp) x) (hd.differentiable (by simp) x)]
  simp only [Pi.sub_apply,sub,mul_sub] at far
  have h1 : Integrable (fun x => w (invPt x) * partialAt i φ x) :=
    local_product hu ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have h2 : Integrable (fun x => w (invPt x) * partialAt i ψ x) :=
    local_product hu ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hψ.fderiv_apply ℝ _)
  rw [integral_sub (local_product hg hφ.continuous hc) (local_product hg hd.continuous hψ),
    integral_sub h1 h2] at far
  change (∫ x, invGrad G x i * φ x) = -(∫ x, w (invPt x) * partialAt i φ x)
  linarith


variable {b : E n → ℝ}

lemma cut_mem {f : E n → ℝ} (hf : ∀ K, IsCompact K → MemLp f 2 (volume.restrict K))
    (hb : Continuous b) (hc : HasCompactSupport b) :
    MemLp (fun x => b x * f x) 2 volume := by
  have hi := (memLp_indicator_iff_restrict hc.isCompact.measurableSet.nullMeasurableSet).mpr
    (compact_mult hc (hf _ hc) hb.continuousOn)
  apply (memLp_congr_ae _).mp hi
  filter_upwards with x
  by_cases hx : x ∈ tsupport b
  · rw [Set.indicator_of_mem hx]
  rw [Set.indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx,zero_mul]

def cutD (b w : E n → ℝ) (G : E n → E n) (x : E n) (i : Fin n) :=
  b x * G x i + partialAt i b x * w x

lemma cut_h1 (hw : chartH1 w G) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    CompactH1 (b * w) (cutD b w G) := by
  have hu := cut_mem hw.1 hb.continuous hc
  refine ⟨hc.mul_right,hu,fun i => ?_⟩
  have hi := cut_mem (hw.2 i).1 hb.continuous hc
  have hj : MemLp (fun x => partialAt i b x * w x) 2 volume :=
    cut_mem hw.1 ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ _)
  refine ⟨hi.add hj,fun φ hφ hφc => ?_⟩
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdp : MemLp (partialAt i φ) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ _)
  have ha := (hw.2 i).2 (b * φ) (hb.mul hφ) hφc.mul_left
  have eq (x) : w x * fderiv ℝ (b * φ) x (Pi.single i 1) =
      b x * w x * partialAt i φ x + partialAt i b x * w x * φ x := by
    rw [fderiv_mul (hb.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,partialAt,e]
    ring
  simp_rw [eq] at ha
  erw [integral_add (hu.integrable_mul hdp) (hj.integrable_mul hp)] at ha
  simp only [cutD,add_mul,Pi.mul_apply] at ha ⊢
  erw [integral_add (hi.integrable_mul hp) (hj.integrable_mul hp)]
  simp only [Pi.mul_apply,← mul_assoc, mul_comm (G _ i) (b _),partialAt,e] at ha ⊢
  linarith

lemma unit_cutoff (n : ℕ) :
    ∃ b : E n → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ ∀ x, q x ≤ 1 → b x = 1 := by
  obtain ⟨b,hb,_,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_ball (x := (0 : E n)) (ε := 2)) (Metric.isClosed_closedBall (x := 0) (ε := 1))
    (Metric.closedBall_subset_ball (by norm_num))
  refine ⟨b,hb,?_,fun x hx => (h1 x).mp ?_⟩
  · rw [HasCompactSupport,tsupport,hs]
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : x i * x i ≤ q x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

open Conformal.RoundChartGluing

lemma mass_nonneg (u : E n → ℝ) (x : E n) : 0 ≤ mass u x :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (omega_pos x).le _)

lemma energy_nonneg (hn : 3 ≤ n) (u : E n → ℝ) (D : E n → E n) (x : E n) :
    0 ≤ energy u D x := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (add_nonneg
    (div_nonneg (mul_nonneg (a_pos hn).le (dot_nonneg _)) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)))
    (pow_nonneg (omega_pos x).le _)

lemma exponent_pos (hn : 3 ≤ n) : 0 < 2 / p n := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  exact div_pos (by norm_num) (div_pos (by positivity) (by linarith))

/-- A single constant works on either of the two closed hemispheres.
The local integrability statements are independent of the global energy bound. -/
lemma hemisphere (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E n → ℝ) D, chartH1 u D →
      IntegrableOn (mass u) (S n) volume ∧ IntegrableOn (energy u D) (S n) volume ∧
      (Integrable (energy u D) volume →
        (∫ x in S n, mass u x) ^ (2 / p n) ≤ C * ∫ x, energy u D x) := by
  obtain ⟨b,hb,hc,h1⟩ := unit_cutoff n
  obtain ⟨K,hK,hcut⟩ := RoundChartCutoff.estimates n hn b hb hc h1
  obtain ⟨B,hB,hsob⟩ := compact_estimate hn
  let r := 2 / p n
  have hr : 0 < r := exponent_pos hn
  refine ⟨((2 : ℝ)^n)^r * B * K, by positivity, ?_⟩
  intro u D hu
  have hw := cut_h1 hu hb hc
  obtain ⟨hi,hle⟩ := hsob _ _ hw
  obtain ⟨hH,hF,hT⟩ := hcut u D hu
  obtain ⟨hm,hlocal⟩ := hF hi
  refine ⟨hm,hH,fun hglobal => ?_⟩
  have hgrad : Integrable (fun x => cutD b u D x ⬝ᵥ cutD b u D x) := by
    unfold dotProduct
    exact integrable_finsetSum _ fun i _ =>
      (hw.2.2 i).1.integrable_mul (hw.2.2 i).1
  have hint : (∫ x, cutD b u D x ⬝ᵥ cutD b u D x) ≤ K * ∫ x, energy u D x := by
    rw [← integral_const_mul]
    exact integral_mono hgrad (hglobal.const_mul K) hT
  have hm0 : 0 ≤ ∫ x in S n, mass u x := integral_nonneg (mass_nonneg u)
  have hi0 : 0 ≤ ∫ x, |b x * u x| ^ p n :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  refine (Real.rpow_le_rpow hm0 hlocal hr.le).trans ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)^n) hi0, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left hint hB))
    (Real.rpow_nonneg (by positivity) _)

/-- Integrate first on the two bounded chart regions. Inversion accounts
for the entire exterior of the first one. -/
lemma sphere_embedding (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E n → ℝ) D, roundH1 u D →
      Integrable (mass u) volume ∧
      (∫ x, mass u x) ^ (2 / p n) ≤ C * ∫ x, energy u D x := by
  obtain ⟨C,hC,h⟩ := hemisphere hn
  let r := 2 / p n
  have hr := exponent_pos hn
  have hcv : ChangeData n := fun f => change f
  refine ⟨(2 : ℝ)^r * C + 1,by positivity,?_⟩
  intro u D hu
  obtain ⟨hm,he,hl⟩ := h u D hu.1
  obtain ⟨hm',he',hl'⟩ := h _ _ (chart_inv hu)
  have hf : Pair (mass u) (mass (u ∘ invPt)) :=
    ⟨mass_nonneg _,mass_nonneg _,hm,hm',mass_inv u⟩
  have hg : Pair (energy u D) (energy (u ∘ invPt) (invGrad D)) :=
    ⟨energy_nonneg hn _ _,energy_nonneg hn _ _,he,he',energy_inv u D⟩
  obtain ⟨hi,hi',_⟩ := glue hn hcv hg
  refine ⟨(glue hn hcv hf).1, (estimate hn hcv hf hg hr hC (hl hi) (hl' hi')).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (integral_nonneg (energy_nonneg hn _ _))

end Stereo

theorem positive : Specs.IndexGeometry.GEO12.SharpSobolev.positive := by
  intro n hn
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C,hC,h⟩ := Stereo.sphere_embedding hn
  exact positive_of_embedding hC h

theorem sharp : Specs.IndexGeometry.GEO12.SharpSobolev.sharp :=
  sharp_of_positive positive

end IndexGeometry.GEO12.SharpSobolev
