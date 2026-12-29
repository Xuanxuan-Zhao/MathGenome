import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerCoreLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerProbeTails
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerCoreLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerProbeTails
/-! Recover the local principal symbol of the normal kernel using a modulated
test function. The two analytic limits in the last theorem are hypotheses. -/

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker.PrincipalDensity
open Conversion
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {F : Family Y X r} {C : Set (Rel l n)} {z : E n × E n}

/-- The two phase constants and the normal stationary factor leave
precisely the excess factor, also when the excess is zero. -/
lemma scale_eq (hl : n ≤ l) (N M : ℕ) :
    scale l n N M = ↑((2 * π : ℝ) ^ (-((l-n : ℕ) : ℝ) / 2)) := by
  have hp : 0 < 2 * π := by positivity
  unfold scale phaseFactor
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Real.rpow_add hp,← Real.rpow_add hp,Nat.cast_sub hl]
  push_cast
  congr 2
  ring

lemma total_sum {A : SplitBase l n} {c : Rel l n} {s : ℂ}
    (hs : Total F A c s) : s = ∑ j, patchSum F A c j := by
  obtain ⟨b,rfl,hb⟩ := hs
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨S,a,hS,ha,he⟩ := hb j
  unfold patchSum
  rw [he, finsum_eq_sum_of_support_subset _ (s := S)
    (by rw [hS]; intro q hq; by_contra hno; exact hq (Set.indicator_of_notMem hno _))]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hm : q ∈ branches F c j := hS ▸ (show q ∈ (S : Set _) from hq)
  rw [Set.indicator_of_mem hm, sheet,(ha q hq).2.limUnder_eq]

/-- Sum every ordered pair of supported sheets in the same frame before
identifying the squared norm of the total symbol. -/
lemma pairSum_eq (hl : n ≤ l) {P : Piece l n} (hp : Piece.Valid F P z C)
    {t} (ht : t ∈ P.U) : pairSum F P z t = ↑(P.value t) := by
  unfold pairSum Piece.value
  simp_rw [scale_eq hl]
  conv_rhs => rw [Complex.ofReal_mul,Complex.ofReal_pow,total_sum (hp.total t ht),← Complex.conj_mul']
  simp only [← Complex.star_def,star_sum,Finset.sum_mul,Finset.mul_sum,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

open FioLimits

private def barTest : TestSpace X →L[ℝ] TestSpace X :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap

private lemma bar_smul (c : ℂ) (u : TestSpace X) :
    barTest (c • u) = star c • barTest u := by
  apply TestFunction.ext
  intro x
  change star (c * u x) = star c * star (u x)
  rw [star_mul,mul_comm]

private def adj (T : FioLimits.Op X Y) : FioLimits.Op X Y where
  toFun u := barTest (T (barTest u))
  map_add' := by intros; simp
  map_smul' := by intros; simp [bar_smul]

private lemma bar_jets {u : TestSpace X} {j : ℕ} {A : ℝ} (h : Jets j A u) :
    Jets j A (barTest u) := by
  intro i hi x
  have e := Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
    (u.contDiff.contDiffAt (x := x)) (i := i) (by simp)
  exact e.trans_le (h i hi x)

private lemma adj_limit {T : FioLimits.Op X Y} {S : ℝ → FioLimits.Op X Y}
    (h : SmoothLimit T S) : SmoothLimit (adj T) (fun ε => adj (S ε)) := by
  constructor
  · obtain ⟨D,hd,hs,hq⟩ := h.support
    have hb (u : TestSpace X) : tsupport (barTest u) ⊆ tsupport u := by
      apply closure_mono
      intro x hx he
      exact hx (show star (u x) = 0 by rw [he,star_zero])
    refine ⟨D,hd,hs,fun u => ⟨(hb _).trans (hq (barTest u)).1,fun ε hε =>
      (hb _).trans ((hq (barTest u)).2 ε hε)⟩⟩
  · intro j
    obtain ⟨k,B,hB,hb⟩ := h.bound j
    exact ⟨k,B,hB,fun u A hA hu ε he hε => bar_jets (hb _ A hA (bar_jets hu) ε he hε)⟩
  · intro u j δ hδ
    filter_upwards [h.limit (barTest u) j δ hδ] with ε he
    have e := bar_jets he
    rw [map_sub] at e
    exact e

private lemma sum_eval (t : Fin r → TestSpace X) (x : E n) :
    (∑ j, t j) x = ∑ j, t j x := by
  let L : TestSpace X →+ ℂ := ⟨⟨fun a => a x, rfl⟩,fun _ _ => rfl⟩
  exact map_sum L _ _

private lemma pair_sum_right (v : TestSpace X) (t : Fin r → TestSpace X) :
    pair v (∑ j, t j) = ∑ j, pair v (t j) := by
  simp_rw [pair,sum_eval,Finset.mul_sum]
  exact integral_finsetSum _ fun j _ =>
    (v.contDiff.continuous.mul (t j).contDiff.continuous).integrable_of_hasCompactSupport
      v.hasCompactSupport.mul_right

private lemma pair_adj {N : ℕ} {P : Patch Y X N} {χ T R S D}
    (h : Realizes P χ T R S D) (v : TestSpace X) (t : TestSpace Y) :
    pair v (adj R t) = star (phaseAction P.K (barTest v) (barTest t)) := by
  rw [← h.transpose]
  change _ = starRingEnd ℂ (∫ x, R (barTest t) x * star (v x))
  rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (show v x * star (R (barTest t) x) = star (R (barTest t) x * star (v x)) by
      rw [star_mul,star_star]))

private lemma cutoff_point {N M : ℕ} {P : Patch Y X N} {Q : Patch Y X M}
    {χ ψ T R S D A B G H} (h : Realizes P χ T R S D) (g : Realizes Q ψ A B G H)
    (u : TestSpace X) (x : E n) :
    Tendsto (fun ε => cutNormal P Q χ ψ ε u x) (𝓝[>] 0) (𝓝 (adj R (A u) x)) := by
  have ht : Tendsto (fun ε => adj (D ε) (G ε u) x) (𝓝[>] (0 : ℝ))
      (𝓝 (adj R (A u) x)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    have diag : Tendsto (fun ε : ℝ => (ε,ε)) (𝓝[>] 0) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) :=
      tendsto_id.prodMk tendsto_id
    filter_upwards [diag.eventually (jointJets (adj_limit h.backward) g.forward u 0
      (δ/2) (by positivity))] with ε he
    have e := he 0 le_rfl x
    rw [norm_iteratedFDeriv_zero] at e
    rw [dist_eq_norm]
    exact e.trans_lt (half_lt_self hd)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change starRingEnd ℂ (D ε (barTest (G ε u)) x) = _
  rw [h.evalT ε hε,← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  change star (star (G ε u y) * cut P χ ε (y,x)) = _
  rw [star_mul,star_star,g.eval ε hε]
  rfl

/-- Cutoff removal at fixed input. The limiting output represents the
given normal kernel, with no uniqueness assumption on the realizing family. -/
theorem normal_probe {K : Kernel X} (hk : Normal F K)
    (χ : ∀ j, E (F.N j) → ℂ) (hc : ∀ j, FrequencyCutoff (χ j))
    (u : TestSpace X) (x : E n) :
    ∃ w : TestSpace X, (∀ v, kernelAction K u v = pair v w) ∧
      Tendsto (fun ε => ∑ i, ∑ j, cutNormal (F.P i) (F.P j) (χ i) (χ j) ε u x)
        (𝓝[>] 0) (𝓝 (w x)) := by
  obtain ⟨L,hL⟩ := hk
  choose T R ht using fun j => limits.1 (F.P j)
  choose S D hs using fun j => ht j (χ j) (hc j)
  have hu : ∑ j, T j u = L u := by
    apply pair_ext
    intro v
    rw [pair_sum_right,(hL u).1]
    exact Finset.sum_congr rfl fun j _ => (hs j).action v u
  refine ⟨∑ i, ∑ j, adj (R i) (T j u),fun v => ?_,?_⟩
  · rw [(hL u).2 (barTest v) v (fun x => (star_star (v x)).symm),pair_sum_right]
    simp_rw [← map_sum,hu,fun i => pair_adj (hs i) v (L u)]
    rw [← star_sum,← (hL (barTest v)).1]
    change _ = starRingEnd ℂ (∫ y, star (L u y) * L (barTest v) y)
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp [mul_comm])
  · simp_rw [sum_eval]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      cutoff_point (hs i) (hs j) u x

/- Polynomial majorants for the local left quantization and for translated
frequencies. All orders below are real and may have either sign. -/
private lemma rho_one (ξ : E n) : 1 ≤ rho ξ := by
  exact Real.le_sqrt_of_sq_le (by simp)

private lemma rho_pos (ξ : E n) : 0 < rho ξ := zero_lt_one.trans_le (rho_one ξ)

private lemma rho_add (ξ η : E n) : rho (ξ + η) ≤ rho ξ * (1 + ‖η‖) := by
  have h : ‖ξ‖ ≤ rho ξ := Real.le_sqrt_of_sq_le (by linarith)
  calc
    rho (ξ + η) ≤ rho ξ + ‖η‖ := by
      apply (Real.sqrt_le_left (add_nonneg (rho_pos ξ).le (norm_nonneg η))).mpr
      have he : rho ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith [sq_le_sq₀ (norm_nonneg (ξ+η)) (by positivity : 0 ≤ ‖ξ‖ + ‖η‖) |>.mpr
        (norm_add_le ξ η),mul_le_mul_of_nonneg_right h (norm_nonneg η)]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (rho_one ξ) (norm_nonneg η)]

private lemma shifted_weight (s : ℝ) (ξ η : E n) :
    rho (ξ + η) ^ s ≤ rho ξ ^ s * (1 + ‖η‖) ^ |s| := by
  have hp := rho_pos ξ
  have hq := rho_pos (ξ+η)
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs,← Real.mul_rpow hp.le (by positivity)]
    exact Real.rpow_le_rpow hq.le (rho_add _ _) hs
  · have e : rho ξ ≤ rho (ξ+η) * (1 + ‖η‖) := by
      simpa using rho_add (ξ+η) (-η)
    have t := Real.rpow_le_rpow hp.le e (neg_nonneg.mpr hs)
    rw [Real.mul_rpow hq.le (by positivity),Real.rpow_neg hp.le,Real.rpow_neg hq.le] at t
    rw [abs_of_nonpos hs]
    have ha := Real.rpow_pos_of_pos hp s
    have hb := Real.rpow_pos_of_pos hq s
    rw [← div_eq_inv_mul,le_div_iff₀ hb,inv_mul_le_iff₀ ha] at t
    exact t

private lemma test_fourier (u : TestSpace X) :
    (∃ g : SchwartzTests n, ⇑g = fourier u) ∧ inverseFourier (fourier u) = ⇑u := by
  have h := FourierScale.schwartz (u.hasCompactSupport.toSchwartzMap u.contDiff)
  exact ⟨h.1,h.2.2.1⟩

private lemma fourier_moment (u : TestSpace X) (s : ℝ) :
    Integrable (fun η : E n => (1 + ‖η‖) ^ |s| * ‖fourier u η‖) := by
  obtain ⟨g,hg⟩ := (test_fourier u).1
  rw [← hg]
  let k := ⌈|s|⌉₊
  have hi := ((g.integrable (μ := volume)).norm.add (g.integrable_pow_mul volume k)).const_mul
    ((2 : ℝ) ^ (k-1))
  refine hi.mono' (by fun_prop) (Eventually.of_forall fun η => ?_)
  have e : (1 + ‖η‖) ^ |s| ≤ 2^(k-1) * (1 + ‖η‖^k) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil |s|))
    rw [Real.rpow_natCast]
    simpa using add_pow_le (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg η) k
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right e (norm_nonneg (g η))).trans (by
    simp only [Pi.add_apply]; exact le_of_eq (by ring))

variable {V : Opens (E n)} {μ : ℝ} {a : Sym n}

private lemma symbol_bound (ha : IsSymbol V μ a) {D : Set (E n)} (hd : IsCompact D)
    (hs : D ⊆ V) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ D, ∀ ξ, ‖a (x,ξ)‖ ≤ B * rho ξ ^ μ := by
  have hz : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  simpa [AN19.mixed,hz,partials] using ha.2.2 D hs hd 0 0

private lemma majorant (ha : IsSymbol V μ a) {D : Set (E n)} (hd : IsCompact D)
    (hs : D ⊆ V) (u : TestSpace V) :
    ∃ b : E n → ℝ, Integrable b ∧
      ∀ x ∈ D, ∀ η, ‖wave η x * (a (x,η) * fourier u η)‖ ≤ b η := by
  obtain ⟨B,hB,h⟩ := symbol_bound ha hd hs
  refine ⟨_,(fourier_moment u μ).const_mul B,fun x hx η => ?_⟩
  have hw : ‖wave η x‖ = 1 := by simp [wave,Complex.norm_exp]
  have he : rho η ^ μ ≤ (1 + ‖η‖) ^ |μ| := by
    simpa [show rho (0 : E n) = 1 by simp [rho]] using shifted_weight μ 0 η
  rw [norm_mul,hw,one_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((h x hx η).trans
    (mul_le_mul_of_nonneg_left he hB)) (norm_nonneg _)

private lemma wave_smooth : ContDiff ℝ ∞ (fun p : E n × E n => wave p.2 p.1) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_fst.inner ℝ contDiff_snd))).cexp

private lemma op_cont (ha : IsSymbol V μ a) (u : TestSpace V) :
    ContinuousOn (AN19.Op a u) V := by
  obtain ⟨g,hg⟩ := (test_fourier u).1
  have hc : Continuous (fourier u) := hg ▸ g.continuous
  let f := fun x η => wave η x * (a (x,η) * fourier u η)
  have hf : ContinuousOn (Function.uncurry f) ((V : Set _) ×ˢ Set.univ) :=
    wave_smooth.continuous.continuousOn.mul
      (ha.2.1.continuousOn.mul (hc.comp continuous_snd).continuousOn)
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds hx)
  obtain ⟨b,hb,he⟩ := majorant ha (isCompact_closedBall x r) hs u
  refine ContinuousAt.continuousWithinAt (continuousAt_const.mul
    (continuousAt_of_dominated (F := f) ?_ ?_ hb ?_))
  · filter_upwards [V.isOpen.mem_nhds hx] with t ht
    exact (continuousOn_univ.mp (hf.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,trivial⟩))).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x hr] with t ht
    exact Eventually.of_forall (he _ ht)
  · exact Eventually.of_forall fun η => (hf.continuousAt
      ((V.isOpen.prod isOpen_univ).mem_nhds (show (x,η) ∈ (V : Set _) ×ˢ Set.univ
        from ⟨hx,trivial⟩))).comp (f := fun t => (t,η)) (continuousAt_id.prodMk continuousAt_const)

/- Recover the actual action of a local left symbol from the defining
cutoff convergence of its kernel. All functions are extended by zero
only through compactly supported tests. -/
open private smoothIntegral from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_01
open private existsCut weightRatio from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

private lemma integrable_test_mul {f : E n → ℂ} (hf : ContinuousOn f V) (v : TestSpace V) :
    Integrable (fun x => v x * f x) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport v)
    (fun x h => subset_tsupport _ (left_ne_zero_of_mul h))).mp
  exact (v.contDiff.continuous.continuousOn.mul (hf.mono v.tsupport_subset)
    ).integrableOn_compact v.hasCompactSupport

private def act (k : E n × E n → ℂ) (u : TestSpace V) (x : E n) :=
  ∫ y, k (x,y) * u y

private lemma act_pair {k : E n × E n → ℂ}
    (hk : ContinuousOn k (kernelDomain V)) (u v : TestSpace V) :
    kernelPairing k (kernelTensor v u) = ∫ x, v x * act k u x := by
  let w := kernelTensor v u
  have hi : Integrable (fun z => k z * w z) (volume.prod volume) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport w)
      (fun z h => subset_tsupport _ (right_ne_zero_of_mul h))).mp
    exact ((hk.mono w.tsupport_subset).mul w.contDiff.continuous.continuousOn
      ).integrableOn_compact w.hasCompactSupport
  change (∫ z, k z * w z ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [act,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)

private lemma act_cont {k : E n × E n → ℂ} (hk : ContDiffOn ℝ ∞ k (kernelDomain V))
    (u : TestSpace V) : ContinuousOn (act k u) V := by
  let H := fun z : E n × E n => k z * u z.2
  have hh : ContDiffOn ℝ ∞ H ((V : Set _) ×ˢ Set.univ) := by
    intro z hz
    by_cases h : z.2 ∈ V
    · exact ((hk.contDiffAt ((kernelDomain V).isOpen.mem_nhds
        (show z ∈ kernelDomain V from ⟨hz.1,h⟩))).mul
        (u.contDiff.comp contDiff_snd).contDiffAt).contDiffWithinAt
    have hn : z.2 ∉ tsupport u := fun h' => h (u.tsupport_subset h')
    refine ContDiffAt.contDiffWithinAt (contDiffAt_const (c := (0 : ℂ))
      |>.congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_snd.tendsto z).eventually
      ((isClosed_tsupport u).isOpen_compl.mem_nhds hn)] with p hp
    simp [H,image_eq_zero_of_notMem_tsupport (show p.2 ∉ tsupport u from hp)]
  have he : act k u = fun x => ∫ y in tsupport u, H (x,y) := by
    funext x
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]).symm
  rw [he]
  exact (smoothIntegral V.isOpen u.hasCompactSupport.isCompact u.hasCompactSupport.isCompact
    id measurable_id (fun _ h => h) 0 H hh).continuousOn

private def leftCut (a : Sym n) (b : E n → ℂ) (q : E n × E n) :=
  inverseFourier (fun η => a (q.1,η) * b η) (q.1 - q.2)

private lemma leftCut_smooth (ha : IsSymbol V μ a) {b : E n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    ContDiffOn ℝ ∞ (leftCut a b) (kernelDomain V) := by
  let H := fun z : (E n × E n) × E n =>
    wave z.2 (z.1.1 - z.1.2) * (a (z.1.1,z.2) * b z.2)
  have hh : ContDiffOn ℝ ∞ H ((kernelDomain V : Set _) ×ˢ Set.univ) := by
    have hw := wave_smooth (n := n) |>.comp
      (((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
    exact hw.contDiffOn.mul ((ha.2.1.comp
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun _ h => ⟨h.1.1,trivial⟩)).mul (hb.comp contDiff_snd).contDiffOn)
  have he : leftCut a b = fun q => ((2 * (π : ℂ)) ^ n)⁻¹ *
      ∫ η in tsupport b, H (q,η) := by
    funext q
    change ((2 * (π : ℂ)) ^ n)⁻¹ * (∫ η, H (q,η)) = _
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη => by
      simp [H,image_eq_zero_of_notMem_tsupport hη]).symm
  rw [he]
  exact contDiffOn_const.mul (contDiffOn_infty.mpr fun j =>
    smoothIntegral (kernelDomain V).isOpen hc.isCompact hc.isCompact id measurable_id
      (fun _ h => h) j H hh)

private lemma leftCut_act (ha : IsSymbol V μ a) {b : E n → ℂ}
    (hb : Continuous b) (hc : HasCompactSupport b) (u : TestSpace V) {x} (hx : x ∈ V) :
    act (leftCut a b) u x = ((2 * (π : ℂ)) ^ n)⁻¹ *
      ∫ η, wave η x * (a (x,η) * fourier u η) * b η := by
  let f := fun y η => wave η (x-y) * (a (x,η) * b η) * u y
  have hax : Continuous (fun η => a (x,η)) :=
    continuousOn_univ.mp (ha.2.1.continuousOn.comp (continuous_const.prodMk
      continuous_id).continuousOn (fun _ _ => ⟨hx,trivial⟩))
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport u ×ˢ tsupport b) ?_).mp
    · have h : Continuous (Function.uncurry f) := by
        exact ((wave_smooth.continuous.comp
          ((continuous_const.sub continuous_fst).prodMk continuous_snd)).mul
          ((hax.comp continuous_snd).mul (hb.comp continuous_snd))).mul
            (u.contDiff.continuous.comp continuous_fst)
      exact h.continuousOn.integrableOn_compact (u.hasCompactSupport.prod hc)
    · intro p hp
      change wave p.2 (x-p.1) * (a (x,p.2) * b p.2) * u p.1 ≠ 0 at hp
      exact ⟨subset_tsupport _ (right_ne_zero_of_mul hp),subset_tsupport _
        (right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hp)))⟩
  calc
    act (leftCut a b) u x = ((2 * (π : ℂ)) ^ n)⁻¹ * ∫ y, ∫ η, f y η := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold leftCut inverseFourier euclideanVolume
      rw [mul_assoc,← integral_mul_const]
      rfl
    _ = _ := by
      rw [integral_integral_swap hi]
      congr 1
      apply integral_congr_ae
      filter_upwards with η
      rw [fourier,euclideanVolume,← integral_const_mul,← integral_const_mul,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [f,wave,dot]
      rw [inner_sub_left,Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,neg_mul]
      ring

/-- A kernel given by left amplitudes acts by the absolutely convergent
Fourier integral on tests. Use dominated convergence in frequency first,
then on the compact support of the output test. -/
private lemma left_action (ha : IsSymbol V μ a) {A : Kernel V}
    (hA : IsAmplitudeKernel (fun z => a (z.1,z.2.2)) A) (u v : TestSpace V) :
    kernelAction A u v = ∫ x, v x * AN19.Op a u x := by
  obtain ⟨χ,hχ⟩ := existsCut n
  let b := fun (ε : ℝ) η => χ (ε • η)
  have hb (ε : ℝ) : ContDiff ℝ ∞ (b ε) := hχ.1.comp
    (show ContDiff ℝ ∞ (fun η : E n => ε • η) by fun_prop)
  have hc {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (b ε) :=
    hχ.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 ε hε.ne'))
  let L := fun ε => leftCut a (b ε)
  have hs {ε : ℝ} (hε : 0 < ε) : ContDiffOn ℝ ∞ (L ε) (kernelDomain V) :=
    leftCut_smooth ha (hb ε) (hc hε)
  have ht : Tendsto (fun ε => ∫ x, v x * act (L ε) u x)
      (𝓝[>] (0 : ℝ)) (𝓝 (kernelAction A u v)) := by
    apply (hA χ hχ (kernelTensor v u)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact act_pair (hs hε).continuousOn u v
  obtain ⟨M,hM⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  obtain ⟨d,hd,hbound⟩ := majorant ha v.hasCompactSupport.isCompact v.tsupport_subset u
  let g := fun x η => wave η x * (a (x,η) * fourier u η)
  have bound {x} (hx : x ∈ tsupport v) (ε : ℝ) (η : E n) :
      ‖g x η * b ε η‖ ≤ d η * M := by
    rw [norm_mul]
    exact mul_le_mul (hbound x hx η) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hbound x hx η))
  let c := ((2 * (π : ℂ)) ^ n)⁻¹
  apply tendsto_nhds_unique ht
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖v x‖ * (‖c‖ * ∫ η, d η * M)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integrable_test_mul (act_cont (hs hε) u) v).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards with x
    by_cases hx : x ∈ tsupport v
    · rw [norm_mul,leftCut_act ha (hb ε).continuous (hc hε) u (v.tsupport_subset hx),norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_integral_le_of_norm_le (hd.mul_const M) (Eventually.of_forall (bound hx ε)))
        (norm_nonneg _)) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport
      ).norm.mul_const _
  · filter_upwards with x
    by_cases hx : x ∈ tsupport v
    · have hx' := v.tsupport_subset hx
      obtain ⟨G,hG⟩ := (test_fourier u).1
      have hax : Continuous (fun η => a (x,η)) :=
        continuousOn_univ.mp (ha.2.1.continuousOn.comp (continuous_const.prodMk
          continuous_id).continuousOn (fun _ _ => ⟨hx',trivial⟩))
      have hg : Continuous (g x) :=
        (wave_smooth.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hax.mul (show Continuous (fourier u) from hG ▸ G.continuous))
      have hfreq : Tendsto (fun ε => ∫ η, g x η * b ε η) (𝓝[>] (0 : ℝ)) (𝓝 (∫ η, g x η)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun η => d η * M)
          (Eventually.of_forall fun ε => (hg.mul (hb ε).continuous).aestronglyMeasurable)
          (Eventually.of_forall fun ε => Eventually.of_forall (bound hx ε)) (hd.mul_const M) ?_
        filter_upwards with η
        have he : Tendsto (fun ε : ℝ => ε • η) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
            ((show Continuous (fun ε : ℝ => ε • η) by fun_prop).tendsto 0))
        apply tendsto_const_nhds.congr'
        filter_upwards [he.eventually hχ.2.2] with ε hε
        simp [b,hε]
      apply tendsto_const_nhds.mul
      apply (tendsto_const_nhds.mul hfreq).congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (leftCut_act ha (hb ε).continuous (hc hε) u hx').symm
    · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma eq_of_pairings {f g : E n → ℂ} (hf : ContinuousOn f V)
    (hg : ContinuousOn g V)
    (h : ∀ v : TestSpace V, (∫ x, v x * f x) = ∫ x, v x * g x) :
    Set.EqOn f g V := by
  have he : ∀ᵐ x ∂volume, x ∈ V → f x - g x = 0 := by
    apply V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub hg).locallyIntegrableOn V.isOpen.measurableSet)
    intro b hb hc hs
    have ht : tsupport (Complex.ofRealCLM ∘ b) ⊆ tsupport b := by
      apply closure_mono
      intro x hx
      exact fun hz => hx (by simp [hz])
    let v : TestSpace V := ⟨_,Complex.ofRealCLM.contDiff.comp hb,
      hc.comp_left (map_zero Complex.ofRealCLM),ht.trans hs⟩
    have e := sub_eq_zero.mpr (h v)
    rw [← integral_sub (integrable_test_mul hf v) (integrable_test_mul hg v)] at e
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) e
    rw [← mul_sub]
    exact Complex.real_smul
  apply Measure.eqOn_of_ae_eq (μ := volume) _ hf hg
  · rw [V.isOpen.interior_eq]
    exact subset_closure
  · apply (ae_restrict_iff' V.isOpen.measurableSet).mpr
    exact he.mono fun x hx hV => sub_eq_zero.mp (hx hV)

private def extend (i : V ≤ X) (u : TestSpace V) : TestSpace X :=
  ⟨u,u.contDiff,u.hasCompactSupport,u.tsupport_subset.trans i⟩

private lemma local_action {K : Kernel X} (hl : HasLocalLeftSymbol V μ K a) :
    ∃ (i : V ≤ X) (k : E n × E n → ℂ), ContDiffOn ℝ ∞ k (kernelDomain V) ∧
      ∀ (u : TestSpace V) (w : TestSpace X),
        (∀ v, kernelAction K (extend i u) v = pair v w) →
        ∀ x ∈ V, w x = AN19.Op a u x + act k u x := by
  obtain ⟨L,⟨i,hL⟩,ha,A,hA,k,hk,he⟩ := hl
  refine ⟨i,k,hk,fun u w hw x hx => ?_⟩
  have h1 := op_cont ha u
  have h2 := act_cont hk u
  refine eq_of_pairings w.contDiff.continuous.continuousOn (h1.add h2) ?_ hx
  intro v
  have e : (∫ t, v t * w t) = L (kernelTensor v u) :=
    (hw (extend i v)).symm.trans (hL (kernelTensor v u))
  have es := he (kernelTensor v u)
  change L (kernelTensor v u) - A (kernelTensor v u) = _ at es
  rw [act_pair hk.continuousOn] at es
  simp only [Pi.add_apply,mul_add]
  rw [e,integral_add (integrable_test_mul h1 v) (integrable_test_mul h2 v),
    ← left_action ha hA,← es]
  unfold kernelAction
  abel

/- Rescaling the local Fourier integral. -/

private lemma modulate_apply (u : TestSpace V) (ξ x : E n) :
    modulate u ξ x = wave ξ x * u x := rfl

private lemma wave_cancel (x ξ η : E n) :
    star (wave ξ x) * wave (ξ+η) x = wave η x := by
  unfold wave dot
  rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    ← Complex.exp_add,inner_add_right,Complex.ofReal_add]
  congr 1
  ring

private lemma fourier_shift (u : TestSpace V) (ξ η : E n) :
    fourier (modulate u ξ) (ξ+η) = fourier u η := by
  unfold fourier
  apply integral_congr_ae
  filter_upwards with x
  rw [modulate_apply,← mul_assoc]
  unfold wave dot
  rw [← Complex.exp_add,inner_add_right,Complex.ofReal_add]
  congr 2
  ring

private lemma demodulate (u : TestSpace V) (x ξ : E n) (c : ℝ) :
    c • (star (wave ξ x) * AN19.Op a (modulate u ξ) x) = ((2 * (π : ℂ)) ^ n)⁻¹ *
      ∫ η, wave η x * ((c • a (x,ξ+η)) * fourier u η) := by
  unfold AN19.Op inverseFourier euclideanVolume
  rw [mul_left_comm,← mul_smul_comm,← integral_const_mul,← integral_smul]
  congr 1
  rw [← integral_add_left_eq_self _ ξ]
  apply integral_congr_ae
  filter_upwards with η
  change c • (star (wave ξ x) * (wave (ξ+η) x *
    (a (x,ξ+η) * fourier (modulate u ξ) (ξ+η)))) = _
  rw [← mul_assoc,wave_cancel,fourier_shift,smul_mul_assoc,mul_smul_comm]

private lemma translated_bound (ha : IsSymbol V μ a) {x ξ : E n} (hx : x ∈ V)
    (hξ : ξ ≠ 0) :
    ∃ D : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ η,
      ‖(R ^ (-μ) : ℝ) • a (x,R • ξ + η)‖ ≤ D * (1 + ‖η‖) ^ |μ| := by
  obtain ⟨B,hB,h⟩ := symbol_bound ha isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨C,hC⟩ := weightRatio (isCompact_singleton (x := ((0 : E 0),ξ)))
    (by rintro _ rfl; exact hξ) μ
  refine ⟨B*C,fun R hR η => ?_⟩
  have hp := zero_lt_one.trans_le hR
  have e : (rho (R • ξ) / R) ^ μ ≤ C := hC R hR (_,ξ) rfl
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  apply (mul_le_mul_of_nonneg_left (h x rfl _) (Real.rpow_nonneg hp.le _)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (shifted_weight μ (R • ξ) η)
    hB) (Real.rpow_nonneg hp.le (-μ))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hB)
    (Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖η‖) |μ|))
  rw [Real.div_rpow (rho_pos _).le hp.le,Real.rpow_neg hp.le]
  exact le_of_eq (by ring)

private lemma ray_norm {ξ : E n} (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => ‖R • ξ‖) atTop atTop := by
  apply (tendsto_id.atTop_mul_const (norm_pos_iff.mpr hξ)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [norm_smul,Real.norm_of_nonneg hR]
  rfl

/-- Write the translated frequency as R times ξ + η/R. The first
classical remainder contributes a bound of order 1/R for fixed η. -/
private lemma translated_limit {χ b} (ha : ClassicalExpansion V μ a χ b)
    {x ξ : E n} (hx : x ∈ V) (hξ : ξ ≠ 0) (η : E n) :
    Tendsto (fun R : ℝ => (R ^ (-μ) : ℝ) • a (x,R • ξ + η))
      atTop (𝓝 (b 0 (x,ξ))) := by
  obtain ⟨_,hχ,hb,hrem⟩ := ha
  have hom : HomogeneousOn V μ (b 0) := by simpa using (hb 0).1
  let q := fun R : ℝ => ξ + R⁻¹ • η
  have hq : Tendsto q atTop (𝓝 ξ) := by
    simpa [q] using (tendsto_const_nhds (x := ξ) (f := (atTop : Filter ℝ))).add
      (tendsto_inv_atTop_zero.smul (tendsto_const_nhds (x := η)))
  have hbq : Tendsto (fun R => b 0 (x,q R)) atTop (𝓝 (b 0 (x,ξ))) := by
    have hc := (hb 0).2.continuousOn.continuousAt
      ((V.isOpen.prod isOpen_ne).mem_nhds (show (x,ξ) ∈ (V : Set _) ×ˢ {p | p ≠ 0} from
        ⟨hx,hξ⟩))
    exact hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds hq)
  have hr : IsSymbol V (μ-1) (remainderSym a χ b 1) := by
    simpa using hrem 1 (by decide)
  obtain ⟨D,hD⟩ := translated_bound hr hx hξ
  obtain ⟨M,hM⟩ := hχ.2.2
  have he : Tendsto (fun R : ℝ => (R ^ (-μ) : ℝ) • a (x,R • ξ + η) - b 0 (x,q R))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop (a := D * (1+‖η‖) ^ |μ-1|) tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hq.eventually_ne hξ,
      (ray_norm hξ).eventually_gt_atTop (M + ‖η‖)] with R hR hn hm
    have pos := zero_lt_one.trans_le hR
    have hcut : χ (R • ξ + η) = 1 :=
      hM _ (by linarith [norm_sub_norm_le (R • ξ) (-η),norm_neg η,
        show ‖R • ξ - -η‖ = ‖R • ξ + η‖ by simp])
    have hscale : R • q R = R • ξ + η := by
      rw [show q R = ξ + R⁻¹ • η from rfl,smul_add,smul_inv_smul₀ pos.ne']
    have heq : (R ^ (-μ) : ℝ) • remainderSym a χ b 1 (x,R • ξ + η) =
        (R ^ (-μ) : ℝ) • a (x,R • ξ + η) - b 0 (x,q R) := by
      have hh := hom x hx (q R) hn R pos
      rw [hscale] at hh
      simp only [remainderSym,Finset.sum_range_one,hcut,one_mul,hh,smul_sub,smul_smul,
        ← Real.rpow_add pos,neg_add_cancel,Real.rpow_zero,one_smul]
    change ‖(R ^ (-μ) : ℝ) • a (x,R • ξ + η) - b 0 (x,q R)‖ ≤
      D * (1+‖η‖) ^ |μ-1| / R
    rw [← heq]
    apply le_trans _ (div_le_div_of_nonneg_right (hD R hR η) pos.le)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg pos.le _),
      show -μ = -(μ - 1) - 1 by ring,Real.rpow_sub_one pos.ne']
    exact le_of_eq (by ring)
  simpa only [sub_add_cancel,zero_add] using he.add hbq

/-- The localized plane wave detects the leading homogeneous coefficient at
any nonzero frequency. No uniform convergence in the translation is needed. -/
private lemma op_limit {χ b} (ha : ClassicalExpansion V μ a χ b)
    (u : TestSpace V) {x ξ : E n} (hx : x ∈ V) (hξ : ξ ≠ 0) (hu : u x = 1) :
    Tendsto (fun R : ℝ => (R ^ (-μ) : ℝ) •
      (star (wave (R • ξ) x) * AN19.Op a (modulate u (R • ξ)) x))
      atTop (𝓝 (b 0 (x,ξ))) := by
  let f := fun (R : ℝ) η =>
    wave η x * (((R ^ (-μ) : ℝ) • a (x,R • ξ + η)) * fourier u η)
  let g := fun η => wave η x * (b 0 (x,ξ) * fourier u η)
  obtain ⟨D,hD⟩ := translated_bound ha.1 hx hξ
  have hconv : Tendsto (fun R => ∫ η, f R η) atTop (𝓝 (∫ η, g η)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      ?_ ?_ ((fourier_moment u μ).const_mul D) ?_
    · obtain ⟨G,hG⟩ := (test_fourier u).1
      have hf : Continuous (fourier u) := hG ▸ G.continuous
      filter_upwards with R
      have hax : Continuous (fun η => a (x,R • ξ + η)) :=
        continuousOn_univ.mp (ha.1.2.1.continuousOn.comp (continuous_const.prodMk
          (continuous_const.add continuous_id)).continuousOn (fun _ _ => ⟨hx,trivial⟩))
      have h : Continuous (f R) :=
        (wave_smooth.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (((continuous_const (y := (R ^ (-μ) : ℝ))).smul hax).mul hf)
      exact h.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      filter_upwards with η
      have hw : ‖wave η x‖ = 1 := by simp [wave,Complex.norm_exp]
      unfold f
      rw [norm_mul,hw,one_mul,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hD R hR η) (norm_nonneg _)
    · exact Eventually.of_forall fun η =>
        ((translated_limit ha hx hξ η).mul_const (fourier u η)).const_mul (wave η x)
  let c := ((2 * (π : ℂ)) ^ n)⁻¹
  have htop : c * (∫ η, g η) = b 0 (x,ξ) := by
    calc
      _ = b 0 (x,ξ) * inverseFourier (fourier u) x := by
        unfold inverseFourier euclideanVolume
        rw [mul_left_comm (b 0 (x,ξ)),← integral_const_mul (b 0 (x,ξ))]
        apply congrArg (c * ·)
        exact integral_congr_ae (Eventually.of_forall fun η => mul_left_comm _ _ _)
      _ = _ := by rw [(test_fourier u).2,hu,mul_one]
  have h := hconv.const_mul c
  rw [htop] at h
  exact h.congr' (Eventually.of_forall fun R => (demodulate u x (R • ξ) _).symm)

private lemma smooth_limit {k : E n × E n → ℂ} (hk : ContDiffOn ℝ ∞ k (kernelDomain V))
    (μ : ℝ) (u : TestSpace V) {x ξ : E n} (hx : x ∈ V) (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => (R ^ (-μ) : ℝ) •
      (star (wave (R • ξ) x) * act k (modulate u (R • ξ)) x)) atTop (𝓝 0) := by
  let w : TestSpace V := P102.U4.coefficientTestProduct ⟨fun y => k (x,y),
    hk.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => ⟨hx,hy⟩)⟩ u
  have hw (ζ : E n) : act k (modulate u ζ) x = fourier w (-ζ) := by
    apply integral_congr_ae
    filter_upwards with y
    change k (x,y) * (wave ζ y * u y) =
      Complex.exp (-Complex.I * (dot y (-ζ) : ℂ)) * (k (x,y) * u y)
    unfold wave dot
    rw [inner_neg_right,Complex.ofReal_neg,neg_mul_neg,mul_left_comm]
  obtain ⟨g,hg⟩ := (test_fourier w).1
  have ht : Tendsto (fun R : ℝ => -(R • ξ)) atTop (cocompact (E n)) := by
    rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    simpa using ray_norm hξ
  obtain ⟨C,hC⟩ := (g.isBigO_cocompact_rpow (μ-1)).bound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (a := C * ‖ξ‖ ^ (μ-1)) tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ),ht.eventually hC] with R hR he
  change ‖g (-(R • ξ))‖ ≤ C * ‖‖-(R • ξ)‖ ^ (μ-1)‖ at he
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_neg,
    norm_smul,Real.norm_of_nonneg hR.le,Real.mul_rpow hR.le (norm_nonneg _)] at he
  have hwave : ‖wave (R • ξ) x‖ = 1 := by simp [wave,Complex.norm_exp]
  change ‖(R ^ (-μ) : ℝ) • (star (wave (R • ξ) x) * act k (modulate u (R • ξ)) x)‖ ≤
    C * ‖ξ‖ ^ (μ-1) / R
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),norm_mul,norm_star,
    hwave,one_mul,hw,← hg]
  apply (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hR.le (-μ))).trans
  rw [Real.rpow_sub_one hR.ne',Real.rpow_neg hR.le]
  have hpow := (Real.rpow_pos_of_pos hR μ).ne'
  exact le_of_eq (by field_simp)

private lemma bump {x : E n} (hx : x ∈ V) {W : Set (E n)} (hw : W ∈ 𝓝 x) :
    ∃ u : TestSpace V, (∀ᶠ y in 𝓝 x, u y = 1) ∧ tsupport u ⊆ W := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (V.isOpen.mem_nhds hx) hw)
  let c : ContDiffBump x := ⟨r / 2,r,half_pos hr,half_lt_self hr⟩
  have hc : tsupport (Complex.ofRealCLM ∘ c) ⊆ (V : Set _) ∩ W := by
    refine Set.Subset.trans (b := tsupport c) ?_ (by rw [c.tsupport_eq]; exact hs)
    apply closure_mono
    intro y hy
    exact fun hz => hy (by simp [hz])
  refine ⟨⟨_,Complex.ofRealCLM.contDiff.comp c.contDiff,
    c.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM),hc.trans Set.inter_subset_left⟩,
    ?_,hc.trans Set.inter_subset_right⟩
  filter_upwards [c.eventuallyEq_one] with y hy
  change (c y : ℂ) = 1
  rw [show c y = 1 from hy,Complex.ofReal_one]

/-- The epsilon threshold may depend on R. Use the interior of a limit
neighborhood to pass from the two successive limits to the curried filter. -/
private lemma successive {f : ℝ × ℝ → ℂ} {g : ℝ → ℂ} {b : ℂ}
    (h : ∀ R, Tendsto (fun ε => f (R,ε)) (𝓝[>] 0) (𝓝 (g R)))
    (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto f (atTop.curry (𝓝[>] 0)) (𝓝 b) := by
  intro s hs
  apply mem_curry_iff.mpr
  filter_upwards [hg.eventually_mem (interior_mem_nhds.mpr hs)] with R hr
  exact (h R).eventually_mem (mem_interior_iff_mem_nhds.mp hr)

private lemma response_limit {K : Kernel X} (hn : Normal F K) (hl : HasLocalLeftSymbol V μ K a)
    {σ b} (ha : ClassicalExpansion V μ a σ b) {x ξ : E n} (hx : x ∈ V) (hξ : ξ ≠ 0)
    (i : V ≤ X) (u : TestSpace V) (hu : u x = 1)
    (χ : ∀ j, E (F.N j) → ℂ) (hχ : ∀ j, FrequencyCutoff (χ j)) :
    Tendsto (cutResponse F χ μ x ξ (extend i u))
      (atTop.curry (𝓝[>] 0)) (𝓝 (b 0 (x,ξ))) := by
  obtain ⟨_,k,hk,hact⟩ := local_action hl
  apply successive (g := fun R => (R ^ (-μ) : ℝ) • (star (wave (R • ξ) x) *
    (AN19.Op a (modulate u (R • ξ)) x + act k (modulate u (R • ξ)) x)))
  · intro R
    obtain ⟨w,hw,ht⟩ := normal_probe hn χ hχ (extend i (modulate u (R • ξ))) x
    rw [hact _ w hw x hx] at ht
    exact (ht.const_mul (star (wave (R • ξ) x))).const_smul (R ^ (-μ) : ℝ)
  · simpa only [mul_add,smul_add,add_zero] using
      (op_limit ha u hx hξ hu).add (smooth_limit hk μ u hx hξ)

/-- Compare the two limits of the same normalized response at a test
supported in both the left symbol chart and the localization neighborhood. -/
theorem principal_of_cutResponse {K : Kernel X} (hn : Normal F K)
    (hK : IsClassicalPsi μ K) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    {d : ℕ} (P : Fin d → Piece l n) (hp : ∀ k, Piece.Valid F (P k) z C)
    (h : ∃ W ∈ 𝓝 z.1, ∀ u : TestSpace X, (∀ᶠ y in 𝓝 z.1, u y = 1) → tsupport u ⊆ W →
      ∃ χ : ∀ j, E (F.N j) → ℂ, (∀ j, FrequencyCutoff (χ j)) ∧
        Tendsto (cutResponse F χ μ z.1 z.2 u) (atTop.curry (𝓝[>] 0))
          (𝓝 (∑ k, ∫ t in (P k).U, pairSum F (P k) z t))) :
    Change.PrincipalAt K μ z.1 z.2 ↑(∑ k, ∫ t in (P k).U, (P k).value t) := by
  obtain ⟨V,hV,a,ha,σ,b,hb⟩ := hK.2 _ hx
  have i : V ≤ X := ha.choose_spec.1.choose
  obtain ⟨W,hw,h⟩ := h
  obtain ⟨u,hu,hs⟩ := bump hV hw
  obtain ⟨χ,hχ,ht⟩ := h (extend i u) hu hs
  have htop := response_limit hn ha hb hV hξ i u hu.self_of_nhds χ hχ
  have : NeBot (atTop.curry (𝓝[>] (0 : ℝ)) : Filter (ℝ × ℝ)) := by
    constructor
    intro he
    obtain ⟨_,he'⟩ := (eventually_curry_iff.mp (eventually_false_iff_eq_bot.mpr he)).exists
    exact he'.exists.choose_spec
  have he (k : Fin d) : (∫ t in (P k).U, pairSum F (P k) z t) =
      ↑(∫ t in (P k).U, (P k).value t) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun (hp k).op.measurableSet fun _ ht => pairSum_eq hl (hp k) ht
  refine ⟨V,a,b 0,hV,ha,⟨σ,b,hb,fun _ _ _ _ => rfl⟩,?_⟩
  simpa only [he,Complex.ofReal_sum] using tendsto_nhds_unique ht htop

/-- Conditional assembly. The compact stationary integral and the estimate
of its complementary part use exactly the same windows and input. -/
theorem identify_conditional (integrate : CoreLimit.Expected.integrate)
    (localize : ProbeTails.Expected.localize) : Expected.identify := by
  intro l n r X Y F C m hF hl K hn μ hK z hx hξ v hv
  obtain ⟨d,P,hp,partition,rfl⟩ := hv
  apply principal_of_cutResponse hn hK hl hx hξ P hp
  obtain ⟨β,hβ,W,hW,ht⟩ := localize F C m hF hl z hx hξ
  refine ⟨W,hW,fun u hu hs => ?_⟩
  obtain ⟨χ,hχ,hlim⟩ := ht u hu hs
  refine ⟨χ,hχ,?_⟩
  have hcore := integrate F C m hF hl z hx hξ d P hp partition β hβ u hu
  have hfst : Tendsto Prod.fst (atTop.curry (𝓝[>] (0 : ℝ)) : Filter (ℝ × ℝ)) atTop :=
    tendsto_fst.mono_left curry_le_prod
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hlim.add (hcore.comp hfst)

end JointExpansions.AN19.Bolker.PrincipalDensity

theorem _root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«identify» : _root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«Expected».«identify» :=
  @_root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«identify_conditional» (@_root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«CoreLimit».«integrate») (@_root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«ProbeTails».«localize»)
