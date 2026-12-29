import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CommutatorBound
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CommutatorSquare
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CutoffComplement
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CutoffRealization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.Normed.Module.WeakDual
import Batteries.Tactic.OpenPrivate

/-! AN19-C06-01. The energy identity is first tested on smooth compactly
supported functions. The localized Sobolev estimates have a common constant.
At each positive ε the extra order gain makes the approximation errors tend
to zero. Closedness of the image of a weakly compact ball then gives the
same L² bound on distributions. -/

noncomputable section
open Set hiding pair_comm
open TopologicalSpace MeasureTheory ComplexConjugate Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.CommutatorBound
open CommutatorSymbols (Phase Box Trans Cuts Good)
open CommutatorSquare RealPrincipal.Geometry LocalMapping
open ProperCalculus Adjoint ProperAction
open private pairCLM pair_apply pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {n : ℕ} {U : Opens (E n)} {μ : E n → ℝ}

def weightedTest (h : Density U μ) (u : TestSpace U) : TestSpace U :=
  P102.U4.coefficientTestProduct
    ⟨fun x => (μ x : ℂ), Complex.ofRealCLM.contDiff.comp_contDiffOn h.1⟩
    ⟨fun x => conj (u x), Complex.conjCLE.contDiff.comp u.contDiff,
      u.hasCompactSupport.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero (starRingEnd ℂ)) u).trans u.tsupport_subset⟩

def bracket (h : Density U μ) (u v : TestSpace U) :=
  testPairing u (weightedTest h v)

theorem hermitian (h : Density U μ) (u v : TestSpace U) :
    conj (bracket h u v) = bracket h v u := by
  unfold bracket testPairing
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  change conj (u x * ((μ x : ℂ) * conj (v x))) = v x * ((μ x : ℂ) * conj (u x))
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

def form (h : Density U μ) (K : Kernel U) (u v : TestSpace U) :=
  kernelAction K u (weightedTest h v)

theorem adjoint_form (h : Density U μ) {K H : Kernel U} (hs : StarKernel μ K H)
    (u v : TestSpace U) : form h H u v = conj (form h K v u) := by
  obtain ⟨ψ,hψ,e⟩ := hs (kernelTensor (weightedTest h v) u)
  have eq : ψ = kernelTensor (weightedTest h u) v := by
    apply TestFunction.ext
    intro z
    by_cases hz : z ∈ kernelDomain U
    · rw [hψ z hz]
      change (μ z.1 : ℂ) / μ z.2 * conj (((μ z.2 : ℂ) * conj (v z.2)) * u z.1) =
        ((μ z.1 : ℂ) * conj (u z.1)) * v z.2
      simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      have hn : (μ z.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.2 _ hz.2).ne'
      field_simp
    · exact (image_eq_zero_of_notMem_tsupport (f := ψ) (fun a => hz (ψ.tsupport_subset a))).trans
        (image_eq_zero_of_notMem_tsupport (f := kernelTensor (weightedTest h u) v)
          (fun a => hz ((kernelTensor (weightedTest h u) v).tsupport_subset a))).symm
  rw [eq] at e
  exact e

def Output (K : Kernel U) (u w : TestSpace U) : Prop :=
  ∀ v : TestSpace U, kernelAction K u v = testPairing w v

theorem product_form (h : Density U μ) {K L M : Kernel U} (hp : ProductKernel K L M)
    {u w : TestSpace U} (hw : Output L u w) (v : TestSpace U) :
    form h M u v = form h K w v := by
  obtain ⟨P,T,ht,he⟩ := hp
  have eq : T u = w := by
    apply pair_ext
    intro f
    rw [pair_apply,pair_apply,← ht.1,hw]
  unfold form
  rw [he,eq]

lemma output_form (h : Density U μ) {K : Kernel U} {u w : TestSpace U}
    (hw : Output K u w) (v : TestSpace U) : form h K u v = bracket h w v :=
  hw _

theorem energy_identity (h : Density U μ) {Q Qstar A B D Err R S : Kernel U}
    (hq : StarKernel μ Q Qstar) (hi : Identities μ Q Qstar A B D Err R S)
    {u q b d : TestSpace U} (hu : Output Q u q) (hb : Output B u b) (hd : Output D q d) :
    (bracket h b b).re + (form h Err u u).re + (form h R u u).re =
      2 * (bracket h b d + form h S u q).im := by
  obtain ⟨ha,Bs,Ds,X,Y,Z,H,hbs,hds,hx,hy,hz,hh,eq,splitA⟩ := hi
  have ex : form h X u u = form h A u q := by
    obtain ⟨P,T,ht,he⟩ := hx
    have hw : Output A u (T u) := ht.1 u
    have e : form h X u u = form h Qstar (T u) u := he u _
    rw [e,adjoint_form h hq,output_form h hu,hermitian,output_form h hw]
  have ey : form h Y u u = conj (form h A u q) := by
    rw [product_form h hy hu]
    exact adjoint_form h ha q u
  have ez : form h Z u u = bracket h b b := by
    rw [product_form h hz hb,adjoint_form h hbs,output_form h hb,hermitian]
  have ea : form h A u q = bracket h b d + form h S u q := by
    have e : form h A u q = form h H u q + form h S u q := by rw [splitA]; rfl
    rw [e,product_form h hh hb,adjoint_form h hds,output_form h hd,hermitian]
  have e := congrArg (fun K => form h K u u) eq
  change -Complex.I * (form h X u u - form h Y u u) =
    form h Z u u + form h Err u u + form h R u u at e
  rw [ex,ey,ez,ea] at e
  have er := congrArg Complex.re e
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.add_re] at er
  linarith

private theorem integrable_product (u v : TestSpace U) :
    Integrable (fun x => u x * v x) (euclideanVolume n) :=
  (u.continuous.mul v.continuous).integrable_of_hasCompactSupport (μ := volume)
    (u.hasCompactSupport.mul_right)

theorem absorb (h : Density U μ) (b d : TestSpace U) :
    4 * (bracket h b d).im ≤ (bracket h b b).re + 4 * (bracket h d d).re := by
  unfold bracket testPairing
  simp only [← RCLike.im_eq_complex_im, ← RCLike.re_eq_complex_re]
  rw [← integral_im (integrable_product b (weightedTest h d)),
      ← integral_re (integrable_product b (weightedTest h b)),
      ← integral_re (integrable_product d (weightedTest h d)),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_product b (weightedTest h b)).re
        ((integrable_product d (weightedTest h d)).re.const_mul 4)]
  apply integral_mono ((integrable_product b (weightedTest h d)).im.const_mul 4)
    ((integrable_product b (weightedTest h b)).re.add
      ((integrable_product d (weightedTest h d)).re.const_mul 4))
  intro x
  change 4 * (b x * ((μ x : ℂ) * conj (d x))).im ≤
    (b x * ((μ x : ℂ) * conj (b x))).re + 4 * (d x * ((μ x : ℂ) * conj (d x))).re
  by_cases hx : x ∈ U
  · simp only [Complex.mul_re,Complex.mul_im,Complex.conj_im,Complex.conj_re,
      Complex.ofReal_re,Complex.ofReal_im]
    linarith only [mul_nonneg (h.2 x hx).le
      (add_nonneg (sq_nonneg ((b x).im - 2 * (d x).re))
        (sq_nonneg ((b x).re + 2 * (d x).im)))]
  · rw [image_eq_zero_of_notMem_tsupport (f := b) (x := x) (fun a => hx (b.tsupport_subset a)),
        image_eq_zero_of_notMem_tsupport (f := d) (x := x) (fun a => hx (d.tsupport_subset a))]
    simp

theorem test_estimate (h : Density U μ) {Q Qstar A B D Err R S : Kernel U}
    (hq : StarKernel μ Q Qstar) (hi : Identities μ Q Qstar A B D Err R S)
    {u q b d : TestSpace U} (hu : Output Q u q) (hb : Output B u b) (hd : Output D q d) :
    (bracket h b b).re ≤ 2 * ‖form h Err u u‖ + 2 * ‖form h R u u‖ +
      4 * ‖form h S u q‖ + 4 * (bracket h d d).re := by
  have e := energy_identity h hq hi hu hb hd
  rw [Complex.add_im] at e
  linarith only [e, absorb h b d, Complex.im_le_norm (form h S u q),
    (abs_le.mp (Complex.abs_re_le_norm (form h Err u u))).1,
    (abs_le.mp (Complex.abs_re_le_norm (form h R u u))).1]

theorem incoming_subset {k : Cuts n} {V I : Set (Box n)} {u v : ℝ} {y : Trans n}
    (hg : Good k V I u v y) :
    tsupport (deriv k.inc) ×ˢ tsupport k.side ⊆ I := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hin,_,_,_,_,_,_,hl,hr,_⟩ := hg
  have sub : tsupport (deriv k.inc) ⊆ Icc k.left k.stop := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    change deriv k.inc t ≠ 0 at ht
    constructor
    · by_contra! h
      have e : k.inc =ᶠ[𝓝 t] fun _ => 0 :=
        (gt_mem_nhds h).mono fun x hx => hl x (le_of_lt hx)
      exact ht (e.deriv_eq.trans (deriv_const _ _))
    · by_contra! h
      have e : k.inc =ᶠ[𝓝 t] fun _ => 1 :=
        (lt_mem_nhds h).mono fun x hx => hr x (le_of_lt hx)
      exact ht (e.deriv_eq.trans (deriv_const _ _))
  exact (Set.prod_mono sub Subset.rfl).trans hin

/-- Both the order estimate and the microsupport inclusion are essential here. -/
theorem empty_wavefront (wf : OperatorAction.Expected.wavefront)
    {m g r : ℝ} {G : Set (Phase n)} {K : ℝ → Kernel U} {p : ℝ → Sym n}
    (ho : Order m g G K p) {w : DistributionSpace U}
    (hr : microlocallySobolevOn r w G) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) 1) :
    ∃ T, DualAction (K ε) T ∧ sobolevWavefrontSet (r-m) (T w) = ∅ := by
  obtain ⟨_,_,_,hs⟩ := ho.2.1.1
  obtain ⟨⟨T,hT⟩,hw⟩ := wf (ho.2.2.2 ε he).1
  refine ⟨T,hT,Set.eq_empty_of_forall_notMem fun z hz => ?_⟩
  obtain ⟨hz',hk⟩ := (hw T hT r w).1 hz
  exact hz'.2.2 (hr z ((hs ε he).2 hk))

/-- Choose a common order for both localized inputs before choosing the gain. -/
theorem choose_gain (s : ℝ) (w f : DistributionSpace U) (χ : TestSpace U) :
    ∃ K N : ℕ, s + K + 1 ≤ N ∧
      MemLp (sobolevWeight (-(K:ℝ)) (localizedFourier w χ)) 2 (euclideanVolume n) ∧
      MemLp (sobolevWeight (-(K:ℝ)) (localizedFourier f χ)) 2 (euclideanVolume n) ∧
      -(K:ℝ) - (2*s - 2*N) ≥ K + 1 ∧ -(K:ℝ) - (s - N) ≥ 0 := by
  obtain ⟨i,_,_,hi⟩ := CompactOrder.localized w χ
  obtain ⟨j,_,_,hj⟩ := CompactOrder.localized f χ
  let K := max i j
  obtain ⟨N,hN⟩ := exists_nat_gt (s + K + 1)
  exact ⟨K,N,hN.le,(hi K (Nat.cast_le.mpr (le_max_left _ _))).1.1,
    (hj K (Nat.cast_le.mpr (le_max_right _ _))).1.1,by linarith,by linarith⟩

open SobolevCore InnerProductSpace
open scoped InnerProductSpace

private lemma conj_mem (φ : TestSpace U) :
    MemLp (fun x => conj (φ x)) 2 volume :=
  (Complex.conjCLE.continuous.comp φ.continuous).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left (map_zero _))

private def evaluate (L : WeakDual ℂ (Hilbert n)) (φ : TestSpace U) : ℂ :=
  conj (L ((conj_mem φ).toLp _))

private lemma evaluate_riesz (f : Hilbert n) (φ : TestSpace U) :
    evaluate (StrongDual.toWeakDual (toDual ℂ (Hilbert n) f)) φ = testPairing f φ := by
  change conj ⟪f, (conj_mem φ).toLp _⟫_ℂ = _
  rw [L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [(conj_mem φ).coeFn_toLp] with x hx
  rw [RCLike.inner_apply,hx,map_mul]
  simp [mul_comm]

/-- A bound on L² representatives is closed for convergence against individual tests. -/
theorem closed_ball_tests (U : Opens (E n)) (C : ℝ) :
    IsClosed {w : TestSpace U → ℂ | ∃ f : Hilbert n, ‖f‖ ≤ C ∧
      ∀ φ : TestSpace U, w φ = testPairing f φ} := by
  let D := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (Hilbert n)) C
  have hc : Continuous (evaluate (U := U)) :=
    continuous_pi fun φ => Complex.conjCLE.continuous.comp (WeakDual.eval_continuous _)
  have hd : IsCompact D := WeakDual.isCompact_closedBall _ _
  convert (hd.image hc).isClosed using 1
  ext w
  constructor
  · rintro ⟨f,hf,e⟩
    refine ⟨StrongDual.toWeakDual (toDual ℂ (Hilbert n) f), ?_, funext fun φ =>
      (evaluate_riesz f φ).trans (e φ).symm⟩
    change toDual ℂ (Hilbert n) f ∈ Metric.closedBall 0 C
    simpa [Metric.mem_closedBall] using hf
  · rintro ⟨L,hL,rfl⟩
    let f := (toDual ℂ (Hilbert n)).symm (WeakDual.toStrongDual L)
    refine ⟨f,?_,fun φ => ?_⟩
    · change WeakDual.toStrongDual L ∈ Metric.closedBall 0 C at hL
      simpa [f,Metric.mem_closedBall] using hL
    · rw [← evaluate_riesz f φ]
      unfold f
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl

private lemma test_mem (φ : TestSpace U) : MemLp φ 2 volume :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

theorem weighted_lower (h : Density U μ) (b : TestSpace U) {δ : ℝ}
    (hd : ∀ x ∈ tsupport b, δ ≤ μ x) :
    δ * ‖(test_mem b).toLp _‖ ^ 2 ≤ (bracket h b b).re := by
  let f := (test_mem b).toLp _
  have hi := L2.integrable_inner (𝕜 := ℂ) f f
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  unfold bracket testPairing
  rw [← RCLike.re_eq_complex_re, ← integral_re hi,
    ← integral_re (integrable_product b (weightedTest h b)), ← integral_const_mul]
  apply integral_mono_ae (hi.re.const_mul _) (integrable_product b (weightedTest h b)).re
  filter_upwards [(test_mem b).coeFn_toLp] with x hx
  change δ * RCLike.re ⟪f x, f x⟫_ℂ ≤ RCLike.re (b x * ((μ x : ℂ) * conj (b x)))
  change f x = b x at hx
  rw [hx,RCLike.inner_apply,mul_left_comm (b x), Complex.mul_conj,
      RCLike.re_eq_complex_re, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  by_cases hm : x ∈ tsupport b
  · exact mul_le_mul_of_nonneg_right (hd x hm) (Complex.normSq_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hm]

theorem represent_test (h : Density U μ) {b : TestSpace U} {δ C : ℝ}
    (hδ : 0 < δ) (hd : ∀ x ∈ tsupport b, δ ≤ μ x) (hc : (bracket h b b).re ≤ C) :
    ∃ f : Hilbert n, ‖f‖ ≤ Real.sqrt (C / δ) ∧
      ∀ φ : TestSpace U, testPairing b φ = testPairing f φ := by
  refine ⟨(test_mem b).toLp _, Real.le_sqrt_of_sq_le ?_,fun φ => ?_⟩
  · rw [le_div_iff₀ hδ,mul_comm]
    exact (weighted_lower h b hd).trans hc
  · apply integral_congr_ae
    filter_upwards [(test_mem b).coeFn_toLp] with x hx
    rw [hx]

theorem support_family {G : Set (Phase n)} {B : ℝ → Kernel U} (hl : Localized G B) :
    ∃ C ⊆ (U : Set (E n)), IsCompact C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ u b,
      Output (B ε) u b → tsupport b ⊆ C := by
  obtain ⟨C,hU,hC,hs⟩ := hl.1
  obtain ⟨χ,hχ⟩ := compact_cutoff hC hU
  refine ⟨_,χ.tsupport_subset,χ.hasCompactSupport,fun ε he u b hb x hx => ?_⟩
  let cut (v : TestSpace U) := P102.U4.coefficientTestProduct ⟨χ,χ.contDiff.contDiffOn⟩ v
  have eq : b = cut b := by
    apply pair_ext
    intro v
    have ec : testPairing (cut b) v = testPairing b (cut v) := by
      apply integral_congr_ae
      filter_upwards with y
      change χ y * b y * v y = b y * (χ y * v y)
      ring
    rw [pair_apply,pair_apply,ec,← hb,← hb]
    apply sub_eq_zero.mp
    unfold kernelAction
    rw [← map_sub]
    apply vanish
    intro z hz
    filter_upwards [continuous_fst.continuousAt.eventually (hχ _ ((hs ε he).1 hz).1)] with w hw
    change v w.1 * u w.2 - χ w.1 * v w.1 * u w.2 = 0
    change χ w.1 = 1 at hw
    rw [hw,one_mul,sub_self]
  rw [eq] at hx
  exact (tsupport_mul_subset_left (f := ⇑χ) (g := ⇑b)) hx

theorem density_floor (h : Density U μ) {G : Set (Phase n)} {B : ℝ → Kernel U}
    (hl : Localized G B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ u b, Output (B ε) u b →
      ∀ x ∈ tsupport b, δ ≤ μ x := by
  obtain ⟨C,hU,hC,hs⟩ := support_family hl
  obtain ⟨δ,hδ,hfloor⟩ := hC.exists_forall_le'
    (h.1.continuousOn.mono hU) (fun x hx => h.2 x (hU hx))
  exact ⟨δ,hδ,fun ε he u b hb x hx => hfloor x (hs ε he u b hb hx)⟩

/-- For fixed epsilon the approximating sequence may depend on epsilon.
Only the eventual upper bound on the four error terms is shared. -/
theorem uniform_of_approximation (h : Density U μ) {Q Qstar : Kernel U}
    (hq : StarKernel μ Q Qstar) {A B D Err R S : ℝ → Kernel U}
    {G : Set (Phase n)} (hl : Localized G B)
    (hi : ∀ ε ∈ Icc (0:ℝ) 1, Identities μ Q Qstar (A ε) (B ε) (D ε) (Err ε) (R ε) (S ε))
    (w : DistributionSpace U) (C : ℝ)
    (ha : ∀ ε ∈ Ioc (0:ℝ) 1, ∃ T, DualAction (B ε) T ∧
      ∃ u q b d : ℕ → TestSpace U,
        (∀ φ : TestSpace U, Tendsto (fun j => testPairing (b j) φ) atTop (𝓝 (T w φ))) ∧
        ∀ᶠ j in atTop, Output Q (u j) (q j) ∧ Output (B ε) (u j) (b j) ∧
          Output (D ε) (q j) (d j) ∧
          2 * ‖form h (Err ε) (u j) (u j)‖ + 2 * ‖form h (R ε) (u j) (u j)‖ +
          4 * ‖form h (S ε) (u j) (q j)‖ + 4 * (bracket h (d j) (d j)).re ≤ C) :
    UniformL2 w B := by
  obtain ⟨δ,hδ,hfloor⟩ := density_floor h hl
  refine ⟨Real.sqrt (C / δ),Real.sqrt_nonneg _,fun ε he => ?_⟩
  obtain ⟨T,hT,u,q,b,d,ht,ha'⟩ := ha ε he
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  refine ⟨T,hT,?_⟩
  have ht' : Tendsto (fun j (φ : TestSpace U) => testPairing (b j) φ) atTop
      (𝓝 (fun φ => T w φ)) := tendsto_pi_nhds.mpr ht
  apply (closed_ball_tests U (Real.sqrt (C / δ))).mem_of_tendsto ht'
  filter_upwards [ha'] with j hj
  obtain ⟨hu,hb,hd,hc⟩ := hj
  exact represent_test h hδ (hfloor ε he' _ _ hb)
    ((test_estimate h hq (hi ε he') hu hb hd).trans hc)

open Bookkeeping

theorem finite_family_bounds {p : ℝ → Sym n} {m g : ℝ} (hp : Bounds m g p) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z, Bound N B m (p ε) z := by
  choose C _ hC using hp.2.1
  let indices := Iic (fun _ : Fin n => N)
  have hf : indices.Finite := Set.Finite.pi' (t := fun _ : Fin n => Iic N) (fun _ => finite_Iic _)
  obtain ⟨B,hB⟩ := ((hf.prod hf).image (Function.uncurry C)).bddAbove
  refine ⟨max B 0, le_max_right _ _,fun ε he z α β hd => ?_⟩
  have mem (γ : MI n) (hγ : degree γ ≤ N) : γ ∈ indices := fun i =>
    (Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hγ
  have h : C α β ≤ B := hB ⟨(α,β),⟨mem α (by omega),mem β (by omega)⟩,rfl⟩
  exact (hC α β ε he z).trans (mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _))
    (Real.rpow_nonneg (by unfold rho; positivity) _))

theorem base_symbol (χ : TestSpace U) : IsSymbol univ 0 (fun z => χ z.1) := by
  refine ⟨isOpen_univ,(χ.contDiff.comp contDiff_fst).contDiffOn,?_⟩
  intro K _ hc α β
  let L := ContinuousLinearMap.fst ℝ (E n) (E n)
  let ds := (coords α).map (fun v => (v, (0 : E n))) ++
    (coords β).map (fun v => ((0 : E n), v))
  have e (x ξ : E n) : mixed α β (fun z => χ z.1) (x,ξ) =
      partials (ds.map L) χ x :=
    KernelLimit.pull_partials isOpen_univ χ.contDiff.contDiffOn L ds (x,ξ) trivial
  by_cases hβ : coords β = []
  · have hz : (∑ i, β i) = 0 := by
      simpa [coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)]
        using congrArg List.length hβ
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
      ((KernelLimit.smooth_partials isOpen_univ χ.contDiff.contDiffOn (ds.map L)).continuousOn.mono
        (subset_univ K))
    refine ⟨max C 0,le_max_right _ _,fun x hx ξ => ?_⟩
    simpa [e,hz] using (hC x hx).trans (le_max_left C 0)
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hβ
    have h0 : (0 : E n) ∈ ds.map L :=
      List.mem_map.mpr ⟨(0,v),List.mem_append_right _ (List.mem_map_of_mem hv),rfl⟩
    refine ⟨0,le_rfl,fun x _ ξ => ?_⟩
    simp [e,KernelLimit.partials_zero_dir _ _ h0]

/-- The fixed left cutoff keeps the output compact. The mapping constant uses
only finitely many symbol bounds and is independent of the regularization. -/
theorem family_mapping {p : ℝ → Sym n} {m g : ℝ} (hp : Bounds m g p)
    (χ : TestSpace U) (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0:ℝ) 1,
      ∃ T : SobolevSpace n s → SobolevSpace n (s-m),
        (∀ u, sobolevNorm (T u) ≤ M * sobolevNorm u) ∧
        ∀ (φ : TestSpace (⊤ : Opens (E n))) (u : SobolevSpace n s),
        (∀ ψ, u.val ψ = testPairing φ ψ) → ∀ ψ : SchwartzTests n,
        (T u).val ψ = testPairing (Op (fun z => χ z.1 * p ε z) φ) ψ := by
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n s m (tsupport χ) χ.hasCompactSupport
  obtain ⟨B,hB,hpB⟩ := finite_family_bounds hp N
  have hχ := base_symbol χ
  obtain ⟨A,hA,hχA⟩ := C01_02.finite_bounds
    (hχ.2.2 _ (subset_univ _) χ.hasCompactSupport) N
  obtain ⟨D,hD,hprod⟩ := C01_02.product_bounds N A B hA hB
  refine ⟨C * D,mul_nonneg hC hD,fun ε he => ?_⟩
  have hs : IsSymbol univ m (p ε) := by
    obtain ⟨ho,hd,hb⟩ := hp.1 ε he
    refine ⟨ho,hd,fun K hK _ α β => ?_⟩
    obtain ⟨c,hc,h⟩ := hb α β
    exact ⟨c,hc,fun x hx => h x (hK hx)⟩
  have ht := (C01_02.symbol_rules hχ).2.1 hs
  rw [zero_add] at ht
  obtain ⟨T,_,_,hM,act⟩ := H 0 _ ht (by
    intro x ξ hx
    rw [sub_zero] at hx
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _)
  refine ⟨T,hM D hD ?_,fun φ u hu ψ => (act φ u hu ψ).2⟩
  intro x hx ξ
  rw [sub_zero] at hx
  simpa only [zero_add] using hprod isOpen_univ (mem_univ x) hχ.2.1 hs.2.1
    (hχA x hx ξ) (hpB ε he (x,ξ))


/-- Uniform mapping for the actual compactly based kernels on smooth inputs,
with the input and output viewed as zero extensions to Euclidean space. -/
theorem order_mapping {m g : ℝ} {G : Set (Phase n)} {K : ℝ → Kernel U}
    {p : ℝ → Sym n} (ho : Order m g G K p) (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0:ℝ) 1,
      ∃ T : SobolevSpace n s → SobolevSpace n (s-m),
        (∀ u, sobolevNorm (T u) ≤ M * sobolevNorm u) ∧
        ∀ (φ b : TestSpace U), Output (K ε) φ b → ∀ u : SobolevSpace n s,
          (∀ ψ, u.val ψ = testPairing φ ψ) → ∀ ψ : SchwartzTests n,
          (T u).val ψ = testPairing b ψ := by
  obtain ⟨C,hU,hC,hs⟩ := ho.2.1.1
  obtain ⟨χ,hχ⟩ := compact_cutoff hC hU
  obtain ⟨M,hM,H⟩ := family_mapping ho.1 χ s
  refine ⟨M,hM,fun ε he => ?_⟩
  obtain ⟨T,hT,act⟩ := H ε he
  refine ⟨T,hT,fun φ b hb u hu ψ => ?_⟩
  let φ' : TestSpace (⊤ : Opens (E n)) := ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩
  rw [act φ' u hu ψ]
  obtain ⟨o,d,hp⟩ := ho.1.1 ε he
  have ha : IsSymbol (U : Set (E n)) m (p ε) := by
    refine ⟨U.isOpen,d.mono (Set.prod_mono (subset_univ _) Subset.rfl),?_⟩
    intro X _ _ α β
    obtain ⟨c,hc,h⟩ := hp α β
    exact ⟨c,hc,fun x _ => h x trivial⟩
  let cut (v : TestSpace U) := P102.U4.coefficientTestProduct ⟨ψ,ψ.smooth'.contDiffOn⟩ v
  obtain ⟨η,hη⟩ := compact_cutoff (U := U) b.hasCompactSupport b.tsupport_subset
  let ζ := P102.U4.coefficientTestProduct ⟨χ,χ.contDiff.contDiffOn⟩ η
  have ek : kernelAction (K ε) φ (cut χ) = kernelAction (K ε) φ (cut ζ) := by
    rw [hb,hb]
    apply integral_congr_ae
    filter_upwards with x
    change b x * (ψ x * χ x) = b x * (ψ x * (χ x * η x))
    by_cases hx : x ∈ tsupport b
    · rw [(hη _ hx).self_of_nhds,mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have ev : kernelAction (K ε) φ (cut ζ) = kernelAction (K ε) φ (cut η) := by
    apply sub_eq_zero.mp
    unfold kernelAction
    rw [← map_sub]
    apply vanish
    intro z hz
    filter_upwards [continuous_fst.continuousAt.eventually (hχ _ ((hs ε he).1 hz).1)] with w hw
    change ψ w.1 * (χ w.1 * η w.1) * φ w.2 - ψ w.1 * η w.1 * φ w.2 = 0
    change χ w.1 = 1 at hw
    rw [hw,one_mul,sub_self]
  calc
    _ = testPairing (Op (p ε) φ) (cut χ) := by
      apply integral_congr_ae
      filter_upwards with x
      have eq : Op (fun z => χ z.1 * p ε z) φ' x = χ x * Op (p ε) φ x := by
        unfold Op inverseFourier
        rw [mul_left_comm (χ x),← integral_const_mul (χ x)]
        congr 1
        apply integral_congr_ae
        filter_upwards with ξ
        change _ * (χ x * p ε (x,ξ) * fourier φ ξ) = _
        ring
      rw [eq]
      change _ = _ * (ψ x * χ x)
      ring
    _ = kernelAction (K ε) φ (cut χ) :=
      (KernelLimit.agreement ha (ho.2.2.2 ε he).2 φ (cut χ)).symm
    _ = testPairing b ψ := by
      rw [ek,ev,hb]
      apply integral_congr_ae
      filter_upwards with x
      change b x * (ψ x * η x) = b x * ψ x
      by_cases hx : x ∈ tsupport b
      · rw [(hη _ hx).self_of_nhds,mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hx]

open private J ae_J norm_formula from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open private pos coord_eq norm_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

def asSchwartz (u : TestSpace U) : SchwartzTests n :=
  P102.U4.testToSchwartz n ℂ ⟨u,u.contDiff,u.hasCompactSupport,subset_univ _⟩

def testNorm (s : ℝ) (u : TestSpace U) : ℝ :=
  sobolevFourierNorm s (fourier u)

lemma testNorm_eq (s : ℝ) (u : TestSpace U) :
    testNorm s u = factor n * ‖J s (asSchwartz u)‖ := by
  have e := norm_formula s _ _ (ae_J s (asSchwartz u))
  rw [TemperedTransform.forward_apply] at e
  exact e

lemma testNorm_nonneg (s : ℝ) (u : TestSpace U) : 0 ≤ testNorm s u := by
  rw [testNorm_eq]
  exact mul_nonneg (pos n).le (norm_nonneg _)

lemma test_extension (s : ℝ) (u : TestSpace U) :
    ∃ a : SobolevSpace n s, (∀ ψ, a.val ψ = testPairing u ψ) ∧
      sobolevNorm a = testNorm s u := by
  obtain ⟨a,ha,hf⟩ := SobolevDensity.inclusion n s (asSchwartz u)
  let A : SobolevSpace n s := ⟨a,_,hf⟩
  refine ⟨A,ha,?_⟩
  have e : (hf.1.toLp _ : Hilbert n) = J s (asSchwartz u) := by
    apply Lp.ext
    exact (show ⇑(hf.1.toLp _ : Hilbert n) =ᵐ[volume] _ from hf.1.coeFn_toLp).trans
      (ae_J s (asSchwartz u)).symm
  erw [norm_eq,coord_eq (u := A) hf,e,norm_smul (factor n) (J s (asSchwartz u)),Real.norm_of_nonneg (pos n).le,testNorm_eq]

lemma extension_norm {s : ℝ} {u : TestSpace U} {a : SobolevSpace n s}
    (ha : ∀ ψ, a.val ψ = testPairing u ψ) : sobolevNorm a = testNorm s u := by
  obtain ⟨b,hb,hn⟩ := test_extension s u
  have e : a = b := Subtype.ext (ContinuousLinearMap.ext fun ψ => (ha ψ).trans (hb ψ).symm)
  exact e ▸ hn

private lemma factor_sq (n : ℕ) :
    ((2 * (Real.pi : ℂ)) ^ n)⁻¹ = ((factor n * factor n : ℝ) : ℂ) := by
  have hp : 0 < (2:ℝ) * Real.pi := by positivity
  unfold SobolevCore.factor
  rw [← Real.rpow_add hp,show -(n:ℝ)/2 + -(n:ℝ)/2 = -(n:ℝ) by ring,
    Real.rpow_neg hp.le, Real.rpow_natCast]
  push_cast
  rfl

open scoped InnerProductSpace

lemma test_plancherel (s : ℝ) (u v : TestSpace U) :
    l2Pairing u v = ((factor n * factor n : ℝ) : ℂ) *
      ⟪J (-s) (asSchwartz v), J s (asSchwartz u)⟫_ℂ := by
  obtain ⟨T,ht,hp⟩ := FourierScale.plancherel n
  have hm (f : TestSpace U) : MemLp f 2 volume :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have ha (f : TestSpace U) := (ht f (hm f)
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).1
  let a (f : TestSpace U) := (hm f).toLp _
  have e : l2Pairing u v = ⟪a v,a u⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hm v).coeFn_toLp, (hm u).coeFn_toLp] with x hv hu
    exact congrArg₂ (inner ℂ) hv.symm hu.symm
  have eq : ⟪T (a v),T (a u)⟫_ℂ = ⟪J (-s) (asSchwartz v), J s (asSchwartz u)⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    have hJ (r : ℝ) (f : TestSpace U) : ⇑(J r (asSchwartz f)) =ᵐ[volume]
        sobolevWeight r (fourier f) := by
      have h := ae_J r (asSchwartz f)
      rw [TemperedTransform.forward_apply] at h
      exact h
    filter_upwards [ha v,ha u,hJ (-s) v,hJ s u] with x hv hu hv' hu'
    unfold a
    rw [hv,hu,hv',hu']
    unfold sobolevWeight
    simp only [RCLike.inner_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    have h : 0 < rho x := by unfold rho; positivity
    have hh : (rho x ^ s : ℝ) * rho x ^ (-s) = 1 := by rw [← Real.rpow_add h,add_neg_cancel,Real.rpow_zero]
    rw [mul_mul_mul_comm,← Complex.ofReal_mul,hh,Complex.ofReal_one,one_mul]
  rw [e,show ⟪a v,a u⟫_ℂ = _ from hp (a u) (a v), factor_sq]
  unfold AN19.hermitian
  rw [eq]

lemma testNorm_zero (u : TestSpace U) :
    testNorm 0 u ^ 2 = ‖(test_mem u).toLp _‖ ^ 2 := by
  have e : l2Pairing u u = ⟪(test_mem u).toLp _, (test_mem u).toLp _⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(test_mem u).coeFn_toLp] with x hx
    exact congrArg₂ (inner ℂ) hx.symm hx.symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) ((test_mem u).toLp _),← e,test_plancherel 0,neg_zero,
    testNorm_eq,mul_pow,norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sq]

lemma test_duality (s : ℝ) (u v : TestSpace U) :
    ‖l2Pairing u v‖ ≤ testNorm s u * testNorm (-s) v := by
  rw [test_plancherel s,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_self_nonneg _),
    testNorm_eq,testNorm_eq]
  exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (mul_self_nonneg _)).trans_eq
    (by ring)

theorem order_test_bound {m g : ℝ} {G : Set (Phase n)} {K : ℝ → Kernel U}
    {p : ℝ → Sym n} (ho : Order m g G K p) (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ u b, Output (K ε) u b →
      testNorm (s-m) b ≤ M * testNorm s u := by
  obtain ⟨M,hM,H⟩ := order_mapping ho s
  refine ⟨M,hM,fun ε he u b hb => ?_⟩
  obtain ⟨T,hT,act⟩ := H ε he
  obtain ⟨a,ha,hna⟩ := test_extension s u
  rw [← extension_norm (act u b hb a ha),← hna]
  exact hT a

def timesTest (χ u : TestSpace U) :=
  P102.U4.coefficientTestProduct ⟨χ,χ.contDiff.contDiffOn⟩ u

theorem cutoff_test_bound (χ : TestSpace U) (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, testNorm s (timesTest χ u) ≤ M * testNorm s u := by
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n s 0 (tsupport χ) χ.hasCompactSupport
  have hχ := base_symbol χ
  obtain ⟨A,hA,hχA⟩ := C01_02.finite_bounds
    (hχ.2.2 _ (subset_univ _) χ.hasCompactSupport) N
  obtain ⟨T,_,_,hT,act⟩ := H 0 _ hχ (by
    intro x ξ hx
    rw [sub_zero] at hx
    exact image_eq_zero_of_notMem_tsupport hx)
  refine ⟨C*A,mul_nonneg hC hA,fun u => ?_⟩
  obtain ⟨a,ha,hna⟩ := test_extension s u
  let φ : TestSpace (⊤ : Opens (E n)) := ⟨u,u.contDiff,u.hasCompactSupport,subset_univ _⟩
  have eq : Op (fun z => χ z.1) φ = ⇑(timesTest χ u) := by
    funext x
    have inv : inverseFourier (fourier φ) x = u x :=
      congrFun (FourierScale.schwartz (asSchwartz u)).2.2.1 x
    change _ = χ x * u x
    rw [← inv]
    unfold Op inverseFourier
    rw [mul_left_comm (χ x),← integral_const_mul (χ x)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    exact mul_left_comm _ _ _
  have hb (ψ : SchwartzTests n) : (T a).val ψ = testPairing (timesTest χ u) ψ := by
    rw [(act φ a ha ψ).2,eq]
  have h := hT A hA (by simpa only [sub_zero] using hχA) a
  rw [extension_norm hb,sub_zero,hna] at h
  exact h

/-- Transfer the positive density onto the output. Compactness gives a single
multiplier for all parameters, even when the density grows near the boundary. -/
theorem localized_duality (h : Density U μ) {K : ℝ → Kernel U} {G : Set (Phase n)}
    (hl : Localized G K) (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ u b, Output (K ε) u b →
      ∀ v, ‖form h (K ε) u v‖ ≤ M * testNorm r b * testNorm (-r) v := by
  obtain ⟨C,hU,hC,hs⟩ := hl.1
  obtain ⟨χ,hχ⟩ := compact_cutoff hC hU
  let a : TestSpace U := P102.U4.coefficientTestProduct
    ⟨fun x => (μ x : ℂ),Complex.ofRealCLM.contDiff.comp_contDiffOn h.1⟩ χ
  obtain ⟨M,hM,H⟩ := cutoff_test_bound a r
  refine ⟨M,hM,fun ε he u b hb v => ?_⟩
  have eq : form h (K ε) u v = kernelAction (K ε) u (timesTest χ (weightedTest h v)) := by
    apply sub_eq_zero.mp
    unfold form kernelAction
    rw [← map_sub]
    apply vanish
    intro z hz
    filter_upwards [continuous_fst.continuousAt.eventually (hχ _ ((hs ε he).1 hz).1)] with w hw
    change weightedTest h v w.1 * u w.2 - χ w.1 * weightedTest h v w.1 * u w.2 = 0
    change χ w.1 = 1 at hw
    rw [hw,one_mul,sub_self]
  have ep : form h (K ε) u v = l2Pairing (timesTest a b) v := by
    rw [eq,hb]
    apply integral_congr_ae
    filter_upwards with x
    change b x * (χ x * ((μ x : ℂ) * conj (v x))) =
      ⟪v x, (μ x : ℂ) * χ x * b x⟫_ℂ
    rw [RCLike.inner_apply]
    ring
  rw [ep]
  exact (test_duality r _ _).trans
    (mul_le_mul_of_nonneg_right (H b) (testNorm_nonneg _ _))

theorem order_pairing {m g : ℝ} {G : Set (Phase n)} {K : ℝ → Kernel U}
    {p : ℝ → Sym n} (ho : Order m g G K p) (h : Density U μ) (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ u v,
      ‖form h (K ε) u v‖ ≤ M * testNorm s u * testNorm (m-s) v := by
  obtain ⟨C,hC,hc⟩ := order_test_bound ho s
  obtain ⟨D,hD,hd⟩ := localized_duality h ho.2.1 (s-m)
  refine ⟨D*C,mul_nonneg hD hC,fun ε he u v => ?_⟩
  obtain ⟨_,_,T,_,ht,_⟩ := actions (ho.2.2.2 ε he).1
  have hb : Output (K ε) u (T u) := ht.1 u
  have e := hd ε he u _ hb v
  rw [neg_sub] at e
  rw [mul_assoc D C]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc ε he _ _ hb) hD) (testNorm_nonneg _ _))
open P102.U4 (FixedSupport stageInclusion coordinateSupSeminorm partialWord coordinateVector)
variable {α β : Type}
def WeakBounds (u : α → TestSpace U) : Prop :=
  ∀ φ : TestSpace U, BddAbove (Set.range fun i => ‖testPairing (u i) φ‖)

open scoped Uniformity

lemma stage_baire (K : Compacts (E n)) : BaireSpace (FixedSupport n ℂ K) := by
  let := P102.U4.fixedSupportComplete ℂ K
  have : (𝓤 (FixedSupport n ℂ K)).IsCountablyGenerated := by
    rw [(ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℂ).comap_uniformity.symm]
    infer_instance
  have : IsCompletelyMetrizableSpace (FixedSupport n ℂ K) := inferInstance
  infer_instance

lemma weak_order {u : α → TestSpace U} (hu : WeakBounds u)
    (K : Compacts (E n)) (hK : (K : Set (E n)) ⊆ (U : Set (E n))) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i (φ : FixedSupport n ℂ K),
      ‖testPairing (u i) φ‖ ≤ C * coordinateSupSeminorm ℂ K m φ := by
  let := stage_baire K
  let p (i : α) := (normSeminorm ℂ ℂ).comp
    ((pairCLM (u i)).comp (stageInclusion ℂ hK)).toLinearMap
  have e (i : α) (φ : FixedSupport n ℂ K) : p i φ = ‖testPairing (u i) φ‖ := by
    change ‖pairCLM (u i) (stageInclusion ℂ hK φ)‖ = _
    rw [pair_apply]
    apply congrArg norm
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  have hb : BddAbove (range p) := Seminorm.bddAbove_range_iff.mpr (by
    intro φ
    simp_rw [e]
    exact hu (stageInclusion ℂ hK φ))
  have hc := Seminorm.continuous_iSup p
    (fun i => ((pairCLM (u i)).comp (stageInclusion ℂ hK)).continuous.norm) hb
  rw [← Seminorm.coe_iSup_eq hb] at hc
  obtain ⟨s,C,_,hC⟩ := Seminorm.bound_of_continuous (P102.U4.coordinateStageTopology n ℂ K) _ hc
  refine ⟨s.sup id,C,C.coe_nonneg,fun i φ => ?_⟩
  have hs : s.sup (coordinateSupSeminorm ℂ K) ≤ coordinateSupSeminorm ℂ K (s.sup id) :=
    Finset.sup_le fun m hm => P102.U4.coordinateSupSeminorm_monotone ℂ K (Finset.le_sup (f := id) hm)
  rw [← e]
  exact ((le_ciSup hb i) φ).trans ((hC φ).trans (mul_le_mul_of_nonneg_left (hs φ) C.coe_nonneg))

lemma weak_uniform {ι : Type} {u : α → TestSpace U} (hu : WeakBounds u)
    {C : Set (E n)} (hc : IsCompact C) (hU : C ⊆ U)
    (f : ι → E n → ℂ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hs : ∀ a, Function.support (f a) ⊆ C)
    (hb : ∀ l : List (Fin n), ∃ B : ℝ, ∀ a x, x ∈ C → ‖partialWord (f a) l x‖ ≤ B) :
    ∃ B : ℝ, ∀ i a, ‖testPairing (u i) (f a)‖ ≤ B := by
  let K : Compacts (E n) := ⟨C,hc⟩
  obtain ⟨m,M,hM,H⟩ := weak_order hu K hU
  choose b h using hb
  let D := Σ k : Fin (m+1), Fin k.val → Fin n
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun d : D => b (List.ofFn d.2))
  refine ⟨M * max B 0,fun i a => ?_⟩
  let g : FixedSupport n ℂ K := ContDiffMapSupportedIn.of_support_subset (hf a) (hs a)
  apply (H i g).trans (mul_le_mul_of_nonneg_left _ hM)
  apply (P102.U4.coordinateSeminormFormula n ℂ K m g _ (le_max_right _ _)).mpr
  intro k hk v x hx
  rw [← P102.U4.partialWord_ofFn g.contDiff]
  exact (h _ a x hx).trans (le_max_of_le_left (hB ⟨⟨⟨k,Nat.lt_succ_of_le hk⟩,v⟩,rfl⟩))

open CompactSymbolTransform

private lemma x_deriv {f : Phase n → ℂ} (hf : ContDiff ℝ ∞ f)
    (u : TestSpace U) (x : E n) (v : E n) :
    fderiv ℝ (fun x => testPairing u (fun y => f (x,y))) x v =
      testPairing u (fun y => fderiv ℝ f (x,y) (v,0)) := by
  let F (z : Phase n) := u z.2 * f z
  have hF : ContDiff ℝ ∞ F := (u.contDiff.comp contDiff_snd).mul hf
  have hz : ∀ x y, y ∉ tsupport u → F (x,y) = 0 :=
    fun _ _ hy => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  change fderiv ℝ (fun x => ∫ y, F (x,y)) x v = _
  rw [(compact_diff hF u.hasCompactSupport hz x).fderiv,ContinuousLinearMap.integral_apply
    (compact_int (paramD_smooth hF) u.hasCompactSupport (paramD_zero hF hz) x)]
  apply integral_congr_ae
  filter_upwards with y
  have e := ((paramD_at hf x y).const_mul (u y)).fderiv
  rw [← (paramD_at hF x y).fderiv]
  exact congrArg (fun L : E n →L[ℝ] ℂ => L v) e

private lemma x_word {f : Phase n → ℂ} (hf : ContDiff ℝ ∞ f)
    (u : TestSpace U) (l : List (Fin n)) :
    partialWord (fun x => testPairing u (fun y => f (x,y))) l =
    fun x => testPairing u (fun y =>
      partials (l.map fun i => (coordinateVector n i,(0 : E n))) f (x,y)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [partialWord,ih]
    funext x
    exact x_deriv (contDiffOn_univ.mp (KernelLimit.smooth_partials isOpen_univ hf.contDiffOn _))
      u x _

private lemma y_word {f : Phase n → ℂ} (hf : ContDiff ℝ ∞ f)
    (x : E n) (l : List (Fin n)) :
    partialWord (fun y => f (x,y)) l = fun y =>
      partials (l.map fun i => ((0 : E n),coordinateVector n i)) f (x,y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [partialWord,ih]
    funext y
    let ds := l.map fun i => ((0 : E n),coordinateVector n i)
    have hd := (contDiffOn_univ.mp (KernelLimit.smooth_partials isOpen_univ
      hf.contDiffOn ds)).differentiable (by simp) (x,y)
    change fderiv ℝ (partials ds f ∘ Prod.mk x) y (coordinateVector n i) = _
    rw [(hd.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv]
    rfl

private lemma partial_support {f : Phase n → ℂ} (ds : List (Phase n)) :
    tsupport (partials ds f) ⊆ tsupport f := by
  induction ds with
  | nil => exact Subset.rfl
  | cons v ds ih =>
    refine Subset.trans ?_ ih
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hh
    have e : partials ds f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hh
    apply hz
    change fderiv ℝ (partials ds f) z v = 0
    rw [e.fderiv_eq]
    simp

private lemma partial_bound {ι : Type} {C : Set (Phase n)} {f : ι → Phase n → ℂ}
    (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hb : ∀ k : ℕ, ∃ B : ℝ, ∀ a z, z ∈ C → ‖iteratedFDeriv ℝ k (f a) z‖ ≤ B)
    (ds : List (Phase n)) (k : ℕ) :
    ∃ B : ℝ, ∀ a z, z ∈ C → ‖iteratedFDeriv ℝ k (partials ds (f a)) z‖ ≤ B := by
  induction ds generalizing k with
  | nil => exact hb k
  | cons v ds ih =>
    obtain ⟨B,hB⟩ := ih (k+1)
    refine ⟨‖v‖ * B,fun a z hz => ?_⟩
    have hd := contDiffOn_univ.mp (KernelLimit.smooth_partials isOpen_univ (hf a).contDiffOn ds)
    apply (norm_iteratedFDeriv_clm_apply_const (c := v) (n := k)
      (hd.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)).trans
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hB a z hz) (norm_nonneg _)

/-- Two applications of uniform boundedness, with differentiation in the
first variable performed before applying the inner estimate. -/
theorem smooth_pairs {ι : Type} {u : α → TestSpace U} {v : β → TestSpace U} (hu : WeakBounds u) (hv : WeakBounds v)
    {X Y : Set (E n)} (hx : IsCompact X) (hy : IsCompact Y) (hxU : X ⊆ U) (hyU : Y ⊆ U)
    (f : ι → Phase n → ℂ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hs : ∀ a, tsupport (f a) ⊆ X ×ˢ Y)
    (hb : ∀ k : ℕ, ∃ B : ℝ, ∀ a z, z ∈ X ×ˢ Y → ‖iteratedFDeriv ℝ k (f a) z‖ ≤ B) :
    ∃ B : ℝ, ∀ i j a, ‖kernelPairing (f a) (kernelTensor (v j) (u i))‖ ≤ B := by
  let F (t : α × ι) (x : E n) := testPairing (u t.1) (fun y => f t.2 (x,y))
  have hF (t : α × ι) : ContDiff ℝ ∞ (F t) := by
    let g (z : Phase n) := u t.1 z.2 * f t.2 z
    have hg : ContDiff ℝ ∞ g := ((u t.1).contDiff.comp contDiff_snd).mul (hf _)
    exact compact_smooth hg (u t.1).hasCompactSupport
      (fun _ _ h => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport h) _)
  have hX (t : α × ι) : Function.support (F t) ⊆ X := by
    intro x hx'
    by_contra hn
    have e (y : E n) : f t.2 (x,y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hn ((hs t.2 h).1)
    apply hx'
    simp [F,testPairing,e]
  have hB (l : List (Fin n)) : ∃ B : ℝ, ∀ t x, x ∈ X → ‖partialWord (F t) l x‖ ≤ B := by
    let ds := l.map fun i => (coordinateVector n i,(0 : E n))
    let g (t : ι × X) (y : E n) := partials ds (f t.1) (t.2,y)
    have hg (a : ι) := contDiffOn_univ.mp
      (KernelLimit.smooth_partials isOpen_univ (hf a).contDiffOn ds)
    have hY (t : ι × X) : Function.support (g t) ⊆ Y := fun y h =>
      (hs t.1 (partial_support ds (subset_tsupport _ (show partials ds (f t.1) (t.2,y) ≠ 0 from h)))).2
    have hD (r : List (Fin n)) : ∃ B : ℝ, ∀ t y, y ∈ Y → ‖partialWord (g t) r y‖ ≤ B := by
      let es := r.map fun i => ((0 : E n),coordinateVector n i)
      obtain ⟨B,h⟩ := partial_bound hf hb (es ++ ds) 0
      refine ⟨B,fun t y hy' => ?_⟩
      have e := h t.1 (t.2,y) ⟨t.2.property,hy'⟩
      rw [norm_iteratedFDeriv_zero] at e
      unfold g
      rw [y_word (hg t.1)]
      simpa only [partials,List.foldr_append] using e
    obtain ⟨B,h⟩ := weak_uniform hu hy hyU g
      (fun t => (hg _).comp (contDiff_const.prodMk contDiff_id)) hY hD
    refine ⟨B,fun t x hxt => ?_⟩
    unfold F
    rw [x_word (hf _)]
    exact h t.1 (t.2,⟨x,hxt⟩)
  obtain ⟨B,h⟩ := weak_uniform hv hx hxU F hF hX hB
  refine ⟨B,fun i j a => ?_⟩
  have he : kernelPairing (f a) (kernelTensor (v j) (u i)) = testPairing (v j) (F (i,a)) := by
    let φ := kernelTensor (v j) (u i)
    have hi : Integrable (fun z => f a z * φ z) (volume.prod volume) :=
      ((hf a).continuous.mul φ.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left
    unfold kernelPairing euclideanVolume
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with x
    unfold F testPairing euclideanVolume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    change f a (x,y) * (v j x * u i y) = v j x * (u i y * f a (x,y))
    ring
  rw [he]
  exact h j (i,a)

def CommonSupport (u : α → TestSpace U) : Prop :=
  ∃ C ⊆ (U : Set (E n)), IsCompact C ∧ ∀ i, tsupport (u i) ⊆ C

theorem smoothing_estimate {T : ℝ → Kernel U} (ht : UniformSmooth T)
    {u : α → TestSpace U} {v : β → TestSpace U} (hu : WeakBounds u) (hv : WeakBounds v)
    (su : CommonSupport u) (sv : CommonSupport v) :
    ∃ B : ℝ, ∀ ε ∈ Icc (0:ℝ) 1, ∀ i j, ‖kernelAction (T ε) (u i) (v j)‖ ≤ B := by
  obtain ⟨X,hX,hx,hvX⟩ := sv
  obtain ⟨Y,hY,hy,huY⟩ := su
  obtain ⟨χ,hχ⟩ := compact_cutoff hx hX
  obtain ⟨ψ,hψ⟩ := compact_cutoff hy hY
  obtain ⟨k,hk,hd⟩ := ht
  let θ := kernelTensor χ ψ
  let C := tsupport χ ×ˢ tsupport ψ
  have hc : IsCompact C := IsCompact.prod χ.hasCompactSupport ψ.hasCompactSupport
  have hC : C ⊆ kernelDomain U := Set.prod_mono χ.tsupport_subset ψ.tsupport_subset
  let f (a : Icc (0:ℝ) 1) (z : Phase n) := k a z * θ z
  have hf (a : Icc (0:ℝ) 1) : ContDiff ℝ ∞ (f a) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ kernelDomain U
    · exact ((hk a a.property).1.contDiffAt ((kernelDomain U).isOpen.mem_nhds hz)).mul
        θ.contDiff.contDiffAt
    · have ez := notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport θ from
        fun h => hz (θ.tsupport_subset h))
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [ez] with w hw
      exact mul_eq_zero_of_right _ hw
  have hs (a : Icc (0:ℝ) 1) : tsupport (f a) ⊆ C :=
    tsupport_mul_subset_right.trans (tensor_support ψ χ)
  have hb (j : ℕ) : ∃ B : ℝ, ∀ a z, z ∈ C → ‖iteratedFDeriv ℝ j (f a) z‖ ≤ B := by
    choose M hM using hd C hC hc
    have hθ (i : ℕ) := hc.exists_bound_of_continuousOn
      (θ.contDiff.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
    choose N hN using hθ
    refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * M i * N (j-i),fun a z hz => ?_⟩
    have ho := (kernelDomain U).isOpen
    have e := norm_iteratedFDerivWithin_mul_le (hk a a.property).1 θ.contDiff.contDiffOn
      ho.uniqueDiffOn (hC hz) (n := j) (by simp)
    have rew (i : ℕ) (g : Phase n → ℂ) := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) i ho (hC hz)
    simp_rw [rew] at e
    apply e.trans
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hM i a a.property z hz) (by positivity))
      (hN _ z hz) (norm_nonneg _) (mul_nonneg (by positivity)
        ((norm_nonneg _).trans (hM i a a.property z hz)))
  obtain ⟨B,H⟩ := smooth_pairs hu hv χ.hasCompactSupport ψ.hasCompactSupport
    χ.tsupport_subset ψ.tsupport_subset f hf hs hb
  refine ⟨B,fun ε he i j => ?_⟩
  have eq : kernelAction (T ε) (u i) (v j) =
      kernelPairing (f ⟨ε,he⟩) (kernelTensor (v j) (u i)) := by
    rw [kernelAction,(hk ε he).2]
    apply integral_congr_ae
    filter_upwards with z
    change k ε z * (v j z.1 * u i z.2) =
      k ε z * (χ z.1 * ψ z.2) * (v j z.1 * u i z.2)
    by_cases hz : v j z.1 * u i z.2 = 0
    · simp [hz]
    rw [(hχ _ (hvX j (subset_tsupport _ (left_ne_zero_of_mul hz)))).self_of_nhds,
      (hψ _ (huY i (subset_tsupport _ (right_ne_zero_of_mul hz)))).self_of_nhds,one_mul,mul_one]
  rw [eq]
  exact H _ _ _

lemma weak_weighted (h : Density U μ) {v : α → TestSpace U} (hv : WeakBounds v) :
    WeakBounds (fun i => weightedTest h (v i)) := by
  intro φ
  obtain ⟨B,hB⟩ := hv (weightedTest h φ)
  refine ⟨B,?_⟩
  rintro _ ⟨i,rfl⟩
  have e : testPairing (weightedTest h (v i)) φ = conj (bracket h (v i) φ) := by
    rw [hermitian]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  change ‖testPairing (weightedTest h (v i)) φ‖ ≤ B
  rw [e,RCLike.norm_conj]
  exact hB ⟨i,rfl⟩

lemma support_weighted (h : Density U μ) {v : α → TestSpace U} (sv : CommonSupport v) :
    CommonSupport (fun i => weightedTest h (v i)) := by
  obtain ⟨C,hU,hC,hs⟩ := sv
  refine ⟨C,hU,hC,fun i => ?_⟩
  apply closure_minimal _ hC.isClosed
  intro x hx
  apply hs i
  apply subset_tsupport
  intro h0
  apply hx
  change (μ x : ℂ) * conj (v i x) = 0
  simp [h0]

theorem smoothing_form (h : Density U μ) {T : ℝ → Kernel U} (ht : UniformSmooth T)
    {u : α → TestSpace U} {v : β → TestSpace U} (hu : WeakBounds u) (hv : WeakBounds v)
    (su : CommonSupport u) (sv : CommonSupport v) :
    ∃ B : ℝ, ∀ ε ∈ Icc (0:ℝ) 1, ∀ i j, ‖form h (T ε) (u i) (v j)‖ ≤ B :=
  smoothing_estimate ht hu (weak_weighted h hv) su (support_weighted h sv)

lemma weak_output {u b : α → TestSpace U} {P : Kernel U} {m : ℝ} (hp : IsProperPsi m P)
    (ho : ∀ i, Output P (u i) (b i)) (hu : WeakBounds u) : WeakBounds b := by
  obtain ⟨_,_,_,S,_,hs,_⟩ := actions hp
  intro φ
  have e (i : α) : testPairing (b i) φ = testPairing (u i) (S φ) := by
    rw [← ho i,show kernelAction P (u i) φ = _ from hs.1 φ (u i)]
    apply integral_congr_ae
    filter_upwards with x
    exact mul_comm _ _
  simp_rw [e]
  exact hu _

lemma support_output {u b : α → TestSpace U} {P : Kernel U} {m : ℝ} (hp : IsProperPsi m P)
    (ho : ∀ i, Output P (u i) (b i)) (su : CommonSupport u) : CommonSupport b := by
  obtain ⟨_,_,T,_,ht,_⟩ := actions hp
  obtain ⟨C,hU,hC,hs⟩ := su
  obtain ⟨D,hD,hd,h⟩ := ht.2.2 C hU hC
  refine ⟨D,hD,hd,fun i => ?_⟩
  have e : b i = T (u i) := by
    apply pair_ext
    intro w
    rw [pair_apply,pair_apply,← ho i,ht.1]
  rw [e]
  exact h _ (hs i)

lemma weak_sub {u b : α → TestSpace U} (hu : WeakBounds u) (hb : WeakBounds b) :
    WeakBounds (fun i => u i - b i) := by
  intro φ
  obtain ⟨A,hA⟩ := hu φ
  obtain ⟨B,hB⟩ := hb φ
  refine ⟨A+B,?_⟩
  rintro _ ⟨i,rfl⟩
  change ‖testPairing (u i - b i) φ‖ ≤ _
  rw [← pair_apply,map_sub,pair_apply,pair_apply]
  exact (norm_sub_le _ _).trans (add_le_add (hA ⟨i,rfl⟩) (hB ⟨i,rfl⟩))

lemma support_sub {u b : α → TestSpace U} (su : CommonSupport u) (sb : CommonSupport b) :
    CommonSupport (fun i => u i - b i) := by
  obtain ⟨C,hU,hC,hs⟩ := su
  obtain ⟨D,hV,hD,ht⟩ := sb
  refine ⟨C ∪ D,union_subset hU hV,hC.union hD,fun i => ?_⟩
  apply closure_minimal _ (hC.union hD).isClosed
  intro x hx
  by_contra hn
  apply hx
  change u i x - b i x = 0
  rw [image_eq_zero_of_notMem_tsupport (f := u i) (x := x) (fun h => hn (.inl (hs i h))),
      image_eq_zero_of_notMem_tsupport (f := b i) (x := x) (fun h => hn (.inr (ht i h))),sub_zero]

lemma sub_left (h : Density U μ) (K : Kernel U) (u w v : TestSpace U) :
    form h K (u - w) v = form h K u v - form h K w v := by
  unfold form kernelAction
  rw [← map_sub]
  congr 1
  apply TestFunction.ext
  intro z
  exact mul_sub _ _ _

lemma sub_right (h : Density U μ) (K : Kernel U) (u v w : TestSpace U) :
    form h K u (v - w) = form h K u v - form h K u w := by
  unfold form kernelAction
  rw [← map_sub]
  congr 1
  apply TestFunction.ext
  intro z
  change (μ z.1 : ℂ) * conj (v z.1 - w z.1) * u z.2 =
    (μ z.1 : ℂ) * conj (v z.1) * u z.2 - (μ z.1 : ℂ) * conj (w z.1) * u z.2
  rw [map_sub,mul_sub,sub_mul]

/-- The order estimate for the surviving term needs only the two localized
Sobolev norms. Both differences are controlled even on weakly bounded inputs. -/
theorem localized_pairing {m g : ℝ} {G : Set (Phase n)} {K : ℝ → Kernel U}
    {p : ℝ → Sym n} (ho : Order m g G K p) (h : Density U μ)
    {u a : α → TestSpace U} {v b : β → TestSpace U}
    (hu : WeakBounds u) (hv : WeakBounds v) (su : CommonSupport u) (sv : CommonSupport v)
    {P L Ls : Kernel U} {r t : ℝ}
    (hp : IsProperPsi r P) (dp : Disjoint (kernelMicrosupport P) G)
    (hl : IsProperPsi t L) (dl : Disjoint (kernelMicrosupport L) G)
    (had : StarKernel μ L Ls) (ha : ∀ i, Output P (u i) (a i))
    (hb : ∀ j, Output Ls (v j) (b j)) :
    ∃ C : ℝ, ∀ ε ∈ Icc (0:ℝ) 1, ∀ i j,
      ‖form h (K ε) (u i) (v j)‖ ≤
        C + ‖form h (K ε) (u i - a i) (v j - b j)‖ := by
  obtain ⟨_,R,_,hR,hr⟩ := ho.2.1.2 P r hp dp
  obtain ⟨S,_,hS,_,hs⟩ := ho.2.1.2 L t hl dl
  obtain ⟨A,hA⟩ := smoothing_form h hR hu hv su sv
  obtain ⟨B,hB⟩ := smoothing_form h hS
    (weak_sub hu (weak_output hp ha hu)) hv (support_sub su (support_output hp ha su)) sv
  refine ⟨A+B,fun ε he i j => ?_⟩
  have e₁ := hA ε he i j
  rw [product_form h (hr ε he).2 (ha i)] at e₁
  have e₂ := hB ε he i j
  obtain ⟨_,_,T,_,ht,_⟩ := actions (ho.2.2.2 ε he).1
  let w := u i - a i
  have hw : Output (K ε) w (T w) := ht.1 _
  have eq : form h (S ε) w (v j) = form h (K ε) w (b j) := by
    rw [product_form h (hs ε he).1 hw,output_form h hw,← hermitian h (b j) (T w),
      ← output_form h (hb j),adjoint_form h had,starRingEnd_self_apply]
  change ‖form h (S ε) w (v j)‖ ≤ B at e₂
  rw [eq] at e₂
  have ee : form h (K ε) (u i) (v j) =
      form h (K ε) (a i) (v j) + form h (K ε) w (b j) +
        form h (K ε) w (v j - b j) := by
    rw [sub_right]
    unfold w
    rw [sub_left,sub_left]
    ring
  rw [ee]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add e₁ e₂)) le_rfl)

private def normalizedTest (v : TestSpace U) : TestSpace U :=
  (((1 + testNorm 0 v)⁻¹ : ℝ) : ℂ) • v

private lemma weak_normalized (v : β → TestSpace U) :
    WeakBounds (fun i => normalizedTest (v i)) := by
  intro φ
  let ψ : TestSpace U := ⟨fun x => conj (φ x), Complex.conjCLE.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left (map_zero _),
    (tsupport_comp_subset (map_zero (starRingEnd ℂ)) φ).trans φ.tsupport_subset⟩
  have e (u : TestSpace U) : testPairing u φ = l2Pairing u ψ := by
    apply integral_congr_ae
    filter_upwards with x
    change u x * φ x = inner ℂ (conj (φ x)) (u x)
    rw [RCLike.inner_apply,starRingEnd_self_apply]
  refine ⟨testNorm (-0) ψ,?_⟩
  rintro _ ⟨i,rfl⟩
  have hp : 0 < 1 + testNorm 0 (v i) := add_pos_of_pos_of_nonneg one_pos (testNorm_nonneg _ _)
  change ‖testPairing (normalizedTest (v i)) φ‖ ≤ _
  rw [← pair_apply,normalizedTest,map_smul,pair_apply,e,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
  exact (test_duality 0 _ _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) (testNorm_nonneg _ _))

lemma smoothing_second (h : Density U μ) {T : ℝ → Kernel U} (ht : UniformSmooth T)
    {u : α → TestSpace U} {v : β → TestSpace U} (hu : WeakBounds u)
    (su : CommonSupport u) (sv : CommonSupport v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ i j,
      ‖form h (T ε) (u i) (v j)‖ ≤ B * (1 + testNorm 0 (v j)) := by
  have sw : CommonSupport (fun j => normalizedTest (v j)) := by
    obtain ⟨C,hU,hC,hs⟩ := sv
    refine ⟨C,hU,hC,fun i => closure_minimal ?_ hC.isClosed⟩
    intro x hx
    apply hs i
    apply subset_tsupport
    intro hz
    apply hx
    change (((1+testNorm 0 (v i))⁻¹ : ℝ) : ℂ) * v i x = 0
    rw [hz,mul_zero]
  obtain ⟨B,hB⟩ := smoothing_form h ht hu (weak_normalized v) su sw
  refine ⟨max B 0,le_max_right _ _,fun ε he i j => ?_⟩
  let c := (1 + testNorm 0 (v j))⁻¹
  have hp : 0 < 1 + testNorm 0 (v j) := add_pos_of_pos_of_nonneg one_pos (testNorm_nonneg _ _)
  have e : form h (T ε) (u i) (normalizedTest (v j)) = (c : ℂ) • form h (T ε) (u i) (v j) := by
    unfold form kernelAction
    rw [← map_smul]
    congr 1
    apply TestFunction.ext
    intro z
    change (μ z.1 : ℂ) * conj ((c : ℂ) * v j z.1) * u i z.2 =
      (c : ℂ) * ((μ z.1 : ℂ) * conj (v j z.1) * u i z.2)
    rw [map_mul,Complex.conj_ofReal]
    ring
  have h₁ := (hB ε he i j).trans (le_max_left B 0)
  rw [e,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_le_iff₀ hp,mul_comm (1 + testNorm 0 (v j))] at h₁
  exact h₁

/-- Freeze a positive parameter. Finiteness at this stronger order is enough
to pass to the limit, with no uniformity of the resulting constant required. -/
theorem freeze_order {m g : ℝ} {G : Set (Phase n)} {K : ℝ → Kernel U}
    {p : ℝ → Sym n} (ho : Order m g G K p) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) :
    Order (m-g) 0 G (fun _ => K ε) (fun _ => p ε) := by
  have e : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  have hk := ho.2.2.1 ε he
  have hp := ho.1.2.2 ε he
  refine ⟨⟨fun _ _ => hp,?_,by simpa using (show ∀ _ ∈ Ioc (0:ℝ) 1, UniformSymbol univ (m-g) (p ε) from fun _ _ => hp)⟩,
    ⟨?_,?_⟩,fun _ _ => by simpa using hk,fun _ _ => ⟨hk,(ho.2.2.2 ε e).2⟩⟩
  · intro a b
    obtain ⟨C,hC,h⟩ := hp.2.2 a b
    exact ⟨C,hC,fun _ _ z => h z.1 trivial z.2⟩
  · obtain ⟨X,hU,hX,h⟩ := ho.2.1.1
    exact ⟨X,hU,hX,fun _ _ => h ε e⟩
  · intro P l hP hd
    obtain ⟨L,R,hL,hR,h⟩ := ho.2.1.2 P l hP hd
    have aux (F : ℝ → Kernel U) (hf : UniformSmooth F) :
        UniformSmooth (fun _ => F ε) := by
      obtain ⟨k,hk',hb⟩ := hf
      refine ⟨fun _ => k ε,fun _ _ => hk' ε e,fun X hX hc j => ?_⟩
      obtain ⟨B,hB⟩ := hb X hX hc j
      exact ⟨B,fun _ _ => hB ε e⟩
    exact ⟨fun _ => L ε,fun _ => R ε,aux L hL,aux R hR,fun _ _ => h ε e⟩

/-- The approximant of the localized source need not be Q applied to the
approximant of the input. Only the error at the weaker order must vanish. -/
def Approximable (s k : ℝ) (u : ℕ → TestSpace U) : Prop :=
  ∃ v : ℕ → TestSpace U, ∃ C : ℝ, 0 ≤ C ∧
    (∀ j, testNorm s (v j) ≤ C ∧ testNorm k (v j) ≤ C ∧ testNorm k (u j) ≤ C) ∧
    Tendsto (fun j => testNorm k (u j - v j)) atTop (𝓝 0)

theorem approximate_pairing {s k : ℝ} {G : Set (Phase n)} {K : ℝ → Kernel U}
    {p : ℝ → Sym n} {m g : ℝ} (ho : Order m g G K p) (h : Density U μ)
    (hm : m = 2*s) (hg : m-g = 2*k)
    {u v : ℕ → TestSpace U} (hu : Approximable s k u) (hv : Approximable s k v) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᶠ j in atTop,
      ‖form h (K ε) (u j) (v j)‖ ≤ C := by
  obtain ⟨a,A,hA,ha,hta⟩ := hu
  obtain ⟨b,B,hB,hb,htb⟩ := hv
  obtain ⟨M,hM,H⟩ := order_pairing ho h s
  rw [show m-s=s by linarith] at H
  refine ⟨M*A*B + 1,fun ε he => ?_⟩
  obtain ⟨L,hL,hℓ⟩ := order_pairing (freeze_order ho he) h k
  have e : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  specialize hℓ ε e
  rw [show m-g-k=k by linarith] at hℓ
  have ht : Tendsto (fun j => L * testNorm k (u j-a j) * B + L*A*testNorm k (v j-b j))
      atTop (𝓝 0) := by
    simpa using (((hta.const_mul L).mul_const B).add (htb.const_mul (L*A)))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have eq : form h (K ε) (u j) (v j) =
      form h (K ε) (a j) (b j) + (form h (K ε) (u j-a j) (v j) +
        form h (K ε) (a j) (v j-b j)) := by
    rw [sub_left,sub_right]
    ring
  rw [eq]
  apply (norm_add_le _ _).trans
  refine add_le_add ((H ε e _ _).trans ?_) ((norm_add_le _ _).trans
    (le_trans (add_le_add ((hℓ _ _).trans ?_) ((hℓ _ _).trans ?_)) hj.le))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (ha j).1 hM) (hb j).1
      (testNorm_nonneg _ _) (mul_nonneg hM hA)
  · exact mul_le_mul_of_nonneg_left (hb j).2.2 (mul_nonneg hL (testNorm_nonneg _ _))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha j).2.1 hL)
      (testNorm_nonneg _ _)
/-- A right cutoff suffices for the squared output estimate. Normalize the
second test before using uniform smoothing, then absorb its remaining norm. -/
theorem localized_square {s g : ℝ} {G : Set (Phase n)} {D : ℝ → Kernel U}
    {p : ℝ → Sym n} (ho : Order s g G D p) (h : Density U μ)
    {u a : ℕ → TestSpace U} (hu : WeakBounds u) (su : CommonSupport u)
    {P : Kernel U} {r : ℝ} (hp : IsProperPsi r P) (dp : Disjoint (kernelMicrosupport P) G)
    (ha : ∀ i, Output P (u i) (a i))
    (hc : Approximable s (s-g) (fun i => u i - a i)) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᶠ i in atTop, ∀ d, Output (D ε) (u i) d →
      (bracket h d d).re ≤ C := by
  obtain ⟨_,R,_,hR,hr⟩ := ho.2.1.2 P r hp dp
  obtain ⟨X,hU,hX,hx⟩ := support_family ho.2.1
  let V := {d : TestSpace U // tsupport d ⊆ X}
  have sv : CommonSupport (fun d : V => d.val) := ⟨X,hU,hX,fun d => d.property⟩
  obtain ⟨A,hA,ha'⟩ := smoothing_second h hR hu su sv
  obtain ⟨δ,hδ,hfloor⟩ := density_floor h ho.2.1
  obtain ⟨B,hB,hb⟩ := order_pairing ho h s
  obtain ⟨v,M,hM,hv,ht⟩ := hc
  let F := 1 + B*M
  refine ⟨2*A + 2*A^2/δ + 2*F^2/δ,fun ε hε => ?_⟩
  have he : ε ∈ Icc (0:ℝ) 1 := ⟨hε.1.le,hε.2⟩
  obtain ⟨L,hL,hℓ⟩ := order_pairing (freeze_order ho hε) h (s-g)
  have hlim : Tendsto (fun i => L * testNorm (s-g) (u i - a i - v i)) atTop (𝓝 0) :=
    by simpa using ht.const_mul L
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with i hi
  intro d hd
  have e₁ := ha' ε he i ⟨d,hx ε he (u i) d hd⟩
  rw [product_form h (hr ε he).2 (ha i)] at e₁
  change ‖form h (D ε) (a i) d‖ ≤ A * (1 + testNorm 0 d) at e₁
  have e₂ : ‖form h (D ε) (u i - a i) d‖ ≤ F * testNorm 0 d := by
    have e := hℓ ε he (u i - a i - v i) d
    have e' := hb ε he (v i) d
    rw [sub_self] at e e'
    rw [sub_left] at e
    have H := norm_add_le (form h (D ε) (u i - a i) d - form h (D ε) (v i) d)
      (form h (D ε) (v i) d)
    rw [sub_add_cancel] at H
    unfold F
    rw [add_mul]
    exact H.trans (add_le_add (e.trans (mul_le_mul_of_nonneg_right hi.le (testNorm_nonneg _ _)))
      (e'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hv i).1 hB) (testNorm_nonneg _ _))))
  have e₃ : (bracket h d d).re ≤
      A * (1 + testNorm 0 d) + F * testNorm 0 d := by
    have e := (norm_add_le _ _).trans (add_le_add e₁ e₂)
    rw [sub_left,add_sub_cancel,output_form h hd] at e
    exact (Complex.re_le_norm _).trans e
  have e₄ := weighted_lower h d (hfloor ε he _ _ hd)
  rw [← testNorm_zero] at e₄
  apply le_of_mul_le_mul_left _ hδ
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left e₃ hδ.le,mul_le_mul_of_nonneg_left e₄ hδ.le,
    sq_nonneg (δ * testNorm 0 d - 2*A),
    sq_nonneg (δ * testNorm 0 d - 2*F)]


def RightRegular (G : Set (Phase n)) (s k : ℝ) (u : ℕ → TestSpace U) : Prop :=
  ∃ (P : Kernel U) (a : ℕ → TestSpace U), IsProperPsi 0 P ∧
    Disjoint (kernelMicrosupport P) G ∧ (∀ i, Output P (u i) (a i)) ∧
    Approximable s k (fun i => u i - a i)

def LeftRegular (μ : E n → ℝ) (G : Set (Phase n)) (s k : ℝ) (u : ℕ → TestSpace U) : Prop :=
  ∃ (L Ls : Kernel U) (b : ℕ → TestSpace U), IsProperPsi 0 L ∧
    Disjoint (kernelMicrosupport L) G ∧ StarKernel μ L Ls ∧
    (∀ i, Output Ls (u i) (b i)) ∧ Approximable s k (fun i => u i - b i)

theorem pairing_bound {s k : ℝ} {G : Set (Phase n)} {K : ℝ → Kernel U}
    {p : ℝ → Sym n} {m g : ℝ} (ho : Order m g G K p) (h : Density U μ)
    (hm : m = 2*s) (hg : m-g = 2*k)
    {u v : ℕ → TestSpace U} (hu : WeakBounds u) (hv : WeakBounds v)
    (su : CommonSupport u) (sv : CommonSupport v)
    (right : RightRegular G s k u) (left : LeftRegular μ G s k v) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᶠ j in atTop,
      ‖form h (K ε) (u j) (v j)‖ ≤ C := by
  obtain ⟨P,a,hp,dp,ha,hra⟩ := right
  obtain ⟨L,Ls,b,hl,dl,had,hb,hrb⟩ := left
  obtain ⟨A,hA⟩ := localized_pairing ho h hu hv su sv hp dp hl dl had ha hb
  obtain ⟨B,hB⟩ := approximate_pairing ho h hm hg hra hrb
  refine ⟨A+B,fun ε he => ?_⟩
  filter_upwards [hB ε he] with j hj
  exact (hA ε ⟨he.1.le,he.2⟩ j j).trans (add_le_add le_rfl hj)

theorem bound_of_cutoffs (h : Density U μ) {Q Qstar : Kernel U} (hQ : IsProperPsi 1 Q)
    (hq : StarKernel μ Q Qstar) {A B D Err R S : ℝ → Kernel U}
    {G J : Set (Phase n)} {s N : ℝ} {pB pD pE pR pS : ℝ → Sym n}
    (oB : Order s N G B pB) (oD : Order s N G D pD)
    (oE : Order (2*s) (2*N) J Err pE)
    (oR : Order (2*s-1) (2*N) G R pR) (oS : Order (2*s-1) (2*N) G S pS)
    (hi : ∀ ε ∈ Icc (0:ℝ) 1, Identities μ Q Qstar (A ε) (B ε) (D ε) (Err ε) (R ε) (S ε))
    {w : DistributionSpace U} {u q : ℕ → TestSpace U}
    (hu : WeakBounds u) (su : CommonSupport u) (ho : ∀ i, Output Q (u i) (q i))
    (hlim : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ T, DualAction (B ε) T →
      ∀ φ : TestSpace U, Tendsto (fun i => kernelAction (B ε) (u i) φ) atTop (𝓝 (T w φ)))
    (ir : RightRegular J s (s-N) u) (il : LeftRegular μ J s (s-N) u)
    (ur : RightRegular G (s-1/2) (s-1/2-N) u) (ul : LeftRegular μ G (s-1/2) (s-1/2-N) u)
    (qr : RightRegular G s (s-N) q) (ql : LeftRegular μ G (s-1/2) (s-1/2-N) q) :
    UniformL2 w B := by
  have hq' := weak_output hQ ho hu
  have sq := support_output hQ ho su
  obtain ⟨X,hX⟩ := pairing_bound oE h rfl (by ring) hu hu su su ir il
  obtain ⟨Y,hY⟩ := pairing_bound oR h (by ring) (by ring) hu hu su su ur ul
  obtain ⟨Z,hZ⟩ := pairing_bound oS h (by ring) (by ring) hu hq' su sq ur ql
  obtain ⟨P,a,hp,dp,ha,hra⟩ := qr
  obtain ⟨V,hV⟩ := localized_square oD h hq' sq hp dp ha hra
  apply uniform_of_approximation h hq oB.2.1 hi w (2*X + 2*Y + 4*Z + 4*V)
  intro ε he
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  obtain ⟨T,hT⟩ := (LocalMapping.mapping (oB.2.2.2 ε he').1).1
  obtain ⟨_,_,Tb,_,hb,_⟩ := actions (oB.2.2.2 ε he').1
  obtain ⟨_,_,Td,_,hd,_⟩ := actions (oD.2.2.2 ε he').1
  refine ⟨T,hT,u,q,fun j => Tb (u j),fun j => Td (q j),fun φ => ?_,?_⟩
  · simpa only [hb.1] using hlim ε he T hT φ
  filter_upwards [hX ε he,hY ε he,hZ ε he,hV ε he] with j hx hy hz hv
  refine ⟨ho j,hb.1 _,hd.1 _,?_⟩
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hx (by norm_num))
    (mul_le_mul_of_nonneg_left hy (by norm_num)))
    (mul_le_mul_of_nonneg_left hz (by norm_num)))
    (mul_le_mul_of_nonneg_left (hv _ (hd.1 _)) (by norm_num))
open private jetBound from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
open private weight wave from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
open P102.U4 (coordinateSupSeminorm smoothCutoffStage FixedSupport)
open JointAnalysis.AN11.Expected (momentWave)
private def extendTest (χ : TestSpace U) : TestSpace (⊤ : Opens (E n)) :=
  ⟨χ,χ.contDiff,χ.hasCompactSupport,subset_univ _⟩

private def waveStage (χ : TestSpace U) (ξ : E n) :
    FixedSupport n ℂ ⟨tsupport χ,χ.hasCompactSupport⟩ :=
  smoothCutoffStage (extendTest χ) (momentWave [] (frequencyScale n ξ))

private lemma waveStage_eq (χ : TestSpace U) (ξ x : E n) :
    waveStage χ ξ x = Complex.exp (-Complex.I * (dot x ξ : ℂ)) * χ x := by
  rw [← wave]
  change 1 * _ * χ x = _
  rw [one_mul]
  rfl

private lemma wavePair {χ u : TestSpace U}
    (h : ∀ x ∈ tsupport u, χ x = 1) (ξ : E n) :
    fourier u ξ = testPairing u (waveStage χ ξ) := by
  apply integral_congr_ae
  filter_upwards with x
  rw [waveStage_eq]
  by_cases hx : x ∈ tsupport u
  · rw [h x hx,mul_one,mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem weak_fourier {u : ℕ → TestSpace U} (hu : WeakBounds u) (hs : CommonSupport u) :
    ∃ m : ℕ, ∃ C : ℝ, ∀ i ξ, ‖fourier (u i) ξ‖ ≤ C * rho ξ ^ (m:ℝ) := by
  obtain ⟨X,hU,hX,hs⟩ := hs
  obtain ⟨χ,hχ⟩ := compact_cutoff hX hU
  let K : Compacts (E n) := ⟨tsupport χ,χ.hasCompactSupport⟩
  obtain ⟨m,A,hA,h⟩ := weak_order hu K χ.tsupport_subset
  obtain ⟨B,hB,hb⟩ := jetBound (extendTest χ) m []
  refine ⟨m,A*B*(1 + ‖(2 * Real.pi)⁻¹‖)^m,fun i ξ => ?_⟩
  have eq := wavePair (χ := χ) (u := u i) (fun _ hx => (hχ _ (hs i hx)).self_of_nhds) ξ
  rw [eq,Real.rpow_natCast]
  apply (h i (waveStage χ ξ)).trans
  have e : coordinateSupSeminorm ℂ K m (waveStage χ ξ) ≤ B * (1 + ‖frequencyScale n ξ‖)^m :=
    (P102.U4.FiniteJets.coordinateSupSeminorm_le_jet_norm ℂ K m (waveStage χ ξ)).trans
      (hb (frequencyScale n ξ))
  rw [mul_assoc (A*B),← mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (weight ξ) m) hB)) hA

open SobolevCore
open scoped InnerProductSpace

private lemma testNorm_integral (r : ℝ) (u : TestSpace U) :
    testNorm r u = factor n * Real.sqrt (∫ ξ, ‖sobolevWeight r (fourier u) ξ‖^2) := by
  rw [testNorm_eq]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg (J r (asSchwartz u))),
    norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  congr 1
  apply integral_congr_ae
  have h := ae_J r (asSchwartz u)
  rw [TemperedTransform.forward_apply] at h
  filter_upwards [h] with x hx
  rw [hx,← norm_sq_eq_re_inner]
  rfl

theorem weak_null_negative {u : ℕ → TestSpace U} (hs : CommonSupport u)
    (ht : ∀ φ : TestSpace U, Tendsto (fun j => testPairing (u j) φ) atTop (𝓝 0)) :
    ∃ L : ℝ, ∀ r ≤ L, Tendsto (fun j => testNorm r (u j)) atTop (𝓝 0) := by
  have hu : WeakBounds u := fun φ => (ht φ).norm.bddAbove_range
  obtain ⟨m,C,hC⟩ := weak_fourier hu hs
  obtain ⟨X,hU,hX,h⟩ := hs
  obtain ⟨χ,hχ⟩ := compact_cutoff hX hU
  have hf (ξ : E n) : Tendsto (fun j => fourier (u j) ξ) atTop (𝓝 0) := by
    let φ := P102.U4.stageInclusion ℂ χ.tsupport_subset (waveStage χ ξ)
    exact (ht φ).congr' (Eventually.of_forall fun j =>
      (wavePair (χ := χ) (u := u j) (fun _ hx => (hχ _ (h j hx)).self_of_nhds) ξ).symm)
  refine ⟨-((m:ℝ)+n/2+1),fun r hr => ?_⟩
  let f (ξ : E n) := (C : ℂ) * (rho ξ ^ (m:ℝ) : ℝ)
  have hpn (ξ : E n) : 0 < rho ξ := by unfold rho; positivity
  have ef (ξ : E n) : ‖f ξ‖ = |C| * rho ξ ^ (m:ℝ) := by
    rw [show f ξ = _ from rfl,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (hpn ξ).le _)]
  have hm : MemLp (sobolevWeight r f) 2 volume := by
    have hc : Continuous f := by
      unfold f rho
      simp_rw [Real.rpow_natCast]
      fun_prop
    have hz := CompactOrder.weightedMemLp (M := m) (C := |C|) (N := -r) hc
      (fun ξ => (ef ξ).le) (by linarith)
    rw [neg_neg] at hz
    exact hz
  let F (j : ℕ) (ξ : E n) := ‖sobolevWeight r (fourier (u j)) ξ‖^2
  have hl : Tendsto (fun j => ∫ ξ, F j ξ) atTop (𝓝 0) := by
    rw [← integral_zero (α := E n) (μ := volume) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence
      (fun ξ => ‖sobolevWeight r f ξ‖^2) ?_
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm) ?_ ?_
    · intro j
      have hj := (FourierScale.l1 (u j) ((u j).continuous.integrable_of_hasCompactSupport
        (u j).hasCompactSupport)).1
      have hc : Continuous (sobolevWeight r (fourier (u j))) :=
        Continuous.smul (Continuous.rpow_const (by unfold rho; fun_prop)
          (fun x => Or.inl (hpn x).ne')) hj
      exact (hc.norm.pow 2).aestronglyMeasurable
    · intro j
      filter_upwards with ξ
      unfold F sobolevWeight
      rw [Real.norm_of_nonneg (sq_nonneg _),norm_smul,norm_smul,ef]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((hC j ξ).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg (hpn ξ).le _))) (norm_nonneg _)) _
    · filter_upwards with ξ
      simpa [F,sobolevWeight] using (((hf ξ).const_smul (rho ξ ^ r)).norm.pow 2)
  simp_rw [testNorm_integral]
  simpa [F] using hl.sqrt.const_mul (factor n)

open private coord from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private eval_cont from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
open private onto from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity

lemma testNorm_mono {r s : ℝ} (h : r ≤ s) (u : TestSpace U) :
    testNorm r u ≤ testNorm s u := by
  rw [testNorm_eq,testNorm_eq]
  apply mul_le_mul_of_nonneg_left _ (pos n).le
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ae_J r (asSchwartz u),ae_J s (asSchwartz u)] with ξ hr hs
  rw [hr,hs,sobolevWeight,sobolevWeight,norm_smul,norm_smul,
    Real.norm_of_nonneg (by unfold rho; positivity : 0 ≤ rho ξ ^ r),
    Real.norm_of_nonneg (by unfold rho; positivity : 0 ≤ rho ξ ^ s)]
  have hρ : 1 ≤ rho ξ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ‖])
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hρ h) (norm_nonneg _)

lemma testNorm_sub (s : ℝ) (u v : TestSpace U) :
    testNorm s u ≤ testNorm s (u-v) + testNorm s v := by
  have he : asSchwartz (u-v) = asSchwartz u - asSchwartz v := by ext x; rfl
  rw [testNorm_eq,testNorm_eq,testNorm_eq,he,map_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (pos n).le

lemma approximable_of_comparison {s : ℝ} {u v : ℕ → TestSpace U}
    (su : CommonSupport u) (sv : CommonSupport v)
    (ht : ∀ φ : TestSpace U, Tendsto (fun i => testPairing (u i - v i) φ) atTop (𝓝 0))
    {M : ℝ} (hv : ∀ i, testNorm s (v i) ≤ M) :
    ∃ L : ℝ, ∀ k ≤ L, Approximable s k u := by
  obtain ⟨L,hL⟩ := weak_null_negative (support_sub su sv) ht
  refine ⟨min L s,fun k hk => ?_⟩
  obtain ⟨B,hB⟩ := (hL k ((le_min_iff.mp hk).1)).bddAbove_range
  have hM := (testNorm_nonneg _ _).trans (hv 0)
  refine ⟨v,max B 0 + M,by positivity,fun j => ?_,hL k (le_min_iff.mp hk).1⟩
  have e := (testNorm_mono (le_min_iff.mp hk).2 (v j)).trans (hv j)
  exact ⟨(hv j).trans (le_add_of_nonneg_left (le_max_right _ _)),
    e.trans (le_add_of_nonneg_left (le_max_right _ _)),
    (testNorm_sub k (u j) (v j)).trans
      (add_le_add ((hB ⟨j,rfl⟩).trans (le_max_left _ _)) e)⟩

lemma sobolev_approximation {s : ℝ} (w : SobolevSpace n s) :
    ∃ u : ℕ → TestSpace (⊤ : Opens (E n)), ∃ M : ℝ,
      (∀ i, testNorm s (u i) ≤ M) ∧
      ∀ ψ : SchwartzTests n, Tendsto (fun i => testPairing (u i) ψ) atTop (𝓝 (w.val ψ)) := by
  let F (v : TestSpace (⊤ : Opens (E n))) := factor n • J s (asSchwartz v)
  have hd₀ : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hj : DenseRange (@J n s) := hd₀.comp (onto s).denseRange
    (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous
  have hs : DenseRange (fun g : Hilbert n => factor n • g) :=
    Function.Surjective.denseRange (fun g => ⟨(factor n)⁻¹ • g,smul_inv_smul₀ (pos n).ne' _⟩)
  have hd : DenseRange F := hs.comp (hj.comp (P102.U4.testToSchwartz_denseRange n ℂ)
    (J s).continuous) (by fun_prop)
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (hd ((coord s).symm w))
  choose u heq using ha
  have hu : Tendsto (fun i => F (u i)) atTop (𝓝 ((coord s).symm w)) := ht.congr fun i => (heq i).symm
  obtain ⟨M,hM⟩ := hu.norm.bddAbove_range
  refine ⟨u,M,fun i => ?_,fun ψ => ?_⟩
  · have e : ‖F (u i)‖ ≤ M := hM ⟨i,rfl⟩
    unfold F at e
    rwa [norm_smul (factor n) _,Real.norm_of_nonneg (pos n).le,← testNorm_eq] at e
  · have e := ((eval_cont s ψ).tendsto _).comp hu
    simp only [Equiv.apply_symm_apply] at e
    apply e.congr
    intro i
    obtain ⟨a,ha,hr⟩ := SobolevDensity.inclusion n s (asSchwartz (u i))
    let b : SobolevSpace n s := ⟨a,_,hr⟩
    have he : (coord s).symm b = F (u i) := by
      rw [coord_eq (u := b) hr]
      apply congrArg (fun g : Hilbert n => factor n • g)
      exact Lp.ext (hr.1.coeFn_toLp.trans (ae_J _ _).symm)
    change (coord s (F (u i))).val ψ = _
    rw [← he,Equiv.apply_symm_apply]
    exact ha ψ

lemma approximate_cut (χ : TestSpace U) {s : ℝ} (w : SobolevSpace n s) :
    ∃ v : ℕ → TestSpace U, CommonSupport v ∧ (∃ M : ℝ, ∀ i, testNorm s (v i) ≤ M) ∧
      ∀ φ : TestSpace U, Tendsto (fun i => testPairing (v i) φ) atTop
        (𝓝 (w.val (asSchwartz (timesTest χ φ)))) := by
  obtain ⟨a,M,ha,ht⟩ := sobolev_approximation w
  let v (i : ℕ) := P102.U4.coefficientTestProduct ⟨a i,(a i).contDiff.contDiffOn⟩ χ
  obtain ⟨B,hB,h⟩ := cutoff_test_bound (extendTest χ) s
  refine ⟨v,⟨_,χ.tsupport_subset,χ.hasCompactSupport,fun i => tsupport_mul_subset_right⟩,
    ⟨B*M,fun i => ?_⟩,fun φ => ?_⟩
  · have e : extendTest (v i) = timesTest (extendTest χ) (a i) := by
      apply TestFunction.ext
      intro x
      exact mul_comm _ _
    change testNorm s (extendTest (v i)) ≤ _
    rw [e]
    exact (h _).trans (mul_le_mul_of_nonneg_left (ha i) hB)
  · apply (ht (asSchwartz (timesTest χ φ))).congr
    intro i
    apply integral_congr_ae
    filter_upwards with x
    exact (mul_assoc (a i x) (χ x) (φ x)).symm

theorem approximable_of_sobolev {u : ℕ → TestSpace U} (su : CommonSupport u)
    {s : ℝ} (w : SobolevSpace n s) (χ : TestSpace U)
    (ht : ∀ φ : TestSpace U, Tendsto (fun i => testPairing (u i) φ) atTop
      (𝓝 (w.val (asSchwartz (timesTest χ φ))))) :
    ∃ L : ℝ, ∀ k ≤ L, Approximable s k u := by
  obtain ⟨v,sv,⟨M,hM⟩,hv⟩ := approximate_cut χ w
  refine approximable_of_comparison su sv (fun φ => ?_) hM
  have t := (ht φ).sub (hv φ)
  rw [sub_self] at t
  apply t.congr
  intro j
  rw [← pair_apply,← pair_apply,← pair_apply,map_sub]
open private pair_comm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

abbrev Seq (U : Opens (E n)) := ℕ → TestSpace U

def ConvergesOn (w : DistributionSpace U) (u : Seq U) (C : Set (E n)) :=
  ∀ φ : TestSpace U, tsupport φ ⊆ C →
    Tendsto (fun i => testPairing (u i) φ) atTop (𝓝 (w φ))

def AgreesOn (u v : Seq U) (C : Set (E n)) :=
  ∀ i (φ : TestSpace U), tsupport φ ⊆ C → testPairing (u i) φ = testPairing (v i) φ

/-- The gain threshold depends on finitely localized data. After choosing
the gain, the approximations may still be changed outside that compact. -/
def LocalGain (w : DistributionSpace U) (p : ℕ → Seq U → Prop) :=
  ∃ C ⊆ (U : Set (E n)), IsCompact C ∧ ∀ u, CommonSupport u → ConvergesOn w u C →
    ∀ᶠ N in atTop, ∀ v, AgreesOn u v C → p N v

lemma LocalGain.and {w : DistributionSpace U} {p q : ℕ → Seq U → Prop}
    (hp : LocalGain w p) (hq : LocalGain w q) : LocalGain w (fun N u => p N u ∧ q N u) := by
  obtain ⟨C,hU,hC,h⟩ := hp
  obtain ⟨D,hV,hD,k⟩ := hq
  refine ⟨C ∪ D,union_subset hU hV,hC.union hD,fun u su hu => ?_⟩
  filter_upwards [h u su (fun φ hφ => hu φ (hφ.trans subset_union_left)),
    k u su (fun φ hφ => hu φ (hφ.trans subset_union_right))] with N hN hN'
  exact fun v hv => ⟨hN v (fun i φ hφ => hv i φ (hφ.trans subset_union_left)),
    hN' v (fun i φ hφ => hv i φ (hφ.trans subset_union_right))⟩

lemma dual_pair {K : Kernel U} {T} (ht : DualAction K T) :
    ∃ S : TestSpace U →L[ℂ] TestSpace U, (∀ u φ, kernelAction K u φ = testPairing u (S φ)) ∧
      ∀ w φ, T w φ = w (S φ) := by
  obtain ⟨S,hS,h⟩ := ht
  refine ⟨S,fun u φ => ?_,h⟩
  rw [hS]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

lemma transpose_cut {K : Kernel U} {S : TestSpace U →L[ℂ] TestSpace U}
    (hs : ∀ u φ, kernelAction K u φ = testPairing u (S φ))
    {C : Set (E n)} {χ : TestSpace U} (hχ : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, χ y = 1) :
    ∀ φ : TestSpace U, (∀ z ∈ kernelSupport K, z.1 ∈ tsupport φ → z.2 ∈ C) →
      tsupport (S φ) ⊆ tsupport χ := by
  intro φ hφ
  have eq : S φ = timesTest χ (S φ) := by
    apply pair_ext
    intro v
    have e : testPairing v (timesTest χ (S φ)) = testPairing (timesTest χ v) (S φ) := by
      apply integral_congr_ae
      filter_upwards with x
      change v x * (χ x * S φ x) = χ x * v x * S φ x
      ring
    rw [pair_comm,pair_apply,pair_comm,pair_apply,e,← hs,← hs]
    apply sub_eq_zero.mp
    unfold kernelAction
    rw [← map_sub]
    apply vanish
    intro z hz
    by_cases hm : z.1 ∈ tsupport φ
    · filter_upwards [continuous_snd.continuousAt.eventually (hχ _ (hφ z hz hm))] with w hw
      change φ w.1 * v w.2 - φ w.1 * (χ w.2 * v w.2) = 0
      change χ w.2 = 1 at hw
      rw [hw,one_mul,sub_self]
    · filter_upwards [continuous_fst.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hm)] with w hw
      change φ w.1 * v w.2 - φ w.1 * (χ w.2 * v w.2) = 0
      change φ w.1 = 0 at hw
      simp [hw]
  rw [eq]
  exact tsupport_mul_subset_left

lemma transpose_support {K : Kernel U} {S : TestSpace U →L[ℂ] TestSpace U}
    (hs : ∀ u φ, kernelAction K u φ = testPairing u (S φ))
    {C : Set (E n)} (hc : IsCompact C) (hU : C ⊆ U) :
    ∃ D ⊆ (U : Set (E n)), IsCompact D ∧ ∀ φ : TestSpace U,
    (∀ z ∈ kernelSupport K, z.1 ∈ tsupport φ → z.2 ∈ C) → tsupport (S φ) ⊆ D := by
  obtain ⟨χ,hχ⟩ := compact_cutoff hc hU
  refine ⟨_,χ.tsupport_subset,χ.hasCompactSupport,transpose_cut hs hχ⟩

lemma LocalGain.pull {w : DistributionSpace U} {p : ℕ → Seq U → Prop}
    {Q : Kernel U} {m : ℝ} (hQ : IsProperPsi m Q) {T} (ht : DualAction Q T)
    (hp : LocalGain (T w) p) :
    LocalGain w fun N u => ∃ q : Seq U, (∀ i, Output Q (u i) (q i)) ∧ p N q := by
  obtain ⟨C,hU,hC,h⟩ := hp
  obtain ⟨S,hs,hT⟩ := dual_pair ht
  obtain ⟨_,_,F,_,hf,_⟩ := actions hQ
  obtain ⟨D,hV,hD,hd⟩ := transpose_support hs (((hQ.2 _ hU hC).1).image continuous_snd)
    (by rintro _ ⟨z,hz,rfl⟩; exact hz.1.1.2)
  have sub (φ : TestSpace U) (hφ : tsupport φ ⊆ C) : tsupport (S φ) ⊆ D :=
    hd φ fun z hz hx => ⟨z,⟨hz,hφ hx⟩,rfl⟩
  have eq (v φ : TestSpace U) : testPairing (F v) φ = testPairing v (S φ) :=
    (hf.1 v φ).symm.trans (hs _ _)
  refine ⟨D,hV,hD,?_⟩
  intro u su hu
  have he : ConvergesOn (T w) (F ∘ u) C := by
    intro φ hφ
    rw [hT]
    exact (hu _ (sub φ hφ)).congr fun i => (eq _ _).symm
  filter_upwards [h (F ∘ u) (support_output hQ (fun i => hf.1 _) su) he] with N hN
  intro v hv
  refine ⟨F ∘ v,fun i => hf.1 _,hN _ ?_⟩
  intro i φ hφ
  exact (eq _ _).trans ((hv _ _ (sub φ hφ)).trans (eq _ _).symm)

lemma approx_local (w : DistributionSpace U) {C : Set (E n)} (hc : IsCompact C) (hu : C ⊆ U) :
    ∃ u : Seq U, CommonSupport u ∧ WeakBounds u ∧ ConvergesOn w u C := by
  obtain ⟨χ,hχ⟩ := compact_cutoff hc hu
  obtain ⟨a,ha⟩ := compact_cutoff (U := U) χ.hasCompactSupport χ.tsupport_subset
  obtain ⟨K,t,ht,hK⟩ := CompactOrder.localized w a
  let W : SobolevSpace n (-(K:ℝ)) := ⟨t,(hK K le_rfl).2⟩
  obtain ⟨u,su,_,h⟩ := approximate_cut χ W
  refine ⟨u,su,fun φ => (h φ).norm.bddAbove_range,fun φ hφ => ?_⟩
  have e : W.val (asSchwartz (timesTest χ φ)) = w φ := by
    refine (ht _).trans (congrArg w ?_)
    apply TestFunction.ext
    intro x
    change χ x * φ x * a x = φ x
    by_cases hx : x ∈ tsupport φ
    · have h1 := (hχ _ (hφ hx)).self_of_nhds
      have h2 := (ha x (subset_tsupport χ (show χ x ≠ 0 by rw [h1]; exact one_ne_zero))).self_of_nhds
      rw [h1,h2,one_mul,mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← e]
  exact h φ

lemma times_pair (χ u φ : TestSpace U) :
    testPairing (timesTest χ u) φ = testPairing u (timesTest χ φ) := by
  apply integral_congr_ae
  filter_upwards with x
  change χ x * u x * φ x = u x * (χ x * φ x)
  ring

lemma sub_pair (u v φ : TestSpace U) :
    testPairing (u - v) φ = testPairing u φ - testPairing v φ := by
  rw [← pair_apply,map_sub,pair_apply,pair_apply]

lemma LocalGain.realize {w : DistributionSpace U} {p : ℕ → Seq U → Prop}
    (hp : LocalGain w p) :
    ∀ᶠ N in atTop, ∀ D ⊆ (U : Set (E n)), IsCompact D →
      ∃ v : Seq U, CommonSupport v ∧ WeakBounds v ∧ ConvergesOn w v D ∧ p N v := by
  obtain ⟨C,hU,hC,h⟩ := hp
  obtain ⟨χ,hχ⟩ := compact_cutoff hC hU
  have sub : C ⊆ tsupport χ := fun x hx => subset_tsupport χ (show χ x ≠ 0 by
    rw [(hχ x hx).self_of_nhds]; exact one_ne_zero)
  obtain ⟨u,su,wu,hu⟩ := approx_local w χ.hasCompactSupport χ.tsupport_subset
  filter_upwards [h u su (fun φ hφ => hu φ (hφ.trans sub))] with N hN
  intro D hV hD
  obtain ⟨b,sb,wb,hb⟩ := approx_local w hD hV
  let a : Seq U := fun i => timesTest χ (b i - u i)
  have sa : CommonSupport a :=
    ⟨_,χ.tsupport_subset,χ.hasCompactSupport,fun i => tsupport_mul_subset_left⟩
  have wa : WeakBounds a := by
    intro φ
    simp only [a,times_pair]
    exact weak_sub wb wu (timesTest χ φ)
  refine ⟨_,support_sub sb sa,weak_sub wb wa,?_,hN _ ?_⟩
  · intro φ hφ
    have t := (hb φ hφ).sub ((hb (timesTest χ φ) (tsupport_mul_subset_right.trans hφ)).sub
      (hu (timesTest χ φ) tsupport_mul_subset_left))
    rw [sub_self,sub_zero] at t
    apply t.congr
    intro i
    simp only [a,sub_pair,times_pair]
  · intro i φ hφ
    have e : timesTest χ φ = φ := by
      apply TestFunction.ext
      intro x
      change χ x * φ x = φ x
      by_cases hx : x ∈ tsupport φ
      · rw [(hχ x (hφ hx)).self_of_nhds,one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [a,sub_pair,times_pair,e,sub_sub_cancel]

def RegularPart (w : DistributionSpace U) (s : ℝ) (P : Kernel U) : Prop :=
  ∃ K : Kernel U, IsProperPsi 0 K ∧ IsCompact (kernelSupport K) ∧
    (∀ u φ, kernelAction P u φ + kernelAction K u φ = testPairing u φ) ∧
    ∃ T, DualAction K T ∧ ∃ f : SobolevSpace n s, ∃ χ : TestSpace U,
      ∀ φ, T w φ = f.val (asSchwartz (timesTest χ φ))

lemma RegularPart.gain {w : DistributionSpace U} {s : ℝ} {P : Kernel U}
    (hr : RegularPart w s P) :
    LocalGain w fun N u => ∃ a : Seq U, (∀ i, Output P (u i) (a i)) ∧
      Approximable s (s-N) (fun i => u i - a i) := by
  obtain ⟨K,hK,hc,hp,T,ht,f,χ,hf⟩ := hr
  obtain ⟨S,hs,hT⟩ := dual_pair ht
  obtain ⟨_,_,F,_,hF,_⟩ := actions hK
  obtain ⟨D,hV,hD,hd⟩ := transpose_support hs (hc.image continuous_snd)
    (by rintro _ ⟨z,hz,rfl⟩; exact hz.1.2)
  have sub (φ : TestSpace U) : tsupport (S φ) ⊆ D :=
    hd φ fun z hz _ => ⟨z,hz,rfl⟩
  refine ⟨D,hV,hD,?_⟩
  intro u su hu
  obtain ⟨L,hL⟩ := approximable_of_sobolev (u := F ∘ u)
    (support_output hK (fun i => hF.1 _) su) f χ (by
      intro φ
      rw [← hf, hT]
      apply (hu _ (sub φ)).congr
      intro i
      exact (hs _ _).symm.trans (hF.1 _ _))
  obtain ⟨M,hM⟩ := exists_nat_gt (s-L)
  filter_upwards [eventually_ge_atTop M] with N hN
  intro v hv
  refine ⟨fun i => v i - F (u i),?_,?_⟩
  · intro i φ
    rw [sub_pair,← hF.1,hs,hv i _ (sub φ),← hs]
    exact eq_sub_iff_add_eq.mpr (hp _ _)
  · simp only [sub_sub_cancel]
    have hm : (M : ℝ) ≤ N := by exact_mod_cast hN
    exact hL _ (by linarith)

def RegularCutoffs (μ : E n → ℝ) (w : DistributionSpace U) (G : Set (Phase n))
    (r l : ℝ) : Prop :=
  (∃ P : Kernel U, IsProperPsi 0 P ∧ Disjoint (kernelMicrosupport P) G ∧ RegularPart w r P) ∧
  ∃ L Ls : Kernel U, IsProperPsi 0 L ∧ Disjoint (kernelMicrosupport L) G ∧
    StarKernel μ L Ls ∧ RegularPart w l Ls

lemma RegularCutoffs.gain {w : DistributionSpace U} {G : Set (Phase n)} {r l : ℝ}
    (hr : RegularCutoffs μ w G r l) :
    LocalGain w fun N u => ∀ H ⊆ G, RightRegular H r (r-N) u ∧ LeftRegular μ H l (l-N) u := by
  obtain ⟨⟨P,hp,dp,pr⟩,L,Ls,hl,dl,ha,pl⟩ := hr
  obtain ⟨D,hV,hD,hd⟩ := pr.gain.and pl.gain
  refine ⟨D,hV,hD,fun u su hu => ?_⟩
  filter_upwards [hd u su hu] with N hN
  intro v hv H hH
  obtain ⟨⟨a,ea,ra⟩,b,eb,rb⟩ := hN v hv
  exact ⟨⟨P,a,hp,dp.mono_right hH,ea,ra⟩,⟨L,Ls,b,hl,dl.mono_right hH,ha,eb,rb⟩⟩

theorem uniform_of_regular_parts (h : Density U μ) {Q Qstar : Kernel U} (hQ : IsProperPsi 1 Q)
    (hq : StarKernel μ Q Qstar) {T} (ht : DualAction Q T)
    {w : DistributionSpace U} {G₀ J₀ : Set (Phase n)} {s : ℝ}
    (incoming : RegularCutoffs μ w J₀ s s)
    (tube : RegularCutoffs μ w G₀ (s-1/2) (s-1/2))
    (source : RegularCutoffs μ (T w) G₀ s (s-1/2)) :
    ∀ᶠ N : ℕ in atTop, ∀ {G J : Set (Phase n)}, G ⊆ G₀ → J ⊆ J₀ →
    ∀ {A B D Err R S : ℝ → Kernel U} {pB pD pE pR pS : ℝ → Sym n},
    Order s N G B pB → Order s N G D pD →
    Order (2*s) (2*(N:ℝ)) J Err pE →
    Order (2*s-1) (2*(N:ℝ)) G R pR → Order (2*s-1) (2*(N:ℝ)) G S pS →
    (∀ ε ∈ Icc (0:ℝ) 1, Identities μ Q Qstar (A ε) (B ε) (D ε) (Err ε) (R ε) (S ε)) →
    UniformL2 w B := by
  filter_upwards [((incoming.gain.and tube.gain).and
    (LocalGain.pull hQ ht source.gain)).realize] with N hN
  intro G J hG hJ A B D Err R S pB pD pE pR pS oB oD oE oR oS hi
  obtain ⟨C,hU,hC,hc⟩ := oB.2.1.1
  obtain ⟨χ,hχ⟩ := compact_cutoff hC hU
  obtain ⟨u,su,hu,he,⟨ir,ur⟩,q,ho,qr⟩ := hN _ χ.tsupport_subset χ.hasCompactSupport
  exact bound_of_cutoffs h hQ hq oB oD oE oR oS hi hu su ho (by
    intro ε hε V hv φ
    obtain ⟨Z,hZ,e⟩ := dual_pair hv
    rw [e]
    apply (he _ (transpose_cut hZ hχ φ (fun z hz _ =>
      ((hc ε ⟨hε.1.le,hε.2⟩).1 hz).2))).congr
    exact fun i => (hZ _ _).symm)
    (ir J hJ).1 (ir J hJ).2 (ur G hG).1 (ur G hG).2 (qr G hG).1 (qr G hG).2

section Shrink
variable {q c : Phase n → ℝ} {W : Set (Phase n)} {V I V' I' : Set (Box n)}
  {F : Phase n → Box n} {u v : ℝ} {y : Trans n} {k : Cuts n}

lemma restrict_box (h : HamiltonFlowBox U q W V F) (hv : IsOpen V') (hs : V' ⊆ V) :
    HamiltonFlowBox U q (W ∩ F ⁻¹' V') V' F := by
  obtain ⟨⟨hw,hu,hcone⟩,_,⟨hq,hh⟩,hf,_,he,hd,G,hG,hg,hi⟩ := h
  refine ⟨⟨hf.continuousOn.isOpen_inter_preimage hw hv, inter_subset_left.trans hu, ?_⟩,
    hv, ⟨hq.mono inter_subset_left,fun z hz => hh z hz.1⟩,hf.mono inter_subset_left,
    fun _ hz => hz.2,fun z hz => he z hz.1,fun z hz => hd z hz.1,G,hG.mono hs,?_,
    fun z hz => hi z hz.1⟩
  · intro z hz r hr
    exact ⟨hcone z hz.1 r hr,show F _ ∈ V' by rw [he z hz.1 r hr]; exact hz.2⟩
  · intro x hx
    obtain ⟨hw',hn,he'⟩ := hg x (hs hx)
    exact ⟨⟨hw',show F (G x) ∈ V' from he'.symm ▸ hx⟩,hn,he'⟩

lemma outside_product (hg : Good k V I u v y) (x : Box n)
    (hx : x ∉ Icc k.left k.right ×ˢ tsupport k.side) :
    k.inc x.1 = 0 ∨ k.dec x.1 = 0 ∨ k.side x.2 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,_,_,_,hr,_⟩ := hg
  by_cases h : x.1 ≤ k.left
  · exact .inl (hl _ h)
  by_cases h' : k.right ≤ x.1
  · exact .inr (.inl (hr _ h'))
  exact .inr (.inr (image_eq_zero_of_notMem_tsupport
    (fun hm => hx ⟨⟨le_of_not_ge h,le_of_not_ge h'⟩,hm⟩)))

lemma extend_symbols {s L : ℝ} {N : ℕ} {a b d e : ℝ → Phase n → ℝ}
    (h : HamiltonFlowBox U q W V F) (hv : V' ⊆ V) (hi : I' ⊆ I)
    (hs : Symbols q c (W ∩ F ⁻¹' V') V' I' F u v y s N k L a b d e) :
    Symbols q c W V I F u v y s N k L a b d e := by
  obtain ⟨hg,hL,ha,hb,hd,he,hz,δ,hδ,hb0⟩ := hs
  obtain ⟨hl,ht,hu,hr,ho,hy,hone,hc,hsub,hin,tail⟩ := hg
  have hg' : Good k V' I' u v y := ⟨hl,ht,hu,hr,ho,hy,hone,hc,hsub,hin,tail⟩
  refine ⟨⟨hl,ht,hu,hr,ho,hy,hone,hc,hsub.trans hv,hin.trans hi,tail⟩,
    hL,ha,hb,hd,he,?_,δ,hδ,?_⟩
  · intro ε hε z
    refine ⟨fun hm => (hz ε hε z).1 (fun hz' => hm hz'.1),?_,(hz ε hε z).2.2⟩
    intro hw
    by_cases hm : F z ∈ V'
    · exact (hz ε hε z).2.1 ⟨hw,hm⟩
    have hout : F z ∉ Icc k.left k.right ×ˢ tsupport k.side := fun hx => hm (hsub hx)
    have hn : a ε =ᶠ[𝓝 z] fun _ => 0 := by
      have hf := h.2.2.2.1.continuousOn.continuousAt (h.1.1.mem_nhds hw)
      filter_upwards [hf.eventually ((isClosed_Icc.prod (isClosed_tsupport k.side)).isOpen_compl.mem_nhds hout)]
        with x hx
      by_cases hx' : x ∈ W ∩ F ⁻¹' V'
      · have eq := ((hz ε hε x).2.1 hx').2.1
        rcases outside_product hg' (F x) hx with h0|h0|h0 <;> simp [eq,h0]
      exact ((hz ε hε x).1 hx').1
    obtain ⟨a0,b0,d0,e0⟩ := (hz ε hε z).1 (fun hx => hm hx.2)
    have h0 : hamiltonAction q (a ε) z = 0 := by
      unfold hamiltonAction
      rw [hn.fderiv_eq, fderiv_const_apply]
      rfl
    refine ⟨fun hx => (hout hx.1).elim,?_⟩
    rcases outside_product hg' (F z) hout with g|g|g <;> simp [a0,b0,d0,e0,g,h0]
  · intro z hw hx
    apply hb0 z ⟨hw,hsub ⟨⟨(hl.trans hx.1.1).le,(hx.1.2.trans hr).le⟩,?_⟩⟩ hx
    exact subset_tsupport k.side (show k.side (F z).2 ≠ 0 by rw [hone _ hx.2]; exact one_ne_zero)

end Shrink

/-- A fixed region of regularity can be used whenever its normalized
directions are contained in a compact set of regular directions. -/
def CompactCutoffProperty (U : Opens (E n)) : Prop :=
  ∀ {μ : E n → ℝ}, Density U μ → ∀ (w : DistributionSpace U) (s l : ℝ), l ≤ s →
    ∀ (D : Set (Phase n)), IsCompact D → D ⊆ puncturedChart U →
    (∀ z ∈ D, ‖z.2‖ = 1) → microlocallySobolevOn s w D →
    RegularCutoffs μ w (puncturedChart U ∩ cosphereProjection ⁻¹' D) s l

theorem bound_of_compact_cutoffs
    (cut : ∀ {n : ℕ} {U : Opens (E n)}, CompactCutoffProperty U)
    (square : CommutatorSquare.Expected.construct) : Expected.bound := by
  intro n U Q Qstar μ q c W V I F u v y hq hbox huv hseg hi hy T ht s w hsrc htube hin
  obtain ⟨C,hC,hseg',hCV⟩ := exists_compact_between
    (isCompact_Icc.image (show Continuous (fun t : ℝ => (t,y)) from
      continuous_id.prodMk continuous_const)) hbox.2.1 (by
        rintro _ ⟨t,ht',rfl⟩
        exact hseg t ht')
  have hsegC (t) (ht' : t ∈ Icc u v) : (t,y) ∈ interior C := hseg' ⟨t,ht',rfl⟩
  obtain ⟨D,hD,hy',hDI⟩ := exists_compact_between (isCompact_singleton (x := (u,y)))
    (hi.inter (isOpen_interior (s := C))) (singleton_subset_iff.mpr
      ⟨hy,hsegC _ ⟨le_rfl,huv⟩⟩)
  have hDC : D ⊆ interior C := hDI.trans inter_subset_right
  have hDV := hDC.trans (interior_subset.trans hCV)
  obtain ⟨G,hG,hg,he⟩ := hbox.2.2.2.2.2.2.2
  have sub {X : Set (Box n)} (hx : X ⊆ V) : G '' X ⊆ puncturedChart U := by
    rintro _ ⟨x,hx',rfl⟩
    exact hbox.1.2.1 (hg _ (hx hx')).1
  have unit {X : Set (Box n)} (hx : X ⊆ V) : ∀ z ∈ G '' X, ‖z.2‖ = 1 := by
    rintro _ ⟨x,hx',rfl⟩
    exact (hg _ (hx hx')).2.1
  have c₁ := cut hq.1 w s s le_rfl _ (hD.image_of_continuousOn (hG.continuousOn.mono hDV))
    (sub hDV) (unit hDV) (by
      rintro _ ⟨x,hx,rfl⟩
      exact hin _ ⟨(hg x (hDV hx)).1,show F (G x) ∈ I by
        rw [(hg x (hDV hx)).2.2]; exact (hDI hx).1⟩)
  have hc := hC.image_of_continuousOn (hG.continuousOn.mono hCV)
  have c₂ := cut hq.1 w (s-1/2) (s-1/2) le_rfl _ hc (sub hCV) (unit hCV) (by
    rintro _ ⟨x,hx,rfl⟩
    exact htube _ (hg x (hCV hx)).1)
  have c₃ := cut hq.1 (T w) s (s-1/2) (by linarith) _ hc (sub hCV) (unit hCV) (by
    rintro _ ⟨x,hx,rfl⟩
    exact hsrc _ (hg x (hCV hx)).1)
  obtain ⟨N,hN⟩ := (uniform_of_regular_parts hq.1 hq.2.1 hq.2.2.1 ht c₁ c₂ c₃).exists
  have hV := interior_subset.trans hCV
  obtain ⟨k,L,a,b,d,e,hs,hr⟩ := square hq (restrict_box hbox isOpen_interior hV)
    huv hsegC isOpen_interior (singleton_subset_iff.mp hy') s N
  refine ⟨N,k,L,a,b,d,e,extend_symbols hbox hV
    (interior_subset.trans (hDI.trans inter_subset_left)) hs,?_⟩
  have H := hs.1.2.2.2.2.2.2.2.2.1
  have J := incoming_subset hs.1
  have eq {X : Set (Box n)} (hx : X ⊆ interior C) :
      (W ∩ F ⁻¹' interior C) ∩ F ⁻¹' X = W ∩ F ⁻¹' X :=
    Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hx h.2⟩,h.2⟩⟩
  unfold Result at hr
  dsimp only at hr ⊢
  rw [eq H,eq (J.trans (interior_subset.trans hDC))] at hr
  obtain ⟨A,B,D',E',R,S,hA,hB,hD',hE,⟨pR,oR⟩,⟨pS,oS⟩,hh,hid⟩ := hr
  refine ⟨A,B,D',E',R,S,hA,hB,hD',hE,⟨_,oR⟩,⟨_,oS⟩,hh,hid,?_⟩
  obtain ⟨_,oB,_⟩ := hB
  obtain ⟨_,oD,_⟩ := hD'
  obtain ⟨_,oE,_⟩ := hE
  apply hN _ _ oB oD oE oR oS hid
  · exact fun z hz => ⟨hbox.1.2.1 hz.1,F z,interior_subset (H hz.2),he z hz.1⟩
  · exact fun z hz => ⟨hbox.1.2.1 hz.1,F z,interior_subset (J hz.2),he z hz.1⟩

open AmplitudeReduction ProperAction

lemma zero_partials {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℂ} {x : V} (h : ∀ᶠ y in 𝓝 x, f y = 0) (l : List V) :
    partials l f x = 0 := by
  induction l generalizing x with
  | nil => exact h.self_of_nhds
  | cons v l ih =>
    have e : partials l f =ᶠ[𝓝 x] fun _ => 0 := h.eventually_nhds.mono fun _ hy => ih hy
    change fderiv ℝ (partials l f) x v = 0
    rw [e.fderiv_eq]
    simp

lemma equal_partials {a b : Sym n} {z : Phase n} (he : a =ᶠ[𝓝 z] b)
    (l : List (Phase n)) : partials l a z = partials l b z := by
  induction l generalizing z with
  | nil => exact he.self_of_nhds
  | cons v l ih =>
    have e : partials l a =ᶠ[𝓝 z] partials l b :=
      he.eventuallyEq_nhds.mono fun _ hw => ih hw
    change fderiv ℝ (partials l a) z v = fderiv ℝ (partials l b) z v
    rw [e.fderiv_eq]

lemma rapid_of_expansion {a : Sym n} {G : Set (Phase n)}
    (ha : IsSymbol U 0 a) (hg : OpenCone U G)
    (hex : ∀ N : ℕ, 0 < N → ∃ b : Sym n, IsSymbol U (0-N) b ∧
      ∀ z ∈ G, 2 < ‖z.2‖ → a z = b z) : RapidOnCone U G a := by
  refine ⟨⟨0,ha⟩,hg,?_⟩
  intro s hs X D hX _ _ hsub α β
  by_cases hd : D.Nonempty
  case neg =>
    exact ⟨0,le_rfl,fun x _ dir hdir => (hd ⟨dir,hdir⟩).elim⟩
  have hu : X ⊆ U := fun x hx => (hg.2 (x,hd.choose) (hsub ⟨hx,hd.choose_spec⟩)).1
  obtain ⟨N,hN⟩ := exists_nat_gt (-s)
  obtain ⟨b,hb,eq⟩ := hex N (by exact_mod_cast (show (0:ℝ) < N by linarith))
  obtain ⟨A,hA,ea⟩ := ha.2.2 X hu hX α β
  obtain ⟨B,hB,eb⟩ := hb.2.2 X hu hX α β
  refine ⟨max (A * 3^(-s)) B,hB.trans (le_max_right _ _),?_⟩
  intro x hx dir hdir t ht
  let ξ := t • dir
  have hr : 1 ≤ rho ξ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ‖])
  have hp : 0 < rho ξ := by linarith
  by_cases h : 2 < ‖ξ‖
  · have he : a =ᶠ[𝓝 (x,ξ)] b := by
      filter_upwards [hg.1.eventually_mem ((hg.2 (x,dir) (hsub ⟨hx,hdir⟩)).2.2 t ht),
        (isOpen_lt continuous_const continuous_snd.norm).eventually_mem
          (show (x,ξ) ∈ {z : Phase n | 2 < ‖z.2‖} from h)] with w hw hw'
      exact eq _ hw hw'
    have em : mixed α β a (x,ξ) = mixed α β b (x,ξ) := equal_partials he _
    rw [show t • dir = ξ from rfl,em]
    exact (eb _ hx _).trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) (by positivity) (by positivity))
  · have hr' : rho ξ ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      nlinarith [norm_nonneg ξ,le_of_not_gt h]⟩
    apply (ea _ hx ξ).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hp.le hr' (neg_nonneg.mpr hs.le)) (by positivity))
    rw [← Real.rpow_add hp]
    apply le_of_eq
    congr 1
    ring

lemma psi_left {a : Sym n} {P : Kernel U} (ha : HasLeftSymbol 0 P a) : IsPsi 0 P := by
  refine ⟨?_,fun _ hx => Commutator.localRealize ha hx⟩
  obtain ⟨hs,A,hA,g,hg,eg⟩ := ha
  obtain ⟨f,hf,ef,_⟩ := KernelLimit.regular (KernelLimit.leftAmplitude hs) hA
  have hg' := hg.mono (show KernelLimit.offDiag U ⊆ kernelDomain U from fun _ hz => hz.1)
  refine ⟨g+f,hg'.add hf,fun φ hφ => ?_⟩
  rw [Composition.pairing_add (KernelLimit.open_offDiag U) hg' hf φ hφ,← eg,← ef φ hφ]
  exact (sub_add_cancel (P φ) (A φ)).symm

lemma reverse_star {P L : Kernel U} (hd : Density U μ) (h : StarKernel μ P L) :
    StarKernel μ L P := by
  intro φ
  obtain ⟨ψ,eψ,_⟩ := star_test hd φ
  obtain ⟨τ,eτ,hτ⟩ := h ψ
  have eq : τ = φ := by
    apply TestFunction.ext
    intro z
    by_cases hz : z ∈ kernelDomain U
    · rw [eτ z hz,eψ,ratio]
      have ha := Complex.ofReal_ne_zero.mpr (hd.2 _ hz.1).ne'
      have hb := Complex.ofReal_ne_zero.mpr (hd.2 _ hz.2).ne'
      simp only [Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,map_mul,map_div₀,
        Complex.conj_ofReal,starRingEnd_self_apply]
      field_simp
    exact (image_eq_zero_of_notMem_tsupport (fun hx => hz (τ.tsupport_subset hx))).trans
      (image_eq_zero_of_notMem_tsupport (fun hx => hz (φ.tsupport_subset hx))).symm
  exact ⟨ψ,fun z _ => eψ z,by rw [hτ,eq,starRingEnd_self_apply]⟩

lemma complement_pair {P : Kernel U} {a : Sym n} {G : Set (Phase n)}
    (hd : Density U μ) (hp : ProperlySupported P) (ha : HasLeftSymbol 0 P a)
    (hg : OpenCone U G) (hz : ∀ z ∈ G, 2 < ‖z.2‖ → a z = 0) :
    IsProperPsi 0 P ∧ Disjoint (kernelMicrosupport P) G ∧
      ∃ L, IsProperPsi 0 L ∧ Disjoint (kernelMicrosupport L) G ∧ StarKernel μ L P := by
  obtain ⟨L,b,hstar,hl,hb,hex,_⟩ := Adjoint.weighted hd hp ha
  refine ⟨⟨psi_left ha,hp⟩,Set.disjoint_left.mpr ?_,L,⟨psi_left hb,hl⟩,
    Set.disjoint_left.mpr ?_,reverse_star hd hstar⟩
  · intro z hm hmem
    apply hm.2.2
    refine ⟨U,0,a,G,⟨P,⟨le_rfl,fun _ => rfl⟩,ha⟩,hmem,rapid_of_expansion ha.1 hg ?_⟩
    intro N _
    exact ⟨0,⟨U.isOpen,contDiffOn_const,fun _ _ _ _ _ =>
      ⟨0,le_rfl,fun _ _ _ => by
        unfold mixed
        rw [zero_partials (f := (0 : Sym n)) (Eventually.of_forall (fun _ => rfl)),
          norm_zero,zero_mul]⟩⟩,hz⟩
  · intro z hm hmem
    apply hm.2.2
    refine ⟨U,0,b,G,⟨L,⟨le_rfl,fun _ => rfl⟩,hb⟩,hmem,rapid_of_expansion hb.1 hg ?_⟩
    intro N hN
    refine ⟨_,hex N hN,?_⟩
    intro w hw hr
    rw [Pi.sub_apply,Finset.sum_apply,Finset.sum_eq_zero,sub_zero]
    intro α _
    have eq : ∀ᶠ v in 𝓝 (w.1,w.1,w.2), rightStar μ a v = 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually (hg.1.eventually_mem hw),
        continuous_snd.snd.norm.continuousAt.eventually (lt_mem_nhds hr)] with v hv hv'
      simp [rightStar,hz _ hv hv']
    unfold term
    rw [zero_partials eq,mul_zero]

lemma RegularPart.lower {w : DistributionSpace U} {s l : ℝ} {P : Kernel U}
    (h : RegularPart w s P) (hl : l ≤ s) : RegularPart w l P := by
  obtain ⟨K,hk,hc,he,T,ht,⟨f,g,hg,ef⟩,χ,hχ⟩ := h
  refine ⟨K,hk,hc,he,T,ht,⟨f,g,?_,ef⟩,χ,hχ⟩
  have hr (ξ : E n) : 1 ≤ rho ξ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ‖])
  have e : sobolevWeight l g = fun ξ => (rho ξ ^ (l-s) : ℝ) • sobolevWeight s g ξ := by
    funext ξ
    unfold sobolevWeight
    rw [smul_smul,← Real.rpow_add (zero_lt_one.trans_le (hr ξ)),sub_add_cancel]
  rw [e]
  have hm : Continuous (fun ξ : E n => rho ξ ^ (l-s)) := by
    apply Continuous.rpow_const
    · unfold rho
      fun_prop
    · exact fun ξ => .inl (zero_lt_one.trans_le (hr ξ)).ne'
  apply hg.mono (hm.aestronglyMeasurable.smul hg.aestronglyMeasurable)
  filter_upwards with ξ
  change ‖(rho ξ ^ (l-s) : ℝ) • sobolevWeight s g ξ‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (hr ξ)) _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
    (hr ξ) (sub_nonpos.mpr hl))

lemma regular_cutoffs_of_complement {w : DistributionSpace U} {s l : ℝ}
    {P : Kernel U} {a : Sym n} {G H : Set (Phase n)}
    (hd : Density U μ) (hp : ProperlySupported P) (ha : HasLeftSymbol 0 P a)
    (hg : OpenCone U G) (hz : ∀ z ∈ G, 2 < ‖z.2‖ → a z = 0)
    (hh : H ⊆ G) (h : RegularPart w s P) (hl : l ≤ s) :
    RegularCutoffs μ w H s l := by
  obtain ⟨hP,dP,L,hL,dL,hstar⟩ := complement_pair hd hp ha hg hz
  exact ⟨⟨P,hP,dP.mono_right hh,h⟩,L,P,hL,dL.mono_right hh,hstar,h.lower hl⟩
section Patching
open DetectorConstruction Bookkeeping

lemma multiplier_mul {γ δ : E n → ℂ} (h : Multiplier γ) (k : Multiplier δ) :
    Multiplier (γ * δ) := by
  refine ⟨isOpen_univ,h.2.1.mul k.2.1,?_⟩
  intro X hu hx α β
  let N := degree α + degree β
  obtain ⟨A,hA,ea⟩ := C01_02.finite_bounds (h.2.2 X hu hx) N
  obtain ⟨B,hB,eb⟩ := C01_02.finite_bounds (k.2.2 X hu hx) N
  obtain ⟨C,hC,hc⟩ := C01_02.product_bounds N A B hA hB
  refine ⟨C,hC,fun x hX ξ => ?_⟩
  have H := hc isOpen_univ (hu hX) h.2.1 k.2.1 (ea x hX ξ) (eb x hX ξ) α β le_rfl
  rw [zero_add] at H
  exact H

inductive Patches (s : ℝ) (w : DistributionSpace U) : Sym n → Prop where
  | zero : Patches s w 0
  | one (b c : TestSpace U) {γ : E n → ℂ} (h : Multiplier γ)
      (hc : ∀ x ∈ tsupport b, ∀ᶠ y in 𝓝 x, c y = 1)
      (D : Set (E n)) (hd : IsOpen D) (hs : Function.support γ ⊆ D)
      (hf : weightedSquareFiniteOn s (localizedFourier w c) D) :
      Patches s w (full b γ)
  | add {a b} : Patches s w a → Patches s w b → Patches s w (a+b)

variable {s : ℝ} {w : DistributionSpace U} {a b : Sym n}

lemma Patches.negMul (h : Patches s w a) (k : Patches s w b) :
    Patches s w (-(a*b)) := by
  induction h with
  | zero => simpa using (Patches.zero (s := s) (w := w))
  | add _ _ ih ik => rw [add_mul,neg_add]; exact ih.add ik
  | @one f c γ hγ hc D hd hs hf =>
    induction k with
    | zero => simpa using (Patches.zero (s := s) (w := w))
    | add _ _ ih ik => rw [mul_add,neg_add]; exact ih.add ik
    | @one g d δ hδ _ _ _ _ _ =>
      have eq : -(full f γ * full g δ) = full (timesTest (-g) f) (γ * δ) := by
        funext z
        change -(f z.1 * γ z.2 * (g z.1 * δ z.2)) = (-g z.1 * f z.1) * (γ z.2 * δ z.2)
        ring
      rw [eq]
      exact .one _ c (multiplier_mul hγ hδ) (fun x hx => hc x (tsupport_mul_subset_right hx))
        D hd (fun ξ hξ => hs (left_ne_zero_of_mul hξ)) hf

def Covered (s : ℝ) (w : DistributionSpace U) (X : Set (Phase n)) : Prop :=
  ∃ a, Patches s w a ∧ ∃ G, OpenCone U G ∧ X ⊆ G ∧ ∀ z ∈ G, 2 < ‖z.2‖ → a z = 1

lemma patch_cover (D : Set (Phase n)) (hd : IsCompact D) (hu : D ⊆ puncturedChart U)
    (hn : ∀ z ∈ D, ‖z.2‖ = 1) (hr : microlocallySobolevOn s w D) :
    ∃ a, Patches s w a ∧ ∃ G, OpenCone U G ∧
      puncturedChart U ∩ cosphereProjection ⁻¹' D ⊆ G ∧ ∀ z ∈ G, 2 < ‖z.2‖ → a z = 1 := by
  suffices Covered s w D by
    obtain ⟨a,ha,G,hg,hsub,h⟩ := this
    refine ⟨a,ha,G,hg,fun z hz => ?_,h⟩
    have hp := norm_pos_iff.mpr hz.1.2
    have he := (hg.2 (cosphereProjection z) (hsub hz.2)).2.2 _ hp
    change (z.1,‖z.2‖ • ‖z.2‖⁻¹ • z.2) ∈ G at he
    rwa [smul_inv_smul₀ hp.ne',Prod.mk.eta] at he
  apply hd.induction_on (p := Covered s w)
  · exact ⟨0,.zero,∅,⟨isOpen_empty,by simp⟩,subset_rfl,by simp⟩
  · rintro X Y h ⟨a,ha,G,hg,hsub,hz⟩
    exact ⟨a,ha,G,hg,h.trans hsub,hz⟩
  · rintro X Y ⟨a,ha,G,hg,hx,ea⟩ ⟨b,hb,H,hh,hy,eb⟩
    refine ⟨_,(ha.add hb).add (ha.negMul hb),G ∪ H,⟨hg.1.union hh.1,?_⟩,union_subset_union hx hy,?_⟩
    · rintro z (hz|hz)
      · obtain ⟨h1,h2,h3⟩ := hg.2 z hz
        exact ⟨h1,h2,fun t ht => .inl (h3 t ht)⟩
      obtain ⟨h1,h2,h3⟩ := hh.2 z hz
      exact ⟨h1,h2,fun t ht => .inr (h3 t ht)⟩
    · rintro z (hz|hz) h
      · simp [ea z hz h]
      · simp [eb z hz h]
  · intro z hz
    obtain ⟨c,hc,Γ,hΓ,hzΓ,hf⟩ := hr z hz
    obtain ⟨X,hX,hxo,hzx⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds (hu hz).1) hc.eventually_nhds)
    obtain ⟨K,hK,hzK,hKX⟩ := exists_compact_between isCompact_singleton hxo
      (singleton_subset_iff.mpr hzx)
    let V : Opens (E n) := ⟨X,hxo⟩
    obtain ⟨b,hb⟩ := ProperAction.compact_cutoff (U := V) hK hKX
    let f : TestSpace U := ⟨b,b.contDiff,b.hasCompactSupport,fun _ hx => (hX (b.tsupport_subset hx)).1⟩
    obtain ⟨d,hd'⟩ := choose_bump (hΓ.1.mem_nhds hzΓ)
    obtain ⟨γ,hm,hγ,he⟩ := angular d
    have hsub : Function.support γ ⊆ Γ := by
      intro ξ hξ
      obtain ⟨h0,h1⟩ := hγ ξ hξ
      have H := hΓ.2.2 _ (hd' h1) _ (norm_pos_iff.mpr h0)
      unfold ray at H
      rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr h0)] at H
    let G := interior K ×ˢ rays (Metric.ball z.2 d.rIn)
    have hG : OpenCone U G := product_cone isOpen_interior
      (fun _ hx => (hX (hKX (interior_subset hx))).1) (rays_open Metric.isOpen_ball)
    have hzg : z ∈ G := ⟨hzK rfl,(hu hz).2,by
      unfold ray
      rw [hn z hz,inv_one,one_smul]
      exact Metric.mem_ball_self d.rIn_pos⟩
    refine ⟨G,mem_nhdsWithin_of_mem_nhds (hG.1.mem_nhds hzg),_,
      .one f c hm (fun _ hx => (hX (b.tsupport_subset hx)).2) Γ hΓ.1 hsub hf,
      G,hG,subset_rfl,fun p hp ht => ?_⟩
    have ef : f p.1 = 1 := (hb _ (interior_subset hp.1)).self_of_nhds
    rw [full,ef,he p.2 hp.2 ht.le,one_mul]

lemma Patches.mem_closure (h : Patches s w a) :
    a ∈ AddSubmonoid.closure (CutoffRealization.atoms s w) := by
  induction h with
  | zero => exact zero_mem _
  | @one b c γ hγ hc D hd hs hf =>
    exact AddSubmonoid.subset_closure ⟨b,c,γ,D,hγ,hc,hd,hs,hf,rfl⟩
  | add _ _ ha hb => exact add_mem ha hb

end Patching

section PrincipalSymbol
variable {Q H : Kernel U} {m : ℝ} {a b : Sym n} {q : Phase n → ℝ}

private lemma left_of_local (h : HasLocalLeftSymbol U m Q a) : HasLeftSymbol m Q a := by
  obtain ⟨K,⟨_,he⟩,hk⟩ := h
  have e : Q = K := ContinuousLinearMap.ext fun φ => he φ
  exact e.symm ▸ hk

/-- Apply the global product formula to the identity composed with Q.
This gives a single chart symbol even for noncompact base support. -/
lemma exists_left_symbol (hQ : IsProperPsi m Q) : ∃ a, HasLeftSymbol m Q a := by
  have hz : HasLeftSymbol 0 (0 : Kernel U) 0 :=
    left_of_local (Composition.local_zero le_rfl)
  obtain ⟨J,hJ,hj,ej⟩ := CutoffComplement.complement n U 0 0 Composition.proper_zero hz
  obtain ⟨P,_,T,_,ht,_⟩ := ProperAction.actions hQ
  have e : ProductKernel J Q Q := by
    refine ⟨P,T,ht,fun u v => ?_⟩
    rw [ht.1]
    simpa only [kernelAction,zero_apply,add_zero] using (ej (T u) v).symm
  obtain ⟨p,hp,he⟩ := Composition.global_product_symbol ⟨psi_left hj,hJ⟩ hQ e
  rw [zero_add] at hp
  exact ⟨p,hp,Q,he,0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩

private lemma leading_remainder (ha : HasLeftSymbol m Q a) (hp : Leading m Q b) :
    IsSymbol U (m-1) (a-b) := by
  apply symbol_of_patches
  intro x hx
  obtain ⟨V,d,hxv,hd,hl⟩ := hp x hx
  have hv : V ≤ U := hd.choose_spec.1.choose
  have ha' : HasLocalLeftSymbol V m Q a :=
    Composition.restrict_local hv ⟨Q,⟨le_rfl,fun _ => rfl⟩,ha⟩
  have h := Composition.local_unique ProperCalculus.uniqueSymbol ha' hd (m-1)
  exact ⟨V,hxv,by simpa only [sub_add_sub_cancel] using Composition.symbol_add h hl.2⟩

/-- Conjugating the high-frequency cutoff changes the leading term only by
a smoothing symbol. No classical expansion of the lower orders is needed. -/
private lemma skew_order (ha : HasLeftSymbol 1 Q a)
    (hq : RealHomogeneousOn (puncturedChart U) 1 q)
    {χ : E n → ℂ} (hχ : SymbolCutoff χ) (hp : Leading 1 Q (fun z => χ z.2 * q z))
    (hb : (fun z => conj (a z)) ∈ LeadingSymbol U 1 b) : IsSymbol U 0 (b-a) := by
  have hχ' : SymbolCutoff (fun ξ => conj (χ ξ)) := by
    obtain ⟨hc,hz,R,hr⟩ := hχ
    refine ⟨Complex.conjCLE.contDiff.comp hc,?_,R,fun ξ hξ => by simp [hr ξ hξ]⟩
    filter_upwards [hz] with ξ hξ using by simp [hξ]
  have he := C01_01.cutoff_smoothing U.isOpen
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hq.1) hχ' hχ 0
  have hr := leading_remainder ha hp
  have hd := hb.2
  rw [sub_self] at hr hd
  have h := Composition.symbol_add hd
    (Composition.symbol_add (Composition.symbol_sub (Adjoint.conj_symbol hr) hr) he)
  convert h using 1
  funext z
  simp only [Pi.sub_apply,Pi.add_apply,map_sub,map_mul,Complex.conj_ofReal,
    Function.comp_apply,Complex.ofRealCLM_apply]
  ring

private lemma scale_left (c : ℂ) (ha : HasLeftSymbol m Q a) :
    HasLeftSymbol m (c • Q) (fun z => c * a z) := by
  obtain ⟨hs,A,hA,k,hk,ek⟩ := ha
  refine ⟨Composition.symbol_scale hs c,c • A,amplitude_scale c hA,
    fun z => c * k z,contDiffOn_const.mul hk,fun φ => ?_⟩
  change c * Q φ - c * A φ = _
  rw [← mul_sub,show Q φ - A φ = _ from ek φ]
  simp only [kernelPairing,mul_assoc,integral_const_mul]

private lemma skew_selfadjoint (hd : Density U μ) (hs : StarKernel μ Q H) :
    StarKernel μ (-Complex.I • (H-Q)) (-Complex.I • (H-Q)) := by
  intro φ
  obtain ⟨ψ,hψ,_,eH⟩ := star_action hd hs φ
  obtain ⟨θ,hθ,_,eQ⟩ := star_action hd (reverse_star hd hs) φ
  have e : θ = ψ := TestFunction.ext fun z => (hθ z).trans (hψ z).symm
  subst θ
  refine ⟨ψ,fun z _ => hψ z,?_⟩
  change -Complex.I * (H φ - Q φ) = conj (-Complex.I * (H ψ - Q ψ))
  simp only [eH,eQ,map_mul,map_neg,map_sub,Complex.conj_I]
  ring

private lemma real_leading (hd : Density U μ) (hs : StarKernel μ Q Q)
    (hp : ProperlySupported Q) (ha : HasLeftSymbol 0 Q a) :
    (fun z => ((a z).re : ℂ)) ∈ LeadingSymbol U 0 a := by
  obtain ⟨L,b,hL,_,hb,_,hconj⟩ := Adjoint.weighted hd hp ha
  have e : L = Q := by
    apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨ψ,hψ,_,eL⟩ := star_action hd hL φ
    obtain ⟨θ,hθ,_,eQ⟩ := star_action hd hs φ
    rw [eL,eQ,show ψ = θ from TestFunction.ext fun z => (hψ z).trans (hθ z).symm]
  subst L
  have he := ProperCalculus.uniqueSymbol ha hb
    (by rw [sub_self]; exact ⟨0,contDiffOn_const,by simp [kernelPairing]⟩) (0-1)
  constructor
  · convert Composition.symbol_scale (Composition.symbol_add ha.1 hconj.1) (2:ℂ)⁻¹ using 1
    funext z
    rw [Complex.re_eq_add_conj,Pi.add_apply,div_eq_inv_mul]
  · convert Composition.symbol_scale (Composition.symbol_add he hconj.2) (2:ℂ)⁻¹ using 1
    funext z
    simp only [Pi.sub_apply,Pi.add_apply,Complex.re_eq_add_conj]
    ring

/-- AN19-C06-01, construction of c for a general complex lower-order part. -/
theorem input_of_principal : Expected.input_of_principal := by
  intro n U Q μ q hd hQ hq hp
  obtain ⟨a,ha⟩ := exists_left_symbol hQ
  obtain ⟨H,b,hs,hH,hb,_,hl⟩ := Adjoint.weighted hd hQ.2 ha
  obtain ⟨χ,hχ,hp'⟩ := hp
  have hdif : HasLeftSymbol 0 (H-Q) (b-a) :=
    left_of_local (Commutator.localDifference
      (V := U) ⟨H,⟨le_rfl,fun _ => rfl⟩,hb⟩ ⟨Q,⟨le_rfl,fun _ => rfl⟩,ha⟩
      (skew_order ha hq hχ hp' hl))
  have hproper : ProperlySupported (-Complex.I • (H-Q)) := by
    have e : kernelSupport (-Complex.I • (H-Q)) = kernelSupport (H-Q) := by
      refine Subset.antisymm (support_smul _ _) ?_
      simpa only [inv_smul_smul₀ (neg_ne_zero.mpr Complex.I_ne_zero)] using
        support_smul (-Complex.I)⁻¹ (-Complex.I • (H-Q))
    unfold ProperlySupported
    rw [e]
    exact Commutator.properSub hH hQ.2
  have he := scale_left (-Complex.I) hdif
  have hr := real_leading hd (skew_selfadjoint hd hs) hproper he
  refine ⟨H,_,hd,hQ,hs,hq,⟨χ,hχ,hp'⟩,hr.1,fun x hx => ?_⟩
  exact ⟨U,_,hx,⟨_,⟨le_rfl,fun _ => rfl⟩,he⟩,hr⟩

end PrincipalSymbol

/-- Realize the finite cover by a single compact kernel. Its exact complement
and the weighted adjoint of that complement can be discarded on the cone. -/
theorem compact_cutoffs
    (complement : JointExpansions.AN19.Expected.cutoffComplement)
    (realize : CutoffRealization.Expected.realize) : CompactCutoffProperty U := by
  intro μ hμ w s l hl D hd hu hn hr
  obtain ⟨a,ha,G,hG,hsub,he⟩ := patch_cover D hd hu hn hr
  obtain ⟨K,hK,hKa,hc,T,hT,f,χ,hf⟩ := realize s w a ha.mem_closure
  obtain ⟨P,hP,hPa,hPK⟩ := complement n U K a hK.2 hKa
  have hpart : RegularPart w s P := ⟨K,hK,hc,hPK,T,hT,f,χ,hf⟩
  apply regular_cutoffs_of_complement hμ hP hPa hG _ hsub hpart hl
  intro z hz h
  rw [Pi.sub_apply, Pi.one_apply, he z hz h, sub_self]

/-- Uniform L² control for the same family and right cutoff as in the
regularized commutator identities. -/
theorem bound : Expected.bound :=
  bound_of_compact_cutoffs (compact_cutoffs CutoffComplement.complement @CutoffRealization.realize)
    CommutatorSquare.construct

end JointExpansions.AN19.CommutatorBound
