import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CompactFrequency
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactTransform
import MathGenome.Internal.FourierSobolev.P102.U4.LocalConvolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace JointAnalysis.AN11
open TopologicalSpace P102.U4 FiniteJets
open Expected (Ambient moment momentWave moment_smooth)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ}

private abbrev Pair (d : ℕ) := Space d × Space d
private def dir (v : Pair d) (f : Pair d → ℂ) (p : Pair d) :=
  fderiv ℝ f p v

private theorem ds {f : Pair d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : Pair d) :
    ContDiff ℝ (⊤ : ℕ∞) (dir v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem commute {f : Pair d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v w : Pair d) :
    dir v (dir w f) = dir w (dir v f) := by
  funext p
  have hd := (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) p
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const w),
      fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) v w

private def spatial (f : Pair d → ℂ) : List (Fin d) → Pair d → ℂ
  | [] => f
  | i :: l => dir (0, coordinateVector d i) (spatial f l)

private theorem ss {f : Pair d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : List (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (spatial f l) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ds ih _

private theorem mixed {f : Pair d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : Pair d)
    (l : List (Fin d)) : dir v (spatial f l) = spatial (dir v f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [spatial, commute (ss hf l), ih, spatial]

private theorem restrictX {f : Pair d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ξ : Space d) (l : List (Fin d)) :
    partialWord (fun x => f (ξ,x)) l = fun x => spatial f l (ξ,x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [partialWord, ih]
    have h := (((ss hf l).differentiable (by simp)) (ξ,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) ξ x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun D : Space d →L[ℝ] ℂ => D (coordinateVector d i)) h.fderiv

private theorem restrictF {f : Pair d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (ξ x v : Space d) :
    fderiv ℝ (fun z => f (z,x)) ξ v = dir (v,0) f (ξ,x) := by
  have h := ((hf.differentiable (by simp)) (ξ,x)).hasFDerivAt.comp ξ
    ((hasFDerivAt_id ξ).prodMk (hasFDerivAt_const (𝕜 := ℝ) x ξ))
  exact congrArg (fun D : Space d →L[ℝ] ℂ => D v) h.fderiv

private def c : ℂ := -2 * Real.pi * Complex.I
private def wave (ξ x : Space d) := Complex.exp (c * ∑ j : Fin d, (x j : ℂ) * ξ j)

private theorem ws : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pair d => wave p.1 p.2) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  unfold wave
  fun_prop

private theorem waveD (ξ x : Space d) (i : Fin d) :
    fderiv ℝ (fun z => wave z x) ξ (coordinateVector d i) =
      c * x i * wave ξ x := by
  let A : Space d →L[ℝ] ℂ := c • ∑ j : Fin d, (x j : ℂ) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j))
  have ha (z : Space d) : A z = c * ∑ j : Fin d, (x j : ℂ) * z j := by
    simp [A]
  have hw : (fun z => wave z x) = fun z => Complex.exp (A z) := by
    funext z
    rw [ha]; rfl
  rw [hw, A.hasFDerivAt.cexp.fderiv, smul_apply, smul_eq_mul,
    ha, ha, mul_comm]
  simp [coordinateVector, apply_ite, wave]

private theorem waveSmooth (ξ : Space d) : ContDiff ℝ (⊤ : ℕ∞) (wave ξ) :=
  ws.comp (f := fun x : Space d => (ξ,x)) (contDiff_const.prodMk contDiff_id)

variable (χ : TestSpace ℂ (Ambient d))
private abbrev stageK : Compacts (Space d) := ⟨tsupport χ, χ.hasCompactSupport⟩
private def kernel (l : List (Fin d)) (p : Pair d) :=
  moment l p.2 * wave p.1 p.2 * χ p.2

private theorem ks (l : List (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) (kernel χ l) :=
  (((moment_smooth l).comp contDiff_snd).mul ws).mul (χ.contDiff.comp contDiff_snd)

private theorem kd (i : Fin d) (l : List (Fin d)) :
    dir (coordinateVector d i,0) (kernel χ l) = kernel χ (i::l) := by
  funext p
  rw [show p = (p.1,p.2) from rfl, ← restrictF (ks χ l)]
  have hw : DifferentiableAt ℝ (fun z => wave z p.2) p.1 :=
    ((ws.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _
  change fderiv ℝ (fun z => moment l p.2 * wave z p.2 * χ p.2) p.1 _ =
    (c * p.2 i * moment l p.2) * wave p.1 p.2 * χ p.2
  rw [fderiv_mul_const (hw.const_mul _) _, fderiv_const_mul hw]
  simp only [smul_apply, smul_eq_mul, waveD]
  ring

private def J (m : ℕ) (l : List (Fin d)) (ξ : Space d) : Jets ℂ (stageK χ) m :=
  jet ℂ (stageK χ) m (smoothCutoffStage χ (momentWave l ξ))

private theorem je (m : ℕ) (l : List (Fin d)) (ξ : Space d) (a : Word d m)
    (y : stageK χ) : J χ m l ξ a y = spatial (kernel χ l) (List.ofFn a.2) (ξ,y) := by
  unfold J
  rw [jet_apply, ← partialWord_ofFn (smoothCutoffStage χ (momentWave l ξ)).contDiff]
  exact congrFun (restrictX (ks χ l) ξ (List.ofFn a.2)) y.val

private theorem js (m : ℕ) (l : List (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) (J χ m l) := by
  apply contDiff_pi.mpr
  intro a
  have h := ss (ks χ l) (List.ofFn a.2)
  have e : (fun ξ => J χ m l ξ a) = CompactParameter.family (stageK χ) _ h.continuous := by
    funext ξ
    ext y
    exact je χ m l ξ a y
  rw [e]
  exact CompactParameter.contDiff_family _ h

private theorem jd (m : ℕ) (l : List (Fin d)) (ξ : Space d) (i : Fin d) :
    fderiv ℝ (J χ m l) ξ (coordinateVector d i) = J χ m (i::l) ξ := by
  funext a
  ext y
  let ev : Jets ℂ (stageK χ) m →L[ℝ] ℂ :=
    (ContinuousMap.evalCLM ℝ y).comp (ContinuousLinearMap.proj a)
  have h := ev.hasFDerivAt.comp ξ (((js χ m l).differentiable (by simp)) ξ).hasFDerivAt
  have he := congrArg (fun D : Space d →L[ℝ] ℂ => D (coordinateVector d i)) h.fderiv
  change fderiv ℝ (fun z => J χ m l z a y) ξ _ = (fderiv ℝ (J χ m l) ξ _) a y at he
  rw [← he]
  simp only [je]
  rw [restrictF (ss (ks χ l) _), mixed (ks χ l), kd]

private theorem waveWord (ξ : Space d) (l : List (Fin d)) :
    partialWord (wave ξ) l = fun x => moment l ξ * wave ξ x := by
  have e : wave ξ = fun z => wave z ξ := by
    funext z
    simp only [wave, mul_comm (z _ : ℂ)]
  induction l with
  | nil => simp [partialWord, moment]
  | cons i l ih =>
    funext x
    simp only [partialWord, ih]
    rw [fderiv_const_mul ((waveSmooth ξ).differentiable (by simp) x),
      smul_apply, smul_eq_mul]
    have h : fderiv ℝ (wave ξ) x (coordinateVector d i) = c * ξ i * wave ξ x := by
      rw [e, waveD]
    rw [h, moment]
    unfold c
    ring

private theorem waveNorm (ξ x : Space d) : ‖wave ξ x‖ = 1 := by
  have e : c * ∑ j : Fin d, (x j : ℂ) * ξ j =
      ((-2 * Real.pi * ∑ j : Fin d, x j * ξ j : ℝ) : ℂ) * Complex.I := by
    unfold c
    push_cast
    ring
  rw [wave, e, Complex.norm_exp_ofReal_mul_I]

private theorem momentBound (ξ : Space d) (l : List (Fin d)) :
    ‖moment l ξ‖ ≤ ((1 + ‖c‖) * (1 + ‖ξ‖)) ^ l.length := by
  induction l with
  | nil => simp [moment]
  | cons i l ih =>
    change ‖c * (ξ i : ℂ) * moment l ξ‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, List.length_cons, pow_succ']
    exact mul_le_mul (mul_le_mul (by simp) ((PiLp.norm_apply_le ξ i).trans
      (by simp)) (norm_nonneg _) (by positivity)) ih (norm_nonneg _) (by positivity)

private theorem waveBound (ξ x : Space d) (m k : ℕ) (hk : k ≤ m) :
    ‖iteratedFDeriv ℝ k (wave ξ) x‖ ≤
      ((1 + d : ℝ) * (1 + ‖c‖))^m * (1 + ‖ξ‖)^m := by
  apply (operatorNormBound d k ℂ _ (((1 + ‖c‖) * (1 + ‖ξ‖))^k) (by positivity) ?_).trans
  · rw [← mul_pow, ← mul_pow, mul_assoc (1 + (d : ℝ))]
    apply le_trans (b := ((1 + (d : ℝ)) * ((1 + ‖c‖) * (1 + ‖ξ‖))) ^ k)
    · gcongr; simp
    · exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by simp)
        (one_le_mul_of_one_le_of_one_le (by simp) (by simp))) hk
  · intro a
    rw [← partialWord_ofFn (waveSmooth ξ), waveWord, norm_mul, waveNorm, mul_one]
    simpa using momentBound ξ (List.ofFn a)

/-- The number of derivatives in the jet is fixed before choosing the moment. -/
private theorem jetBound (m : ℕ) (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space d, ‖J χ m l ξ‖ ≤ C * (1 + ‖ξ‖)^m := by
  let p : Space d → ℂ := fun x => moment l x * χ x
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := (moment_smooth l).mul χ.contDiff
  have hpc : HasCompactSupport p :=
    χ.hasCompactSupport.of_isClosed_subset isClosed_closure tsupport_mul_subset_right
  obtain ⟨M, hM, hb⟩ := hpc.exists_bound_iteratedFDeriv hp m
  let B := ((1 + d : ℝ) * (1 + ‖c‖))^m
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨2^m * B * M, by positivity, fun ξ => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  let k := a.1.val
  have hk : k ≤ m := Nat.lt_succ_iff.mp a.1.isLt
  have he : ⇑(smoothCutoffStage χ (momentWave l ξ)) = fun x => wave ξ x * p x := by
    funext x
    change moment l x * wave ξ x * χ x = wave ξ x * (moment l x * χ x)
    ring
  rw [J, jet_apply, he]
  apply (coordinateEvaluationBound d k ℂ _ a.2).trans
  apply (norm_iteratedFDeriv_mul_le (waveSmooth ξ) hp y.val (n := k) (by simp)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (B * (1 + ‖ξ‖)^m) * M := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      · exact waveBound ξ _ m i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk)
      · exact hb _ ((Nat.sub_le _ _).trans hk) _
    _ = 2^k * B * M * (1 + ‖ξ‖)^m := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := by gcongr; norm_num

/-- Real-frequency regularity and uniform polynomial order in AN11-C03-03. -/
theorem compactFrequency : Expected.compactFrequency := by
  intro d u h
  obtain ⟨χ, hχ⟩ := exists_supportCutoff u h
  obtain ⟨m, L, hL⟩ := distribution_factorization ℂ u (stageK χ) χ.tsupport_subset
  have pair (l : List (Fin d)) (ξ : Space d) :
      compactExtension u h (momentWave l ξ) = L (J χ m l ξ) := by
    exact ((compactExtension_spec u h).2.2 χ hχ (momentWave l ξ)).trans
      (hL (smoothCutoffStage χ (momentWave l ξ))).symm
  have base : compactFourier u h = fun ξ => L (J χ m [] ξ) := by
    funext ξ
    rw [← pair]
    unfold compactFourier fourierLaplace
    apply congrArg (compactExtension u h)
    apply Subtype.ext
    funext x
    change wave ξ x = 1 * wave ξ x
    rw [one_mul]
  have derivs (l : List (Fin d)) :
      partialWord (compactFourier u h) l = fun ξ => L (J χ m l ξ) := by
    induction l with
    | nil => exact base
    | cons i l ih =>
      funext ξ
      simp only [partialWord, ih]
      have hh := (L.restrictScalars ℝ).hasFDerivAt.comp ξ
        (((js χ m l).differentiable (by simp)) ξ).hasFDerivAt
      have he := congrArg (fun D : Space d →L[ℝ] ℂ => D (coordinateVector d i)) hh.fderiv
      exact he.trans (congrArg L (jd χ m l ξ i))
  refine ⟨?_, ?_, m, ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (compactFourier u h)
    rw [base]
    exact (L.restrictScalars ℝ).contDiff.comp (js χ m [])
  · intro l ξ
    exact (congrFun (derivs l) ξ).trans (pair l ξ).symm
  · intro l
    obtain ⟨C,hC,hb⟩ := jetBound χ m l
    refine ⟨‖L‖ * C, by positivity, fun ξ => ?_⟩
    change ‖partialWord (compactFourier u h) l ξ‖ ≤ _
    rw [derivs, mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb ξ) (norm_nonneg _))

end JointAnalysis.AN11
