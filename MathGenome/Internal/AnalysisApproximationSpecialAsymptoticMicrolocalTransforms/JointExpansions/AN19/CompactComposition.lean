import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactComposition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.CompactComposition
open Bookkeeping
open private zeroBd congrBd zeroWord compose smMix sm word len splitMI degAdd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
variable {n : ℕ} {K L : Set (E n)} {a b : Sym n} {m l : ℝ}

lemma Base.mixed_zero (hk : IsClosed K) (h : Base K a) {x : E n} (hx : x ∉ K)
    (ξ : E n) (α β : MI n) : mixed α β a (x,ξ) = 0 := by
  have he : (0 : Sym n) =ᶠ[𝓝 (x,ξ)] a := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (hk.isOpen_compl.mem_nhds hx)] with z hz
    exact (h z.1 hz z.2).symm
  have H := congrBd (zeroBd (N := degree α + degree β) (m := 0)) he α β le_rfl
  simpa using H

lemma singleton_family (hk : IsCompact K) (h : Base K a) (ha : IsSymbol Set.univ m a) :
    Family K m {a} := by
  refine ⟨hk, ?_, ?_⟩
  · simp only [Set.mem_singleton_iff, forall_eq]
    exact ⟨by simpa [contDiffOn_univ] using ha.2.1, h⟩
  intro α β
  obtain ⟨C,hC,hb⟩ := ha.2.2 K (Set.subset_univ _) hk α β
  refine ⟨C,hC,?_⟩
  rintro f (rfl : f = a) x ξ
  by_cases hx : x ∈ K
  · exact hb x hx ξ
  rw [Base.mixed_zero hk.isClosed h hx]
  simp only [norm_zero]
  exact mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

lemma Family.symbol {A : Set (Sym n)} (h : Family K m A) (ha : a ∈ A) :
    IsSymbol Set.univ m a := by
  refine ⟨isOpen_univ, (h.2.1 a ha).1.contDiffOn, ?_⟩
  intro S _ _ α β
  obtain ⟨C,hC,hb⟩ := h.2.2 α β
  exact ⟨C,hC,fun x _ ξ => hb a ha x ξ⟩

lemma symbolExpansion_of_uniform (H : Expected.uniformExpansion) :
    Expected.symbolExpansion := by
  intro n K L m l a b hk hl hka hlb ha hb
  have hr (N : ℕ) := (H (singleton_family hk hka ha) (singleton_family hl hlb hb) N).symbol
    (a := composeSymbol a b - expansion a b N) ⟨a,rfl,b,rfl,rfl⟩
  have e : expansion a b 0 = 0 := by
    funext z
    simp [expansion, indices]
  exact ⟨by simpa [e] using hr 0, hr⟩

lemma Base.compose (h : Base K a) : Base K (composeSymbol a b) := by
  intro x hx ξ
  simp [composeSymbol, inverseFourier, h x hx]

lemma sliceSchwartz (hk : IsCompact K) (h : Base K a) (ha : ContDiff ℝ ∞ a) (ξ : E n) :
    ∃ f : SchwartzMap (E n) ℂ, ⇑f = fun x => a (x,ξ) := by
  have hs : HasCompactSupport (fun x => a (x,ξ)) := by
    apply hk.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hk.isClosed
    intro x hx
    exact by_contra fun hn => hx (h x hn ξ)
  exact ⟨hs.toSchwartzMap (ha.comp (contDiff_id.prodMk contDiff_const)),rfl⟩

lemma mixed_smooth (ha : ContDiff ℝ ∞ a) (α β : MI n) : ContDiff ℝ ∞ (mixed α β a) :=
  contDiffOn_univ.mp (smMix isOpen_univ ha.contDiffOn α β)

lemma mixed_base (hk : IsClosed K) (h : Base K a) (α β : MI n) : Base K (mixed α β a) :=
  fun _ hx ξ => h.mixed_zero hk hx ξ α β

def unitMI (j : Fin n) : MI n := Pi.single j 1

lemma dx (j : Fin n) (ha : ContDiff ℝ ∞ a) (ξ : E n) :
    D j (fun y => a (y,ξ)) = fun y => -Complex.I * mixed (unitMI j) 0 a (y,ξ) := by
  have hw : word (unitMI j) 0 = [(EuclideanSpace.single j (1 : ℝ),0)] := by
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp ((len (unitMI j) 0).trans
      (by simp [degree, unitMI, Pi.single_apply]))
    have hm : (EuclideanSpace.single j (1 : ℝ), (0 : E n)) ∈ word (unitMI j) 0 := by
      apply List.mem_append_left
      apply List.mem_map_of_mem (f := fun v : E n => (v,(0 : E n)))
      exact List.mem_flatMap.mpr ⟨j,by simp,by simp [unitMI]⟩
    rw [hv, List.mem_singleton] at hm
    rw [hv, hm]
  funext y
  change -Complex.I * fderiv ℝ (fun x => a (x,ξ)) y _ =
    -Complex.I * partials (word (unitMI j) 0) a (y,ξ)
  rw [hw]
  have hd := (ha.differentiable (by simp) (y,ξ)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const ξ y (𝕜 := ℝ)))
  rw [show fderiv ℝ (fun x => a (x,ξ)) y = _ from hd.fderiv]
  rfl

lemma freq_identity (hk : IsCompact K) (h : Base K a) (ha : ContDiff ℝ ∞ a)
    (α β : MI n) (j : Fin n) (ξ η : E n) :
    -Complex.I * baseTransform (mixed (unitMI j + α) β a) ξ η =
    (η j : ℂ) * baseTransform (mixed α β a) ξ η := by
  obtain ⟨f,hf⟩ := sliceSchwartz hk (mixed_base hk.isClosed h α β) (mixed_smooth ha α β) ξ
  have e := (FourierScale.schwartz f).2.2.2.2.1 j η
  rw [hf, dx j (mixed_smooth ha α β)] at e
  have he : mixed (unitMI j) 0 (mixed α β a) = mixed (unitMI j + α) β a := by
    funext z
    simpa using compose isOpen_univ (Set.mem_univ z) ha.contDiffOn α β (unitMI j) 0
  rw [he] at e
  have e' : -Complex.I * baseTransform (mixed (unitMI j + α) β a) ξ η =
      (η j : ℂ) * baseTransform (mixed α β a) ξ η := by
    unfold baseTransform fourier
    rw [← integral_const_mul]
    unfold fourier at e
    convert e using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  exact e'

lemma freq_step (hk : IsCompact K) (h : Base K a) (ha : ContDiff ℝ ∞ a)
    (α β : MI n) (j : Fin n) (ξ η : E n) :
    ‖baseTransform (mixed (unitMI j + α) β a) ξ η‖ =
    ‖η j‖ * ‖baseTransform (mixed α β a) ξ η‖ := by
  have e' := freq_identity hk h ha α β j ξ η
  simpa [norm_mul] using congrArg norm e'

lemma rp (ξ : E n) : 0 < rho ξ := by unfold rho; positivity
lemma r1 (ξ : E n) : 1 ≤ rho ξ := by
  unfold rho
  exact Real.one_le_sqrt.mpr (by simp)

variable {A : Set (Sym n)}

lemma Family.rapid_sq (h : Family K m A) (k : ℕ) (α β : MI n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ ξ η, rho η ^ (2*k) * ‖baseTransform (mixed α β a) ξ η‖ ≤
      C * rho ξ ^ (m - degree β) := by
  induction k generalizing α with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.2.2 α β
    refine ⟨volume.real K * C, mul_nonneg measureReal_nonneg hC, ?_⟩
    intro a ha ξ η
    obtain ⟨f,hf⟩ := sliceSchwartz h.1 (mixed_base h.1.isClosed (h.2.1 a ha).2 α β)
      (mixed_smooth (h.2.1 a ha).1 α β) ξ
    simp only [mul_zero,pow_zero,one_mul,baseTransform,← hf]
    refine ((FourierScale.l1 f f.integrable).2.1 η).trans ?_
    let c := C * rho ξ ^ (m - degree β)
    have hi : Integrable (K.indicator (fun _ => c)) volume :=
      (integrableOn_const h.1.measure_lt_top.ne).integrable_indicator h.1.measurableSet
    refine (integral_mono f.integrable.norm hi ?_).trans ?_
    · intro x
      rw [hf]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        exact hb a ha x ξ
      · simp only [Set.indicator_of_notMem hx, Base.mixed_zero h.1.isClosed (h.2.1 a ha).2 hx, norm_zero, le_refl]
    · rw [integral_indicator h.1.measurableSet, setIntegral_const, smul_eq_mul, mul_assoc]
  | succ k ih =>
    obtain ⟨C,hC,hb⟩ := ih α
    choose M hM hm using fun j : Fin n => ih (unitMI j + (unitMI j + α))
    refine ⟨C + ∑ j, M j, add_nonneg hC (Finset.sum_nonneg fun j _ => hM j), ?_⟩
    intro a ha ξ η
    have step := freq_step h.1 (h.2.1 a ha).2 (h.2.1 a ha).1
    rw [Nat.mul_succ, pow_add, show rho η ^ 2 = 1 + ∑ j, ‖η j‖ ^ 2 by
      unfold rho; rw [Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq]]
    rw [mul_add,mul_one,add_mul,add_mul,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
    refine add_le_add (hb a ha ξ η) (Finset.sum_le_sum fun j _ => ?_)
    have t := hm j a ha ξ η
    rw [step (unitMI j + α) β j, step α β j] at t
    exact le_trans (le_of_eq (by ring)) t

lemma Family.rapid (h : Family K m A) (s : ℝ) (α β : MI n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ ξ η, ‖baseTransform (mixed α β a) ξ η‖ ≤
      C * rho ξ ^ (m - degree β) * rho η ^ (-s) := by
  obtain ⟨k,hk⟩ := exists_nat_gt |s|
  obtain ⟨C,hC,hb⟩ := h.rapid_sq k α β
  refine ⟨C,hC,fun a ha ξ η => ?_⟩
  rw [Real.rpow_neg (rp η).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (rp η) _),mul_comm]
  apply le_trans _ (hb a ha ξ η)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (r1 η)
  push_cast
  linarith [le_abs_self s, abs_nonneg s]

lemma mix0 (a : Sym n) : mixed 0 0 a = a := zeroWord _ _ (by simp [degree])

lemma Family.value (h : Family K m A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ x ξ, ‖a (x,ξ)‖ ≤ C * rho ξ ^ m := by
  simpa [mix0,degree] using h.2.2 0 0

lemma Family.transform (h : Family K m A) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ ξ η, ‖baseTransform a ξ η‖ ≤
      C * rho ξ ^ m * rho η ^ (-s) := by
  simpa [mix0,degree] using h.rapid s 0 0

lemma weighted (f : SchwartzMap (E n) ℂ) (s : ℝ) :
    Integrable (fun ξ => rho ξ ^ s * ‖f ξ‖) := by
  obtain ⟨k,hk⟩ := exists_nat_gt |s|
  have hi : Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ k * ‖f ξ‖) := by
    simp_rw [add_pow,Finset.sum_mul,one_pow,one_mul,← pow_mul,mul_right_comm _ (↑(Nat.choose _ _) : ℝ)]
    exact integrable_finsetSum _ fun i _ => (f.integrable_pow_mul volume _).mul_const _
  refine hi.mono' (by apply Continuous.aestronglyMeasurable; exact ((show Continuous (rho (n := n)) by unfold rho; fun_prop).rpow_const (fun ξ => Or.inl (rp ξ).ne')).mul f.continuous.norm) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (rp ξ).le _) (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have e : 1 + ‖ξ‖ ^ 2 = rho ξ ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [e,← pow_mul,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (r1 ξ)
  push_cast
  linarith [le_abs_self s, abs_nonneg s]

def decay (η : E n) := rho η ^ (-((n : ℝ)+1))

lemma decay_int : Integrable (decay (n := n)) := by
  unfold decay rho
  simp_rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 1 + ‖_‖ ^ 2),
    show (1/2 : ℝ) * -((n:ℝ)+1) = -((n:ℝ)+1)/2 by ring]
  apply integrable_rpow_neg_one_add_norm_sq
  simp [E]

variable {B : Set (Sym n)}

lemma majorant (ha : Family K m A) (hb : Family L l B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ x ξ η, ‖a (x,ξ+η) * baseTransform b ξ η‖ ≤
      C * rho ξ ^ (m+l) * decay η := by
  obtain ⟨P,hP,hp⟩ := ha.value
  obtain ⟨Q,hQ,hq⟩ := hb.transform (|m| + ((n:ℝ)+1))
  refine ⟨P * 2 ^ (|m|/2) * Q, by positivity,fun a h1 b h2 x ξ η => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul ((hp a h1 x (ξ+η)).trans (mul_le_mul_of_nonneg_left
    (C01_02.weight_add m ξ η) hP)) (hq b h2 ξ η) (norm_nonneg _) (by
      have := rp ξ; have := rp η; positivity)).trans ?_
  unfold decay
  rw [Real.rpow_add (rp ξ), show -(|m| + ((n:ℝ)+1)) = -|m| + -((n:ℝ)+1) by ring,
    Real.rpow_add (rp η), Real.rpow_neg (rp η).le |m|]
  have hn := (Real.rpow_pos_of_pos (rp η) |m|).ne'
  apply le_of_eq
  field_simp

lemma base_meas (hb : ContDiff ℝ ∞ b) :
    StronglyMeasurable (fun z : E n × E n => baseTransform b z.1 z.2) := by
  unfold baseTransform fourier euclideanVolume dot
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  have := hb.continuous
  unfold Function.uncurry
  exact (by fun_prop : Continuous (fun z : (E n × E n) × E n => Complex.exp (-Complex.I * (inner ℝ z.2 z.1.2 : ℂ)))).mul (this.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))

lemma absolute (ha : Family K m {a}) (hb : Family L l {b}) (x ξ : E n) :
    Integrable (fun η => a (x,ξ + η) * baseTransform b ξ η) := by
  obtain ⟨C,_,hc⟩ := majorant ha hb
  have h := (ha.2.1 a rfl).1.continuous
  refine (decay_int.const_mul (C * rho ξ ^ (m+l))).mono' ?_
    (Eventually.of_forall (hc a rfl b rfl x ξ))
  exact ((show Continuous (fun η => a (x,ξ+η)) from h.comp (continuous_const.prodMk (continuous_const.add continuous_id))).stronglyMeasurable.mul
    ((base_meas (hb.2.1 b rfl).1).comp_measurable
      (show Measurable (fun η => (ξ,η)) by fun_prop))).aestronglyMeasurable

private def phase (x ξ : E n) := Complex.exp (Complex.I * (dot x ξ : ℂ))
private def scale (n : ℕ) := ((2 * (Real.pi : ℂ)) ^ n)⁻¹

@[simp] private lemma ph_norm (x ξ : E n) : ‖phase x ξ‖ = 1 := by
  simp [phase,Complex.norm_exp]

private lemma ph_add (x ξ η : E n) : phase x (ξ+η) = phase x ξ * phase x η := by
  simp [phase,dot,inner_add_right,mul_add,Complex.exp_add]

private lemma forward (f : E n → ℂ) (ξ : E n) :
    fourier f ξ = ∫ x, phase x (-ξ) * f x := by
  simp [fourier,phase,dot,inner_neg_right,euclideanVolume]

private lemma backward (f : E n → ℂ) (x : E n) :
    inverseFourier f x = scale n * ∫ ξ, phase x ξ * f ξ := rfl

private lemma exchange_base (hb : Family L l {b}) (f : SchwartzMap (E n) ℂ) (ζ : E n) :
    fourier (fun y => inverseFourier (fun ξ => b (y,ξ) * f ξ) y) ζ =
      scale n * ∫ ξ, baseTransform b ξ (ζ-ξ) * f ξ := by
  let F := fun y ξ => phase y (-ζ) * (phase y ξ * (b (y,ξ) * f ξ))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    obtain ⟨C,hC,hc⟩ := hb.value
    have hi : Integrable (L.indicator (fun _ => C)) volume :=
      (integrableOn_const hb.1.measure_lt_top.ne).integrable_indicator hb.1.measurableSet
    refine (hi.mul_prod (weighted f l)).mono' ?_ (Eventually.of_forall ?_)
    · have := (hb.2.1 b rfl).1.continuous
      apply Continuous.aestronglyMeasurable
      unfold Function.uncurry F phase dot
      refine Continuous.mul ?_ (Continuous.mul ?_ ((this.comp continuous_id).mul (f.continuous.comp continuous_snd))) <;> fun_prop
    rintro ⟨y,ξ⟩
    simp only [Function.uncurry,F,norm_mul,ph_norm,one_mul]
    by_cases hy : y ∈ L
    · rw [Set.indicator_of_mem hy,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc b rfl y ξ) (norm_nonneg _)
    simp [(hb.2.1 b rfl).2 y hy,hy]
  rw [forward]
  calc
    _ = scale n * ∫ y, ∫ ξ, F y ξ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [backward]
      unfold F
      rw [integral_const_mul]
      ring
    _ = _ := by
      rw [integral_integral_swap hi]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [baseTransform,forward,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [show -(ζ-ξ) = -ζ+ξ by abel,ph_add]
      unfold F
      ring


private lemma shifted_int {g : E n → ℝ} (hg : Integrable g) :
    Integrable (fun z : E n × E n => decay (z.1-z.2) * g z.2) (volume.prod volume) := by
  have hd : Continuous (decay (n := n)) :=
    (show Continuous (rho (n := n)) by unfold rho; fun_prop).rpow_const
      (fun ξ => Or.inl (rp ξ).ne')
  apply (integrable_prod_iff' _).mpr
  · refine ⟨Eventually.of_forall fun y => (decay_int.comp_sub_right y).mul_const (g y), ?_⟩
    simp_rw [norm_mul, integral_mul_const,
      show ∀ y : E n, (∫ x, ‖decay (x-y)‖) = ∫ x : E n, ‖decay x‖ from
        integral_sub_right_eq_self (fun x => ‖decay x‖)]
    exact hg.norm.const_mul _
  · exact (hd.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

private lemma exchange_freq (ha : Family K m {a}) (hb : Family L l {b})
    (f : SchwartzMap (E n) ℂ) (x : E n) :
    inverseFourier (fun ζ => a (x,ζ) *
      (scale n * ∫ ξ, baseTransform b ξ (ζ-ξ) * f ξ)) x =
      inverseFourier (fun ξ => composeSymbol a b (x,ξ) * f ξ) x := by
  let F := fun ζ ξ => phase x ζ * (a (x,ζ) * (baseTransform b ξ (ζ-ξ) * f ξ))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    obtain ⟨C,_,hc⟩ := majorant ha hb
    refine ((shifted_int (weighted f (m+l))).const_mul C).mono' ?_ (Eventually.of_forall ?_)
    · have hp : Continuous (phase x) := by unfold phase dot; fun_prop
      have h1 := ((ha.2.1 a rfl).1.continuous.comp
        (continuous_const (y := x) |>.prodMk (continuous_fst (Y := E n))))
      have h2 := (base_meas (hb.2.1 b rfl).1).comp_measurable
        (show Measurable (fun z : E n × E n => (z.2,z.1-z.2)) by fun_prop)
      exact ((hp.comp continuous_fst).stronglyMeasurable.mul (h1.stronglyMeasurable.mul
        (h2.mul (f.continuous.comp continuous_snd).stronglyMeasurable))).aestronglyMeasurable
    rintro ⟨ζ,ξ⟩
    simp only [Function.uncurry,F,norm_mul,ph_norm,one_mul]
    have ht := hc a rfl b rfl x ξ (ζ-ξ)
    rw [add_sub_cancel,norm_mul] at ht
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (le_of_eq (by ring))
  rw [backward,backward]
  congr 1
  calc
    _ = scale n * ∫ ζ, ∫ ξ, F ζ ξ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ζ
      unfold F
      rw [integral_const_mul,integral_const_mul]
      ring
    _ = _ := by
      rw [integral_integral_swap hi,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [← integral_add_left_eq_self (fun ζ => F ζ ξ) ξ]
      change _ = phase x ξ * (inverseFourier _ x * f ξ)
      rw [backward]
      simp_rw [F,ph_add,add_sub_cancel_left]
      simp only [← integral_const_mul,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with η
      ring

theorem exactComposition : Expected.exactComposition := by
  intro n K L m l a b hk hl hka hlb ha hb
  have hA := singleton_family hk hka ha
  have hB := singleton_family hl hlb hb
  refine ⟨absolute hA hB, hka.compose, ?_⟩
  intro U u x
  obtain ⟨f,hf⟩ := (FourierScale.schwartz (u.hasCompactSupport.toSchwartzMap u.contDiff)).1
  change ⇑f = fourier u at hf
  unfold Op
  rw [← hf]
  simp_rw [exchange_base hB f]
  exact exchange_freq hA hB f x

def monomial (α : MI n) (η : E n) := ∏ j, (η j : ℂ) ^ α j

lemma moment_transform (hk : IsCompact K) (h : Base K a) (ha : ContDiff ℝ ∞ a)
    (α : MI n) (ξ η : E n) :
    monomial α η * baseTransform a ξ η =
      (-Complex.I) ^ degree α * baseTransform (mixed α 0 a) ξ η := by
  by_cases hz : α = 0
  · subst α
    simp [monomial, degree,mix0]
  obtain ⟨j,hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra! ht
    exact hz (funext ht)
  let γ := α - unitMI j
  have he : α = unitMI j + γ := by
    funext i
    simp only [γ,unitMI,Pi.add_apply,Pi.sub_apply,Pi.single_apply]
    split
    · subst i; omega
    · simp
  have hd : degree α = degree γ + 1 := by
    rw [he]
    simp [degree,Finset.sum_add_distrib,unitMI,Pi.single_apply,add_comm]
  have ih := moment_transform hk h ha γ ξ η
  have hm : monomial α η = (η j : ℂ) * monomial γ η := by
    rw [he]
    simp only [monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp [unitMI]
    · intro i _ hij; simp [unitMI,hij]
    · simp
  rw [hm,mul_assoc,ih,hd,pow_succ,he]
  rw [mul_assoc _ (-Complex.I),freq_identity hk h ha]
  ring
termination_by degree α
decreasing_by change degree γ < degree α; omega

lemma moment (hk : IsCompact K) (h : Base K a) (ha : ContDiff ℝ ∞ a)
    (α : MI n) (x ξ : E n) :
    inverseFourier (fun η => monomial α η * baseTransform a ξ η) x =
      (-Complex.I) ^ degree α * mixed α 0 a (x,ξ) := by
  obtain ⟨f,hf⟩ := sliceSchwartz hk (mixed_base hk.isClosed h α 0) (mixed_smooth ha α 0) ξ
  have hi := congrFun (FourierScale.schwartz f).2.2.1 x
  rw [hf] at hi
  dsimp only at hi
  simp_rw [moment_transform hk h ha α ξ]
  conv => rhs; rw [← hi]
  unfold inverseFourier baseTransform
  rw [mul_left_comm ((-Complex.I) ^ _)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun η => by ring

def coefficient (a : Sym n) (z : E n × E n) (α : MI n) :=
  mixed 0 α a z / (∏ i, (Nat.factorial (α i) : ℂ))

def taylorError (a : Sym n) (N : ℕ) (z : E n × E n) (η : E n) :=
  a (z.1,z.2+η) - ∑ α ∈ indices n N, coefficient a z α * monomial α η

lemma remainder_formula (ha : Family K m {a}) (hb : Family L l {b}) (N : ℕ) (x ξ : E n) :
    (composeSymbol a b - expansion a b N) (x,ξ) =
      inverseFourier (fun η => taylorError a N (x,ξ) η * baseTransform b ξ η) x := by
  let G := fun α η => coefficient a (x,ξ) α *
    (phase x η * (monomial α η * baseTransform b ξ η))
  have hg (α : MI n) (_ : α ∈ indices n N) : Integrable (G α) := by
    obtain ⟨f,hf⟩ := sliceSchwartz hb.1 (mixed_base hb.1.isClosed (hb.2.1 b rfl).2 α 0)
      (mixed_smooth (hb.2.1 b rfl).1 α 0) ξ
    obtain ⟨g,hg⟩ := (FourierScale.schwartz f).1
    rw [hf] at hg
    change ⇑g = baseTransform (mixed α 0 b) ξ at hg
    unfold G
    simp_rw [moment_transform hb.1 (hb.2.1 b rfl).2 (hb.2.1 b rfl).1 α ξ, ← hg]
    apply Integrable.const_mul
    apply (g.integrable.const_mul ((-Complex.I)^degree α)).mono
    · apply Continuous.aestronglyMeasurable
      unfold phase dot
      fun_prop
    · exact Eventually.of_forall fun η => by simp
  have ht : expansion a b N (x,ξ) = scale n * ∫ η, ∑ α ∈ indices n N, G α η := by
    rw [integral_finsetSum _ hg, Finset.mul_sum]
    unfold expansion
    apply Finset.sum_congr rfl
    intro α _
    have hm := moment hb.1 (hb.2.1 b rfl).2 (hb.2.1 b rfl).1 α x ξ
    rw [backward] at hm
    unfold G coefficient
    rw [integral_const_mul,← hm]
    ring
  have hi : Integrable (fun η => phase x η * (a (x,ξ+η) * baseTransform b ξ η)) := by
    apply (absolute ha hb x ξ).mono
    · exact (show Continuous (phase x) by unfold phase dot; fun_prop).aestronglyMeasurable.mul
        (absolute ha hb x ξ).aestronglyMeasurable
    · exact Eventually.of_forall fun η => by simp
  rw [Pi.sub_apply,ht]
  change inverseFourier _ x - _ = _
  rw [backward,backward,← mul_sub,← integral_sub hi (integrable_finsetSum _ hg)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with η
  simp only [taylorError,sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  unfold G
  ring


lemma uniform_value (ha : Family K m A) (hb : Family L l B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ x ξ,
      ‖composeSymbol a b (x,ξ)‖ ≤ C * rho ξ ^ (m+l) := by
  obtain ⟨R,hr,hR⟩ := majorant ha hb
  have hd : 0 ≤ ∫ η : E n, decay η := integral_nonneg fun η => Real.rpow_nonneg (rp η).le _
  refine ⟨‖scale n‖ * R * (∫ η : E n, decay η), by positivity, ?_⟩
  intro a ha' b hb' x ξ
  have ht (η : E n) : ‖phase x η * (a (x,ξ+η) * baseTransform b ξ η)‖ ≤
      R * rho ξ ^ (m+l) * decay η := by
    rw [norm_mul,ph_norm,one_mul]
    exact hR a ha' b hb' x ξ η
  unfold composeSymbol
  rw [backward,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (decay_int.const_mul (R * rho ξ ^ (m+l))) (Eventually.of_forall ht)) (norm_nonneg _)).trans ?_
  rw [integral_const_mul]
  exact le_of_eq (by ring)


lemma Family.derivatives (ha : Family K m A) (α β : MI n) :
    Family K (m - degree β) (mixed α β '' A) := by
  refine ⟨ha.1,?_,?_⟩
  · rintro _ ⟨a,h,rfl⟩
    exact ⟨mixed_smooth (ha.2.1 a h).1 α β, mixed_base ha.1.isClosed (ha.2.1 a h).2 α β⟩
  intro γ δ
  obtain ⟨C,hC,h⟩ := ha.2.2 (γ+α) (δ+β)
  refine ⟨C,hC,?_⟩
  rintro _ ⟨a,ha',rfl⟩ x ξ
  rw [compose isOpen_univ (Set.mem_univ _) (ha.2.1 a ha').1.contDiffOn]
  have t := h a ha' x ξ
  rw [degAdd,Nat.cast_add,show m - ((degree δ : ℝ) + degree β) =
    m - degree β - degree δ by ring] at t
  exact t

lemma mixed_sum (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (α β : MI n) :
    mixed α β (a+b) = mixed α β a + mixed α β b := by
  suffices ∀ ds, partials ds (a+b) = partials ds a + partials ds b from this _
  intro ds
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    have sm' {f : Sym n} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partials ds f) := by
      exact contDiffOn_univ.mp (sm isOpen_univ hf.contDiffOn ds)
    funext z
    change fderiv ℝ (partials ds (a+b)) z v = _
    rw [ih,fderiv_add ((sm' ha).differentiable (by simp) z)
      ((sm' hb).differentiable (by simp) z)]
    rfl

def errorSymbol (N : ℕ) (a b : Sym n) := composeSymbol a b - expansion a b N

lemma error_base (hk : IsClosed K) (h : Base K a) (N : ℕ) :
    Base K (errorSymbol N a b) := by
  intro x hx ξ
  simp [errorSymbol, h.compose (b := b) x hx, expansion, h.mixed_zero hk hx]

/-- Reduction of all seminorms to a pointwise estimate and the first derivative rule. -/
lemma uniform_of_first_derivatives
    (smooth : ∀ {K L : Set (E n)} {m l : ℝ} {A B : Set (Sym n)},
      Family K m A → Family L l B → ∀ N a, a ∈ A → ∀ b, b ∈ B →
      ContDiff ℝ ∞ (errorSymbol N a b))
    (first : ∀ {K L : Set (E n)} {m l : ℝ} {A B : Set (Sym n)},
      Family K m A → Family L l B → ∀ N a, a ∈ A → ∀ b, b ∈ B →
      ∀ α β, degree α + degree β = 1 →
      mixed α β (errorSymbol N a b) =
        errorSymbol N (mixed α β a) b + errorSymbol N a (mixed α β b))
    (value : ∀ {K L : Set (E n)} {m l : ℝ} {A B : Set (Sym n)},
      Family K m A → Family L l B → ∀ N : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ x ξ,
        ‖errorSymbol N a b (x,ξ)‖ ≤ C * rho ξ ^ (m+l-N))
    (ha : Family K m A) (hb : Family L l B) (N : ℕ) :
    Family K (m+l-N) {r | ∃ a ∈ A, ∃ b ∈ B, r = errorSymbol N a b} := by
  refine ⟨ha.1,?_,?_⟩
  · rintro _ ⟨a,h,b,k,rfl⟩
    exact ⟨smooth ha hb N a h b k, error_base ha.1.isClosed (ha.2.1 a h).2 N⟩
  intro α β
  generalize he : degree α + degree β = d
  induction d generalizing α β A B m l with
  | zero =>
    obtain ⟨C,hC,t⟩ := value ha hb N
    refine ⟨C,hC,?_⟩
    rintro _ ⟨a,h,b,k,rfl⟩ x ξ
    rw [zeroWord α β he, show degree β = 0 by omega,Nat.cast_zero,sub_zero]
    exact t a h b k x ξ
  | succ d ih =>
    obtain ⟨u,v,r,s,rfl,rfl,hr⟩ :
        ∃ u v r s : MI n, α = u+r ∧ β = v+s ∧ degree r + degree s = 1 := by
      by_cases hα : 0 < degree α
      · obtain ⟨u,r,hu,hr⟩ := splitMI α hα
        exact ⟨u,β,r,0,hu,by simp,by simp [hr,show degree (0 : MI n) = 0 by simp [degree]]⟩
      · obtain ⟨v,s,hv,hs⟩ := splitMI β (by omega)
        exact ⟨α,v,0,s,by simp,hv,by simp [hs,show degree (0 : MI n) = 0 by simp [degree]]⟩
    rw [degAdd,degAdd] at he
    have hd : degree u + degree v = d := by omega
    have hA := ha.derivatives r s
    have hB := hb.derivatives r s
    obtain ⟨C,hC,hc⟩ := ih hA hb u v hd
    obtain ⟨D,hD,hd'⟩ := ih ha hB u v hd
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    rintro _ ⟨a,h,b,k,rfl⟩ x ξ
    have h' : mixed r s a ∈ mixed r s '' A := ⟨a,h,rfl⟩
    have k' : mixed r s b ∈ mixed r s '' B := ⟨b,k,rfl⟩
    rw [← compose isOpen_univ (Set.mem_univ _) (smooth ha hb N a h b k).contDiffOn,
      first ha hb N a h b k r s hr,
      mixed_sum (smooth hA hb N _ h' b k) (smooth ha hB N a h _ k'),
      Pi.add_apply, add_mul, degAdd, Nat.cast_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · convert hc _ ⟨_,h',b,k,rfl⟩ x ξ using 2
      ring_nf
    · convert hd' _ ⟨a,h,_,k',rfl⟩ x ξ using 2
      ring_nf


def TaylorBound (A : Set (Sym n)) (m : ℝ) (N : ℕ) : Prop :=
  ∃ P s : ℝ, 0 ≤ P ∧ ∀ a ∈ A, ∀ x ξ η,
    ‖taylorError a N (x,ξ) η‖ ≤ P * rho ξ ^ (m - N) * rho η ^ s

lemma remainder_majorant {N : ℕ} (ht : TaylorBound A m N) (hb : Family L l B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ x ξ η,
      ‖taylorError a N (x,ξ) η * baseTransform b ξ η‖ ≤
        C * rho ξ ^ (m+l-N) * decay η := by
  obtain ⟨P,s,hP,hp⟩ := ht
  obtain ⟨Q,hQ,hq⟩ := hb.transform (s + ((n:ℝ)+1))
  refine ⟨P * Q,mul_nonneg hP hQ,fun a h b k x ξ η => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (hp a h x ξ η) (hq b k ξ η) (norm_nonneg _)
    (by have := rp ξ; have := rp η; positivity)).trans ?_
  unfold decay
  rw [show m+l-N = (m-N)+l by ring, Real.rpow_add (rp ξ),
    show -(s + ((n:ℝ)+1)) = -s + -((n:ℝ)+1) by ring,
    Real.rpow_add (rp η), Real.rpow_neg (rp η).le s]
  have hn := (Real.rpow_pos_of_pos (rp η) s).ne'
  apply le_of_eq
  field_simp

lemma value_of_taylor (ha : Family K m A) (hb : Family L l B) (N : ℕ)
    (ht : TaylorBound A m N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ x ξ,
      ‖errorSymbol N a b (x,ξ)‖ ≤ C * rho ξ ^ (m+l-N) := by
  obtain ⟨R,hr,hR⟩ := remainder_majorant ht hb
  have hd : 0 ≤ ∫ η : E n, decay η := integral_nonneg fun η => Real.rpow_nonneg (rp η).le _
  refine ⟨‖scale n‖ * R * (∫ η : E n, decay η), by positivity, ?_⟩
  intro a h b k x ξ
  have hs := singleton_family ha.1 (ha.2.1 a h).2 (ha.symbol h)
  have hu := singleton_family hb.1 (hb.2.1 b k).2 (hb.symbol k)
  have hm (η : E n) : ‖phase x η * (taylorError a N (x,ξ) η * baseTransform b ξ η)‖ ≤
      R * rho ξ ^ (m+l-N) * decay η := by
    rw [norm_mul,ph_norm,one_mul]
    exact hR a h b k x ξ η
  unfold errorSymbol
  rw [remainder_formula hs hu,backward,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (decay_int.const_mul (R * rho ξ ^ (m+l-N))) (Eventually.of_forall hm)) (norm_nonneg _)).trans ?_
  rw [integral_const_mul]
  exact le_of_eq (by ring)

def axis (j : Fin n) : E n := EuclideanSpace.single j (1 : ℝ)
@[simp] lemma axis_apply (i j : Fin n) : axis j i = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.single, PiLp.single_apply]

lemma axis_sum (x : E n) : ∑ j, x j • axis j = x := by
  ext i
  simp

lemma norm_by_axes (f : E n →L[ℝ] ℂ) : ‖f‖ ≤ ∑ j, ‖f (axis j)‖ := by
  apply f.opNorm_le_bound (by positivity)
  intro x
  conv => lhs; rw [← axis_sum x,map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)

@[simp] lemma unitDeg (j : Fin n) : degree (unitMI j) = 1 := by
  simp [unitMI,degree,Pi.single_apply]

lemma freqWord (j : Fin n) : word 0 (unitMI j) = [(0,axis j)] := by
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp ((len 0 (unitMI j)).trans
    (by simp [show degree (0 : MI n) = 0 by simp [degree]]))
  have hm : ((0 : E n),axis j) ∈ word 0 (unitMI j) := by
    apply List.mem_append_right
    apply List.mem_map_of_mem (f := fun v : E n => ((0 : E n),v))
    exact List.mem_flatMap.mpr ⟨j,by simp,by simp [unitMI,axis]⟩
  rw [hv, List.mem_singleton] at hm
  rw [hv,hm]

lemma freqAxis (j : Fin n) (a : Sym n) (z : E n × E n) :
    mixed 0 (unitMI j) a z = fderiv ℝ a z (0,axis j) := by
  change partials (word 0 (unitMI j)) a z = _
  rw [freqWord]
  rfl

lemma index_mem {α : MI n} {N : ℕ} : α ∈ indices n N ↔ degree α < N := by
  rw [indices, Finset.mem_filter]
  refine and_iff_right_of_imp fun h => Fintype.mem_piFinset.mpr ?_
  intro i
  exact Finset.mem_range.mpr (lt_of_le_of_lt
    (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h)

lemma unit_sub (α : MI n) (j : Fin n) (h : α j ≠ 0) :
    α - unitMI j + unitMI j = α := by
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,unitMI,Pi.single_apply]
  split
  · subst i; omega
  · simp

lemma monomial_deriv (α : MI n) (η : E n) (j : Fin n) :
    HasDerivAt (fun t : ℝ => monomial α (η + t • axis j))
      ((α j : ℂ) * monomial (α - unitMI j) η) 0 := by
  let P := ∏ i ∈ Finset.univ.erase j, (η i : ℂ) ^ α i
  have e : (fun t : ℝ => monomial α (η + t • axis j)) =
      fun t : ℝ => ((η j + t : ℝ) : ℂ) ^ α j * P := by
    funext t
    unfold monomial
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    apply Finset.prod_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  have d : monomial (α - unitMI j) η = (η j : ℂ) ^ (α j - 1) * P := by
    unfold monomial
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp [unitMI]
    apply Finset.prod_congr rfl
    intro i hi
    simp [unitMI,(Finset.mem_erase.mp hi).1]
  rw [e,d]
  simpa [mul_assoc] using ((((hasDerivAt_id' (0:ℝ)).const_add (η j)).ofReal_comp.pow (α j)).mul_const P)

lemma coeff_succ (ha : ContDiff ℝ ∞ a) (z : E n × E n) (γ : MI n) (j : Fin n) :
    coefficient a z (γ + unitMI j) * ((γ+unitMI j) j : ℂ) =
      coefficient (mixed 0 (unitMI j) a) z γ := by
  unfold coefficient
  rw [compose isOpen_univ (Set.mem_univ _) ha.contDiffOn,zero_add]
  have e : (∏ i, ((γ+unitMI j) i).factorial : ℂ) =
      ((γ+unitMI j) j : ℂ) * (∏ i, ((γ i).factorial : ℂ)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => ((γ i).factorial : ℂ)) (Finset.mem_univ j),← mul_assoc]
    congr 1
    · simp [unitMI,Nat.factorial_succ]
    apply Finset.prod_congr rfl
    intro i hi
    simp [unitMI,(Finset.mem_erase.mp hi).1]
  rw [e]
  have hn : ((γ+unitMI j) j : ℂ) ≠ 0 := by simp [unitMI]; norm_cast
  rw [div_mul_eq_div_div_swap,div_mul_cancel₀ _ hn]


/-- Differentiating the truncated Taylor polynomial in direction j lowers the truncation order by one. The shift of the multi-index cancels the derivative factor against the factorial. -/
lemma poly_deriv (ha : ContDiff ℝ ∞ a) (z : E n × E n) (η : E n) (j : Fin n) (N : ℕ) :
    HasDerivAt (fun t : ℝ => ∑ α ∈ indices n (N+1), coefficient a z α * monomial α (η + t • axis j))
      (∑ α ∈ indices n N, coefficient (mixed 0 (unitMI j) a) z α * monomial α η) 0 := by
  have h := HasDerivAt.fun_sum (u := indices n (N+1))
    (fun α _ => (monomial_deriv α η j).const_mul (coefficient a z α))
  convert h using 1
  let g := fun γ => γ + unitMI j
  have hg : Set.InjOn g (↑(indices n N)) := fun _ _ _ _ he => add_right_cancel he
  have hs : (indices n N).image g ⊆ indices n (N+1) := by
    intro α hα
    obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hα
    rw [index_mem] at hγ ⊢
    unfold g
    rw [degAdd,unitDeg]
    omega
  rw [← Finset.sum_subset hs,Finset.sum_image hg]
  · apply Finset.sum_congr rfl
    intro γ _
    unfold g
    rw [← mul_assoc,coeff_succ ha,show γ + unitMI j - unitMI j = γ by funext i; simp]
  intro α hα hn
  have he : α j = 0 := by
    by_contra hne
    apply hn
    refine Finset.mem_image.mpr ⟨α-unitMI j,?_,unit_sub α j hne⟩
    rw [index_mem] at hα ⊢
    have hdeg := congrArg degree (unit_sub α j hne)
    rw [degAdd,unitDeg] at hdeg
    omega
  simp [he]

lemma monomial_diff (α : MI n) : Differentiable ℝ (fun y : E n => ∏ j, (y j : ℂ) ^ α j) := by fun_prop

lemma error_diff (ha : ContDiff ℝ ∞ a) (z : E n × E n) (N : ℕ) :
    Differentiable ℝ (taylorError a N z) := by
  unfold taylorError monomial
  apply Differentiable.sub
  · exact (ha.differentiable (by simp)).comp (show Differentiable ℝ (fun η => (z.1,z.2+η)) by fun_prop)
  apply Differentiable.fun_sum
  intro i _
  exact (monomial_diff i).const_mul _

lemma error_axis (ha : ContDiff ℝ ∞ a) (z : E n × E n) (N : ℕ) (η : E n) (j : Fin n) :
    fderiv ℝ (taylorError a (N+1) z) η (axis j) =
      taylorError (mixed 0 (unitMI j) a) N z η := by
  have hd : HasDerivAt (fun t : ℝ => η + t • axis j) (axis j) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add η
  have h := (error_diff ha z (N+1) η).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  have h1 := (ha.differentiable (by simp) (z.1,z.2+η)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ((hasDerivAt_const (0:ℝ) z.1).prodMk (hd.const_add z.2)) (by simp)
  unfold taylorError
  rw [freqAxis]
  exact h.unique (h1.sub (poly_deriv ha z η j N))

lemma error_zero (a : Sym n) (z : E n × E n) (N : ℕ) :
    taylorError a (N+1) z 0 = 0 := by
  unfold taylorError
  rw [Finset.sum_eq_single 0]
  · simp [coefficient,monomial,mix0]
  · intro α _ hn
    obtain ⟨j,hj⟩ : ∃ j, α j ≠ 0 := by
      by_contra! h; exact hn (funext h)
    unfold monomial
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]),mul_zero]
  · simp [index_mem,degree]


/-- Induct on the truncation order, bounding the differential on the closed ball of radius ‖η‖ by the errors for frequency derivatives of the symbol. -/
lemma taylor_estimate (ha : Family K m A) (N : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ a ∈ A, ∀ x ξ η,
      ‖taylorError a N (x,ξ) η‖ ≤ P * rho ξ ^ (m - N) * rho η ^ ((N:ℝ) + |m-N|) := by
  induction N generalizing m A with
  | zero =>
    obtain ⟨C,hC,h⟩ := ha.value
    refine ⟨C * 2 ^ (|m|/2),by positivity,fun a ha x ξ η => ?_⟩
    simp [taylorError,indices]
    exact (h a ha x (ξ+η)).trans ((mul_le_mul_of_nonneg_left
      (C01_02.weight_add m ξ η) hC).trans (le_of_eq (by ring)))
  | succ N ih =>
    have hf (j : Fin n) : Family K (m-1) (mixed 0 (unitMI j) '' A) := by
      simpa using ha.derivatives 0 (unitMI j)
    choose P hP hp using fun j => ih (hf j)
    refine ⟨∑ j, P j, Finset.sum_nonneg fun j _ => hP j, ?_⟩
    intro a h x ξ η
    let s := (N:ℝ) + |m-1-N|
    let M := (∑ j, P j) * rho ξ ^ (m-1-N) * rho η ^ s
    have hb (v : E n) (hv : v ∈ Metric.closedBall (0 : E n) ‖η‖) :
        ‖fderiv ℝ (taylorError a (N+1) (x,ξ)) v‖ ≤ M := by
      have hv' : ‖v‖ ≤ ‖η‖ := by simpa [Metric.mem_closedBall] using hv
      have hr : rho v ≤ rho η :=
        Real.sqrt_le_sqrt (by gcongr)
      apply (norm_by_axes _).trans
      unfold M
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [error_axis (ha.2.1 a h).1]
      exact (hp j _ ⟨a,h,rfl⟩ x ξ v).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (rp v).le hr (by positivity))
        (mul_nonneg (hP j) (Real.rpow_nonneg (rp ξ).le _)))
    have ht := (convex_closedBall (0 : E n) ‖η‖).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => error_diff (ha.2.1 a h).1 (x,ξ) (N+1) v) hb
      (Metric.mem_closedBall_self (norm_nonneg _)) (show η ∈ Metric.closedBall (0 : E n) ‖η‖ by simp)
    rw [error_zero,sub_zero,sub_zero] at ht
    have hη : ‖η‖ ≤ rho η := by
      unfold rho
      exact Real.le_sqrt_of_sq_le (by simp)
    have hm : 0 ≤ M := by
      have := Finset.sum_nonneg (s := Finset.univ) fun j _ => hP j
      have := rp ξ
      have := rp η
      unfold M; positivity
    refine ht.trans ((mul_le_mul_of_nonneg_left hη hm).trans ?_)
    rw [Nat.cast_succ,show m - ((N:ℝ)+1) = m-1-N by ring,
      show (N:ℝ)+1 + |m-1-N| = s+1 by unfold s; ring, Real.rpow_add_one (rp η).ne']
    unfold M
    exact le_of_eq (by ring)

lemma taylor_bound (ha : Family K m A) (N : ℕ) : TaylorBound A m N := by
  obtain ⟨P,hP,h⟩ := taylor_estimate ha N
  exact ⟨P,_,hP,h⟩



abbrev Dir (n : ℕ) := Fin n ⊕ Fin n
def vec : Dir n → E n × E n
  | .inl j => (axis j,0)
  | .inr j => (0,axis j)

def component : Dir n → (E n × E n →L[ℝ] ℝ)
  | .inl j => (EuclideanSpace.proj j).comp (.fst ℝ _ _)
  | .inr j => (EuclideanSpace.proj j).comp (.snd ℝ _ _)

lemma reconstruct (v : E n × E n) : ∑ i, component i v • vec i = v := by
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · simp [Prod.fst_sum,vec,component,axis_sum]
  · simp [Prod.snd_sum,vec,component,axis_sum]

lemma decomp (f : E n × E n →L[ℝ] ℂ) :
    f = ∑ i, (component i).smulRight (f (vec i)) := by
  apply ContinuousLinearMap.ext; intro v
  conv => lhs; rw [← reconstruct v,map_sum]
  simp

lemma norm_by_vec (f : E n × E n →L[ℝ] ℂ) :
    ‖f‖ ≤ ∑ i, ‖component i‖ * ‖f (vec i)‖ := by
  conv => lhs; rw [decomp f]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    ((component i).norm_smulRight_apply _).le)

/-- Local domination by a single integrable function in a neighborhood of each parameter. -/
def Dom (F : E n × E n → E n → ℂ) : Prop :=
  ∀ z, ∃ g : E n → ℝ, Integrable g ∧ ∀ᶠ w in 𝓝 z, ∀ η, ‖F w η‖ ≤ g η

lemma Dom.add {F G : E n × E n → E n → ℂ} (h : Dom F) (k : Dom G) :
    Dom (fun z η => F z η + G z η) := by
  intro z
  obtain ⟨g,hg,h1⟩ := h z
  obtain ⟨f,hf,h2⟩ := k z
  refine ⟨g+f,hg.add hf,?_⟩
  filter_upwards [h1,h2] with w hw hw' η
  exact (norm_add_le _ _).trans (add_le_add (hw η) (hw' η))

lemma Dom.int {F : E n × E n → E n → ℂ} (h : Dom F) (z : E n × E n)
    (hc : Continuous (F z)) : Integrable (F z) := by
  obtain ⟨g,hg,h1⟩ := h z
  exact hg.mono' hc.aestronglyMeasurable (Eventually.of_forall h1.self_of_nhds)


/-- Differentiate under the integral from bounds on the coordinate derivatives. Reconstruct the full differential to obtain measurability and an integrable operator norm bound. -/
lemma integral_diff {F : E n × E n → E n → ℂ} {G : Dir n → E n × E n → E n → ℂ}
    (hf : Dom F) (hc : ∀ z, Continuous (F z))
    (hd : ∀ η, Differentiable ℝ (fun z => F z η))
    (hg : ∀ i, Dom (G i)) (hk : ∀ i z, Continuous (G i z))
    (he : ∀ i z η, fderiv ℝ (fun w => F w η) z (vec i) = G i z η) :
    Differentiable ℝ (fun z => ∫ η, F z η) ∧
    ∀ i z, fderiv ℝ (fun w => ∫ η, F w η) z (vec i) = ∫ η, G i z η := by
  let D := fun z η => fderiv ℝ (fun w => F w η) z
  have main (z : E n × E n) : Integrable (D z) ∧
      HasFDerivAt (fun w => ∫ η, F w η) (∫ η, D z η) z := by
    choose g gi gb using fun i => hg i z
    let H := fun η => ∑ i, ‖component i‖ * g i η
    have hi : Integrable H :=
      integrable_finsetSum _ fun i _ => (gi i).const_mul _
    have hm : Continuous (D z) := by
      have eq : D z = fun η => ∑ i, (component i).smulRight (G i z η) := by
        funext η
        rw [decomp (D z η)]
        simp only [D,he]
      rw [eq]
      exact continuous_finsetSum _ fun i _ =>
        (ContinuousLinearMap.smulRightL ℝ _ ℂ (component i)).continuous.comp (hk i z)
    let S := {w | ∀ i η, ‖G i w η‖ ≤ g i η}
    have hs : S ∈ 𝓝 z := eventually_all.mpr gb
    have hb (w) (hw : w ∈ S) (η) : ‖D w η‖ ≤ H η := by
      apply (norm_by_vec _).trans
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      unfold D
      rw [he]
      exact hw i η
    exact ⟨hi.mono' hm.aestronglyMeasurable (Eventually.of_forall (hb z (mem_of_mem_nhds hs))),
      hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D) hs
        (Eventually.of_forall fun w => (hc w).aestronglyMeasurable)
        (hf.int z (hc z)) hm.aestronglyMeasurable
        (Eventually.of_forall fun η w hw => hb w hw η) hi
        (Eventually.of_forall fun η w _ => (hd η w).hasFDerivAt)⟩
  refine ⟨fun z => (main z).2.differentiableAt,fun i z => ?_⟩
  rw [(main z).2.fderiv,ContinuousLinearMap.integral_apply (main z).1]
  simp only [D,he]

def baseInt (b : Sym n) (η : E n) (z : E n × E n) (y : E n) :=
  phase y (-η) * b (y,z.2)

lemma baseInt_cont (hb : ContDiff ℝ ∞ b) (η : E n) (z : E n × E n) :
    Continuous (baseInt b η z) :=
  (show Continuous (fun y => phase y (-η)) by unfold phase dot; fun_prop).mul
    (hb.continuous.comp (continuous_id.prodMk continuous_const))

lemma baseInt_dom (hl : IsCompact L) (h : Base L b) (hb : ContDiff ℝ ∞ b) (η : E n) :
    Dom (baseInt b η) := by
  intro z
  obtain ⟨C,hC⟩ := (hl.prod (isCompact_closedBall z.2 1)).exists_bound_of_continuousOn
    hb.continuous.continuousOn
  refine ⟨L.indicator (fun _ => C),
    (integrableOn_const hl.measure_lt_top.ne).integrable_indicator hl.measurableSet,?_⟩
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds z.2
    (by norm_num : (0:ℝ) < 1))] with w hw y
  by_cases hy : y ∈ L
  · rw [Set.indicator_of_mem hy,baseInt,norm_mul,ph_norm,one_mul]
    exact hC (y,w.2) ⟨hy,hw⟩
  simp [Set.indicator_of_notMem hy, baseInt,h y hy]


lemma base_diff (hl : IsCompact L) (h : Base L b) (hb : ContDiff ℝ ∞ b) (η : E n) :
    Differentiable ℝ (fun z : E n × E n => baseTransform b z.2 η) ∧
    ∀ (i : Dir n) (z : E n × E n), fderiv ℝ (fun w : E n × E n =>
      baseTransform b w.2 η) z (vec i) =
        Sum.elim (fun _ => (0:ℂ)) (fun j => baseTransform (mixed 0 (unitMI j) b) z.2 η) i := by
  let G : Dir n → E n × E n → E n → ℂ :=
    Sum.elim (fun _ => 0) (fun j => baseInt (mixed 0 (unitMI j) b) η)
  have hd (y : E n) (z : E n × E n) :
      HasFDerivAt (fun w : E n × E n => baseInt b η w y)
        (phase y (-η) • (fderiv ℝ b (y,z.2)).comp
          ((0 : E n × E n →L[ℝ] E n).prod (.snd ℝ _ _))) z :=
    ((hb.differentiable (by simp) (y,z.2)).hasFDerivAt.comp z
      ((hasFDerivAt_const y z (𝕜 := ℝ)).prodMk (hasFDerivAt_snd (𝕜 := ℝ)))).const_mul _
  have hg : ∀ i, Dom (G i) := by
    rintro (j|j)
    · exact fun _ => ⟨0,integrable_zero _ _ _,Eventually.of_forall fun _ _ => by simp [G]⟩
    exact baseInt_dom hl (mixed_base hl.isClosed h _ _) (mixed_smooth hb _ _) _
  have hk : ∀ i z, Continuous (G i z) := by
    rintro (j|j) z
    · exact continuous_const
    exact baseInt_cont (mixed_smooth hb _ _) _ _
  have he : ∀ i z y, fderiv ℝ (fun w => baseInt b η w y) z (vec i) = G i z y := by
    rintro (j|j) z y <;> rw [(hd y z).fderiv] <;>
      simp [G,vec,baseInt,freqAxis,show ((0:E n),(0:E n)) = (0 : E n × E n) by rfl]
  have H := integral_diff (baseInt_dom hl h hb η) (baseInt_cont hb η)
    (fun y z => (hd y z).differentiableAt) hg hk he
  have eq (z : E n × E n) (a : Sym n) :
      baseTransform a z.2 η = ∫ y, baseInt a η z y := by
    simp [baseTransform,fourier,euclideanVolume,phase,baseInt,dot,inner_neg_right]
  simp_rw [eq]
  refine ⟨H.1,?_⟩
  rintro (j|j) z <;> rw [H.2] <;> simp [G]

def dirX : Dir n → MI n := Sum.elim unitMI (fun _ => 0)
def dirF : Dir n → MI n := Sum.elim (fun _ => 0) unitMI
def part (i : Dir n) := mixed (dirX i) (dirF i)

lemma part_eq (i : Dir n) (a : Sym n) (z : E n × E n) :
    part i a z = fderiv ℝ a z (vec i) := by
  cases i with
  | inr j => exact freqAxis j a z
  | inl j =>
    have hw : word (unitMI j) 0 = [(axis j,0)] := by
      obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp ((len (unitMI j) 0).trans
        (by simp [show degree (0 : MI n) = 0 by simp [degree]]))
      have hm : (axis j, (0 : E n)) ∈ word (unitMI j) 0 := by
        apply List.mem_append_left
        apply List.mem_map_of_mem (f := fun v : E n => (v,(0 : E n)))
        exact List.mem_flatMap.mpr ⟨j,by simp,by simp [unitMI,axis]⟩
      rw [hv,List.mem_singleton] at hm
      rw [hv,hm]
    change partials (word (unitMI j) 0) a z = _
    rw [hw]
    rfl


lemma part_smooth (ha : ContDiff ℝ ∞ a) (i : Dir n) : ContDiff ℝ ∞ (part i a) :=
  mixed_smooth ha _ _

lemma along (a : Sym n) (ha : Differentiable ℝ a) (z : E n × E n) (i : Dir n) :
    HasDerivAt (fun t : ℝ => a (z + t • vec i)) (part i a z) 0 := by
  rw [part_eq]
  have hd : HasDerivAt (fun t : ℝ => z + t • vec i) (vec i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (vec i)).const_add z
  exact (ha z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)

lemma part_mixed (ha : ContDiff ℝ ∞ a) (i : Dir n) (α β : MI n) :
    part i (mixed α β a) = mixed α β (part i a) := by
  unfold part
  funext z
  rw [compose isOpen_univ (Set.mem_univ _) ha.contDiffOn,
      compose isOpen_univ (Set.mem_univ _) ha.contDiffOn,add_comm (dirX i),add_comm (dirF i)]

lemma taylor_diff_z (ha : ContDiff ℝ ∞ a) (N : ℕ) (η : E n) :
    Differentiable ℝ (fun z => taylorError a N z η) := by
  unfold taylorError coefficient
  refine Differentiable.sub ?_ (Differentiable.fun_sum fun α _ => ?_)
  · exact (ha.differentiable (by simp)).comp
      (show Differentiable ℝ (fun z : E n × E n => (z.1,z.2+η)) by fun_prop)
  simp only [div_eq_mul_inv]
  exact (((mixed_smooth ha 0 α).differentiable (by simp)).mul_const _).mul_const _

lemma taylor_along (ha : ContDiff ℝ ∞ a) (N : ℕ) (z : E n × E n) (η : E n) (i : Dir n) :
    HasDerivAt (fun t : ℝ => taylorError a N (z+t • vec i) η)
      (taylorError (part i a) N z η) 0 := by
  unfold taylorError coefficient
  apply HasDerivAt.sub
  · have he : (fun t : ℝ => ((z+t • vec i).1,(z+t • vec i).2+η)) =
        fun t : ℝ => (z.1,z.2+η)+t • vec i := by
      funext t
      apply Prod.ext <;> simp [add_right_comm]
    convert along a (ha.differentiable (by simp)) (z.1,z.2+η) i using 1
    exact congrArg (fun f => fun t => a (f t)) he
  · apply HasDerivAt.fun_sum
    intro α _
    rw [← part_mixed ha]
    exact ((along _ ((mixed_smooth ha _ _).differentiable (by simp)) z i).div_const _).mul_const _

lemma phase_along (z : E n × E n) (η : E n) (i : Dir n) :
    HasDerivAt (fun t : ℝ => phase (z+t • vec i).1 η)
      (phase z.1 η * (Complex.I * (dot (vec i).1 η : ℂ))) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const (dot (vec i).1 η)).const_add
    (dot z.1 η)).ofReal_comp.const_mul Complex.I).cexp
  simpa [phase,dot,inner_add_left,real_inner_smul_left] using h

def integrand (a b : Sym n) (N : ℕ) (z : E n × E n) (η : E n) :=
  phase z.1 η * (taylorError a N z η * baseTransform b z.2 η)

lemma phase_diff (η : E n) : Differentiable ℝ (fun z : E n × E n => phase z.1 η) := by
  unfold phase dot
  simp_rw [real_inner_comm η _]
  change Differentiable ℝ (fun z : E n × E n => Complex.exp (Complex.I * ((innerSL ℝ η z.1 : ℝ) : ℂ)))
  fun_prop

lemma integrand_diff (ha : ContDiff ℝ ∞ a) (hl : IsCompact L) (h : Base L b)
    (hb : ContDiff ℝ ∞ b) (N : ℕ) (η : E n) :
    Differentiable ℝ (fun z => integrand a b N z η) := by
  have hp := phase_diff η
  exact hp.mul ((taylor_diff_z ha N η).mul (base_diff hl h hb η).1)

lemma integrand_cont (ha : ContDiff ℝ ∞ a) (hl : IsCompact L) (h : Base L b)
    (hb : ContDiff ℝ ∞ b) (N : ℕ) (z : E n × E n) :
    Continuous (integrand a b N z) := by
  obtain ⟨f,hf⟩ := sliceSchwartz hl h hb z.2
  have hc : Continuous (baseTransform b z.2) := by
    unfold baseTransform
    rw [← hf]
    exact (FourierScale.l1 f f.integrable).1
  exact (show Continuous (phase z.1) by unfold phase dot; fun_prop).mul
    ((error_diff ha z N).continuous.mul hc)


/-- The derivative of the phase is transferred to the second symbol by the base Fourier identity. Both types of coordinate derivative then satisfy the same product rule. -/
lemma integrand_rule (ha : ContDiff ℝ ∞ a) (hl : IsCompact L) (h : Base L b)
    (hb : ContDiff ℝ ∞ b) (N : ℕ) (i : Dir n) (z : E n × E n) (η : E n) :
    fderiv ℝ (fun w => integrand a b N w η) z (vec i) =
      integrand (part i a) b N z η + integrand a (part i b) N z η := by
  have hd := along _ (integrand_diff ha hl h hb N η) z i
  rw [part_eq] at hd
  have hu := along _ (base_diff hl h hb η).1 z i
  rw [part_eq,(base_diff hl h hb η).2] at hu
  have he := hd.unique ((phase_along z η i).mul ((taylor_along ha N z η i).mul hu))
  rw [he]
  have aux :
      Complex.I * (dot (vec i).1 η : ℂ) * baseTransform b z.2 η +
        Sum.elim (fun _ => (0:ℂ)) (fun j => baseTransform (mixed 0 (unitMI j) b) z.2 η) i =
        baseTransform (part i b) z.2 η := by
    cases i with
    | inl j =>
      have hh := freq_identity hl h hb 0 0 j z.2 η
      rw [add_zero,mix0] at hh
      simp [vec,axis,dot,EuclideanSpace.inner_single_left,part,dirX,dirF]
      rw [mul_assoc,← hh,← mul_assoc]
      simp [Complex.I_mul_I]
    | inr j => simp [vec,dot,part,dirX,dirF]
  unfold integrand
  simp only [zero_smul,add_zero]
  rw [← aux]
  ring

lemma integrand_dom (ha : Family K m A) (hb : Family L l B) (N : ℕ)
    (h : a ∈ A) (k : b ∈ B) : Dom (integrand a b N) := by
  obtain ⟨C,hC,hbnd⟩ := remainder_majorant (taylor_bound ha N) hb
  let W := fun z : E n × E n => C * rho z.2 ^ (m+l-N)
  have hw : Continuous W :=
    continuous_const.mul (((show Continuous (rho (n := n)) by unfold rho; fun_prop).comp
      continuous_snd).rpow_const fun z => Or.inl (rp z.2).ne')
  intro z
  refine ⟨_,decay_int.const_mul (W z + 1),?_⟩
  filter_upwards [hw.continuousAt.eventually (gt_mem_nhds (lt_add_one (W z)))] with w hw' η
  rw [integrand,norm_mul,ph_norm,one_mul]
  exact (hbnd a h b k w.1 w.2 η).trans (mul_le_mul_of_nonneg_right
    (le_of_lt hw') (Real.rpow_nonneg (rp η).le _))

lemma Family.part_family (ha : Family K m A) (i : Dir n) :
    Family K (m - degree (dirF i)) (part i '' A) := ha.derivatives _ _

lemma integral_error (ha : Family K m A) (hb : Family L l B) (N : ℕ)
    (h : a ∈ A) (k : b ∈ B) :
    errorSymbol N a b = fun z => scale n * ∫ η, integrand a b N z η := by
  funext z
  obtain ⟨x,ξ⟩ := z
  exact remainder_formula (singleton_family ha.1 (ha.2.1 a h).2 (ha.symbol h))
    (singleton_family hb.1 (hb.2.1 b k).2 (hb.symbol k)) N x ξ

lemma error_rule (ha : Family K m A) (hb : Family L l B) (N : ℕ)
    (h : a ∈ A) (k : b ∈ B) :
    Differentiable ℝ (errorSymbol N a b) ∧
    ∀ i, part i (errorSymbol N a b) =
      errorSymbol N (part i a) b + errorSymbol N a (part i b) := by
  have h1 := (ha.2.1 a h).1
  obtain ⟨h2,h3⟩ := hb.2.1 b k
  have ua (i) : part i a ∈ part i '' A := ⟨a,h,rfl⟩
  have ub (i) : part i b ∈ part i '' B := ⟨b,k,rfl⟩
  have d1 (i) := integrand_dom (ha.part_family i) hb N (ua i) k
  have d2 (i) := integrand_dom ha (hb.part_family i) N h (ub i)
  have c1 (i) := integrand_cont (part_smooth h1 i) hb.1 h3 h2 N
  have c2 (i) := integrand_cont (b := part i b) h1 hb.1 (mixed_base hb.1.isClosed h3 _ _)
    (part_smooth h2 i) N
  obtain ⟨hd,hr⟩ := integral_diff (integrand_dom ha hb N h k) (integrand_cont h1 hb.1 h3 h2 N)
    (integrand_diff h1 hb.1 h3 h2 N) (fun i => (d1 i).add (d2 i))
    (fun i z => (c1 i z).add (c2 i z)) (integrand_rule h1 hb.1 h3 h2 N)
  rw [integral_error ha hb N h k]
  refine ⟨hd.const_mul _,fun i => ?_⟩
  funext z
  rw [part_eq,((hd z).hasFDerivAt.const_mul (scale n)).fderiv,
    smul_apply,smul_eq_mul,hr,integral_add ((d1 i).int z (c1 i z))
      ((d2 i).int z (c2 i z)),mul_add,Pi.add_apply,
    integral_error (ha.part_family i) hb N (ua i) k,integral_error ha (hb.part_family i) N h (ub i)]


/-- Iterate the first derivative rule for derivatives of both symbols. The differential in any fixed direction is a finite linear combination of coordinate derivatives. -/
lemma error_smooth (ha : Family K m A) (hb : Family L l B) (N : ℕ)
    (h : a ∈ A) (k : b ∈ B) : ContDiff ℝ ∞ (errorSymbol N a b) := by
  apply contDiff_infty.mpr
  intro d
  induction d generalizing a b A B m l with
  | zero =>
    simpa using (error_rule ha hb N h k).1.continuous
  | succ d ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    obtain ⟨hd,hr⟩ := error_rule ha hb N h k
    refine ⟨hd, by simp,fun v => ?_⟩
    have he : (fun z => fderiv ℝ (errorSymbol N a b) z v) =
        fun z => ∑ i, component i v • part i (errorSymbol N a b) z := by
      funext z
      conv => lhs; rw [← reconstruct v,map_sum]
      simp [part_eq]
    rw [he]
    apply ContDiff.sum
    intro i _
    rw [hr]
    have h' : part i a ∈ part i '' A := ⟨a,h,rfl⟩
    have k' : part i b ∈ part i '' B := ⟨b,k,rfl⟩
    exact (contDiff_const (c := component i v)).smul ((ih (ha.part_family i) hb h' k).add (ih ha (hb.part_family i) h k'))

lemma unit_pair (α β : MI n) (h : degree α + degree β = 1) :
    ∃ i : Dir n, α = dirX i ∧ β = dirF i := by
  have aux (γ : MI n) (hγ : γ ≠ 0) : ∃ j, γ j ≠ 0 := by
    by_contra! h0
    exact hγ (funext h0)
  have zero (γ : MI n) (hz : degree γ = 0) : γ = 0 := by
    funext j
    have le : γ j ≤ degree γ :=
      Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact Nat.eq_zero_of_le_zero (hz ▸ le)
  by_cases hα : α = 0
  · subst α
    obtain ⟨j,hj⟩ := aux β (by intro he; simp [he,degree] at h)
    have hd := congrArg degree (unit_sub β j hj)
    rw [degAdd,unitDeg] at hd
    have ht := unit_sub β j hj
    rw [zero (β - unitMI j) (by omega),zero_add] at ht
    exact ⟨.inr j,rfl,ht.symm⟩
  obtain ⟨j,hj⟩ := aux α hα
  have hd := congrArg degree (unit_sub α j hj)
  rw [degAdd,unitDeg] at hd
  have ht := unit_sub α j hj
  rw [zero (α - unitMI j) (by omega),zero_add] at ht
  exact ⟨.inl j,ht.symm,zero β (by omega)⟩

theorem uniformExpansion : Expected.uniformExpansion := by
  intro n K L m l A B ha hb N
  apply uniform_of_first_derivatives _ _ _ ha hb N
  · intro K L m l A B hA hB N a h b k
    exact error_smooth hA hB N h k
  · intro K L m l A B hA hB N a h b k α β hd
    obtain ⟨i,rfl,rfl⟩ := unit_pair α β hd
    exact (error_rule hA hB N h k).2 i
  · intro K L m l A B hA hB N
    exact value_of_taylor hA hB N (taylor_bound hA N)

theorem symbolExpansion : Expected.symbolExpansion :=
  symbolExpansion_of_uniform uniformExpansion

end JointExpansions.AN19.CompactComposition
