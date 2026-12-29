import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.KernelLimit
variable {n : ℕ} {U : Opens (E n)}

theorem exists_cutoff (n : ℕ) : ∃ χ : E n → ℂ, FrequencyCutoff χ := by
  let b : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => (b x : ℂ), Complex.ofRealCLM.contDiff.comp b.contDiff, ?_, ?_⟩
  · exact b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [show b x = 1 from hx]

theorem unique {p} {K L : Kernel U} (hK : IsAmplitudeKernel p K)
    (hL : IsAmplitudeKernel p L) : K = L := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  exact ContinuousLinearMap.ext fun φ => tendsto_nhds_unique (hK χ hχ φ) (hL χ hχ φ)

theorem open_offDiag (U : Opens (E n)) : IsOpen (offDiag U) :=
  (kernelDomain U).isOpen.inter (isOpen_ne_fun continuous_fst continuous_snd)

theorem localBounds : Expected.localBounds := by
  intro n U p K k hk j S hs hc
  apply hc.exists_bound_of_continuousOn
  apply ContinuousOn.mono _ hs
  intro z hz
  exact ((hk.1.contDiffAt ((open_offDiag U).mem_nhds hz)).continuousAt_iteratedFDeriv
    (k := j) (by simp)).continuousWithinAt

section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem smooth_partials {S : Set W} (hS : IsOpen S) {f : W → ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (ds : List W) : ContDiffOn ℝ ∞ (partials ds f) S := by
  induction ds with
  | nil => exact hf
  | cons v ds ih =>
    exact (ih.fderiv_of_isOpen (m := ∞) hS (by simp)).clm_apply (contDiffOn_const (c := v))

theorem pull_partials {S : Set W} (hS : IsOpen S) {f : W → ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (L : V →L[ℝ] W) (ds : List V) (z : V) (hz : L z ∈ S) :
    partials ds (f ∘ L) z = partials (ds.map L) f (L z) := by
  induction ds generalizing z with
  | nil => rfl
  | cons v ds ih =>
    have e : partials ds (f ∘ L) =ᶠ[𝓝 z] (partials (ds.map L) f ∘ L) :=
      (L.continuous.continuousAt.eventually (hS.mem_nhds hz)).mono ih
    have d := ((smooth_partials hS hf (ds.map L)).contDiffAt
      (hS.mem_nhds hz)).differentiableAt (by simp)
    rw [List.map_cons]
    change fderiv ℝ (partials ds (f ∘ L)) z v = _
    rw [e.fderiv_eq, (d.hasFDerivAt.comp z L.hasFDerivAt).fderiv]
    rfl

theorem partials_zero_dir (ds : List W) (f : W → ℂ) (h : 0 ∈ ds) :
    partials ds f = 0 := by
  induction ds with
  | nil => simp at h
  | cons v ds ih =>
    change (fun z => fderiv ℝ (partials ds f) z v) = 0
    rcases List.mem_cons.mp h with rfl | h
    · ext z; simp
    · rw [ih h]
      ext z; simp
end

theorem leftAmplitude : Expected.leftAmplitude := by
  intro n U m a ha
  let L : E n × E n × E n →L[ℝ] E n × E n :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  refine ⟨ha.1, ha.2.1.comp L.contDiff.contDiffOn (fun w hw => ⟨hw.1, trivial⟩), ?_⟩
  intro K hK hc T _ _ α γ β
  obtain ⟨C,hC,h⟩ := ha.2.2 K hK hc α β
  refine ⟨C,hC,?_⟩
  intro x hx y _ ξ
  rw [show left a = a ∘ L from rfl, pull_partials (ha.1.prod isOpen_univ) ha.2.1 L _
    _ (show L (x,y,ξ) ∈ _ from ⟨hK hx, trivial⟩)]
  simp only [List.map_append, List.map_map]
  cases coords γ with
  | nil => rw [List.map_nil, List.append_nil]; exact h x hx ξ
  | cons v vs =>
    rw [partials_zero_dir _ _ (by
      simp only [List.mem_append, List.map_cons]
      exact Or.inl (Or.inr (List.mem_cons.mpr (.inl rfl)))), Pi.zero_apply, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/- Schwartz decay and absolute convergence of the left action -/
theorem rho_pow_integrable (m : ℝ) (u : TestSpace U) :
    Integrable (fun ξ => rho ξ ^ m * ‖fourier u ξ‖) := by
  obtain ⟨g,hg⟩ := (FourierScale.schwartz
    (n := n) (u.hasCompactSupport.toSchwartzMap u.contDiff)).1
  change ⇑g = fourier u at hg
  rw [← hg]
  obtain ⟨k,hk⟩ := exists_nat_gt m
  have hr (ξ : E n) : 1 ≤ rho ξ := by
    unfold rho
    exact Real.one_le_sqrt.mpr (by simp)
  have hc : Continuous (fun ξ : E n => rho ξ ^ m) :=
    (show Continuous (rho (n := n)) by unfold rho; fun_prop).rpow_const
      (fun ξ => .inl (zero_lt_one.trans_le (hr ξ)).ne')
  apply ((g.integrable.norm.add (g.integrable_pow_mul volume k)).const_mul
    ((2:ℝ)^k)).mono' (hc.mul g.continuous.norm).aestronglyMeasurable
  filter_upwards with ξ
  dsimp
  rw [abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (zero_le_one.trans (hr ξ)) _) (norm_nonneg _))]
  have h : rho ξ ^ m ≤ rho ξ ^ k := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (hr ξ) hk.le
  have hb : rho ξ ≤ 1 + ‖ξ‖ := by
    unfold rho
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg ξ]
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rcases le_total ‖ξ‖ 1 with hs | hs
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg (norm_nonneg ξ) k) (norm_nonneg (g ξ)))) (by positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (hr ξ))
      (by linarith) k) (norm_nonneg _)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (norm_nonneg (g ξ))) (by positivity))
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (hr ξ))
      (by linarith) k) (norm_nonneg _)


theorem symbol_bound {m : ℝ} {a : Sym n} (ha : IsSymbol U m a)
    {S} (hs : S ⊆ (U : Set _)) (hc : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ ξ, ‖a (x,ξ)‖ ≤ C * rho ξ ^ m := by
  have hz : coords (0 : MI n) = [] := by simp [coords, List.flatMap_eq_nil_iff]
  simpa [mixed, hz, partials] using ha.2.2 S hs hc 0 0

theorem norm_phaseInput {a : Sym n} (u : TestSpace U) (ξ x : E n) :
    ‖phaseInput a u ξ x‖ = ‖a (x,ξ)‖ * ‖fourier u ξ‖ := by
  unfold phaseInput
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]

theorem absolute_zero {m : ℝ} {a : Sym n} (ha : IsSymbol U m a)
    (u : TestSpace U) {S} (hs : S ⊆ (U : Set _)) (hc : IsCompact S) :
    ∃ B : E n → ℝ, Integrable B ∧ ∀ ξ, ∀ x ∈ S, ‖phaseInput a u ξ x‖ ≤ B ξ := by
  obtain ⟨C,_,h⟩ := symbol_bound ha hs hc
  refine ⟨_, (rho_pow_integrable m u).const_mul C, ?_⟩
  intro ξ x hx
  rw [norm_phaseInput, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x hx ξ) (norm_nonneg _)

def wave (x ξ : E n) := Complex.exp (Complex.I * (dot x ξ : ℂ))

theorem wave_cont : Continuous (fun z : E n × E n => wave z.1 z.2) := by
  unfold wave dot
  fun_prop

theorem continuous_weighted {m : ℝ} {a : Sym n} (ha : IsSymbol U m a)
    (v : TestSpace U) : Continuous (fun z : E n × E n => a z * v z.1) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : z.1 ∈ tsupport v
  · exact (ha.2.1.continuousOn.continuousAt
      ((U.isOpen.prod isOpen_univ).mem_nhds ⟨v.tsupport_subset h, trivial⟩)).mul
        (v.contDiff.continuous.comp continuous_fst).continuousAt
  · apply (continuousAt_const (x := z) (y := (0 : ℂ))).congr
    filter_upwards [continuousAt_fst.eventually (isClosed_tsupport v |>.isOpen_compl |>.mem_nhds h)]
      with w hw
    simp [image_eq_zero_of_notMem_tsupport hw]

/- Cutoff removal after pairing in both base variables -/
def tested {U : Opens (E n)} (p : E n × E n × E n → ℂ) (φ : KernelTest U)
    (ξ : E n) (z : E n × E n) := wave (z.1 - z.2) ξ * (p (z.1,z.2,ξ) * φ z)

def coeff (n : ℕ) := ((2 * (Real.pi : ℂ)) ^ n)⁻¹

theorem tested_cut_cont {m : ℝ} {p : E n × E n × E n → ℂ} (hp : IsAmplitude U m p)
    (φ : KernelTest U) {χ} (hχ : FrequencyCutoff (n := n) χ)
    (ε : ℝ) : Continuous (Function.uncurry
      (fun (z : E n × E n) (ξ : E n) => tested p φ ξ z * χ (ε • ξ))) := by
    change Continuous (fun w : (E n × E n) × E n => wave (w.1.1 - w.1.2) w.2 * (p (w.1.1,w.1.2,w.2) * φ w.1) * χ (ε • w.2))
    refine Continuous.mul ?_ (by have := hχ.1.continuous; fun_prop)
    refine Continuous.mul (by unfold wave dot; fun_prop) ?_
    rw [continuous_iff_continuousAt]
    intro w
    by_cases h : w.1 ∈ tsupport φ
    · have hw : (w.1.1,w.1.2,w.2) ∈ ((U : Set _) ×ˢ (U : Set _) ×ˢ Set.univ) :=
        ⟨(φ.tsupport_subset h).1,(φ.tsupport_subset h).2,trivial⟩
      exact ((hp.2.1.continuousOn.continuousAt
        ((U.isOpen.prod (U.isOpen.prod isOpen_univ)).mem_nhds hw)).comp
          (f := fun z : (E n × E n) × E n => (z.1.1,z.1.2,z.2)) (by fun_prop)).mul
          (φ.contDiff.continuous.comp continuous_fst).continuousAt
    · apply (continuousAt_const (x := w) (y := (0 : ℂ))).congr
      filter_upwards [continuousAt_fst.eventually
        (isClosed_tsupport φ |>.isOpen_compl |>.mem_nhds h)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]

theorem cutoff_swap {m : ℝ} {p : E n × E n × E n → ℂ} (hp : IsAmplitude U m p)
    (φ : KernelTest U) {χ} (hχ : FrequencyCutoff (n := n) χ)
    {ε : ℝ} (hε : ε ≠ 0) :
    kernelPairing (cutoffKernel p χ ε) φ =
      coeff n * ∫ ξ, (∫ z, tested p φ ξ z) * χ (ε • ξ) := by
  let f := fun (z : E n × E n) (ξ : E n) => tested p φ ξ z * χ (ε • ξ)
  have c : Continuous f.uncurry := tested_cut_cont hp φ hχ ε
  have s : HasCompactSupport f.uncurry := by
    have hs : HasCompactSupport (fun ξ : E n => χ (ε • ξ)) :=
      hχ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hε)
    apply (IsCompact.prod φ.hasCompactSupport hs).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro w hw
    change tested p φ w.2 w.1 * χ (ε • w.2) ≠ 0 at hw
    exact ⟨subset_tsupport φ (right_ne_zero_of_mul (right_ne_zero_of_mul
      (left_ne_zero_of_mul hw))), subset_tsupport _ (right_ne_zero_of_mul hw)⟩
  calc
    _ = coeff n * ∫ z, ∫ ξ, f z ξ := by
      rw [← integral_const_mul]
      unfold kernelPairing cutoffKernel inverseFourier euclideanVolume
      apply integral_congr_ae
      filter_upwards with z
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      unfold f tested wave
      ring
    _ = _ := by
      rw [integral_integral_swap_of_hasCompactSupport c s]
      simp only [f, integral_mul_const]

theorem remove_cutoff {χ : E n → ℂ} (hχ : FrequencyCutoff χ)
    {g : E n → ℂ} (hg : Integrable g) :
    Tendsto (fun ε : ℝ => ∫ ξ, g ξ * χ (ε • ξ)) (𝓝[>] 0) (𝓝 (∫ ξ, g ξ)) := by
  obtain ⟨C,hC⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖g ξ‖ * C)
    (.of_forall fun ε => hg.aestronglyMeasurable.mul
      (show Continuous (fun ξ : E n => χ (ε • ξ)) by have := hχ.1.continuous; fun_prop).aestronglyMeasurable)
    (.of_forall fun ε => .of_forall fun ξ => ?_) (hg.norm.mul_const C) (.of_forall fun ξ => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · have t : Tendsto (fun ε : ℝ => ε • ξ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun r : ℝ => r • ξ) (𝓝[>] 0) (𝓝 ((0:ℝ) • ξ)) from (continuous_id.smul continuous_const).continuousAt.mono_left nhdsWithin_le_nhds)
    apply tendsto_const_nhds.congr'
    filter_upwards [t.eventually hχ.2.2] with ε h
    simp [h]

theorem tested_left (a : Sym n) (u v : TestSpace U) (ξ : E n) :
    (∫ z, tested (left a) (kernelTensor v u) ξ z) =
    ∫ x, phaseInput a u ξ x * v x := by
  let b := fun x => wave x ξ * a (x,ξ) * v x
  let d := fun y => Complex.exp (-Complex.I * (dot y ξ : ℂ)) * u y
  calc
    _ = ∫ z : E n × E n, b z.1 * d z.2 := by
      apply integral_congr_ae
      filter_upwards with z
      change wave (z.1-z.2) ξ * (a (z.1,ξ) * (v z.1 * u z.2)) = _
      unfold b d wave dot
      rw [inner_sub_left, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add,
        neg_mul]
      ring
    _ = (∫ x, b x) * fourier u ξ := integral_prod_mul b d
    _ = _ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      unfold b wave phaseInput
      ring

theorem phase_integrable {a : Sym n} {m : ℝ} (ha : IsSymbol U m a)
    (u v : TestSpace U) :
    Integrable (fun z : E n × E n => phaseInput a u z.1 z.2 * v z.2) := by
  obtain ⟨B,hB,h⟩ := absolute_zero ha u v.tsupport_subset v.hasCompactSupport
  have hv : Integrable v := v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport
  have hu := (FourierScale.l1 (n := n) u
    (u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)).1
  refine (hB.mul_prod hv.norm).mono' (Continuous.aestronglyMeasurable ?_) ?_
  · have c := (wave_cont (n := n) |>.comp continuous_swap).mul
      (((continuous_weighted ha v).comp continuous_swap).mul (hu.comp continuous_fst))
    apply c.congr
    intro z
    change wave z.2 z.1 * (a (z.2,z.1) * v z.2 * fourier u z.1) = _
    unfold wave phaseInput
    ring
  · filter_upwards with z
    rw [norm_mul]
    by_cases hz : z.2 ∈ tsupport v
    · exact mul_le_mul_of_nonneg_right (h _ _ hz) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]

theorem convergence_of_tested {p} {m : ℝ} (hp : IsAmplitude U m p)
    (φ : KernelTest U) {χ : E n → ℂ} (hχ : FrequencyCutoff χ)
    (hi : Integrable (fun ξ => ∫ z, tested p φ ξ z)) :
    Tendsto (fun ε => kernelPairing (cutoffKernel p χ ε) φ)
      (𝓝[>] 0) (𝓝 (coeff n * ∫ ξ, ∫ z, tested p φ ξ z)) := by
  apply ((remove_cutoff hχ hi).const_mul (coeff n)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cutoff_swap hp φ hχ (ne_of_gt hε)).symm

theorem agreement : Expected.agreement := by
  intro n U m a K ha hK u v
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have hi := phase_integrable ha u v
  have ht : Integrable (fun ξ => ∫ z, tested (left a) (kernelTensor v u) ξ z) := by
    simp only [tested_left]
    exact hi.integral_prod_left
  have e := tendsto_nhds_unique (hK χ hχ (kernelTensor v u))
    (convergence_of_tested (leftAmplitude ha) _ hχ ht)
  unfold kernelAction
  rw [e]
  simp only [tested_left]
  rw [integral_integral_swap hi, ← integral_const_mul]
  unfold Op testPairing inverseFourier euclideanVolume coeff phaseInput
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_mul_const, mul_assoc]

/- Construction of the distribution by weighted integration -/
def Represents (U : Opens (E n)) (p : E n × E n × E n → ℂ) (w : E n → ℂ) : Prop :=
  ∃ K : Kernel U, ∀ φ : KernelTest U,
    Integrable (fun ξ => w ξ * ∫ z, tested p φ ξ z) ∧
    K φ = ∫ ξ, w ξ * ∫ z, tested p φ ξ z

def growth (U : Opens (E n)) (p : E n × E n × E n → ℂ) (m : ℝ) : Prop :=
  ∀ S ⊆ (kernelDomain U : Set (E n × E n)), IsCompact S →
    ∃ C : ℝ, ∀ z ∈ S, ∀ ξ, ‖p (z.1,z.2,ξ)‖ ≤ C * rho ξ ^ m

theorem weighted_base {p : E n × E n × E n → ℂ} {w : E n → ℂ} {m : ℝ}
    (hp : ContDiffOn ℝ ∞ p ((U : Set _) ×ˢ (U : Set _) ×ˢ Set.univ))
    (hb : growth U p m) (hw : Continuous w)
    (hi : Integrable (fun ξ => ‖w ξ‖ * rho ξ ^ m)) : Represents U p w := by
  let b := fun (z : E n × E n) (ξ : E n) => w ξ * (wave (z.1-z.2) ξ * p (z.1,z.2,ξ))
  have bc (z : (E n × E n) × E n) (hz : z.1 ∈ kernelDomain U) :
      ContinuousAt b.uncurry z := by
    have h := hp.continuousOn.continuousAt
      ((U.isOpen.prod (U.isOpen.prod isOpen_univ)).mem_nhds
        (show (z.1.1,z.1.2,z.2) ∈ _ from ⟨hz.1,hz.2,trivial⟩))
    unfold Function.uncurry b
    exact (hw.comp continuous_snd).continuousAt.mul
      ((show ContinuousAt (fun z : (E n × E n) × E n => wave (z.1.1-z.1.2) z.2) z by
        unfold wave dot; fun_prop).mul
        (h.comp (f := fun z : (E n × E n) × E n => (z.1.1,z.1.2,z.2)) (by fun_prop)))
  have bd (S) (hs : S ⊆ (kernelDomain U : Set (E n × E n))) (hc : IsCompact S) :
      ∃ B : E n → ℝ, Integrable B ∧ ∀ z ∈ S, ∀ ξ, ‖b z ξ‖ ≤ B ξ := by
    obtain ⟨C,hC⟩ := hb S hs hc
    refine ⟨_,hi.const_mul C, fun z hz ξ => ?_⟩
    unfold b wave
    rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ hz _) (norm_nonneg _)
  let k := fun z => ∫ ξ, b z ξ
  have ck : ContinuousOn k (kernelDomain U : Set (E n × E n)) := by
    intro z hz
    obtain ⟨S,hc,hS,hs⟩ := exists_compact_subset (kernelDomain U).isOpen hz
    rw [mem_interior_iff_mem_nhds] at hS
    obtain ⟨B,hB,h⟩ := bd S hs hc
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_of_dominated (F := b) (bound := B)
    · filter_upwards [hS] with x hx
      exact (continuous_iff_continuousAt.mpr fun ξ =>
        (bc (x,ξ) (hs hx)).comp (f := fun η => (x,η)) (by fun_prop)).aestronglyMeasurable
    · filter_upwards [hS] with x hx
      exact .of_forall (h x hx)
    · exact hB
    · exact .of_forall fun ξ => (bc (z,ξ) hz).comp (f := fun x => (x,ξ)) (by fun_prop)
  refine ⟨TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) volume k, ?_⟩
  intro φ
  let f := fun (z : E n × E n) (ξ : E n) => b z ξ * φ z
  have cf : Continuous f.uncurry := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.1 ∈ tsupport φ
    · exact (bc z (φ.tsupport_subset hz)).mul
        (φ.contDiff.continuous.comp continuous_fst).continuousAt
    · apply (continuousAt_const (x := z) (y := (0 : ℂ))).congr
      filter_upwards [continuousAt_fst.eventually
        (isClosed_tsupport φ |>.isOpen_compl |>.mem_nhds hz)] with x hx
      simp [Function.uncurry, f, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨B,hB,h⟩ := bd _ φ.tsupport_subset φ.hasCompactSupport
  have hf : Integrable f.uncurry (volume.prod volume) := by
    apply ((φ.contDiff.continuous.integrable_of_hasCompactSupport
      φ.hasCompactSupport).norm.mul_prod hB).mono' cf.aestronglyMeasurable
    filter_upwards with z
    change ‖b z.1 z.2 * φ z.1‖ ≤ ‖φ z.1‖ * B z.2
    rw [norm_mul, mul_comm]
    by_cases hz : z.1 ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_left (h _ hz _) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have e (ξ : E n) : w ξ * (∫ z, tested p φ ξ z) = ∫ z, f z ξ := by
    rw [← integral_const_mul]
    simp only [tested,f,b,mul_assoc]
  simp only [e]
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [TestFunction.integralAgainstBilinCLM_eq_integral
    (ck.locallyIntegrableOn (kernelDomain U).isOpen.measurableSet),
    ← integral_integral_swap hf]
  apply integral_congr_ae
  filter_upwards with z
  change φ z * (∫ ξ, b z ξ) = ∫ ξ, b z ξ * φ z
  rw [integral_mul_const, mul_comm]

theorem limit_of_represents {p} {m : ℝ} (hp : IsAmplitude U m p)
    (hr : Represents U p 1) : ∃! K : Kernel U, IsAmplitudeKernel p K := by
  obtain ⟨K,hK⟩ := hr
  refine ⟨coeff n • K, ?_, fun L hL => ?_⟩
  · intro χ hχ φ
    have h := hK φ
    simp only [Pi.one_apply, one_mul] at h
    rw [smul_apply, smul_eq_mul, h.2]
    exact convergence_of_tested hp φ hχ h.1
  · apply ContinuousLinearMap.ext
    intro φ
    obtain ⟨χ,hχ⟩ := exists_cutoff n
    have h := hK φ
    simp only [Pi.one_apply, one_mul] at h
    rw [smul_apply, smul_eq_mul, h.2]
    exact tendsto_nhds_unique (hL χ hχ φ) (convergence_of_tested hp φ hχ h.1)


abbrev smoothAmp (U : Opens (E n)) (p : E n × E n × E n → ℂ) :=
  ContDiffOn ℝ ∞ p ((U : Set _) ×ˢ (U : Set _) ×ˢ Set.univ)

def dy (i : Fin n) (p : E n × E n × E n → ℂ) (z : E n × E n × E n) :=
  fderiv ℝ p z (0, EuclideanSpace.single i (1 : ℝ), 0)

def dyTest (U : Opens (E n)) (i : Fin n) : KernelTest U →L[ℂ] KernelTest U :=
  TestFunction.lineDerivCLM ℂ (0, EuclideanSpace.single i (1 : ℝ))

theorem smooth_dy {p} (hp : smoothAmp U p) (i : Fin n) : smoothAmp U (dy i p) :=
  (hp.fderiv_of_isOpen (m := ∞) (U.isOpen.prod (U.isOpen.prod isOpen_univ))
    (by simp)).clm_apply contDiffOn_const

theorem dyTest_apply (i : Fin n) (φ : KernelTest U) (z : E n × E n) :
    dyTest U i φ z = fderiv ℝ φ z (0, EuclideanSpace.single i (1 : ℝ)) := by
  unfold dyTest
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]

theorem tested_support (p) (φ : KernelTest U) (ξ) :
    HasCompactSupport (tested p φ ξ) :=
  φ.hasCompactSupport.mul_left.mul_left

theorem tested_smooth {p} (hp : smoothAmp U p) (φ : KernelTest U) (ξ) :
    ContDiff ℝ ∞ (tested p φ ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ tsupport φ
  · have hz := φ.tsupport_subset h
    have d := hp.contDiffAt ((U.isOpen.prod (U.isOpen.prod isOpen_univ)).mem_nhds
      (show (z.1,z.2,ξ) ∈ _ from ⟨hz.1,hz.2,trivial⟩))
    exact (show ContDiffAt ℝ ∞ (fun z : E n × E n => wave (z.1-z.2) ξ) z by
      unfold wave dot; apply ContDiffAt.cexp; apply contDiffAt_const.mul; exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (f := fun w : E n × E n => inner ℝ (w.1-w.2) ξ) ((contDiffAt_fst.sub contDiffAt_snd).inner ℝ contDiffAt_const)).mul
      ((d.comp z (f := fun z : E n × E n => (z.1,z.2,ξ)) (by fun_prop)).mul
        φ.contDiff.contDiffAt)
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with x hx
    simp [tested, image_eq_zero_of_notMem_tsupport hx]

theorem tested_int {p} (hp : smoothAmp U p) (φ : KernelTest U) (ξ) :
    Integrable (tested p φ ξ) :=
  (tested_smooth hp φ ξ).continuous.integrable_of_hasCompactSupport (tested_support _ _ _)

theorem wave_dy (i : Fin n) (ξ : E n) (z : E n × E n) :
    fderiv ℝ (fun x : E n × E n => wave (x.1-x.2) ξ) z
      (0, EuclideanSpace.single i (1 : ℝ)) =
      wave (z.1-z.2) ξ * (-Complex.I * (ξ i : ℂ)) := by
  let L : E n × E n →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp
    ((innerSL ℝ ξ).comp (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _)))
  have e (x : E n × E n) : wave (x.1-x.2) ξ = Complex.exp (L x) := by
    unfold wave dot
    rw [real_inner_comm]
    rfl
  simp_rw [e]
  rw [(L.hasFDerivAt.cexp).fderiv, smul_apply, smul_eq_mul]
  congr 1
  change Complex.I * (inner ℝ ξ (0 - EuclideanSpace.single i (1 : ℝ)) : ℝ) = _
  rw [real_inner_comm, zero_sub, inner_neg_left, EuclideanSpace.inner_single_left]
  simp


theorem tested_deriv {p} (hp : smoothAmp U p) (i : Fin n) (φ : KernelTest U)
    (ξ : E n) (z : E n × E n) :
    fderiv ℝ (tested p φ ξ) z (0,EuclideanSpace.single i (1 : ℝ)) =
      tested (dy i p) φ ξ z + tested p (dyTest U i φ) ξ z -
        (Complex.I * (ξ i : ℂ)) * tested p φ ξ z := by
  by_cases h : z ∈ tsupport φ
  · have hz := φ.tsupport_subset h
    have d := (hp.contDiffAt ((U.isOpen.prod (U.isOpen.prod isOpen_univ)).mem_nhds
      (show (z.1,z.2,ξ) ∈ _ from ⟨hz.1,hz.2,trivial⟩))).differentiableAt (by simp)
    let b := fun x : E n × E n => wave (x.1-x.2) ξ
    let a := fun x : E n × E n => p (x.1,x.2,ξ)
    have da := d.hasFDerivAt.comp z ((ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt.prodMk (hasFDerivAt_const ξ z)))
    have da' : DifferentiableAt ℝ a z := da.differentiableAt
    have db : DifferentiableAt ℝ b z := by
      unfold b wave dot
      apply DifferentiableAt.cexp
      apply (differentiableAt_const _).mul
      exact Complex.ofRealCLM.differentiableAt.comp z
        (f := fun w : E n × E n => inner ℝ (w.1-w.2) ξ) ((differentiableAt_fst.sub differentiableAt_snd).inner ℝ (differentiableAt_const _))
    have df := φ.contDiff.differentiable (by simp) z
    change fderiv ℝ (b * (a * ⇑φ)) z _ = _
    rw [fderiv_mul db (da'.mul df), fderiv_mul da' df]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply,
      tested, dyTest_apply]
    have e : fderiv ℝ a z (0, EuclideanSpace.single i (1 : ℝ)) = dy i p (z.1,z.2,ξ) := by
      exact congrArg (fun l : E n × E n →L[ℝ] ℂ => l (0, EuclideanSpace.single i (1 : ℝ)))
        da.fderiv
    rw [e]
    unfold a b
    rw [wave_dy]
    ring
  · have ht : z ∉ tsupport (tested p φ ξ) := by
      apply mt _ h
      apply closure_minimal _ (isClosed_tsupport _)
      intro w hw
      exact subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hw))
    rw [fderiv_of_notMem_tsupport ℝ ht]
    simp [tested,dyTest_apply,image_eq_zero_of_notMem_tsupport h,fderiv_of_notMem_tsupport ℝ h]

theorem tested_ibp {p} (hp : smoothAmp U p) (i : Fin n) (φ : KernelTest U) (ξ : E n) :
    (∫ z, tested (dy i p) φ ξ z) + (∫ z, tested p (dyTest U i φ) ξ z) =
      (Complex.I * (ξ i : ℂ)) * ∫ z, tested p φ ξ z := by
  let v : E n × E n := (0, EuclideanSpace.single i 1)
  have hs := tested_smooth hp φ ξ
  have hd : Integrable (fun z => fderiv ℝ (tested p φ ξ) z v) :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((tested_support p φ ξ).fderiv_apply ℝ v)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => (1:ℂ)) (g := tested p φ ξ) (v := v) (μ := volume.prod volume)
    (by simp) (by simpa using! hd) (by simpa using! tested_int hp φ ξ)
    (fun _ _ => differentiableAt_const _) (fun z _ => hs.differentiable (by simp) z)
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul,
    integral_zero, neg_zero, v, tested_deriv hp] at he
  change (∫ z, tested (dy i p) φ ξ z + tested p (dyTest U i φ) ξ z - Complex.I * (ξ i : ℂ) * tested p φ ξ z) = 0 at he
  have h₁ := tested_int (smooth_dy hp i) φ ξ
  have h₂ := tested_int hp (dyTest U i φ) ξ
  apply sub_eq_zero.mp
  rw [← integral_add h₁ h₂, ← integral_const_mul]
  exact (integral_sub (h₁.add h₂) ((tested_int hp φ ξ).const_mul (Complex.I * (ξ i : ℂ)))).symm.trans he

/- One integration by parts divides the frequency weight by 1 + i ξⱼ. The constant term protects the origin. -/
def factor (i : Fin n) (ξ : E n) := 1 + Complex.I * (ξ i : ℂ)

theorem factor_ne (i : Fin n) (ξ : E n) : factor i ξ ≠ 0 := by
  intro h
  simpa [factor] using congrArg Complex.re h

theorem Represents.step {p} (hp : smoothAmp U p) {w : E n → ℂ} (i : Fin n)
    (h : Represents U p (w / factor i)) (d : Represents U (dy i p) (w / factor i)) :
    Represents U p w := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨L,hL⟩ := d
  refine ⟨K + (L + K.comp (dyTest U i)), fun φ => ?_⟩
  have e : (fun ξ => w ξ * ∫ z, tested p φ ξ z) =
      (fun ξ => (w / factor i) ξ * ∫ z, tested p φ ξ z) +
      ((fun ξ => (w / factor i) ξ * ∫ z, tested (dy i p) φ ξ z) +
       (fun ξ => (w / factor i) ξ * ∫ z, tested p (dyTest U i φ) ξ z)) := by
    funext ξ
    simp only [Pi.add_apply, Pi.div_apply, ← mul_add, tested_ibp hp]
    have hne := factor_ne i ξ
    field_simp
    unfold factor
    ring
  rw [e]
  have a := (hK φ).1
  have b := (hL φ).1
  have c := (hK (dyTest U i φ)).1
  refine ⟨a.add (b.add c), ?_⟩
  rw [integral_add' a (b.add c), integral_add' b c]
  simp only [add_apply, ContinuousLinearMap.comp_apply, (hK _).2, (hL _).2]

def yWord (l : List (Fin n)) (p : E n × E n × E n → ℂ) := l.foldr dy p

/- Keep every subword because each derivative may hit the amplitude or the test. -/
theorem represents_word {m : ℝ} {p} (hp : smoothAmp U p) (l : List (Fin n))
    (hg : ∀ t : List (Fin n), t.Sublist l → growth U (yWord t p) m)
    (w : E n → ℂ)
    (hc : Continuous (w / (l.map factor).prod))
    (hi : Integrable (fun ξ => ‖(w / (l.map factor).prod) ξ‖ * rho ξ ^ m)) :
    Represents U p w := by
  induction l using List.reverseRecOn generalizing p w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, div_one] at hc hi
    exact weighted_base hp (hg [] (by simp)) hc hi
  | append_singleton l i ih =>
    have e : w / ((l ++ [i]).map factor).prod = (w / factor i) / (l.map factor).prod := by
      simp [div_div, mul_comm]
    rw [e] at hc hi
    apply Represents.step hp i
    · exact ih hp (fun t ht => hg _ (ht.trans (List.sublist_append_left _ _))) _ hc hi
    · apply ih (smooth_dy hp i) _ _ hc hi
      intro t ht
      simpa [yWord,List.foldr_append] using hg (t ++ [i]) (ht.append_right [i])

def blocks (l : List (Fin n)) (α : MI n) := l.flatMap fun i => List.replicate (α i) i

theorem sub_blocks (l : List (Fin n)) (hl : l.Nodup) (α : MI n) (t : List (Fin n))
    (ht : t.Sublist (blocks l α)) : ∃ β, t = blocks l β := by
  induction l generalizing t with
  | nil => exact ⟨α, by simpa [blocks] using ht⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    unfold blocks at ht
    rw [List.flatMap_cons,List.sublist_append_iff] at ht
    obtain ⟨a,b,rfl,ha,hb⟩ := ht
    obtain ⟨k,_,rfl⟩ := List.sublist_replicate_iff.mp ha
    obtain ⟨β,rfl⟩ := ih hl.2 b hb
    refine ⟨Function.update β i k, ?_⟩
    simp only [blocks,List.flatMap_cons,Function.update_self]
    congr 1
    apply List.flatMap_congr
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun e => hl.1 (e ▸ hj))]


theorem word_growth {p} {m : ℝ} (hp : IsAmplitude U m p) (α : MI n) :
    growth U (yWord (blocks (List.finRange n) α) p) m := by
  intro S hs hc
  obtain ⟨C,_,hC⟩ := hp.2.2 (Prod.fst '' S)
    (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).1) (hc.image continuous_fst)
    (Prod.snd '' S) (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).2)
    (hc.image continuous_snd) 0 α 0
  refine ⟨C, fun z hz ξ => ?_⟩
  have hx := hC z.1 ⟨z,hz,rfl⟩ z.2 ⟨z,hz,rfl⟩ ξ
  have hz' : coords (0 : MI n) = [] := by simp [coords, List.flatMap_eq_nil_iff]
  simp only [hz', List.map_nil, List.nil_append, List.append_nil, Pi.zero_apply,
    Finset.sum_const_zero, Nat.cast_zero, sub_zero] at hx
  unfold coords partials at hx
  simp only [List.map_flatMap, List.map_replicate] at hx
  unfold yWord blocks
  have e (l : List (Fin n)) :
      (l.flatMap fun i => List.replicate (α i) i).foldr dy p =
      (l.flatMap fun i => List.replicate (α i) (0, EuclideanSpace.single i (1 : ℝ), 0)).foldr
        (fun v f z => fderiv ℝ f z v) p := by
    have t := List.foldr_map (g := fun v f z => fderiv ℝ (f : E n × E n × E n → ℂ) z v)
      (f := fun i : Fin n => (0, EuclideanSpace.single i (1 : ℝ), 0))
      (l := l.flatMap fun i => List.replicate (α i) i) (init := p)
    simp only [List.map_flatMap, List.map_replicate] at t
    exact t.symm
  rw [e]
  exact hx

theorem prod_bound (ξ : E n) : rho ξ ≤ ‖∏ i, factor i ξ‖ := by
  have h (s : Finset (Fin n)) : 1 + ∑ i ∈ s, ξ i ^ 2 ≤ ∏ i ∈ s, (1 + ξ i ^ 2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      apply le_trans _ (mul_le_mul_of_nonneg_left ih (by positivity))
      have hn : 0 ≤ ∑ j ∈ s, ξ j ^ 2 := by positivity
      nlinarith [mul_nonneg (sq_nonneg (ξ i)) hn]
  unfold rho
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,?_⟩
  rw [EuclideanSpace.real_norm_sq_eq, norm_prod, ← Finset.prod_pow]
  apply (h _).trans_eq
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [factor, sq]


theorem blocks_prod (k : ℕ) (ξ : E n) :
    ((blocks (List.finRange n) (fun _ => k)).map factor).prod ξ =
      (∏ i, factor i ξ) ^ k := by
  have e (l : List (Fin n)) :
      ((blocks l (fun _ => k)).map factor).prod ξ =
      (l.map (fun i => factor i ξ ^ k)).prod := by
    induction l with
    | nil => simp [blocks]
    | cons a l ih =>
      unfold blocks at *
      rw [List.flatMap_cons,List.map_append,List.prod_append,Pi.mul_apply,ih]
      simp
  rw [e, ← List.prod_toFinset _ (List.nodup_finRange n),
    show (List.finRange n).toFinset = Finset.univ by ext; simp, Finset.prod_pow]

theorem distributionLimit : Expected.distributionLimit := by
  intro n U m p hp
  obtain ⟨k,hk⟩ := exists_nat_gt ((Module.finrank ℝ (E n) : ℝ) + m)
  apply limit_of_represents hp
  apply represents_word (m := m) hp.2.1 (blocks (List.finRange n) (fun _ => k))
  · intro t ht
    obtain ⟨α,rfl⟩ := sub_blocks _ (List.nodup_finRange n) _ _ ht
    exact word_growth hp α
  · change Continuous (fun ξ => (1:ℂ) / ((blocks (List.finRange n)
        (fun _ => k)).map factor).prod ξ)
    simp_rw [blocks_prod]
    refine continuous_const.div ?_ (fun ξ => pow_ne_zero _
      (Finset.prod_ne_zero_iff.mpr fun i _ => factor_ne i ξ))
    unfold factor
    fun_prop
  · have h : Integrable (fun ξ : E n => rho ξ ^ (m - (k : ℝ))) := by
      have h' : Integrable (fun ξ : E n => (1 + ‖ξ‖ ^ 2) ^ (-((k:ℝ) - m) / 2)) :=
        integrable_rpow_neg_one_add_norm_sq (by linarith)
      convert h' using 1
      funext ξ
      unfold rho
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    simp only [Pi.div_apply, Pi.one_apply, blocks_prod, norm_div, norm_one, norm_pow]
    have hpos (ξ : E n) : 0 < rho ξ := by unfold rho; positivity
    have hd (ξ : E n) : 0 < ‖∏ i, factor i ξ‖ := (hpos ξ).trans_le (prod_bound ξ)
    refine h.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun ξ => ?_)
    · refine (continuous_const.div ?_ (fun ξ => (pow_pos (hd ξ) k).ne')).mul
        ((show Continuous (rho (n := n)) by unfold rho; fun_prop).rpow_const
          (fun ξ => .inl (hpos ξ).ne'))
      unfold factor
      fun_prop
    · have ha := hd ξ
      have hb := hpos ξ
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub hb, Real.rpow_natCast, div_mul_eq_mul_div,
        one_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hb.le (prod_bound ξ) _)

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/- Symmetry of directional derivatives and estimates for all orders of the left action -/
theorem partials_perm {S : Set V} (hs : IsOpen S) {f : V → ℂ} (hf : ContDiffOn ℝ ∞ f S)
    {l t : List V} (h : l.Perm t) : Set.EqOn (partials l f) (partials t f) S := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons v h ih =>
    intro x hx
    exact congrArg (fun L : V →L[ℝ] ℂ => L v)
      (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (ih.eventuallyEq_of_mem (hs.mem_nhds hx)))
  | swap v w l =>
    intro x hx
    have hd := (smooth_partials hs hf l).contDiffAt (hs.mem_nhds hx)
    have hd' := (smooth_partials hs hf l).fderiv_of_isOpen (m := ∞) hs (by simp)
    have hdx := (hd'.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun y => fderiv ℝ (partials l f) y v) x w =
      fderiv ℝ (fun y => fderiv ℝ (partials l f) y w) x v
    rw [fderiv_clm_apply hdx (differentiableAt_const _),
      fderiv_clm_apply hdx (differentiableAt_const _)]
    simpa using hd.isSymmSndFDerivAt (by simp) w v
  | trans _ _ ih jh => exact ih.trans jh
end

theorem blocks_insert (l : List (Fin n)) (hl : l.Nodup) (α : MI n) (i : Fin n)
    (hi : i ∈ l) :
    (i :: blocks l α).Perm (blocks l (Function.update α i (α i + 1))) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    unfold blocks at *
    rw [List.flatMap_cons,List.flatMap_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [Function.update_self, List.replicate_succ,List.cons_append]
      apply List.Perm.cons
      apply List.Perm.append_left
      apply List.Perm.of_eq
      apply List.flatMap_congr
      intro k hk
      rw [Function.update_of_ne (show k ≠ i from fun e => hl.1 (e ▸ hk))]
    · rw [Function.update_of_ne (show j ≠ i from fun e => hl.1 (e.symm ▸ hi))]
      exact (List.perm_middle.symm).trans ((ih hl.2 hi).append_left _)


def axis (i : Fin n) : E n := EuclideanSpace.single i 1

theorem coord_norm {f : E n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {x : E n} (hx : x ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j+1) f x‖ ≤
      ∑ i : Fin n, ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ f y (axis i)) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have e : (∑ i : Fin n, y i • axis i) = y := by
    simpa [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y
  conv_lhs => arg 1; rw [← e]
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h := iteratedFDerivWithin_clm_apply_const_apply U.isOpen.uniqueDiffOn
    (hf.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)) (i := j) (by simp) hx
      (u := axis i) (m := v)
  rw [iteratedFDerivWithin_of_isOpen j U.isOpen hx,
    iteratedFDerivWithin_of_isOpen j U.isOpen hx] at h
  rw [map_smul, norm_smul, ← h, mul_comm]
  exact mul_le_mul ((iteratedFDeriv ℝ j (fun y => fderiv ℝ f y (axis i)) x).le_opNorm v)
    (PiLp.norm_apply_le y i) (norm_nonneg _) (by positivity)

def xPart (a : Sym n) (α : MI n) : Sym n :=
  partials ((coords α).map (fun v => (v,0))) a

def inc (α : MI n) (i : Fin n) : MI n := Function.update α i (α i + 1)

theorem xPart_smooth {a : Sym n} {m : ℝ} (ha : IsSymbol U m a) (α) :
    ContDiffOn ℝ ∞ (xPart a α) ((U : Set _) ×ˢ Set.univ) :=
  smooth_partials (U.isOpen.prod isOpen_univ) ha.2.1 _

theorem xPart_deriv {a : Sym n} {m : ℝ} (ha : IsSymbol U m a)
    (α) (i : Fin n) (ξ : E n) {x} (hx : x ∈ U) :
    fderiv ℝ (fun y => xPart a α (y,ξ)) x (axis i) = xPart a (inc α i) (x,ξ) := by
  have hd := ((xPart_smooth ha α).contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds
    (show (x,ξ) ∈ _ from ⟨hx,trivial⟩))).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp x ((ContinuousLinearMap.id ℝ (E n)).hasFDerivAt.prodMk
    (hasFDerivAt_const ξ x))
  have e : ∀ β : MI n, coords β = (blocks (List.finRange n) β).map axis :=
    fun β => by simp [coords,blocks,List.map_flatMap,axis]
  have h := (blocks_insert _ (List.nodup_finRange n) α i (by simp)).map axis
  rw [List.map_cons, ← e, ← e] at h
  refine (congrArg (fun L : E n →L[ℝ] ℂ => L (axis i)) he.fderiv).trans ?_
  exact partials_perm (U.isOpen.prod isOpen_univ) ha.2.1 (h.map (fun v => (v,0)))
    (show (x,ξ) ∈ _ from ⟨hx,trivial⟩)

def osc (a : Sym n) (α : MI n) (ξ x : E n) := wave x ξ * xPart a α (x,ξ)

theorem wave_x (ξ : E n) : ContDiff ℝ ∞ (fun x => wave x ξ) := by
  unfold wave dot
  apply ContDiff.cexp
  apply contDiff_const.mul
  exact Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)

theorem osc_smooth {a : Sym n} {m : ℝ} (ha : IsSymbol U m a) (α) (ξ) :
    ContDiffOn ℝ ∞ (osc a α ξ) U :=
  (wave_x ξ).contDiffOn.mul ((xPart_smooth ha α).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun _ hx => ⟨hx,trivial⟩)

theorem osc_dx {a : Sym n} {m : ℝ} (ha : IsSymbol U m a)
    (α) (i : Fin n) (ξ : E n) {x} (hx : x ∈ U) :
    fderiv ℝ (osc a α ξ) x (axis i) =
      osc a (inc α i) ξ x + (Complex.I * (ξ i : ℂ)) * osc a α ξ x := by
  let L := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ξ))
  have ew : (fun y => wave y ξ) = (fun y => Complex.exp (L y)) := by
    funext y
    unfold wave dot
    rw [real_inner_comm]
    rfl
  have hw : fderiv ℝ (fun y => wave y ξ) x (axis i) =
      wave x ξ * (Complex.I * (ξ i : ℂ)) := by
    rw [ew, (L.hasFDerivAt.cexp).fderiv, smul_apply, smul_eq_mul]
    change Complex.exp (L x) * (Complex.I * (inner ℝ ξ (axis i) : ℝ)) = _
    rw [real_inner_comm,axis,EuclideanSpace.inner_single_left]
    simp [← congrFun ew x]
  have d : DifferentiableAt ℝ (fun y => xPart a α (y,ξ)) x :=
    (((xPart_smooth ha α).comp (s := (U : Set (E n))) (contDiffOn_id.prodMk (contDiffOn_const (c := ξ)))
      (fun _ hy => ⟨hy,trivial⟩)).contDiffAt
        (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ ((fun y => wave y ξ) * (fun y => xPart a α (y,ξ))) x _ = _
  rw [fderiv_mul ((wave_x ξ).differentiable (by simp) x) d, add_apply, smul_apply,
    smul_apply, xPart_deriv ha α i ξ hx, hw]
  simp only [osc, smul_eq_mul]
  ring

theorem osc_bound {a : Sym n} {m : ℝ} (ha : IsSymbol U m a)
    {S} (hs : S ⊆ (U : Set _)) (hc : IsCompact S) (j : ℕ) (α : MI n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ j (osc a α ξ) x‖ ≤ C * rho ξ ^ (m + j) := by
  induction j generalizing α with
  | zero =>
    obtain ⟨C,hC,h⟩ := ha.2.2 S hs hc α 0
    refine ⟨C,hC,fun ξ x hx => ?_⟩
    have hz : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
    rw [norm_iteratedFDeriv_zero, osc, norm_mul, wave, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    simpa [mixed,hz,xPart] using h x hx ξ
  | succ j ih =>
    choose C hC h using ih
    refine ⟨∑ i : Fin n, (C (inc α i) + C α), Finset.sum_nonneg
      (fun i _ => add_nonneg (hC _) (hC _)), fun ξ x hx => ?_⟩
    apply (coord_norm (osc_smooth ha α ξ) (hs hx) j).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have e : (fun y => fderiv ℝ (osc a α ξ) y (axis i)) =ᶠ[𝓝 x]
        osc a (inc α i) ξ + (Complex.I * (ξ i : ℂ)) • osc a α ξ := by
      filter_upwards [U.isOpen.mem_nhds (hs hx)] with y hy
      exact osc_dx ha α i ξ hy
    have d (β) : ContDiffAt ℝ j (osc a β ξ) x :=
      ((osc_smooth ha β ξ).contDiffAt (U.isOpen.mem_nhds (hs hx))).of_le (by simp)
    rw [(e.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,
      iteratedFDeriv_add_apply (d _) (show ContDiffAt ℝ j ((Complex.I * (ξ i : ℂ)) • osc a α ξ) x from (contDiffAt_const (c := Complex.I * (ξ i : ℂ))).smul (d α)),
      iteratedFDeriv_const_smul_apply (d α), add_mul]
    apply (norm_add_le _ _).trans
    have hr : 1 ≤ rho ξ := Real.one_le_sqrt.mpr (by simp)
    have hp := zero_lt_one.trans_le hr
    have hr' : ‖ξ i‖ ≤ rho ξ := (PiLp.norm_apply_le ξ i).trans
      (Real.le_sqrt_of_sq_le (by simp))
    rw [Nat.cast_succ, ← add_assoc, Real.rpow_add_one hp.ne']
    apply add_le_add
    · rw [← mul_assoc]
      exact (h _ ξ x hx).trans (le_mul_of_one_le_right
        (mul_nonneg (hC _) (Real.rpow_nonneg hp.le _)) hr)
    · rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,← mul_assoc, mul_comm _ (rho ξ)]
      exact mul_le_mul hr' (h _ ξ x hx) (norm_nonneg _) hp.le

theorem absolute : Expected.absolute := by
  intro n U m a ha u j S hs hc
  obtain ⟨C,_,h⟩ := osc_bound ha hs hc j 0
  refine ⟨_,(rho_pow_integrable (m+j) u).const_mul C, fun ξ x hx => ?_⟩
  have e : phaseInput a u ξ = fourier u ξ • osc a 0 ξ := by
    funext x
    have hz : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
    simp [phaseInput,osc,wave,xPart,hz,partials]
    ring
  have d : ContDiffAt ℝ j (osc a 0 ξ) x :=
    ((osc_smooth ha 0 ξ).contDiffAt (U.isOpen.mem_nhds (hs hx))).of_le (by simp)
  rw [e, iteratedFDeriv_const_smul_apply d, norm_smul, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ξ x hx) (norm_nonneg _)

theorem phase_smooth {a : Sym n} {m : ℝ} (ha : IsSymbol U m a)
    (u : TestSpace U) (j : ℕ) {x : E n} (hx : x ∈ U) (ξ : E n) :
    ContDiffAt ℝ ∞ (fun z : E n × E n => iteratedFDeriv ℝ j (phaseInput a u z.1) z.2) (ξ,x) := by
  induction j generalizing x ξ with
  | zero =>
    obtain ⟨g,hg⟩ := (FourierScale.schwartz
      (n := n) (u.hasCompactSupport.toSchwartzMap u.contDiff)).1
    change ⇑g = fourier u at hg
    have hd : ContDiffAt ℝ ∞ (fun z : E n × E n => phaseInput a u z.1 z.2) (ξ,x) := by
      unfold phaseInput
      rw [← hg]
      refine ContDiffAt.mul ?_ (ContDiffAt.mul ?_ (g.smooth'.contDiffAt.comp _ contDiffAt_fst))
      · apply ContDiffAt.cexp
        apply contDiffAt_const.mul
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_snd.inner ℝ contDiffAt_fst)
      · exact (ha.2.1.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds
          (show (x,ξ) ∈ _ from ⟨hx,trivial⟩))).comp (ξ,x)
          (f := fun z : E n × E n => (z.2,z.1)) (by fun_prop)
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ (E n) ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      (ξ,x) hd
  | succ j ih =>
    let f := fun (z : E n × E n) => iteratedFDeriv ℝ j (phaseInput a u z.1)
    have e : ContDiffAt ℝ ∞ f.uncurry ((ξ,x),x) :=
      (ih hx ξ).comp ((ξ,x),x) (f := fun t : (E n × E n) × E n => (t.1.1,t.2)) (show ContDiffAt ℝ ∞ (fun t : (E n × E n) × E n => (t.1.1,t.2)) ((ξ,x),x) by fun_prop)
    have d : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (f z) z.2) (ξ,x) :=
      e.fderiv contDiffAt_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E n) ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      (ξ,x) d

theorem phase_integrable_all {a : Sym n} {m : ℝ} (ha : IsSymbol U m a)
    (u : TestSpace U) (j : ℕ) {x : E n} (hx : x ∈ U) :
    Integrable (fun ξ => iteratedFDeriv ℝ j (phaseInput a u ξ) x) := by
  obtain ⟨B,hB,h⟩ := absolute ha u j {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton
  have c : Continuous (fun ξ => iteratedFDeriv ℝ j (phaseInput a u ξ) x) :=
    continuous_iff_continuousAt.mpr fun ξ =>
      (phase_smooth ha u j hx ξ).continuousAt.comp (f := fun η => (η,x)) (by fun_prop)
  exact hB.mono' c.aestronglyMeasurable (.of_forall fun ξ => h ξ x rfl)

theorem pairing_of_uniform {p} {m : ℝ} (hp : IsAmplitude U m p)
    {K : Kernel U} (hK : IsAmplitudeKernel p K) {k : E n × E n → ℂ}
    (hk : ContinuousOn k (offDiag U)) (φ : KernelTest U) (hs : tsupport φ ⊆ offDiag U)
    {χ : E n → ℂ} (hχ : FrequencyCutoff χ)
    (ht : TendstoUniformlyOn (fun ε => cutoffKernel p χ ε) k (𝓝[>] 0) (tsupport φ)) :
    K φ = kernelPairing k φ := by
  apply tendsto_nhds_unique (hK χ hχ φ)
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport φ) from φ.hasCompactSupport).exists_bound_of_continuousOn
    (hk.mono hs)
  unfold kernelPairing euclideanVolume
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (C+1) * ‖φ z‖)
    (.of_forall fun ε => ?_) ?_
    ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.const_mul _)
    (.of_forall fun z => ?_)
  · have he : (fun z => cutoffKernel p χ ε z * φ z) =
        (fun z => coeff n * ∫ ξ, tested p φ ξ z * χ (ε • ξ)) := by
      funext z
      unfold cutoffKernel inverseFourier coeff euclideanVolume
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      unfold tested wave
      ring
    rw [he]
    exact (stronglyMeasurable_const.mul
      (tested_cut_cont hp φ hχ ε).stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with ε hε
    exact .of_forall fun z => by
      by_cases hz : z ∈ tsupport φ
      · rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h := hε z hz
        rw [dist_eq_norm] at h
        exact le_trans (by simpa using norm_sub_le (k z) (k z - cutoffKernel p χ ε z))
          (add_le_add (hC z hz) h.le)
      · simp [image_eq_zero_of_notMem_tsupport hz]
  · by_cases hz : z ∈ tsupport φ
    · exact (ht.tendsto_at hz).mul tendsto_const_nhds
    · simp [image_eq_zero_of_notMem_tsupport hz]

theorem regular_of_derivatives {p} {m : ℝ} (hp : IsAmplitude U m p)
    {K : Kernel U} (hK : IsAmplitudeKernel p K) {k : E n × E n → ℂ}
    (hk : ContDiffOn ℝ ∞ k (offDiag U))
    (h : ∀ χ, FrequencyCutoff χ → ∀ j : ℕ, ∀ S ⊆ offDiag U, IsCompact S →
      TendstoUniformlyOn (fun ε => iteratedFDeriv ℝ j (cutoffKernel p χ ε))
        (iteratedFDeriv ℝ j k) (𝓝[>] 0) S) : RegularPart p K k := by
  refine ⟨hk,?_,h⟩
  intro φ hs
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply pairing_of_uniform hp hK hk.continuousOn φ hs hχ
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have ht := Metric.tendstoUniformlyOn_iff.mp (h χ hχ 0 _ hs φ.hasCompactSupport) δ hδ
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] using ht

/- Integration by parts in frequency. The derivative of the rescaled cutoff
is kept separate so it can be estimated with its extra power of ε. -/
def freqDer (i : Fin n) (p : E n × E n × E n → ℂ) (w : E n × E n × E n) :=
  fderiv ℝ p w (0,0,axis i)

def dir (i : Fin n) (f : E n → ℂ) (ξ : E n) := fderiv ℝ f ξ (axis i)

def disp (i : Fin n) (z : E n × E n) : ℂ := -Complex.I * ((z.1-z.2) i : ℂ)

theorem wave_freq (x : E n) : ContDiff ℝ ∞ (wave x) := by
  have e : wave x = fun ξ => wave ξ x := by
    funext ξ
    unfold wave dot
    rw [real_inner_comm]
  rw [e]
  exact wave_x x

theorem wave_dir (x : E n) (i : Fin n) (ξ : E n) :
    dir i (wave x) ξ = wave x ξ * (Complex.I * (x i : ℂ)) := by
  let L := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ x))
  have ew : wave x = fun y => Complex.exp (L y) := rfl
  unfold dir
  rw [ew, (L.hasFDerivAt.cexp).fderiv, smul_apply, smul_eq_mul]
  change Complex.exp (L ξ) * (Complex.I * (inner ℝ x (axis i) : ℝ)) = _
  rw [real_inner_comm,axis,EuclideanSpace.inner_single_left]
  simp

theorem smooth_freqDer {p} (hp : smoothAmp U p) (i) : smoothAmp U (freqDer i p) :=
  (hp.fderiv_of_isOpen (m := ∞) (U.isOpen.prod (U.isOpen.prod isOpen_univ))
    (by simp)).clm_apply contDiffOn_const

theorem smooth_dir {χ : E n → ℂ} (hc : ContDiff ℝ ∞ χ) (i) : ContDiff ℝ ∞ (dir i χ) :=
  (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem compact_dir {χ : E n → ℂ} (hc : HasCompactSupport χ) (i) :
    HasCompactSupport (dir i χ) := hc.fderiv_apply ℝ _

theorem slice_smooth {p} (hp : smoothAmp U p) {z} (hz : z ∈ kernelDomain U) :
    ContDiff ℝ ∞ (fun ξ => p (z.1,z.2,ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (hp.contDiffAt ((U.isOpen.prod (U.isOpen.prod isOpen_univ)).mem_nhds
    (show (z.1,z.2,ξ) ∈ _ from ⟨hz.1,hz.2,trivial⟩))).comp ξ
    (f := fun η => (z.1,z.2,η)) (by fun_prop)

theorem slice_dir {p} (hp : smoothAmp U p) {z} (hz : z ∈ kernelDomain U) (i) (ξ) :
    dir i (fun η => p (z.1,z.2,η)) ξ = freqDer i p (z.1,z.2,ξ) := by
  have d := (hp.contDiffAt ((U.isOpen.prod (U.isOpen.prod isOpen_univ)).mem_nhds
    (show (z.1,z.2,ξ) ∈ _ from ⟨hz.1,hz.2,trivial⟩))).differentiableAt (by simp)
  have e := d.hasFDerivAt.comp ξ ((hasFDerivAt_const z.1 ξ).prodMk
    ((hasFDerivAt_const z.2 ξ).prodMk (ContinuousLinearMap.id ℝ (E n)).hasFDerivAt))
  exact congrArg (fun L : E n →L[ℝ] ℂ => L (axis i)) e.fderiv

theorem cutoff_ibp {p} (hp : smoothAmp U p) {z} (hz : z ∈ kernelDomain U)
    {χ : E n → ℂ} (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    {ε : ℝ} (hε : ε ≠ 0) (i : Fin n) :
    disp i z * cutoffKernel p χ ε z =
      cutoffKernel (freqDer i p) χ ε z + (ε : ℂ) * cutoffKernel p (dir i χ) ε z := by
  let a := fun ξ => p (z.1,z.2,ξ)
  let b := fun ξ : E n => χ (ε • ξ)
  let f := wave (z.1-z.2)
  have ha : ContDiff ℝ ∞ a := slice_smooth hp hz
  have hb : ContDiff ℝ ∞ b := hc.comp ((contDiff_const (c := ε)).smul contDiff_id)
  have hbs : HasCompactSupport b := hs.comp_homeomorph (Homeomorph.smulOfNeZero ε hε)
  have hf : ContDiff ℝ ∞ f := wave_freq _
  have hd (ξ) : fderiv ℝ b ξ (axis i) = (ε:ℂ) * dir i χ (ε • ξ) := by
    let L := ε • ContinuousLinearMap.id ℝ (E n)
    have h := (hc.differentiable (by simp) (L ξ)).hasFDerivAt.comp ξ L.hasFDerivAt
    refine (congrArg (fun T : E n →L[ℝ] ℂ => T (axis i)) h.fderiv).trans ?_
    change fderiv ℝ χ (ε • ξ) (ε • axis i) = _
    rw [map_smul, Complex.real_smul]
    rfl
  have h1 : Integrable (fun ξ => fderiv ℝ f ξ (axis i) * (a * b) ξ) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (ha.continuous.mul hb.continuous)).integrable_of_hasCompactSupport
        hbs.mul_left.mul_left
  have h2 : Integrable (fun ξ => f ξ * fderiv ℝ (a * b) ξ (axis i)) :=
    (hf.continuous.mul (((ha.mul hb).continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
        ((hbs.mul_left (f := a)).fderiv_apply ℝ _).mul_left
  have h3 : Integrable (fun ξ => f ξ * (a * b) ξ) :=
    (hf.continuous.mul (ha.continuous.mul hb.continuous)).integrable_of_hasCompactSupport
      hbs.mul_left.mul_left
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f) (g := a * b) (v := axis i) (μ := volume) h1 h2 h3
    (fun ξ _ => hf.differentiable (by simp) ξ) (fun ξ _ => (ha.mul hb).differentiable (by simp) ξ)
  let g := fun ξ => f ξ * (freqDer i p (z.1,z.2,ξ) * b ξ)
  let q := fun ξ => f ξ * (a ξ * dir i χ (ε • ξ))
  have hg : Integrable g :=
    (hf.continuous.mul ((slice_smooth (smooth_freqDer hp i) hz).continuous.mul
      hb.continuous)).integrable_of_hasCompactSupport hbs.mul_left.mul_left
  have hq : Integrable q :=
    (hf.continuous.mul (ha.continuous.mul ((smooth_dir hc i).continuous.comp
      ((continuous_const (y := ε)).smul continuous_id)))).integrable_of_hasCompactSupport
        ((compact_dir hs i).comp_homeomorph (Homeomorph.smulOfNeZero ε hε)).mul_left.mul_left
  have e1 (ξ) : f ξ * fderiv ℝ (a * b) ξ (axis i) = g ξ + (ε:ℂ) * q ξ := by
    rw [fderiv_mul (ha.differentiable (by simp) ξ) (hb.differentiable (by simp) ξ),
      add_apply,smul_apply,smul_apply,hd]
    have ea : fderiv ℝ a ξ (axis i) = freqDer i p (z.1,z.2,ξ) := slice_dir hp hz i ξ
    rw [ea]
    unfold g q
    simp only [smul_eq_mul]
    ring
  have e2 (ξ) : fderiv ℝ f ξ (axis i) * (a * b) ξ =
      -disp i z * (f ξ * (a * b) ξ) := by
    have ef : fderiv ℝ f ξ (axis i) = f ξ * (Complex.I * ((z.1-z.2) i : ℂ)) :=
      wave_dir _ _ _
    rw [ef]
    unfold disp
    ring
  simp_rw [e1,e2] at eq
  rw [integral_add hg (hq.const_mul (ε:ℂ)), integral_const_mul, integral_const_mul,
    neg_mul, neg_neg] at eq
  change disp i z * (coeff n * ∫ ξ, f ξ * (a * b) ξ) =
    coeff n * (∫ ξ, g ξ) + (ε : ℂ) * (coeff n * ∫ ξ, q ξ)
  rw [mul_left_comm, ← eq]
  ring

theorem rho_pos (ξ : E n) : 0 < rho ξ := by unfold rho; positivity

theorem rho_int {s : ℝ} (hs : s < -(Module.finrank ℝ (E n) : ℝ)) :
    Integrable (fun ξ : E n => rho ξ ^ s) := by
  have h : Integrable (fun ξ : E n => (1 + ‖ξ‖ ^ 2) ^ (-(-s) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by linarith)
  convert h using 1
  funext ξ
  unfold rho
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem scaled_bound {χ : E n → ℂ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ ξ : E n,
      ‖(ε:ℂ)^k * χ (ε • ξ)‖ * rho ξ ^ k ≤ C := by
  let w := fun x : E n => (1 + ‖x‖)^k
  have h : HasCompactSupport (w * (fun x => ‖χ x‖)) := hs.norm.mul_left
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
    ((show Continuous w by unfold w; fun_prop).mul hc.norm)
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun ε hε hε' ξ => ?_⟩
  have e : ε * rho ξ ≤ 1 + ‖ε • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε]
    apply (mul_le_mul_of_nonneg_left (sqrt_one_add_norm_sq_le ξ) hε).trans
    linarith
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hε,
    mul_right_comm,← mul_pow]
  apply le_trans _ (hC (ε • ξ))
  rw [Pi.mul_apply, Real.norm_of_nonneg (by unfold w; positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hε (rho_pos ξ).le)
    e k) (norm_nonneg _)

theorem scaled_dom {χ : E n → ℂ} (hc : Continuous χ) (hs : HasCompactSupport χ)
    (k : ℕ) {m : ℝ} (hm : m - k < -(Module.finrank ℝ (E n) : ℝ)) :
    ∃ B : E n → ℝ, Integrable B ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ ξ : E n,
      rho ξ ^ m * ‖(ε:ℂ)^k * χ (ε • ξ)‖ ≤ B ξ := by
  obtain ⟨C,_,h⟩ := scaled_bound hc hs k
  refine ⟨_,(rho_int hm).mul_const C, fun ε he he' ξ => ?_⟩
  have hr := rho_pos ξ
  rw [Real.rpow_sub hr, Real.rpow_natCast, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h ε he he' ξ) (by positivity)

def scaled (χ : E n → ℂ) (k : ℕ) (ε : ℝ) (ξ : E n) := (ε:ℂ)^k * χ (ε • ξ)

/- The power of ε pays for the corresponding number of missing frequency derivatives. -/
theorem scaled_limit {p} (hp : smoothAmp U p) {m : ℝ}
    {S : Set (E n × E n)} (hs : S ⊆ (kernelDomain U : Set (E n × E n)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z ∈ S, ∀ ξ, ‖p (z.1,z.2,ξ)‖ ≤ C * rho ξ ^ m)
    {χ : E n → ℂ} (hc : Continuous χ) (hχ : HasCompactSupport χ)
    (k : ℕ) (hm : m - k < -(Module.finrank ℝ (E n) : ℝ)) :
    TendstoUniformlyOn (fun (ε : ℝ) z => (ε:ℂ)^k * cutoffKernel p χ ε z)
      (fun z => (0:ℂ)^k * cutoffKernel p χ 0 z) (𝓝[>] 0) S := by
  obtain ⟨B,hB,h⟩ := scaled_dom hc hχ k hm
  have cw (ε) : Continuous (scaled χ k ε) := by unfold scaled; fun_prop
  let D := fun ε ξ => rho ξ ^ m * ‖scaled χ k 0 ξ - scaled χ k ε ξ‖
  have cd (ε) : Continuous (D ε) :=
    ((show Continuous (rho (n := n)) by unfold rho; fun_prop).rpow_const
      (fun ξ => .inl (rho_pos ξ).ne')).mul ((cw 0).sub (cw ε)).norm
  have lim : Tendsto (fun ε => ∫ ξ, D ε ξ) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← integral_zero (α := E n) (G := ℝ) (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => B ξ + B ξ)
      (.of_forall fun ε => (cd ε).aestronglyMeasurable) ?_ (hB.add hB) (.of_forall fun ξ => ?_)
    · filter_upwards [self_mem_nhdsWithin, Iic_mem_nhds (show (0:ℝ) < 1 by simp) |>
        mem_nhdsWithin_of_mem_nhds] with ε hε hε'
      exact .of_forall fun ξ => by
        have hr := rho_pos ξ
        unfold D
        rw [Real.norm_of_nonneg (by positivity)]
        apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg hr.le _)).trans
        rw [mul_add]
        exact add_le_add (h 0 le_rfl zero_le_one ξ) (h ε (le_of_lt hε) hε' ξ)
    · have ct : Continuous (fun ε => D ε ξ) := by unfold D scaled; fun_prop
      simpa [D] using (ct.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  let g := fun (z : E n × E n) (ξ : E n) => wave (z.1-z.2) ξ * p (z.1,z.2,ξ)
  have hg (z) (hz : z ∈ S) (ξ) : ‖g z ξ‖ ≤ C * rho ξ ^ m := by
    unfold g wave
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,one_mul]
    exact hb _ hz _
  have hi (z) (hz : z ∈ S) (ε) (he : 0 ≤ ε) (he' : ε ≤ 1) :
      Integrable (fun ξ => g z ξ * scaled χ k ε ξ) := by
    apply (hB.const_mul C).mono'
      ((((wave_freq _).continuous.mul (slice_smooth hp (hs hz)).continuous).mul
        (cw ε)).aestronglyMeasurable)
    filter_upwards with ξ
    change ‖g z ξ * scaled χ k ε ξ‖ ≤ C * B ξ
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (hg _ hz _) (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h ε he he' ξ) hC
  have eq (ε : ℝ) (z : E n × E n) :
      (ε:ℂ)^k * cutoffKernel p χ ε z = coeff n * ∫ ξ, g z ξ * scaled χ k ε ξ := by
    unfold cutoffKernel inverseFourier euclideanVolume coeff
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    unfold g wave scaled
    ring
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have lt : Tendsto (fun ε => ‖coeff n‖ * (C * ∫ ξ, D ε ξ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (lim.const_mul C).const_mul ‖coeff n‖
  filter_upwards [lt.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0:ℝ) < 1 by simp))] with ε hδ' he he'
  intro z hz
  have hi0 := hi z hz 0 le_rfl zero_le_one
  have hiε := hi z hz ε (le_of_lt he) he'
  rw [dist_eq_norm, ← Complex.ofReal_zero,eq,eq,← mul_sub,norm_mul,
    ← integral_sub hi0 hiε]
  apply lt_of_le_of_lt _ hδ'
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← integral_const_mul]
  have hD : Integrable (D ε) := by
    apply (hB.add hB).mono' (cd ε).aestronglyMeasurable
    filter_upwards with ξ
    have hr := rho_pos ξ
    unfold D
    rw [Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg hr.le _)).trans
    rw [mul_add]
    exact add_le_add (h 0 le_rfl zero_le_one ξ) (h ε (le_of_lt he) he' ξ)
  apply norm_integral_le_of_norm_le (hD.const_mul C)
  filter_upwards with ξ
  rw [← mul_sub,norm_mul]
  unfold D
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg _ hz _) (norm_nonneg _)

def FreqEst (S : Set (E n × E n)) (p : E n × E n × E n → ℂ) (i : Fin n) (m : ℝ) :=
  ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, ∀ ξ,
    ‖(freqDer i)^[r] p (z.1,z.2,ξ)‖ ≤ C * rho ξ ^ (m - r)

theorem power_limit {p} (hp : smoothAmp U p) {m : ℝ} {i : Fin n}
    {S : Set (E n × E n)} (hs : S ⊆ (kernelDomain U : Set (E n × E n)))
    (hb : FreqEst S p i m)
    {χ : E n → ℂ} (hc : ContDiff ℝ ∞ χ) (hχ : HasCompactSupport χ)
    (k r : ℕ) (hm : m - k - r < -(Module.finrank ℝ (E n) : ℝ)) :
    TendstoUniformlyOn (fun (ε : ℝ) z => disp i z ^ r * (ε:ℂ)^k * cutoffKernel p χ ε z)
      (fun z => (0:ℂ)^k * cutoffKernel ((freqDer i)^[r] p) χ 0 z) (𝓝[>] 0) S := by
  induction r generalizing p χ k m with
  | zero =>
    obtain ⟨C,hC,h⟩ := hb 0
    simp only [Function.iterate_zero_apply, Nat.cast_zero, sub_zero] at h hm
    simpa only [Function.iterate_zero_apply,pow_zero,one_mul] using
      scaled_limit hp hs hC h hc.continuous hχ k hm
  | succ r ih =>
    have hd : FreqEst S (freqDer i p) i (m-1) := by
      intro j
      simpa only [Function.iterate_succ_apply,Nat.cast_succ,sub_sub,add_comm] using hb (j+1)
    have a := ih (smooth_freqDer hp i) hd hc hχ k (by push_cast at hm; linarith)
    have b := ih hp hb (smooth_dir hc i) (compact_dir hχ i) (k+1) (by push_cast at hm ⊢; linarith)
    apply (a.add b).congr_right (g := fun z =>
      (0:ℂ)^k * cutoffKernel ((freqDer i)^[r+1] p) χ 0 z) (by
        intro z _
        simp [Function.iterate_succ_apply]) |>.congr
    filter_upwards [self_mem_nhdsWithin] with ε he
    intro z hz
    have e := cutoff_ibp hp (hs hz) hc hχ (ne_of_gt he) i
    simp only [Pi.add_apply,pow_succ]
    rw [mul_right_comm _ (disp i z), mul_assoc _ (disp i z), e]
    ring

theorem coords_single (i : Fin n) (r : ℕ) :
    coords (Pi.single i r) = List.replicate r (axis i) := by
  let f := fun j : Fin n => List.replicate ((Pi.single i r : MI n) j) (axis j)
  have h (l : List (Fin n)) (hl : l.Nodup) :
      l.flatMap f = if i ∈ l then List.replicate r (axis i) else [] := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons,ih hl.2]
      by_cases e : j = i
      · subst j
        simp [f,hl.1]
      · simp [f, Ne.symm e]
  exact (h _ (List.nodup_finRange n)).trans (by simp)

theorem freq_pure (p : E n × E n × E n → ℂ) (i : Fin n) (r : ℕ) :
    partials ((coords (Pi.single i r)).map (fun v => (0,0,v))) p = (freqDer i)^[r] p := by
  rw [coords_single,List.map_replicate]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply']
    exact congrArg (freqDer i) ih

def rawKernel (p : E n × E n × E n → ℂ) (z : E n × E n) :=
  inverseFourier (fun ξ => p (z.1,z.2,ξ)) (z.1-z.2)

theorem exists_disp {z : E n × E n} (hz : z.1 ≠ z.2) :
    ∃ i, disp i z ≠ 0 := by
  by_contra! h
  apply hz
  apply sub_eq_zero.mp
  ext i
  have he : ((z.1-z.2) i : ℂ) = 0 := (mul_eq_zero.mp (h i)).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  exact Complex.ofReal_eq_zero.mp he

theorem double_sup {X Y : Type} [Nonempty Y] (f : X → Y → ℝ) (C : ℝ) (h : ∀ x y, f x y ≤ C)
    (x : X) (y : Y) : f x y ≤ ⨆ t, ⨆ u, f t u := by
  have h1 : BddAbove (Set.range (f x)) := ⟨C,by rintro _ ⟨η,rfl⟩; exact h _ _⟩
  have h2 : BddAbove (Set.range fun t => ⨆ u, f t u) :=
    ⟨C,by rintro _ ⟨t,rfl⟩; exact ciSup_le (h t)⟩
  exact le_ciSup_of_le h2 x (le_ciSup h1 y)

theorem seminorm_bound {U : Set (E n)} {m : ℝ} {a : Sym n} (ha : UniformSymbol U m a)
    {x} (hx : x ∈ U) (α β : MI n) (ξ : E n) :
    ‖mixed α β a (x,ξ)‖ ≤ symbolSeminorm U m α β a * rho ξ ^ (m - (∑ i, β i : ℕ)) := by
  obtain ⟨C,_,h⟩ := ha.2.2 α β
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (rho_pos ξ) _)).mp
  exact double_sup (X := U) (Y := E n) (fun y η => ‖mixed α β a (y.val,η)‖ /
    rho η ^ (m - (∑ i, β i : ℕ))) C (fun y η =>
      (div_le_iff₀ (Real.rpow_pos_of_pos (rho_pos η) _)).mpr (h _ y.property η)) ⟨x,hx⟩ ξ

theorem max_disp {z : E n × E n} (hz : z.1 ≠ z.2) :
    ∃ i, ‖z.1-z.2‖ ≤ (n:ℝ) * ‖disp i z‖ := by
  obtain ⟨j,_⟩ := exists_disp hz
  obtain ⟨i,_,h⟩ := Finset.univ.exists_max_image (fun i => ‖disp i z‖) ⟨j,Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  let x := z.1-z.2
  have e : (∑ j : Fin n, x j • axis j) = x := by
    simpa [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
  calc
    _ = ‖∑ j : Fin n, x j • axis j‖ := by rw [e]
    _ ≤ ∑ _j : Fin n, ‖disp i z‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l hl
      apply le_trans _ (h l hl)
      simp [axis,disp,norm_smul,x,-Complex.ofReal_sub]
    _ = _ := by simp

theorem uniform_to_local {m : ℝ} {a : Sym n} (ha : UniformSymbol U m a) :
    IsSymbol U m a := by
  refine ⟨ha.1,ha.2.1,?_⟩
  intro S hs _ α β
  obtain ⟨C,hC,h⟩ := ha.2.2 α β
  exact ⟨C,hC,fun x hx => h x (hs hx)⟩

/- Coordinate derivatives of the cutoff kernels -/
abbrev Base (n : ℕ) := E n × E n
abbrev Triple (n : ℕ) := E n × E n × E n
abbrev Amp (n : ℕ) := Triple n → ℂ
abbrev Side (n : ℕ) := Fin n ⊕ Fin n

def unitDir : Side n → Base n
  | .inl i => (axis i,0)
  | .inr i => (0,axis i)

def liftDir (v : Side n) : Triple n := ((unitDir v).1,(unitDir v).2,0)

def linearPhase (v : Side n) : E n →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (innerSL ℝ ((unitDir v).1 - (unitDir v).2))

def baseDer (v : Side n) (p : Amp n) (z : Triple n) := fderiv ℝ p z (liftDir v)

def nextAmp (v : Side n) (p : Amp n) (z : Triple n) :=
  baseDer v p z + linearPhase v z.2.2 * p z

def ampSet (U : Opens (E n)) : Set (Triple n) :=
  (U : Set _) ×ˢ (U : Set _) ×ˢ Set.univ

theorem ampOpen (U : Opens (E n)) : IsOpen (ampSet U) :=
  U.isOpen.prod (U.isOpen.prod isOpen_univ)

theorem base_smooth {p} (h : smoothAmp U p) (v) : smoothAmp U (baseDer v p) :=
  (h.fderiv_of_isOpen (m := ∞) (ampOpen U) (by simp)).clm_apply contDiffOn_const

theorem next_smooth {p} (h : smoothAmp U p) (v) : smoothAmp U (nextAmp v p) :=
  (base_smooth h v).add (((linearPhase v).contDiff.comp
    (contDiff_snd.comp contDiff_snd)).contDiffOn.mul h)

def jet (p : Amp n) (b : List (Side n)) (i : Fin n) (r : ℕ) :=
  (freqDer i)^[r] (b.foldr baseDer p)


theorem jet_smooth {p} (h : smoothAmp U p) (b i r) : smoothAmp U (jet p b i r) := by
  induction r with
  | zero =>
    change smoothAmp U (b.foldr baseDer p)
    induction b with
    | nil => exact h
    | cons v b ih => exact base_smooth ih v
  | succ r ih =>
    unfold jet
    rw [Function.iterate_succ_apply']
    exact smooth_freqDer ih i

theorem deriv_expand {f g a t : Amp n} {v : Side n} {c : ℂ}
    (h : ∀ z ∈ ampSet U, f z = g z + linearPhase v z.2.2 * a z + c * t z)
    (hg : smoothAmp U g) (ha : smoothAmp U a) (ht : smoothAmp U t)
    {z} (hz : z ∈ ampSet U) (u : Triple n) :
    fderiv ℝ f z u = fderiv ℝ g z u + linearPhase v z.2.2 * fderiv ℝ a z u +
      linearPhase v u.2.2 * a z + c * fderiv ℝ t z u := by
  let L : Triple n →L[ℝ] ℂ := (linearPhase v).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have e : f =ᶠ[𝓝 z] (g + L * a + fun w => c * t w) :=
    Eventually.mono ((ampOpen U).mem_nhds hz) h
  have dg := (hg.contDiffAt ((ampOpen U).mem_nhds hz)).differentiableAt (by simp)
  have da := (ha.contDiffAt ((ampOpen U).mem_nhds hz)).differentiableAt (by simp)
  have dt := (ht.contDiffAt ((ampOpen U).mem_nhds hz)).differentiableAt (by simp)
  rw [e.fderiv_eq, fderiv_add (dg.add (L.differentiableAt.mul da)) (dt.const_mul c),
    fderiv_add dg (L.differentiableAt.mul da), fderiv_const_mul dt, fderiv_mul L.differentiableAt da,
    L.hasFDerivAt.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change _ + (linearPhase v z.2.2 * _ + _ * linearPhase v u.2.2) + _ = _
  ring

theorem jet_next {p} (hp : smoothAmp U p) (v : Side n) (b : List (Side n)) (i : Fin n)
    (r : ℕ) {z} (hz : z ∈ ampSet U) :
    jet (nextAmp v p) b i r z =
      jet p (b ++ [v]) i r z + linearPhase v z.2.2 * jet p b i r z +
        ((r:ℂ) * linearPhase v (axis i)) * jet p b i (r-1) z := by
  induction r generalizing z with
  | zero =>
    induction b generalizing z with
    | nil => simp [jet,nextAmp]
    | cons w b ih =>
      have e := deriv_expand (fun z hz => ih hz)
        (jet_smooth hp (b ++ [v]) i 0) (jet_smooth hp b i 0) (jet_smooth hp b i (0-1))
        hz (liftDir w)
      simp only [liftDir,map_zero,zero_mul,add_zero] at e
      simpa [jet,baseDer,liftDir] using e
  | succ r ih =>
    have e := deriv_expand (fun z hz => ih hz)
      (jet_smooth hp (b ++ [v]) i r) (jet_smooth hp b i r) (jet_smooth hp b i (r-1))
      hz (0,0,axis i)
    have js (q : Amp n) l j : jet q l i (j+1) z =
        fderiv ℝ (jet q l i j) z (0,0,axis i) := by
      unfold jet
      rw [Function.iterate_succ_apply']
      rfl
    rw [Nat.add_sub_cancel, js, js, js, e]
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.add_sub_cancel,← js p b r]
      push_cast
      ring

theorem jet_estimate {p} (hp : smoothAmp U p) (v : Side n) (b : List (Side n))
    (i : Fin n) (r : ℕ) {z} (hz : z ∈ ampSet U) {B m : ℝ} (hB : 0 ≤ B)
    (h₁ : ‖jet p (b ++ [v]) i r z‖ ≤ B * rho z.2.2 ^ (m-r))
    (h₂ : ‖jet p b i r z‖ ≤ B * rho z.2.2 ^ (m-r))
    (h₃ : ‖jet p b i (r-1) z‖ ≤ B * rho z.2.2 ^ (m-((r-1:ℕ):ℝ))) :
    ‖jet (nextAmp v p) b i r z‖ ≤
      (1 + ‖linearPhase v‖ + ‖(r:ℂ) * linearPhase v (axis i)‖) * B *
        rho z.2.2 ^ (m+1-r) := by
  have hr : 1 ≤ rho z.2.2 := Real.one_le_sqrt.mpr (by simp)
  have hr' := rho_pos z.2.2
  have hle : ‖z.2.2‖ ≤ rho z.2.2 := Real.le_sqrt_of_sq_le (by simp)
  rw [jet_next hp v b i r hz,add_mul,add_mul,add_mul,add_mul,one_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · exact h₁.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
        (by linarith)) hB)
    · rw [norm_mul]
      have hh := (linearPhase v).le_opNorm z.2.2
      refine (mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))) h₂
        (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show m+1-r = m-r+1 by ring,Real.rpow_add_one hr'.ne']
      ring
  · rw [norm_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₃.trans ?_) (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.rpow_le_rpow_of_exponent_le hr
    have h : (r:ℝ) ≤ ((r-1:ℕ):ℝ)+1 := by exact_mod_cast (show r ≤ r-1+1 by omega)
    linarith

/- Only repeated frequency derivatives in one coordinate are needed after base differentiation. -/
def Good (U : Opens (E n)) (m : ℝ) (p : Amp n) : Prop :=
  smoothAmp U p ∧ ∀ b i r, growth U (jet p b i r) (m-r)

theorem Good.step {p} {m} (h : Good U m p) (v : Side n) : Good U (m+1) (nextAmp v p) := by
  refine ⟨next_smooth h.1 v,?_⟩
  intro b i r S hs hc
  obtain ⟨A,hA⟩ := h.2 (b++[v]) i r S hs hc
  obtain ⟨B,hB⟩ := h.2 b i r S hs hc
  obtain ⟨C,hC⟩ := h.2 b i (r-1) S hs hc
  let D := max (max 0 A) (max B C)
  refine ⟨(1 + ‖linearPhase v‖ + ‖(r:ℂ) * linearPhase v (axis i)‖) * D,?_⟩
  intro z hz ξ
  exact jet_estimate h.1 v b i r
    (show (z.1,z.2,ξ) ∈ ampSet U from ⟨(hs hz).1,(hs hz).2,trivial⟩)
    (show 0 ≤ D by unfold D; exact le_max_of_le_left (le_max_left _ _))
    ((hA z hz ξ).trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _))
      (Real.rpow_nonneg (rho_pos ξ).le _)))
    ((hB z hz ξ).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _))
      (Real.rpow_nonneg (rho_pos ξ).le _)))
    ((hC z hz ξ).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
      (Real.rpow_nonneg (rho_pos ξ).le _)))

theorem Good.freq {p} {m} (h : Good U m p) {S} (hs : S ⊆ (kernelDomain U : Set (Base n)))
    (hc : IsCompact S) (i) : FreqEst S p i m := by
  intro r
  obtain ⟨C,hC⟩ := h.2 [] i r S hs hc
  exact ⟨max C 0,le_max_right _ _,fun z hz ξ => (hC z hz ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (rho_pos ξ).le _))⟩

def ampWord (α γ β : MI n) : List (Triple n) :=
  (coords α).map (fun v => (v,0,0)) ++ (coords γ).map (fun v => (0,v,0)) ++
    (coords β).map (fun v => (0,0,v))

theorem coords_inc (α : MI n) (i : Fin n) : (axis i :: coords α).Perm (coords (inc α i)) := by
  have e : ∀ β : MI n, coords β = (blocks (List.finRange n) β).map axis :=
    fun β => by simp [coords,blocks,List.map_flatMap,axis]
  rw [e,e]
  exact (blocks_insert _ (List.nodup_finRange n) α i (by simp)).map axis

theorem base_perm (b : List (Side n)) :
    ∃ α γ : MI n, (b.map liftDir).Perm
      ((coords α).map (fun v => (v,0,0)) ++ (coords γ).map (fun v => (0,v,0))) := by
  induction b with
  | nil =>
    have e : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
    exact ⟨0,0,by simp [e]⟩
  | cons v b ih =>
    obtain ⟨α,γ,h⟩ := ih
    cases v with
    | inl i =>
      exact ⟨inc α i,γ,(h.cons _).trans
        (((coords_inc α i).map (fun v => (v,0,0))).append_right _)⟩
    | inr i =>
      exact ⟨α,inc γ i,(h.cons _).trans (List.perm_middle.symm.trans
        (((coords_inc γ i).map (fun v => (0,v,0))).append_left _))⟩

theorem jet_as_word (U : Opens (E n)) (b : List (Side n)) (i : Fin n) (r : ℕ) :
    ∃ α γ : MI n, ∀ {p}, smoothAmp U p → Set.EqOn (jet p b i r)
      (partials (ampWord α γ (Pi.single i r)) p) (ampSet U) := by
  obtain ⟨α,γ,h⟩ := base_perm b
  refine ⟨α,γ,?_⟩
  intro p hp
  have e : b.foldr baseDer p = partials (b.map liftDir) p := by
    unfold partials
    rw [List.foldr_map]
    rfl
  unfold jet
  rw [e, ← freq_pure]
  have h' := partials_perm (ampOpen U) hp (List.perm_append_comm.trans
    (h.append_right ((coords (Pi.single i r)).map (fun v => (0,0,v)))))
  unfold partials at h'
  rw [List.foldr_append] at h'
  exact h'

theorem good_of_amp {p} {m} (h : IsAmplitude U m p) : Good U m p := by
  refine ⟨h.2.1,?_⟩
  intro b i r S hs hc
  obtain ⟨α,γ,e⟩ := jet_as_word U b i r
  obtain ⟨C,_,hC⟩ := h.2.2 (Prod.fst '' S)
    (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).1) (hc.image continuous_fst)
    (Prod.snd '' S) (by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).2)
    (hc.image continuous_snd) α γ (Pi.single i r)
  refine ⟨C,fun z hz ξ => ?_⟩
  rw [e h.2.1 (show (z.1,z.2,ξ) ∈ ampSet U from ⟨(hs hz).1,(hs hz).2,trivial⟩)]
  simpa [ampWord] using hC z.1 ⟨z,hz,rfl⟩ z.2 ⟨z,hz,rfl⟩ ξ
theorem Good.power_zero {p} {m : ℝ} (hp : Good U m p)
    {S : Set (E n × E n)} (hs : S ⊆ (kernelDomain U : Set (E n × E n)))
    (hc : IsCompact S) {χ} (hχ : FrequencyCutoff χ) (i : Fin n)
    {r : ℕ} (hr : m - r < -(Module.finrank ℝ (E n) : ℝ)) :
    TendstoUniformlyOn (fun ε z => disp i z ^ r * cutoffKernel p χ ε z)
      (rawKernel ((freqDer i)^[r] p)) (𝓝[>] 0) S := by
  have h := power_limit hp.1 hs (hp.freq hs hc i) hχ.1 hχ.2.1 0 r (by simpa only [Nat.cast_zero,sub_zero] using hr)
  have e : χ 0 = 1 := hχ.2.2.self_of_nhds
  simpa [rawKernel,cutoffKernel,e] using! h

theorem Good.point {p} {m : ℝ} (hp : Good U m p) :
    ∃ k : E n × E n → ℂ, ∀ z ∈ offDiag U, ∀ χ, FrequencyCutoff χ →
      Tendsto (fun ε => cutoffKernel p χ ε z) (𝓝[>] 0) (𝓝 (k z)) := by
  suffices ∀ z, ∃ c, z ∈ offDiag U → ∀ χ, FrequencyCutoff χ →
      Tendsto (fun ε => cutoffKernel p χ ε z) (𝓝[>] 0) (𝓝 c) from Classical.axiomOfChoice this
  intro z
  by_cases hz : z ∈ offDiag U
  · obtain ⟨i,hi⟩ := exists_disp hz.2
    obtain ⟨r,hr⟩ := exists_nat_gt (m + (Module.finrank ℝ (E n) : ℝ))
    refine ⟨rawKernel ((freqDer i)^[r] p) z / disp i z ^ r, fun _ χ hχ => ?_⟩
    have h := Good.power_zero hp (Set.singleton_subset_iff.mpr hz.1)
      isCompact_singleton hχ i (r := r) (by linarith)
    apply ((h.tendsto_at (Set.mem_singleton z)).div_const (disp i z ^ r)).congr'
    exact .of_forall fun ε => mul_div_cancel_left₀ _ (pow_ne_zero r hi)
  · exact ⟨0,fun h => (hz h).elim⟩

/- On compact sets away from the diagonal, the sum of the absolute coordinate powers has a positive minimum. -/
theorem Good.uniform {p} {m : ℝ} (hp : Good U m p) {k : E n × E n → ℂ}
    {χ} (hχ : FrequencyCutoff χ)
    (hk : ∀ z ∈ offDiag U, Tendsto (fun ε => cutoffKernel p χ ε z) (𝓝[>] 0) (𝓝 (k z)))
    {S} (hs : S ⊆ offDiag U) (hc : IsCompact S) :
    TendstoUniformlyOn (fun ε => cutoffKernel p χ ε) k (𝓝[>] 0) S := by
  obtain ⟨r,hr⟩ := exists_nat_gt (m + (Module.finrank ℝ (E n) : ℝ))
  have ht (i : Fin n) : TendstoUniformlyOn
      (fun ε z => disp i z ^ r * cutoffKernel p χ ε z) (fun z => disp i z ^ r * k z)
        (𝓝[>] 0) S := by
    have h := Good.power_zero hp (fun z hz => (hs hz).1) hc hχ i (r := r) (by linarith)
    apply h.congr_right
    intro z hz
    exact tendsto_nhds_unique (h.tendsto_at hz) ((hk z (hs hz)).const_mul _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  rcases S.eq_empty_or_nonempty with e | ne
  · simp [e]
  let d := fun z : E n × E n => ∑ i : Fin n, ‖disp i z ^ r‖
  have cd : Continuous d := by unfold d disp; fun_prop
  obtain ⟨z₀,hz₀,hmin⟩ := hc.exists_isMinOn ne cd.continuousOn
  have hpos : 0 < d z₀ := by
    obtain ⟨i,hi⟩ := exists_disp (hs hz₀).2
    exact Finset.sum_pos' (fun i _ => norm_nonneg _) ⟨i,Finset.mem_univ _,
      norm_pos_iff.mpr (pow_ne_zero _ hi)⟩
  let η := d z₀ * δ / ((n:ℝ) + 1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [eventually_all.mpr (fun i => Metric.tendstoUniformlyOn_iff.mp (ht i) η hη)]
    with ε he
  intro z hz
  apply lt_of_mul_lt_mul_left _ hpos.le
  calc
    _ ≤ d z * dist (k z) (cutoffKernel p χ ε z) :=
      mul_le_mul_of_nonneg_right (hmin hz) dist_nonneg
    _ ≤ ∑ _i : Fin n, η := by
      unfold d
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      simpa only [dist_eq_norm,← mul_sub,norm_mul] using (he i z hz).le
    _ < d z₀ * δ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have e : ((n:ℝ) + 1) * η = d z₀ * δ :=
        mul_div_cancel₀ _ (by positivity)
      linarith


def integrand (p : Amp n) (w : Base n × E n) :=
  coeff n * (wave (w.1.1-w.1.2) w.2 * p (w.1.1,w.1.2,w.2))

theorem integrand_smooth {p} (hp : smoothAmp U p) :
    ContDiffOn ℝ ∞ (integrand p) ((kernelDomain U : Set (Base n)) ×ˢ Set.univ) := by
  have hw : ContDiff ℝ ∞ (fun w : Base n × E n => wave (w.1.1-w.1.2) w.2) := by
    unfold wave dot
    apply ContDiff.cexp
    apply contDiff_const.mul
    exact Complex.ofRealCLM.contDiff.comp
      (((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst)).inner ℝ contDiff_snd)
  exact contDiffOn_const.mul (hw.contDiffOn.mul
    (hp.comp (f := fun w : Base n × E n => (w.1.1,w.1.2,w.2)) (by fun_prop)
      fun w h => ⟨h.1.1,h.1.2,trivial⟩))

theorem slice_d {p} (hp : smoothAmp U p) {z} (hz : z ∈ kernelDomain U) (ξ : E n) :
    HasFDerivAt (fun y => integrand p (y,ξ))
      ((fderiv ℝ (integrand p) (z,ξ)).comp (ContinuousLinearMap.inl ℝ _ _)) z := by
  have h := ((integrand_smooth hp).contDiffAt
    (((kernelDomain U).isOpen.prod isOpen_univ).mem_nhds
      (show (z,ξ) ∈ _ from ⟨hz,trivial⟩))).differentiableAt (by simp)
  exact h.hasFDerivAt.comp z ((ContinuousLinearMap.id ℝ (Base n)).hasFDerivAt.prodMk
    (hasFDerivAt_const ξ z))

theorem slice_d_eval {p} (hp : smoothAmp U p) {z} (hz : z ∈ kernelDomain U)
    (ξ : E n) (v : Side n) :
    fderiv ℝ (integrand p) (z,ξ) (unitDir v,0) = integrand (nextAmp v p) (z,ξ) := by
  let L : Base n →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp
    ((innerSL ℝ ξ).comp (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _)))
  have e (x : Base n) : wave (x.1-x.2) ξ = Complex.exp (L x) := by
    unfold wave dot
    rw [real_inner_comm]; rfl
  have he : L (unitDir v) = linearPhase v ξ := by
    change Complex.I * (inner ℝ ξ ((unitDir v).1-(unitDir v).2) : ℝ) = _
    rw [real_inner_comm]; rfl
  have d := (hp.contDiffAt ((ampOpen U).mem_nhds
    (show (z.1,z.2,ξ) ∈ _ from ⟨hz.1,hz.2,trivial⟩))).differentiableAt (by simp)
  have da := d.hasFDerivAt.comp z ((ContinuousLinearMap.fst ℝ (E n) (E n)).hasFDerivAt.prodMk
    ((ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt.prodMk (hasFDerivAt_const ξ z)))
  have ha := (L.hasFDerivAt.cexp.mul da).const_mul (coeff n)
  have h : HasFDerivAt (fun y => integrand p (y,ξ))
      (coeff n • (Complex.exp (L z) •
        ((fderiv ℝ p (z.1,z.2,ξ)).comp
        ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0))) +
          p (z.1,z.2,ξ) • (Complex.exp (L z) • L))) z := by
    simp only [integrand,e]
    exact ha
  have q := congrArg (fun T : Base n →L[ℝ] ℂ => T (unitDir v))
    ((slice_d hp hz ξ).unique h)
  refine q.trans ?_
  simp only [smul_apply,add_apply,smul_eq_mul,he,integrand,nextAmp,e,
    ContinuousLinearMap.comp_apply]
  change coeff n * (Complex.exp (L z) * baseDer v p (z.1,z.2,ξ) + _ ) = _
  ring


theorem cutoff_as_integral (p : Amp n) (χ : E n → ℂ) (ε : ℝ) (x : Base n) :
    cutoffKernel p χ ε x = ∫ ξ, χ (ε • ξ) * integrand p (x,ξ) := by
  unfold cutoffKernel inverseFourier euclideanVolume
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold integrand coeff wave
  ring

theorem cutoff_d {p} (hp : smoothAmp U p) {χ} (hχ : FrequencyCutoff (n := n) χ)
    {ε : ℝ} (hε : ε ≠ 0) {z} (hz : z ∈ kernelDomain U) :
    DifferentiableAt ℝ (cutoffKernel p χ ε) z ∧ ∀ v : Side n,
      fderiv ℝ (cutoffKernel p χ ε) z (unitDir v) = cutoffKernel (nextAmp v p) χ ε z := by
  let w := fun ξ : E n => χ (ε • ξ)
  have cw : Continuous w := by unfold w; have := hχ.1.continuous; fun_prop
  have hw : HasCompactSupport w := hχ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hε)
  let F := fun x ξ => w ξ * integrand p (x,ξ)
  let D := fun t : Base n × E n =>
    (fderiv ℝ (integrand p) t).comp (ContinuousLinearMap.inl ℝ (Base n) (E n))
  let F' := fun x ξ => w ξ • D (x,ξ)
  have cD : ContinuousOn D ((kernelDomain U : Set (Base n)) ×ˢ Set.univ) :=
    ((integrand_smooth hp).continuousOn_fderiv_of_isOpen
      ((kernelDomain U).isOpen.prod isOpen_univ) (by simp)).clm_comp continuousOn_const
  have cf (x) (hx : x ∈ kernelDomain U) : Continuous (F x) := by
    refine cw.mul ?_
    rw [continuous_iff_continuousAt]
    intro ξ
    exact ((integrand_smooth hp).continuousOn.continuousAt
      (((kernelDomain U).isOpen.prod isOpen_univ).mem_nhds
        (show (x,ξ) ∈ _ from ⟨hx,trivial⟩))).comp
        (f := fun η => (x,η)) (by fun_prop)
  have df : Continuous (F' z) := by
    refine cw.smul ?_
    rw [continuous_iff_continuousAt]
    intro ξ
    exact (cD.continuousAt (((kernelDomain U).isOpen.prod isOpen_univ).mem_nhds
        (show (z,ξ) ∈ _ from ⟨hz,trivial⟩))).comp (f := fun η => (z,η)) (by fun_prop)
  obtain ⟨S,hc,hS,hs⟩ := exists_compact_subset (kernelDomain U).isOpen hz
  rw [mem_interior_iff_mem_nhds] at hS
  obtain ⟨C,hC⟩ := (hc.prod hw).exists_bound_of_continuousOn
    (cD.mono (Set.prod_mono hs (Set.subset_univ _)))
  have d : HasFDerivAt (cutoffKernel p χ ε) (∫ ξ, F' z ξ) z := by
    rw [show cutoffKernel p χ ε = fun x => ∫ ξ, F x ξ from
      funext (cutoff_as_integral p χ ε)]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (F' := F') (bound := fun ξ => ‖w ξ‖ * C) hS ?_
      ((cf z hz).integrable_of_hasCompactSupport (hw.mul_right (f' := fun ξ => integrand p (z,ξ))))
      df.aestronglyMeasurable (.of_forall fun ξ x hx => ?_)
      ((cw.integrable_of_hasCompactSupport hw).norm.mul_const C)
      (.of_forall fun ξ x hx => (slice_d hp (hs hx) ξ).const_mul (w ξ))
    · filter_upwards [hS] with x hx
      exact (cf x (hs hx)).aestronglyMeasurable
    · unfold F'
      rw [norm_smul]
      by_cases h : ξ ∈ tsupport w
      · exact mul_le_mul_of_nonneg_left (hC (x,ξ) ⟨hx,h⟩) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport h]
  refine ⟨d.differentiableAt, fun v => ?_⟩
  rw [d.fderiv, ContinuousLinearMap.integral_apply
    (df.integrable_of_hasCompactSupport (hw.smul_right (f' := fun ξ => D (z,ξ)))),cutoff_as_integral]
  apply integral_congr_ae
  filter_upwards with ξ
  exact congrArg (fun t => w ξ * t) (slice_d_eval hp hz ξ v)

def coordForm : Side n → Base n →L[ℝ] ℝ
  | .inl i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  | .inr i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

def assemble (a : Side n → ℂ) : Base n →L[ℝ] ℂ :=
  ∑ i, (coordForm i).smulRight (a i)

theorem assemble_eq (T : Base n →L[ℝ] ℂ) : assemble (fun i => T (unitDir i)) = T := by
  have e (x : E n) : (∑ j : Fin n, x j • axis j) = x := by
    simpa [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
  have h (x : Base n) : ∑ i, coordForm i x • unitDir i = x := by
    rw [Fintype.sum_sum_type]
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,coordForm,unitDir,e]
  apply ContinuousLinearMap.ext
  intro x
  conv_rhs => rw [← h x]
  simp [assemble,map_sum]


def insertDir (v : Side n) : ℂ →L[ℝ] Base n →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ (Base n) ℂ (coordForm v)

theorem uniform_sum {X Y I : Type} [NormedAddCommGroup Y] (s : Finset I)
    {S : Set X} {f : I → ℝ → X → Y} {g : I → X → Y}
    (h : ∀ i, TendstoUniformlyOn (f i) (g i) (𝓝[>] 0) S) :
    TendstoUniformlyOn (fun ε z => ∑ i ∈ s, f i ε z) (fun z => ∑ i ∈ s, g i z) (𝓝[>] 0) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Metric.tendstoUniformlyOn_iff]; aesop
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/- The limit uses one fixed cutoff. Good.converges identifies the same limit for every cutoff. -/
def limitK (p : Amp n) (z : Base n) :=
  limUnder (𝓝[>] (0:ℝ)) fun ε => cutoffKernel p (exists_cutoff n).choose ε z

theorem Good.converges {p} {m} (hp : Good U m p) {χ} (hχ : FrequencyCutoff χ)
    {z} (hz : z ∈ offDiag U) :
    Tendsto (fun ε => cutoffKernel p χ ε z) (𝓝[>] 0) (𝓝 (limitK p z)) := by
  obtain ⟨k,hk⟩ := hp.point
  unfold limitK
  rw [(hk z hz _ (exists_cutoff n).choose_spec).limUnder_eq]
  exact hk z hz χ hχ

theorem Good.uniformK {p} {m} (hp : Good U m p) {χ} (hχ : FrequencyCutoff χ)
    {S} (hs : S ⊆ offDiag U) (hc : IsCompact S) :
    TendstoUniformlyOn (fun ε => cutoffKernel p χ ε) (limitK p) (𝓝[>] 0) S :=
  hp.uniform hχ (fun _ hz => hp.converges hχ hz) hs hc

def derivatives (f : Amp n → Base n → ℂ) (p : Amp n) (z : Base n) :=
  assemble fun v => f (nextAmp v p) z

def rule (U : Opens (E n)) (f : Amp n → Base n → ℂ) : Prop :=
  ∀ {p m}, Good U m p → ∀ z ∈ offDiag U, HasFDerivAt (f p) (derivatives f p z) z

def cut (χ : E n → ℂ) (ε : ℝ) (p : Amp n) := cutoffKernel p χ ε

theorem cut_rule {χ} (hχ : FrequencyCutoff (n := n) χ) {ε : ℝ} (he : ε ≠ 0) :
    rule U (cut χ ε) := by
  intro p m hp z hz
  obtain ⟨d,e⟩ := cutoff_d hp.1 hχ he hz.1
  unfold derivatives cut
  simp_rw [← e,assemble_eq]
  exact d.hasFDerivAt

theorem limit_rule : rule U limitK := by
  intro p m hp z hz
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  let F := fun ε => cut χ (if ε = 0 then 1 else ε)
  have et : ∀ᶠ ε in 𝓝[>] (0:ℝ), F ε = cut χ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact congrArg (cut χ) (by simp [ne_of_gt (show 0 < ε from he)])
  have d : TendstoLocallyUniformlyOn (fun ε => derivatives (F ε) p)
      (derivatives limitK p) (𝓝[>] 0) (offDiag U) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (open_offDiag U)]
    intro S hs hc
    have h (v : Side n) : TendstoUniformlyOn
        (fun ε z => insertDir v (F ε (nextAmp v p) z))
        (fun z => insertDir v (limitK (nextAmp v p) z)) (𝓝[>] 0) S := by
      apply (insertDir v).uniformContinuous.comp_tendstoUniformlyOn
        (F := fun ε => F ε (nextAmp v p)) (f := limitK (nextAmp v p))
      apply ((hp.step v).uniformK hχ hs hc).congr
      filter_upwards [et] with ε he
      rw [he]
      exact fun _ _ => rfl
    exact uniform_sum Finset.univ h
  apply hasFDerivAt_of_tendstoLocallyUniformlyOn (open_offDiag U) d
    (f := fun ε => F ε p) _ _ hz
  · intro ε x hx
    exact cut_rule hχ (show (if ε = 0 then 1 else ε) ≠ 0 by split <;> simp_all) hp x hx
  · intro x hx
    apply (hp.converges hχ hx).congr'
    filter_upwards [et] with ε he
    rw [he]
    rfl

theorem rule.smooth {f} (hf : rule U f) {p} {m} (hp : Good U m p) :
    ContDiffOn ℝ ∞ (f p) (offDiag U) := by
  apply contDiffOn_infty.mpr
  intro j
  induction j generalizing p m with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (hf hp z hz).continuousAt.continuousWithinAt
  | succ j ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (open_offDiag U)]
    refine ⟨fun z hz => (hf hp z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have h (i : Side n) : ContDiffOn ℝ j
        (fun z => insertDir i (f (nextAmp i p) z)) (offDiag U) :=
      (insertDir i).contDiff.comp_contDiffOn (ih (hp.step i))
    exact (ContDiffOn.sum (s := Finset.univ) (fun i _ => h i)).congr
      (fun z hz => (hf hp z hz).fderiv)

abbrev JetSpace (n j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => Base n) ℂ

def liftJet (j : ℕ) (v : Side n) : JetSpace n j →L[ℝ] JetSpace n (j+1) :=
  (continuousMultilinearCurryRightEquiv' ℝ j (Base n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _ (insertDir v))

theorem rule.succ {f} (hf : rule U f) {p} {m} (hp : Good U m p) {z} (hz : z ∈ offDiag U)
    (j : ℕ) :
    iteratedFDeriv ℝ (j+1) (f p) z =
      ∑ v, liftJet j v (iteratedFDeriv ℝ j (f (nextAmp v p)) z) := by
  let g := fun v => (insertDir v) ∘ f (nextAmp v p)
  have d (v : Side n) : ContDiffAt ℝ j (f (nextAmp v p)) z :=
    ((hf.smooth (hp.step v)).contDiffAt ((open_offDiag U).mem_nhds hz)).of_le (by simp)
  have e : fderiv ℝ (f p) =ᶠ[𝓝 z] fun y => ∑ v, g v y := by
    filter_upwards [(open_offDiag U).mem_nhds hz] with x hx
    exact (hf hp x hx).fderiv
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    (e.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (f := g) (fun v _ =>
      (insertDir v).contDiff.contDiffAt.comp z (d v))]
  let L := (continuousMultilinearCurryRightEquiv' ℝ j (Base n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change L (∑ v, iteratedFDeriv ℝ j (g v) z) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v _
  unfold g
  rw [(insertDir v).iteratedFDeriv_comp_left (d v) le_rfl]
  rfl

theorem Good.all_limits {p} {m} (hp : Good U m p) {χ} (hχ : FrequencyCutoff χ)
    {S} (hs : S ⊆ offDiag U) (hc : IsCompact S) (j : ℕ) :
    TendstoUniformlyOn (fun ε => iteratedFDeriv ℝ j (cutoffKernel p χ ε))
      (iteratedFDeriv ℝ j (limitK p)) (𝓝[>] 0) S := by
  induction j generalizing m p with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ (Base n) ℂ).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hp.uniformK hχ hs hc)
  | succ j ih =>
    have h (v : Side n) := (liftJet j v).uniformContinuous.comp_tendstoUniformlyOn
      (ih (hp.step v))
    apply ((uniform_sum Finset.univ h).congr_right
      (g := iteratedFDeriv ℝ (j+1) (limitK p))
      (fun z hz => (limit_rule.succ hp (hs hz) j).symm)).congr
    filter_upwards [self_mem_nhdsWithin] with ε he
    intro z hz
    exact (rule.succ (cut_rule hχ (ne_of_gt he)) hp (hs hz) j).symm

theorem regular : Expected.regular := by
  intro n U m p K hp hK
  have h := good_of_amp hp
  exact ⟨limitK p,regular_of_derivatives hp hK (limit_rule.smooth h)
    (fun _ hχ j _ hs hc => h.all_limits hχ hs hc j)⟩

abbrev Indices (n : ℕ) := MI n × MI n

def cost (U : Opens (E n)) (m : ℝ) (a : Sym n) (F : Finset (Indices n)) :=
  ∑ b ∈ F, symbolSeminorm U m b.1 b.2 a

/- A nonnegative bound controlled by finitely many symbol seminorms, on any nonempty base. -/
def Major (U : Opens (E n)) (m : ℝ) (g : Sym n → ℝ) : Prop :=
  ∃ F C, 0 ≤ C ∧ ∀ a, UniformSymbol U m a → ∀ x ∈ U, 0 ≤ g a ∧ g a ≤ C * cost U m a F

variable {m s : ℝ} {g h : Sym n → ℝ}

theorem semi_nonneg {a : Sym n} (ha : UniformSymbol U m a) {x} (hx : x ∈ U)
    (α β : MI n) : 0 ≤ symbolSeminorm U m α β a :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (seminorm_bound ha hx α β 0))
    (Real.rpow_pos_of_pos (rho_pos _) _)

theorem Major.nonneg (hg : Major U m g) {a} (ha : UniformSymbol U m a) {x} (hx : x ∈ U) :
    0 ≤ g a := by
  obtain ⟨_,_,_,H⟩ := hg
  exact (H a ha x hx).1

theorem Major.add (hg : Major U m g) (hh : Major U m h) :
    Major U m (fun a => g a + h a) := by
  classical
  obtain ⟨F,C,hC,hF⟩ := hg
  obtain ⟨G,D,hD,hG⟩ := hh
  refine ⟨F ∪ G,C+D,add_nonneg hC hD,fun a ha x hx => ?_⟩
  have mono {A B : Finset (Indices n)} (h : A ⊆ B) : cost U m a A ≤ cost U m a B :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun b _ _ => semi_nonneg ha hx b.1 b.2)
  rw [add_mul]
  exact ⟨add_nonneg (hF a ha x hx).1 (hG a ha x hx).1, add_le_add
    ((hF a ha x hx).2.trans (mul_le_mul_of_nonneg_left (mono Finset.subset_union_left) hC))
    ((hG a ha x hx).2.trans (mul_le_mul_of_nonneg_left (mono Finset.subset_union_right) hD))⟩

theorem Major.scale (hg : Major U m g) {c : ℝ} (hc : 0 ≤ c) :
    Major U m (fun a => c * g a) := by
  obtain ⟨F,C,hC,hF⟩ := hg
  refine ⟨F,c*C,mul_nonneg hc hC,fun a ha x hx => ?_⟩
  rw [mul_assoc]
  exact ⟨mul_nonneg hc (hF a ha x hx).1,mul_le_mul_of_nonneg_left (hF a ha x hx).2 hc⟩

theorem Major.sum {I : Type} {f : I → Sym n → ℝ} (hf : ∀ i, Major U m (f i))
    (t : Finset I) : Major U m (fun a => ∑ i ∈ t, f i a) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,0,le_rfl,by simp⟩
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

/- Track seminorm dependence under each differentiation of the full oscillatory integrand. -/
def Family (U : Opens (E n)) (m s : ℝ) (p : Sym n → Amp n) : Prop :=
  (∀ a, UniformSymbol U m a → Good U s (p a)) ∧
    ∀ b i r, ∃ g, Major U m g ∧ ∀ a, UniformSymbol U m a → ∀ z ∈ offDiag U, ∀ ξ,
      ‖jet (p a) b i r (z.1,z.2,ξ)‖ ≤ g a * rho ξ ^ (s-r)

theorem Family.step {p} (hp : Family U m s p) (v : Side n) :
    Family U m (s+1) (fun a => nextAmp v (p a)) := by
  refine ⟨fun a ha => (hp.1 a ha).step v,?_⟩
  intro b i r
  obtain ⟨A,hA,eA⟩ := hp.2 (b++[v]) i r
  obtain ⟨B,hB,eB⟩ := hp.2 b i r
  obtain ⟨C,hC,eC⟩ := hp.2 b i (r-1)
  let D := fun a => A a + B a + C a
  have hD : Major U m D := (hA.add hB).add hC
  refine ⟨_,hD.scale (show 0 ≤ 1 + ‖linearPhase v‖ + ‖(r:ℂ) * linearPhase v (axis i)‖
    by positivity),?_⟩
  intro a ha z hz ξ
  have a0 := hA.nonneg ha hz.1.1
  have b0 := hB.nonneg ha hz.1.1
  have c0 := hC.nonneg ha hz.1.1
  exact jet_estimate (hp.1 a ha).1 v b i r
    (show (z.1,z.2,ξ) ∈ ampSet U from ⟨hz.1.1,hz.1.2,trivial⟩)
    (hD.nonneg ha hz.1.1)
    ((eA a ha z hz ξ).trans (mul_le_mul_of_nonneg_right (by unfold D; linarith)
      (Real.rpow_nonneg (rho_pos ξ).le _)))
    ((eB a ha z hz ξ).trans (mul_le_mul_of_nonneg_right (by unfold D; linarith)
      (Real.rpow_nonneg (rho_pos ξ).le _)))
    ((eC a ha z hz ξ).trans (mul_le_mul_of_nonneg_right (by unfold D; linarith)
      (Real.rpow_nonneg (rho_pos ξ).le _)))

theorem left_family (U : Opens (E n)) (m : ℝ) : Family U m m left := by
  have h (a : Sym n) (ha : UniformSymbol (U : Set (E n)) m a) :=
    good_of_amp (leftAmplitude (uniform_to_local (U := U) ha))
  refine ⟨h,?_⟩
  intro b i r
  obtain ⟨α,γ,e⟩ := jet_as_word U b i r
  let β : MI n := Pi.single i r
  refine ⟨fun a => symbolSeminorm U m α β a,⟨{(α,β)},1,zero_le_one,?_⟩,?_⟩
  · exact fun a ha x hx => ⟨semi_nonneg ha hx _ _,by simp [cost]⟩
  intro a ha z hz ξ
  let L : Triple n →L[ℝ] Base n :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  rw [e (h a ha).1 (show (z.1,z.2,ξ) ∈ ampSet U from ⟨hz.1.1,hz.1.2,trivial⟩),
    show left a = a ∘ L from rfl, pull_partials (ha.1.prod isOpen_univ) ha.2.1 L _
      _ (show L (z.1,z.2,ξ) ∈ _ from ⟨hz.1.1,trivial⟩)]
  simp only [ampWord,List.map_append,List.map_map]
  cases coords γ with
  | nil =>
    rw [List.map_nil,List.append_nil]
    have he : (∑ j, β j) = r := by simp [β]
    have hh := seminorm_bound ha hz.1.1 α β ξ
    rw [he] at hh
    exact hh
  | cons v vs =>
    rw [partials_zero_dir _ _ (by
      simp only [List.mem_append,List.map_cons]
      exact Or.inl (Or.inr (List.mem_cons.mpr (.inl rfl)))),Pi.zero_apply,norm_zero]
    exact mul_nonneg (semi_nonneg ha hz.1.1 _ _) (Real.rpow_nonneg (rho_pos _).le _)

theorem Good.power_bound {p} (hp : Good U s p) {z} (hz : z ∈ offDiag U)
    (i : Fin n) {r : ℕ} (hr : s - r < -(Module.finrank ℝ (E n) : ℝ)) {B : ℝ}
    (hB : ∀ ξ, ‖jet p [] i r (z.1,z.2,ξ)‖ ≤ B * rho ξ ^ (s-r)) :
    ‖disp i z‖ ^ r * ‖limitK p z‖ ≤
      (‖coeff n‖ * (∫ ξ : E n, rho ξ ^ (s-r))) * B := by
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  have ht := hp.power_zero (Set.singleton_subset_iff.mpr hz.1) isCompact_singleton hχ i hr
  have he := tendsto_nhds_unique ((hp.converges hχ hz).const_mul (disp i z ^ r))
    (ht.tendsto_at (Set.mem_singleton z))
  rw [← norm_pow, ← norm_mul, he]
  let q := (freqDer i)^[r] p
  change ‖coeff n * ∫ ξ, wave (z.1-z.2) ξ * q (z.1,z.2,ξ)‖ ≤ _
  rw [norm_mul, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le ((rho_int hr).mul_const _)
  filter_upwards with ξ
  unfold wave
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,mul_comm]
  exact hB ξ

theorem Family.decay_zero {p} (hp : Family U m s p) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g, Major U m g ∧ ∀ a, UniformSymbol U m a →
      ∀ z ∈ offDiag U, δ ≤ ‖z.1-z.2‖ → ‖z.1-z.2‖^N * ‖limitK (p a) z‖ ≤ g a := by
  obtain ⟨j,hj⟩ := exists_nat_gt (s + (Module.finrank ℝ (E n) : ℝ))
  let r := N+j
  have hr : s - r < -(Module.finrank ℝ (E n) : ℝ) := by
    unfold r
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) N)]
  let L := ‖coeff n‖ * (∫ ξ : E n, rho ξ ^ (s-r))
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _)
    (integral_nonneg fun ξ => Real.rpow_nonneg (rho_pos ξ).le _)
  choose g hg h using (fun i => hp.2 [] i r)
  refine ⟨_,(Major.sum hg Finset.univ).scale
    (show 0 ≤ (n:ℝ)^r * L / δ^j by positivity),?_⟩
  intro a ha z hz hd
  obtain ⟨i,hi⟩ := max_disp hz.2
  have hsum := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => g i a) (fun i _ => (hg i).nonneg ha hz.1.1) (Finset.mem_univ i)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖z.1-z.2‖^r * ‖limitK (p a) z‖ := by
      rw [mul_right_comm,show r = N+j from rfl,pow_add]
      gcongr
    _ ≤ ((n:ℝ) * ‖disp i z‖)^r * ‖limitK (p a) z‖ := by gcongr
    _ ≤ _ := by
      rw [mul_pow,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (((hp.1 a ha).power_bound hz i hr (h i a ha z hz)).trans
        (mul_le_mul_of_nonneg_left hsum hL)) (by positivity)

theorem Family.decay {p} (hp : Family U m s p) (N j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g, Major U m g ∧ ∀ a, UniformSymbol U m a →
      ∀ z ∈ offDiag U, δ ≤ ‖z.1-z.2‖ →
      ‖z.1-z.2‖^N * ‖iteratedFDeriv ℝ j (limitK (p a)) z‖ ≤ g a := by
  induction j generalizing s p with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hp.decay_zero N hδ
  | succ j ih =>
    choose g hg h using fun v => ih (hp.step v)
    refine ⟨_, Major.sum (fun v => (hg v).scale (norm_nonneg (liftJet j v))) Finset.univ,?_⟩
    intro a ha z hz hd
    rw [limit_rule.succ (hp.1 a ha) hz]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    apply (mul_le_mul_of_nonneg_left ((liftJet j v).le_opNorm _) (by positivity)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h v a ha z hz hd) (norm_nonneg _)

theorem uniformDecay : Expected.uniformDecay := by
  intro n U m j N δ hδ
  obtain ⟨g,⟨F,C,hC,hg⟩,h⟩ := (left_family U m).decay N j hδ
  refine ⟨F,C,hC,?_⟩
  intro a K k ha hk z hz hd
  have e : k =ᶠ[𝓝 z] limitK (left a) := by
    obtain ⟨χ,hχ⟩ := exists_cutoff n
    filter_upwards [(open_offDiag U).mem_nhds hz] with w hw
    have t := (hk.2.2 χ hχ 0 {w} (Set.singleton_subset_iff.mpr hw)
      isCompact_singleton).tendsto_at (Set.mem_singleton w)
    have t' := ((left_family U m).1 a ha).converges hχ hw
    have he := tendsto_nhds_unique t
      ((continuousMultilinearCurryFin0 ℝ (Base n) ℂ).symm.continuous.continuousAt.tendsto.comp t')
    exact (continuousMultilinearCurryFin0 ℝ (Base n) ℂ).symm.injective he
  rw [(e.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact (h a ha z hz hd).trans (hg a ha z.1 hz.1.1).2

end JointExpansions.AN19.KernelLimit
