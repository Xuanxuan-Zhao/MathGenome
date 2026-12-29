import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Maximal
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphTrace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory
namespace FourVolumes.AN05.GraphTrace

instance slabFinite (a : ℝ) : IsFiniteMeasure (slabMeasure a) :=
  ⟨by simp [slabMeasure, Real.volume_Ioo]⟩

variable {a : ℝ} {g d : ℝ → ℂ} {b : ℂ}

theorem slab_mass (ha : 0 < a) : (slabMeasure a).real Set.univ = a := by
  simp [Measure.real, slabMeasure, Real.volume_Ioo, ha.le]

theorem slab_L1_le (ha : 0 < a) (hg : MemLp g 2 (slabMeasure a)) :
    (∫ t, ‖g t‖ ∂slabMeasure a) ≤ Real.sqrt a * (eLpNorm g 2 (slabMeasure a)).toReal := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ENNReal) ≤ 2 by norm_num) hg.aestronglyMeasurable
  rw [show 1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal = (1:ℝ)/2 by norm_num] at h
  have hf : slabMeasure a Set.univ ≠ ⊤ := by simp [slabMeasure, Real.volume_Ioo]
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
    show (slabMeasure a Set.univ).toReal = a from slab_mass ha, mul_comm] at hl
  rwa [integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]

theorem Endpoint.estimate (ha : 0 < a) (h : Endpoint a g d b) :
    ‖b‖ ≤ bound a g d := by
  obtain ⟨hg, hd, hb⟩ := h
  have hi := (hg.integrable (by norm_num)).norm
  have hj := (hd.integrable (by norm_num)).norm
  let D := Real.sqrt a * (eLpNorm d 2 (slabMeasure a)).toReal
  have hp : ∀ᵐ t ∂slabMeasure a, ‖b‖ - D ≤ ‖g t‖ := by
    filter_upwards [hb, ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := -a) (b := (0:ℝ)))] with t ht hmem
    rw [sub_le_iff_le_add, ht]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (slab_L1_le ha hd))
    exact setIntegral_mono_set hj (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => ⟨lt_trans hmem.1 hx.1, hx.2⟩)
  have hl := (integral_mono_ae (integrable_const _) hi hp).trans (slab_L1_le ha hg)
  rw [integral_const, slab_mass ha, smul_eq_mul] at hl
  nth_rw 1 [← Real.mul_self_sqrt ha.le] at hl
  rw [mul_assoc] at hl
  have hs := Real.sqrt_pos.2 ha
  have hc := le_of_mul_le_mul_left hl hs
  exact sub_le_iff_le_add.mp ((le_inv_mul_iff₀ hs).mpr hc)


open scoped ContDiff

def primitive (a : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  ∫ t in Set.Iio s, f t ∂slabMeasure a

def tailIntegral (a : ℝ) (d : ℝ → ℂ) (t : ℝ) :=
  ∫ s in Set.Ioi t, d s ∂slabMeasure a

theorem triangle (hd : Integrable d (slabMeasure a)) {f : ℝ → ℝ}
    (hf : Integrable f (slabMeasure a)) :
    Integrable (fun t => f t • tailIntegral a d t) (slabMeasure a) ∧
    (∫ t, f t • tailIntegral a d t ∂slabMeasure a) =
      ∫ s, primitive a f s • d s ∂slabMeasure a := by
  let μ := slabMeasure a
  let F : ℝ → ℝ → ℂ := fun t s => if t < s then f t • d s else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) :=
    (hf.smul_prod hd).indicator (s := {p : ℝ × ℝ | p.1 < p.2})
      (measurableSet_lt measurable_fst measurable_snd)
  have h₁ (t : ℝ) : (∫ s, F t s ∂μ) = f t • tailIntegral a d t := by
    change (∫ s, (Set.Ioi t).indicator (fun s => f t • d s) s ∂μ) = _
    rw [integral_indicator measurableSet_Ioi, integral_smul]
    rfl
  have h₂ (s : ℝ) : (∫ t, F t s ∂μ) = primitive a f s • d s := by
    change (∫ t, (Set.Iio s).indicator (fun t => f t • d s) t ∂μ) = _
    rw [integral_indicator measurableSet_Iio, integral_smul_const]
    rfl
  constructor
  · exact hi.integral_prod_left.congr (Filter.Eventually.of_forall h₁)
  · simpa only [h₁, h₂] using integral_integral_swap (f := F) hi

theorem tail_eq (a : ℝ) (d : ℝ → ℂ) :
    ∀ᵐ t ∂slabMeasure a, tailIntegral a d t = ∫ s in Set.Ioo t 0, d s := by
  unfold tailIntegral slabMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Measure.restrict_restrict measurableSet_Ioi,
    show Set.Ioi t ∩ Set.Ioo (-a) 0 = Set.Ioo t 0 from
      Set.ext fun s => ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,lt_trans ht.1 h.1,h.2⟩⟩]

theorem continuous_slab_smul {f : ℝ → ℝ} (hf : Continuous f)
    (hg : Integrable g (slabMeasure a)) :
    Integrable (fun t => f t • g t) (slabMeasure a) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := (0:ℝ))).exists_bound_of_continuousOn
    hf.continuousOn
  refine hg.bdd_smul C hf.aestronglyMeasurable ?_
  unfold slabMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Set.Ioo_subset_Icc_self ht)

theorem constant_of_zero_mean (ha : 0 < a) (hg : Integrable g (slabMeasure a))
    (hz : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∫ t, f t ∂slabMeasure a) = 0 →
      (∫ t, f t • g t ∂slabMeasure a) = 0) :
    ∀ᵐ t ∂slabMeasure a, g t = a⁻¹ • ∫ s, g s ∂slabMeasure a := by
  let μ := slabMeasure a
  apply ae_eq_of_integral_contDiff_smul_eq hg.locallyIntegrable
    (integrable_const _).locallyIntegrable
  intro f hf _
  have hfi : Integrable f μ :=
    (hf.continuous.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  let c := (∫ t, f t ∂μ) * a⁻¹
  have hmean : (∫ t, f t - c ∂slabMeasure a) = 0 := by
    rw [integral_sub hfi (integrable_const _), integral_const, slab_mass ha, smul_eq_mul]
    dsimp [c, μ]
    rw [mul_left_comm, mul_inv_cancel₀ ha.ne', mul_one, sub_self]
  have h := hz (fun t => f t - c) (hf.sub contDiff_const) hmean
  simp only [sub_smul] at h
  rw [integral_sub (continuous_slab_smul hf.continuous hg) (show Integrable (fun t => c • g t) _ from hg.smul c),
    integral_smul, sub_eq_zero] at h
  rw [h, integral_smul_const, ← mul_smul]

/-- A test with derivative f and zero initial value has final value ∫ f.
For a normal entry there is no restriction on that value. -/
def TestIdentity (a : ℝ) (g d : ℝ → ℂ) (normal : Prop) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ((∫ t, f t ∂slabMeasure a) = 0 ∨ normal) →
    (∫ t, f t • g t ∂slabMeasure a) +
      (∫ s, primitive a f s • d s ∂slabMeasure a) = 0

theorem endpoint_of_testIdentity {normal : Prop} (ha : 0 < a)
    (hg : MemLp g 2 (slabMeasure a)) (hd : MemLp d 2 (slabMeasure a))
    (h : TestIdentity a g d normal) :
    ∃ b, Endpoint a g d b ∧ ‖b‖ ≤ bound a g d ∧ (normal → b = 0) := by
  have hi := hg.integrable (by norm_num)
  have hj := hd.integrable (by norm_num)
  have ht : Integrable (tailIntegral a d) (slabMeasure a) := by
    simpa using (triangle hj (integrable_const (1 : ℝ))).1
  let F := fun t => g t + tailIntegral a d t
  have hz (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
      (hm : (∫ t, f t ∂slabMeasure a) = 0 ∨ normal) :
      (∫ t, f t • F t ∂slabMeasure a) = 0 := by
    have hfi : Integrable f (slabMeasure a) :=
      (hf.continuous.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    simp only [F, smul_add]
    rw [integral_add (continuous_slab_smul hf.continuous hi) (triangle hj hfi).1,
      (triangle hj hfi).2]
    exact h f hf hm
  let b := a⁻¹ • ∫ s, F s ∂slabMeasure a
  have hb : Endpoint a g d b := by
    refine ⟨hg, hd, ?_⟩
    have hc := constant_of_zero_mean ha (show Integrable F _ from hi.add ht)
      (fun f hf hm => hz f hf (.inl hm))
    filter_upwards [hc, tail_eq a d] with t h₁ h₂
    rw [← h₂]
    exact h₁.symm
  refine ⟨b, hb, hb.estimate ha, fun hn => ?_⟩
  have hzero := hz (fun _ => 1) contDiff_const (.inr hn)
  simp only [one_smul] at hzero
  simp [b, hzero]

section Slices
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem L2norm_eq {f : X → ℂ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

theorem integral_product_bound {f w : X → ℂ} (hf : MemLp f 2 μ) (hw : MemLp w 2 μ) :
    ‖∫ x, f x * w x ∂μ‖ ≤ (eLpNorm f 2 μ).toReal * Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, L2norm_eq hf, Real.sqrt_eq_rpow]
  have hc : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  simpa only [Real.rpow_two] using integral_mul_norm_le_Lp_mul_Lq hc
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp w (ENNReal.ofReal 2) μ by simpa using hw)

def slice (μ : Measure X) (f : X → ℂ) (w : X × ℝ → ℂ) (t : ℝ) :=
  ∫ x, f x * w (x,t) ∂μ

def energy (μ : Measure X) (w : X × ℝ → ℂ) (t : ℝ) :=
  Real.sqrt (∫ x, ‖w (x,t)‖ ^ 2 ∂μ)

variable [SFinite μ]
theorem energy_mem {w : X × ℝ → ℂ} (hw : MemLp w 2 (μ.prod (slabMeasure a))) :
    MemLp (energy μ w) 2 (slabMeasure a) := by
  have hi := ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw).integral_prod_right
  have hm : AEStronglyMeasurable (energy μ w) (slabMeasure a) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine hi.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [energy, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (integral_nonneg
    (fun x => sq_nonneg ‖w (x,t)‖) (μ := μ))]

theorem slice_bound {f : X → ℂ} {w : X × ℝ → ℂ} (hf : MemLp f 2 μ)
    (hw : MemLp w 2 (μ.prod (slabMeasure a))) :
    ∀ᵐ t ∂slabMeasure a, ‖slice μ f w t‖ ≤ (eLpNorm f 2 μ).toReal * energy μ w t := by
  have hi := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  filter_upwards [hw.aestronglyMeasurable.prodMk_right, hi.prod_left_ae] with t ht hi'
  exact integral_product_bound hf ((memLp_two_iff_integrable_sq_norm ht).mpr hi')


theorem slice_meas {f : X → ℂ} {w : X × ℝ → ℂ} (hf : MemLp f 2 μ)
    (hw : MemLp w 2 (μ.prod (slabMeasure a))) :
    AEStronglyMeasurable (slice μ f w) (slabMeasure a) := by
  have hm : AEStronglyMeasurable (fun p : X × ℝ => f p.1 * w p) (μ.prod (slabMeasure a)) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hw.aestronglyMeasurable
  exact hm.prod_swap.integral_prod_right'

end Slices

open NormalSymbol
variable {n : ℕ}

def jet (ψ : FaceSpace n → ℂ) : Option (Tang n) → FaceSpace n → ℂ
  | none => ψ
  | some i => fun x => fderiv ℝ ψ x (Pi.single i 1)

theorem jet_le (ψ : FaceSpace n → ℂ) (i : Option (Tang n)) :
    (eLpNorm (jet ψ i) 2 volume).toReal ≤ testNorm ψ := by
  apply Real.le_sqrt_of_sq_le
  cases i with
  | none => exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  | some i =>
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    exact Finset.single_le_sum (f := fun j => (eLpNorm (jet ψ (some j)) 2 volume).toReal ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem jet_mem {ψ : FaceSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (i : Option (Tang n)) :
    MemLp (jet ψ i) 2 volume := by
  cases i with
  | none => exact hψ.continuous.memLp_of_hasCompactSupport hc
  | some i =>
    apply Continuous.memLp_of_hasCompactSupport
    · exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    · exact (hc.fderiv ℝ).comp_left (g := fun L : FaceSpace n →L[ℝ] ℂ =>
        L (Pi.single i 1)) rfl

def jetPair (ψ : FaceSpace n → ℂ) (w : Option (Tang n) → Flat n → ℂ) (t : ℝ) :=
  ∑ i, slice volume (jet ψ i) (w i) t

def jetEnergy (w : Option (Tang n) → Flat n → ℂ) (t : ℝ) :=
  ∑ i, energy volume (w i) t

theorem jetPair_bound {ψ : FaceSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {w : Option (Tang n) → Flat n → ℂ}
    (hw : ∀ i, MemLp (w i) 2 (volume.prod (slabMeasure a))) :
    MemLp (jetPair ψ w) 2 (slabMeasure a) ∧
    (eLpNorm (jetPair ψ w) 2 (slabMeasure a)).toReal ≤
      (eLpNorm (jetEnergy w) 2 (slabMeasure a)).toReal * testNorm ψ := by
  have he : MemLp (jetEnergy w) 2 (slabMeasure a) :=
    memLp_finsetSum _ (fun i _ => energy_mem (hw i))
  have hi (i : Option (Tang n)) : ∀ᵐ t ∂slabMeasure a,
      ‖slice volume (jet ψ i) (w i) t‖ ≤ testNorm ψ * energy volume (w i) t := by
    filter_upwards [slice_bound (jet_mem hψ hc i) (hw i)] with t ht
    exact ht.trans (mul_le_mul_of_nonneg_right (jet_le ψ i) (Real.sqrt_nonneg _))
  have hm : MemLp (jetPair ψ w) 2 (slabMeasure a) := by
    unfold jetPair
    apply memLp_finsetSum (f := fun i => slice volume (jet ψ i) (w i))
    intro i _
    exact ((energy_mem (hw i)).const_smul (testNorm ψ)).mono'
      (slice_meas (jet_mem hψ hc i) (hw i)) (hi i)
  refine ⟨hm, ?_⟩
  have hb : ∀ᵐ t ∂slabMeasure a, ‖jetPair ψ w t‖ ≤ ‖(testNorm ψ • jetEnergy w) t‖ := by
    filter_upwards [Filter.eventually_all.mpr hi] with t ht
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => ht i)).trans ?_)
    rw [← Finset.mul_sum]
    exact le_abs_self _
  have hl := ENNReal.toReal_mono (he.const_smul (testNorm ψ)).eLpNorm_ne_top
    (eLpNorm_mono_ae hm.aestronglyMeasurable hb)
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ testNorm ψ from Real.sqrt_nonneg _), mul_comm] at hl
  exact hl

open TopologicalSpace
variable {q : ℕ} {Ω : Opens (Cn n)} {φ : Cn n → ℝ}

/-- Simultaneous weak testing, with the order of the two inner products
chosen so that the unknown coefficient occurs linearly. -/
theorem graph_test (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (hs : u ∈ (maximalDelBar Ω φ (q+1)).domain)
    (p : (maximalDelBar Ω φ q).domain)
    (r : (hilbertDelBarAdjoint Ω φ (q+1)).domain) :
    weightedInner u (maximalDelBar Ω φ q p) -
      weightedInner (hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩) p.val +
    (weightedInner u (hilbertDelBarAdjoint Ω φ (q+1) r) -
      weightedInner (maximalDelBar Ω φ (q+1) ⟨u,hs⟩) r.val) = 0 := by
  have hc : ContinuousOn φ Ω := hφ.1.mono subset_closure
  have ht := LinearPMap.adjoint_isFormalAdjoint
    (T := maximalDelBar Ω φ q) (Maximal.maximalProperties Ω φ hc q).2.1
  have hr := LinearPMap.adjoint_isFormalAdjoint
    (T := maximalDelBar Ω φ (q+1)) (Maximal.maximalProperties Ω φ hc (q+1)).2.1 r ⟨u,hs⟩
  exact (congrArg₂ (· + ·) (sub_eq_zero.mpr (LinearPMap.IsFormalAdjoint.symm ht p ⟨u,hu⟩))
    (sub_eq_zero.mpr hr)).trans (zero_add _)

theorem trace_of_jets {K : Set (FaceSpace n)} (hK : IsCompact K) (ha : 0 < a)
    (k : Fin n) (G : AntiIndex n (q+1) → (FaceSpace n → ℂ) → ℝ → ℂ)
    (v w : AntiIndex n (q+1) → Option (Tang n) → Flat n → ℂ)
    (hv : ∀ J i, MemLp (v J i) 2 (volume.prod (slabMeasure a)))
    (hw : ∀ J i, MemLp (w J i) 2 (volume.prod (slabMeasure a)))
    (ht : ∀ J ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
      G J ψ =ᵐ[slabMeasure a] jetPair ψ (v J) ∧
      TestIdentity a (G J ψ) (jetPair ψ (w J)) (k ∈ J.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : AntiIndex n (q+1)) (ψ : FaceSpace n → ℂ),
      ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
      let g := G J ψ
      ∃ (d : ℝ → ℂ) (b : ℂ), Endpoint a g d b ∧
        ‖b‖ ≤ bound a g d ∧ bound a g d ≤ C * testNorm ψ ∧ (k ∈ J.val → b = 0) := by
  let N := fun z : Option (Tang n) → Flat n → ℂ =>
    (eLpNorm (jetEnergy z) 2 (slabMeasure a)).toReal
  let c := fun J => (Real.sqrt a)⁻¹ * N (v J) + Real.sqrt a * N (w J)
  have hn (J) : 0 ≤ c J := by unfold c N; positivity
  refine ⟨∑ J, c J, Finset.sum_nonneg (fun J _ => hn J), ?_⟩
  intro J ψ hψ hKψ
  have hc : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport _) hKψ
  obtain ⟨he, hid⟩ := ht J ψ hψ hKψ
  obtain ⟨hg, bg⟩ := jetPair_bound hψ hc (hv J)
  obtain ⟨hd, bd⟩ := jetPair_bound hψ hc (hw J)
  obtain ⟨b,hb,hb',hz⟩ := endpoint_of_testIdentity ha (hg.ae_eq he.symm) hd hid
  refine ⟨_,b,hb,hb',?_,hz⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := c) (fun j _ => hn j) (Finset.mem_univ J))
    (show 0 ≤ testNorm ψ from Real.sqrt_nonneg _))
  unfold bound
  rw [eLpNorm_congr_ae he]
  unfold c
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left bg (by positivity))
    (mul_le_mul_of_nonneg_left bd (Real.sqrt_nonneg _))


def localCoeff (h : OpenPartialHomeomorph (Cn n) (Flat n))
    (e : Flat n → Fin n → Cn n) (u : Cn n → AntiFiber n q)
    (K : Set (FaceSpace n)) (J : AntiIndex n q) : Flat n → ℂ := by
  classical
  exact {p : Flat n | p.1 ∈ K}.indicator (fun p => coeff (e p) (u (h.symm p)) J)

def zeroOrder (v : Flat n → ℂ) : Option (Tang n) → Flat n → ℂ
  | none => v
  | some _ => 0

theorem pairing_eq (h : OpenPartialHomeomorph (Cn n) (Flat n))
    (e : Flat n → Fin n → Cn n) (u : Cn n → AntiFiber n q)
    (K : Set (FaceSpace n)) (J : AntiIndex n q) {ψ : FaceSpace n → ℂ}
    (hs : tsupport ψ ⊆ K) :
    pairing h e u J ψ = jetPair ψ (zeroOrder (localCoeff h e u K J)) := by
  classical
  funext t
  unfold jetPair
  rw [Finset.sum_eq_single_of_mem none (Finset.mem_univ _)]
  · unfold pairing slice
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [jet, zeroOrder, localCoeff, hx]
    · have hz : ψ x = 0 := by
        by_contra hne
        exact hx (hs (subset_tsupport ψ hne))
      simp [jet, hz]
  · rintro (_|i) _ hne
    · exact False.elim (hne rfl)
    · simp [slice, zeroOrder]

theorem trace_of_local_tests {K : Set (FaceSpace n)} (hK : IsCompact K) (ha : 0 < a)
    (h : OpenPartialHomeomorph (Cn n) (Flat n)) (e : Flat n → Fin n → Cn n)
    (u : Cn n → AntiFiber n (q+1)) (k : Fin n)
    (hv : ∀ J, MemLp (localCoeff h e u K J) 2 (volume.prod (slabMeasure a)))
    (hw : ∀ J : AntiIndex n (q+1), ∃ w : Option (Tang n) → Flat n → ℂ,
      (∀ i, MemLp (w i) 2 (volume.prod (slabMeasure a))) ∧
      ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
        TestIdentity a (pairing h e u J ψ) (jetPair ψ w) (k ∈ J.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : AntiIndex n (q+1)) (ψ : FaceSpace n → ℂ),
      ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
      let g := pairing h e u J ψ
      ∃ (d : ℝ → ℂ) (b : ℂ), Endpoint a g d b ∧
        ‖b‖ ≤ bound a g d ∧ bound a g d ≤ C * testNorm ψ ∧ (k ∈ J.val → b = 0) := by
  choose w hm ht using hw
  refine trace_of_jets hK ha k (pairing h e u)
    (fun J => zeroOrder (localCoeff h e u K J)) w ?_ hm ?_
  · rintro J (_|i)
    · exact hv J
    · exact MemLp.zero
  · intro J ψ hψ hs
    exact ⟨Filter.EventuallyEq.of_eq (pairing_eq h e u K J hs), ht J ψ hψ hs⟩

open scoped ENNReal NNReal

section ChangeOfVariables
variable {h : OpenPartialHomeomorph (Cn n) (Flat n)}
    {e : Flat n → Fin n → Cn n} {k : Fin n}

def identify (k : Fin n) : Flat n ≃L[ℝ] Cn n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [Flat, FaceSpace, Cn, Module.finrank_prod, Module.finrank_pi_fintype,
      Complex.finrank_real_complex]
    have := k.isLt
    omega)

def chartHaar (k : Fin n) : Measure (Cn n) :=
  Measure.map (identify k) volume

instance chartHaar_addHaar (k : Fin n) : (chartHaar k).IsAddHaarMeasure :=
  (identify k).isAddHaarMeasure_map ((Measure.pi (fun _ : Tang n => (volume : Measure ℝ))).prod volume)

def chartJac (k : Fin n) (h : OpenPartialHomeomorph (Cn n) (Flat n)) (z : Cn n) :=
  |(fderiv ℝ (identify k ∘ h) z).det|

theorem chartJac_continuous (hh : Adapted Ω h e k) :
    ContinuousOn (chartJac k h) h.source := by
  have hc : ContDiffOn ℝ ∞ (identify k ∘ h) h.source :=
    (identify k).contDiff.comp_contDiffOn hh.1
  exact (ContinuousLinearMap.continuous_det.comp_continuousOn
    (hc.continuousOn_fderiv_of_isOpen h.open_source (by simp))).abs

theorem chart_measure (hh : Adapted Ω h e k) {U : Set (Flat n)}
    (hm : MeasurableSet U) (hu : U ⊆ h.target) :
    Measure.map h.symm (volume.restrict U) =
      ((chartHaar k).restrict (h.symm '' U)).withDensity
        (fun z => ENNReal.ofReal (chartJac k h z)) := by
  have hc := h.continuousOn_symm.mono hu
  have hs := hm.image_of_continuousOn_injOn hc (h.symm.injOn.mono hu)
  have ht : h.symm '' U ⊆ h.source := Set.image_subset_iff.mpr fun _ hx => h.map_target (hu hx)
  have hd : DifferentiableOn ℝ (identify k ∘ h) h.source :=
    ((identify k).contDiff.comp_contDiffOn hh.1).differentiableOn (by simp)
  ext s hsm
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hm) hsm,
    Measure.restrict_apply' hm, withDensity_apply _ hsm, Measure.restrict_restrict hsm]
  have hi : Set.InjOn (identify k ∘ h) (s ∩ h.symm '' U) :=
    fun _ hx _ hy he => h.injOn (ht hx.2) (ht hy.2) ((identify k).injective he)
  have heq : (identify k) ⁻¹' ((identify k ∘ h) '' (s ∩ h.symm '' U)) =
      h.symm ⁻¹' s ∩ U := by
    rw [Set.image_comp, Set.preimage_image_eq _ (identify k).injective]
    ext x
    constructor
    · rintro ⟨_,⟨hz,y,hy,rfl⟩,rfl⟩
      rw [h.right_inv (hu hy)]
      exact ⟨hz,hy⟩
    · exact fun hx => ⟨h.symm x, ⟨hx.1, x, hx.2, rfl⟩, h.right_inv (hu hx.2)⟩
  have hem : MeasurableEmbedding (identify k) :=
    (identify k).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  unfold chartJac
  rw [lintegral_abs_det_fderiv_eq_addHaar_image (chartHaar k) (hsm.inter hs)
    (fun z hz => ((hd.differentiableAt (h.open_source.mem_nhds (ht hz.2))).hasFDerivAt).hasFDerivWithinAt)
    hi, chartHaar, hem.map_apply, heq]

theorem cnHaar (n : ℕ) : (volume : Measure (Cn n)).IsAddHaarMeasure := by
  change (Measure.pi (fun _ : Fin n => (volume : Measure ℂ))).IsAddHaarMeasure
  infer_instance

theorem memLp_unweighted {E : Type} [NormedAddCommGroup E] {u : Cn n → E}
    (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (hu : MemLp u 2 (weightedMeasure Ω φ)) : MemLp u 2 (volume.restrict (Ω : Set (Cn n))) := by
  obtain ⟨C,hC⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hφ.1
  refine hu.of_measure_le_smul (c := ENNReal.ofReal (Real.exp C)) ENNReal.ofReal_ne_top ?_
  unfold weightedMeasure lebesgueVolume
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  have hone : (volume.restrict (Ω : Set (Cn n))).withDensity (fun _ => 1) =
      volume.restrict (Ω : Set (Cn n)) := by rw [withDensity_const, one_smul]
  refine hone.ge.trans (withDensity_mono ?_)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal,
    Real.one_le_exp_iff, ← sub_eq_add_neg]
  exact sub_nonneg.mpr ((le_abs_self _).trans (hC z (subset_closure hz)))

theorem memLp_chart_restricted {E : Type} [NormedAddCommGroup E] {u : Cn n → E}
    (hh : Adapted Ω h e k) 
    {U L : Set (Flat n)} (hm : MeasurableSet U) (hl : IsCompact L)
    (hul : U ⊆ L) (hlt : L ⊆ h.target) (hu : MemLp u 2 (volume.restrict (h.symm '' U))) :
    MemLp (u ∘ h.symm) 2 (volume.restrict U) := by
  have ht := hul.trans hlt
  have hc := h.continuousOn_symm.mono ht
  refine MemLp.comp_of_map ?_ (hc.aemeasurable hm)
  rw [chart_measure hh hm ht]
  have hs := hm.image_of_continuousOn_injOn hc (h.symm.injOn.mono ht)
  let : (volume : Measure (Cn n)).IsAddHaarMeasure := cnHaar n
  have hp : MemLp u 2 ((chartHaar k).restrict (h.symm '' U)) := by
    rw [Measure.isAddLeftInvariant_eq_smul (chartHaar k) volume, Measure.restrict_smul]
    exact hu.smul_measure_nnreal
  have hL := hl.image_of_continuousOn (h.continuousOn_symm.mono hlt)
  have hS : h.symm '' L ⊆ h.source := Set.image_subset_iff.mpr fun _ hx => h.map_target (hlt hx)
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn ((chartJac_continuous hh).mono hS)
  refine hp.of_measure_le_smul (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hs] with z hz
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC z (Set.image_mono hul hz)))


theorem memLp_chart {E : Type} [NormedAddCommGroup E] {u : Cn n → E}
    (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (hh : Adapted Ω h e k) (hu : MemLp u 2 (weightedMeasure Ω φ))
    {U L : Set (Flat n)} (hm : MeasurableSet U) (hl : IsCompact L)
    (hul : U ⊆ L) (hlt : L ⊆ h.target) (hn : ∀ x ∈ U, x.2 < 0) :
    MemLp (u ∘ h.symm) 2 (volume.restrict U) := by
  have ht := hul.trans hlt
  have hi : h.symm '' U ⊆ (Ω : Set (Cn n)) := by
    rintro _ ⟨x,hx,rfl⟩
    apply (hh.2.2.1 _ (h.map_target (ht hx))).mpr
    rw [h.right_inv (ht hx)]
    exact hn x hx
  exact memLp_chart_restricted hh hm hl hul hlt ((memLp_unweighted hΩ hφ hu).mono_measure
    (Measure.restrict_mono hi le_rfl))

open scoped ComplexConjugate

theorem inFrame_continuous (v : AntiFiber n q) (J : AntiIndex n q) :
    Continuous (fun E : Fin n → Cn n => inFrame E v J) := by
  simp only [inFrame, WithLp.ofLp_toLp]
  apply continuous_finsetSum
  intro K _
  apply Continuous.mul _ continuous_const
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply]
  exact (continuous_apply _).comp (continuous_apply _)

theorem restrict_slab {K : Set (FaceSpace n)} (hK : MeasurableSet K) :
    ((volume : Measure (FaceSpace n)).prod (slabMeasure a)).restrict
      {x : Flat n | x.1 ∈ K} = volume.restrict (K ×ˢ Set.Ioo (-a) 0) := by
  have he := Measure.prod_restrict (μ := (volume : Measure (FaceSpace n))) (ν := volume)
    Set.univ (Set.Ioo (-a) 0)
  rw [Measure.restrict_univ] at he
  unfold slabMeasure
  rw [he, Measure.restrict_restrict (show MeasurableSet {x : Flat n | x.1 ∈ K} from measurable_fst hK)]
  have hs : {x : Flat n | x.1 ∈ K} ∩ (Set.univ ×ˢ Set.Ioo (-a) 0) =
      K ×ˢ Set.Ioo (-a) 0 := by ext x; simp
  rw [hs]
  rfl

theorem localCoeff_memLp (hΩ : SmoothBoundedDomain (Ω : Set (Cn n)))
    (hφ : UpToClosure 2 Ω φ) (hh : Adapted Ω h e k)
    {K : Set (FaceSpace n)} (hK : IsCompact K) (ht : K ×ˢ Set.Icc (-a) 0 ⊆ h.target)
    (u : WeightedL2 Ω φ q) (J : AntiIndex n q) :
    MemLp (localCoeff h e u K J) 2 (volume.prod (slabMeasure a)) := by
  unfold localCoeff
  rw [memLp_indicator_iff_restrict (show MeasurableSet {x : Flat n | x.1 ∈ K} from measurable_fst hK.measurableSet).nullMeasurableSet,
    restrict_slab hK.measurableSet]
  let U := K ×ˢ Set.Ioo (-a) 0
  let L := K ×ˢ Set.Icc (-a) 0
  have hl : IsCompact L := hK.prod isCompact_Icc
  have hm : MeasurableSet U := hK.measurableSet.prod measurableSet_Ioo
  have hs : U ⊆ L := Set.prod_mono_right Set.Ioo_subset_Icc_self
  unfold coeff
  apply memLp_finsetSum (f := fun I x =>
    conj (inFrame (e x) (antiBasis n q J) I) * u (h.symm x) I)
  intro I _
  have hp := memLp_chart hΩ hφ hh ((EuclideanSpace.proj I : AntiFiber n q →L[ℂ] ℂ).comp_memLp u)
    hm hl hs ht (fun _ hx => hx.2.2)
  have hc : ContinuousOn (fun x => conj (inFrame (e x) (antiBasis n q J) I)) L :=
    (continuous_star.comp (inFrame_continuous _ I)).comp_continuousOn
      (hh.2.2.2.1.continuousOn.mono ht)
  obtain ⟨C,hC⟩ := hl.exists_bound_of_continuousOn hc
  have hb := memLp_top_of_bound ((hc.mono hs).aestronglyMeasurable (μ := volume) hm)
    C ((ae_restrict_mem hm).mono fun x hx => hC x (hs hx))
  exact hb.mul hp

end ChangeOfVariables

section Jacobian
variable {h : OpenPartialHomeomorph (Cn n) (Flat n)}
    {e : Flat n → Fin n → Cn n} {k : Fin n}

theorem chartJac_pos (hh : Adapted Ω h e k) {z : Cn n} (hz : z ∈ h.source) :
    0 < chartJac k h z := by
  let f := identify k ∘ h
  let g := h.symm ∘ (identify k).symm
  have hf : DifferentiableAt ℝ f z := (identify k).differentiableAt.comp z
    ((hh.1.differentiableOn (by simp)).differentiableAt (h.open_source.mem_nhds hz))
  have hg : DifferentiableAt ℝ g (f z) := by
    apply DifferentiableAt.comp _ _ (identify k).symm.differentiableAt
    apply (hh.2.1.differentiableOn (by simp)).differentiableAt
    apply h.open_target.mem_nhds
    simpa [f] using h.map_source hz
  have hid : g ∘ f =ᶠ[nhds z] id := by
    filter_upwards [h.open_source.mem_nhds hz] with x hx
    simp [g,f,h.left_inv hx]
  have hd := hid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hg hf, fderiv_id] at hd
  have hlin : (fderiv ℝ g (f z)).toLinearMap.comp (fderiv ℝ f z).toLinearMap =
      LinearMap.id := congrArg ContinuousLinearMap.toLinearMap hd
  apply abs_pos.mpr
  change LinearMap.det (fderiv ℝ f z).toLinearMap ≠ 0
  intro he
  have := congrArg LinearMap.det hlin
  rw [LinearMap.det_comp, he, mul_zero, LinearMap.det_id] at this
  exact zero_ne_one this

theorem det_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ContDiff ℝ ∞ (fun L : E →L[ℝ] E => L.det) := by
  let b := Module.finBasis ℝ E
  change ContDiff ℝ ∞ (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  let l : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ (σ i) i).comp
      ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
  exact l.toContinuousLinearMap.contDiff

theorem chartJac_smooth (hh : Adapted Ω h e k) :
    ContDiffOn ℝ ∞ (chartJac k h) h.source := by
  have hc : ContDiffOn ℝ ∞ (identify k ∘ h) h.source :=
    (identify k).contDiff.comp_contDiffOn hh.1
  exact (det_smooth.comp_contDiffOn
    (hc.fderiv_of_isOpen h.open_source (by simp))).abs fun _ hz =>
      abs_pos.mp (chartJac_pos hh hz)

def chartScale (k : Fin n) : ℝ := (chartHaar k).addHaarScalarFactor volume

theorem chartScale_pos : 0 < chartScale k := by
  let : (volume : Measure (Cn n)).IsAddHaarMeasure := cnHaar n
  exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

theorem chart_integral (hh : Adapted Ω h e k) {U : Set (Flat n)}
    (hm : MeasurableSet U) (hu : U ⊆ h.target)
    {F : Cn n → ℂ} (hf : AEStronglyMeasurable F (volume.restrict (h.symm '' U))) :
    (∫ x in U, F (h.symm x)) =
      chartScale k • ∫ z in h.symm '' U, chartJac k h z • F z := by
  let : (volume : Measure (Cn n)).IsAddHaarMeasure := cnHaar n
  have hc := h.continuousOn_symm.mono hu
  have hs := hm.image_of_continuousOn_injOn hc (h.symm.injOn.mono hu)
  have ht : h.symm '' U ⊆ h.source := Set.image_subset_iff.mpr fun _ hx => h.map_target (hu hx)
  have hfm : AEStronglyMeasurable F (Measure.map h.symm (volume.restrict U)) := by
    rw [chart_measure hh hm hu, Measure.isAddLeftInvariant_eq_smul (chartHaar k) volume,
      Measure.restrict_smul]
    exact (hf.smul_measure ((chartHaar k).addHaarScalarFactor volume)).mono_ac (withDensity_absolutelyContinuous _ _)
  have hd : ContinuousOn (fun z => ENNReal.ofReal (chartJac k h z)) (h.symm '' U) := ENNReal.continuous_ofReal.comp_continuousOn ((chartJac_continuous hh).mono ht)
  rw [← integral_map (hc.aemeasurable hm) hfm, chart_measure hh hm hu,
    integral_withDensity_eq_integral_toReal_smul₀ (hd.aemeasurable hs)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    Measure.isAddLeftInvariant_eq_smul (chartHaar k) volume, Measure.restrict_smul,
    integral_smul_nnreal_measure]
  simp only [chartJac, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

end Jacobian

section InteriorTests

theorem slab_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} (hi : Integrable F (slabMeasure a))
    (hz : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Set.Ioo (-a) 0 →
      (∫ t, f t • F t ∂slabMeasure a) = 0) :
    ∀ᵐ t ∂slabMeasure a, F t = 0 := by
  have h := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hi.locallyIntegrable.locallyIntegrableOn (Set.Ioo (-a) 0)) (fun f hf _ hs => hz f hf hs)
  filter_upwards [h, ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -a) (b := 0))]
    with t ht hs
  exact ht hs

theorem slab_bump (ha : 0 < a) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
    tsupport ρ ⊆ Set.Ioo (-a) 0 ∧ (∫ t, ρ t ∂slabMeasure a) ≠ 0 := by
  by_contra! hz
  have h := slab_zero (integrable_const (μ := slabMeasure a) (1 : ℝ))
    (fun f hf hs => by simpa using hz f hf hs)
  have hm := integral_congr_ae h
  rw [integral_const, slab_mass ha, smul_eq_mul, mul_one, integral_zero] at hm
  exact ha.ne' hm

set_option maxHeartbeats 400000 in
theorem slab_constant (ha : 0 < a) (hi : Integrable g (slabMeasure a))
    {normal : Prop}
    (hz : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Set.Ioo (-a) 0 →
      ((∫ t, f t ∂slabMeasure a) = 0 ∨ normal) →
      (∫ t, f t • g t ∂slabMeasure a) = 0) :
    ∃ c : ℂ, (∀ᵐ t ∂slabMeasure a, g t = c) ∧ (normal → c = 0) := by
  obtain ⟨ρ, hρ, hsρ, hne⟩ := slab_bump ha
  let m := ∫ t, ρ t ∂slabMeasure a
  let v := ∫ t, ρ t • g t ∂slabMeasure a
  refine ⟨m⁻¹ • v, ?_, fun hn => ?_⟩
  · suffices ∀ᵐ t ∂slabMeasure a, g t - m⁻¹ • v = 0 by
      simpa only [Pi.sub_apply, sub_eq_zero] using this
    apply slab_zero (show Integrable (fun t => g t - m⁻¹ • v) _ from hi.sub (integrable_const _))
    intro f hf hs
    let r := (∫ t, f t ∂slabMeasure a) * m⁻¹
    have hsub : tsupport (fun t => f t - r • ρ t) ⊆ Set.Ioo (-a) 0 :=
      (tsupport_sub f (fun t => r • ρ t)).trans (Set.union_subset hs
        ((tsupport_smul_subset_right (fun _ => r) ρ).trans hsρ))
    have hfi : Integrable f (slabMeasure a) :=
      (hf.continuous.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hρi : Integrable ρ (slabMeasure a) :=
      (hρ.continuous.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hmean : (∫ t, f t - r • ρ t ∂slabMeasure a) = 0 := by
      rw [integral_sub hfi (show Integrable (fun t => r • ρ t) _ from hρi.smul r),
        integral_smul, smul_eq_mul]
      change _ - _ * m = 0
      unfold r
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, sub_self]
    have h := hz (fun t => f t - r • ρ t) (hf.sub ((contDiff_const (c := r)).smul hρ)) hsub (.inl hmean)
    have hfg := continuous_slab_smul hf.continuous hi
    have hρg := continuous_slab_smul hρ.continuous hi
    simp only [sub_smul, smul_assoc] at h
    rw [integral_sub hfg (show Integrable (fun t => r • ρ t • g t) _ from hρg.smul r),
      integral_smul, sub_eq_zero] at h
    simp only [smul_sub]
    rw [integral_sub hfg (hfi.smul_const _), h, integral_smul_const, ← mul_smul, sub_eq_zero]
  · exact (congrArg (m⁻¹ • ·) (hz ρ hρ hsρ (.inr hn))).trans (smul_zero _)

def InteriorIdentity (a : ℝ) (g d : ℝ → ℂ) (normal : Prop) : Prop :=
  ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Set.Ioo (-a) 0 →
    ((∫ t, f t ∂slabMeasure a) = 0 ∨ normal) →
    (∫ t, f t • g t ∂slabMeasure a) +
      (∫ s, primitive a f s • d s ∂slabMeasure a) = 0

theorem InteriorIdentity.extend {normal : Prop} (ha : 0 < a)
    (hi : Integrable g (slabMeasure a)) (hj : Integrable d (slabMeasure a))
    (h : InteriorIdentity a g d normal) : TestIdentity a g d normal := by
  have ht : Integrable (tailIntegral a d) (slabMeasure a) := by
    simpa using (triangle hj (integrable_const (1 : ℝ))).1
  let F := fun t => g t + tailIntegral a d t
  have eq (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ t, f t • F t ∂slabMeasure a) =
      (∫ t, f t • g t ∂slabMeasure a) +
        (∫ s, primitive a f s • d s ∂slabMeasure a) := by
    have hfi : Integrable f (slabMeasure a) :=
      (hf.continuous.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    simp only [F, smul_add]
    rw [integral_add (continuous_slab_smul hf.continuous hi) (triangle hj hfi).1,
      (triangle hj hfi).2]
  obtain ⟨c,hc,hz⟩ := slab_constant ha (show Integrable F _ from hi.add ht)
    (normal := normal) (fun f hf hs hm => (eq f hf).trans (h f hf hs hm))
  intro f hf hm
  rw [← eq f hf, integral_congr_ae (show (fun t => f t • F t) =ᵐ[slabMeasure a]
    (fun t => f t • c) from hc.mono fun t ht' => by simp [ht']), integral_smul_const]
  rcases hm with hm|hn
  · rw [hm, zero_smul]
  · rw [hz hn, smul_zero]

variable {f : ℝ → ℝ}

theorem primitive_eq_integral (hs : tsupport f ⊆ Set.Ioo (-a) 0) (s : ℝ) :
    primitive a f s = ∫ t in Set.Iic s, f t := by
  unfold primitive slabMeasure
  rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_comm,
    ← Measure.restrict_restrict measurableSet_Ioo, integral_Iic_eq_integral_Iio]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    by_contra fun hn => hx (hs (subset_tsupport f hn))

theorem primitive_deriv (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Set.Ioo (-a) 0) (s : ℝ) :
    HasDerivAt (primitive a f) (f s) s := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hs.trans Set.Ioo_subset_Icc_self)
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have he : primitive a f = fun y => (∫ t in (0:ℝ)..y, f t) + ∫ t in Set.Iic 0, f t := by
    funext y
    rw [primitive_eq_integral hs, ← sub_eq_iff_eq_add]
    exact intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
    hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuous.continuousAt).add_const _

theorem primitive_smooth (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Set.Ioo (-a) 0) :
    ContDiff ℝ ∞ (primitive a f) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun s => (primitive_deriv hf hs s).differentiableAt,
    (show deriv (primitive a f) = f from funext fun s => (primitive_deriv hf hs s).deriv).symm ▸ hf⟩

theorem primitive_support (ha : 0 < a) (hs : tsupport f ⊆ Set.Ioo (-a) 0) :
    tsupport (primitive a f) ⊆ Set.Ioi (-a) ∧
    ((∫ t, f t ∂slabMeasure a) = 0 → tsupport (primitive a f) ⊆ Set.Iio 0) := by
  let L := insert (-a/2) (tsupport f)
  have hL : L ⊆ Set.Ioo (-a) 0 := Set.insert_subset (show -a/2 ∈ Set.Ioo (-a) 0 from
    ⟨by linarith, by linarith⟩) hs
  have hc : IsCompact L := (isCompact_Icc.of_isClosed_subset (isClosed_tsupport f)
    (hs.trans Set.Ioo_subset_Icc_self)).insert _
  obtain ⟨b,hb,hmin⟩ := hc.exists_isLeast (Set.insert_nonempty _ _)
  obtain ⟨c,hc',hmax⟩ := hc.exists_isGreatest (Set.insert_nonempty _ _)
  constructor
  · refine Set.Subset.trans (b := Set.Ici b) (closure_minimal ?_ isClosed_Ici)
      (fun _ hx => lt_of_lt_of_le (hL hb).1 hx)
    intro t ht
    by_contra h
    have htb : t < b := lt_of_not_ge h
    apply ht
    unfold primitive
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    by_contra hne
    exact (not_lt_of_ge (hmin (Set.mem_insert_of_mem _ (subset_tsupport f hne))))
      (lt_trans hx htb)
  · intro hm
    refine Set.Subset.trans (b := Set.Iic c) (closure_minimal ?_ isClosed_Iic)
      (fun _ hx => lt_of_le_of_lt hx (hL hc').2)
    intro t ht
    by_contra h
    have hct : c < t := lt_of_not_ge h
    apply ht
    unfold primitive
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hm
    intro x hx
    by_contra hne
    exact hx (lt_of_le_of_lt (hmax (Set.mem_insert_of_mem _ (subset_tsupport f hne))) hct)

end InteriorTests

theorem trace_of_interior_tests (Ω : Opens (Cn n)) (φ : Cn n → ℝ)
    (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ (q+1))
    (h : OpenPartialHomeomorph (Cn n) (Flat n)) (e : Flat n → Fin n → Cn n)
    (k : Fin n) (hh : Adapted Ω h e k) (ha : 0 < a)
    {K : Set (FaceSpace n)} (hK : IsCompact K) (ht : K ×ˢ Set.Icc (-a) 0 ⊆ h.target)
    (hw : ∀ J : AntiIndex n (q+1), ∃ w : Option (Tang n) → Flat n → ℂ,
      (∀ i, MemLp (w i) 2 (volume.prod (slabMeasure a))) ∧
      ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
        InteriorIdentity a (pairing h e u J ψ) (jetPair ψ w) (k ∈ J.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : AntiIndex n (q+1)) (ψ : FaceSpace n → ℂ),
      ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
      let g := pairing h e u J ψ
      ∃ (d : ℝ → ℂ) (b : ℂ), Endpoint a g d b ∧
        ‖b‖ ≤ bound a g d ∧ bound a g d ≤ C * testNorm ψ ∧ (k ∈ J.val → b = 0) := by
  have hv := localCoeff_memLp hΩ hφ hh hK ht u
  apply trace_of_local_tests hK ha h e u k hv
  intro J
  obtain ⟨w,hm,hid⟩ := hw J
  refine ⟨w,hm,fun ψ hψ hs => ?_⟩
  have hc := show HasCompactSupport ψ from hK.of_isClosed_subset (isClosed_tsupport _) hs
  have hz : ∀ i, MemLp (zeroOrder (localCoeff h e u K J) i) 2
      (volume.prod (slabMeasure a)) := by
    rintro (_|i)
    · exact hv J
    · exact MemLp.zero
  apply (hid ψ hψ hs).extend ha
  · rw [pairing_eq h e u K J hs]
    exact (jetPair_bound hψ hc hz).1.integrable (by norm_num)
  · exact (jetPair_bound hψ hc hm).1.integrable (by norm_num)

section Frame
open FormCalculus Finset

def indexAt (J : AntiIndex n q) := J.val.orderEmbOfFin J.property

def omitIndex (J : AntiIndex n (q+1)) (i : Fin (q+1)) : AntiIndex n q :=
  ⟨J.val.erase (indexAt J i), by
    unfold indexAt; rw [card_erase_of_mem (orderEmbOfFin_mem _ J.property i), J.property, Nat.add_sub_cancel]⟩

theorem omitIndex_at (J : AntiIndex n (q+1)) (i : Fin (q+1)) :
    indexAt J ∘ i.succAbove = ⇑(indexAt (omitIndex J i)) := by
  apply orderEmbOfFin_unique _ _ ((indexAt J).strictMono.comp (Fin.strictMono_succAbove i))
  intro x
  exact mem_erase.mpr ⟨(indexAt J).injective.ne (Fin.succAbove_ne i x),
    orderEmbOfFin_mem _ _ _⟩

theorem frame_column (E : Fin n → Cn n) (J K : AntiIndex n q) :
    inFrame E (antiBasis n q J) K =
      (Matrix.of fun i j => E (indexAt J i) (indexAt K j)).det := by
  simp [inFrame, antiBasis, EuclideanSpace.basisFun_apply,
    indexAt]

theorem rankSign_at (K : AntiIndex n q) (i : Fin q) :
    rankSign (indexAt K i) K.val = (-1 : ℂ)^i.val := by
  have he : K.val.filter (· < indexAt K i) =
      (Iio i).map (indexAt K).toEmbedding := by
    have hu : univ.map (indexAt K).toEmbedding = K.val := map_orderEmbOfFin_univ _ _
    calc
      _ = (univ.map (indexAt K).toEmbedding).filter (· < indexAt K i) := by rw [hu]
      _ = _ := by
        rw [filter_map]
        congr 1
        ext x
        simp
  unfold rankSign
  rw [he, card_map, Fin.card_Iio]

theorem expand_apply (v : AntiFiber n q) (K : AntiIndex n q) :
    expand v ∅ K.val = v K := by
  simp [expand, antiCoord, K.property]

theorem wedge_apply (ξ : Cn n) (v : AntiFiber n q) (K : AntiIndex n (q+1)) :
    leftWedge (barCovector ξ) (expand v) ∅ K.val =
      ∑ i, ξ (indexAt K i) * (-1 : ℂ)^i.val * v (omitIndex K i) := by
  change wedgeLinear (barCovector ξ) (expand v) ∅ K.val = _
  simp only [barCovector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ j, ξ j * leftWedge (dzBar j) (expand v) ∅ K.val) = _
  rw [← Finset.sum_subset (subset_univ K.val) (by
    intro j _ hj
    simp [createBar, hj])]
  have he (F : Fin n → ℂ) : ∑ j ∈ K.val, F j = ∑ i, F (indexAt K i) := by
    have hu : univ.map (indexAt K).toEmbedding = K.val := map_orderEmbOfFin_univ _ _
    rw [← hu, sum_map]
    rfl
  rw [he]
  apply sum_congr rfl
  intro i _
  have hi : indexAt K i ∈ K.val := orderEmbOfFin_mem _ _ _
  rw [createBar, ite_eq_left hi, rankSign_at, card_empty, pow_zero, one_mul, smul_eq_mul, mul_assoc]
  rw [← expand_apply v (omitIndex K i)]
  rfl

theorem frame_row_expansion (E : Fin n → Cn n) (J K : AntiIndex n (q+1))
    (i : Fin (q+1)) :
    inFrame E (antiBasis n (q+1) J) K = (-1 : ℂ)^i.val *
      leftWedge (barCovector (E (indexAt J i)))
        (expand (inFrame E (antiBasis n q (omitIndex J i)))) ∅ K.val := by
  rw [frame_column, Matrix.det_succ_row _ i, wedge_apply, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [frame_column]
  have he : (Matrix.of fun a b => E (indexAt J a) (indexAt K b)).submatrix
      i.succAbove j.succAbove =
      Matrix.of fun a b => E (indexAt (omitIndex J i) a) (indexAt (omitIndex K j) b) := by
    ext a b
    exact congrArg₂ (fun x y => E x y) (congrFun (omitIndex_at J i) a)
      (congrFun (omitIndex_at K j) b)
  rw [he, Matrix.of_apply, pow_add]
  ring

open scoped ComplexConjugate

def raiseIndex (j : Fin n) (I : AntiIndex n q) (hj : j ∉ I.val) : AntiIndex n (q+1) :=
  ⟨insert j I.val, by rw [card_insert_of_notMem hj, I.property]⟩

def lowerIndex (j : Fin n) (K : AntiIndex n (q+1)) (hj : j ∈ K.val) : AntiIndex n q :=
  ⟨K.val.erase j, by rw [card_erase_of_mem hj, K.property, Nat.add_sub_cancel]⟩

theorem signedCoeff_eq (j : Fin n) (I : AntiIndex n q) (u : AntiFiber n (q+1)) :
    signedCoeff j I u = if hj : j ∉ I.val then
      rankSign j I.val * u (raiseIndex j I hj) else 0 := by
  by_cases hj : j ∈ I.val <;> simp [signedCoeff,hj,rankSign,raiseIndex]

theorem wedge_duality (j : Fin n) (v : AntiFiber n q) (u : AntiFiber n (q+1)) :
    ∑ K : AntiIndex n (q+1), conj (leftWedge (dzBar j) (expand v) ∅ K.val) * u K =
      ∑ I : AntiIndex n q, conj (v I) * signedCoeff j I u := by
  rw [← sum_subset (filter_subset (fun K : AntiIndex n (q+1) => j ∈ K.val) univ)
        (by intro K _ hK; simp only [mem_filter,mem_univ,true_and] at hK; simp [createBar,hK]),
      ← sum_subset (filter_subset (fun I : AntiIndex n q => j ∉ I.val) univ)
        (by intro I _ hI; simp only [mem_filter,mem_univ,true_and,not_not] at hI;
            simp [signedCoeff,hI])]
  refine sum_bij (fun K hK => lowerIndex j K (mem_filter.mp hK).2) ?_ ?_ ?_ ?_
  · intro K hK
    simp [lowerIndex]
  · intro K hK L hL he
    apply Subtype.ext
    have he' : K.val.erase j = L.val.erase j := congrArg Subtype.val he
    simpa only [insert_erase (mem_filter.mp hK).2, insert_erase (mem_filter.mp hL).2]
      using congrArg (insert j) he'
  · intro I hI
    have hi := (mem_filter.mp hI).2
    refine ⟨raiseIndex j I hi, by simp [raiseIndex], ?_⟩
    exact Subtype.ext (erase_insert hi)
  · intro K hK
    have hk := (mem_filter.mp hK).2
    let I := lowerIndex j K hk
    have hi : j ∉ I.val := notMem_erase _ _
    have he : raiseIndex j I hi = K := Subtype.ext (insert_erase hk)
    have hr : rankSign j I.val = rankSign j K.val := rankSign_erase _ _
    have hx : expand v ∅ (K.val.erase j) = v I := expand_apply v I
    change _ = conj (v I) * signedCoeff j I u
    rw [createBar, ite_eq_left hk, card_empty, pow_zero, one_mul, smul_eq_mul, hx,
      signedCoeff_eq, dite_eq_left hi, he, hr]
    simp only [rankSign, map_mul, map_pow, map_neg, map_one]
    ring

theorem symbol_duality (ξ : Cn n) (v : AntiFiber n q) (u : AntiFiber n (q+1)) :
    ∑ K : AntiIndex n (q+1), conj (leftWedge (barCovector ξ) (expand v) ∅ K.val) * u K =
      ∑ I : AntiIndex n q, conj (v I) * ∑ j, conj (ξ j) * signedCoeff j I u := by
  change ∑ K : AntiIndex n (q+1), conj (wedgeLinear (barCovector ξ)
      (expand v) ∅ K.val) * u K = _
  simp only [barCovector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (AntiIndex n q)))]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_assoc, ← mul_sum]
  rw [show ∑ K : AntiIndex n (q+1), conj (wedgeLinear (dzBar j) (expand v) ∅ K.val) * u K =
    _ from wedge_duality j v u, mul_sum]
  apply sum_congr rfl
  intro I _
  ring

def create (ξ : Cn n) (v : AntiFiber n q) : AntiFiber n (q+1) :=
  WithLp.toLp 2 fun K => leftWedge (barCovector ξ) (expand v) ∅ K.val

def contract (ξ : Cn n) (u : AntiFiber n (q+1)) : AntiFiber n q :=
  WithLp.toLp 2 fun I => ∑ j, conj (ξ j) * signedCoeff j I u

def dot (v u : AntiFiber n q) : ℂ := ∑ I, conj (v I) * u I

theorem dot_create (ξ : Cn n) (v : AntiFiber n q) (u : AntiFiber n (q+1)) :
    dot (create ξ v) u = dot v (contract ξ u) :=
  symbol_duality ξ v u

theorem dot_contract (ξ : Cn n) (v : AntiFiber n (q+1)) (u : AntiFiber n q) :
    dot (contract ξ v) u = dot v (create ξ u) := by
  have he (r : ℕ) (x y : AntiFiber n r) : conj (dot x y) = dot y x := by
    simp only [dot, map_sum, map_mul, starRingEnd_self_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [← he, ← dot_create, he]

theorem dualInterior_apply (ξ : Cn n) (w : Forms n) (v : AntiFiber n (q+1))
    (hw : ∀ K : AntiIndex n (q+1), w ∅ K.val = v K) (I : AntiIndex n q) :
    dualInterior ξ w ∅ I.val = contract ξ v I := by
  simp only [dualInterior, contract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_toLp]
  apply sum_congr rfl
  intro j _
  rw [destroyBar, signedCoeff_eq]
  by_cases hj : j ∈ I.val
  · simp [hj]
  · rw [ite_eq_right hj, dite_eq_left hj, card_empty, pow_zero, one_mul, smul_eq_mul]
    exact congrArg (fun z => conj (ξ j) * (rankSign j I.val * z)) (hw (raiseIndex j I hj))

theorem leftWedge_apply (ξ : Cn n) (w : Forms n) (v : AntiFiber n q)
    (hw : ∀ I : AntiIndex n q, w ∅ I.val = v I) (K : AntiIndex n (q+1)) :
    leftWedge (barCovector ξ) w ∅ K.val = create ξ v K := by
  change wedgeLinear (barCovector ξ) w ∅ K.val =
    wedgeLinear (barCovector ξ) (expand v) ∅ K.val
  simp only [barCovector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro j _
  change ξ j * leftWedge (dzBar j) w ∅ K.val = ξ j * leftWedge (dzBar j) (expand v) ∅ K.val
  rw [createBar, createBar]
  by_cases hj : j ∈ K.val
  · have he : w ∅ (K.val.erase j) = expand v ∅ (K.val.erase j) :=
      (hw (lowerIndex j K hj)).trans (expand_apply _ _).symm
    rw [he]
  · simp [hj]

theorem fiber_anticommutator (ξ : Cn n) (u : AntiFiber n (q+1)) :
    contract ξ (create ξ u) + create ξ (contract ξ u) = (∑ j, conj (ξ j) * ξ j) • u := by
  ext K
  have he := congrFun (congrFun (FormCalculus.anticommutator ξ (expand u)) ∅) K.val
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, expand_apply] at he
  rw [dualInterior_apply ξ _ (create ξ u) (fun _ => rfl),
    leftWedge_apply ξ _ (contract ξ u) (dualInterior_apply ξ _ u (expand_apply u))] at he
  exact he

theorem length_sq_pos {ξ : Cn n} (hξ : ξ ≠ 0) :
    0 < ∑ j, ‖ξ j‖ ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j, ξ j ≠ 0 := by
    by_contra! h
    exact hξ (funext h)
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ j, by positivity⟩

theorem dot_smul (c : ℂ) (v u : AntiFiber n q) :
    dot (c • v) u = conj c * dot v u := by
  simp [dot, mul_sum, mul_assoc]

theorem dot_add (v w u : AntiFiber n q) :
    dot (v+w) u = dot v u + dot w u := by
  simp [dot, add_mul, sum_add_distrib]

def normalizedLower (ξ : Cn n) (v : AntiFiber n (q+1)) :=
  (((∑ j, ‖ξ j‖ ^ 2) : ℝ) : ℂ)⁻¹ • contract ξ v

def normalizedUpper (ξ : Cn n) (v : AntiFiber n (q+1)) :=
  (((∑ j, ‖ξ j‖ ^ 2) : ℝ) : ℂ)⁻¹ • create ξ v

theorem dot_decomposition {ξ : Cn n} (hξ : ξ ≠ 0) (v u : AntiFiber n (q+1)) :
    dot (normalizedLower ξ v) (contract ξ u) + dot (normalizedUpper ξ v) (create ξ u)
      = dot v u := by
  have hn : ((∑ j, ‖ξ j‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (length_sq_pos hξ).ne'
  unfold normalizedLower normalizedUpper
  rw [dot_smul, dot_smul, ← mul_add, ← dot_create, ← dot_contract ξ (create ξ v) u,
    add_comm (dot (create ξ (contract ξ v)) u), ← dot_add, fiber_anticommutator, dot_smul]
  have he : (∑ j, conj (ξ j) * ξ j) = ((∑ j, ‖ξ j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

def normalLower (ξ : Cn n) (E : Fin n → Cn n) (J : AntiIndex n (q+1)) (i : Fin (q+1)) :=
  ((-1 : ℂ)^i.val * (↑(euclideanLength ξ) : ℂ)⁻¹) •
    inFrame E (antiBasis n q (omitIndex J i))

theorem normal_coefficient {ξ : Cn n} {E : Fin n → Cn n} (J : AntiIndex n (q+1))
    (i : Fin (q+1)) (he : E (indexAt J i) = (euclideanLength ξ)⁻¹ • ξ)
    (u : AntiFiber n (q+1)) :
    dot (normalLower ξ E J i) (contract ξ u) = coeff E u J := by
  unfold normalLower
  rw [dot_smul, ← dot_create]
  unfold coeff dot
  rw [mul_sum]
  apply sum_congr rfl
  intro K _
  rw [frame_row_expansion E J K i, he, wedge_apply]
  unfold create
  rw [WithLp.ofLp_toLp, wedge_apply]
  simp only [map_mul, map_sum, Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv,
    mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  ring

end Frame

section SmoothFrame
open scoped ComplexConjugate
variable {h : OpenPartialHomeomorph (Cn n) (Flat n)}
    {e : Flat n → Fin n → Cn n} {k : Fin n}

def normal (h : OpenPartialHomeomorph (Cn n) (Flat n)) :=
  conormal (fun z => (h z).2)

theorem normal_smooth (hh : Adapted Ω h e k) (j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => normal h z j) h.source := by
  let t := fun z => ((h z).2 : ℂ)
  have ht : ContDiffOn ℝ ∞ t h.source :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hh.1.snd
  have hl (v : Cn n) : ContDiffOn ℝ ∞ (fun z => lineDeriv ℝ t z v) h.source := by
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ t) h.source :=
      ht.fderiv_of_isOpen h.open_source (by simp)
    refine (hd.clm_apply (contDiffOn_const (c := v))).congr ?_
    intro z hz
    exact ((ht.differentiableOn (by simp)).differentiableAt
      (h.open_source.mem_nhds hz)).lineDeriv_eq_fderiv
  exact ((hl (Pi.single j 1)).add
    ((contDiffOn_const (c := Complex.I)).mul (hl (Pi.single j Complex.I)))).div_const _

theorem normal_ne_zero (hh : Adapted Ω h e k) {z} (hz : z ∈ h.source) :
    normal h z ≠ 0 := by
  have hn := (hh.2.2.2.2 _ (h.map_source hz)).1
  rwa [h.left_inv hz] at hn

theorem column_smooth (hh : Adapted Ω h e k) (J I : AntiIndex n q) :
    ContDiffOn ℝ ∞ (fun z => inFrame (e (h z)) (antiBasis n q J) I) h.source := by
  have he := hh.2.2.2.1.comp hh.1 (fun _ hz => h.map_source hz)
  simp_rw [frame_column, Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro i _
  simp only [Matrix.of_apply]
  exact contDiffOn_pi.mp (contDiffOn_pi.mp he _) _

theorem length_sq_smooth (hh : Adapted Ω h e k) :
    ContDiffOn ℝ ∞ (fun z => ∑ j, ‖normal h z j‖ ^ 2) h.source := by
  apply ContDiffOn.sum
  intro j _
  exact (normal_smooth hh j).norm_sq ℂ

theorem contract_smooth (hh : Adapted Ω h e k) (J : AntiIndex n (q+1))
    (I : AntiIndex n q) :
    ContDiffOn ℝ ∞ (fun z => contract (normal h z)
      (inFrame (e (h z)) (antiBasis n (q+1) J)) I) h.source := by
  simp only [contract, WithLp.ofLp_toLp]
  apply ContDiffOn.sum
  intro j _
  apply (Complex.conjCLE.contDiff.comp_contDiffOn (normal_smooth hh j)).mul
  simp_rw [signedCoeff_eq]
  by_cases hj : j ∉ I.val
  · simp only [dite_eq_left hj]
    exact contDiffOn_const.mul (column_smooth hh _ _)
  · simp only [dite_eq_right hj]
    exact contDiffOn_const

theorem create_smooth (hh : Adapted Ω h e k) (J : AntiIndex n (q+1))
    (I : AntiIndex n (q+1+1)) :
    ContDiffOn ℝ ∞ (fun z => create (normal h z)
      (inFrame (e (h z)) (antiBasis n (q+1) J)) I) h.source := by
  simp only [create, WithLp.ofLp_toLp, wedge_apply]
  apply ContDiffOn.sum
  intro j _
  exact ((normal_smooth hh _).mul contDiffOn_const).mul (column_smooth hh _ _)

/-- Coefficients of the two tests before the scalar test and density factors.
For a normal column the second test is identically zero. -/
theorem symbol_rows (hh : Adapted Ω h e k) (J : AntiIndex n (q+1)) :
    ∃ (p : Cn n → AntiFiber n q) (r : Cn n → AntiFiber n (q+1+1)),
      (∀ I, ContDiffOn ℝ ∞ (fun z => p z I) h.source) ∧
      (∀ I, ContDiffOn ℝ ∞ (fun z => r z I) h.source) ∧
      (k ∈ J.val → r = 0) ∧
      ∀ z ∈ h.source, ∀ u : AntiFiber n (q+1),
        dot (p z) (contract (normal h z) u) + dot (r z) (create (normal h z) u) =
          coeff (e (h z)) u J := by
  have hpos (z) (hz : z ∈ h.source) := length_sq_pos (normal_ne_zero hh hz)
  by_cases hj : k ∈ J.val
  · obtain ⟨i,hi⟩ : k ∈ Set.range (indexAt J) := by
      simpa [indexAt] using hj
    refine ⟨fun z => normalLower (normal h z) (e (h z)) J i, 0, ?_,
      fun _ => contDiffOn_const, fun _ => rfl, ?_⟩
    · intro I
      have hl : ContDiffOn ℝ ∞ (fun z => euclideanLength (normal h z)) h.source :=
        (length_sq_smooth hh).sqrt fun z hz => (hpos z hz).ne'
      have hli := (Complex.ofRealCLM.contDiff.comp_contDiffOn hl).inv
        (fun z hz => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos z hz)).ne')
      exact (contDiffOn_const.mul hli).mul (column_smooth hh (omitIndex J i) I)
    · intro z hz u
      have he := (hh.2.2.2.2 _ (h.map_source hz)).2.1
      rw [h.left_inv hz, ← hi] at he
      rw [normal_coefficient (ξ := normal h z) J i he u]
      simp [dot]
  · let v := fun z => inFrame (e (h z)) (antiBasis n (q+1) J)
    have hl := (Complex.ofRealCLM.contDiff.comp_contDiffOn (length_sq_smooth hh)).inv
      (fun z hz => Complex.ofReal_ne_zero.mpr (hpos z hz).ne')
    refine ⟨fun z => normalizedLower (normal h z) (v z),
      fun z => normalizedUpper (normal h z) (v z), ?_, ?_, fun hn => (hj hn).elim, ?_⟩
    · exact fun I => hl.mul (contract_smooth hh J I)
    · exact fun I => hl.mul (create_smooth hh J I)
    · exact fun z hz u => dot_decomposition (normal_ne_zero hh hz) (v z) u

end SmoothFrame

section UpperTest
open FourVolumes.AN05.Maximal FormCalculus
open scoped ComplexConjugate

def dBarScalar (t : Cn n → ℂ) (z : Cn n) : Cn n := fun j => partialZBar j t z

theorem create_sum (ξ : Cn n) (u : AntiFiber n q) (K : AntiIndex n (q+1)) :
    create ξ u K = ∑ j, ξ j * leftWedge (dzBar j) (expand u) ∅ K.val := by
  change wedgeLinear (barCovector ξ) (expand u) ∅ K.val = _
  simp only [barCovector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem testBar_apply (j : Fin n) (t : SmoothTest Ω ℂ) (z : Cn n) :
    testZBar j t z = dBarScalar t z j := by
  change (2 : ℂ)⁻¹ * (testX j t z + Complex.I * testY j t z) = _
  unfold testX testY dBarScalar partialZBar partialX partialY
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), TestFunction.lineDerivCLM_apply_of_le (by simp)]
  ring

theorem distBar_apply (j : Fin n) (T : ScalarDistribution Ω ℂ) (t : SmoothTest Ω ℂ) :
    distZBar j T t = -T (testZBar j t) := by
  simp [distZBar, distX, distY, distDeriv, testZBar, testX, testY]
  ring

theorem upper_test_term (hc : ContinuousOn φ Ω)
    (u : WeightedL2 Ω φ q) (K : AntiIndex n (q+1)) (j : Fin n) (t : SmoothTest Ω ℂ) :
    let F := fun z => dBarScalar t z j * leftWedge (dzBar j) (expand (u z)) ∅ K.val
    IntegrableOn F Ω volume ∧
    leftWedge (dzBar j) (fun I L => distZBar j (embed hc u I L)) ∅ K.val t =
      -(∫ z in Ω, F z) := by
  dsimp only
  simp only [createBar]
  by_cases hj : j ∈ K.val
  · simp only [ite_eq_left hj, smul_apply, smul_eq_mul,
      distBar_apply, evalEmbed, ← testBar_apply, expand, lebesgueVolume]
    let L := K.val.erase j
    have hi : Integrable (fun z => testZBar j t z * antiCoord q ∅ L (u z)) volume :=
      (testZBar j t).integrable_bilin (ContinuousLinearMap.mul ℂ ℂ)
        (localV hc ((antiCoord q ∅ L).comp_memLp u))
    simp_rw [mul_left_comm (testZBar j t _) ((-1 : ℂ)^_ * _)]
    constructor
    · exact hi.integrableOn.const_mul _
    · rw [integral_const_mul, mul_neg]
  · simp [hj]

theorem upper_test (hc : ContinuousOn φ Ω)
    (u : WeightedL2 Ω φ q) (hs : u ∈ (maximalDelBar Ω φ q).domain)
    (K : AntiIndex n (q+1)) (t : SmoothTest Ω ℂ) :
    (∫ z in Ω, t z * maximalDelBar Ω φ q ⟨u,hs⟩ z K) +
      (∫ z in Ω, create (dBarScalar t z) (u z) K) = 0 := by
  let S := maximalDelBar Ω φ q
  have hm := S.mem_graph ⟨u,hs⟩
  rw [show S.graph = maximalGraph Ω φ q from (maximalProperties Ω φ hc q).1,
    graphIff hc] at hm
  have he := congrArg (fun T : DistributionForm Ω => T ∅ K.val t) hm
  simp only [evalEmbed, distDelBar, formDerivative, Finset.sum_apply,
    _root_.sum_apply, lebesgueVolume] at he
  simp_rw [(upper_test_term hc u K _ t).2] at he
  have hv (v : AntiFiber n (q+1)) : antiCoord (q+1) ∅ K.val v = v K :=
    expand_apply v K
  simp only [hv, Finset.sum_neg_distrib] at he
  simp_rw [create_sum]
  rw [integral_finsetSum _ (fun j _ => (upper_test_term hc u K j t).1)]
  exact eq_neg_iff_add_eq_zero.mp he

end UpperTest

section LowerTest
open FourVolumes.AN05.Maximal FormCalculus
open scoped ComplexConjugate

def smoothDist (Ω : Opens (Cn n)) (p : Cn n → ℂ) (hp : ContinuousOn p Ω) :=
  regularDistribution Ω p (hp.locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet)

theorem smoothDist_apply {p : Cn n → ℂ} (hp : ContinuousOn p Ω) (t : SmoothTest Ω ℂ) :
    smoothDist Ω p hp t = ∫ z, t z * p z := by
  exact TestFunction.integralAgainstBilinCLM_eq_integral
    (hp.locallyIntegrableOn Ω.isOpen.measurableSet (μ := volume))

theorem test_product_integrable {p : Cn n → ℂ} (hp : ContinuousOn p Ω)
    (t : SmoothTest Ω ℂ) : Integrable (fun z => t z * p z) volume :=
  t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ)
    (hp.locallyIntegrableOn Ω.isOpen.measurableSet)

theorem smoothDist_deriv {p : Cn n → ℂ} (hp : ContDiffOn ℝ 1 p Ω) (v : Cn n)
    (hd : ContinuousOn (fun z => fderiv ℝ p z v) Ω) :
    distDeriv v (smoothDist Ω p hp.continuousOn) =
      smoothDist Ω (fun z => fderiv ℝ p z v) hd := by
  ext t
  have he (x : Cn n) : (TestFunction.lineDerivCLM ℂ v t : SmoothTest Ω ℂ) x =
      fderiv ℝ t x v := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (t.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hi : Integrable (fun z => fderiv ℝ t z v * p z) volume := by
    simpa only [he] using test_product_integrable hp.continuousOn (TestFunction.lineDerivCLM ℂ v t)
  simp only [distDeriv, neg_apply, ContinuousLinearMap.comp_apply, smoothDist_apply, he]
  let : (volume : Measure (Cn n)).IsAddHaarMeasure := cnHaar n
  exact (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi (test_product_integrable hd t)
    (test_product_integrable hp.continuousOn t) (fun x _ => t.contDiff.differentiable (by simp) x)
    (fun x hx => (hp.differentiableOn (by simp)).differentiableAt
      (Ω.isOpen.mem_nhds (t.tsupport_subset hx)))).symm

theorem smoothDist_bar {p : Cn n → ℂ} (hp : ContDiffOn ℝ 1 p Ω) (j : Fin n)
    (hd : ContinuousOn (partialZBar j p) Ω) :
    distZBar j (smoothDist Ω p hp.continuousOn) = smoothDist Ω (partialZBar j p) hd := by
  have hc (v : Cn n) : ContinuousOn (fun z => fderiv ℝ p z v) Ω :=
    (hp.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  ext t
  simp only [distZBar, distX, distY, smoothDist_deriv hp _ (hc _),
    smul_apply, add_apply, smul_eq_mul, smoothDist_apply]
  rw [← integral_const_mul, ← integral_add (test_product_integrable (hc _) t)
      ((test_product_integrable (hc _) t).const_mul _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ (Ω : Set (Cn n))
  · have hd' := (hp.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds hx)
    simp only [partialZBar, partialX, partialY, hd'.lineDeriv_eq_fderiv]
    ring
  · have hz : t x = 0 := not_ne_iff.mp fun hn => hx (t.tsupport_subset (subset_tsupport t hn))
    simp [hz]


theorem expand_create (ξ : Cn n) (v : AntiFiber n q) (I J : Finset (Fin n)) :
    antiCoord (q+1) I J (create ξ v) =
      ∑ j, ξ j * leftWedge (dzBar j) (expand v) I J := by
  by_cases h : I = ∅ ∧ J.card = q+1
  · obtain ⟨rfl,hJ⟩ := h
    exact (expand_apply (create ξ v) ⟨J,hJ⟩).trans (create_sum ξ v ⟨J,hJ⟩)
  · rw [antiCoord, dite_eq_right h, zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [createBar]
    split
    · next hj =>
      have he : ¬ (I = ∅ ∧ (J.erase j).card = q) := by
        rw [Finset.card_erase_of_mem hj]
        have := Finset.card_pos.mpr ⟨j,hj⟩
        exact fun ⟨hi,hj'⟩ => h ⟨hi,by omega⟩
      simp [expand, antiCoord, he]
    · exact mul_zero _

theorem regular_tensor {p : Cn n → ℂ} (hp : ContinuousOn p Ω) (v : AntiFiber n q)
    (u : WeightedL2 Ω φ q) (hu : ∀ᵐ z ∂weightedMeasure Ω φ, u z = p z • v) :
    RepresentsAnti Ω u (fun I J => antiCoord q I J v • smoothDist Ω p hp) := by
  intro I J
  let c := antiCoord q I J v
  have hc : ContinuousOn (fun z => c * p z) Ω := continuousOn_const.mul hp
  refine ⟨_, hc.locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet, ?_, ?_⟩
  · filter_upwards [hu] with z hz
    simp [hz,c,mul_comm]
  · ext t
    change c * smoothDist Ω p hp t = smoothDist Ω (fun z => c * p z) hc t
    rw [smoothDist_apply, smoothDist_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _)

theorem regular_create {p : Cn n → ℂ} (hp : ContDiffOn ℝ 1 p Ω)
    (hd : ∀ j, ContinuousOn (partialZBar j p) Ω) (v : AntiFiber n q)
    (w : WeightedL2 Ω φ (q+1))
    (hw : ∀ᵐ z ∂weightedMeasure Ω φ, w z = create (dBarScalar p z) v) :
    RepresentsAnti Ω w (distDelBar
      (fun I J => antiCoord q I J v • smoothDist Ω p hp.continuousOn)) := by
  intro I J
  let c := fun j => leftWedge (dzBar j) (expand v) I J
  let F := fun z => ∑ j, partialZBar j p z * c j
  have hc : ContinuousOn F Ω := continuousOn_finsetSum _ fun j _ => (hd j).mul continuousOn_const
  refine ⟨F, hc.locallyIntegrableOn (μ := volume) Ω.isOpen.measurableSet, ?_, ?_⟩
  · filter_upwards [hw] with z hz
    rw [hz, expand_create]
    rfl
  · ext t
    change distDelBar _ I J t = smoothDist Ω F hc t
    rw [smoothDist_apply]
    simp only [distDelBar, formDerivative, Finset.sum_apply, _root_.sum_apply, F, Finset.mul_sum]
    rw [integral_finsetSum (f := fun j z => t z * (partialZBar j p z * c j)) _ (fun j _ => test_product_integrable ((hd j).mul continuousOn_const) t)]
    apply Finset.sum_congr rfl
    intro j _
    have he (b : ℂ) (T : ScalarDistribution Ω ℂ) : distZBar j (b • T) = b • distZBar j T := by
      ext s
      simp only [distBar_apply, smul_apply, smul_eq_mul, mul_neg]
    unfold c
    rw [createBar, createBar]
    split
    · rw [he, smoothDist_bar hp j (hd j)]
      simp only [smul_apply, smul_eq_mul, smoothDist_apply, expand, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring
    · simp

theorem weighted_memLp_extension {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    {f F : Cn n → E} (hc : ContinuousOn F (closure (Ω : Set (Cn n))))
    (he : Set.EqOn f F Ω) : MemLp f 2 (weightedMeasure Ω φ) := by
  have hk := hΩ.2.1.isCompact_closure
  have hi : IntegrableOn (fun z => Real.exp (-φ z)) Ω volume :=
    (hφ.1.neg.rexp.integrableOn_compact hk).mono_set subset_closure
  let : IsFiniteMeasure (weightedMeasure Ω φ) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hi.1
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr hi)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable f (weightedMeasure Ω φ) :=
    (((hc.mono subset_closure).congr he).aestronglyMeasurable
      (μ := volume) Ω.isOpen.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  apply MemLp.of_bound hm C
  apply (aeW (hφ.1.mono subset_closure)).mpr
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  rw [he hz]
  exact hC z (subset_closure hz)

theorem dot_inner (v u : AntiFiber n q) : inner ℂ v u = dot v u := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, dot]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem lp_dot {μ : Measure (Cn n)} {F : Cn n → AntiFiber n q}
    (u v : Lp (AntiFiber n q) 2 μ) (hv : ∀ᵐ z ∂μ, v z = F z) :
    inner ℂ v u = ∫ z, dot (F z) (u z) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  rw [hz, dot_inner]

theorem weighted_dot (hφ : ContinuousOn φ Ω) (f : Cn n → ℂ) :
    (∫ z, f z ∂weightedMeasure Ω φ) =
      ∫ z in Ω, Real.exp (-φ z) • f z := by
  have hd := integral_withDensity_eq_integral_toReal_smul₀ (meas hφ)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
  simpa only [weightedMeasure, lebesgueVolume, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hd

theorem lower_test (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (v : AntiFiber n q) {p : Cn n → ℂ} (hp : ContDiffOn ℝ 1 p Ω)
    (hc : ContinuousOn p (closure (Ω : Set (Cn n))))
    {D : Cn n → Cn n} (hd : ContinuousOn D (closure (Ω : Set (Cn n))))
    (he : Set.EqOn (dBarScalar p) D Ω) :
    (∫ z in Ω, Real.exp (-φ z) • dot v (contract (dBarScalar p z) (u z))) =
      ∫ z in Ω, Real.exp (-φ z) •
        (conj (p z) * dot v (hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩ z)) := by
  have hf : MemLp (fun z => p z • v) 2 (weightedMeasure Ω φ) :=
    weighted_memLp_extension hΩ hφ (hc.smul continuousOn_const) (fun _ _ => rfl)
  have hcreate : Continuous (fun ξ : Cn n => create ξ v) := by
    unfold create
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro K
    simp only [wedge_apply]
    fun_prop
  have hg : MemLp (fun z => create (dBarScalar p z) v) 2 (weightedMeasure Ω φ) :=
    weighted_memLp_extension hΩ hφ (hcreate.comp_continuousOn hd)
      (fun z hz => congrArg (fun ξ => create ξ v) (he hz))
  have hφ' : ContinuousOn φ Ω := hφ.1.mono subset_closure
  have hw : (hf.toLp _, hg.toLp _) ∈ (maximalDelBar Ω φ q).graph := by
    rw [(maximalProperties Ω φ hφ' q).1]
    refine ⟨_, regular_tensor hp.continuousOn v _ hf.coeFn_toLp,
      regular_create hp ?_ v _ hg.coeFn_toLp⟩
    intro j
    exact ((continuousOn_pi.mp hd j).mono subset_closure).congr fun z hz => congrFun (he hz) j
  obtain ⟨y,hy,hy'⟩ := (LinearPMap.mem_graph_iff _).mp hw
  have ht := LinearPMap.adjoint_isFormalAdjoint (T := maximalDelBar Ω φ q)
    (maximalProperties Ω φ hφ' q).2.1
  have hinner : weightedInner u (maximalDelBar Ω φ q y) =
      weightedInner (hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩) y.val :=
    LinearPMap.IsFormalAdjoint.symm ht y ⟨u,hu⟩
  change y.val = hf.toLp _ at hy
  change maximalDelBar Ω φ q y = hg.toLp _ at hy'
  rw [hy', hy, weightedInner, weightedInner, lp_dot _ _ hg.coeFn_toLp, lp_dot _ _ hf.coeFn_toLp,
    weighted_dot hφ', weighted_dot hφ'] at hinner
  simp only [dot_create, dot_smul] at hinner
  exact hinner

end LowerTest

section Weight
open scoped ComplexConjugate

theorem weight_extension (hφ : UpToClosure 2 Ω φ) :
    ∃ D : Cn n → Cn n, ContinuousOn D (closure (Ω : Set (Cn n))) ∧
      Set.EqOn (dBarScalar (fun x => (φ x : ℂ))) D Ω := by
  obtain ⟨A,hA,he⟩ := hφ.2.2 1 (by norm_num)
  let L := fun (v : Cn n) (x : Cn n) => (A x (fun _ => v) : ℂ)
  have hc (v) : ContinuousOn (L v) (closure (Ω : Set (Cn n))) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hA.eval (continuousOn_const (c := fun _ : Fin 1 => v)))
  let D : Cn n → Cn n := fun z j =>
    (L (Pi.single j 1) z + Complex.I * L (Pi.single j Complex.I) z) / 2
  refine ⟨D,continuousOn_pi.mpr fun j => ((hc _).add (continuousOn_const.mul (hc _))).div_const _,?_⟩
  intro x hx
  have hd := (hφ.2.1.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hl (v : Cn n) : lineDeriv ℝ (fun z => (φ z : ℂ)) x v = L v x := by
    have ht := Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
    change lineDeriv ℝ (Complex.ofRealCLM ∘ φ) x v = _
    rw [ht.differentiableAt.lineDeriv_eq_fderiv, ht.fderiv]
    unfold L
    rw [he hx, iteratedFDeriv_one_apply]
    rfl
  funext j
  simp only [D, dBarScalar, partialZBar, partialX, partialY, hl]


theorem dBar_mul {f g : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    dBarScalar (fun x => f x * g x) z j =
      f z * dBarScalar g z j + dBarScalar f z j * g z := by
  have hd := hf.hasFDerivAt.mul hg.hasFDerivAt
  change dBarScalar (f * g) z j = _
  simp only [dBarScalar, partialZBar, partialX, partialY, hd.differentiableAt.lineDeriv_eq_fderiv,
    hd.fderiv, hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem dBar_exp {f : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z) (j : Fin n) :
    dBarScalar (fun x => Complex.exp (f x)) z j = Complex.exp (f z) * dBarScalar f z j := by
  have hd := hf.hasFDerivAt.cexp
  simp only [dBarScalar, partialZBar, partialX, partialY, hd.differentiableAt.lineDeriv_eq_fderiv,
    hd.fderiv, hf.lineDeriv_eq_fderiv, smul_apply, smul_eq_mul]
  ring

theorem dBar_continuous {p : Cn n → ℂ} (hp : ContDiff ℝ ∞ p) :
    Continuous (dBarScalar p) := by
  have hl (v : Cn n) : Continuous (fun z => lineDeriv ℝ p z v) := by
    have he (z) := (hp.differentiable (by simp) z).lineDeriv_eq_fderiv (v := v)
    simp_rw [he]
    exact (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  apply continuous_pi
  intro j
  exact ((hl (Pi.single j 1)).add
    ((continuous_const (y := Complex.I)).mul (hl (Pi.single j Complex.I)))).div_const _

def weightedTest (φ : Cn n → ℝ) (p : Cn n → ℂ) (z : Cn n) :=
  Complex.exp (φ z) * p z

def adjustedDerivative (D : Cn n → Cn n) (p : Cn n → ℂ) (z : Cn n) : Cn n :=
  fun j => dBarScalar p z j + D z j * p z

theorem weightedTest_deriv {p : Cn n → ℂ} (hp : ContDiff ℝ ∞ p)
    (hφ : UpToClosure 2 Ω φ) {D : Cn n → Cn n}
    (he : Set.EqOn (dBarScalar (fun x => (φ x : ℂ))) D Ω) {z : Cn n} (hz : z ∈ Ω) :
    dBarScalar (weightedTest φ p) z =
      (Real.exp (φ z) : ℂ) • adjustedDerivative D p z := by
  have h : DifferentiableAt ℝ (fun x => (φ x : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      ((hφ.2.1.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hz))
  funext j
  unfold weightedTest
  rw [dBar_mul h.cexp (hp.differentiable (by simp) z), dBar_exp h, he hz]
  simp only [adjustedDerivative, Pi.smul_apply, smul_eq_mul, Complex.ofReal_exp]
  ring

theorem contract_scale (c : ℝ) (ξ : Cn n) (u : AntiFiber n (q+1)) :
    contract ((c : ℂ) • ξ) u = (c : ℂ) • contract ξ u := by
  ext I
  simp [contract, Finset.mul_sum, mul_assoc]

theorem dot_scale_right (c : ℂ) (v u : AntiFiber n q) :
    dot v (c • u) = c * dot v u := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dot_basis (I : AntiIndex n q) (u : AntiFiber n q) :
    dot (antiBasis n q I) u = u I := by
  rw [← dot_inner]
  simp [antiBasis, EuclideanSpace.inner_single_left]

theorem lower_unweighted (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    {D : Cn n → Cn n} (hd : ContinuousOn D (closure (Ω : Set (Cn n))))
    (he : Set.EqOn (dBarScalar (fun x => (φ x : ℂ))) D Ω)
    (I : AntiIndex n q) {p : Cn n → ℂ} (hp : ContDiff ℝ ∞ p) :
    (∫ z in Ω, contract (adjustedDerivative D p z) (u z) I) =
      ∫ z in Ω, conj (p z) * hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩ z I := by
  have hc : ContDiffOn ℝ 1 (weightedTest φ p) Ω := by
    have hh : ContDiffOn ℝ 1 (fun z => (φ z : ℂ)) Ω :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ.2.1.of_le (by norm_num))
    exact hh.cexp.mul (hp.of_le (by simp)).contDiffOn
  have ht : ContinuousOn (weightedTest φ p) (closure (Ω : Set (Cn n))) :=
    (Complex.continuous_ofReal.comp_continuousOn hφ.1).cexp.mul hp.continuous.continuousOn
  have ha : ContinuousOn (adjustedDerivative D p) (closure (Ω : Set (Cn n))) :=
    continuousOn_pi.mpr fun j => (continuous_pi_iff.mp (dBar_continuous hp) j).continuousOn.add
      ((continuousOn_pi.mp hd j).mul hp.continuous.continuousOn)
  have he' := lower_test hΩ hφ u hu (antiBasis n q I) hc ht
    ((Complex.continuous_ofReal.comp_continuousOn hφ.1.rexp).smul ha)
    (fun _ hz => weightedTest_deriv hp hφ he hz)
  have cancel (z : Cn n) (x : ℂ) : Real.exp (-φ z) • ((Real.exp (φ z) : ℂ) * x) = x := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  refine Eq.trans ?_ (he'.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [weightedTest_deriv hp hφ he hz, contract_scale, dot_scale_right, dot_basis, cancel]
  · apply integral_congr_ae
    filter_upwards with z
    rw [weightedTest, map_mul, ← Complex.ofReal_exp, Complex.conj_ofReal, mul_assoc,
      dot_basis, cancel]

end Weight

section ScalarEquations
open scoped ComplexConjugate
open FormCalculus

def direction (s : ℂ) (j : Fin n) (f : Cn n → ℂ) (z : Cn n) :=
  (partialX j f z + s * partialY j f z) / 2

def integrand (s : ℂ) (F : Fin n → Cn n → ℂ) (b t : Cn n → ℂ) (z : Cn n) :=
  (∑ j, direction s j t z * F j z) + t z * b z

def WeakEquation (Ω : Opens (Cn n)) (interior : Prop)
    (s : ℂ) (F : Fin n → Cn n → ℂ) (b : Cn n → ℂ) : Prop :=
  (∀ j, MemLp (F j) 2 (volume.restrict (Ω : Set (Cn n)))) ∧
    MemLp b 2 (volume.restrict (Ω : Set (Cn n))) ∧
    ∀ t : Cn n → ℂ, ContDiff ℝ ∞ t → HasCompactSupport t →
      (interior → tsupport t ⊆ Ω) → (∫ z in Ω, integrand s F b t z) = 0

def upperFlux (u : Cn n → AntiFiber n q) (K : AntiIndex n (q+1)) (j : Fin n) (z : Cn n) :=
  leftWedge (dzBar j) (expand (u z)) ∅ K.val

def lowerFlux (u : Cn n → AntiFiber n (q+1)) (I : AntiIndex n q) (j : Fin n) (z : Cn n) :=
  signedCoeff j I (u z)

def lowerSource (u : Cn n → AntiFiber n (q+1)) (v : Cn n → AntiFiber n q)
    (D : Cn n → Cn n) (I : AntiIndex n q) (z : Cn n) :=
  contract (D z) (u z) I - v z I

theorem dir_continuous (s : ℂ) (j : Fin n) {t : Cn n → ℂ} (ht : ContDiff ℝ ∞ t) :
    Continuous (direction s j t) := by
  have hl (v : Cn n) : Continuous (fun z => lineDeriv ℝ t z v) := by
    have he (z) := (ht.differentiable (by simp) z).lineDeriv_eq_fderiv (v := v)
    simp_rw [he]
    exact (ht.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((hl (Pi.single j 1)).add
    ((continuous_const (y := s)).mul (hl (Pi.single j Complex.I)))).div_const _

theorem dir_conjugate (j : Fin n) {t : Cn n → ℂ} (ht : ContDiff ℝ ∞ t) (z : Cn n) :
    conj (dBarScalar (fun x => conj (t x)) z j) = direction (-Complex.I) j t z := by
  have he (v : Cn n) : lineDeriv ℝ (fun x => conj (t x)) z v = conj (lineDeriv ℝ t z v) := by
    have hd := (ht.differentiable (by simp) z)
    have hh := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hd.hasFDerivAt
    change lineDeriv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ t) z v = _
    rw [hh.differentiableAt.lineDeriv_eq_fderiv, hh.fderiv, hd.lineDeriv_eq_fderiv]
    rfl
  simp [dBarScalar, direction, partialZBar, partialX, partialY, he, map_ofNat]

theorem lp_continuous_mul {f g : Cn n → ℂ} (hΩ : SmoothBoundedDomain (Ω : Set (Cn n)))
    (hf : ContinuousOn f (closure (Ω : Set (Cn n))))
    (hg : MemLp g 2 (volume.restrict (Ω : Set (Cn n)))) :
    MemLp (fun z => f z * g z) 2 (volume.restrict (Ω : Set (Cn n))) := by
  obtain ⟨C,hC⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hf
  have hm : MemLp f ∞ (volume.restrict (Ω : Set (Cn n))) :=
    memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
      C ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz => hC z (subset_closure hz))
  exact hm.mul hg

theorem integrable_product {f g : Cn n → ℂ} (hΩ : SmoothBoundedDomain (Ω : Set (Cn n)))
    (hf : Continuous f) (hg : MemLp g 2 (volume.restrict (Ω : Set (Cn n)))) :
    IntegrableOn (fun z => f z * g z) Ω volume := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Cn n))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (subset_closure (s := (Ω : Set (Cn n))))).trans_lt hΩ.2.1.isCompact_closure.measure_lt_top⟩
  exact (lp_continuous_mul hΩ hf.continuousOn hg).integrable (by norm_num)

theorem upper_equation (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ q) (hs : u ∈ (maximalDelBar Ω φ q).domain)
    (K : AntiIndex n (q+1)) :
    WeakEquation Ω True Complex.I (upperFlux u K)
      (fun z => maximalDelBar Ω φ q ⟨u,hs⟩ z K) := by
  have hf (j) : MemLp (upperFlux u K j) 2 (volume.restrict (Ω : Set (Cn n))) := by
    unfold upperFlux
    simp_rw [createBar]
    by_cases hj : j ∈ K.val
    · simp only [ite_eq_left hj]
      exact (memLp_unweighted hΩ hφ
        ((antiCoord q ∅ (K.val.erase j)).comp_memLp u)).const_smul ((-1 : ℂ)^(∅ : Finset (Fin n)).card * rankSign j K.val)
    · simp only [ite_eq_right hj]
      exact MemLp.zero
  have hb := memLp_unweighted hΩ hφ
    ((EuclideanSpace.proj K : AntiFiber n (q+1) →L[ℂ] ℂ).comp_memLp
      (maximalDelBar Ω φ q ⟨u,hs⟩))
  refine ⟨hf, hb, fun t ht hc hts => ?_⟩
  let test : SmoothTest Ω ℂ := ⟨t,ht,hc,hts trivial⟩
  have he := upper_test (hφ.1.mono subset_closure) u hs K test
  simp_rw [create_sum] at he
  unfold integrand
  erw [integral_add (integrable_finsetSum Finset.univ (fun j _ =>
    integrable_product hΩ (dir_continuous Complex.I j ht) (hf j)))
    (integrable_product hΩ ht.continuous hb), add_comm]
  exact he

theorem lower_equation (hΩ : SmoothBoundedDomain (Ω : Set (Cn n))) (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    {D : Cn n → Cn n} (hd : ContinuousOn D (closure (Ω : Set (Cn n))))
    (he : Set.EqOn (dBarScalar (fun x => (φ x : ℂ))) D Ω)
    (I : AntiIndex n q) :
    WeakEquation Ω False (-Complex.I) (lowerFlux u I)
      (lowerSource u (hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩) D I) := by
  let v := hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩
  have hf (j) : MemLp (lowerFlux u I j) 2 (volume.restrict (Ω : Set (Cn n))) :=
    memLp_unweighted hΩ hφ ((signedCoeff j I).comp_memLp u)
  have hv : MemLp (fun z => v z I) 2 (volume.restrict (Ω : Set (Cn n))) :=
    memLp_unweighted hΩ hφ ((EuclideanSpace.proj I : AntiFiber n q →L[ℂ] ℂ).comp_memLp v)
  have hb : MemLp (fun z => contract (D z) (u z) I) 2 (volume.restrict (Ω : Set (Cn n))) :=
    memLp_finsetSum (f := fun j z => conj (D z j) * lowerFlux u I j z) Finset.univ
      fun j _ => lp_continuous_mul hΩ (continuous_star.comp_continuousOn
        (continuousOn_pi.mp hd j)) (hf j)
  refine ⟨hf,hb.sub hv,fun t ht _ _ => ?_⟩
  have heq (z : Cn n) :
      integrand (-Complex.I) (lowerFlux u I) (lowerSource u v D I) t z =
        contract (adjustedDerivative D (fun x => conj (t x)) z) (u z) I -
          t z * v z I := by
    simp only [integrand, lowerSource, lowerFlux, contract, adjustedDerivative, WithLp.ofLp_toLp,
      map_add, map_mul, starRingEnd_self_apply, dir_conjugate _ ht, add_mul, Finset.sum_add_distrib,
      mul_sub, Finset.mul_sum]
    rw [← add_sub_assoc]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hl := lower_unweighted hΩ hφ u hu hd he I
    (show ContDiff ℝ ∞ (fun x => conj (t x)) from Complex.conjCLE.contDiff.comp ht)
  simp only [starRingEnd_self_apply] at hl
  have h1 : IntegrableOn (integrand (-Complex.I) (lowerFlux u I) (lowerSource u v D I) t)
      Ω volume := (integrable_finsetSum (f := fun j z =>
        direction (-Complex.I) j t z * lowerFlux u I j z) Finset.univ (fun j _ =>
          integrable_product hΩ (dir_continuous _ _ ht) (hf j))).add
            (integrable_product hΩ ht.continuous (hb.sub hv))
  have h2 := integrable_product hΩ ht.continuous hv
  have heq' : (fun z => contract (adjustedDerivative D (fun x => conj (t x)) z) (u z) I) =
      fun z => integrand (-Complex.I) (lowerFlux u I) (lowerSource u v D I) t z + t z * v z I :=
    funext fun z => (sub_eq_iff_eq_add.mp (heq z).symm)
  rw [heq', integral_add h1 h2] at hl
  exact add_right_cancel (hl.trans (zero_add _).symm)

end ScalarEquations

structure Patch (n : ℕ) where
  Ω : Opens (Cn n)
  h : OpenPartialHomeomorph (Cn n) (Flat n)
  e : Flat n → Fin n → Cn n
  k : Fin n
  adapted : Adapted Ω h e k
  a : ℝ
  ha : 0 < a
  K : Set (FaceSpace n)
  compact : IsCompact K
  cover : K ×ˢ Set.Icc (-a) 0 ⊆ h.target

namespace Patch
open Filter
open scoped Topology
variable (P : Patch n)

def U := P.K ×ˢ Set.Ioo (-P.a) 0
def L := P.K ×ˢ Set.Icc (-P.a) 0
def W := P.h.symm '' P.U
def B := P.h.symm '' P.L

theorem sub : P.U ⊆ P.L := Set.prod_mono_right Set.Ioo_subset_Icc_self
theorem target : P.U ⊆ P.h.target := P.sub.trans P.cover
theorem source : P.B ⊆ P.h.source :=
  Set.image_subset_iff.mpr fun _ hx => P.h.map_target (P.cover hx)
theorem compactB : IsCompact P.B :=
  (P.compact.prod isCompact_Icc).image_of_continuousOn (P.h.continuousOn_symm.mono P.cover)
theorem measU : MeasurableSet P.U := P.compact.measurableSet.prod measurableSet_Ioo
theorem measW : MeasurableSet P.W := P.measU.image_of_continuousOn_injOn
  (P.h.continuousOn_symm.mono P.target) (P.h.symm.injOn.mono P.target)
theorem WB : P.W ⊆ P.B := Set.image_mono P.sub
theorem inside : P.W ⊆ (P.Ω : Set (Cn n)) := by
  rintro _ ⟨x,hx,rfl⟩
  apply (P.adapted.2.2.1 _ (P.h.map_target (P.target hx))).mpr
  rw [P.h.right_inv (P.target hx)]
  exact hx.2.2

theorem cutoff : ∃ χ : Cn n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ P.h.source ∧ ∀ z ∈ P.B, χ =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨V,ho,hb,hs,hc⟩ := exists_open_between_and_isCompact_closure
    P.compactB P.h.open_source P.source
  obtain ⟨V',ho',hb',hs'⟩ := P.compactB.exists_isOpen_closure_subset (ho.mem_nhdsSet.mpr hb)
  obtain ⟨χ,hd,_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho isClosed_closure hs'
  have ht : tsupport χ = closure V := congrArg closure he
  refine ⟨χ,hd,(show IsCompact (tsupport χ) from ht.symm ▸ hc),ht.symm ▸ hs,fun z hz => ?_⟩
  filter_upwards [ho'.mem_nhds (hb' hz)] with y hy
  exact (h1 y).mp (subset_closure hy)

def raw (A : Cn n → ℂ) (f : ℝ → ℝ) (ψ : FaceSpace n → ℂ) (z : Cn n) : ℂ :=
  A z * (primitive P.a f (P.h z).2 : ℂ) * ψ (P.h z).1

def localized (χ : Cn n → ℝ) (A : Cn n → ℂ) (f : ℝ → ℝ) (ψ : FaceSpace n → ℂ) :=
  fun z => χ z • P.raw A f ψ z

variable {χ : Cn n → ℝ} {A : Cn n → ℂ} {f : ℝ → ℝ} {ψ : FaceSpace n → ℂ}

theorem localized_smooth (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ P.h.source)
    (hA : ContDiffOn ℝ ∞ A P.h.source) (hf : ContDiff ℝ ∞ f)
    (hsf : tsupport f ⊆ Set.Ioo (-P.a) 0) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (P.localized χ A f ψ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ P.h.source
  · have hr : ContDiffOn ℝ ∞ (P.raw A f ψ) P.h.source :=
      (hA.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((primitive_smooth hf hsf).comp_contDiffOn P.adapted.1.snd))).mul
          (hψ.comp_contDiffOn P.adapted.1.fst)
    exact hχ.contDiffAt.smul (hr.contDiffAt (P.h.open_source.mem_nhds hz))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) hz)] with y hy
    simp [localized,hy]

theorem localized_support (hs : tsupport χ ⊆ P.h.source)
    (hsf : tsupport f ⊆ Set.Ioo (-P.a) 0) (hsψ : tsupport ψ ⊆ P.K)
    {z : Cn n} (hz : z ∈ tsupport (P.localized χ A f ψ)) :
    z ∈ P.h.source ∧ (P.h z).1 ∈ P.K ∧ -P.a < (P.h z).2 ∧
    ((∫ s, f s ∂slabMeasure P.a) = 0 → (P.h z).2 < 0) := by
  have hzs := hs (tsupport_smul_subset_left χ (P.raw A f ψ) hz)
  have hc := P.h.continuousOn.continuousAt (P.h.open_source.mem_nhds hzs)
  have h1 : (P.h z).1 ∈ tsupport ψ := by
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc.fst] with y hy
    change ψ (P.h y).1 = 0 at hy
    simp [localized,raw,hy]
  have h2 : (P.h z).2 ∈ tsupport (primitive P.a f) := by
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc.snd] with y hy
    change primitive P.a f (P.h y).2 = 0 at hy
    simp [localized,raw,hy]
  have hp := primitive_support P.ha hsf
  exact ⟨hzs, hsψ h1, hp.1 h2, fun hm => hp.2 hm h2⟩

theorem local_equation {s : ℂ} {F : Fin n → Cn n → ℂ} {b : Cn n → ℂ} {interior : Prop}
    (hw : WeakEquation P.Ω interior s F b) (hA : ContDiffOn ℝ ∞ A P.h.source)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ Set.Ioo (-P.a) 0)
    (hψ : ContDiff ℝ ∞ ψ) (hsψ : tsupport ψ ⊆ P.K)
    (hm : interior → (∫ t, f t ∂slabMeasure P.a) = 0 ∨ A = 0) :
    (∫ z in P.W, integrand s F b (P.raw A f ψ) z) = 0 := by
  obtain ⟨χ,hχ,hc,hs,h1⟩ := P.cutoff
  let t := P.localized χ A f ψ
  have ht : ContDiff ℝ ∞ t := P.localized_smooth hχ hs hA hf hsf hψ
  have htc : HasCompactSupport t := hc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_left χ (P.raw A f ψ))
  have hi : interior → tsupport t ⊆ P.Ω := by
    intro hint z hz
    obtain ⟨hzs,_,_,hneg⟩ := P.localized_support hs hsf hsψ hz
    rcases hm hint with hm|ha
    · exact (P.adapted.2.2.1 z hzs).mpr (hneg hm)
    · have he : t = 0 := by ext; simp [t,localized,raw,ha]
      simp [he] at hz
  have he := hw.2.2 t ht htc hi
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero P.Ω.isOpen.measurableSet P.inside
    (f := integrand s F b t) (by
      intro z hz
      have hn : z ∉ tsupport t := by
        intro hzt
        obtain ⟨hzs,hk,hl,_⟩ := P.localized_support hs hsf hsψ hzt
        exact hz.2 ⟨P.h z, ⟨hk,hl,(P.adapted.2.2.1 z hzs).mp hz.1⟩,P.h.left_inv hzs⟩
      have hzero : t =ᶠ[𝓝 z] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hn
      simp only [integrand,direction,partialX,partialY,hzero.lineDeriv_eq,hzero.eq_of_nhds]
      simp [lineDeriv])] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [ae_restrict_mem P.measW] with z hz
  have hloc : t =ᶠ[𝓝 z] P.raw A f ψ := by
    filter_upwards [h1 z (P.WB hz)] with y hy
    simp [t,localized,hy]
  simp only [integrand,direction,partialX,partialY,hloc.lineDeriv_eq,hloc.eq_of_nhds]

def xcoord (i : Tang n) (z : Cn n) : ℂ := (P.h z).1 i
def tcoord (z : Cn n) : ℂ := (P.h z).2

theorem tcoord_smooth : ContDiffOn ℝ ∞ P.tcoord P.h.source :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn P.adapted.1.snd

theorem xcoord_smooth (i : Tang n) : ContDiffOn ℝ ∞ (P.xcoord i) P.h.source :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp P.adapted.1.fst i)

theorem direction_mul (s : ℂ) (j : Fin n) {a b : Cn n → ℂ} {z : Cn n}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    direction s j (fun y => a y * b y) z =
      direction s j a z * b z + a z * direction s j b z := by
  change direction s j (a * b) z = _
  have hd := ha.hasFDerivAt.mul hb.hasFDerivAt
  simp only [direction,partialX,partialY,hd.differentiableAt.lineDeriv_eq_fderiv,hd.fderiv,
    ha.lineDeriv_eq_fderiv,hb.lineDeriv_eq_fderiv,add_apply,smul_apply,smul_eq_mul]
  ring

theorem direction_primitive (s : ℂ) (j : Fin n) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Set.Ioo (-P.a) 0) {z : Cn n} (hz : z ∈ P.h.source) :
    direction s j (fun y => (primitive P.a f (P.h y).2 : ℂ)) z =
      (f (P.h z).2 : ℂ) * direction s j P.tcoord z := by
  let t := fun y => (P.h y).2
  have ht : DifferentiableAt ℝ t z := (P.adapted.1.snd.differentiableOn (by simp)).differentiableAt
    (P.h.open_source.mem_nhds hz)
  have hd := (primitive_deriv hf hs (t z)).hasFDerivAt.comp z ht.hasFDerivAt
  have he (v : Cn n) :
      lineDeriv ℝ (fun y => (primitive P.a f (P.h y).2 : ℂ)) z v =
        (f (P.h z).2 : ℂ) * lineDeriv ℝ P.tcoord z v := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z hd
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp z ht.hasFDerivAt
    change lineDeriv ℝ (Complex.ofRealCLM ∘ (primitive P.a f ∘ t)) z v =
      (f (t z) : ℂ) * lineDeriv ℝ (Complex.ofRealCLM ∘ t) z v
    rw [h1.differentiableAt.lineDeriv_eq_fderiv, h1.fderiv,
      h2.differentiableAt.lineDeriv_eq_fderiv,h2.fderiv]
    simp [mul_comm]
  simp only [direction, partialX, partialY, he]
  ring

theorem direction_tangent (s : ℂ) (j : Fin n) (hψ : ContDiff ℝ ∞ ψ)
    {z : Cn n} (hz : z ∈ P.h.source) :
    direction s j (fun y => ψ (P.h y).1) z =
      ∑ i : Tang n, direction s j (P.xcoord i) z * jet ψ (some i) (P.h z).1 := by
  let x := fun y => (P.h y).1
  have hx : DifferentiableAt ℝ x z := (P.adapted.1.fst.differentiableOn (by simp)).differentiableAt
    (P.h.open_source.mem_nhds hz)
  have ht := (hψ.differentiable (by simp) (x z)).hasFDerivAt.comp z hx.hasFDerivAt
  have he (v : Cn n) : lineDeriv ℝ (fun y => ψ (P.h y).1) z v =
      ∑ i : Tang n, lineDeriv ℝ (P.xcoord i) z v * jet ψ (some i) (P.h z).1 := by
    change lineDeriv ℝ (ψ ∘ x) z v = _
    rw [ht.differentiableAt.lineDeriv_eq_fderiv,ht.fderiv,ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← Finset.univ_sum_single (fderiv ℝ x z v),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Tang n => ℝ) i
    have hd := Complex.ofRealCLM.hasFDerivAt.comp z (π.hasFDerivAt.comp z hx.hasFDerivAt)
    have he' : lineDeriv ℝ (P.xcoord i) z v = ((fderiv ℝ x z v i : ℝ) : ℂ) := by
      change lineDeriv ℝ (Complex.ofRealCLM ∘ (π ∘ x)) z v = _
      rw [hd.differentiableAt.lineDeriv_eq_fderiv,hd.fderiv]
      rfl
    rw [he', ← Complex.real_smul, jet, ← map_smul]
    congr 1
    ext l
    by_cases hli : l = i <;> simp [hli]
  simp only [direction,partialX,partialY,he,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

def primary (s : ℂ) (F : Fin n → Cn n → ℂ) (A : Cn n → ℂ) (z : Cn n) :=
  A z * ∑ j, direction s j P.tcoord z * F j z

def secondary (s : ℂ) (F : Fin n → Cn n → ℂ) (b A : Cn n → ℂ) :
    Option (Tang n) → Cn n → ℂ
  | none => integrand s F b A
  | some i => fun z => A z * ∑ j, direction s j (P.xcoord i) z * F j z

def testValue (g : Cn n → ℂ) (d : Option (Tang n) → Cn n → ℂ)
    (f : ℝ → ℝ) (ψ : FaceSpace n → ℂ) (z : Cn n) :=
  (f (P.h z).2 : ℂ) * (ψ (P.h z).1 * g z) +
    (primitive P.a f (P.h z).2 : ℂ) * ∑ i, jet ψ i (P.h z).1 * d i z

theorem raw_formula (s : ℂ) (j : Fin n) (hA : ContDiffOn ℝ ∞ A P.h.source)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ Set.Ioo (-P.a) 0)
    (hψ : ContDiff ℝ ∞ ψ) {z : Cn n} (hz : z ∈ P.h.source) :
    direction s j (P.raw A f ψ) z =
      direction s j A z * (primitive P.a f (P.h z).2 : ℂ) * ψ (P.h z).1 +
      A z * ((f (P.h z).2 : ℂ) * direction s j P.tcoord z) * ψ (P.h z).1 +
      A z * (primitive P.a f (P.h z).2 : ℂ) *
        ∑ i : Tang n, direction s j (P.xcoord i) z * jet ψ (some i) (P.h z).1 := by
  have h1 := (hA.differentiableOn (by simp)).differentiableAt (P.h.open_source.mem_nhds hz)
  have hh := (P.adapted.1.differentiableOn (by simp)).differentiableAt (P.h.open_source.mem_nhds hz)
  have h2 : DifferentiableAt ℝ (fun y => (primitive P.a f (P.h y).2 : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      ((primitive_deriv hf hsf _).differentiableAt.comp z hh.snd)
  have h3 : DifferentiableAt ℝ (fun y => ψ (P.h y).1) z :=
    (hψ.differentiable (by simp) _).comp z hh.fst
  have h12 : DifferentiableAt ℝ (fun y => A y * (primitive P.a f (P.h y).2 : ℂ)) z := h1.mul h2
  unfold raw
  rw [direction_mul s j h12 h3, direction_mul s j h1 h2,
    P.direction_primitive s j hf hsf hz, P.direction_tangent s j hψ hz,add_mul]

theorem expansion (s : ℂ) (F : Fin n → Cn n → ℂ) (b : Cn n → ℂ)
    (hA : ContDiffOn ℝ ∞ A P.h.source)
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ Set.Ioo (-P.a) 0)
    (hψ : ContDiff ℝ ∞ ψ) {z : Cn n} (hz : z ∈ P.h.source) :
    integrand s F b (P.raw A f ψ) z =
      P.testValue (P.primary s F A) (P.secondary s F b A) f ψ z := by
  unfold integrand testValue primary
  rw [Fintype.sum_option]
  simp only [P.raw_formula s _ hA hf hsf hψ hz, secondary, jet, integrand, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add]
  unfold raw
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Tang n)))]
  ring_nf
  apply congrArg₂ (· + ·)
  · rw [add_right_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring

abbrev LocalL2 (v : Cn n → ℂ) := MemLp v 2 (volume.restrict P.W)

theorem local_mul {u v : Cn n → ℂ} (hu : ContinuousOn u P.h.source)
    (hv : P.LocalL2 v) : P.LocalL2 (fun z => u z * v z) := by
  obtain ⟨C,hC⟩ := P.compactB.exists_bound_of_continuousOn (hu.mono P.source)
  have hm : MemLp u ∞ (volume.restrict P.W) :=
    memLp_top_of_bound ((hu.mono (P.WB.trans P.source)).aestronglyMeasurable P.measW)
      C ((ae_restrict_mem P.measW).mono fun z hz => hC z (P.WB hz))
  exact hm.mul hv

theorem dir_on {v : Cn n → ℂ} (hv : ContDiffOn ℝ ∞ v P.h.source)
    (s : ℂ) (j : Fin n) : ContinuousOn (direction s j v) P.h.source := by
  have hl (w : Cn n) : ContinuousOn (fun z => lineDeriv ℝ v z w) P.h.source := by
    refine ((hv.continuousOn_fderiv_of_isOpen P.h.open_source
      (by simp)).clm_apply (continuousOn_const (c := w))).congr ?_
    intro z hz
    exact ((hv.differentiableOn (by simp)).differentiableAt
      (P.h.open_source.mem_nhds hz)).lineDeriv_eq_fderiv
  exact ((hl _).add ((continuousOn_const (c := s)).mul (hl _))).div_const _

theorem flux_mem {s : ℂ} {F : Fin n → Cn n → ℂ} {b : Cn n → ℂ} {interior : Prop}
    (hw : WeakEquation P.Ω interior s F b) {v : Cn n → ℂ}
    (hv : ContDiffOn ℝ ∞ v P.h.source) :
    P.LocalL2 (fun z => ∑ j, direction s j v z * F j z) :=
  memLp_finsetSum _ (fun j _ => P.local_mul (P.dir_on hv s j)
    ((hw.1 j).mono_measure (Measure.restrict_mono P.inside le_rfl)))

theorem secondary_mem {s : ℂ} {F : Fin n → Cn n → ℂ} {b : Cn n → ℂ} {interior : Prop}
    (hw : WeakEquation P.Ω interior s F b) (hA : ContDiffOn ℝ ∞ A P.h.source)
    (i : Option (Tang n)) : P.LocalL2 (P.secondary s F b A i) := by
  cases i with
  | some j => exact P.local_mul hA.continuousOn (P.flux_mem hw (P.xcoord_smooth j))
  | none => exact (P.flux_mem hw hA).add (P.local_mul hA.continuousOn
      (hw.2.1.mono_measure (Measure.restrict_mono P.inside le_rfl)))

def Jc (z : Cn n) : ℂ := chartJac P.k P.h z

theorem Jc_smooth : ContDiffOn ℝ ∞ P.Jc P.h.source :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (chartJac_smooth P.adapted)

theorem Jc_ne {z} (hz : z ∈ P.h.source) : P.Jc z ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (chartJac_pos P.adapted hz).ne'

def Holds (N : Prop) (g : Cn n → ℂ) : Prop :=
  P.LocalL2 g ∧ ∃ d : Option (Tang n) → Cn n → ℂ, (∀ i, P.LocalL2 (d i)) ∧
    ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ P.K →
    ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Set.Ioo (-P.a) 0 →
    ((∫ t, f t ∂slabMeasure P.a) = 0 ∨ N) →
    (∫ z in P.W, P.Jc z * P.testValue g d f ψ z) = 0

theorem holds_of_weak {s : ℂ} {F : Fin n → Cn n → ℂ} {b : Cn n → ℂ} {interior N : Prop}
    (hw : WeakEquation P.Ω interior s F b) (hA : ContDiffOn ℝ ∞ A P.h.source)
    (hn : interior → N → A = 0) :
    P.Holds N (P.primary s F A) := by
  let B := fun z => P.Jc z * A z
  have hB : ContDiffOn ℝ ∞ B P.h.source := P.Jc_smooth.mul hA
  let d := fun i z => (P.Jc z)⁻¹ * P.secondary s F b B i z
  refine ⟨P.local_mul hA.continuousOn (P.flux_mem hw P.tcoord_smooth), d,
    fun i => P.local_mul (P.Jc_smooth.continuousOn.inv₀ fun _ hz => P.Jc_ne hz)
      (P.secondary_mem hw hB i), ?_⟩
  intro ψ hψ hsψ f hf hsf hm
  have he := P.local_equation hw hB hf hsf hψ hsψ (fun hi => hm.imp_right fun hN => by
    ext; simp [B,hn hi hN])
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [ae_restrict_mem P.measW] with z hz
  have hzs := P.source (P.WB hz)
  rw [P.expansion s F b hB hf hsf hψ hzs]
  unfold testValue primary
  rw [mul_add]
  apply congrArg₂ (· + ·)
  · unfold B
    ring
  · rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold d
    rw [mul_left_comm, ← mul_assoc (P.Jc z), mul_inv_cancel₀ (P.Jc_ne hzs), one_mul]

theorem testValue_mem {g : Cn n → ℂ} {d : Option (Tang n) → Cn n → ℂ}
    (hg : P.LocalL2 g) (hd : ∀ i, P.LocalL2 (d i))
    (hf : ContDiff ℝ ∞ f) (hsf : tsupport f ⊆ Set.Ioo (-P.a) 0)
    (hψ : ContDiff ℝ ∞ ψ) : P.LocalL2 (P.testValue g d f ψ) := by
  have hc := P.h.continuousOn
  have hj (i : Option (Tang n)) : Continuous (jet ψ i) := by
    cases i with
    | none => exact hψ.continuous
    | some _ => exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (P.local_mul (Complex.continuous_ofReal.comp_continuousOn
      (hf.continuous.comp_continuousOn hc.snd))
    (P.local_mul (hψ.continuous.comp_continuousOn hc.fst) hg)).add
      (P.local_mul (Complex.continuous_ofReal.comp_continuousOn
        ((primitive_smooth hf hsf).continuous.comp_continuousOn hc.snd))
        (memLp_finsetSum _ fun i _ => P.local_mul ((hj i).comp_continuousOn hc.fst) (hd i)))

theorem holds_sum {ι : Type} [Fintype ι] {N : Prop} {g : ι → Cn n → ℂ}
    (hg : ∀ i, P.Holds N (g i)) :
    P.Holds N (fun z => ∑ i, g i z) := by
  choose d hd he using fun i => (hg i).2
  refine ⟨memLp_finsetSum _ (fun i _ => (hg i).1),
    fun j z => ∑ i, d i j z, fun j => memLp_finsetSum _ (fun i _ => hd i j), ?_⟩
  intro ψ hψ hsψ f hf hsf hm
  have hi (i : ι) : IntegrableOn (fun z => P.Jc z * P.testValue (g i) (d i) f ψ z) P.W volume := by
    let : IsFiniteMeasure (volume.restrict P.W) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono P.WB).trans_lt P.compactB.measure_lt_top⟩
    exact (P.local_mul P.Jc_smooth.continuousOn
      (P.testValue_mem (hg i).1 (hd i) hf hsf hψ)).integrable (by norm_num)
  have hz : (∑ i, ∫ z in P.W, P.Jc z * P.testValue (g i) (d i) f ψ z) = 0 :=
    Finset.sum_eq_zero fun i _ => he i ψ hψ hsψ f hf hsf hm
  rw [← integral_finsetSum _ (fun i _ => hi i)] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards with z
  simp only [testValue, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

theorem holds_add {N : Prop} {g g' : Cn n → ℂ} (hg : P.Holds N g) (hg' : P.Holds N g') :
    P.Holds N (fun z => g z + g' z) := by
  let G : Bool → Cn n → ℂ := fun i => if i then g else g'
  have ht : ∀ i, P.Holds N (G i) := by
    rintro (_|_)
    · exact hg'
    · exact hg
  simpa [Fintype.sum_bool,G] using P.holds_sum ht

open scoped ComplexConjugate

theorem normal_dir (j : Fin n) {z} (hz : z ∈ P.h.source) :
    direction (-Complex.I) j P.tcoord z = conj (normal P.h z j) := by
  have hd := (P.tcoord_smooth.differentiableOn (by simp)).differentiableAt
    (P.h.open_source.mem_nhds hz)
  have hr (v : Cn n) : conj (lineDeriv ℝ P.tcoord z v) = lineDeriv ℝ P.tcoord z v := by
    have he : Complex.conjCLE.toContinuousLinearMap ∘ P.tcoord = P.tcoord := by
      funext x
      simp [tcoord]
    have h1 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hd.hasFDerivAt
    rw [he] at h1
    rw [hd.lineDeriv_eq_fderiv]
    exact congrArg (fun L : Cn n →L[ℝ] ℂ => L v) h1.fderiv.symm
  change _ = conj (direction Complex.I j P.tcoord z)
  simp [direction,partialX,partialY,hr,map_ofNat]

theorem graph_holds (hΩ : SmoothBoundedDomain (P.Ω : Set (Cn n))) (hφ : UpToClosure 2 P.Ω φ)
    (u : WeightedL2 P.Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint P.Ω φ q).domain)
    (hs : u ∈ (maximalDelBar P.Ω φ (q+1)).domain)
    (J : AntiIndex n (q+1)) :
    ∃ g, P.Holds (P.k ∈ J.val) g ∧
      ∀ z ∈ P.h.source, g z = coeff (P.e (P.h z)) (u z) J := by
  obtain ⟨D,hd,he⟩ := weight_extension hφ
  obtain ⟨p,r,hp,hr,hr0,hpr⟩ := symbol_rows P.adapted J
  let G := fun I : AntiIndex n q =>
    P.primary (-Complex.I) (lowerFlux u I) (fun z => conj (p z I))
  let H := fun K : AntiIndex n (q+1+1) =>
    P.primary Complex.I (upperFlux u K) (fun z => conj (r z K))
  have hG (I) : P.Holds (P.k ∈ J.val) (G I) :=
    P.holds_of_weak (lower_equation hΩ hφ u hu hd he I)
      (Complex.conjCLE.contDiff.comp_contDiffOn (hp I)) (fun hi => hi.elim)
  have hH (K) : P.Holds (P.k ∈ J.val) (H K) := by
    refine P.holds_of_weak (upper_equation hΩ hφ u hs K)
      (Complex.conjCLE.contDiff.comp_contDiffOn (hr K)) ?_
    intro _ hn
    funext z
    simp [hr0 hn]
  refine ⟨_,P.holds_add (P.holds_sum hG) (P.holds_sum hH),fun z hz => ?_⟩
  rw [← hpr z hz (u z)]
  apply congrArg₂ (· + ·)
  · simp only [G,primary,P.normal_dir _ hz,lowerFlux,dot,contract,WithLp.ofLp_toLp]
  · unfold dot
    apply Finset.sum_congr rfl
    intro K _
    rw [create_sum]
    rfl

def pull (v : Cn n → ℂ) : Flat n → ℂ := by
  classical
  exact {x : Flat n | x.1 ∈ P.K}.indicator (v ∘ P.h.symm)

theorem pull_mem {v : Cn n → ℂ} (hv : P.LocalL2 v) :
    MemLp (P.pull v) 2 (volume.prod (slabMeasure P.a)) := by
  unfold pull
  rw [memLp_indicator_iff_restrict
    (show MeasurableSet {x : Flat n | x.1 ∈ P.K} from measurable_fst P.compact.measurableSet).nullMeasurableSet,
    restrict_slab P.compact.measurableSet]
  exact memLp_chart_restricted P.adapted P.measU (P.compact.prod isCompact_Icc)
    P.sub P.cover hv

theorem pull_integral {v : Cn n → ℂ} (hv : P.LocalL2 v) :
    (∫ x, P.pull v x ∂volume.prod (slabMeasure P.a)) =
      chartScale P.k • ∫ z in P.W, P.Jc z * v z := by
  unfold pull
  rw [integral_indicator
    (show MeasurableSet {x : Flat n | x.1 ∈ P.K} from measurable_fst P.compact.measurableSet),
    restrict_slab P.compact.measurableSet]
  simpa only [W,U,Jc,Function.comp_apply,Complex.real_smul] using!
    chart_integral P.adapted P.measU P.target hv.aestronglyMeasurable

def sliceProduct (f : ℝ → ℝ) (ψ : FaceSpace n → ℂ) (w : Flat n → ℂ) (x : Flat n) :=
  f x.2 • (ψ x.1 * w x)

theorem sliceProduct_integrable {a : ℝ} {w : Flat n → ℂ}
    (hf : Continuous f) (hψ : MemLp ψ 2 volume)
    (hw : MemLp w 2 (volume.prod (slabMeasure a))) :
    Integrable (sliceProduct f ψ w) (volume.prod (slabMeasure a)) := by
  let μ := (volume : Measure (FaceSpace n)).prod (slabMeasure a)
  have h0 : Integrable (fun t => ‖f t‖ ^ 2) (slabMeasure a) :=
    ((hf.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have h1 := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ
  have hm : AEStronglyMeasurable (fun x : Flat n => f x.2 • ψ x.1) μ :=
    (hf.comp continuous_snd).aestronglyMeasurable.smul
      (hψ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have ht : MemLp (fun x : Flat n => f x.2 • ψ x.1) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine (h1.mul_prod h0).congr (ae_of_all _ fun x => ?_)
    simp only [norm_smul,mul_pow,mul_comm]
  exact (ht.integrable_mul hw).congr (ae_of_all _ fun x => smul_mul_assoc _ _ _)

theorem sliceProduct_fubini {a : ℝ} {w : Flat n → ℂ}
    (hi : Integrable (sliceProduct f ψ w) (volume.prod (slabMeasure a))) :
    Integrable (fun t => f t • slice volume ψ w t) (slabMeasure a) ∧
    (∫ x, sliceProduct f ψ w x ∂volume.prod (slabMeasure a)) =
      ∫ t, f t • slice volume ψ w t ∂slabMeasure a := by
  have he (t : ℝ) : (∫ x, sliceProduct f ψ w (x,t)) = f t • slice volume ψ w t := by
    unfold sliceProduct slice
    exact integral_smul (f t) (fun x => ψ x * w (x,t))
  exact ⟨hi.integral_prod_right.congr (ae_of_all _ he),
    (integral_prod_symm _ hi).trans (integral_congr_ae (ae_of_all _ he))⟩

theorem pull_testValue {g : Cn n → ℂ} {d : Option (Tang n) → Cn n → ℂ} :
    P.pull (P.testValue g d f ψ) =ᵐ[volume.prod (slabMeasure P.a)] fun x =>
      sliceProduct f ψ (P.pull g) x +
        ∑ i, sliceProduct (primitive P.a f) (jet ψ i) (P.pull (d i)) x
      := by
  have ha : ∀ᵐ x : Flat n ∂volume.prod (slabMeasure P.a), x.2 ∈ Set.Ioo (-P.a) 0 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ha] with x hx2
  by_cases hx : x.1 ∈ P.K
  · have ht := P.target (show x ∈ P.U from ⟨hx,hx2⟩)
    simp [pull,hx,testValue,P.h.right_inv ht,sliceProduct,Complex.real_smul,mul_add,Finset.mul_sum]
  · simp [pull,hx,sliceProduct]

theorem holds_interior {N : Prop} {g : Cn n → ℂ} (h : P.Holds N g) :
    ∃ w : Option (Tang n) → Flat n → ℂ,
      (∀ i, MemLp (w i) 2 (volume.prod (slabMeasure P.a))) ∧
      ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ P.K →
        InteriorIdentity P.a (slice volume ψ (P.pull g)) (jetPair ψ w) N := by
  obtain ⟨hg,d,hd,he⟩ := h
  refine ⟨fun i => P.pull (d i),fun i => P.pull_mem (hd i),?_⟩
  intro ψ hψ hsψ f hf hsf hm
  have hc : HasCompactSupport ψ := P.compact.of_isClosed_subset (isClosed_tsupport _) hsψ
  have hψm : MemLp ψ 2 volume := jet_mem hψ hc none
  have h1 := sliceProduct_integrable hf.continuous hψm (P.pull_mem hg)
  have h2 (i : Option (Tang n)) := sliceProduct_integrable (primitive_smooth hf hsf).continuous
    (jet_mem hψ hc i) (P.pull_mem (hd i))
  have hz := P.pull_integral (P.testValue_mem hg hd hf hsf hψ)
  rw [he ψ hψ hsψ f hf hsf hm,smul_zero,
    integral_congr_ae (P.pull_testValue (g:=g) (d:=d) (f:=f) (ψ:=ψ)),
    integral_add h1 (integrable_finsetSum (f:=fun i=>sliceProduct (primitive P.a f) (jet ψ i) (P.pull (d i))) Finset.univ (fun i _=>h2 i)),
    (sliceProduct_fubini h1).2, integral_finsetSum (f:=fun i=>sliceProduct (primitive P.a f) (jet ψ i) (P.pull (d i))) Finset.univ (fun i _=>h2 i)] at hz
  have h3 (i) := (sliceProduct_fubini (h2 i)).2
  simp_rw [h3] at hz
  unfold jetPair
  simp only [Finset.smul_sum]
  rw [integral_finsetSum (f:=fun i t => primitive P.a f t • slice volume (jet ψ i) (P.pull (d i)) t) Finset.univ (fun i _ => (sliceProduct_fubini (h2 i)).1)]
  exact hz

theorem graph_interior (hΩ : SmoothBoundedDomain (P.Ω : Set (Cn n))) (hφ : UpToClosure 2 P.Ω φ)
    (u : WeightedL2 P.Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint P.Ω φ q).domain)
    (hs : u ∈ (maximalDelBar P.Ω φ (q+1)).domain)
    (J : AntiIndex n (q+1)) :
    ∃ w : Option (Tang n) → Flat n → ℂ,
      (∀ i, MemLp (w i) 2 (volume.prod (slabMeasure P.a))) ∧
      ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ P.K →
        InteriorIdentity P.a (pairing P.h P.e u J ψ) (jetPair ψ w) (P.k ∈ J.val) := by
  obtain ⟨g,hg,he⟩ := P.graph_holds hΩ hφ u hu hs J
  obtain ⟨w,hw,hi⟩ := P.holds_interior hg
  refine ⟨w,hw,?_⟩
  intro ψ hψ hsψ f hf hsf hm
  have hpair : pairing P.h P.e u J ψ =ᵐ[slabMeasure P.a] slice volume ψ (P.pull g) := by
    unfold slabMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    unfold pairing slice
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ P.K
    · have hxt := P.target (show (x,t) ∈ P.U from ⟨hx,ht⟩)
      simp [pull,hx,he _ (P.h.map_target hxt), P.h.right_inv hxt]
    · have hz : ψ x = 0 := not_ne_iff.mp fun hn => hx (hsψ (subset_tsupport ψ hn))
      simp [hz]
  have hj : (fun t=> f t • pairing P.h P.e u J ψ t) =ᵐ[slabMeasure P.a]
      (fun t=> f t • slice volume ψ (P.pull g) t) :=
    hpair.mono fun t ht => congrArg (fun c : ℂ => f t • c) ht
  rw [integral_congr_ae hj]
  exact hi ψ hψ hsψ f hf hsf hm

end Patch

theorem trace_conditional : Expected.trace := by
  intro n q Ω φ _hq hΩ hφ u hu hs h e k hh a ha K hK ht
  let P : Patch n := ⟨Ω,h,e,k,hh,a,ha,K,hK,ht⟩
  exact trace_of_interior_tests Ω φ hΩ hφ u h e k hh ha hK ht
    (fun J => P.graph_interior hΩ hφ u hu hs J)

end FourVolumes.AN05.GraphTrace

theorem _root_.«FourVolumes».«AN05».«GraphTrace».«trace» : _root_.«FourVolumes».«AN05».«GraphTrace».«Expected».«trace» :=
  @_root_.«FourVolumes».«AN05».«GraphTrace».«trace_conditional»
