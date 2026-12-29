import MathGenome.Internal.FourierSobolev.P102.Trace.FlatTrace
import MathGenome.Internal.FourierSobolev.P102.U4.WholeSpaceDensity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfDensity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HalfSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace JointExpansions.AN19.Flat

variable {n : ℕ}

/-- The L² tangential transform, with a joint representative for each input.
The construction at the end of the file supplies all fields. -/
structure SliceTransform (n : ℕ) where
  T : ySpace n ≃L[ℂ] ySpace n
  agrees : isYTransform T
  A : L2 n → E n → ℝ → ℂ
  represents : ∀ u, hasYTransform T u (A u)
  finite : ∀ u, Integrable (moment 0 (A u))
  norm : ∀ u, energy 0 (A u) = (2 * Real.pi)^n * ‖u‖ ^ 2
  horizontal : ∀ (i : Fin n) (u v : L2 n), weakPartial i.castSucc u v →
    ∀ᵐ η, A v η =ᵐ[halfLine] fun t => Complex.I * (η i : ℂ) * A u η t
  vertical : ∀ (u v : L2 n), weakPartial (Fin.last n) u v →
    ∀ᵐ η, weakTime (A u η) (A v η)

namespace SliceTransform
variable (S : SliceTransform n)

theorem moment_step (u : H1 n) (k : ℕ) :
    moment (k+1) (S.A u.val.1) =ᵐ[volume] fun η =>
      moment k (S.A u.val.1) η +
      ∑ i : Fin n, moment k (S.A (u.val.2 i.castSucc)) η := by
  have h := ae_all_iff.mpr fun i : Fin n =>
    S.horizontal i _ _ (u.property i.castSucc)
  filter_upwards [h] with η hη
  have step (i : Fin n) : moment k (S.A (u.val.2 i.castSucc)) η =
      (η i)^2 * moment k (S.A u.val.1) η := by
    unfold moment
    have eq : (∫ t, ‖S.A (u.val.2 i.castSucc) η t‖ ^ 2 ∂halfLine) =
        (η i)^2 * ∫ t, ‖S.A u.val.1 η t‖ ^ 2 ∂halfLine := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hη i] with t ht
      simp [ht, mul_pow]
    rw [eq, mul_left_comm]
  simp_rw [step]
  rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
  unfold moment
  rw [Nat.mul_add, Nat.mul_one, pow_add, kappa, rho, Real.sq_sqrt (by positivity)]
  ring

theorem energy_step (u : H1 n) (k : ℕ)
    (h : Integrable (moment k (S.A u.val.1)))
    (hd : ∀ i : Fin n, Integrable (moment k (S.A (u.val.2 i.castSucc)))) :
    Integrable (moment (k+1) (S.A u.val.1)) ∧
    energy (k+1) (S.A u.val.1) =
      energy k (S.A u.val.1) + ∑ i : Fin n, energy k (S.A (u.val.2 i.castSucc)) := by
  have hs := integrable_finsetSum Finset.univ (fun i _ => hd i)
  refine ⟨(h.add hs).congr (S.moment_step u k).symm, ?_⟩
  unfold energy
  rw [integral_congr_ae (S.moment_step u k), integral_add h hs,
      integral_finsetSum _ (fun i _ => hd i)]

theorem first (u : H1 n) :
    Integrable (moment 1 (S.A u.val.1)) ∧
    energy 1 (S.A u.val.1) + energy 0 (S.A (u.val.2 (Fin.last n))) =
      (2 * Real.pi)^n * h1Norm u ^ 2 := by
  obtain ⟨hi, he⟩ := S.energy_step u 0 (S.finite _) (fun i => S.finite _)
  refine ⟨hi, ?_⟩
  rw [he, h1Norm, Real.sq_sqrt (by positivity),
    Fin.sum_univ_castSucc]
  simp_rw [S.norm, mul_add, Finset.mul_sum, add_assoc]

theorem slices (u : H1 n) :
    firstSlices S.T u (S.A u.val.1) (S.A (u.val.2 (Fin.last n))) :=
  ⟨S.represents _, S.represents _, S.vertical _ _ (u.property _)⟩

theorem first_estimate : firstEstimate S.T := by
  intro u
  exact ⟨_, _, S.slices u, (S.first u).1, S.finite _, (S.first u).2⟩

end SliceTransform

theorem weak_unique {u v : L2 n}
    (h : ∀ φ : E (n+1) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ X n →
      (∫ x, u x * φ x ∂volumeX n) = ∫ x, v x * φ x ∂volumeX n) : u = v := by
  have ho : IsOpen (X n) := isOpen_lt continuous_const (by fun_prop)
  let : IsLocallyFiniteMeasure (volumeX n) := by unfold volumeX euclideanVolume; infer_instance
  have hl := ((Lp.memLp u).sub (Lp.memLp v)).locallyIntegrable (by norm_num)
  apply Lp.ext
  have he := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hl.locallyIntegrableOn _)
  have ha : ∀ᵐ x ∂volumeX n, x ∈ X n → (⇑u - ⇑v) x = 0 := by
    apply he
    intro g hg hc hs
    let φ := Complex.ofRealCLM ∘ g
    have hp : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hg
    have ht : tsupport φ ⊆ tsupport g := tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) _
    have hk : HasCompactSupport φ := hc.of_isClosed_subset (isClosed_tsupport _) ht
    have hm : MemLp φ 2 (volumeX n) := by
      unfold volumeX euclideanVolume
      exact hp.continuous.memLp_of_hasCompactSupport hk
    have eq := sub_eq_zero.mpr (h φ hp hk (ht.trans hs))
    erw [← integral_sub ((Lp.memLp u).integrable_mul hm) ((Lp.memLp v).integrable_mul hm)] at eq
    refine Eq.trans (integral_congr_ae ?_) eq
    filter_upwards [] with x
    simp [φ, Complex.real_smul, mul_sub, mul_comm]
  filter_upwards [ha, (ae_restrict_mem (μ := euclideanVolume (n+1)) ho.measurableSet)] with x hx hx'
  exact sub_eq_zero.mp (hx hx')

theorem mixed_symm (u : H2 n) (i j : Fin (n+1)) : u.val.2 i j = u.val.2 j i := by
  apply weak_unique
  intro φ hp hc hs
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hp.fderiv_right (by simp)
  have hh (a b : Fin (n+1)) :
      (∫ x, u.val.2 a b x * φ x ∂volumeX n) =
      ∫ x, u.val.1.val.1 x * coordDeriv b (coordDeriv a φ) x ∂volumeX n := by
    rw [u.property a b φ hp hc hs, u.val.1.property b (coordDeriv a φ) (hd.clm_apply contDiff_const)
      (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs), neg_neg]
  rw [hh, hh]
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  have hd' := hd.differentiable (by simp) x
  unfold coordDeriv
  simp only [fderiv_clm_apply hd' (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hp.contDiffAt.isSymmSndFDerivAt (by simp) _ _

def partialGraph (u : H2 n) (i : Fin (n+1)) : H1 n :=
  ⟨(u.val.1.val.2 i, fun j => u.val.2 j i), fun j => u.property j i⟩

theorem graph_comparison (u : H2 n) :
    h2Norm u ^ 2 ≤ h1Norm u.val.1 ^ 2 + ∑ i, h1Norm (partialGraph u i) ^ 2 ∧
    h1Norm u.val.1 ^ 2 + ∑ i, h1Norm (partialGraph u i) ^ 2 ≤ 2 * h2Norm u ^ 2 := by
  have he (v : H1 n) : h1Norm v ^ 2 = ‖v.val.1‖ ^ 2 + ∑ i, ‖v.val.2 i‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [h2Norm, Real.sq_sqrt (by positivity)]
  simp_rw [he, partialGraph, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => ‖u.val.2 j i‖ ^ 2)]
  constructor <;> linarith [show 0 ≤ ∑ i, ‖u.val.1.val.2 i‖ ^ 2 by positivity,
    show 0 ≤ ∑ i, ∑ j, ‖u.val.2 i j‖ ^ 2 by positivity, sq_nonneg ‖u.val.1.val.1‖]

theorem energy_nonneg (k : ℕ) (F : E n → ℝ → ℂ) : 0 ≤ energy k F := by
  apply integral_nonneg
  intro η
  unfold moment kappa rho
  positivity

namespace SliceTransform
variable (S : SliceTransform n)

/-- Sum the first-order estimates for the function and its gradient.
The frequency sum counts the first normal derivative twice. -/
theorem second_identity (u : H2 n) :
    energy 2 (S.A u.val.1.val.1) + 2 * energy 1 (S.A (u.val.1.val.2 (Fin.last n))) +
      energy 0 (S.A (u.val.2 (Fin.last n) (Fin.last n))) =
      (2 * Real.pi)^n * (h1Norm u.val.1 ^ 2 + ∑ i, h1Norm (partialGraph u i) ^ 2) := by
  have h := (S.energy_step u.val.1 1 (S.first _).1
    (fun i => (S.first (partialGraph u i.castSucc)).1)).2
  have g := (S.energy_step (partialGraph u (Fin.last n)) 0
    (S.finite _) (fun i => S.finite _)).2
  rw [mul_add, Finset.mul_sum, ← (S.first u.val.1).2]
  simp_rw [← fun i => (S.first (partialGraph u i)).2]
  rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  simp only [partialGraph] at g ⊢
  simp_rw [fun i : Fin n => mixed_symm u (Fin.last n) i.castSucc]
  rw [h]
  change energy 1 _ = _ at g
  linarith only [g]

theorem second_estimate : secondEstimate S.T := by
  intro u
  let m := Fin.last n
  have hf := (S.energy_step u.val.1 1 (S.first _).1
    (fun i => (S.first (partialGraph u i.castSucc)).1)).1
  refine ⟨_, _, _, S.slices u.val.1, S.represents _, S.vertical _ _ (u.property m m),
    hf, (S.first (partialGraph u m)).1, S.finite _, ?_⟩
  have hp : 0 ≤ (2 * Real.pi)^n := by positivity
  have h := S.second_identity u
  constructor
  · linarith only [h, mul_le_mul_of_nonneg_left (graph_comparison u).1 hp,
      energy_nonneg 2 (S.A u.val.1.val.1), energy_nonneg 0 (S.A (u.val.2 m m))]
  · linarith only [h, mul_le_mul_of_nonneg_left (graph_comparison u).2 hp,
      energy_nonneg 1 (S.A (u.val.1.val.2 m))]

end SliceTransform

theorem fourierEstimates_of_slices (h : ∀ n, Nonempty (SliceTransform n)) :
    Expected.fourierEstimates := by
  intro n
  obtain ⟨S⟩ := h n
  exact ⟨S.T, S.agrees, S.first_estimate, S.second_estimate⟩


def splitLast (n : ℕ) : E (n+1) ≃ᵐ ℝ × E n :=
  (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ))))

theorem splitLast_point (y : E n) (t : ℝ) : splitLast n (point y t) = (t,y) := by
  apply Prod.ext
  · exact Fin.append_right (fun i => y i) (fun _ : Fin 1 => t) 0
  · ext i
    change point y t ((Fin.last n).succAbove i) = y i
    rw [Fin.succAbove_last_apply]
    exact Fin.append_left (fun i => y i) (fun _ : Fin 1 => t) i

theorem splitLast_symm (p : ℝ × E n) : (splitLast n).symm p = point p.2 p.1 :=
  (splitLast n).symm_apply_eq.mpr (splitLast_point p.2 p.1).symm

theorem splitLast_preserving (n : ℕ) :
    MeasurePreserving (splitLast n) (volumeX n) (halfLine.prod volume) := by
  have h : MeasurePreserving (splitLast n) volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))).comp
      ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).comp
        (PiLp.volume_preserving_ofLp (Fin (n+1))))
  have he : (splitLast n) ⁻¹' ((Set.Ioi 0) ×ˢ (Set.univ : Set (E n))) = X n := by
    ext x
    exact ⟨fun p => p.1, fun p => ⟨p, trivial⟩⟩
  have hr := h.restrict_preimage ((measurableSet_Ioi (a := (0 : ℝ))).prod
    (MeasurableSet.univ (α := E n)))
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hr
  exact hr

theorem lp_square {α : Type} [MeasurableSpace α] {μ : Measure α} (u : Lp ℂ 2 μ) :
    (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  apply Complex.ofReal_injective
  erw [Complex.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, MeasureTheory.L2.inner_def,
    ← integral_complex_ofReal]
  simp_rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem exists_yTransform (n : ℕ) : ∃ T : ySpace n ≃L[ℂ] ySpace n,
    isYTransform T ∧ ∀ u, ‖T u‖ ^ 2 = (2 * Real.pi)^n * ‖u‖ ^ 2 := by
  obtain ⟨T, ht, hp⟩ := FourierScale.plancherel n
  refine ⟨T, fun f h hi => (ht f h hi).1, fun u => ?_⟩
  have he := hp u u
  unfold hermitian at he
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have hn : (2 * (Real.pi : ℂ))^n ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi)^n ≠ 0 by positivity)
  apply Complex.ofReal_injective
  push_cast
  change (RCLike.ofReal (K := ℂ) ‖T u‖)^2 = _ * (RCLike.ofReal (K := ℂ) ‖u‖)^2
  rw [he, mul_inv_cancel_left₀ hn]

theorem zero_moment {T : ySpace n ≃L[ℂ] ySpace n}
    (hp : ∀ u, ‖T u‖ ^ 2 = (2 * Real.pi)^n * ‖u‖ ^ 2)
    {u : L2 n} {F : E n → ℝ → ℂ} (h : hasYTransform T u F) :
    Integrable (moment 0 F) ∧ energy 0 F = (2 * Real.pi)^n * ‖u‖^2 := by
  have hi := h.1.norm.integrable_sq
  have hem : moment 0 F = fun η => ∫ t, ‖F η t‖ ^ 2 ∂halfLine := by
    ext η
    simp [moment]
  refine ⟨hem.symm ▸ hi.integral_prod_left, ?_⟩
  have hm := (splitLast_preserving n).symm
  have hu := hm.integrable_comp_of_integrable (Lp.memLp u).norm.integrable_sq
  unfold energy
  erw [hem, ← integral_prod _ hi, integral_prod_symm _ hi, ← lp_square u,
    ← hm.integral_comp' (fun x => ‖u x‖ ^ 2), integral_prod _ hu, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.2] with t ht
  obtain ⟨hf, ht⟩ := ht
  refine Eq.trans (b := ‖T hf.toLp‖ ^ 2) ?_ ?_
  · rw [← lp_square]
    apply integral_congr_ae
    filter_upwards [ht] with η hη
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hη.symm
  · rw [hp, ← lp_square]
    congr 1
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    simp only [Function.comp_apply, splitLast_symm, hy]


open scoped Topology

theorem measurable_X (n : ℕ) : MeasurableSet (X n) :=
  (show IsOpen (X n) from isOpen_lt continuous_const (by fun_prop)).measurableSet

abbrev fullL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (E (n+1)))

def zeroExtension (u : L2 n) : fullL2 n :=
  ((memLp_indicator_iff_restrict (measurable_X n).nullMeasurableSet).mpr
    (Lp.memLp u)).toLp _

theorem zeroExtension_ae (u : L2 n) :
    ⇑(zeroExtension u) =ᵐ[volume] (X n).indicator u :=
  MemLp.coeFn_toLp _

def shift (z : E (n+1)) : C(E (n+1), E (n+1)) :=
  ⟨fun x => x + z, by fun_prop⟩

theorem shift_preserving (z : E (n+1)) : MeasurePreserving (shift z) volume volume :=
  measurePreserving_add_right volume z

def shifted (u : L2 n) (z : E (n+1)) : fullL2 n :=
  Lp.compMeasurePreserving (shift z) (shift_preserving z) (zeroExtension u)

theorem shifted_ae (u : L2 n) (z : E (n+1)) :
    ⇑(shifted u z) =ᵐ[volume] fun x => (X n).indicator u (x+z) :=
  (Lp.coeFn_compMeasurePreserving _ (shift_preserving z)).trans
    ((shift_preserving z).quasiMeasurePreserving.ae (zeroExtension_ae u))

theorem shifted_continuous (u : L2 n) : Continuous (shifted u) := by
  have hs : Continuous (@shift n) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  exact continuous_const.compMeasurePreservingLp hs shift_preserving (by simp)

theorem shifted_zero (u : L2 n) : shifted u 0 = zeroExtension u := by
  apply Lp.ext
  filter_upwards [shifted_ae u 0, zeroExtension_ae u] with x hx hy
  simpa [hy] using hx

def restrictL2 (v : fullL2 n) : L2 n :=
  ((Lp.memLp v).restrict (X n)).toLp _

theorem restrictL2_ae (v : fullL2 n) :
    ⇑(restrictL2 v) =ᵐ[volumeX n] ⇑v :=
  MemLp.coeFn_toLp _

theorem restrict_zeroExtension (u : L2 n) : restrictL2 (zeroExtension u) = u := by
  apply Lp.ext
  refine (restrictL2_ae _).trans ?_
  filter_upwards [ae_restrict_of_ae (s := X n) (zeroExtension_ae u),
    ae_restrict_mem (μ := volume) (measurable_X n)] with x hx h
  exact hx.trans (Set.indicator_of_mem h _)

theorem restrictL2_dist (v w : fullL2 n) :
    dist (restrictL2 v) (restrictL2 w) ≤ dist v w := by
  rw [Lp.dist_def, Lp.dist_def]
  have he := (restrictL2_ae v).sub (restrictL2_ae w)
  rw [eLpNorm_congr_ae he]
  exact ENNReal.toReal_mono (MemLp.eLpNorm_ne_top ((Lp.memLp v).sub (Lp.memLp w)))
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem tendsto_inward (u : L2 n) :
    Tendsto (fun z => restrictL2 (shifted u z)) (𝓝 0) (𝓝 u) := by
  have hc : Continuous (@restrictL2 n) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using @restrictL2_dist n)).continuous
  simpa only [Function.comp_def, shifted_zero, restrict_zeroExtension] using
    (hc.comp (shifted_continuous u)).tendsto 0


theorem integral_shifted (u : L2 n) (z : E (n+1)) (φ : E (n+1) → ℂ) :
    (∫ x, shifted u z x * φ x) = ∫ x, u x * φ (x-z) ∂volumeX n := by
  unfold volumeX euclideanVolume
  erw [← integral_indicator (measurable_X n),
    ← (shift_preserving z).integral_comp (show MeasurableEmbedding (shift z) from
      (Homeomorph.addRight z).isClosedEmbedding.measurableEmbedding)
      ((X n).indicator (fun x => u x * φ (x-z)))]
  apply integral_congr_ae
  filter_upwards [shifted_ae u z] with x hx
  rw [hx]
  change _ = (X n).indicator (fun x => u x * φ (x-z)) (x+z)
  by_cases h : x+z ∈ X n <;> simp [h]

/-- The translated weak identity is valid on the entire translated open side. -/
theorem shifted_weak {i : Fin (n+1)} {u v : L2 n} (h : weakPartial i u v)
    (z : E (n+1)) (φ : E (n+1) → ℂ) (hp : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : ∀ x ∈ tsupport φ, x + z ∈ X n) :
    (∫ x, shifted v z x * φ x) = -(∫ x, shifted u z x * coordDeriv i φ x) := by
  rw [integral_shifted, integral_shifted]
  have ht : tsupport (fun x => φ (x - z)) ⊆ X n := by
    intro x hx
    have hx' : x - z ∈ tsupport φ :=
      (Set.ext_iff.mp (tsupport_comp_eq_preimage φ (Homeomorph.subRight z)) x).mp hx
    simpa using hs _ hx'
  rw [h (fun x => φ (x - z)) (hp.comp (contDiff_id.sub contDiff_const))
    (hc.comp_homeomorph (Homeomorph.subRight z)) ht]
  simp only [coordDeriv, fderiv_comp_sub]

theorem inward_weak {i : Fin (n+1)} {u v : L2 n} (h : weakPartial i u v)
    {z : E (n+1)} (hz : 0 ≤ z (Fin.last n)) :
    weakPartial i (restrictL2 (shifted u z)) (restrictL2 (shifted v z)) := by
  intro φ hp hc hs
  have he (w : L2 n) (ψ : E (n+1) → ℂ) (ht : tsupport ψ ⊆ X n) :
      (∫ x, restrictL2 (shifted w z) x * ψ x ∂volumeX n) = ∫ x, shifted w z x * ψ x := by
    have hh : (∫ x, restrictL2 (shifted w z) x * ψ x ∂volumeX n) =
        ∫ x, shifted w z x * ψ x ∂volumeX n := by
      apply integral_congr_ae
      filter_upwards [restrictL2_ae (shifted w z)] with x hx
      rw [hx]
    rw [hh, volumeX, euclideanVolume, ← integral_indicator (measurable_X n)]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ X n
    · exact Set.indicator_of_mem hx _
    · simp [hx, image_eq_zero_of_notMem_tsupport (mt (@ht x) hx)]
  rw [he v φ hs, he u (coordDeriv i φ) ((tsupport_fderiv_apply_subset ℝ _).trans hs)]
  apply shifted_weak h z φ hp hc
  intro x hx
  exact add_pos_of_pos_of_nonneg (hs hx) hz


def normalShift (n : ℕ) (s : ℝ) : E (n+1) :=
  |s| • EuclideanSpace.single (Fin.last n) (1 : ℝ)

@[simp] theorem normalShift_last (s : ℝ) : normalShift n s (Fin.last n) = |s| := by
  simp [normalShift]

def translateH1 (u : H1 n) (s : ℝ) : H1 n :=
  ⟨(restrictL2 (shifted u.val.1 (normalShift n s)),
    fun i => restrictL2 (shifted (u.val.2 i) (normalShift n s))),
    fun i => inward_weak (u.property i) (by simp)⟩

def translateH2 (u : H2 n) (s : ℝ) : H2 n :=
  ⟨(translateH1 u.val.1 s,
    fun i j => restrictL2 (shifted (u.val.2 i j) (normalShift n s))),
    fun i j => inward_weak (u.property i j) (by simp)⟩

theorem normal_error (u : L2 n) :
    Tendsto (fun s => ‖u - restrictL2 (shifted u (normalShift n s))‖ ^ 2) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (normalShift n) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (normalShift n) := by
      unfold normalShift
      fun_prop
    simpa [normalShift] using hc.tendsto 0
  simpa [Function.comp_def] using
    (tendsto_const_nhds (x := u) |>.sub ((tendsto_inward u).comp ht)).norm.pow 2

theorem translateH1_converges (u : H1 n) :
    Tendsto (fun s => graphDistSq1 u (translateH1 u s)) (𝓝 0) (𝓝 0) := by
  simpa [graphDistSq1, translateH1] using (normal_error u.val.1).add
    (tendsto_finsetSum Finset.univ (fun i _ => normal_error (u.val.2 i)))

theorem translateH2_converges (u : H2 n) :
    Tendsto (fun s => graphDistSq2 u (translateH2 u s)) (𝓝 0) (𝓝 0) := by
  simpa [graphDistSq2, translateH2] using (translateH1_converges u.val.1).add
    (tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => normal_error (u.val.2 i j))))


open scoped Convolution

def smoothShift (z : E (n+1)) (g : E (n+1) → ℂ) (u : L2 n) : E (n+1) → ℂ :=
  (⇑(shifted u z) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g)

theorem smoothShift_smooth (z : E (n+1)) {g : E (n+1) → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (u : L2 n) :
    ContDiff ℝ ∞ (smoothShift z g u) :=
  hc.contDiff_convolution_right _ ((Lp.memLp (shifted u z)).locallyIntegrable (by norm_num)) hg

/-- A kernel supported strictly below the shift only samples interior values. -/
theorem smoothShift_derivative {z : E (n+1)} {g : E (n+1) → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : ∀ y ∈ tsupport g, y (Fin.last n) < z (Fin.last n))
    {u v : L2 n} {i : Fin (n+1)} (h : weakPartial i u v) {x : E (n+1)}
    (hx : x ∈ Xclosed n) :
    coordDeriv i (smoothShift z g u) x = smoothShift z g v x := by
  have ht : ∀ y ∈ tsupport (fun y => g (x-y)), y + z ∈ X n := by
    intro y hy
    have ha : x-y ∈ tsupport g :=
      (Set.ext_iff.mp (tsupport_comp_eq_preimage g (Homeomorph.subLeft x)) y).mp hy
    have hb : x (Fin.last n) - y (Fin.last n) < z (Fin.last n) := hs _ ha
    change 0 ≤ x (Fin.last n) at hx
    change 0 < y (Fin.last n) + z (Fin.last n)
    linarith
  have he := shifted_weak h z (fun y => g (x-y))
    (hg.comp (contDiff_const.sub contDiff_id)) (hc.comp_homeomorph (Homeomorph.subLeft x)) ht
  have hd (y : E (n+1)) : coordDeriv i (fun a => g (x-a)) y = -coordDeriv i g (x-y) := by
    unfold coordDeriv
    erw [fderiv_comp y ((hg.differentiable (by simp)) (x-y))
      (show DifferentiableAt ℝ (fun a => x-a) y by fun_prop)]
    have e : fderiv ℝ (HSub.hSub x) y = -ContinuousLinearMap.id ℝ _ := by
      simpa using (fderiv_const_sub (𝕜 := ℝ) (f := fun a => a) (x := y) x)
    simp [e]
  have hl := (Lp.memLp (shifted u z)).locallyIntegrable (by norm_num)
  simp_rw [hd, mul_neg, integral_neg, neg_neg] at he
  unfold coordDeriv smoothShift
  rw [(hc.hasFDerivAt_convolution_right _ hl (hg.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hl (hc.fderiv ℝ) (hg.continuous_fderiv (by simp))]
  exact he.symm


open P102.U2 P102.U4
abbrev kernel (n : ℕ) (r : ℝ) : E (n+1) → ℂ :=
  sobolevMollifierKernel (n+1) ℂ r

theorem kernel_inside {s r : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∀ y ∈ tsupport (kernel n r), y (Fin.last n) < normalShift n s (Fin.last n) := by
  intro y hy
  have h := sobolevMollifierKernel_support (n+1) ℂ r hr hy
  rw [Metric.mem_closedBall, dist_zero_right] at h
  rw [normalShift_last]
  exact lt_of_le_of_lt ((le_abs_self _).trans ((PiLp.norm_apply_le y _).trans h))
    (hrs.trans_le (le_abs_self _))

structure Kernel (n : ℕ) where
  f : E (n+1) → ℂ
  sm : ContDiff ℝ ∞ f
  cp : HasCompactSupport f

def bump (n : ℕ) (r : ℝ) : Kernel n :=
  ⟨kernel n r, (sobolevMollifierKernel _ ℂ r).contDiff,
    (sobolevMollifierKernel _ ℂ r).hasCompactSupport⟩

namespace Kernel
variable (g : Kernel n)

def D (i : Fin (n+1)) : Kernel n :=
  ⟨coordDeriv i g.f, (g.sm.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const,
    g.cp.fderiv_apply ℝ _⟩

def reg (u : fullL2 n) := (⇑u ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g.f)

theorem smooth (u : fullL2 n) : ContDiff ℝ ∞ (g.reg u) :=
  g.cp.contDiff_convolution_right _ ((Lp.memLp u).locallyIntegrable (by norm_num)) g.sm

theorem derivative (u : fullL2 n) (i : Fin (n+1)) :
    coordDeriv i (g.reg u) = (g.D i).reg u := by
  funext x
  have hl := (Lp.memLp u).locallyIntegrable (by norm_num)
  unfold coordDeriv reg
  rw [(g.cp.hasFDerivAt_convolution_right _ hl (g.sm.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hl (g.cp.fderiv ℝ) (g.sm.continuous_fderiv (by simp))]
  rfl

theorem young (u : fullL2 n) : MemLp (g.reg u) 2 volume ∧
    eLpNorm (g.reg u) 2 volume ≤ eLpNorm g.f 1 volume * eLpNorm u 2 volume := by
  have h := Young.young volume (p := 1) (r := 2) le_rfl (by norm_num) (by norm_num)
    (by simp) (g.sm.continuous.memLp_of_hasCompactSupport g.cp) (Lp.memLp u)
  unfold reg
  rw [← Young.integralConvolution_eq_library]
  exact ⟨h.2.1,h.2.2.1⟩

def op (u : fullL2 n) : fullL2 n := (g.young u).1.toLp _

theorem op_ae (u : fullL2 n) : ⇑(g.op u) =ᵐ[volume] g.reg u :=
  (g.young u).1.coeFn_toLp

theorem op_sub (u v : fullL2 n) : g.op (u-v) = g.op u - g.op v := by
  apply Lp.ext
  refine (g.op_ae _).trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm)
  filter_upwards [g.op_ae u, g.op_ae v] with x hu hv
  rw [Pi.sub_apply, hu, hv]
  have hi (w : fullL2 n) : Integrable (fun y => w y * g.f (x-y)) :=
    g.cp.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ)
      ((Lp.memLp w).locallyIntegrable (by norm_num)) g.sm.continuous x
  unfold reg
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_sub (hi u) (hi v)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with y hy
  erw [hy, Pi.sub_apply, sub_mul]

theorem op_continuous : Continuous g.op := by
  let C := eLpNorm g.f 1 volume
  have hc : C ≠ ⊤ := (g.sm.continuous.memLp_of_hasCompactSupport g.cp).eLpNorm_ne_top
  apply LipschitzWith.continuous (K := C.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, ← g.op_sub, dist_eq_norm, op, Lp.norm_toLp, Lp.norm_def]
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (Lp.memLp (u-v)).eLpNorm_ne_top)
    (g.young (u-v)).2
  rw [ENNReal.toReal_mul] at hn
  exact hn

def onX (u : fullL2 n) := restrictL2 (g.op u)

theorem onX_continuous : Continuous g.onX :=
  (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using @restrictL2_dist n)).continuous.comp
    g.op_continuous

theorem onX_ae (u : fullL2 n) : ⇑(g.onX u) =ᵐ[volumeX n] g.reg u :=
  (restrictL2_ae _).trans (ae_restrict_of_ae (g.op_ae u))

end Kernel

theorem bump_recovery (u : fullL2 n) :
    Tendsto (fun r => (bump n r).onX u) (𝓝[>] 0) (𝓝 (restrictL2 u)) := by
  have h := (ApproximateIdentities.lp_recovery volume (fun r => kernel n r)
    (sobolevMollifierKernel_conditions (n+1) ℂ).1 2 (by norm_num) (by simp) u (Lp.memLp u)).2
  have ht : Tendsto (fun r => (bump n r).op u) (𝓝[>] 0) (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp h
    rw [ENNReal.toReal_zero] at hh
    apply hh.congr
    intro r
    rw [Lp.dist_def, eLpNorm_congr_ae (((bump n r).op_ae u).sub (EventuallyEq.refl _ _))]
    unfold Kernel.reg
    rw [← Young.integralConvolution_eq_library]
    rfl
  exact ((LipschitzWith.of_dist_le_mul (K := 1) (by simpa using @restrictL2_dist n)).continuous.tendsto _).comp ht

namespace Kernel
variable (g : Kernel n)

theorem weak (u : fullL2 n) (i : Fin (n+1)) :
    weakPartial i (g.onX u) ((g.D i).onX u) := by
  intro φ hp hc hs
  have eq (k : Kernel n) (ψ : E (n+1) → ℂ) (ht : tsupport ψ ⊆ X n) :
      (∫ x, k.onX u x * ψ x ∂volumeX n) = ∫ x, k.reg u x * ψ x := by
    have hh : (∫ x, k.onX u x * ψ x ∂volumeX n) =
        ∫ x, k.reg u x * ψ x ∂volumeX n := by
      apply integral_congr_ae
      filter_upwards [k.onX_ae u] with x hx
      rw [hx]
    rw [hh, volumeX, euclideanVolume, ← integral_indicator (measurable_X n)]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ X n
    · exact Set.indicator_of_mem hx _
    · simp [hx, image_eq_zero_of_notMem_tsupport (mt (@ht x) hx)]
  rw [eq _ φ hs, eq g (coordDeriv i φ) ((tsupport_fderiv_apply_subset ℝ _).trans hs),
    ← g.derivative]
  have hi (k : Kernel n) (ψ : E (n+1) → ℂ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
      Integrable (fun x => k.reg u x * ψ x) :=
    ((k.smooth u).continuous.mul hψ).integrable_of_hasCompactSupport (hk.mul_left)
  have h1 := hi (g.D i) φ hp.continuous hc
  rw [← g.derivative] at h1
  have h2 := hi g (coordDeriv i φ)
    ((hp.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  rw [← neg_eq_iff_eq_neg, eq_comm]
  exact (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2
    (hi g φ hp.continuous hc) (fun x _ => (g.smooth u).differentiable (by simp) x)
      (fun x _ => hp.differentiable (by simp) x))

def jet1 (u : fullL2 n) : H1 n :=
  ⟨(g.onX u, fun i => (g.D i).onX u), g.weak u⟩

def jet2 (u : fullL2 n) : H2 n :=
  ⟨(g.jet1 u, fun i j => ((g.D j).D i).onX u), fun i j => (g.D j).weak u i⟩

theorem jet_rep (u : fullL2 n) : representsH2 (g.jet2 u) (g.reg u) := by
  refine ⟨⟨g.onX_ae u, fun i => ?_⟩, fun i j => ?_⟩
  · rw [g.derivative]
    exact (g.D i).onX_ae u
  · rw [g.derivative, (g.D j).derivative]
    exact ((g.D j).D i).onX_ae u

/-- Once the kernel is fixed, compact approximation of the L² input suffices
for simultaneous approximation of all derivatives of the convolution. -/
theorem compact_near (u : fullL2 n) {P : fullL2 n → Prop} (h : ∀ᶠ w in 𝓝 u, P w) :
    ∃ w, P w ∧ compactSmoothUpTo (g.reg w) ∧ HasCompactSupport (g.reg w) := by
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨f, hc, hf, _, hm⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by simp) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  let w := hm.toLp f
  refine ⟨w, he ?_, ?_⟩
  · rw [dist_comm, Lp.dist_def, eLpNorm_congr_ae
      ((EventuallyEq.refl _ (⇑u)).sub hm.coeFn_toLp)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_lt
      (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)
  · have hcp : HasCompactSupport (g.reg w) := by
      unfold reg w
      rw [convolution_congr _ hm.coeFn_toLp (EventuallyEq.refl _ _)]
      exact hc.convolution _ g.cp
    exact ⟨⟨(g.smooth w).contDiffOn, tsupport _, hcp, fun _ _ h' => image_eq_zero_of_notMem_tsupport h'⟩, hcp⟩

theorem jet1_continuous : Continuous g.jet1 :=
  (g.onX_continuous.prodMk (continuous_pi fun i => (g.D i).onX_continuous)).subtype_mk _

theorem jet2_continuous : Continuous g.jet2 :=
  (g.jet1_continuous.prodMk
    (continuous_pi fun i => continuous_pi fun j => ((g.D j).D i).onX_continuous)).subtype_mk _

end Kernel

theorem Kernel.onX_D (g : Kernel n) {z : E (n+1)}
    (hs : ∀ y ∈ tsupport g.f, y (Fin.last n) < z (Fin.last n))
    {i : Fin (n+1)} {u v : L2 n} (h : weakPartial i u v) :
    (g.D i).onX (shifted u z) = g.onX (shifted v z) := by
  apply Lp.ext
  refine ((g.D i).onX_ae _).trans (EventuallyEq.trans ?_ (g.onX_ae _).symm)
  rw [← g.derivative]
  filter_upwards [ae_restrict_mem (μ := volume) (measurable_X n)] with x hx
  exact smoothShift_derivative g.sm g.cp hs h (show 0 ≤ x (Fin.last n) from le_of_lt hx)

theorem bump_jet1 (u : H1 n) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r => (bump n r).jet1 (shifted u.val.1 (normalShift n s)))
      (𝓝[>] 0) (𝓝 (translateH1 u s)) := by
  apply tendsto_subtype_rng.mpr
  refine (bump_recovery _).prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  apply (bump_recovery (shifted (u.val.2 i) (normalShift n s))).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with r hr hrs
  exact ((bump n r).onX_D (kernel_inside hr hrs) (u.property i)).symm

theorem bump_jet2 (u : H2 n) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r => (bump n r).jet2 (shifted u.val.1.val.1 (normalShift n s)))
      (𝓝[>] 0) (𝓝 (translateH2 u s)) := by
  apply tendsto_subtype_rng.mpr
  refine (bump_jet1 u.val.1 hs).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)
  apply (bump_recovery (shifted (u.val.2 i j) (normalShift n s))).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with r hr hrs
  have hk := kernel_inside (n := n) hr hrs
  have hk' : ∀ y ∈ tsupport ((bump n r).D j).f, y (Fin.last n) < normalShift n s (Fin.last n) :=
    fun y hy => hk y (tsupport_fderiv_apply_subset ℝ _ hy)
  exact (((bump n r).D j).onX_D hk' (u.val.1.property i) |>.trans
    (((bump n r).onX_D hk (u.property j i)).trans
      (congrArg (fun w => (bump n r).onX (shifted w (normalShift n s))) (mixed_symm u j i)))).symm

theorem graphDistSq1_continuous (u : H1 n) : Continuous (graphDistSq1 u) := by
  unfold graphDistSq1
  fun_prop

theorem graphDistSq2_continuous (u : H2 n) : Continuous (graphDistSq2 u) := by
  unfold graphDistSq2 graphDistSq1
  fun_prop

theorem densityH1 : Expected.densityH1 := by
  intro n u ε hε
  obtain ⟨s, hs, he⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((translateH1_converges u).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  obtain ⟨r, hr⟩ := (((graphDistSq1_continuous u).tendsto _ |>.comp (bump_jet1 u hs)).eventually
    (gt_mem_nhds he)).exists
  obtain ⟨w, hw, hc, _⟩ := (bump n r).compact_near (shifted u.val.1 (normalShift n s))
    (((graphDistSq1_continuous u).comp (bump n r).jet1_continuous).continuousAt.eventually
      (gt_mem_nhds hr))
  exact ⟨_, _, hc, ((bump n r).jet_rep w).1, hw⟩

theorem densityH2 : Expected.densityH2 := by
  intro n u ε hε
  obtain ⟨s, hs, he⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((translateH2_converges u).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  obtain ⟨r, hr⟩ := (((graphDistSq2_continuous u).tendsto _ |>.comp (bump_jet2 u hs)).eventually
    (gt_mem_nhds he)).exists
  obtain ⟨w, hw, hc, _⟩ := (bump n r).compact_near (shifted u.val.1.val.1 (normalShift n s))
    (((graphDistSq2_continuous u).comp (bump n r).jet2_continuous).continuousAt.eventually
      (gt_mem_nhds hr))
  exact ⟨_, _, hc, (bump n r).jet_rep w, hw⟩


section Product
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

open P102.Trace (MemLp_sections eLpNorm_section_profile)

def sectionLp (μ : Measure α) (f : α × β → ℂ) (y : β) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp (fun x => f (x,y)) 2 μ then h.toLp _ else 0

theorem sectionLp_ae {f : α × β → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, ⇑(sectionLp μ f y) =ᵐ[μ] fun x => f (x,y) := by
  filter_upwards [MemLp_sections (by norm_num) (by simp) hf] with y hy
  rw [sectionLp, dite_eq_left hy]
  exact hy.coeFn_toLp

/-- A subsequence converges in the section L² norm outside a single null set. -/
theorem subseq_sections {f : ℕ → α × β → ℂ} {g : α × β → ℂ}
    (hf : ∀ j, MemLp (f j) 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (h : Tendsto (fun j => eLpNorm (f j - g) 2 (μ.prod ν)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ y ∂ν,
      Tendsto (fun j => sectionLp μ (f (σ j)) y) atTop (𝓝 (sectionLp μ g y)) := by
  let d := fun (j : ℕ) (y : β) =>
    (eLpNorm (fun x => (f j - g) (x,y)) 2 μ).toReal
  have hd : TendstoInMeasure ν d atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    simp only [sub_zero]
    exact h.congr fun j => (eLpNorm_section_profile (by norm_num) (by simp)
      ((hf j).sub hg)).symm
  obtain ⟨σ,hσ,ht⟩ := hd.exists_seq_tendsto_ae
  refine ⟨σ,hσ,?_⟩
  filter_upwards [ht, sectionLp_ae hg, ae_all_iff.mpr fun j => sectionLp_ae (hf j)]
    with y hy hgy hfy
  rw [tendsto_iff_dist_tendsto_zero]
  apply hy.congr
  intro j
  rw [Lp.dist_def, eLpNorm_congr_ae ((hfy (σ j)).sub hgy)]
  rfl

end Product

abbrev Freq (n : ℕ) := Lp ℂ 2 ((volume : Measure (E n)).prod halfLine)

def phys (u : L2 n) (p : E n × ℝ) := u (point p.1 p.2)

theorem phys_preserving (n : ℕ) :
    MeasurePreserving (fun p : E n × ℝ => point p.1 p.2)
      (volume.prod halfLine) (volumeX n) := by
  have h := (splitLast_preserving n).symm.comp
    (Measure.measurePreserving_swap (μ := volume) (ν := halfLine))
  simpa [Function.comp_def, splitLast_symm] using h

theorem phys_mem (u : L2 n) : MemLp (phys u) 2 (volume.prod halfLine) :=
  (Lp.memLp u).comp_measurePreserving (phys_preserving n)

def relation (T : ySpace n ≃L[ℂ] ySpace n) (u : L2 n) (v : Freq n) : Prop :=
  ∀ᵐ t ∂halfLine, T (sectionLp volume (phys u) t) = sectionLp volume v t

theorem relation.toTransform {T : ySpace n ≃L[ℂ] ySpace n} {u : L2 n} {v : Freq n}
    (h : relation T u v) : hasYTransform T u (Function.curry v) := by
  refine ⟨Lp.memLp v, ?_⟩
  filter_upwards [h, sectionLp_ae (Lp.memLp v),
    P102.Trace.MemLp_sections (by norm_num) (by simp) (phys_mem u)] with t ht hv hu
  refine ⟨hu, ?_⟩
  rw [sectionLp, dite_eq_left hu] at ht
  exact ht ▸ hv


theorem right_ae {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α × β → Prop} (h : ∀ᵐ x ∂μ.prod ν, p x) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x,y) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

variable {T : ySpace n ≃L[ℂ] ySpace n}

theorem relation.sub {u u' : L2 n} {v v' : Freq n} (h : relation T u v)
    (h' : relation T u' v') : relation T (u-u') (v-v') := by
  have hs : phys (u-u') =ᵐ[volume.prod halfLine] phys u - phys u' :=
    (phys_preserving n).quasiMeasurePreserving.ae (Lp.coeFn_sub u u')
  filter_upwards [h, h', right_ae hs, right_ae (Lp.coeFn_sub v v'),
    sectionLp_ae (phys_mem u), sectionLp_ae (phys_mem u'), sectionLp_ae (phys_mem (u-u')),
    sectionLp_ae (Lp.memLp v), sectionLp_ae (Lp.memLp v'), sectionLp_ae (Lp.memLp (v-v'))]
    with t ht ht' ha hb hu hu' hd hv hv' he
  have eq : sectionLp volume (phys (u-u')) t =
      sectionLp volume (phys u) t - sectionLp volume (phys u') t := by
    apply Lp.ext
    exact hd.trans (EventuallyEq.trans ha ((hu.sub hu').symm.trans (Lp.coeFn_sub _ _).symm))
  rw [eq, map_sub, ht, ht']
  apply Lp.ext
  exact (Lp.coeFn_sub _ _).trans ((hv.sub hv').trans (EventuallyEq.trans (EventuallyEq.symm hb) he.symm))

def normalized (T : ySpace n ≃L[ℂ] ySpace n) : Prop :=
  ∀ u, ‖T u‖ ^ 2 = (2 * Real.pi)^n * ‖u‖ ^ 2

theorem relation.dist_eq (hp : normalized T) {u u' : L2 n} {v v' : Freq n}
    (h : relation T u v) (h' : relation T u' v') :
    dist v v' = Real.sqrt ((2 * Real.pi)^n) * dist u u' := by
  have he := (zero_moment hp (h.sub h').toTransform).2
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (by positivity) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), ← he, ← lp_square]
  rw [integral_prod _ (Lp.memLp (v-v')).norm.integrable_sq]
  simp [energy, moment]

theorem relation.limit {u : ℕ → L2 n} {v : ℕ → Freq n} {a : L2 n} {b : Freq n}
    (h : ∀ j, relation T (u j) (v j))
    (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto v atTop (𝓝 b)) : relation T a b := by
  have he := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ha
  have ht : Tendsto (fun j => eLpNorm (phys (u j) - phys a) 2 (volume.prod halfLine))
      atTop (𝓝 0) := by
    apply he.congr
    intro j
    exact (eLpNorm_comp_measurePreserving
      ((Lp.memLp (u j)).sub (Lp.memLp a)).aestronglyMeasurable (phys_preserving n)).symm
  obtain ⟨σ,hσ,hs⟩ := subseq_sections (fun j => phys_mem (u j)) (phys_mem a) ht
  obtain ⟨τ,hτ,hr⟩ := subseq_sections (fun j => Lp.memLp (v (σ j))) (Lp.memLp b)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (hb.comp hσ.tendsto_atTop))
  filter_upwards [hs, hr, ae_all_iff.mpr h] with t hu hv ht'
  exact tendsto_nhds_unique_of_eventuallyEq
    ((T.continuous.tendsto _).comp (hu.comp hτ.tendsto_atTop)) hv
    (Eventually.of_forall fun j => ht' _)

theorem relation.integrable (hp : normalized T) (ha : isYTransform T)
    (u : L2 n) (hi : Integrable (phys u) (volume.prod halfLine)) :
    ∃ v, relation T u v := by
  let F := fun p : E n × ℝ => fourier (fun y => phys u (y,p.2)) p.1
  have hsm : StronglyMeasurable F := by
    have hm : Measurable (phys u) := (Lp.stronglyMeasurable u).measurable.comp
      (phys_preserving n).measurable
    unfold F fourier euclideanVolume dot
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  have ht : ∀ᵐ t ∂halfLine,
      ⇑(T (sectionLp volume (phys u) t)) =ᵐ[volume] fun η => F (η,t) := by
    filter_upwards [P102.Trace.MemLp_sections (by norm_num) (by simp) (phys_mem u),
      hi.prod_left_ae] with t h ht
    rw [sectionLp, dite_eq_left h]
    exact ha _ h ht
  have hf : MemLp F 2 (volume.prod halfLine) := by
    rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
    apply (integrable_prod_iff' (hsm.norm.pow 2).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ht] with t he
      exact ((Lp.memLp _).ae_eq he).norm.integrable_sq
    · refine ((phys_mem u).norm.integrable_sq.integral_prod_right.const_mul
        ((2 * Real.pi)^n)).congr ?_
      filter_upwards [ht, sectionLp_ae (phys_mem u)] with t he hu
      have H := hp (sectionLp volume (phys u) t)
      rw [← lp_square, ← lp_square] at H
      refine Eq.trans (b := (2 * Real.pi)^n *
        ∫ x, ‖sectionLp volume (phys u) t x‖ ^ 2) ?_ (H.symm.trans ?_)
      · congr 1
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        simp [hx]
      · apply integral_congr_ae
        filter_upwards [he] with x hx
        simp [hx]
  refine ⟨hf.toLp _, ?_⟩
  filter_upwards [ht, sectionLp_ae (Lp.memLp (hf.toLp _)), right_ae hf.coeFn_toLp]
    with t he hv heq
  exact Lp.ext (he.trans (hv.trans heq).symm)

theorem relation.tendsto (hp : normalized T) {u : ℕ → L2 n} {v : ℕ → Freq n}
    {a : L2 n} {b : Freq n} (h : ∀ j, relation T (u j) (v j)) (h' : relation T a b)
    (ha : Tendsto u atTop (𝓝 a)) : Tendsto v atTop (𝓝 b) := by
  rw [tendsto_iff_dist_tendsto_zero] at ha ⊢
  simpa only [fun j => relation.dist_eq hp (h j) h', mul_zero] using
    ha.const_mul (Real.sqrt ((2 * Real.pi)^n))

theorem exists_relation (hp : normalized T) (ha : isYTransform T) (u : L2 n) :
    ∃ v, relation T u v := by
  have hc : u ∈ closure {a : L2 n | Integrable (phys a) (volume.prod halfLine)} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨f, hcp, hf, hcont, hm⟩ :=
      (Lp.memLp (zeroExtension u)).exists_hasCompactSupport_eLpNorm_sub_le
        (by simp) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    let w := hm.toLp f
    refine ⟨restrictL2 w, ?_, ?_⟩
    · have hwi : Integrable (⇑(restrictL2 w)) (volumeX n) :=
        (hcont.integrable_of_hasCompactSupport (μ := volume) hcp).restrict.congr
          ((restrictL2_ae w).trans (ae_restrict_of_ae hm.coeFn_toLp)).symm
      exact (phys_preserving n).integrable_comp_of_integrable hwi
    · apply lt_of_le_of_lt (b := dist (zeroExtension u) w)
      · simpa only [restrict_zeroExtension] using restrictL2_dist (zeroExtension u) w
      rw [Lp.dist_def, eLpNorm_congr_ae
        ((EventuallyEq.refl _ (⇑(zeroExtension u))).sub hm.coeFn_toLp)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_lt
        (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)
  obtain ⟨a,hi,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose b hb using fun j => relation.integrable hp ha (a j) (hi j)
  have hbc : CauchySeq b := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp_rw [fun i j => relation.dist_eq hp (hb i) (hb j)]
    simpa using (cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq).const_mul
      (Real.sqrt ((2 * Real.pi)^n))
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hbc
  exact ⟨v, relation.limit hb ht hv⟩

def testPair (i : Fin (n+1)) (w : L2 n × L2 n) : Prop :=
  ∃ f : E (n+1) → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ⇑w.1 =ᵐ[volumeX n] f ∧ ⇑w.2 =ᵐ[volumeX n] coordDeriv i f

/-- The same approximation works for just one weak derivative. -/
theorem weakPair_approx {i : Fin (n+1)} {u v : L2 n} (h : weakPartial i u v) :
    ∃ w : ℕ → L2 n × L2 n, (∀ j, testPair i (w j)) ∧ Tendsto w atTop (𝓝 (u,v)) := by
  refine (mem_closure_iff_seq_limit (s := {w | testPair i w}) (a := (u,v))).mp ?_
  apply mem_closure_iff.mpr
  intro U ho huv
  obtain ⟨s,hs,he⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((((tendsto_inward u).prodMk_nhds (tendsto_inward v)).comp
      (show Tendsto (normalShift n) (𝓝 0) (𝓝 0) from by
        have hc : Continuous (normalShift n) := by unfold normalShift; fun_prop
        simpa [normalShift] using hc.tendsto 0)).mono_left nhdsWithin_le_nhds |>.eventually
      (ho.mem_nhds huv))).exists
  let z := normalShift n s
  obtain ⟨r,⟨hr,hrs⟩,hr'⟩ := (((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < s from hs)))).and
    (((bump_recovery (shifted u z)).prodMk_nhds (bump_recovery (shifted v z))).eventually
      (ho.mem_nhds he))).exists
  let g := bump n r
  have hnear : ∀ᶠ w in 𝓝 (shifted u z), (g.onX w, (g.D i).onX w) ∈ U := by
    apply (g.onX_continuous.prodMk (g.D i).onX_continuous).continuousAt.eventually
    apply ho.mem_nhds
    change (g.onX (shifted u z), (g.D i).onX (shifted u z)) ∈ U
    rw [g.onX_D (kernel_inside hr hrs) h]
    exact hr'
  obtain ⟨w, hw, _, hc⟩ := g.compact_near (shifted u z) hnear
  exact ⟨_,hw,g.reg w,g.smooth w,hc,g.onX_ae w,by rw [g.derivative]; exact (g.D i).onX_ae w⟩

@[simp] theorem point_last (y : E n) (t : ℝ) : point y t (Fin.last n) = t :=
  Fin.append_right (fun i => y i) (fun _ : Fin 1 => t) 0

@[simp] theorem point_cast (y : E n) (t : ℝ) (i : Fin n) : point y t i.castSucc = y i :=
  Fin.append_left (fun i => y i) (fun _ : Fin 1 => t) i

def phase (η : E n) (x : E (n+1)) :=
  Complex.exp (-Complex.I * (dot (point η 0) x : ℂ))

def wave (η : E n) (φ : ℝ → ℂ) (x : E (n+1)) :=
  phase η x * φ (x (Fin.last n))

def factor (η : E n) (i : Fin (n+1)) : ℂ := Complex.I * (point η 0 i : ℂ)

def normal (n : ℕ) (i : Fin (n+1)) : ℂ := if i = Fin.last n then 1 else 0

theorem phase_point (η y : E n) (t : ℝ) :
    phase η (point y t) = Complex.exp (-Complex.I * (dot y η : ℂ)) := by
  have he : dot (point η 0) (point y t) = dot y η := by
    unfold dot
    rw [real_inner_comm, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp
  rw [phase, he]

theorem wave_smooth (η : E n) {φ : ℝ → ℂ} (hp : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (wave η φ) := by
  let L : E (n+1) →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ (point η 0))
  have hL : ContDiff ℝ ∞ L := L.contDiff
  change ContDiff ℝ ∞ (fun x : E (n+1) => Complex.exp (-Complex.I * L x) * φ (x (Fin.last n)))
  fun_prop

theorem wave_diff (η : E n) {φ : ℝ → ℂ} (hp : ContDiff ℝ ∞ φ)
    (i : Fin (n+1)) (x : E (n+1)) :
    coordDeriv i (wave η φ) x =
      -(factor η i * wave η φ x) + normal n i * wave η (deriv φ) x := by
  let L : E (n+1) →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ (point η 0))
  let R : E (n+1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) (Fin.last n)
  have h₁ := ((L.hasFDerivAt (x := x)).const_smul (-Complex.I)).cexp
  have h₂ := (((hp.differentiable (by simp)) (R x)).hasFDerivAt).comp x R.hasFDerivAt
  have hd := (h₁.mul h₂).fderiv
  unfold coordDeriv
  change fderiv ℝ (fun y => Complex.exp (-Complex.I • L y) * (φ ∘ R) y) x _ = _
  erw [hd]
  have hl : L (EuclideanSpace.single i 1) = (point η 0 i : ℂ) := by
    change ((inner ℝ (point η 0) (EuclideanSpace.single i 1) : ℝ) : ℂ) = _
    simp [EuclideanSpace.inner_single_right]
  have hr : R (EuclideanSpace.single i 1) = if i = Fin.last n then 1 else 0 := by
    simp [R, PiLp.single_apply, eq_comm]
  change _ = -(factor η i * (Complex.exp (-Complex.I * L x) * φ (R x))) +
    normal n i * (Complex.exp (-Complex.I * L x) * deriv φ (R x))
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, hl, hr]
  by_cases hi : i = Fin.last n <;> simp [hi, normal, factor, smul_eq_mul]
  ring

theorem wave_integral (η : E n) {φ : ℝ → ℂ} (hp : Continuous φ)
    (hs : tsupport φ ⊆ Set.Ioi 0) {f : E (n+1) → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    (∫ x, f x * wave η φ x) = ∫ t, tangentialFourier f η t * φ t ∂halfLine := by
  have hm := (splitLast_preserving n).symm
  have hi : Integrable (fun x => f x * wave η φ x) (volumeX n) := by
    unfold volumeX euclideanVolume
    apply Integrable.restrict
    exact (hf.mul (by unfold wave phase dot; fun_prop)).integrable_of_hasCompactSupport hc.mul_right
  calc
    _ = ∫ x, f x * wave η φ x ∂volumeX n := by
      unfold volumeX euclideanVolume
      rw [← integral_indicator (measurable_X n)]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ X n
      · rw [Set.indicator_of_mem hx]
      · have hz : φ (x (Fin.last n)) = 0 := image_eq_zero_of_notMem_tsupport (mt (@hs _) hx)
        simp [hx, wave, hz]
    _ = _ := by
      erw [← hm.integral_comp' (fun x => f x * wave η φ x), integral_prod _
        (hm.integrable_comp_of_integrable hi)]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [tangentialFourier, fourier, euclideanVolume, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [Function.comp_apply, splitLast_symm, wave, phase_point, point_last]
      ring

def timePair (f φ : ℝ → ℂ) : ℂ := ∫ t, f t * φ t ∂halfLine

def sliceIdentity (η : E n) (i : Fin (n+1)) (f g : ℝ → ℂ) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi 0 →
    timePair g φ = factor η i * timePair f φ - normal n i * timePair f (deriv φ)

theorem smooth_identity {f : E (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (η : E n) (i : Fin (n+1)) :
    sliceIdentity η i (tangentialFourier f η) (tangentialFourier (coordDeriv i f) η) := by
  intro φ hp hk hs
  have hd : Continuous (coordDeriv i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (coordDeriv i f) := hc.fderiv_apply ℝ _
  have hw := wave_smooth η hp
  have hwd : Continuous (coordDeriv i (wave η φ)) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ := hp.continuous_deriv (by simp)
  have hw' : Continuous (wave η (deriv φ)) := by unfold wave phase dot; fun_prop
  have hi : Integrable (fun x => f x * wave η φ x) :=
    (hf.continuous.mul hw.continuous).integrable_of_hasCompactSupport hc.mul_right
  have hi' : Integrable (fun x => f x * wave η (deriv φ) x) :=
    (hf.continuous.mul hw').integrable_of_hasCompactSupport hc.mul_right
  have ib : (∫ x, f x * coordDeriv i (wave η φ) x) =
      -(∫ x, coordDeriv i f x * wave η φ x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hd.mul hw.continuous).integrable_of_hasCompactSupport hdc.mul_right)
      ((hf.continuous.mul hwd).integrable_of_hasCompactSupport hc.mul_right)
      hi (fun x _ => hf.differentiable (by simp) x) (fun x _ => hw.differentiable (by simp) x)
  unfold timePair
  rw [← wave_integral η hp.continuous hs hd hdc,
    ← wave_integral η hp.continuous hs hf.continuous hc,
    ← wave_integral η hdφ (tsupport_deriv_subset.trans hs) hf.continuous hc]
  apply neg_injective
  rw [← ib, neg_sub, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi'.const_mul _) (hi.const_mul _)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [wave_diff η hp]
  ring

theorem timePair_congr {f g : ℝ → ℂ} (h : f =ᵐ[halfLine] g) (φ : ℝ → ℂ) :
    timePair f φ = timePair g φ := by
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

theorem sliceIdentity.congr {η : E n} {i : Fin (n+1)} {f g f' g' : ℝ → ℂ}
    (h : sliceIdentity η i f g) (hf : f =ᵐ[halfLine] f') (hg : g =ᵐ[halfLine] g') :
    sliceIdentity η i f' g' := by
  intro φ hp hc hs
  rw [← timePair_congr hg, ← timePair_congr hf, ← timePair_congr hf]
  exact h φ hp hc hs

abbrev timeL2 := Lp ℂ 2 halfLine

theorem timePair_continuous {φ : ℝ → ℂ} (h : MemLp φ 2 halfLine) :
    Continuous (fun f : timeL2 => timePair f φ) := by
  let B := (ContinuousLinearMap.mul ℂ ℂ).lpPairing halfLine 2 2
  apply (B.flip h.toLp).continuous.congr
  intro f
  change B f h.toLp = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht]
  rfl

theorem sliceIdentity.limit {η : E n} {i : Fin (n+1)} {f g : ℕ → timeL2}
    {a b : timeL2} (h : ∀ j, sliceIdentity η i (f j) (g j))
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) : sliceIdentity η i a b := by
  intro φ hp hc hs
  have h1 := timePair_continuous (φ := φ) (hp.continuous.memLp_of_hasCompactSupport hc)
  have h2 := timePair_continuous (φ := deriv φ)
    ((hp.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv)
  exact tendsto_nhds_unique_of_eventuallyEq ((h1.tendsto _).comp hb)
    ((((h1.tendsto _).comp ha).const_mul _).sub (((h2.tendsto _).comp ha).const_mul _))
    (Eventually.of_forall fun j => h j φ hp hc hs)

theorem relation.formula (ha : isYTransform T) {u : L2 n} {v : Freq n}
    (h : relation T u v) {f : E (n+1) → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (he : ⇑u =ᵐ[volumeX n] f) :
    ∀ᵐ η, (fun t => v (η,t)) =ᵐ[halfLine] tangentialFourier f η := by
  have hi : Integrable (phys u) (volume.prod halfLine) :=
    (phys_preserving n).integrable_comp_of_integrable
      ((hf.integrable_of_hasCompactSupport (μ := volume) hc).restrict.congr he.symm)
  have ht : ∀ᵐ t ∂halfLine, ∀ᵐ η, v (η,t) = tangentialFourier f η t := by
    filter_upwards [h.toTransform.2, hi.prod_left_ae,
      right_ae ((phys_preserving n).quasiMeasurePreserving.ae he)] with t h₁ h₂ h₃
    obtain ⟨hm, hv⟩ := h₁
    refine EventuallyEq.trans hv.symm ((ha _ hm h₂).trans ?_)
    filter_upwards [] with η
    apply integral_congr_ae
    filter_upwards [h₃] with y hy
    exact congrArg (_ * ·) hy
  have hsm : StronglyMeasurable (fun p : ℝ × E n => tangentialFourier f p.2 p.1) := by
    have hm : Measurable (fun p : E n × ℝ => f (point p.1 p.2)) :=
      hf.measurable.comp (phys_preserving n).measurable
    unfold tangentialFourier fourier euclideanVolume dot
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    exact (by fun_prop : Measurable (fun p : (ℝ × E n) × E n =>
      Complex.exp (-Complex.I * (inner ℝ p.2 p.1.2 : ℂ)))).mul
      (hm.comp (measurable_snd.prodMk (measurable_fst.fst)))
  exact right_ae ((Measure.ae_prod_iff_ae_ae
    (((Lp.stronglyMeasurable v).comp_measurable measurable_swap).measurableSet_eq_fun hsm)).mpr ht)

def timeFn (v : Freq n) (p : ℝ × E n) := v (p.2,p.1)

theorem time_mem (v : Freq n) : MemLp (timeFn v) 2 (halfLine.prod volume) :=
  (Lp.memLp v).comp_measurePreserving Measure.measurePreserving_swap

theorem time_subseq {v : ℕ → Freq n} {b : Freq n} (h : Tendsto v atTop (𝓝 b)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ η,
      Tendsto (fun j => sectionLp halfLine (timeFn (v (σ j))) η) atTop
        (𝓝 (sectionLp halfLine (timeFn b) η)) := by
  apply subseq_sections (fun j => time_mem (v j)) (time_mem b)
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp h).congr
  intro j
  exact (eLpNorm_comp_measurePreserving
    ((Lp.memLp (v j)).sub (Lp.memLp b)).aestronglyMeasurable
      Measure.measurePreserving_swap).symm

/-- Choose the subsequences before testing, so the exceptional frequency set
is independent of the test function. -/
theorem weak_slices (hp : normalized T) (ha : isYTransform T)
    (A : L2 n → Freq n) (hA : ∀ u, relation T u (A u))
    {i : Fin (n+1)} {u v : L2 n} (h : weakPartial i u v) :
    ∀ᵐ η, sliceIdentity η i (fun t => A u (η,t)) (fun t => A v (η,t)) := by
  obtain ⟨w,hw,ht⟩ := weakPair_approx h
  let U := fun j => A (w j).1
  let V := fun j => A (w j).2
  have hU : Tendsto U atTop (𝓝 (A u)) :=
    relation.tendsto hp (fun j => hA (w j).1) (hA u) ((continuous_fst.tendsto _).comp ht)
  have hV : Tendsto V atTop (𝓝 (A v)) :=
    relation.tendsto hp (fun j => hA (w j).2) (hA v) ((continuous_snd.tendsto _).comp ht)
  have hw' (j : ℕ) : ∀ᵐ η, sliceIdentity η i (sectionLp halfLine (timeFn (U j)) η)
      (sectionLp halfLine (timeFn (V j)) η) := by
    obtain ⟨f,hf,hc,he,hd⟩ := hw j
    have hd' : Continuous (coordDeriv i f) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    filter_upwards [(hA _).formula ha hf.continuous hc he,
      (hA _).formula ha hd' (hc.fderiv_apply ℝ _) hd,
      sectionLp_ae (time_mem (U j)), sectionLp_ae (time_mem (V j))]
      with η h₁ h₂ h₃ h₄
    exact (smooth_identity hf hc η i).congr (h₃.trans h₁).symm (h₄.trans h₂).symm
  obtain ⟨σ,hσ,hs⟩ := time_subseq hU
  obtain ⟨τ,hτ,hr⟩ := time_subseq (hV.comp hσ.tendsto_atTop)
  filter_upwards [hs,hr,ae_all_iff.mpr hw',sectionLp_ae (time_mem (A u)),
    sectionLp_ae (time_mem (A v))] with η hu hv hwη hua hva
  exact (sliceIdentity.limit (fun j => hwη (σ (τ j))) (hu.comp hτ.tendsto_atTop) hv).congr hua hva

theorem sliceIdentity.horizontal {η : E n} {i : Fin n} {f g : ℝ → ℂ}
    (h : sliceIdentity η i.castSucc f g) (hf : MemLp f 2 halfLine) (hg : MemLp g 2 halfLine) :
    g =ᵐ[halfLine] fun t => Complex.I * (η i : ℂ) * f t := by
  let c := Complex.I * (η i : ℂ)
  let d := fun t => c * f t
  have hd : MemLp d 2 halfLine := hf.const_mul c
  have hl := (hg.sub hd).locallyIntegrable (by norm_num)
  have ho : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have he : ∀ᵐ t ∂halfLine, t ∈ Set.Ioi 0 → (g - d) t = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hl.locallyIntegrableOn _)
    intro ψ hψ hc hs
    let φ := Complex.ofRealCLM ∘ ψ
    have hp : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hψ
    have ht : tsupport φ ⊆ tsupport ψ := tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) _
    have hk : HasCompactSupport φ := hc.of_isClosed_subset (isClosed_tsupport _) ht
    have hm : MemLp φ 2 halfLine := hp.continuous.memLp_of_hasCompactSupport hk
    have eq := h φ hp hk (ht.trans hs)
    have e : timePair g φ = timePair d φ := by
      rw [eq]
      simp only [normal, Fin.castSucc_ne_last, if_false, zero_mul, integral_zero, sub_zero, factor,
        point_cast, timePair, d, c, ← integral_const_mul, mul_assoc]
    unfold timePair at e
    have hh := sub_eq_zero.mpr e
    erw [← integral_sub (hg.integrable_mul hm) (hd.integrable_mul hm)] at hh
    refine Eq.trans (integral_congr_ae ?_) hh
    filter_upwards [] with x
    simp [φ, Complex.real_smul, mul_sub, mul_comm]
  filter_upwards [he, ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx hx'
  exact sub_eq_zero.mp (hx hx')

theorem sliceIdentity.vertical {η : E n} {f g : ℝ → ℂ}
    (h : sliceIdentity η (Fin.last n) f g) (hf : MemLp f 2 halfLine) (hg : MemLp g 2 halfLine) :
    weakTime f g := by
  refine ⟨hf,hg,?_⟩
  intro φ hp hc hs
  simpa [normal, factor, timePair] using h φ hp hc hs

set_option maxHeartbeats 800000 in
theorem fourierEstimates : Expected.fourierEstimates := by
  apply fourierEstimates_of_slices
  intro n
  obtain ⟨T, ha, hp⟩ := exists_yTransform n
  choose A hA using exists_relation hp ha
  have hm (u : L2 n) : ∀ᵐ η, MemLp (fun t => A u (η,t)) 2 halfLine :=
    P102.Trace.MemLp_sections (by norm_num) (by simp) (time_mem (A u))
  refine ⟨⟨T, ha, fun u => Function.curry (A u), fun u => (hA u).toTransform,
    fun u => (zero_moment hp (hA u).toTransform).1,
    fun u => (zero_moment hp (hA u).toTransform).2, ?_, ?_⟩⟩
  · intro i u v h
    filter_upwards [weak_slices hp ha A hA h, hm u, hm v] with η he hu hv
    exact he.horizontal hu hv
  · intro u v h
    filter_upwards [weak_slices hp ha A hA h, hm u, hm v] with η he hu hv
    exact he.vertical hu hv

end JointExpansions.AN19.Flat

