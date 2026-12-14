import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InteriorSupEstimate
import MathGenome.Internal.FourierSobolev.P102.U4.TestSpace
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section

open Set Filter Metric MeasureTheory Topology
open scoped ContDiff ENNReal BigOperators

namespace Geo0701
open P102.U4

private def directionalWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : List E → E → ℝ
  | [] => f
  | v :: w => fun x => fderiv ℝ (directionalWord f w) x v

private theorem directionalWord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (w : List E) :
    ContDiff ℝ ∞ (directionalWord f w) := by
  induction w with
  | nil => exact hf
  | cons v w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem directionalWord_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (w : List E) : tsupport (directionalWord f w) ⊆ tsupport f := by
  induction w with
  | nil => exact Subset.rfl
  | cons v w ih =>
    apply Subset.trans _ ((tsupport_fderiv_subset (𝕜 := ℝ) (f := directionalWord f w)).trans ih)
    apply closure_mono
    intro x hx hzero
    exact hx (by simp [directionalWord, hzero])

private theorem directionalWord_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (u v : List E) :
    directionalWord f (u ++ v) = directionalWord (directionalWord f v) u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, directionalWord, ih]

private theorem directionalWord_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (b : F) (w : List E) :
    directionalWord (fun x => f (L x + b)) w =
      fun x => directionalWord f (w.map L) (L x + b) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    funext x
    simp only [List.map_cons, directionalWord, ih]
    have hL : HasFDerivAt (fun y => L y + b) L x := L.hasFDerivAt.add_const b
    exact congrArg (fun A : E →L[ℝ] ℝ => A v)
      (((directionalWord_smooth hf (List.map L w)).differentiable (by simp)
        (L x + b)).hasFDerivAt.comp x hL).fderiv

private def coordinateDirections (n : ℕ) : List (Fin n → ℝ) :=
  (List.ofFn (fun i : Fin n => Pi.single i (1 : ℝ))).reverse

private def tailInclusion (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun i => ContinuousLinearMap.proj i))

private theorem tailInclusion_add (n : ℕ) (t : ℝ) (y : Fin n → ℝ) :
    tailInclusion n y + Pi.single 0 t = Fin.cons t y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [tailInclusion]

private theorem coordinateDirections_succ (n : ℕ) :
    coordinateDirections (n + 1) =
      (coordinateDirections n).map (tailInclusion n) ++ [Pi.single 0 1] := by
  unfold coordinateDirections
  rw [List.ofFn_succ, List.reverse_cons, List.map_reverse, List.map_ofFn]
  congr 1
  apply congrArg List.reverse
  congr 1
  funext j
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [tailInclusion, Pi.single_apply]

private theorem consEquiv_apply {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p =
      Fin.cons p.1 p.2 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private theorem closedEmbedding_cons_left {n : ℕ} (t : ℝ) :
    IsClosedEmbedding (fun y : Fin n → ℝ => (Fin.cons t y : Fin (n + 1) → ℝ)) := by
  refine ⟨?_, ?_⟩
  · apply IsEmbedding.of_leftInverse (f := fun y : Fin (n + 1) → ℝ => Fin.tail y)
    · intro y
      rfl
    · exact continuous_pi (fun i => continuous_apply i.succ)
    · exact continuous_pi (fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_const
        · exact continuous_apply j)
  · have h : range (fun y : Fin n → ℝ => (Fin.cons t y : Fin (n + 1) → ℝ)) = {y | y 0 = t} := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        simp
      · intro hy
        exact ⟨Fin.tail y, by rw [← hy]; exact Fin.cons_self_tail y⟩
    rw [h]
    exact isClosed_eq (continuous_apply 0) continuous_const

set_option maxHeartbeats 800000 in
/-- Iterating the fundamental theorem of calculus along the coordinate lines. -/
private theorem enorm_le_mixed_lintegral (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (x : Fin n → ℝ) :
    ‖f x‖ₑ ≤ ∫⁻ y, ‖directionalWord f (coordinateDirections n) y‖ₑ := by
  induction n with
  | zero =>
    have : coordinateDirections 0 = [] := rfl
    rw [this, directionalWord, Measure.volume_pi_eq_dirac x, lintegral_dirac]
  | succ n ih =>
    let v : Fin (n + 1) → ℝ := Pi.single 0 1
    let g : (Fin (n + 1) → ℝ) → ℝ := fun y => fderiv ℝ f y v
    have hg : ContDiff ℝ ∞ g := (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hgs : HasCompactSupport g := by
      exact (hs.fderiv ℝ).comp_left (g := fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => L v)
        (by simp)
    have hsmooth : ContDiff ℝ 1 (f ∘ Function.update x 0) :=
      (hf.of_le (by simp)).comp (contDiff_update 1 x (0 : Fin (n + 1)))
    have hb := HasCompactSupport.enorm_le_lintegral_Ici_deriv hsmooth
      (hs.comp_isClosedEmbedding (isClosedEmbedding_update x 0)) (x 0)
    have hupdate (t : ℝ) : Function.update x 0 t = Fin.cons t (Fin.tail x) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
    have hd (t : ℝ) : deriv (f ∘ Function.update x 0) t = g (Fin.cons t (Fin.tail x)) := by
      rw [fderiv_comp_deriv _ (hf.differentiable (by simp)).differentiableAt
        (hasDerivAt_update x 0 t).differentiableAt, deriv_update, hupdate]
    simp only [Function.comp_apply, Function.update_eq_self, hd] at hb
    refine hb.trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
    let H := directionalWord f (coordinateDirections (n + 1))
    have hH (t : ℝ) (y : Fin n → ℝ) :
        directionalWord (fun z => g (Fin.cons t z)) (coordinateDirections n) y =
          H (Fin.cons t y) := by
      simp_rw [← tailInclusion_add]
      rw [directionalWord_affine hg, show H = directionalWord g
        ((coordinateDirections n).map (tailInclusion n)) by
          dsimp only [H]
          rw [coordinateDirections_succ, directionalWord_append]
          rfl]
    calc
      (∫⁻ t, ‖g (Fin.cons t (Fin.tail x))‖ₑ) ≤ ∫⁻ t, ∫⁻ y, ‖H (Fin.cons t y)‖ₑ := by
        apply lintegral_mono
        intro t
        have hct : ContDiff ℝ ∞ (fun y : Fin n → ℝ => g (Fin.cons t y)) := by
          simp_rw [← tailInclusion_add]
          exact hg.comp ((tailInclusion n).contDiff.add contDiff_const)
        simpa only [hH] using ih _ hct (hgs.comp_isClosedEmbedding (closedEmbedding_cons_left t))
          (Fin.tail x)
      _ = ∫⁻ y, ‖H y‖ₑ := by
        let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
        have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove _ _).symm
        rw [← he.lintegral_comp_emb e.measurableEmbedding (fun y => ‖H y‖ₑ)]
        change _ = ∫⁻ p, ‖H (e p)‖ₑ ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
        rw [lintegral_prod]
        · simp only [e, consEquiv_apply]
        · exact ((directionalWord_smooth hf _).continuous.enorm.measurable.comp
            e.measurable).aemeasurable


private theorem directionalWord_coordinateVector {n : ℕ} (f : Space n → ℝ)
    (w : List (Fin n)) :
    directionalWord f (w.map (coordinateVector n)) = partialWord f w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons, directionalWord, partialWord, ih]

private theorem partialWord_congr {n : ℕ} {f g : Space n → ℝ} {U : Set (Space n)}
    (hU : IsOpen U) (h : EqOn f g U) (w : List (Fin n)) :
    EqOn (partialWord f w) (partialWord g w) U := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    intro x hx
    have he : partialWord f w =ᶠ[𝓝 x] partialWord g w :=
      Filter.mem_of_superset (hU.mem_nhds hx) ih
    exact congrArg (fun A : Space n →L[ℝ] ℝ => A (coordinateVector n i)) he.fderiv_eq

private theorem partialWord_compactSupport {n : ℕ} {f : Space n → ℝ}
    (hf : HasCompactSupport f) (w : List (Fin n)) :
    HasCompactSupport (partialWord f w) := by
  rw [← directionalWord_coordinateVector]
  exact hf.of_isClosed_subset isClosed_closure (directionalWord_support _ _)

private theorem norm_partialWord_le_iterated {n : ℕ} {f : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (w : List (Fin n)) (x : Space n) :
    ‖partialWord f w x‖ ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  have h := partialWord_ofFn hf w.get x
  rw [List.ofFn_get] at h
  rw [h]
  exact coordinateEvaluationBound n w.length ℝ _ w.get

private theorem norm_partialWord_le_integral_iterated {n : ℕ} {g : Space n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (a : List (Fin n)) (x : Space n) :
    ‖partialWord g a x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ (n + a.length) g y‖ := by
  let f := partialWord g a
  have hf : ContDiff ℝ ∞ f := partialWord_contDiff hg a
  have hs : HasCompactSupport f := partialWord_compactSupport hgs a
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let w : List (Fin n) := (List.ofFn (fun i : Fin n => i)).reverse
  have hw : w.length = n := by simp [w]
  have hmap : (coordinateDirections n).map L = w.map (coordinateVector n) := by
    simp only [coordinateDirections, w, List.map_reverse, List.map_ofFn]
    congr 2
    funext i
    ext j
    simp [L, coordinateVector, EuclideanSpace.basisFun_apply]
  have hdir : directionalWord (f ∘ L) (coordinateDirections n) =
      (partialWord f w) ∘ L := by
    have ha := directionalWord_affine hf L.toContinuousLinearMap 0 (coordinateDirections n)
    change directionalWord (fun y => f (L y + 0)) (coordinateDirections n) =
      (fun y => directionalWord f ((coordinateDirections n).map L) (L y + 0)) at ha
    simpa only [add_zero, hmap, directionalWord_coordinateVector, Function.comp_def] using ha
  have he := enorm_le_mixed_lintegral n (f ∘ L) (hf.comp L.contDiff)
    (hs.comp_homeomorph L.toHomeomorph) (L.symm x)
  rw [hdir] at he
  have hm : MeasurePreserving L volume volume := PiLp.volume_preserving_toLp (Fin n)
  have he' : ‖f x‖ₑ ≤ ∫⁻ y, ‖partialWord f w y‖ₑ := by
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at he
    exact he.trans_eq (hm.lintegral_comp_emb L.toHomeomorph.measurableEmbedding
      (fun y : Space n => ‖partialWord f w y‖ₑ))
  have hi : Integrable (partialWord f w) volume :=
    (partialWord_contDiff hf w).continuous.integrable_of_hasCompactSupport
      (partialWord_compactSupport hs w)
  have hp : ‖f x‖ ≤ ∫ y, ‖partialWord f w y‖ := by
    rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable, ← toReal_enorm]
    exact ENNReal.toReal_mono hi.hasFiniteIntegral.ne he'
  apply hp.trans
  apply integral_mono hi.norm
    ((hg.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
      (hgs.iteratedFDeriv (𝕜 := ℝ) (n := n + a.length))).norm
  intro y
  have ha : partialWord g (w ++ a) = partialWord f w := by
    rw [← directionalWord_coordinateVector, List.map_append, directionalWord_append,
      directionalWord_coordinateVector, directionalWord_coordinateVector]
  have hlen : (w ++ a).length = n + a.length := by rw [List.length_append, hw]
  have hb := norm_partialWord_le_iterated hg (w ++ a) y
  rw [ha, hlen] at hb
  exact hb

private theorem smoothCutoff {n : ℕ} {U K : Set (Space n)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (χ : Space n → ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, χ x = 1 := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, _, hs, heq⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hK.isClosed hKV
  exact ⟨χ, hχ, by simpa [HasCompactSupport, tsupport, hs] using hVc,
    by simpa [tsupport, hs] using hVU, fun x hx => (heq x).mp hx⟩

private theorem smooth_cutoff_mul {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {χ v : Space n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (hv : ContDiffOn ℝ ∞ v U) : ContDiff ℝ ∞ (fun y => χ y * v y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hv.contDiffAt (hU.mem_nhds hx))
  · have hz : ∀ᶠ y in 𝓝 x, y ∉ tsupport χ :=
      isClosed_closure.isOpen_compl.mem_nhds (fun h => hx (hχU h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private theorem local_smooth_extension {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {v : Space n → ℝ} (hv : ContDiffOn ℝ ∞ v U) {x : Space n} (hx : x ∈ U) :
    ∃ (g : Space n → ℝ) (V : Set (Space n)), ContDiff ℝ ∞ g ∧
      IsOpen V ∧ x ∈ V ∧ EqOn v g V := by
  obtain ⟨V, hV, hxV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := x)) hU
      (singleton_subset_iff.mpr hx)
  obtain ⟨χ, hχ, _, hχU, he⟩ := smoothCutoff hU hVc hVU
  refine ⟨fun y => χ y * v y, V, smooth_cutoff_mul hU hχ hχU hv, hV, hxV (by simp), ?_⟩
  intro y hy
  change v y = χ y * v y
  rw [he y (subset_closure hy), one_mul]

private theorem iterated_basis_eq_partial {n k : ℕ} {U : Set (Space n)}
    (hU : IsOpen U) {v : Space n → ℝ} (hv : ContDiffOn ℝ ∞ v U)
    {x : Space n} (hx : x ∈ U) (a : Fin k → Fin n) :
    iteratedFDeriv ℝ k v x (fun i => coordinateVector n (a i)) =
      multiPartial v (List.ofFn a : MultiIndex n) x := by
  obtain ⟨g, V, hg, hV, hxV, he⟩ := local_smooth_extension hU hv hx
  rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := v) k hV hxV,
    iteratedFDerivWithin_congr he hxV,
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) k hV hxV, ← multiPartial_ofFn hg]
  exact (partialWord_congr hV he _ hxV).symm

private theorem norm_iterated_le_partial_sum {n m k : ℕ} (hk : k ≤ m)
    {U : Set (Space n)} (hU : IsOpen U) {v : Space n → ℝ} (hv : ContDiffOn ℝ ∞ v U)
    {x : Space n} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ k v x‖ ≤
      (n : ℝ) ^ k * ∑ β : SobolevIndex n m, ‖multiPartial v β.val x‖ := by
  apply operatorNormBound n k ℝ _ _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro a
  rw [iterated_basis_eq_partial hU hv hx]
  let β : SobolevIndex n m := ⟨List.ofFn a, by simpa using hk⟩
  exact Finset.single_le_sum (f := fun β : SobolevIndex n m => ‖multiPartial v β.val x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ β)

private theorem norm_cutoff_product_le {n m k : ℕ} (hk : k ≤ m)
    {U : Set (Space n)} (hU : IsOpen U) {χ v : Space n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hv : ContDiffOn ℝ ∞ v U)
    (M : ℕ → ℝ) (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ i x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M i)
    {x : Space n} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ k (fun y => χ y * v y) x‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i * (n : ℝ) ^ (k - i)) *
        ∑ β : SobolevIndex n m, ‖multiPartial v β.val x‖ := by
  have he (f : Space n → ℝ) (j : ℕ) :
      iteratedFDerivWithin ℝ j f U x = iteratedFDeriv ℝ j f x :=
    iteratedFDerivWithin_of_isOpen j hU hx
  have h := norm_iteratedFDerivWithin_mul_le hχ.contDiffOn hv
    hU.uniqueDiffOn hx (n := k) (by simp)
  simp only [he] at h
  refine h.trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc ((k.choose i : ℝ) * M i)]
  gcongr
  · exact mul_nonneg (Nat.cast_nonneg _) (hM0 i)
  · exact hM i x
  · exact norm_iterated_le_partial_sum ((Nat.sub_le k i).trans hk) hU hv hx

private theorem integral_norm_le_l2 {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {f : E → ℝ} (hf : MemLp f 2 μ) :
    (∫ y, ‖f y‖ ∂μ) ≤ (μ univ ^ (1 / 2 : ℝ)).toReal * (eLpNorm f 2 μ).toReal := by
  rw [← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable, lpNorm, mul_comm,
    ← ENNReal.toReal_mul]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) hf.aestronglyMeasurable
  have he : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    norm_num
  rw [he] at h
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))) h

/-- The interior sup-norm estimate for all coordinate derivatives through order ℓ. -/
theorem interiorSupEstimate : Specs.InteriorSupEstimate := by
  classical
  intro n _ ℓ a b R r _ hsub
  let B := ball a R
  let B' := ball b r
  let μ : Measure (Space n) := volume.restrict B
  have hμ : IsFiniteMeasure (volume.restrict (ball a R)) := isFiniteMeasure_restrict.mpr
    (measure_mono ball_subset_closedBall |>.trans_lt
      ((isCompact_closedBall a R).measure_lt_top (μ := volume))).ne
  have hK : IsCompact (closure B') :=
    (isCompact_closedBall b r).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  obtain ⟨χ, hχ, hs, hχB, hχone⟩ := smoothCutoff isOpen_ball hK hsub
  have hbound (i : ℕ) : ∃ M : ℝ, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ M :=
    (hs.iteratedFDeriv (𝕜 := ℝ) (n := i)).exists_bound_of_continuous
      (hχ.continuous_iteratedFDeriv (by simp))
  choose M hM using hbound
  have hM0 (i : ℕ) : 0 ≤ M i := (norm_nonneg _).trans (hM i 0)
  let A (k : ℕ) := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i * (n : ℝ) ^ (k - i)
  have hA0 (k : ℕ) : 0 ≤ A k := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i)) (by positivity)
  let D := 1 + ∑ k ∈ Finset.range (ℓ + n + 1), A k
  have hD : 0 < D := by
    dsimp [D]
    linarith [Finset.sum_nonneg (s := Finset.range (ℓ + n + 1)) (fun k _ => hA0 k)]
  let W := (μ univ ^ (1 / 2 : ℝ)).toReal
  refine ⟨D * (W + 1), mul_pos hD (by dsimp [W]; positivity), ?_⟩
  intro v hv hLp α x hx
  let g : Space n → ℝ := fun y => χ y * v y
  have hg : ContDiff ℝ ∞ g := smooth_cutoff_mul isOpen_ball hχ hχB hv
  have hgs : HasCompactSupport g := hs.mul_right
  have hgsB : tsupport g ⊆ B := by
    apply Subset.trans _ hχB
    apply closure_mono
    intro y hy hy0
    exact hy (by simp [g, hy0])
  have hvg : EqOn v g B' := by
    intro y hy
    change v y = χ y * v y
    rw [hχone y (subset_closure hy), one_mul]
  let w := α.val.sort (· ≤ ·)
  have hw : w.length ≤ ℓ := by simpa [w] using α.property
  let k := n + w.length
  have hk : k ≤ ℓ + n := by dsimp [k]; omega
  have hvx : multiPartial v α.val x = partialWord g w x :=
    partialWord_congr isOpen_ball hvg w hx
  have hpoint : ‖partialWord g w x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ k g y‖ :=
    norm_partialWord_le_integral_iterated hg hgs w x
  have hi : Integrable (fun y => ‖iteratedFDeriv ℝ k g y‖) volume :=
    ((hg.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
      (hgs.iteratedFDeriv (𝕜 := ℝ) (n := k))).norm
  have hzero (y : Space n) (hy : y ∉ B) : ‖iteratedFDeriv ℝ k g y‖ = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := iteratedFDeriv ℝ k g)
      (fun hy' => hy (hgsB (tsupport_iteratedFDeriv_subset k hy'))), norm_zero]
  have h1 (β : SobolevIndex n (ℓ + n)) :
      Integrable (fun y => ‖multiPartial v β.val y‖) μ := ((hLp β).integrable (by norm_num)).norm
  let S (y : Space n) := ∑ β : SobolevIndex n (ℓ + n), ‖multiPartial v β.val y‖
  have hS : Integrable S μ := integrable_finsetSum _ fun β _ => h1 β
  have hAD : A k ≤ D := by
    have h := Finset.single_le_sum (s := Finset.range (ℓ + n + 1))
      (f := A) (fun j _ => hA0 j) (Finset.mem_range.mpr (by omega : k < ℓ + n + 1))
    dsimp [D]
    linarith
  have hInt : (∫ y, ‖iteratedFDeriv ℝ k g y‖ ∂μ) ≤ ∫ y, D * S y ∂μ := by
    apply integral_mono_ae hi.integrableOn (hS.const_mul D)
    have hae : ∀ᵐ y ∂μ, y ∈ B := ae_restrict_mem isOpen_ball.measurableSet
    filter_upwards [hae] with y hy
    exact (norm_cutoff_product_le hk isOpen_ball hχ hv M hM0 hM hy).trans
      (mul_le_mul_of_nonneg_right hAD (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  rw [hvx]
  calc
    ‖partialWord g w x‖ ≤ ∫ y, ‖iteratedFDeriv ℝ k g y‖ := hpoint
    _ = ∫ y, ‖iteratedFDeriv ℝ k g y‖ ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ y, D * S y ∂μ := hInt
    _ = D * ∑ β : SobolevIndex n (ℓ + n), ∫ y, ‖multiPartial v β.val y‖ ∂μ := by
      rw [integral_const_mul]
      congr 1
      exact integral_finsetSum _ (fun β _ => h1 β)
    _ ≤ D * (W + 1) * ∑ β : SobolevIndex n (ℓ + n),
        (eLpNorm (multiPartial v β.val) 2 μ).toReal := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hD.le
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro β _
      exact (integral_norm_le_l2 (hLp β)).trans
        (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)

end Geo0701
