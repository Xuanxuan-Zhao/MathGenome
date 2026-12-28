import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DiagonalPvm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmLocal
noncomputable section
open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.SpectralMeasure.BorelNormSpectrum MeasureTheory Filter
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
open PVMSpec (SeqHilbert)

private def mask (B : Set ℕ+) : SeqHilbert →L[ℂ] SeqHilbert :=
  LinearMap.mkContinuous
    ({ toFun := fun x : SeqHilbert =>
         (⟨B.indicator (⇑x), (lp.memℓp x).mono' (fun i => by
           by_cases h : i ∈ B <;> simp [h])⟩ : SeqHilbert)
       map_add' := by
         intro x y
         apply lp.ext
         funext i
         change B.indicator (⇑(x+y)) i = B.indicator (⇑x) i + B.indicator (⇑y) i
         by_cases h : i ∈ B <;> simp [Set.indicator,h]
       map_smul' := by
         intro c x
         apply lp.ext
         funext i
         change B.indicator (⇑(c • x)) i = c • B.indicator (⇑x) i
         by_cases h : i ∈ B <;> simp [h] } : SeqHilbert →ₗ[ℂ] SeqHilbert)
    1 (by
      intro x
      rw [one_mul]
      apply lp.norm_mono (by norm_num)
      intro i
      change ‖B.indicator (⇑x) i‖ ≤ ‖x i‖
      by_cases h : i ∈ B <;> simp [h])

private theorem mask_apply (B : Set ℕ+) (x : SeqHilbert) (n : ℕ+) :
    mask B x n = B.indicator (⇑x) n := rfl

private theorem mask_union (B : ℕ → Set ℕ+)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (x : SeqHilbert) :
    HasSum (fun i => mask (B i) x) (mask (⋃ i, B i) x) := by
  classical
  have hex (n : ℕ+) : ∃ i, n ∈ ⋃ j, B j → n ∈ B i := by
    by_cases h : n ∈ ⋃ j, B j
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact ⟨i, fun _ => hi⟩
    exact ⟨0, fun hn => (h hn).elim⟩
  choose g hg using hex
  refine ((lp.hasSum_single (by norm_num) (mask (⋃ i, B i) x)).tsum_fiberwise g).congr_fun ?_
  intro i
  rw [tsum_subtype _ (fun n : ℕ+ => (lp.single 2 n (mask (⋃ i, B i) x n) : SeqHilbert)), ← (lp.hasSum_single (by norm_num) (mask (B i) x)).tsum_eq]
  apply tsum_congr
  intro n
  by_cases hu : n ∈ ⋃ j, B j
  · have he : g n = i ↔ n ∈ B i := by
      refine ⟨fun e => e ▸ hg n hu, fun hi => ?_⟩
      exact Classical.byContradiction fun h => Set.disjoint_left.mp (hd h) (hg n hu) hi
    by_cases hi : n ∈ B i <;> simp [Set.indicator, mask_apply, he, hi, hu]
  · have hi : n ∉ B i := fun h => hu (Set.mem_iUnion.mpr ⟨i,h⟩)
    simp [mask_apply, hi, hu, Set.indicator]

def coordinatePvm : ProjectionValuedMeasure ℕ+ SeqHilbert where
  toFun := mask
  univ := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    simp [mask_apply]
  selfAdjoint := by
    intro B _
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change ⟪mask B x, y⟫_ℂ = ⟪x, mask B y⟫_ℂ
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    by_cases h : i ∈ B <;> simp [mask_apply, h]
  inter := by
    intro B C _ _
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change mask B (mask C x) i = _
    change B.indicator (C.indicator (⇑x)) i = (B ∩ C).indicator (⇑x) i
    rw [Set.indicator_indicator]
  iUnion := fun B _ => mask_union B

theorem coordinatePvm_apply (B : Set ℕ+) (x : SeqHilbert) (n : ℕ+) :
    coordinatePvm B x n = B.indicator (⇑x) n := rfl

theorem coordinatePvm_atom (x : SeqHilbert) (n : ℕ+) :
    coordinatePvm.diagonalMeasure x {n} = ENNReal.ofReal (‖x n‖ ^ 2) := by
  have he : coordinatePvm {n} x = lp.single 2 n (x n) := by
    apply lp.ext
    funext i
    by_cases h : i = n
    · subst i
      simp [coordinatePvm_apply, lp.single_apply]
    simp [coordinatePvm_apply, lp.single_apply, h]
  rw [coordinatePvm.diagonalMeasure_apply _ _ (measurableSet_singleton n), he,
    lp.norm_single (by norm_num)]

private theorem bounded_coord (f : ℕ+ → ℂ) (hf : Spec.IsBoundedMeasurable f)
    (x : SeqHilbert) (n : ℕ+) :
    coordinatePvm.spectralIntegral f x n = f n * x n := by
  let s : Set ℕ+ := {n}
  have hs : MeasurableSet s := measurableSet_singleton n
  let a := s.indicator (fun _ => (1 : ℂ))
  have ha : Spec.IsBoundedMeasurable a := bounded_indicator s hs (bounded_const 1)
  have he : a * f = f n • a := by
    funext i
    by_cases h : i = n
    · subst i
      simp [a, s]
    simp [a, s, h]
  have ht : coordinatePvm s * coordinatePvm.spectralIntegral f = f n • coordinatePvm s := by
    rw [← integral_indicator_one coordinatePvm s hs,
      ← coordinatePvm.spectralIntegral_mul a f ha hf, he,
      coordinatePvm.spectralIntegral_smul _ _ ha]
  have h := congrArg (fun T : SeqHilbert →L[ℂ] SeqHilbert => T x n) ht
  change coordinatePvm s (coordinatePvm.spectralIntegral f x) n =
    f n * coordinatePvm s x n at h
  simpa [coordinatePvm_apply, s] using h

theorem diagonalPvm : PVMSpec.diagonalPvm := by
  refine ⟨coordinatePvm, coordinatePvm_apply, coordinatePvm_atom, ?_⟩
  intro f
  have hf := measurable_of_countable f
  have laws := truncationLaws coordinatePvm f hf
  constructor
  · intro x
    rw [laws.1 x, lintegral_countable']
    simp only [coordinatePvm_atom, ← ENNReal.ofReal_mul (sq_nonneg _)]
    constructor
    · intro h
      simpa only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (sq_nonneg _))] using
        ENNReal.summable_toReal h.ne
    exact fun h => h.tsum_ofReal_lt_top
  · intro x n
    have ht := (lp.evalCLM ℂ (fun _ : ℕ+ => ℂ) 2 n).continuous.tendsto
      (pvmIntegral coordinatePvm f x)
    refine tendsto_nhds_unique (ht.comp (laws.2.2.2.2.1 x)) ?_
    refine ((truncation_tendsto f n).mul_const (x.val n)).congr ?_
    intro k
    exact (bounded_coord _ (boundedMeasurable_truncation hf k) x.val n).symm

end FourVolumeAnalysis.AN09
