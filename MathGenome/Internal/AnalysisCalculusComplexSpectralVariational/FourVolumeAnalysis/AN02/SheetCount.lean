import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.SheetCount
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_10

open D04 MeasureTheory
open scoped ENNReal
namespace FourVolumeAnalysis.AN02

/-- Index j represents sheet j+1. The ambient count vanishes outside V.
Only the restriction of h to V needs to be Borel. -/
theorem sheet_count {n : ℕ} {V : Set (E n)} {U S : ℕ → Set (E n)} {φ : ℕ → E n → E n} :
    IsOpen V → (∀ j, IsOpen (U j)) → (∀ j, Set.MapsTo (φ j) (U j) V) →
    (∀ j, Set.InjOn (φ j) (U j)) → (∀ j, ContDiffOn ℝ 1 (φ j) (U j)) →
    (∀ j, ∀ x ∈ U j, (fderiv ℝ (φ j) x).det ≠ 0) →
    (∀ j, S j ⊆ U j) → (∀ j, MeasurableSet (S j)) →
    let N := fun y => ∑' j, (φ j '' S j).indicator (fun _ => (1 : ℝ≥0∞)) y
    (∀ j, MeasurableSet (φ j '' S j)) ∧ Measurable N ∧
    (∀ h : E n → ℝ≥0∞, Measurable (fun y : V => h y) →
      (∑' j, ∫⁻ x in S j, h (φ j x) * ENNReal.ofReal (absJacobian (φ j) x)) =
        ∫⁻ y in V, h y * N y) ∧
    (Pairwise (fun i j => Disjoint (S i) (S j)) →
      ∀ f : E n → E n, (∀ j, Set.EqOn (φ j) f (S j)) → ∀ y,
      let P := {x // x ∈ (⋃ j, S j) ∧ f x = y}
      (∃ e : P ≃ {j // y ∈ φ j '' S j}, ∀ x, x.val ∈ S (e x).val) ∧
      N y = (ENat.card P : ℝ≥0∞)) := by
  intro hV hU hmap hi hc _hd hsub hs N
  let I := fun j => (φ j '' S j).indicator (fun _ => (1 : ℝ≥0∞))
  have hm (j) : MeasurableSet (φ j '' S j) :=
    (hs j).image_of_continuousOn_injOn ((hc j).continuousOn.mono (hsub j))
      ((hi j).mono (hsub j))
  have hI (j) : Measurable (I j) := measurable_const.indicator (hm j)
  refine ⟨hm, Measurable.tsum hI, ?_, ?_⟩
  · intro h hh
    have ha : AEMeasurable h (volume.restrict V) :=
      aemeasurable_restrict_of_measurable_subtype hV.measurableSet hh
    have single (j) :
        (∫⁻ x in S j, h (φ j x) * ENNReal.ofReal (absJacobian (φ j) x)) =
          ∫⁻ y in V, h y * I j y := by
      have d : ∀ x ∈ S j, HasFDerivWithinAt (φ j) (fderiv ℝ (φ j) x) (S j) x :=
        fun x hx => ((hc j).contDiffAt ((hU j).mem_nhds (hsub j hx))).differentiableAt
          one_ne_zero |>.hasFDerivAt.hasFDerivWithinAt
      have sub : φ j '' S j ⊆ V := Set.image_subset_iff.mpr fun _ hx => hmap j (hsub j hx)
      have eq : (fun y => h y * I j y) = (φ j '' S j).indicator h := by
        funext y
        by_cases hy : y ∈ φ j '' S j <;> simp [I, hy]
      rw [eq, setLIntegral_indicator (hm j), Set.inter_eq_left.mpr sub,
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs j) d
          ((hi j).mono (hsub j)) h]
      simp only [absJacobian, mul_comm]
    simp_rw [single]
    rw [← lintegral_tsum (f := fun j y => h y * I j y)
      (fun j => ha.mul (hI j).aemeasurable)]
    simp only [ENNReal.tsum_mul_left, N, I]
  · intro hdis f hf y P
    let J := {j : ℕ | y ∈ φ j '' S j}
    have piece (x : P) : ∃ j, x.val ∈ S j := Set.mem_iUnion.mp x.property.1
    choose k hk using piece
    let g : P → J := fun x => ⟨k x, x.val, hk x, (hf (k x) (hk x)).trans x.property.2⟩
    have inj : Function.Injective g := by
      intro x z he
      have heq : k x = k z := congrArg Subtype.val he
      have hz : z.val ∈ S (k x) := heq.symm ▸ hk z
      apply Subtype.ext
      apply hi (k x) (hsub _ (hk x)) (hsub _ hz)
      exact ((hf _ (hk x)).trans x.property.2).trans ((hf _ hz).trans z.property.2).symm
    have surj : Function.Surjective g := by
      rintro ⟨j, x, hx, he⟩
      let z : P := ⟨x, Set.mem_iUnion.mpr ⟨j, hx⟩, (hf j hx).symm.trans he⟩
      refine ⟨z, Subtype.ext (show k z = j from ?_)⟩
      exact Classical.byContradiction fun hn => Set.disjoint_left.mp (hdis hn) (hk z) hx
    let e := Equiv.ofBijective g ⟨inj, surj⟩
    refine ⟨⟨e, hk⟩, ?_⟩
    rw [← ENNReal.tsum_one, e.tsum_eq (fun _ => (1 : ℝ≥0∞)), tsum_subtype J (fun _ => (1 : ℝ≥0∞))] -- reindex
    apply tsum_congr
    intro j
    by_cases hj : y ∈ φ j '' S j
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem (show j ∈ J from hj)]
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem (show j ∉ J from hj)]
end FourVolumeAnalysis.AN02
