import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.CutoffLift
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.PeriodicDistributions
import MathGenome.Internal.FourierSobolev.P102.U4.TestSpace

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.PartIV.Periodic
open scoped ContDiff
namespace JointAnalysis.AN07
open CutoffLiftSpec
variable {d : ℕ} {U : Opens (Space d)} (o l : Space d) (χ : TestSpace ℂ U)

def boxDiagonal (l : Space d) : Space d →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => x i / l i
      map_add' := by intros; ext; simp [add_div]
      map_smul' := by intros; ext; simp [mul_div_assoc] }

def boxLift (f : Smooth ℂ d) : Space d → ℂ :=
  fun x => (lift f ∘ boxDiagonal l) (x - o)

theorem boxLift_smooth (f : Smooth ℂ d) : ContDiff ℝ ∞ (boxLift o l f) :=
  ((contDiff_lift f).comp (boxDiagonal l).contDiff).comp (contDiff_id.sub contDiff_const)

theorem boxLift_bound (f : Smooth ℂ d) (x : Space d) {k m : ℕ} (h : k ≤ m) :
    ‖iteratedFDeriv ℝ k (boxLift o l f) x‖ ≤
      (‖boxDiagonal l‖ ^ k * (d : ℝ) ^ k) * smoothPartialSeminorm ℂ d m f := by
  unfold boxLift
  rw [iteratedFDeriv_comp_sub, ContinuousLinearMap.iteratedFDeriv_comp_right _
    (contDiff_lift f) _ (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_fin, mul_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd := derivativeSeminorm_le_partial k f
  change derivativeSeminorm ℂ d k f ≤ (d : ℝ) ^ k * smoothPartialSeminorm ℂ d k f at hd
  exact (norm_iteratedFDeriv_lift_le f k _).trans (hd.trans
    (mul_le_mul_of_nonneg_left (smoothPartialSeminorm_mono h f) (by positivity)))

def cutoffLiftLM : Smooth ℂ d →ₗ[ℂ] FixedSupport d ℂ (supportCompact χ) where
  toFun f := ContDiffMapSupportedIn.of_support_subset (χ.contDiff.mul (boxLift_smooth o l f))
    ((Function.support_mul_subset_left χ (boxLift o l f)).trans (subset_tsupport χ))
  map_add' f g := by
    ext x
    change χ x * boxLift o l (f + g) x = χ x * boxLift o l f x + χ x * boxLift o l g x
    simp [boxLift, lift, mul_add]
  map_smul' c f := by
    ext x
    change χ x * boxLift o l (c • f) x = c * (χ x * boxLift o l f x)
    simp [boxLift, lift, mul_left_comm]

theorem cutoffLift_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Smooth ℂ d,
    coordinateSupSeminorm ℂ (supportCompact χ) m (cutoffLiftLM o l χ f) ≤
      C * smoothPartialSeminorm ℂ d m f := by
  let χK : FixedSupport d ℂ (supportCompact χ) :=
    ContDiffMapSupportedIn.of_support_subset χ.contDiff (subset_tsupport χ)
  let r := ContDiffMapSupportedIn.seminorm ℂ (Space d) ℂ ⊤ (supportCompact χ)
  let c (k : ℕ) := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * r i χK *
    (‖boxDiagonal l‖ ^ (k-i) * (d : ℝ) ^ (k-i))
  have hc (k : ℕ) : 0 ≤ c k := by unfold c; positivity
  let C := ∑ k ∈ Finset.range (m+1), c k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ => hc k
  refine ⟨C, hC, fun f => ?_⟩
  let p := smoothPartialSeminorm ℂ d m f
  have hp : 0 ≤ p := apply_nonneg _ _
  apply (coordinateSup_le_frechet ℂ _ _ _).trans
  apply Seminorm.finset_sup_apply_le (mul_nonneg hC hp)
  intro k hk
  have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (mul_nonneg hC hp) k _).mpr
  intro x _
  refine (norm_iteratedFDeriv_mul_le χ.contDiff (boxLift_smooth o l f) x
    (n := k) (by simp)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := c) (fun i _ => hc i) hk) hp)
  unfold c
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc ((k.choose i : ℝ) * r i χK)]
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ
        (f := χK) (x := x)) (by positivity)
  · exact boxLift_bound o l f x ((Nat.sub_le k i).trans hkm)
  · exact norm_nonneg _
  · positivity

def cutoffLiftCLM : Family := by
  intro d U o l χ
  refine ⟨cutoffLiftLM o l χ, WithSeminorms.continuous_of_isBounded
    (smooth_partial_topology ℂ d) (coordinateStageTopology d ℂ (supportCompact χ))
    _ (.of_real fun m => ?_)⟩
  obtain ⟨C, _, h⟩ := cutoffLift_bound o l χ m
  exact ⟨{m}, C, by rw [Finset.sup_singleton]; exact h⟩

theorem cutoffLift : CutoffLiftSpec.statement := by
  refine ⟨@cutoffLiftCLM, ?_, ?_, ?_⟩
  · intros
    rfl
  · intro d U o l χ m
    exact cutoffLift_bound o l χ m
  · intro a b U V o l χ η ρ h f g x
    change ρ x * (boxLift (splitCoords a b o).1 (splitCoords a b l).1 f (splitCoords a b x).1 *
      boxLift (splitCoords a b o).2 (splitCoords a b l).2 g (splitCoords a b x).2) =
      (χ (splitCoords a b x).1 * _) * (η (splitCoords a b x).2 * _)
    rw [h, mul_mul_mul_comm]

end JointAnalysis.AN07
