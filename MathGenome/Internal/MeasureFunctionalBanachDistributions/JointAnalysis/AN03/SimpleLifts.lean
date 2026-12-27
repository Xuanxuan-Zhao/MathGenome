import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.SimpleLifts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_06
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

open Filter Function Set MeasureTheory MeasurableSpace
open scoped symmDiff ENNReal
namespace JointAnalysis.Loeb.InternalMass
universe u
variable {U : Ultrafilter ℕ} {X : Type u} [Nonempty X] {H : InternalSet U X}

private theorem approximate {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {f : Y → ℝ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SimpleFunc Y ℝ, Integrable s μ ∧ (∫ x, ‖s x - f x‖ ∂μ) < ε := by
  obtain ⟨s, h, hs⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  have hi := memLp_one_iff_integrable.mp hs
  refine ⟨s, hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm (hf.sub hi).aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm (hf.sub hi),
    ENNReal.ofReal_lt_ofReal_iff hε] at h
  simpa only [Pi.sub_apply, norm_sub_rev (f _) (s _)] using h

/-- Evaluate the coordinate sum on a cell. Only finitely many membership
tests have to hold simultaneously on a large set. -/
private theorem codeCells {I : Type} [Fintype I] (v : I → ℝ)
    (A : I → Set (realize H)) (M : InternalMass U H)
    (ha : ∀ j, A j ∈ M.algebra) (hd : Pairwise (Disjoint on A)) :
    ∃ F : InternalFun U X ℝ, ∀ j, ∀ x ∈ A j, evalFun F x.val = standard U (v j) := by
  classical
  have reps (j : I) : ∃ a : ℕ → Set X, trace H (starMk U a) = A j := by
    obtain ⟨B, _, hb⟩ := ha j
    obtain ⟨b, rfl⟩ := representative U _ B
    exact ⟨b, hb⟩
  choose a he using reps
  let g := fun (i : ℕ) (x : X) => ∑ j : I, if x ∈ a j i then v j else 0
  refine ⟨starMk U g, ?_⟩
  intro j x hx
  obtain ⟨y, hy⟩ := representative U _ x.val
  have hm (k : I) : x ∈ A k ↔ ∀ᶠ i in (U : Filter ℕ), y i ∈ a k i := by
    rw [← he]
    change x.val ∈ realize (starMk U (a k)) ↔ _
    rw [← hy]
    rfl
  have hall : ∀ᶠ i in (U : Filter ℕ), ∀ k, y i ∈ a k i ↔ k = j := by
    apply eventually_all.mpr
    intro k
    by_cases h : k = j
    · subst k
      exact ((hm j).mp hx).mono fun i hi => iff_of_true hi rfl
    · have hn : x ∉ A k := fun hk => Set.disjoint_left.mp (hd h) hk hx
      have hn' : ∀ᶠ i in (U : Filter ℕ), y i ∉ a k i :=
        Ultrafilter.eventually_not.mpr (mt (hm k).mpr hn)
      exact hn'.mono fun i hi => iff_of_false hi h
  rw [← hy]
  apply (mkEq U ℝ (fun i => g i (y i)) (fun _ => v j)).mpr
  exact hall.mono fun i hi => by simp [g, hi]

theorem simpleLifts (M : InternalMass U H) (hU : IsFree U)
    (ν : @Measure (realize H) (generateFrom M.algebra))
    (agree : ∀ A ∈ M.algebra, ν A = M.cost A) :
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
    ∀ f : realize H → ℝ, Integrable f ν.completion →
    ∀ n : ℕ, 1 ≤ n →
    ∃ (s : SimpleFunc (realize H) ℝ) (F : InternalFun U X ℝ) (C : ℝ),
      0 ≤ C ∧ Integrable s ν.completion ∧
      (∀ x, |s x| ≤ C) ∧
      (∫ x, ‖s x - f x‖ ∂ν.completion) < ((2 : ℝ) ^ (n + 3))⁻¹ ∧
      (∀ x ∈ realize H, |evalFun F x| ≤ standard U C) ∧
      (∀ᵐ x ∂ν.completion, st (evalFun F x.val) = s x) := by
  classical
  let m : MeasurableSpace (realize H) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  intro f hf n _
  obtain ⟨s, hs, he⟩ := @approximate (realize H) m ν.completion f hf _
    (show 0 < ((2 : ℝ) ^ (n + 3))⁻¹ by positivity)
  let I := ↥s.range
  let E : I → Set (realize H) := fun j => {x | s x = j.val}
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij (Subtype.ext ((show s x = i.val from hi).symm.trans hj))
  have hu : (⋃ j, E j) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨s x, s.mem_range_self x⟩, rfl⟩
  obtain ⟨A, ha, hdis, hcov, hnull⟩ := M.internalPartition hU ν agree I E
    (fun j => s.measurableSet_fiber j.val) hd hu
  obtain ⟨F, hF⟩ := codeCells (fun j : I => j.val) A M ha hdis
  obtain ⟨b, hb⟩ := (Set.finite_range (fun j : I => |j.val|)).bddAbove
  have bound (j : I) : |j.val| ≤ max 0 b :=
    le_trans (hb (Set.mem_range_self j)) (le_max_right _ _)
  refine ⟨s, F, max 0 b, le_max_left _ _, hs,
    fun x => bound ⟨s x, s.mem_range_self x⟩, he, ?_, ?_⟩
  · intro y hy
    let x : realize H := ⟨y, hy⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, A j by rw [hcov]; trivial)
    change |evalFun F x.val| ≤ _
    rw [hF j x hj, Germ.abs_def]
    exact Eventually.of_forall fun _ => bound j
  · have good : ∀ᵐ x ∂ν.completion, ∀ j, A j x = E j x :=
      ae_all_iff.mpr fun j => measure_symmDiff_eq_zero_iff.mp (hnull j)
    filter_upwards [good] with x hx
    let j : I := ⟨s x, s.mem_range_self x⟩
    have hj : x ∈ A j := (Iff.of_eq (hx j)).mpr rfl
    rw [hF j x hj]
    exact (finite_and_st_of_tendsto (V := U) (f := fun _ => s x) tendsto_const_nhds).2

/-- Specialization to the hyperfinite weighted measure of AN03-D05-06. -/
theorem weightedSimpleLifts (w : InternalFun U X ℝ) (hh : Hyperfinite H)
    (hw : ∀ x ∈ realize H, 0 ≤ evalFun w x) (ht : IsFiniteReal (hfSum H w))
    (hU : IsFree U)
    (ν : @Measure (realize H) (generateFrom (weightedMass H w hh hw ht).algebra))
    (agree : ∀ A ∈ (weightedMass H w hh hw ht).algebra, ν A = (weightedMass H w hh hw ht).cost A) :
    letI : MeasurableSpace (realize H) :=
      eventuallyMeasurableSpace (generateFrom (weightedMass H w hh hw ht).algebra) (ae ν)
    ∀ f : realize H → ℝ, Integrable f ν.completion →
    ∀ n : ℕ, 1 ≤ n →
    ∃ (s : SimpleFunc (realize H) ℝ) (F : InternalFun U X ℝ) (C : ℝ),
      0 ≤ C ∧ Integrable s ν.completion ∧
      (∀ x, |s x| ≤ C) ∧
      (∫ x, ‖s x - f x‖ ∂ν.completion) < ((2 : ℝ) ^ (n + 3))⁻¹ ∧
      (∀ x ∈ realize H, |evalFun F x| ≤ standard U C) ∧
      (∀ᵐ x ∂ν.completion, st (evalFun F x.val) = s x) :=
  (weightedMass H w hh hw ht).simpleLifts hU ν agree

end JointAnalysis.Loeb.InternalMass
