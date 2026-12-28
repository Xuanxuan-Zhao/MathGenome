import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Shift
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Dilation

noncomputable section
namespace FourVolumeAnalysis.AN09

private abbrev Seq₂ (I : Type) := lp (fun _ : I => ℂ) 2

private theorem pushCoordinates {I : Type} (f : I → ℤ) (hf : Function.Injective f)
    (g : Seq₂ I → ℤ → ℂ) (onF : ∀ x i, g x (f i) = x i)
    (offF : ∀ x k, k ∉ Set.range f → g x k = 0) :
    ∃ j : Seq₂ I →ₗᵢ[ℂ] BilateralShiftSpace, ∀ x k, j x k = g x k := by
  have hp : 0 < (2 : ENNReal).toReal := by simp
  have hs (x : Seq₂ I) :
      HasSum (fun k => ‖g x k‖ ^ (2 : ENNReal).toReal) (‖x‖ ^ (2 : ENNReal).toReal) := by
    apply (hf.hasSum_iff _).mp
    · simpa only [Function.comp_def, onF] using lp.hasSum_norm hp x
    · intro k hk
      rw [offF x k hk, norm_zero, Real.zero_rpow hp.ne']
  let L : Seq₂ I →ₗ[ℂ] BilateralShiftSpace :=
    { toFun := fun x => ⟨g x, memℓp_gen (hs x).summable⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext k
        change g (x+y) k = g x k + g y k
        by_cases hk : k ∈ Set.range f
        · obtain ⟨i,rfl⟩ := hk
          simp only [onF]
          rfl
        · simp [offF _ _ hk]
      map_smul' := by
        intro c x
        apply lp.ext
        funext k
        change g (c • x) k = c • g x k
        by_cases hk : k ∈ Set.range f
        · obtain ⟨i,rfl⟩ := hk
          simp only [onF]
          rfl
        · simp [offF _ _ hk] }
  refine ⟨⟨L, ?_⟩, fun _ _ => rfl⟩
  intro x
  rw [lp.norm_eq_tsum_rpow hp (L x)]
  change (∑' k, ‖g x k‖ ^ (2 : ENNReal).toReal) ^ _ = _
  rw [(hs x).tsum_eq, ← Real.rpow_mul (norm_nonneg _), one_div,
    mul_inv_cancel₀ hp.ne', Real.rpow_one]

private theorem translate (a : ℤ) :
    ∃ V : BilateralShiftSpace →ₗᵢ[ℂ] BilateralShiftSpace, ∀ x k, V x k = x (k-a) := by
  apply pushCoordinates (fun i : ℤ => i+a) (fun _ _ h => add_right_cancel h)
  · intro x i
    simp
  · intro x k hk
    exact (hk ⟨k-a, sub_add_cancel k a⟩).elim

private theorem bilateral :
    ∃ U : BilateralShiftSpace ≃ₗᵢ[ℂ] BilateralShiftSpace, ∀ x k, U x k = x (k-1) := by
  obtain ⟨V,hV⟩ := translate 1
  obtain ⟨W,hW⟩ := translate (-1)
  have surj : Function.Surjective V := by
    intro x
    refine ⟨W x, lp.ext ?_⟩
    funext k
    rw [hV,hW]
    simp
  exact ⟨LinearIsometryEquiv.ofSurjective V surj, hV⟩

private theorem nonnegative :
    ∃ j : ShiftSpace →ₗᵢ[ℂ] BilateralShiftSpace,
      ∀ x k, j x k = if 0 ≤ k then x k.toNat else 0 := by
  apply pushCoordinates (fun n : ℕ => (n : ℤ)) Int.ofNat_injective
  · intro x i
    simp
  · intro x k hk
    exact ite_eq_right fun h => hk ⟨k.toNat, Int.toNat_of_nonneg h⟩

theorem bilateralDilation :
  ∃ (j : ShiftSpace →ₗᵢ[ℂ] BilateralShiftSpace)
    (U : BilateralShiftSpace ≃ₗᵢ[ℂ] BilateralShiftSpace),
    (∀ (x : ShiftSpace) (n : ℕ), j x n = x n) ∧
    (∀ (x : ShiftSpace) (n : ℤ), n < 0 → j x n = 0) ∧
    (∀ n : ℤ, U (lp.single 2 n 1) = lp.single 2 (n+1) 1) ∧
    MinimalUnitaryPowerDilation forwardShift j U ∧
    ∀ x : ShiftSpace, j.toContinuousLinearMap.adjoint (U.symm (j x)) =
      backwardShift x := by
  obtain ⟨j,hj⟩ := nonnegative
  obtain ⟨U,hU⟩ := bilateral
  have pos (x : ShiftSpace) (n : ℕ) : j x n = x n := by simp [hj]
  have neg (x : ShiftSpace) (k : ℤ) (h : k < 0) : j x k = 0 := by
    rw [hj, ite_eq_right (not_le.mpr h)]
  have step (n : ℤ) (z : ℂ) : U (lp.single 2 n z) = lp.single 2 (n+1) z := by
    apply lp.ext
    funext k
    rw [hU, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    simp only [sub_eq_iff_eq_add]
  have intertwine (x : ShiftSpace) : U (j x) = j (forwardShift x) := by
    apply lp.ext
    funext k
    rw [hU]
    by_cases hk : k < 0
    · rw [neg _ _ (by omega), neg _ _ hk]
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [pos]
    cases n with
    | zero => rw [neg _ _ (by decide), forwardShift_zero]
    | succ n => rw [Nat.cast_succ, add_sub_cancel_right, pos, forwardShift_succ]
  refine ⟨j,U,pos,neg,fun n => step n 1, ⟨?_,?_⟩, ?_⟩
  · intro n x
    have powers : (U ^ n) (j x) = j ((forwardShift ^ n) x) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ']
        change U ((U ^ n) (j x)) = j (forwardShift ((forwardShift ^ n) x))
        rw [ih, intertwine]
    rw [powers]
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact j.inner_map_map _ _
  · have orbit (n : ℤ) (z : ℂ) :
        (U ^ n) (j (lp.single 2 0 z)) = lp.single 2 n z := by
      induction n using Int.inductionOn' (b := 0) with
      | zero =>
        rw [zpow_zero]
        change j (lp.single 2 0 z) = _
        apply lp.ext
        funext k
        rw [hj, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
        split_ifs <;> first | rfl | omega
      | succ k _ ih =>
        rw [add_comm, zpow_add, zpow_one]
        change U ((U ^ k) _) = _
        rw [ih, step, add_comm k]
      | pred k _ ih =>
        apply U.injective
        rw [step, sub_add_cancel]
        rw [← ih]
        change (U * U ^ (k-1)) _ = _
        have he := zpow_add U 1 (k-1)
        rw [zpow_one, show (1 : ℤ) + (k-1) = k by omega] at he
        rw [← he]
    apply top_unique
    intro y _
    apply Submodule.isClosed_topologicalClosure _ |>.mem_of_tendsto
      (lp.hasSum_single (by simp) y)
    filter_upwards with s
    apply Submodule.le_topologicalClosure _
    apply Submodule.sum_mem
    intro n _
    exact Submodule.subset_span ⟨n, lp.single 2 0 (y n), orbit n (y n)⟩
  · intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (j y) (U.symm (j x)) = inner ℂ y (forwardShift.adjoint x)
    rw [← U.inner_map_eq_flip, intertwine, j.inner_map_map,
      ContinuousLinearMap.adjoint_inner_right]

end FourVolumeAnalysis.AN09
