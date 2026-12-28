import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellGrid
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
open VariationalNotes.Sobolev (Domain VectorTest)
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)

namespace FourVolumeAnalysis.AN17.CellGrid

variable {m n k : ℕ}

theorem localCoord_smooth (i : Index n k) : ContDiff ℝ ∞ (localCoord i) :=
  (contDiff_id.sub contDiff_const).const_smul (k : ℝ)

theorem cell_open (i : Index n k) : IsOpen (cell i) :=
  (unitCube n).isOpen.preimage (localCoord_smooth i).continuous

variable [NeZero k]

theorem cell_iff (i : Index n k) (x : Domain n) :
    x ∈ cell i ↔ ∀ j, (i j).val < (k : ℝ) * x j ∧
      (k : ℝ) * x j < ((i j).val : ℝ) + 1 := by
  change localCoord i x ∈ ⋂ j : Fin n, (fun y : Domain n => y j) ⁻¹' Ioo (0 : ℝ) 1 ↔ _
  rw [mem_iInter]
  apply forall_congr'
  intro j
  change (0 < (k : ℝ) * (x j - side k * (i j).val) ∧
    (k : ℝ) * (x j - side k * (i j).val) < 1) ↔ _
  rw [mul_sub, ← mul_assoc, side, mul_inv_cancel₀ (by exact_mod_cast NeZero.ne k), one_mul]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem cell_subset (i : Index n k) : cell i ⊆ (unitCube n : Set (Domain n)) := by
  intro x hx
  refine mem_iInter.mpr fun j => ?_
  change 0 < x j ∧ x j < 1
  have h := (cell_iff i x).mp hx j
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hi : ((i j).val : ℝ) + 1 ≤ k := by exact_mod_cast (i j).isLt
  constructor
  · exact pos_of_mul_pos_right (lt_of_le_of_lt (Nat.cast_nonneg _) h.1) hk.le
  · exact (mul_lt_mul_iff_right₀ hk).mp (by rw [mul_one]; exact h.2.trans_le hi)

theorem cell_unique {i l : Index n k} {x : Domain n} (hi : x ∈ cell i)
    (hl : x ∈ cell l) : i = l := by
  funext j
  have a := (cell_iff i x).mp hi j
  have b := (cell_iff l x).mp hl j
  apply Fin.ext
  have h₁ : (i j).val < (l j).val + 1 := by exact_mod_cast a.1.trans b.2
  have h₂ : (l j).val < (i j).val + 1 := by exact_mod_cast b.1.trans a.2
  omega

theorem smooth : Spec.smooth := by
  intro m n k _ φ
  have hd : ContDiff ℝ ∞ (insert φ) := by
    apply ContDiff.sum
    intro i _
    exact ((φ i).contDiff.comp (localCoord_smooth i)).const_smul _
  let K := fun i => localCoord i ⁻¹' tsupport (φ i)
  have hc : IsCompact (⋃ i, K i) := by
    apply isCompact_iUnion
    intro i
    let g := fun y : Domain n => side k • y + corner i
    refine ((φ i).hasCompactSupport.image (show Continuous g from
      (continuous_id.const_smul (side k)).add (continuous_const (y := corner i)))).of_isClosed_subset
        ((isClosed_tsupport _).preimage (localCoord_smooth i).continuous) ?_
    intro x hx
    refine ⟨localCoord i x, hx, ?_⟩
    simp [g, localCoord, side, inv_smul_smul₀ (show (k : ℝ) ≠ 0 by exact_mod_cast NeZero.ne k)]
  have hs : tsupport (insert φ) ⊆ ⋃ i, K i := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra h
    apply hx
    apply Finset.sum_eq_zero
    intro i _
    have ho : localCoord i x ∉ tsupport (φ i) := fun he => h (mem_iUnion.mpr ⟨i, he⟩)
    rw [image_eq_zero_of_notMem_tsupport ho, smul_zero]
  refine ⟨⟨insert φ, hd, hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩, rfl⟩
  exact iUnion_subset fun i _ hx => cell_subset i ((φ i).tsupport_subset hx)

theorem insert_on (φ : Index n k → Test m n) (i : Index n k) {x : Domain n}
    (hx : x ∈ cell i) : insert φ x = side k • φ i (localCoord i x) := by
  unfold insert
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hji
  have ht : localCoord j x ∉ tsupport (φ j) :=
    fun h => hji (cell_unique (i := j) ((φ j).tsupport_subset h) hx)
  rw [image_eq_zero_of_notMem_tsupport ht, smul_zero]

theorem gradientOn : Spec.gradientOn := by
  intro m n k _ φ i x hx
  ext ij
  have hg : DifferentiableAt ℝ (fun y => φ i y ij.1) (localCoord i x) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => ℝ) ij.1).differentiableAt.comp _
      ((φ i).contDiff.differentiable (by simp) _)
  have hl : HasFDerivAt (localCoord i) ((k : ℝ) • ContinuousLinearMap.id ℝ (Domain n)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (corner i)).const_smul (k : ℝ)
  have hd := (hg.hasFDerivAt.comp x hl).const_smul (side k)
  have he : (fun y => insert φ y ij.1) =ᶠ[𝓝 x]
      (side k • ((fun y => φ i y ij.1) ∘ localCoord i)) := by
    filter_upwards [(cell_open i).mem_nhds hx] with y hy
    rw [insert_on φ i hy]
    rfl
  simp only [classicalGradient, WithLp.ofLp_toLp, he.fderiv_eq (𝕜 := ℝ), hd.fderiv,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul]
  exact inv_smul_smul₀ (show (k : ℝ) ≠ 0 by exact_mod_cast NeZero.ne k) _

omit [NeZero k] in
theorem outside (φ : Index n k → Test m n) {x : Domain n}
    (hx : ∀ i : Index n k, x ∉ cell i) : insert φ =ᶠ[𝓝 x] 0 := by
  have ha : ∀ᶠ y in 𝓝 x, ∀ i, φ i (localCoord i y) = 0 := by
    apply eventually_all.mpr
    intro i
    have ht : localCoord i x ∉ tsupport (φ i) := fun h => hx i ((φ i).tsupport_subset h)
    exact (localCoord_smooth i).continuous.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp ht)
  filter_upwards [ha] with y hy
  simp [insert, hy]

theorem bounds : Spec.bounds := by
  intro m n k _ φ x
  have hp : 0 ≤ side k := inv_nonneg.mpr (Nat.cast_nonneg _)
  by_cases h : ∃ i : Index n k, x ∈ cell i
  · obtain ⟨i,hi⟩ := h
    rw [gradientOn φ i x hi, insert_on φ i hi, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    exact ⟨fun _ _ hb => mul_le_mul_of_nonneg_left (hb i _) hp, fun _ _ hb => hb i _⟩
  have he := outside φ (not_exists.mp h)
  have hg : classicalGradient (insert φ) x = 0 := by
    ext ij
    have hz : (fun y => insert φ y ij.1) =ᶠ[𝓝 x] Function.const (Domain n) (0 : ℝ) := by
      filter_upwards [he] with y hy
      rw [hy]
      rfl
    simp [classicalGradient, hz.fderiv_eq (𝕜 := ℝ)]
  rw [hg, he.eq_of_nhds, Pi.zero_apply, norm_zero, norm_zero]
  exact ⟨fun _ hc _ => mul_nonneg hp hc, fun _ hc _ => hc⟩

omit [NeZero k] in
theorem integral_cell (i : Index n k) (g : Domain n → ℝ) :
    (∫ x in cell i, g (localCoord i x)) =
      side k ^ n * ∫ y in (unitCube n : Set (Domain n)), g y := by
  let G := (unitCube n : Set (Domain n)).indicator g
  rw [← integral_indicator (cell_open i).measurableSet,
    ← integral_indicator (unitCube n).isOpen.measurableSet]
  have he : (cell i).indicator (fun x => g (localCoord i x)) =
      fun x => G (localCoord i x) := by
    funext x
    by_cases hx : x ∈ cell i
    · rw [indicator_of_mem hx, show G (localCoord i x) = _ from indicator_of_mem (show localCoord i x ∈ (unitCube n : Set (Domain n)) from hx) g]
    · rw [indicator_of_notMem hx]
      exact (indicator_of_notMem (show localCoord i x ∉ (unitCube n : Set (Domain n)) from hx) g).symm
  rw [he]
  have ht := integral_sub_right_eq_self (μ := volume)
    (fun x : Domain n => G ((k : ℝ) • x)) (corner i)
  refine ht.trans ?_
  have hs := Measure.integral_comp_inv_smul_of_nonneg volume G
    (show 0 ≤ side k from inv_nonneg.mpr (Nat.cast_nonneg _))
  have hr : Module.finrank ℝ (Domain n) = n := finrank_euclideanSpace_fin
  rw [hr, smul_eq_mul, side, inv_inv] at hs
  exact hs

theorem energy : Spec.energy := by
  intro m n k _ φ i A f _
  refine Eq.trans ?_ (integral_cell i (fun y => f (A + classicalGradient (φ i) y)))
  apply setIntegral_congr_fun (cell_open i).measurableSet
  intro x hx
  simp only [gradientOn φ i x hx]

end FourVolumeAnalysis.AN17.CellGrid
