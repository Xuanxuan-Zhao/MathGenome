import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_LOSS_HAAR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_HAAR
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

import Mathlib.Topology.Separation.Connected

noncomputable section
namespace JointExpansions.AN13
namespace DiskMotion

abbrev Disk := Metric.closedBall (0 : ℂ) 1

def innerPoint (z : Circle) : Disk :=
  ⟨(z : ℂ) / 2, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div]
    norm_num⟩

def outer (z : Circle) : Disk := ⟨z.val, by simp⟩

theorem infiniteCircle : Infinite Circle := by
  let : Nontrivial Circle := ⟨-1, 1, Circle.neg_ne_self 1⟩
  exact PreconnectedSpace.infinite

theorem motion (m : ℕ) :
    ∃ x : Circle → Fin (m+2) → Disk, (∀ z, Function.Injective (x z)) ∧
      (∀ i, Continuous fun z => x z i) ∧
      ∀ z i, x (-z) i = x z (Equiv.swap 0 1 i) := by
  let := infiniteCircle
  let f : Fin m → Circle := fun i => Infinite.natEmbedding Circle i.val
  let y : Fin m → Disk := outer ∘ f
  have hy : Function.Injective y := by
    intro i j h
    exact Fin.ext ((Infinite.natEmbedding Circle).injective
      (Subtype.ext (congrArg (fun u : Disk => u.val) h)))
  have sep (z : Circle) (i : Fin m) : y i ≠ innerPoint z := by
    intro h
    have hh := congrArg (fun u : Disk => ‖u.val‖) h
    change ‖(f i : ℂ)‖ = ‖(z : ℂ) / 2‖ at hh
    norm_num [norm_div] at hh
  have hc : Continuous innerPoint :=
    Continuous.subtype_mk (continuous_subtype_val.div_const _) _
  refine ⟨fun z => Fin.cons (innerPoint z) (Fin.cons (innerPoint (-z)) y), ?_, ?_, ?_⟩
  · intro z
    rw [Fin.cons_injective_iff, Fin.cons_injective_iff]
    refine ⟨?_, fun ⟨i,h⟩ => sep (-z) i h, hy⟩
    rintro ⟨i,hi⟩
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero] at hi
      apply Circle.neg_ne_self z
      apply Subtype.ext
      exact (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp
        (congrArg (fun u : Disk => u.val) hi)
    | succ i => exact sep z i (by simpa using hi)
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hc
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa [Function.comp_def] using hc.comp continuous_neg
      | succ i => simp only [Fin.cons_succ]; exact continuous_const
  · intro z i
    have h1 : (1 : Fin (m+2)) = Fin.succ 0 := rfl
    rw [h1]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        have hne : i.succ.succ ≠ (0 : Fin (m+1)).succ :=
          fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne]
        simp

end DiskMotion

theorem lossHaar : Expected.lossHaar := by
  intro K _ e he V _ d hd hdim h
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d-2, by omega⟩
  obtain ⟨x, hx, hc, hs⟩ := DiskMotion.motion m
  let B := LinearEquiv.ofFinrankEq (R := ℝ) (Fin (m+2) → ℝ) V
    (by rw [Module.finrank_pi, Fintype.card_fin, hdim])
  let L := fun z => (nodeEval V (e ∘ x z)).comp B.toLinearMap
  let A := fun z => LinearMap.toMatrix' (L z)
  let D := fun z => (A z).det
  have hD : Continuous D := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [A, LinearMap.toMatrix'_apply]
    exact (B (Pi.single j 1)).val.continuous.comp (he.continuous.comp (hc i))
  have hn (z : Circle) : D z ≠ 0 := by
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro w
    obtain ⟨v,hv⟩ := (h _ (he.injective.comp (hx z))).2 w
    refine ⟨B.symm v, ?_⟩
    rw [show A z = LinearMap.toMatrix' (L z) from rfl, LinearMap.toMatrix'_mulVec]
    simpa [L] using hv
  have hop : D (-1) = -D 1 := by
    have ha : A (-1) = (A 1).submatrix (Equiv.swap 0 1) id := by
      ext i j
      simp only [A, Matrix.submatrix_apply, LinearMap.toMatrix'_apply, id_eq]
      change (B (Pi.single j 1)).val (e (x (-1) i)) =
        (B (Pi.single j 1)).val (e (x 1 (Equiv.swap 0 1 i)))
      rw [hs]
    unfold D
    rw [ha, Matrix.det_permute, Equiv.Perm.sign_swap (by simp)]
    simp
  have hz : 0 ∈ Set.range D := by
    rcases le_total (D 1) 0 with hp | hp
    · exact intermediate_value_univ 1 (-1) hD ⟨hp, by linarith⟩
    · exact intermediate_value_univ (-1) 1 hD ⟨by linarith, hp⟩
  obtain ⟨z,hz⟩ := hz
  exact hn z hz

open DiskMotion in
theorem cubeLossHaar : Expected.cubeLossHaar := by
  intro n hn a b hab V _ d hd hdim hu
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  let scale := fun t : ℝ => (a+b+(b-a)*t)/2
  have bounds (t : ℝ) (ht : |t| ≤ 1) : scale t ∈ Set.Icc a b := by
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    unfold scale
    constructor <;> nlinarith
  have inj : Function.Injective scale := by
    intro s t h
    unfold scale at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') (by linarith)
  have hnrm (z : Disk) : ‖z.val‖ ≤ 1 := by
    simpa using Metric.mem_closedBall.mp z.property
  let e : Disk → Fin (k+2) → Set.Icc a b := fun z i =>
    if i = 0 then ⟨scale z.val.re, bounds _ ((Complex.abs_re_le_norm _).trans (hnrm z))⟩
    else ⟨scale z.val.im, bounds _ ((Complex.abs_im_le_norm _).trans (hnrm z))⟩
  have he : Topology.IsEmbedding e := by
    have hc : Continuous e := by
      apply continuous_pi
      intro i
      by_cases hi : i = 0 <;> simp only [e, hi, ↓reduceIte, scale] <;> fun_prop
    apply (hc.isClosedEmbedding _).isEmbedding
    intro z w h
    apply Subtype.ext
    apply Complex.ext
    · apply inj
      simpa [e] using congrArg Subtype.val (congrFun h 0)
    · apply inj
      simpa [e] using congrArg Subtype.val (congrFun h 1)
  have hsize : ↑d ≤ (Set.univ : Set (Fin (k+2) → Set.Icc a b)).encard := by
    let := infiniteCircle
    have ho : Function.Injective outer := fun _ _ h =>
      Subtype.ext (congrArg (fun u : Disk => u.val) h)
    exact (Set.le_encard_iff_exists_fin_injective _ d).mpr
      ⟨_, fun _ => Set.mem_univ _, he.injective.comp
        (ho.comp ((Infinite.natEmbedding Circle).injective.comp Fin.val_injective))⟩
  exact lossHaar e he V hd hdim ((haar_uniqueness V (by omega) hsize hdim).mp hu)

end JointExpansions.AN13
