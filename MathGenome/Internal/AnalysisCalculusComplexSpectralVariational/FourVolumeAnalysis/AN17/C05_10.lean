import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_09
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_10
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_09
noncomputable section
namespace FourVolumeAnalysis.AN17
open Splitting Filter Topology Metric
universe u
namespace SaddleExample
variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Y Z : Submodule ℝ X} (h : Y.IsTopCompl Z)

private theorem level_eq (W : Submodule ℝ X) (A : Set W) [CompactSpace A]
    (F : X → ℝ) (hc : Continuous F) (a : ℝ)
    (hit : ∀ γ : admissible W A, ∃ q : A, a ≤ F (γ.val q))
    (upper : ∀ x : W, F x ≤ a) :
    minimaxLevel F (boundary W A) (inclusion W A) = a := by
  let i : admissible W A :=
    ⟨⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩, fun _ => rfl⟩
  have : Nonempty A := ⟨(hit i).choose⟩
  have : Nonempty (admissible W A) := ⟨i⟩
  have low (γ : admissible W A) : a ≤ maxEnergy F γ := by
    obtain ⟨q,hq⟩ := hit γ
    exact hq.trans ((maxEnergy_isGreatest hc γ).2 ⟨q,rfl⟩)
  refine le_antisymm ((ciInf_le (f := fun γ : admissible W A => maxEnergy F γ)
    ⟨a, Set.forall_mem_range.mpr low⟩ i).trans ?_) (le_ciInf low)
  obtain ⟨q,hq⟩ := (maxEnergy_isGreatest hc i).1
  rw [← hq]
  exact upper q.val

private theorem derivative_bound (ho : ∀ y : Y, ∀ z : Z, inner ℝ (y : X) (z : X) = 0)
    (x : X) : ‖x‖ ≤ ‖fderiv ℝ (J h) x‖ := by
  let y := PY Y Z h x
  let z := PZ Y Z h x
  have hs : (y : X) + (z : X) = x := Submodule.projectionL_add_projectionL_eq_self h x
  have hx : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [← hs, norm_add_sq_real, ho]
    simp
  let v := (y : X) - (z : X)
  have hv : ‖v‖ = ‖x‖ := by
    have he : ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hx, show v = (y : X) - (z : X) from rfl, norm_sub_sq_real, ho]
      simp
    nlinarith [norm_nonneg v, norm_nonneg x]
  have hd : fderiv ℝ (J h) x v = -(2 * ‖x‖ ^ 2) := by
    change fderiv ℝ ((fun t => ‖PZ Y Z h t‖ ^ 2) - (fun t => ‖PY Y Z h t‖ ^ 2)) x v = _
    rw [(((PZ Y Z h).hasFDerivAt.norm_sq).sub
      ((PY Y Z h).hasFDerivAt.norm_sq)).fderiv, hx]
    have hy : PY Y Z h v = y := by
      unfold v PY
      rw [map_sub, Submodule.projectionOntoL_apply_left,
        Submodule.projectionOntoL_apply_right, sub_zero]
    have hz : PZ Y Z h v = -z := by
      unfold v PZ
      rw [map_sub, Submodule.projectionOntoL_apply_right,
        Submodule.projectionOntoL_apply_left, zero_sub]
    change (2 • inner ℝ z (PZ Y Z h v)) - (2 • inner ℝ y (PY Y Z h v)) = _
    rw [hy, hz, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [two_smul]
    ring
  have hb := (fderiv ℝ (J h) x).le_opNorm v
  rw [hd, hv, norm_neg, Real.norm_of_nonneg (by positivity)] at hb
  nlinarith [norm_nonneg (fderiv ℝ (J h) x)]

private theorem K_le (x : X) : K h x ≤ 1 / 4 := by
  unfold K
  nlinarith [sq_nonneg (‖PZ Y Z h x‖ ^ 2 - 1), sq_nonneg ‖PY Y Z h x‖]

private theorem K_unit (z : Z) (hz : ‖z‖ = 1) : K h z = 1 / 4 := by
  norm_num [K, PY, PZ, Submodule.projectionOntoL_apply_right,
    Submodule.projectionOntoL_apply_left, hz]

private theorem noPS [CompleteSpace X] (hi : ¬ FiniteDimensional ℝ Z)
    (hK : ContDiff ℝ 1 (K h)) (crit : ∀ z : Z, ‖z‖ = 1 → fderiv ℝ (K h) (z : X) = 0) :
    ¬ PalaisSmaleAt (K h) hK (1 / 4) := by
  let b := Module.Free.chooseBasis ℝ Z
  have : Infinite (Module.Free.ChooseBasisIndex ℝ Z) := by
    by_contra! hf
    exact hi (Module.Finite.of_basis b)
  let f := Infinite.natEmbedding (Module.Free.ChooseBasisIndex ℝ Z)
  let v := InnerProductSpace.gramSchmidtNormed ℝ (b ∘ f)
  have hv : Orthonormal ℝ v :=
    InnerProductSpace.gramSchmidtNormed_orthonormal (b.linearIndependent.comp f f.injective)
  intro ps
  obtain ⟨φ,x,hφ,hx⟩ := ps (fun n => (v n : X))
    (by simp only [K_unit h _ (hv.1 _)]; exact tendsto_const_nhds)
    (by simp only [crit _ (hv.1 _), norm_zero]; exact tendsto_const_nhds)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq 1 one_pos
  have hd : dist (v (φ N)) (v (φ (N+1))) < 1 := hN N le_rfl (N+1) (Nat.le_succ _)
  rw [dist_eq_norm] at hd
  have he : ‖v (φ N) - v (φ (N+1))‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hv.1, hv.1, hv.2 (hφ (Nat.lt_succ_self N)).ne]
    norm_num
  nlinarith [norm_nonneg (v (φ N) - v (φ (N+1)))]

end SaddleExample
open SaddleExample

theorem saddleAndSphere_conditional
    (link : Splitting.Expected.cylinderLinking.{u}) : AN17.Expected.saddleAndSphere.{u} := by
  intro X _ _ _ Y Z _ h ho _hdim
  have cy : ContDiff ℝ 1 (fun x => ‖PY Y Z h x‖ ^ 2) :=
    (PY Y Z h).contDiff.norm_sq ℝ
  have cz : ContDiff ℝ 1 (fun x => ‖PZ Y Z h x‖ ^ 2) :=
    (PZ Y Z h).contDiff.norm_sq ℝ
  have : ProperSpace Y := FiniteDimensional.proper_real Y
  constructor
  · have cj : ContDiff ℝ 1 (J h) := cz.sub cy
    refine ⟨cj, ?_, ?_⟩
    · intro v _ hv
      refine ⟨id, 0, strictMono_id, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => derivative_bound h ho (v n)) hv
    · intro R hR
      have : CompactSpace (D Y R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      apply level_eq Y (D Y R) _ cj.continuous
      · intro γ
        obtain ⟨q,hq⟩ := saddle_intersection Y Z h hR γ
        refine ⟨q, ?_⟩
        unfold J PY
        rw [Submodule.projectionOntoL_apply_eq_zero_of_mem_right h hq, norm_zero]
        nlinarith [sq_nonneg ‖PZ Y Z h (γ.val q)‖]
      · intro y
        simp [J, PZ, Submodule.projectionOntoL_apply_right]
  · intro hi
    have ck : ContDiff ℝ 1 (K h) := by
      unfold K
      simp_rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact (cy.neg.add (contDiff_const.mul cz)).sub (contDiff_const.mul (cz.pow 2))
    have crit (z : Z) (hz : ‖z‖ = 1) : fderiv ℝ (K h) (z : X) = 0 := by
      have hm : IsLocalMax (K h) (z : X) :=
        Filter.Eventually.of_forall fun x => (K_le h x).trans_eq (K_unit h z hz).symm
      exact hm.fderiv_eq_zero
    refine ⟨ck, noPS h hi ck crit, fun z hz => ⟨K_unit h z hz, crit z hz⟩, ?_⟩
    intro e he
    have : CompactSpace (Q Y e 2) := isCompact_iff_compactSpace.mp
      (((isCompact_closedBall (0 : Y) 2).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2))).image
        (cylinder_geometry Y Z h e he 2 (by norm_num)).1.continuous)
    apply level_eq (plane Y e) (Q Y e 2) _ ck.continuous
    · intro γ
      obtain ⟨q,z,hz,hq⟩ := (link Y Z h e he 1 2 one_pos (by norm_num)).1 γ
      refine ⟨q, ?_⟩
      rw [hq, K_unit h z (by simpa [S, mem_sphere] using hz)]
    · exact fun x => K_le h x

end FourVolumeAnalysis.AN17

universe v8_closure_0b89166ce0c789b7_u0
theorem _root_.«FourVolumeAnalysis».«AN17».«saddleAndSphere» : _root_.«FourVolumeAnalysis».«AN17».«Expected».«saddleAndSphere».{v8_closure_0b89166ce0c789b7_u0} :=
  @_root_.«FourVolumeAnalysis».«AN17».«saddleAndSphere_conditional».{v8_closure_0b89166ce0c789b7_u0} (@_root_.«FourVolumeAnalysis».«AN17».«Splitting».«cylinderLinking».{v8_closure_0b89166ce0c789b7_u0})
