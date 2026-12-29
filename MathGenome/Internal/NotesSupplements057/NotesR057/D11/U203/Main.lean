import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U203.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U203.Classes
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U203.Endpoint

/-! R057-D11-203. Bilinearity on completed Lebesgue classes. -/
open MeasureTheory Filter D11.Ch03 D11.Ch11.ConvolutionBound
open D11.Ch10.QuotientConstruction Specs.D11.Ch03.LebesgueMeasures
open scoped ENNReal

namespace NotesR057.D11.U203
open Classes

theorem classLaws : Specs.NotesR057.D11.U203.classLaws := by
  intro d _ 𝕜 _ _ _ p hp
  let := lebesgueSpace_value d
  let C := classConvolution d 𝕜 p
  have coeC (a : Lp 𝕜 1 (lebesgue_value d)) (b : Lp 𝕜 p (lebesgue_value d)) :
      ⇑(C a b) =ᵐ[lebesgue_value d] convolution d a b := by
    unfold C classConvolution Specs.NotesR057.D11.U203.Classes.classConvolution_value
    exact MemLp.coeFn_toLp _
  have existsAE (a : Lp 𝕜 1 (lebesgue_value d)) (b : Lp 𝕜 p (lebesgue_value d)) :=
    (young d 𝕜 p hp.out a b (Lp.stronglyMeasurable a).measurable
      (Lp.stronglyMeasurable b).measurable (Lp.memLp a) (Lp.memLp b)).1
  intro _ k l f g
  have hk := ae_eq_rfl (μ := lebesgue_value d) (f := (k : Point d → 𝕜))
  have hf := ae_eq_rfl (μ := lebesgue_value d) (f := (f : Point d → 𝕜))
  refine ⟨?_, ?_, fun c => ?_, fun c => ?_⟩
  · apply Lp.ext
    have h := (representative_independence d 𝕜 _ _ _ _ (Lp.coeFn_add k l) hf).2
    refine (coeC (k+l) f).trans ((EventuallyEq.of_eq h).trans ?_)
    refine EventuallyEq.trans ?_ (((coeC k f).symm.add (coeC l f).symm).trans
      (Lp.coeFn_add _ _).symm)
    filter_upwards [existsAE k f, existsAE l f] with x hx hy
    exact (bilinearity d 𝕜 k l f g x).1 hx hy
  · apply Lp.ext
    have h := (representative_independence d 𝕜 _ _ _ _ hk (Lp.coeFn_add f g)).2
    refine (coeC k (f+g)).trans ((EventuallyEq.of_eq h).trans ?_)
    refine EventuallyEq.trans ?_ (((coeC k f).symm.add (coeC k g).symm).trans
      (Lp.coeFn_add _ _).symm)
    filter_upwards [existsAE k f, existsAE k g] with x hx hy
    exact (bilinearity d 𝕜 k l f g x).2.1 hx hy
  · apply Lp.ext
    have h := (representative_independence d 𝕜 _ _ _ _ (Lp.coeFn_smul c k) hf).2
    refine (coeC (c • k) f).trans ((EventuallyEq.of_eq h).trans ?_)
    refine EventuallyEq.trans ?_ (((coeC k f).symm.const_smul c).trans (Lp.coeFn_smul c _).symm)
    exact Eventually.of_forall fun x => (bilinearity d 𝕜 k l f g x).2.2.1 c
  · apply Lp.ext
    have h := (representative_independence d 𝕜 _ _ _ _ hk (Lp.coeFn_smul c f)).2
    refine (coeC k (c • f)).trans ((EventuallyEq.of_eq h).trans ?_)
    refine EventuallyEq.trans ?_ (((coeC k f).symm.const_smul c).trans (Lp.coeFn_smul c _).symm)
    exact Eventually.of_forall fun x => (bilinearity d 𝕜 k l f g x).2.2.2 c

theorem oneLaws : Specs.NotesR057.D11.U203.oneLaws := by
  intro d _ 𝕜 _ _ _
  let := lebesgueSpace_value d
  dsimp only
  rw [eq_l1 d 𝕜]
  intro k f g
  obtain ⟨_, _, _, _, hc, ha, _⟩ := D11.Ch11.ConvolutionYoung.l1_algebra d 𝕜 k f g
  exact ⟨hc, ha⟩

theorem projectLaws : Specs.NotesR057.D11.U203.projectLaws := by
  intro d _ 𝕜 _ _ _ p hp
  let := lebesgueSpace_value d
  dsimp only
  intro k l f g
  let E := nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) p
  let A := nativeLinearIsometryEquiv (𝕜 := 𝕜) (lebesgue_value d) 1
  obtain ⟨hl, hr, sl, sr⟩ := classLaws d 𝕜 p (A k) (A l) (E f) (E g)
  refine ⟨E.injective ?_, E.injective ?_, fun c => E.injective ?_, fun c => E.injective ?_⟩
  all_goals simp only [E, map_add, map_smul, project_apply d 𝕜 p]
  · exact hl
  · exact hr
  · exact sl c
  · exact sr c

theorem convolutionBound : Specs.NotesR057.D11.U203.convolutionBound :=
  ⟨classLaws, representatives, norm_le, endpoint, eq_l1, oneLaws, projectLaws,
    project_apply, project_representatives, project_norm_le⟩

end NotesR057.D11.U203
