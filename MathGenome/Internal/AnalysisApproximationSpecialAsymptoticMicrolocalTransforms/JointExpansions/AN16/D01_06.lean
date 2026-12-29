import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D01_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ChordMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_04

noncomputable section
open MeasureTheory Complex JointExpansions.AN19
namespace JointExpansions.AN16.D01_06

private lemma planarIntegral (u : SchwartzMap (E 2) ℂ) (x : E 2) :
    let K := integrand (R u) x
    (∀ w, Integrable (K w)) ∧
    Integrable (Function.uncurry K) ((surfaceMeasure 2).prod volume) ∧
    u x = (2 * (2 * (Real.pi : ℂ))^2)⁻¹ *
      ∫ w, ∫ r, K w r ∂volume ∂surfaceMeasure 2 := by
  let H := fun w : Direction 2 => C05_04.kernel u (2-1) 0 w (dot x w.val)
  have eq : integrand (R u) x = H := by
    funext w r
    unfold integrand
    rw [C05_02.slice (n := 2) le_rfl u w r]
    simp [H, C05_04.kernel]
  dsimp only
  rw [eq]
  obtain ⟨⟨B,hB,hbound⟩,hi,_⟩ := C05_04.offset (n := 2) le_rfl u 0
  refine ⟨fun w => (hi w _).1, ?_, ?_⟩
  · have : IsFiniteMeasure (surfaceMeasure 2) := by
      unfold surfaceMeasure euclideanVolume
      infer_instance
    have hc := (FourierScale.l1 u u.integrable).1
    have cont : Continuous (Function.uncurry H) := by
      unfold Function.uncurry H C05_04.kernel dot
      fun_prop
    exact (hB.comp_snd (surfaceMeasure 2)).mono' cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hbound z.1 (dot x z.1.val) z.2)
  · have he := ((C05_04.inverse (n := 2) le_rfl u x).2.2 []).2.2.1
    simp only [C05_04.partials, C05_04.symbol, List.map_nil, List.prod_nil, one_mul] at he
    rw [C05_04.planar u x, he, ← mul_assoc]
    change _ * _ = _ * _
    congr 1
    ring

private lemma recover (f : Hyperboloid → ℂ) (hf : IsHyperbolicTest f) (x : ↥kleinDisk) :
    let K := integrand (kleinData f) x.val
    (∀ w, Integrable (K w)) ∧
    Integrable (Function.uncurry K) ((surfaceMeasure 2).prod volume) ∧
    f (kappa x) = (↑(1 - ‖x.val‖^2 : ℝ) / (2 * (2 * (Real.pi : ℂ))^2)) *
      ∫ w, ∫ r, K w r ∂volume ∂surfaceMeasure 2 := by
  obtain ⟨hd,hs⟩ := ChordMeasure.extension f hf
  let u := hs.toSchwartzMap hd
  rw [ChordMeasure.reduction f hf]
  obtain ⟨hi,hj,hu⟩ := planarIntegral u x.val
  refine ⟨hi,hj,?_⟩
  have hx : ‖x.val‖ < 1 := x.property
  have hp : 0 < 1 - ‖x.val‖^2 := by nlinarith [norm_nonneg x.val]
  rw [div_eq_mul_inv, mul_assoc]
  erw [← hu]
  change _ = _ * kleinObject f x.val
  rw [kleinObject, dif_pos x.property, Complex.real_smul, ofReal_inv,
    mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hp.ne')]

theorem hyperbolic : Expected.hyperbolic := by
  refine ⟨KleinChords.disk, KleinChords.chords, ChordMeasure.extension,
    ChordMeasure.reduction, recover, ?_⟩
  intro f h hf hh he
  have eq : kleinData f = kleinData h := by
    funext w p
    unfold kleinData
    split
    · rw [he w p (by assumption)]
    · rfl
  funext X
  obtain ⟨hx, hk⟩ := KleinChords.disk.1 X
  let x : ↥kleinDisk := ⟨kleinProjection X,hx⟩
  have hX : kappa x = X := Subtype.ext hk
  rw [← hX, (recover f hf x).2.2, (recover h hh x).2.2, eq]

end JointExpansions.AN16.D01_06
