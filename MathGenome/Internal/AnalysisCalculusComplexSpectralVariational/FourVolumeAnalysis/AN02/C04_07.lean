import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.D04.C06.SlicingAndMoments

noncomputable section
namespace FourVolumeAnalysis.AN02.Integration
open D04 D04.SlicingAndMoments

private theorem scalarInterval (v : E 1 → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hi : Integrable v (Darboux.intervalBox a b hab)) :
    IntervalIntegrable (fun t => v (Darboux.scalarPoint t)) MeasureTheory.volume a b ∧
    lowerIntegral v (Darboux.intervalBox a b hab) =
      ∫ t in a..b, v (Darboux.scalarPoint t) := by
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hm : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    ((MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm _).trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  let Q := Darboux.intervalBox a b hab
  have he : e ⁻¹' carrier Q = Set.Icc a b := by
    ext t
    exact ⟨fun h => h 0, fun h _ => h⟩
  constructor
  · have h := (hm.integrableOn_comp_preimage e.measurableEmbedding).mpr
      (MeasureBridge.box_integrableOn v Q hi)
    rw [he] at h
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr h
  · have h := hm.setIntegral_preimage_emb e.measurableEmbedding v (carrier Q)
    rw [he, MeasureTheory.integral_Icc_eq_integral_Ioc] at h
    rw [intervalIntegral.integral_of_le hab]
    exact (MeasureBridge.box_integral_eq v Q hi).trans h.symm

theorem regionsBetweenGraphs :
  ∀ {p : ℕ}, 0 < p → ∀ (A : Set (E p)), Jordan A →
  ∀ (a b : closure A → ℝ), Continuous a → Continuous b → (∀ x, a x ≤ b x) →
  let l := closureExtension a
  let u := closureExtension b
  let S := between A l u true true
  Bornology.IsBounded S ∧ Jordan S ∧
  RegionIntegrable (fun x : A => u x - l x) ∧
  ∀ il iu : Bool,
    let T := between A l u il iu
    Jordan T ∧ volume T = regionIntegral (fun x : A => u x - l x) ∧
    ∀ f : closure S → ℝ, Continuous f →
      let F := closureExtension f
      let g := fun x : A => ∫ t in l x..u x, F (stackPoint x t)
      (∀ x : A, IntervalIntegrable (fun t => F (stackPoint x t)) MeasureTheory.volume
          (l x) (u x) ∧ sliceIntegral l u F x = g x) ∧
      RegionIntegrable (fun z : T => F z) ∧ RegionIntegrable g ∧
      regionIntegral (fun z : T => F z) = regionIntegral g
:= by
  intro p _hp A hA a b ha hb hab l u S
  have hl : ContinuousOn l (closure A) := (closureExtension_property a).2 ha
  have hu : ContinuousOn u (closure A) := (closureExtension_property b).2 hb
  have hlu (x : E p) (hx : x ∈ closure A) : l x ≤ u x := by
    exact le_trans (le_of_eq ((closureExtension_property a).1 ⟨x, hx⟩))
      ((hab ⟨x, hx⟩).trans (le_of_eq ((closureExtension_property b).1 ⟨x, hx⟩).symm))
  obtain ⟨hs, hj, hslice⟩ := slicing A l u hA hl hu hlu
  obtain ⟨hd, hv⟩ := between_volume A l u hA hl hu hlu
  refine ⟨hs, hj, hd, ?_⟩
  intro il iu T
  obtain ⟨ht, hend⟩ := endpoints A l u hA hl hu hlu il iu
  refine ⟨ht, ?_, ?_⟩
  · have h := (hend (fun _ => 1) continuousOn_const).2
    exact (JordanRegions.regionIntegral_one T).symm.trans
      (h.trans ((JordanRegions.regionIntegral_one S).trans hv))
  intro f hf F g
  have hc : ContinuousOn F (closure S) := (closureExtension_property f).2 hf
  obtain ⟨hi, he⟩ := hend F hc
  obtain ⟨_, hbox, hg, heq⟩ := hslice F hc
  have hscalar (x : A) : IntervalIntegrable (fun t => F (stackPoint x t))
      MeasureTheory.volume (l x) (u x) ∧ sliceIntegral l u F x = g x := by
    have h := hbox x x.property
    have hx := hlu x (subset_closure x.property)
    change _ ∧ lowerIntegral (fun y => F (Darboux.productPoint x y)) (sliceBox l u x) = _
    rw [sliceBox_eq_interval l u x hx] at h ⊢
    exact scalarInterval _ _ _ hx h
  have eg : (fun x : A => sliceIntegral l u F x) = g := funext fun x => (hscalar x).2
  rw [eg] at hg heq
  exact ⟨hscalar, hi, hg, he.trans heq⟩

end FourVolumeAnalysis.AN02.Integration
