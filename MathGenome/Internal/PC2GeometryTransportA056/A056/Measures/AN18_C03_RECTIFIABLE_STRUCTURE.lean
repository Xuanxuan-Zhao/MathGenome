import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_RECTIFIABLE_STRUCTURE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GraphAtlas

open MeasureTheory Filter Set
open scoped NNReal ENNReal
namespace A056.RectifiableStructure

theorem parametrizations : RectifiableStructureSpec.parametrizations := graphAtlas

variable {m n : ℕ}

private def images (m n : ℕ) : Set (Set (E n)) :=
  {T | ∃ (K : Set (E m)) (f : E m → E n) (L : ℝ≥0),
    IsCompact K ∧ LipschitzWith L f ∧ T = f '' K}

private theorem covered {D : Set (Set (E n))} (hd : D ⊆ images m n)
    (hc : D.Countable) (S : Set (E n)) : CountablyRectifiable m (S ∩ ⋃₀ D) := by
  classical
  obtain ⟨T,hT⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have chart : ∀ i, T i ∈ images m n := by
    intro i
    have hi : T i ∈ insert ∅ D := hT.symm ▸ mem_range_self i
    rcases mem_insert_iff.mp hi with hi | hi
    · exact ⟨∅, fun _ => 0, 0, isCompact_empty, by intro x y; simp, by simp [hi]⟩
    exact hd hi
  unfold images at chart
  simp only [mem_ofPred_eq] at chart
  choose K f L hK hf he using chart
  refine ⟨K,f,fun i => ⟨L i,(hf i).lipschitzOnWith⟩,?_⟩
  have eq : ⋃₀ D = ⋃ i, f i '' K i := by
    rw [← show ⋃₀ insert ∅ D = ⋃₀ D by simp, hT, sUnion_range]
    exact congrArg iUnion (funext he)
  rw [eq, sdiff_eq_empty.mpr inter_subset_right, measure_empty]

theorem decomposition : RectifiableStructureSpec.decomposition := by
  intro m n hm hn S hs hfin
  have : IsFiniteMeasure ((H m).restrict S) := isFiniteMeasure_restrict.mpr hfin.ne
  have meas : ∀ T ∈ images m n, MeasurableSet T := by
    rintro _ ⟨K,f,L,hK,hf,rfl⟩
    exact (hK.image hf.continuous).measurableSet
  obtain ⟨D,hd,hc,hmax⟩ := Measure.exists_ae_subset_biUnion_countable
    ((H m).restrict S) meas
  have hD : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion hc (fun T ht => meas T (hd ht))
  refine ⟨S ∩ ⋃₀ D, S \ ⋃₀ D, hs.inter hD.nullMeasurableSet, hs.diff hD.nullMeasurableSet,
    disjoint_left.mpr (fun _ hx hy => hy.2 hx.2), inter_union_sdiff .., covered hd hc S, ?_⟩
  intro A ha
  obtain ⟨C,hC,hnull,hcharts⟩ := graphAtlas hm hn ha 1 one_pos
  have hall : ∀ᵐ x ∂H m, ∀ T ∈ C, x ∈ S → x ∈ T → x ∈ ⋃₀ D := by
    apply (ae_ball_iff hC).2
    intro T ht
    obtain ⟨K,f,L,_,hK,hf,he,_⟩ := hcharts T ht
    exact ae_imp_of_ae_restrict (hmax T ⟨K,f,L,hK,hf,he⟩)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hall, measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hnul
  rintro ⟨⟨hsx,hout⟩,hax⟩
  apply hnul
  refine ⟨hax, ?_⟩
  rintro ⟨T,ht,hxt⟩
  exact hout (hx T ht hsx hxt)

theorem uniqueness : RectifiableStructureSpec.uniqueness := by
  intro m n R U R' U' hr hu hr' hu' he
  have h := measure_eq_zero_iff_ae_notMem.mp (hu R' hr')
  have h' := measure_eq_zero_iff_ae_notMem.mp (hu' R hr)
  constructor <;> filter_upwards [he,h,h'] with x hx ha hb
  · change (x ∈ R ∨ x ∈ U) = (x ∈ R' ∨ x ∈ U') at hx
    change ¬ (x ∈ U ∧ x ∈ R') at ha
    change ¬ (x ∈ U' ∧ x ∈ R) at hb
    change (x ∈ R) = (x ∈ R')
    have hiff := Iff.of_eq hx
    apply propext
    tauto
  · change (x ∈ R ∨ x ∈ U) = (x ∈ R' ∨ x ∈ U') at hx
    change ¬ (x ∈ U ∧ x ∈ R') at ha
    change ¬ (x ∈ U' ∧ x ∈ R) at hb
    change (x ∈ U) = (x ∈ U')
    have hiff := Iff.of_eq hx
    apply propext
    tauto

end A056.RectifiableStructure
