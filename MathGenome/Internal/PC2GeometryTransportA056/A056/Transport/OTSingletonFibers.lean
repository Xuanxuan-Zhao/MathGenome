import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSingletonFibers
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_02

open MeasureTheory Set
namespace A056.OT

private theorem selectOnUniqueSections {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {R : Set (X × Y)} (hR : IsClosed R) (y₀ : Y)
    {B : Set X} (hB : MeasurableSet B)
    (hu : ∀ x ∉ B, Set.Subsingleton {y : Y | (x, y) ∈ R}) :
    ∃ T : X → Y, Measurable T ∧ ∀ x ∉ B, ∀ y, (x, y) ∈ R → y = T x := by
  classical
  let D := (Prod.fst '' R) \ B
  have hD : MeasurableSet D :=
    (isClosedMap_fst_of_compactSpace _ hR).measurableSet.diff hB
  have hex (x : X) (hx : x ∈ D) : ∃ y, (x, y) ∈ R := by
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := hx.1
    exact ⟨b, hab⟩
  let T (x : X) := if hx : x ∈ D then (hex x hx).choose else y₀
  have hmem (x : X) (hx : x ∈ D) : (x, T x) ∈ R := by
    rw [show T x = _ from dif_pos hx]
    exact (hex x hx).choose_spec
  have heq (x : X) (hx : x ∉ B) (y : Y) (hy : (x,y) ∈ R) : y = T x :=
    hu x hx hy (hmem x ⟨⟨(x,y), hy, rfl⟩, hx⟩)
  refine ⟨T, measurable_of_isClosed fun s hs => ?_, heq⟩
  let P := Prod.fst '' (R ∩ Prod.snd ⁻¹' s)
  have hP : IsClosed P :=
    isClosedMap_fst_of_compactSpace _ (hR.inter (hs.preimage continuous_snd))
  have pre : T ⁻¹' s = (D ∩ P) ∪ (Dᶜ ∩ (fun _ : X => y₀) ⁻¹' s) := by
    ext x
    by_cases hx : x ∈ D
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hx,
        not_true_eq_false, false_and, or_false, true_and]
      constructor
      · exact fun h => ⟨(x,T x), ⟨hmem x hx, h⟩, rfl⟩
      · rintro ⟨⟨a,b⟩, ⟨hab,hb⟩, rfl⟩
        rw [← heq _ hx.2 b hab]
        exact hb
    · simp [T, hx]
  rw [pre]
  exact (hD.inter hP.measurableSet).union
    (hD.compl.inter (measurable_const hs.measurableSet))

theorem graphLaw_of_singletonFibers : Spec.graphLaw_of_singletonFibers := by
  intro d m X Y hX hY μ ν π hp R hR hfull hu
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  letI : Nonempty X := μ.nonempty
  letI : Nonempty Y := ν.nonempty
  obtain ⟨B, hsub, hB, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  obtain ⟨T, hT, heq⟩ := selectOnUniqueSections hR (Classical.choice ν.nonempty) hB
    (fun x hx => by_contra fun h => hx (hsub h))
  refine ⟨T, hT, eq_graphLaw_of_full_mass hT hp ?_⟩
  apply (prob_compl_eq_zero_iff
    (measurableSet_eq_fun measurable_snd (hT.comp measurable_fst))).mp
  have hr : ∀ᵐ z ∂(π : Measure (X × Y)), z ∈ R :=
    (prob_compl_eq_zero_iff hR.measurableSet).mpr hfull
  have hb : ∀ᵐ x ∂(μ : Measure X), x ∉ B := by
    simpa only [ae_iff, not_not, setOf_mem_eq] using hzero
  rw [← (mem_couplings_iff.mp hp).1] at hb
  exact (hr.and (ae_of_ae_map measurable_fst.aemeasurable hb)).mono
    fun z hz => heq z.1 hz.2 z.2 hz.1

end A056.OT
