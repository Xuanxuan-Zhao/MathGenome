import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSubgradientImage
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTBiconjugacy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTTransportData

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace A056.OTTransportData
open OTPotential

private lemma support_at_inverse {n : ℕ} {φ : E n → EReal} {x y v : E n}
    (h : ProperConvex φ) (hb : conjugate (conjugate φ) = φ)
    (hy : OTPotential.HasGradientAt (conjugate φ) v y) :
    y ∈ subdifferential φ x ↔ x = v := by
  have hc : ProperConvex (conjugate φ) :=
    ⟨conjugate_ne_bot h, ⟨y, interior_subset hy.1⟩, conjugate_convex h⟩
  have hs := subdifferential_eq_singleton hc
    (x := y) ⟨hy.1, hy.2.differentiableAt⟩
  have hg : OTPotential.gradient (conjugate φ) y = v := hy.2.gradient
  rw [hg] at hs
  have he := fenchel_eq_iff hc y x
  rw [hb, add_comm, real_inner_comm, hs] at he
  exact (fenchel_eq_iff h x y).symm.trans he

theorem subgradientImage :
  ∀ {n : ℕ} {μ ν : ProbabilityMeasure (E n)} {f g : E n → ℝ≥0∞}
    {Λ : Set (E n)} {u : E n → ℝ} {T S : E n → E n},
    Input μ ν f g Λ → Solution μ ν Λ u T S →
    let φ : E n → EReal := fun x => u x
    let m := euclideanVolume n
    ∃ G : Set (E n), MeasurableSet G ∧ G ⊆ Λ ∧ (∀ᵐ y ∂m.restrict Λ, y ∈ G) ∧
      (∀ y ∈ G, OTPotential.HasGradientAt (OTPotential.conjugate φ) (S y) y) ∧
      ∀ A : Set (E n), MeasurableSet A →
        (∀ y ∈ G, y ∈ OTPotential.subgradientImage φ A ↔ S y ∈ A) ∧
        NullMeasurableSet (OTPotential.subgradientImage φ A) m ∧
        m (OTPotential.subgradientImage φ A) = ((m.restrict Λ).map S) A ∧
        (∫⁻ y in OTPotential.subgradientImage φ A, g y ∂m) = (μ : Measure (E n)) A := by
  intro n μ ν f g Λ u T S hi sol φ m
  obtain ⟨_, _, _, hν, _, _, ho, hc, hΛ, _, _⟩ := hi
  obtain ⟨hu, ⟨K, hl⟩, hr, ht, _, _, _, hS, hd, hinv⟩ := sol
  have hf : finiteDomain φ = univ := by
    ext x
    simp [finiteDomain, φ]
  have hp : ProperConvex φ := by
    refine ⟨fun _ => EReal.coe_ne_bot _, hf.symm ▸ univ_nonempty, ?_⟩
    simpa [epigraph, φ] using hu.convex_epigraph
  have hreal : OTPotential.realPart φ = u := by funext x; simp [OTPotential.realPart, φ]
  have hl' : LipschitzWith K (OTPotential.realPart φ) := hreal.symm ▸ hl
  have hb := biconjugacy hp hf hl'
  have hm := ho.measurableSet
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((ae_restrict_iff' hm).mp hd))
  let G := Λ \ N
  have hn : ∀ᵐ y ∂m, y ∉ N := by
    rw [ae_iff]
    simpa using hN0
  have hfull : ∀ᵐ y ∂m.restrict Λ, y ∈ G :=
    (ae_restrict_iff' hm).mpr (hn.mono fun _ hy hyΛ => ⟨hyΛ, hy⟩)
  have hg : ∀ y ∈ G, OTPotential.HasGradientAt (conjugate φ) (S y) y := by
    intro y hy
    by_contra bad
    exact hy.2 (hN (show ¬ (y ∈ Λ → OTPotential.HasGradientAt (conjugate φ) (S y) y)
      from fun h => bad (h hy.1)))
  refine ⟨G, hm.diff hNm, sdiff_subset, hfull, hg, ?_⟩
  intro A hA
  have iffG : ∀ y ∈ G, y ∈ OTPotential.subgradientImage φ A ↔ S y ∈ A := by
    intro y hy
    simp only [OTPotential.subgradientImage, mem_iUnion, support_at_inverse hp hb (hg y hy)]
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun h => ⟨_, h, rfl⟩⟩
  have hfr : ∀ᵐ y ∂m, y ∉ frontier Λ := by
    rw [ae_iff]
    simpa using hc.addHaar_frontier m
  have he : OTPotential.subgradientImage φ A =ᵐ[m] (S ⁻¹' A ∩ Λ) := by
    filter_upwards [hn, hfr] with y hy hfy
    apply propext
    constructor
    · intro h
      have hcl : y ∈ closure Λ := by
        obtain ⟨x, hx⟩ := mem_iUnion.mp h
        exact hr x (mem_iUnion.mp hx).choose_spec
      have hyΛ : y ∈ Λ := interior_subset (by
        by_contra hni
        exact hfy ⟨hcl, hni⟩)
      exact ⟨(iffG y ⟨hyΛ, hy⟩).mp h, hyΛ⟩
    · exact fun h => (iffG y ⟨h.2, hy⟩).mpr h.1
  have hpre := hS hA
  refine ⟨iffG, (hpre.inter hm).nullMeasurableSet.congr he.symm, ?_, ?_⟩
  · rw [measure_congr he, Measure.map_apply hS hA, Measure.restrict_apply hpre]
  · have hmap : (μ : Measure (E n)).map T = (ν : Measure (E n)) :=
      congrArg ProbabilityMeasure.toMeasure ht.1.2
    have hinv' : S ∘ T =ᵐ[(μ : Measure (E n))] id := hinv
    rw [Measure.restrict_congr_set he, ← withDensity_apply g (hpre.inter hm),
      ← hν, ← Measure.restrict_apply hpre, Measure.restrict_eq_self_of_ae_mem hΛ,
      ← Measure.map_apply hS hA, ← hmap, Measure.map_map hS ht.1.1,
      Measure.map_congr hinv', Measure.map_id]

end A056.OTTransportData
