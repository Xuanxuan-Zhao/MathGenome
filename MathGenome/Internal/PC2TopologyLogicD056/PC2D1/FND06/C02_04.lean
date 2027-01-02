import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_02

namespace PC2D1.FND06.C02_04
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic PC2D1.FND06.Spaces
open TopologicalSpace C02_01
universe u v

/-- Each basis element has its own bit. Use only the assigned coordinates,
so the construction also works for an empty or finite basis. -/
private theorem universal_closed (Z : Type u) [TopologicalSpace Z] [SecondCountableTopology Z] :
    ∃ W : Set (Cantor × Z), IsClosed W ∧
      ∀ F : Set Z, IsClosed F → ∃ c : Cantor, ∀ z, (c,z) ∈ W ↔ z ∈ F := by
  classical
  let B := countableBasis Z
  let O : Set (Cantor × Z) := ⋃ b : B,
    {c : Cantor | c (Encodable.encode b) = true} ×ˢ (b.val : Set Z)
  have ho : IsOpen O := by
    apply isOpen_iUnion
    intro b
    exact ((isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun c : Cantor => c (Encodable.encode b)) from continuous_apply _)).prod (isOpen_of_mem_countableBasis b.property)
  refine ⟨Oᶜ, ho.isClosed_compl, ?_⟩
  intro F hf
  let test : B → Bool := fun b => decide (b.val ⊆ Fᶜ)
  let c : Cantor := Function.extend Encodable.encode test (fun _ => false)
  have hc (b : B) : c (Encodable.encode b) = true ↔ b.val ⊆ Fᶜ := by
    unfold c
    rw [Encodable.encode_injective.extend_apply]
    exact decide_eq_true_iff
  refine ⟨c, fun z => ?_⟩
  constructor
  · intro h
    by_contra hz
    obtain ⟨s, hs, hz', hs'⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open
      (show z ∈ Fᶜ from hz) hf.isOpen_compl
    exact h (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, (hc ⟨s, hs⟩).mpr hs', hz'⟩)
  · intro hz h
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
    exact (hc b).mp hb.1 hb.2 hz

theorem universal_analytic (X : Type u) (Y : Type v) [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [Uncountable Y] :
    ∃ U : Set (Y × X), analytic U ∧
      ∀ A : Set X, analytic A ↔ ∃ y : Y, A = sectionAt U y := by
  borelize X
  borelize Y
  obtain ⟨W, hw, hcode⟩ := universal_closed (X × Baire)
  obtain ⟨e⟩ := C03_02.uncountable_equiv_cantor Y not_countable
  let g : (Y × X) × Baire → Cantor × X × Baire :=
    fun p => (e p.1.1, p.1.2, p.2)
  have hg : Measurable g :=
    (e.measurable.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd)
  let U := Prod.fst '' (g ⁻¹' W)
  have hu : analytic U := analytic_projection (analytic_of_borel (hw.measurableSet.preimage hg))
  refine ⟨U, hu, fun A => ⟨?_, ?_⟩⟩
  · intro ha
    obtain ⟨F, hf, rfl⟩ := (analytic_iff_closed A).mp ha
    obtain ⟨c, hc⟩ := hcode F hf
    obtain ⟨y, rfl⟩ := e.surjective c
    refine ⟨y, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨x, z⟩, hz, rfl⟩
      exact ⟨((y,x),z), (hc (x,z)).mpr hz, rfl⟩
    · rintro ⟨⟨⟨y',x'⟩,z⟩, hz, he⟩
      change (y',x') = (y,x) at he
      cases he
      exact ⟨(x,z), (hc (x,z)).mp hz, rfl⟩
  · rintro ⟨y, rfl⟩
    exact analytic_preimage (f := fun x : X => (y,x))
      (measurable_const.prodMk measurable_id) hu

theorem exists_analytic_not_borel (X : Type u) [TopologicalSpace X] [PolishSpace X]
    [Uncountable X] : ∃ A : Set X, analytic A ∧ ¬ @MeasurableSet X (borel X) A := by
  borelize X
  obtain ⟨U, hu, hsec⟩ := universal_analytic X X
  let D : Set X := {x | (x,x) ∈ U}
  refine ⟨D, analytic_preimage (f := fun x : X => (x,x))
    (measurable_id.prodMk measurable_id) hu, ?_⟩
  intro hd
  obtain ⟨y, hy⟩ := (hsec Dᶜ).mp (analytic_of_borel hd.compl)
  have h : y ∉ D ↔ y ∈ D := Set.ext_iff.mp hy y
  exact iff_not_self h.symm

end PC2D1.FND06.C02_04
