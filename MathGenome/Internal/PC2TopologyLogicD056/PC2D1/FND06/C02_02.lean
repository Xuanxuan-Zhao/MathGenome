import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_05

namespace PC2D1.FND06.C02_02
open PC2D1.FND06.Analytic PC2D1.FND06.C02_01 Set
universe u v
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
  {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]

theorem separation {A B : Set X} (ha : standardAnalytic A) (hb : standardAnalytic B)
    (hd : Disjoint A B) : ∃ C : Set X, MeasurableSet C ∧ A ⊆ C ∧ Disjoint C B := by
  let S : Bool → Set X := fun b => if b then A else B
  have hs : ∀ b, standardAnalytic (S b) := by
    rintro (_ | _)
    · exact hb
    · exact ha
  have he : (⋂ b, S b) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hd (mem_iInter.mp hx true) (mem_iInter.mp hx false)
  obtain ⟨T, ht, hsub, hem⟩ := C02_05.standardSimultaneousSeparation hs he
  refine ⟨T true, ht true, hsub true, Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  apply eq_empty_iff_forall_notMem.mp hem x
  exact mem_iInter.mpr (by rintro (_ | _); exact hsub false hy; exact hx)

private theorem ofBorel {A : Set X} (ha : MeasurableSet A) : standardAnalytic A := by
  letI := upgradeStandardBorel X
  exact (standardAnalytic_iff A).mpr (analytic_of_borel ha)

theorem borel_iff (A : Set X) :
    MeasurableSet A ↔ standardAnalytic A ∧ standardAnalytic Aᶜ := by
  constructor
  · exact fun h => ⟨ofBorel h, ofBorel h.compl⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨C, hc, hac, hd⟩ := separation ha hb disjoint_compl_right
    have hca : C ⊆ A := by
      intro x hx
      exact Classical.byContradiction fun h => Set.disjoint_left.mp hd hx h
    rwa [Subset.antisymm hac hca]

private theorem preimage_of_graph {f : X → Y}
    (hg : standardAnalytic {p : X × Y | f p.1 = p.2})
    {B : Set Y} (hb : MeasurableSet B) : standardAnalytic (f ⁻¹' B) := by
  letI := upgradeStandardBorel X
  letI := upgradeStandardBorel Y
  let S : Bool → Set (X × Y) := fun b =>
    if b then {p | f p.1 = p.2} else Prod.snd ⁻¹' B
  have hs : ∀ b, analytic (S b) := by
    rintro (_ | _)
    · exact analytic_of_borel (measurable_snd hb)
    · exact (standardAnalytic_iff _).mp hg
  have he : f ⁻¹' B = Prod.fst '' (⋂ b, S b) := by
    ext x
    constructor
    · intro hx
      refine ⟨(x, f x), mem_iInter.mpr ?_, rfl⟩
      rintro (_ | _)
      · exact hx
      · exact Eq.refl (f x)
    · rintro ⟨⟨z, y⟩, hz, rfl⟩
      have hy : f z = y := mem_iInter.mp hz true
      change f z ∈ B
      rw [hy]
      exact mem_iInter.mp hz false
  rw [he]
  exact (standardAnalytic_iff _).mpr (analytic_projection (analytic_iInter hs))

theorem graph_test (f : X → Y) :
    Measurable f ↔ standardAnalytic {p : X × Y | f p.1 = p.2} := by
  constructor
  · intro hf
    exact ofBorel (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
  · intro hg B hb
    exact (borel_iff _).mpr ⟨preimage_of_graph hg hb, preimage_of_graph hg hb.compl⟩

end PC2D1.FND06.C02_02
