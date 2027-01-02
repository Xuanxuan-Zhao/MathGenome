import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GenericTypes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SummableAction

namespace PC2D1.FND06.Obstruction
open Filter Infinitary Turbulent
universe u v w z

theorem comeagerClass :
  ∀ {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ} [Countable R] [Countable F]
    {X : Type w} {G : Type z}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X],
    IsTurbulent G X → ∀ M : X → Model a b ℕ,
    @Measurable X _ (borel X) _ M →
    (∀ x y, y ∈ MulAction.orbit G x → ∃ e, Iso e (M x) (M y)) →
    ∃ x, ∀ᶠ y in residual X, ∃ e, Iso e (M x) (M y) := by
  intro R F a b _ _ X G _ _ _ _ _ _ _ _ _ ht M hm hh
  let S : Set (X × X) := {p | ∃ e, Iso e (M p.1) (M p.2)}
  have hs : S ∈ residual (X × X) :=
    (GenericTypes.genericTypes ht M hm (fun x g => hh x _ ⟨g, rfl⟩)).2
  have bad : IsMeagre Sᶜ := by rwa [IsMeagre, compl_compl]
  obtain ⟨x, hx⟩ := (dense_of_mem_residual (meagre_sections bad)).nonempty
  refine ⟨x, ?_⟩
  have good : (Spaces.sectionAt Sᶜ x)ᶜ ∈ residual X := hx
  filter_upwards [good] with y hy
  exact Classical.byContradiction fun h => hy h

theorem noReduction :
  ∀ {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ} [Countable R] [Countable F]
    {X : Type w} {G : Type z}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X],
    IsTurbulent G X → ¬ ∃ M : X → Model a b ℕ,
    @Measurable X _ (borel X) _ M ∧
    ∀ x y, y ∈ MulAction.orbit G x ↔ ∃ e, Iso e (M x) (M y) := by
  intro R F a b _ _ X G _ _ _ _ _ _ _ _ _ ht
  rintro ⟨M, hm, hr⟩
  obtain ⟨x, hx⟩ := comeagerClass ht M hm (fun x y => (hr x y).mp)
  have ho : MulAction.orbit G x ∈ residual X := hx.mono fun y hy => (hr x y).mpr hy
  exact not_isMeagre_of_mem_residual ho (ht.1 x).2

theorem summableTranslation :
  SummableAction.Expected.turbulent := SummableAction.turbulent

end PC2D1.FND06.Obstruction
