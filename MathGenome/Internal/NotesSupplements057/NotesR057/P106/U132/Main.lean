import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P106.U132.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P106.U132.LocalSupport
import MathGenome.Internal.VariationalMethods.VariationalNotes.Ch04.ValueSensitivity

open Topology VariationalNotes.Ch04 VariationalNotes.ConvexAnalysis
universe u v

/-- R057-P1-06-132. Local differentiability identifies the unique dual optimizer. -/
theorem NotesR057.P106.U132.localValueSensitivity :
    NotesR057.P106.U132.Specs.localValueSensitivity.{u,v} := by
  intro X Y _ _ _ _ _ Φ hΦ p hbot hp f D hf hd
  have hrep := marginalFunction_representation Φ hbot
  have hc : VariationalNotes.ConvexAnalysis.Specs.IsConvex (VariationalNotes.Ch04.Specs.marginalFunction Φ) := by
    apply (convex_iff_twoPoint _).mpr
    intro x y r s hx hy a b ha hb hab
    apply (toEReal_conventions.2.2.2.2 _ _).mp
    rw [hrep]
    exact marginal_convex_finite Φ hΦ x y r s
      (by rw [← hrep, hx]; rfl) (by rw [← hrep, hy]; rfl) a b ha hb hab
  have hlocal : ∀ᶠ z in 𝓝 (0 : Y), VariationalNotes.Ch04.Specs.marginalFunction Φ z = (f z : WithTop ℝ) := by
    filter_upwards [hf] with z hz
    change (VariationalNotes.Ch04.Specs.marginal Φ z).unbotD ⊤ = _
    rw [hz]
    rfl
  have hs := (NotesR057.P106.U132.localSupport _ f D hc hlocal hd).2
  have hmem : D ∈ VariationalNotes.ConvexAnalysis.Specs.subdifferential
      (VariationalNotes.Ch04.Specs.marginalFunction Φ) 0 := by
    rw [hs]
    exact Set.mem_singleton D
  have hat := (perturbation_attainment Φ p hbot hp D).1.mpr hmem
  refine ⟨hs, value_sensitivity_bound Φ p hbot hp D hat.1, hat.1, hat.2, ?_⟩
  intro y
  constructor
  · intro hy
    have hym := (perturbation_attainment Φ p hbot hp y).1.mp ⟨hy, hat.2⟩
    rw [hs] at hym
    exact Set.mem_singleton_iff.mp hym
  · rintro rfl
    exact hat.1
