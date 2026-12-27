import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.InternalMass
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_03

open scoped ENNReal
namespace JointAnalysis.Loeb.InternalMass

universe u
variable {U : Ultrafilter ℕ} {S : Type u} [Nonempty S]
  {Ω : InternalSet U S} (M : InternalMass U Ω)

def externalAlgebra : Set (Set (realize Ω)) := M.algebra
noncomputable def standardCost : Set (realize Ω) → ℝ≥0∞ := M.cost

theorem diff {A B : InternalSet U S} (ha : A ∈ realize M.family)
    (hb : B ∈ realize M.family) :
    ∃ C ∈ realize M.family, realize C = realize B \ realize A := by
  obtain ⟨D, hd, ed⟩ := M.compl hb
  obtain ⟨E, he, ee⟩ := M.union hd ha
  obtain ⟨C, hc, ec⟩ := M.compl he
  refine ⟨C, hc, ?_⟩
  rw [ec, ee, ed]
  have sub := M.inside hb
  grind

theorem mass_mono {A B : InternalSet U S} (ha : A ∈ realize M.family)
    (hb : B ∈ realize M.family) (h : realize A ⊆ realize B) :
    evalFun M.map A ≤ evalFun M.map B := by
  obtain ⟨C, hc, ec⟩ := M.diff ha hb
  have d : Disjoint (realize A) (realize C) := by
    rw [ec, Set.disjoint_left]
    exact fun _ hx hy => hy.2 hx
  have e : realize B = realize A ∪ realize C := by
    rw [ec]
    grind
  rw [M.additive ha hc hb d e]
  exact le_add_of_nonneg_right (M.nonneg hc)

theorem mass_finite {A : InternalSet U S} (ha : A ∈ realize M.family) :
    IsFiniteReal (evalFun M.map A) := by
  obtain ⟨R, hr⟩ := M.finite_total
  refine ⟨R, ?_⟩
  rw [abs_of_nonneg (M.nonneg ha)]
  exact (M.mass_mono ha M.whole (M.inside ha)).trans ((le_abs_self _).trans hr)

theorem algebra_laws :
    Set.univ ∈ M.algebra ∧ (∀ E ∈ M.algebra, Eᶜ ∈ M.algebra) ∧
    (∀ E ∈ M.algebra, ∀ F ∈ M.algebra, E ∪ F ∈ M.algebra) := by
  refine ⟨⟨Ω, M.whole, ?_⟩, ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun x => x.property
  · rintro _ ⟨A, ha, rfl⟩
    obtain ⟨B, hb, e⟩ := M.compl ha
    refine ⟨B, hb, ?_⟩
    unfold trace
    rw [e]
    exact Set.ext fun x => ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  · rintro _ ⟨A, ha, rfl⟩ _ ⟨B, hb, rfl⟩
    obtain ⟨C, hc, e⟩ := M.union ha hb
    refine ⟨C, hc, ?_⟩
    unfold trace
    rw [e]
    rfl

theorem trace_injective : Set.InjOn (trace Ω) (realize M.family) := by
  intro A ha B hb e
  apply codeInjective U S
  apply Set.Subset.antisymm
  · intro x hx
    have hh : (⟨x, M.inside ha hx⟩ : realize Ω) ∈ trace Ω A := hx
    rw [e] at hh
    exact hh
  · intro x hx
    have hh : (⟨x, M.inside hb hx⟩ : realize Ω) ∈ trace Ω B := hx
    rw [← e] at hh
    exact hh

theorem cost_trace {A : InternalSet U S} (ha : A ∈ realize M.family) :
    M.cost (trace Ω A) = ENNReal.ofReal (st (evalFun M.map A)) := by
  have h : trace Ω A ∈ M.algebra := ⟨A, ha, rfl⟩
  have hex : ∃ B ∈ realize M.family, trace Ω B = trace Ω A := h
  have eq := M.trace_injective hex.choose_spec.1 ha hex.choose_spec.2
  unfold cost
  rw [dite_eq_left h]
  exact congrArg (fun B => ENNReal.ofReal (st (evalFun M.map B))) eq

theorem cost_finite {E : Set (realize Ω)} (he : E ∈ M.algebra) : M.cost E < ⊤ := by
  obtain ⟨A, ha, rfl⟩ := he
  rw [M.cost_trace ha]
  exact ENNReal.ofReal_lt_top

theorem cost_toReal {A : InternalSet U S} (ha : A ∈ realize M.family) :
    (M.cost (trace Ω A)).toReal = st (evalFun M.map A) := by
  rw [M.cost_trace ha]
  apply ENNReal.toReal_ofReal
  have h := (stAbs (M.mass_finite ha)).2
  rw [abs_of_nonneg (M.nonneg ha)] at h
  exact h.symm ▸ abs_nonneg _

end JointAnalysis.Loeb.InternalMass
