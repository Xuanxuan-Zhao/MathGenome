import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ram
import Mathlib.LinearAlgebra.Dimension.Finrank

open Filter
open scoped Topology BigOperators
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.ClDimensionSpec

open DiskSpec (S sphereFinite sphereInfty)
open DegreeDefsSpec (degreeCoordinate localDegree criticalSet)
open ClSectionSpec
open RatdefsSpec (Rat)

/-- The order bound obtained by dividing by the differential at each source point. -/
def ramificationOrder (f : S → S) (p : S) : ℕ := localDegree f p - 1

abbrev ramificationOrder_type := (S → S) → S → ℕ

/-- Coefficient of the field in a fixed chart, expressed in that chart's variable.
A stored zero at a pole serves only as a placeholder. -/
def fieldIn (c : SphereCoordinate) (Z : S → ℂ) (z : ℂ) : ℂ :=
  sectionIn id c c Z z

/-- Vector fields meromorphic with the specified pole bounds. At a point of
positive bound, the coefficient is recorded only on the punctured neighborhood.
At a point of bound zero, the analytic extension must also agree at the point. -/
def fieldsWithPoleBounds (m : S → ℕ) : Submodule ℂ (S → ℂ) where
  carrier := {Z | (∀ p, 0 < m p → Z p = 0) ∧ ∀ p,
    let c := degreeCoordinate p
    let a := sphereCoordinate c p
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧
      ∀ᶠ z in 𝓝 a, (m p = 0 ∨ z ≠ a) → H z = (z - a) ^ m p * fieldIn c Z z}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, fun p => ⟨0, analyticAt_const, ?_⟩⟩
    exact Eventually.of_forall fun z _ => by
      simp [fieldIn, sectionIn, sectionValueIn]
  add_mem' := by
    intro X Y hX hY
    refine ⟨fun p hp => by simp [hX.1 p hp, hY.1 p hp], fun p => ?_⟩
    obtain ⟨H, hH, eH⟩ := hX.2 p
    obtain ⟨G, hG, eG⟩ := hY.2 p
    refine ⟨H + G, hH.add hG, ?_⟩
    filter_upwards [eH, eG] with z hz hz' using fun hr => by
      simp only [Pi.add_apply, hz hr, hz' hr, fieldIn, sectionIn, sectionValueIn]
      ring
  smul_mem' := by
    intro b Z hZ
    refine ⟨fun p hp => by simp [hZ.1 p hp], fun p => ?_⟩
    obtain ⟨H, hH, eH⟩ := hZ.2 p
    refine ⟨b • H, hH.const_smul, ?_⟩
    filter_upwards [eH] with z hz using fun hr => by
      simp only [Pi.smul_apply, smul_eq_mul, hz hr, fieldIn, sectionIn, sectionValueIn]
      ring

abbrev fieldsWithPoleBounds_type := (S → ℕ) → Submodule ℂ (S → ℂ)

/-- The linear identification acts by division by the differential wherever it
is regular. Since a meromorphic germ is determined off its pole, this specifies
the action on the whole field. -/
def sections_divide_differential_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ f : Rat d,
    ∃ E : holomorphicSections f.val ≃ₗ[ℂ] fieldsWithPoleBounds (ramificationOrder f.val),
      ∀ (Y : holomorphicSections f.val) (p : S), ramificationOrder f.val p = 0 →
        (E Y).val p = Y.val p / sphereDifferential f.val p

/-- Every allowed principal part is freely specifiable. The regular part is
quadratic when the source infinity is regular. The formula also records the
order bound at source infinity before making that coordinate choice. -/
def meromorphic_field_principal_parts_type : Prop :=
  ∀ (m : S → ℕ) (A : Finset ℂ),
    (∀ a, a ∈ A ↔ 0 < m (sphereFinite a)) →
    ∀ Z : S → ℂ, Z ∈ fieldsWithPoleBounds m ↔
      (∀ p, 0 < m p → Z p = 0) ∧
      ∃! coefficients : (Fin (3 + m sphereInfty) → ℂ) ×
          (∀ a : A, Fin (m (sphereFinite a)) → ℂ),
        (∀ z : ℂ, m (sphereFinite z) = 0 →
          Z (sphereFinite z) =
            (∑ i, coefficients.1 i * z ^ i.val) +
              ∑ a : A, ∑ j : Fin (m (sphereFinite a)),
                coefficients.2 a j / (z - a.val) ^ (j.val + 1)) ∧
        (m sphereInfty = 0 → Z sphereInfty = -coefficients.1 ⟨2, by omega⟩)

def holomorphic_sections_finrank_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ f : Rat d,
    FiniteDimensional ℂ (holomorphicSections f.val) ∧
      Module.finrank ℂ (holomorphicSections f.val) = 2 * d + 1 ∧
      ∀ C : Finset S, (∀ p, p ∈ C ↔ p ∈ criticalSet Set.univ f.val) →
        Module.finrank ℂ (holomorphicSections f.val) = 3 + ∑ p ∈ C, ramificationOrder f.val p

def holomorphic_vector_fields_finrank_type : Prop :=
  FiniteDimensional ℂ holomorphicVectorFields ∧
    Module.finrank ℂ holomorphicVectorFields = 3

def infinitesimal_conjugacy_finrank_le_type : Prop :=
  ∀ f : S → S, Module.finrank ℂ (infinitesimalConjugacyDirections f) ≤ 3

end YeChenII.ClDimensionSpec
