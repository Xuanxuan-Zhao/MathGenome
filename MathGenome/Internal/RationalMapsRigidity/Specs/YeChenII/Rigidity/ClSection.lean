import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coefficient
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import Mathlib.Analysis.Complex.CauchyIntegral

open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology

noncomputable section

namespace YeChenII.ClSectionSpec

open DiskSpec (S)
open DegreeDefsSpec (degreeCoordinate)
open CoefficientSpec (SphereVectorField sphereVectorIn)

/-- The tangent line at `p`, expressed in the coordinate chosen by `degreeCoordinate p`. -/
abbrev SphereTangent (_p : S) := ℂ

/-- A section of the pullback tangent bundle, specified by one coefficient at each point. -/
abbrev SectionAlong (f : S → S) := ∀ p : S, SphereTangent (f p)

/-- The complex expression of a map in the two given sphere charts. -/
def sphereMapIn (f : S → S) (c d : SphereCoordinate) (z : ℂ) : ℂ :=
  sphereCoordinate d (f ((sphereCoordinate c).symm z))

/-- Change tangent coordinates at a point in the overlap of the two charts. -/
def tangentChange (c d : SphereCoordinate) (p : S) : ℂ :=
  deriv (sphereMapIn id c d) (sphereCoordinate c p)

/-- The coefficient of a section at a point in a valid target chart. -/
def sectionValueIn (f : S → S) (d : SphereCoordinate) (Y : SectionAlong f) (p : S) : ℂ :=
  tangentChange (degreeCoordinate (f p)) d (f p) * Y p

/-- The section in fixed source and target charts, used on the common coordinate domain. -/
def sectionIn (f : S → S) (c d : SphereCoordinate) (Y : SectionAlong f) (z : ℂ) : ℂ :=
  sectionValueIn f d Y ((sphereCoordinate c).symm z)

/-- Holomorphic sections form a complex vector space under fiberwise operations. -/
def holomorphicSections (f : S → S) : Submodule ℂ (SectionAlong f) where
  carrier := {Y | ∀ (p : S) (c d : SphereCoordinate),
    p ∈ (sphereCoordinate c).source → f p ∈ (sphereCoordinate d).source →
      AnalyticAt ℂ (sectionIn f c d Y) (sphereCoordinate c p)}
  zero_mem' := by
    intro p c d _ _
    refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    exact Filter.Eventually.of_forall fun z => by
      change 0 = _ * (0 : ℂ)
      rw [mul_zero]
  add_mem' := by
    intro X Y hX hY p c d hp hfp
    exact (hX p c d hp hfp |>.add (hY p c d hp hfp)).congr <|
      Filter.Eventually.of_forall fun z => by
        simp only [sectionIn, sectionValueIn, Pi.add_apply, mul_add]
  smul_mem' := by
    intro a Y hY p c d hp hfp
    exact (hY p c d hp hfp |>.const_smul (c := a)).congr <|
      Filter.Eventually.of_forall fun z => by
        simp only [sectionIn, sectionValueIn, Pi.smul_apply, smul_eq_mul]
        ring

/-- The shared sphere vector field in the chosen tangent coordinates. -/
def vectorFieldSection (Z : SphereVectorField) : SectionAlong id :=
  fun p => OnePoint.elim p Z.atInfinity Z.finite

/-- Recover the shared sphere vector field from a section along the identity. -/
def sectionVectorField (Y : SectionAlong id) : SphereVectorField :=
  ⟨fun z => Y (DiskSpec.sphereFinite z), Y DiskSpec.sphereInfty⟩

def holomorphicVectorFields : Submodule ℂ (SectionAlong id) :=
  holomorphicSections id

/-- The complex multiplier for `Df_p` using the chosen source and target coordinates. -/
def sphereDifferential (f : S → S) (p : S) : ℂ :=
  deriv (sphereMapIn f (degreeCoordinate p) (degreeCoordinate (f p)))
    (sphereCoordinate (degreeCoordinate p) p)

/-- The linear operator giving the velocity of conjugation by a vector field. -/
def infinitesimalConjugacy (f : S → S) : SectionAlong id →ₗ[ℂ] SectionAlong f where
  toFun := fun Z p => Z (f p) - sphereDifferential f p * Z p
  map_add' := by
    intro X Y
    ext p
    change X (f p) + Y (f p) - sphereDifferential f p * (X p + Y p) =
      (X (f p) - sphereDifferential f p * X p) +
        (Y (f p) - sphereDifferential f p * Y p)
    ring
  map_smul' := by
    intro a Z
    ext p
    change a * Z (f p) - sphereDifferential f p * (a * Z p) =
      a * (Z (f p) - sphereDifferential f p * Z p)
    ring

def infinitesimalConjugacyDirections (f : S → S) : Submodule ℂ (SectionAlong f) :=
  holomorphicVectorFields.map (infinitesimalConjugacy f)

/-- The parameter derivative with the source point held fixed. -/
def familyDerivative (F : ℂ → S → S) (t : ℂ) : SectionAlong (F t) :=
  fun p => deriv (fun s => sphereCoordinate (degreeCoordinate (F t p)) (F s p)) t

/-- Compatibility with the existing vector field representation in either valid chart. -/
def vectorFieldSection_in_type : Prop :=
  ∀ (Z : SphereVectorField) (d : SphereCoordinate) (z : ℂ),
    sectionIn id d d (vectorFieldSection Z) z = sphereVectorIn d Z z

/-- The formula in an arbitrary valid pair of charts, including where `Df = 0`. -/
def infinitesimalConjugacy_in_type : Prop :=
  ∀ (f : S → S), DiskSpec.SphereHolomorphicOn Set.univ f →
    ∀ (Z : SectionAlong id) (p : S) (c d : SphereCoordinate),
      p ∈ (sphereCoordinate c).source → f p ∈ (sphereCoordinate d).source →
      sectionValueIn f d (infinitesimalConjugacy f Z) p =
        sectionValueIn id d Z (f p) -
          deriv (sphereMapIn f c d) (sphereCoordinate c p) * sectionValueIn id c Z p

def infinitesimalConjugacyDirections_le_type : Prop :=
  ∀ (f : S → S), DiskSpec.SphereHolomorphicOn Set.univ f →
    infinitesimalConjugacyDirections f ≤ holomorphicSections f

/-- Computing the fixed-source derivative in any valid target chart gives its coefficient there. -/
def familyDerivative_in_type : Prop :=
  ∀ (F : ℂ → S → S) (t : ℂ) (p : S) (d : SphereCoordinate),
    D12Complex.PlaneSphereHolomorphicAt (fun s => F s p) t →
    F t p ∈ (sphereCoordinate d).source →
    sectionValueIn (F t) d (familyDerivative F t) p =
      deriv (fun s => sphereCoordinate d (F s p)) t

def sectionValueIn_change_type : Prop :=
  ∀ {f : S → S} (Y : SectionAlong f) (p : S) (c d : SphereCoordinate),
    f p ∈ (sphereCoordinate c).source → f p ∈ (sphereCoordinate d).source →
    sectionValueIn f d Y p = tangentChange c d (f p) * sectionValueIn f c Y p

def sphereVectorFieldEquiv_type := SphereVectorField ≃ SectionAlong id

def sphereVectorFieldEquiv : sphereVectorFieldEquiv_type where
  toFun := vectorFieldSection
  invFun := sectionVectorField
  left_inv := by rintro ⟨X, a⟩; rfl
  right_inv := by
    intro Y
    funext p
    cases p using OnePoint.rec <;> rfl

abbrev SphereTangent_type := S → Type
abbrev SectionAlong_type := (S → S) → Type
abbrev sphereMapIn_type := (S → S) → SphereCoordinate → SphereCoordinate → ℂ → ℂ
abbrev tangentChange_type := SphereCoordinate → SphereCoordinate → S → ℂ
abbrev sectionValueIn_type := ∀ (f : S → S), SphereCoordinate → SectionAlong f → S → ℂ
abbrev sectionIn_type := ∀ (f : S → S), SphereCoordinate → SphereCoordinate → SectionAlong f → ℂ → ℂ
abbrev holomorphicSections_type := (f : S → S) → Submodule ℂ (SectionAlong f)
abbrev vectorFieldSection_type := SphereVectorField → SectionAlong id
abbrev sectionVectorField_type := SectionAlong id → SphereVectorField
abbrev holomorphicVectorFields_type := Submodule ℂ (SectionAlong id)
abbrev sphereDifferential_type := (S → S) → S → ℂ
abbrev infinitesimalConjugacy_type := (f : S → S) → SectionAlong id →ₗ[ℂ] SectionAlong f
abbrev infinitesimalConjugacyDirections_type := (f : S → S) → Submodule ℂ (SectionAlong f)
abbrev familyDerivative_type := (F : ℂ → S → S) → (t : ℂ) → SectionAlong (F t)

end YeChenII.ClSectionSpec
