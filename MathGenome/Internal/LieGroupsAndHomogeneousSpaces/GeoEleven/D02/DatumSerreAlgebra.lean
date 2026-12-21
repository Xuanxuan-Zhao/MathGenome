import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumSerreAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumSimpleBases
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.SplitModels

noncomputable section

set_option linter.style.haveILetI false

namespace GeoEleven.D02.DatumSerreAlgebra

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs DatumSerreAlgebraSpecs
open LieAlgebrasAndRepresentations hiding cartanMatrix
open LieAlgebrasAndRepresentations.Serre hiding rootWeight

open private finiteDimensional_corootSpan direction_representation simple_image
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumSimpleBases
open private radical_eq_bot_of_simple_projections
  from MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.SplitModels

universe u
variable {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]

/-- The integral Cartan matrix in the simple coroot row convention. -/
abbrev cartanMatrix : cartanMatrixType.{u} := cartanMatrixValue

/-- The integral pairings, interpreted as complex joint weights. -/
abbrev rootWeight : rootWeightType.{u} := rootWeightValue

private theorem euclidean_model (D : IntegralRootDatum Λ) (x : {x // isRegularValue D x}) :
    let E := Module.Dual ℝ (corootSpan D.coroots)
    let R := restrictedRoots D.roots D.coroots
    ∃ metric : InnerProductSpace.Core ℝ E,
      letI := metric
      letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
      letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
      ∃ v : E, ∃ b : Module.Basis (Simple D x) ℝ E,
        IsRootSystem R ∧ RootRegular R v ∧ IsSimpleBasis R v b ∧
        (∀ i j, (cartanMatrix D x i j : ℝ) =
          LieAlgebrasAndRepresentations.cartanMatrix b i j) ∧
        ∀ β : D.roots,
          Serre.rootWeight b (restrictRoot D.coroots β.val) = rootWeight D x β := by
  obtain ⟨metric, hR, hPair⟩ := D.euclidean
  let E := Module.Dual ℝ (corootSpan D.coroots)
  letI := metric
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ E)
  letI := finiteDimensional_corootSpan D
  obtain ⟨v, hv⟩ := direction_representation D metric x.val
  obtain ⟨⟨b, hb⟩, _⟩ := simple_bases D x
  refine ⟨metric, v, b, hR, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (hv ⟨a, ha⟩).trans_ne (x.property a ha)
  · change Set.range b = _
    rw [show (⇑b : Simple D x → E) = fun i => restrictRoot D.coroots i.val from funext hb]
    rw [← simple_image realRoot_toReal D metric x v hv]
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  · intro i j
    change (_ : ℝ) = rootCartan (b j) (b i)
    rw [hb, hb]
    exact hPair (simpleRoot D i) (simpleRoot D j)
  · intro β
    funext i
    change (rootCartan (restrictRoot D.coroots β.val) (b i) : ℂ) = _
    rw [hb]
    rw [← show (β.val (D.pairing (simpleRoot D i)).val : ℝ) =
      rootCartan (restrictRoot D.coroots β.val) (restrictRoot D.coroots i.val)
      from hPair (simpleRoot D i) β]
    exact Complex.ofReal_intCast _

theorem cartan_conditions : cartanConditionsType.{u} := by
  classical
  intro Λ _ _ D x
  obtain ⟨metric, v, b, hR, hv, hb, hA, _⟩ := euclidean_model D x
  letI := metric
  letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan D.coroots)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
  exact cartanConditions_spec _ hR v hv b hb _ hA

theorem finite_type : finiteType.{u} := by
  classical
  intro Λ _ _ D x
  obtain ⟨metric, v, b, hR, hv, hb, hA, hweight⟩ := euclidean_model D x
  letI := metric
  letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan D.coroots)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
  letI : Fintype (Simple D x) := (D.roots_finite.subset (show Simple D x ⊆ D.roots from fun _ ha => ha.1.1)).fintype
  obtain ⟨hfinite, hspan, hsupport, hmult, hzero, hrank, hdim⟩ :=
    finiteType_spec _ hR v hv b hb (cartanMatrix D x) hA
  have hcard : Nat.card (restrictedRoots D.roots D.coroots) = Nat.card D.roots :=
    Nat.card_congr (Equiv.Set.imageOfInjOn _ _ (restrictRoot_injOn D)).symm
  refine ⟨hfinite, hspan, ?_, ?_, hzero, ?_, ?_⟩
  · intro χ hχ
    rw [hsupport χ hχ]
    constructor
    · rintro ⟨_, ⟨β, hβ, rfl⟩, h⟩
      exact ⟨⟨β, hβ⟩, h.trans (hweight ⟨β, hβ⟩)⟩
    · rintro ⟨β, hβ⟩
      exact ⟨_, ⟨β.val, β.property, rfl⟩, hβ.trans (hweight β).symm⟩
  · intro β
    have hm := hmult _ (show restrictRoot D.coroots β.val ∈ restrictedRoots D.roots D.coroots
      from ⟨β.val, β.property, rfl⟩)
    rw [hweight β] at hm
    exact hm
  · exact hrank.trans Nat.card_eq_fintype_card.symm
  · rw [Nat.card_eq_fintype_card, ← hcard]
    exact hdim

theorem semisimple : semisimpleType.{u} := by
  classical
  intro Λ _ _ D x
  obtain ⟨metric, v, b, hR, hv, hb, hA, _⟩ := euclidean_model D x
  letI := metric
  letI : NormedAddCommGroup (Module.Dual ℝ (corootSpan D.coroots)) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ (Module.Dual ℝ (corootSpan D.coroots)))
  letI : Fintype (Simple D x) := (D.roots_finite.subset (show Simple D x ⊆ D.roots from fun _ ha => ha.1.1)).fintype
  let A := cartanMatrix D x
  letI (c : Component A) : LieAlgebra.IsSimple ℂ (Algebra (componentMatrix A c)) :=
    componentSimple_spec _ hR v hv b hb A hA c
  obtain ⟨iso, _⟩ := componentSum_spec _ hR v hv b hb A hA
  exact radical_eq_bot_of_simple_projections iso.symm

end GeoEleven.D02.DatumSerreAlgebra
