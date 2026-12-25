import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_PlaneCurve
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05_Divisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveComparison

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial Order TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace JointGeometry.PlaneCurve

open Specs.JointGeometry.PlaneCurve
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientMapValue)

open private ambientPoint_exists homogeneousIdeal_le from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveComparison

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Divisor : DivisorType.{u} := @Specs.JointGeometry.PlaneCurve.Divisor
abbrev functionOrder : FunctionOrderType.{u} := @Specs.JointGeometry.PlaneCurve.functionOrder
abbrev sectionOrder : SectionOrderType.{u} := @Specs.JointGeometry.PlaneCurve.sectionOrder
abbrev riemannRoch : RiemannRochType.{u} := @Specs.JointGeometry.PlaneCurve.riemannRoch
abbrev RationalTriple : RationalTripleType := Specs.JointGeometry.PlaneCurve.RationalTriple
abbrev RepresentsPoint : RepresentsPointType := Specs.JointGeometry.PlaneCurve.RepresentsPoint
abbrev RationalDivisorInput : RationalDivisorInputType :=
  Specs.JointGeometry.PlaneCurve.RationalDivisorInput
abbrev RepresentsDivisor : RepresentsDivisorType :=
  Specs.JointGeometry.PlaneCurve.RepresentsDivisor

theorem functionOrder_atDVR : FunctionOrderAtDVR.{u} := by
  intro k _ C _ hC P _ f _
  let : Smooth (structureMap C) := hC
  let := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  have hdim : ringKrullDim (localRing C P) = 1 :=
    IsDiscreteValuationRing.ringKrullDim_eq_one _
  have hP : coheight P.val = 1 := by
    exact WithBot.coe_injective ((ringKrullDim_stalk_eq_coheight P.val).symm.trans hdim)
  change Scheme.ord f P.val = _
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hP, Scheme.ordHom, Ring.ordFrac_eq_valuation_inv]

theorem rationalTriple_hasPoint : RationalTripleHasPoint := by
  intro C v
  let p := Specs.SchemeFoundations.ClassicalProjectiveSets.project v.coordinates v.nonzero
  obtain ⟨y, hy⟩ := ambientPoint_exists p
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℚ v.coordinates v.nonzero
  have hy_eval (d : ℕ) (F : MvPolynomial (Fin 3) ℚ) (hF : F.IsHomogeneous d) :
      F ∈ y.val.asHomogeneousIdeal ↔ eval v.coordinates F = 0 := by
    rw [hy F hF]
    change eval (Projectivization.mk ℚ v.coordinates v.nonzero).rep F = 0 ↔ _
    rw [← ha]
    change eval ((a : ℚ) • v.coordinates) F = 0 ↔ _
    rw [SchemeFoundations.ClassicalProjectiveSets.eval_smul hF]
    simp [Units.ne_zero a]
  have hy_ideal : (ideal C).toIdeal ≤ y.val.asHomogeneousIdeal.toIdeal := by
    change Ideal.span {C.equation.val} ≤ _
    apply Ideal.span_le.mpr
    rintro _ rfl
    exact (hy_eval C.degree C.equation.val C.equation.property).mpr v.onCurve
  have hy_range : y.val ∈ Set.range (quotientMapValue (ideal C)) := by
    rw [SchemeFoundations.ProjHomogeneousQuotients.image (ideal C)]
    exact hy_ideal
  obtain ⟨x, hx⟩ := hy_range
  let : IsClosedImmersion (inclusion C) := inclusion_closed C
  have hinj : Function.Injective (inclusion C) := (inclusion C).isClosedEmbedding.injective
  have hclosed : IsClosed ({x} : Set (scheme C)) := by
    have hpre : inclusion C ⁻¹' ({y.val} : Set _) = {x} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ht => hinj (ht.trans hx.symm), fun ht => ht ▸ hx⟩
    rw [← hpre]
    exact y.property.preimage (inclusion C).continuous
  let P : ClosedPoint C := ⟨x, hclosed⟩
  have hP : RepresentsPoint C v P := by
    intro d F hF
    change F ∈ (inclusion C x).asHomogeneousIdeal ↔ _
    rw [show inclusion C x = y.val from hx]
    exact hy_eval d F hF
  refine ⟨P, hP, fun Q hQ => ?_⟩
  apply Subtype.ext
  apply hinj
  apply ProjectiveSpectrum.ext
  exact le_antisymm
    (homogeneousIdeal_le fun d F hF h => (hP d F hF).mpr ((hQ d F hF).mp h))
    (homogeneousIdeal_le fun d F hF h => (hQ d F hF).mpr ((hP d F hF).mp h))

/-- Read the closed point of the plane curve specified by a coordinate triple. -/
def closedPointOfTriple (C : Data ℚ) (v : RationalTriple C) : ClosedPoint C :=
  (rationalTriple_hasPoint C v).choose

theorem representsPoint_iff_eq (C : Data ℚ) (v : RationalTriple C) (P : ClosedPoint C) :
    RepresentsPoint C v P ↔ P = closedPointOfTriple C v :=
  ⟨(rationalTriple_hasPoint C v).choose_spec.2 P,
    fun h => h ▸ (rationalTriple_hasPoint C v).choose_spec.1⟩

/-- Decode a list of triples by adding its integer multiples of closed points. -/
def divisorOfInput (C : Data ℚ) (entries : RationalDivisorInput C) : Divisor C :=
  (entries.map fun (v, n) => Finsupp.single (closedPointOfTriple C v) n).sum

theorem divisorOfInput_represents (C : Data ℚ) (entries : RationalDivisorInput C) :
    RepresentsDivisor C entries (divisorOfInput C entries) := by
  classical
  intro P
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    obtain ⟨v, n⟩ := entry
    simp only [divisorOfInput, List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply,
      representsPoint_iff_eq] at ih ⊢
    rw [ih, eq_comm (a := closedPointOfTriple C v)]

theorem rationalInput_hasDivisor : RationalInputHasDivisor := by
  intro C entries
  refine ⟨divisorOfInput C entries, divisorOfInput_represents C entries, fun D hD => ?_⟩
  ext P
  exact (hD P).trans ((divisorOfInput_represents C entries) P).symm

end JointGeometry.PlaneCurve
