import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Sections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Jets
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry TensorProduct Polynomial

universe u

namespace JointGeometry.PlaneCurveSectionsAndJets

open Specs.JointGeometry.PlaneCurveSectionsAndJets (EquationMultiplesType GlobalSectionsAndJets
  multiplyEquation)
open Specs.JointGeometry.PlaneCurve
open Specs.JointGeometry.PlaneCurveCharts
open Specs.JointGeometry.PlaneCurveSections
open Specs.JointGeometry.PlaneCurveJets
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence
  (Equation chartEquation chart_preimage fixedChart)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (chart)
open Specs.SchemeFoundations.ProjectiveDehomogenization (dehomogenize)

abbrev equationMultiples : EquationMultiplesType.{u} :=
  Specs.JointGeometry.PlaneCurveSectionsAndJets.equationMultiples

open private id_appLE from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Sections

variable {k : Type u} [Field k]

private theorem mem_equationMultiples (C : Data k) {m : ℕ} (p : Equation k m) :
    p ∈ equationMultiples C m ↔ p = 0 ∨
      (C.degree ≤ m ∧ ∃ q : Equation k (m - C.degree), p.val = C.equation.val * q.val) := by
  unfold equationMultiples Specs.JointGeometry.PlaneCurveSectionsAndJets.equationMultiples
  split
  · rename_i hd
    change (∃ q, multiplyEquation C m hd q = p) ↔ _
    constructor
    · rintro ⟨q, rfl⟩
      exact Or.inr ⟨hd, q, rfl⟩
    · rintro (rfl | ⟨_, q, hq⟩)
      · exact ⟨0, map_zero _⟩
      · exact ⟨q, Subtype.ext hq.symm⟩
  · rename_i hd
    simp [hd]

set_option backward.isDefEq.respectTransparency false in
private theorem chartValue_eq (C : Data k) (M : ProjectiveComparison (.of k) 2)
    {m : ℕ} (p : Equation k m) (i : Fin 3) (hU : modelOpen C M i = standardOpen C i) :
    chartValue C M p i =
      (scheme C).presheaf.map (eqToHom hU).op (chartPolynomials C i (dehomogenize k i p.val)) := by
  let V := fixedChart k i
  let W := chart M.G {i}
  let U := modelOpen C M i
  let inv := M.C.compare.inv
  let hom := M.C.compare.hom
  have hi : W ≤ inv ⁻¹ᵁ V := by
    change chart M.G {i} ≤ M.C.compare.inv ⁻¹ᵁ fixedChart k i
    rw [← chart_preimage M i, ← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage]
  have hh : V ≤ hom ⁻¹ᵁ W := (chart_preimage M i).ge
  have hu : U ≤ inclusion C ⁻¹ᵁ V := hU.le
  have cancel : inv.appLE V W hi ≫ hom.appLE W V hh = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE]
    rw [id_appLE M.C.compare.hom_inv_id _ (𝟙 V)]
    simp
  have pull : hom.appLE W V hh ≫ (inclusion C).appLE V U hu = (modelInclusion C M).app W := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.appLE_eq_app _
  have restrict : (inclusion C).appLE V U hu =
      (inclusion C).app V ≫ (scheme C).presheaf.map (eqToHom hU).op := rfl
  have comp : inv.appLE V W hi ≫ (modelInclusion C M).app W =
      (inclusion C).appLE V U hu := by
    rw [← pull, ← Category.assoc, cancel, Category.id_comp]
  exact (congrArg (fun f => f (chartEquation p i)) (comp.trans restrict))

private theorem jet_restriction (C : Data k) (M : ProjectiveComparison (.of k) 2)
    {m : ℕ} (p : Equation k m) (P : ClosedPoint C) (i : Fin 3)
    (hi : P.val ∈ standardOpen C i) (hU : modelOpen C M i = standardOpen C i)
    (N : ℕ) {a : Sections C M m}
    (ha : (twist C M (m : ℤ)).presheaf.map
      (homOfLE le_top : modelOpen C M i ⟶ ⊤).op a =
        chartValue C M p i • chartFrame C M (m : ℤ) i) :
    jet C M (m : ℤ) P i (hU.symm ▸ hi) N a =
      polynomialJet C P i hi N (dehomogenize k i p.val) := by
  unfold jet localJet
  have hc := (JointGeometry.PlaneCurve.chartFrame_bijective C M (m : ℤ) i).1
    ((JointGeometry.PlaneCurve.chartCoefficient_smul_frame C M (m : ℤ) i _).trans ha)
  rw [hc, chartValue_eq C M p i hU]
  exact congrArg (Ideal.Quotient.mk _) ((scheme C).presheaf.germ_res_apply
    (eqToHom hU) P.val (hU.symm ▸ hi) (chartPolynomials C i (dehomogenize k i p.val)))

private theorem truncate_polynomial {K : Type u} [Field K] (N : ℕ) (b : K[X]) :
    (Ideal.Quotient.mk _ b : Truncated K N) = Ideal.Quotient.mk _
      (∑ n ∈ Finset.range N, Polynomial.monomial n (b.coeff n)) := by
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Finset.mem_range.mpr hd]


theorem globalSectionsAndJets : GlobalSectionsAndJets.{u} := by
  classical
  intro k _ C hs hg M m
  obtain ⟨r, hr, hrs, hrk⟩ := JointGeometry.PlaneCurveSections.restriction C hs hg M m
  have hker : equationMultiples C m = LinearMap.ker r :=
    Submodule.ext fun p => (mem_equationMultiples C p).trans (hrk p).symm
  let E := (Submodule.quotEquivOfEq _ _ hker).trans (r.quotKerEquivOfSurjective hrs)
  have hE (p : Equation k m) : E (Submodule.Quotient.mk p) = r p := by
    rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  refine ⟨E, fun p i => ?_, ?_⟩
  · rw [hE]
    exact hr p i
  intro i K _ _ _ _ x hx
  obtain ⟨P, hi, e₀, _, he₀k, he₀x, _⟩ :=
    JointGeometry.PlaneCurveCharts.coordinatesClosedPoint C i K x hx
  let hU := JointGeometry.PlaneCurve.modelOpen_eq_standardOpen C M i
  refine ⟨P, hi, hU, ?_⟩
  dsimp only
  let L := residueField C P
  letI : Algebra k L := (residueScalars C P).toAlgebra
  let ι : L →ₐ[k] K := ⟨e₀, DFunLike.congr_fun he₀k⟩
  have hx' : (fun j : Indices i => ι (evaluation C P i hi (MvPolynomial.X j))) = x := by
    funext j
    exact (DFunLike.congr_fun he₀x (MvPolynomial.X j)).trans (MvPolynomial.aeval_X x j)
  have hsep := Algebra.IsSeparable.of_algHom k K ι
  obtain ⟨v, hv⟩ := (JointGeometry.PlaneCurveJets.residueJet C hs hg P i hi hsep).1
  refine ⟨ι, he₀x, ⟨v, ?_⟩, ?_⟩
  · rw [← hx', ← MvPolynomial.comp_aeval_apply]
    exact fun hz => hv ((map_eq_zero_iff ι ι.injective).mp hz)
  intro v hv N
  obtain ⟨s, _, hExt⟩ :=
    JointGeometry.PlaneCurveJets.extensionJet C hs hg P i hi K ι v (hx'.symm ▸ hv) N
  refine ⟨s, ?_⟩
  letI : Algebra L (Jet C P N) := s.toAlgebra
  letI : Algebra L K := ι.toRingHom.toAlgebra
  obtain ⟨e, hinj, _, he⟩ := hExt
  let A : Equation k m →ₗ[k] Truncated K N :=
    (formEvaluation C i x v N).comp (MvPolynomial.homogeneousSubmodule (Fin 3) k m).subtype
  have hcompute (p : Equation k m) :
      A p = e (1 ⊗ₜ[L] jet C M (m : ℤ) P i (hU.symm ▸ hi) N (r p)) := by
    rw [jet_restriction C M p P i hi hU N (hr p i)]
    change formEvaluation C i x v N p.val = _
    simpa only [hx'] using (he p.val).symm
  have hA : equationMultiples C m ≤ LinearMap.ker A := by
    intro p hp
    have hp' : r p = 0 := LinearMap.mem_ker.mp (hker ▸ hp)
    rw [LinearMap.mem_ker, hcompute, hp']
    have hzero : jet C M (m : ℤ) P i (hU.symm ▸ hi) N (0 : Sections C M m) = 0 := by
      have hz := jet_restriction C M (0 : Equation k m) P i hi hU N (hr 0 i)
      simpa only [map_zero, ZeroMemClass.coe_zero] using hz
    rw [hzero, TensorProduct.tmul_zero, map_zero]
  let J := ((equationMultiples C m).liftQ A hA).comp E.symm.toLinearMap
  have hJ (p : Equation k m) : J (E (Submodule.Quotient.mk p)) = A p := by
    change (equationMultiples C m).liftQ A hA (E.symm (E (Submodule.Quotient.mk p))) = _
    rw [E.symm_apply_apply, Submodule.liftQ_apply]
  refine ⟨e, J, hinj, ?_, hJ, fun p hp => hA hp, ?_⟩
  · intro a
    obtain ⟨p, hp⟩ := hrs a
    rw [← hp, ← hE p, hJ, hE, hcompute]
  · intro p
    obtain ⟨F, hF⟩ := JointGeometry.PlaneCurveJets.exactArithmetic.{u, 0}.1 (equation C i)
    obtain ⟨f, hf⟩ := JointGeometry.PlaneCurveJets.exactArithmetic.{u, 0}.1 (dehomogenize k i p.val)
    refine ⟨F, f, hF, hf, ?_⟩
    rw [hJ]
    change Ideal.Quotient.mk _ (substitute x v (solution (equation C i) x v N)
      (dehomogenize k i p.val)) = _
    simp_rw [JointGeometry.PlaneCurveJets.exactArithmetic.{u, 0}.2 F f x v N, hF, hf]
    exact truncate_polynomial N _

end JointGeometry.PlaneCurveSectionsAndJets
