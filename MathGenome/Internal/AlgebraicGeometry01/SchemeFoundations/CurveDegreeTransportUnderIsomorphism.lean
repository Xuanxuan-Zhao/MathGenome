import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CurveDegreeTransportUnderIsomorphism
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowFirstChernAction
open Specs.SchemeFoundations.CurveDegreeTransportUnderIsomorphism
open Specs.SchemeFoundations.SurfaceDivisorIntersection (IsCurveDegree)

open private sectionDivisor_iso sectionDivisor_pullback from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private pointDim_closedImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private order_eq_of_flat_preimmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private residueDegree_comp residueDegree_openImmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves

namespace SchemeFoundations.CurveDegreeTransportUnderIsomorphism

universe u

noncomputable section

variable {k : Type u} [Field k] {C B : Scheme.{u}}

private theorem lineBundle_of_iso {M N : C.Modules} (e : M ≅ N)
    (h : IsLineBundle N) : IsLineBundle M := by
  intro x
  obtain ⟨U, hx, ⟨a⟩⟩ := h x
  exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ a⟩⟩

private theorem pullback_divisor_coefficients [IsIntegral B] [IsIntegral C]
    [IsNoetherian B] [IsNoetherian C] (f : B ⟶ C) [IsIso f]
    {D : CartierDiv C} {W : WeilDiv C} (hW : IsDivisorCycle D W)
    {V : WeilDiv B} (hV : IsDivisorCycle (CartierAndWeilDivisors.pullbackCartier f D) V) :
    ∀ x, V.val x = W.val (f x) := by
  intro x
  obtain ⟨U, hx, a, ha⟩ := CartierAndWeilDivisors.exists_equation D (f x)
  rw [hW _ U hx a ha, hV x (f ⁻¹ᵁ U) hx _ (CartierAndWeilDivisors.pullbackCartier_equation f D U a ha)]
  exact order_eq_of_flat_preimmersion f x a

private theorem degree_of_iso_coefficients [CompactSpace C] [CompactSpace B]
    (f : B ⟶ C) [IsIso f] (p : C ⟶ Spec (.of k))
    (V : AlgebraicCycle B ℤ) (W : AlgebraicCycle C ℤ)
    (h : ∀ x, V x = W (f x)) :
    degree (f ≫ p) (cutCycle 0 V) = degree p (cutCycle 0 W) := by
  classical
  let e : CyclePoint B 0 ≃ CyclePoint C 0 :=
    f.homeomorph.toEquiv.subtypeEquiv (fun x ↦ by
      change HasDimension (pointDim x) 0 ↔ HasDimension (pointDim (f x)) 0
      have hdim : pointDim (f x) = pointDim x := pointDim_closedImmersion f x
      rw [hdim])
  let F := (Finsupp.mapDomain.addMonoidHom (M := ℤ) e : Cycles B 0 →+ Cycles C 0)
  have hF : F (cutCycle 0 V) = cutCycle 0 W := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change Finsupp.mapDomain e (cutCycle 0 V) (e x) = W (f x.val)
    rw [Finsupp.mapDomain_apply_of_injective e.injective, cutCycle_apply, h]
  have hd : (degree p).comp F = degree (f ≫ p) := by
    apply Finsupp.addHom_ext
    intro x a
    simp only [AddMonoidHom.comp_apply, F, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, degree, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
    rw [residueDegree_comp, residueDegree_openImmersion f, mul_one]
    rfl
  rw [← hF, ← AddMonoidHom.comp_apply, hd]

/-- An isomorphism over the base field preserves the degree of a line module. -/
theorem curveDegreeTransport : curveDegreeTransportType.{u} := by
  intro k _ C B _ _ _ _ p q e hp L M he n hn
  obtain ⟨moduleIso⟩ := he
  obtain ⟨hL, _, hdegree⟩ := hn
  have hM : IsLineBundle M :=
    lineBundle_of_iso moduleIso (LineBundles.pullbackIsLineBundle e.hom L hL)
  let L' : LineBundle C := ⟨M, hM⟩
  obtain ⟨s⟩ := ChowFirstChernAction.rationalSectionExists L'
  obtain ⟨D, hD, _⟩ := ChowFirstChernAction.sectionDivisorExists L' s
  obtain ⟨W, hW, _⟩ := ChowFirstChernAction.divisorCycleExists D
  refine ⟨hM, ⟨s, D, W, hD, hW⟩, ?_⟩
  intro t E V hE hV
  let f := e.inv
  have heq : f ≫ e.hom = 𝟙 B := e.inv_hom_id
  have hbase : f ≫ p = q := by rw [← hp, ← Category.assoc, heq, Category.id_comp]
  let inverseModuleIso : (Scheme.Modules.pullback f).obj M ≅ L :=
    (Scheme.Modules.pullback f).mapIso moduleIso ≪≫
      (Scheme.Modules.pullbackComp f e.hom).app L ≪≫
      (Scheme.Modules.pullbackCongr heq).app L ≪≫ (Scheme.Modules.pullbackId B).app L
  obtain ⟨t', ht'⟩ := sectionDivisor_pullback f hE
  obtain ⟨w, hw⟩ := sectionDivisor_iso inverseModuleIso ht'
  obtain ⟨Z, hZ, _⟩ := ChowFirstChernAction.divisorCycleExists
    (CartierAndWeilDivisors.pullbackCartier f E)
  calc
    n = degree q (cutCycle 0 Z.val) := hdegree w _ Z hw hZ
    _ = degree p (cutCycle 0 V.val) :=
      hbase ▸ degree_of_iso_coefficients f p Z.val V.val
        (pullback_divisor_coefficients f hV hZ)

end

end SchemeFoundations.CurveDegreeTransportUnderIsomorphism
