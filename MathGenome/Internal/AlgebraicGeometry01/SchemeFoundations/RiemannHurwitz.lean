import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RiemannHurwitz
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LocalRamificationOrders
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DegreeOfCurvePullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveRiemannRoch
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing
open SchemeFoundations.DivisorSpecs
open SchemeFoundations.LineBundleSpecs (StalkRing)
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve genericStalkMap)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.CurveDivisorDegree (IsWeilImage degreeValue)
open Specs.SchemeFoundations.CurveRiemannRoch (RiemannRochStatement cartierDegree genus)
open Specs.SchemeFoundations.DegreeOfCurvePullback (ramificationIndexValue)
open Specs.SchemeFoundations.RelativeDifferentialRamification
  (Curve Nonconstant Separable IsDifferential coefficient)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentials relativeDifferentialForms)
open Specs.SchemeFoundations.RiemannHurwitz

universe u

namespace SchemeFoundations.RiemannHurwitz

open CartierAndWeilDivisors (exists_equation)
open CartierWeilComparison (toWeil toWeil_equation toWeil_principal)
open private hom_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialTransitivity
open private fiberOrder fiberOrder_equation from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private theorem isProper_of_projective {X S : Scheme.{u}} (p : X ⟶ S)
    (hp : ClassicallyProjective p) : IsProper p := by
  obtain ⟨n, i, hi, rfl⟩ := hp
  letI := hi
  letI := ProperProjectiveSpace.isProper S n
  infer_instance

private def normalProperCurve {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    (h : Curve X p) : NormalProperCurve k where
  scheme := X
  structureMap := p
  isCurve := ⟨inferInstance, inferInstance, h.quasiCompact, h.dimension⟩
  normal x := by
    refine ⟨inferInstance, ?_⟩
    by_cases hx : x = genericPoint X
    · subst x
      change IsIntegrallyClosed X.functionField
      infer_instance
    · have hclosed := IntegralCurves.isClosed_singleton_of_ne_genericPoint h.dimension hx
      have hstalk := RelativeDifferentialRamification.curveStalks p h
      letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
      exact (AdvCommAlg.Normality.dimension_one_dvr_equivalences (StalkRing x)
        (hstalk.2 x hclosed).1).1.mpr (hstalk.1 x)
  proper := isProper_of_projective p h.projective

private theorem curveOfProjective {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (hp : ClassicallyProjective p)
    (hdim : topologicalKrullDim X = 1) : Curve X p :=
  letI := isProper_of_projective p hp
  ⟨hp, inferInstance, hdim⟩

private theorem differential_unique {X Y S : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ S)
    {a b : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p)}
    (ha : IsDifferential f p a) (hb : IsDifferential f p b) : a = b := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply hom_ext
  intro U r
  exact (ha U.unop r).trans (hb U.unop r).symm

private theorem index_eq_order_toNat {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (a : StalkRing (f x)) (ha : Ideal.span {a} = maximalIdeal (StalkRing (f x))) :
    ramificationIndexValue f x = (Ring.ord (StalkRing x) (f.stalkMap x a)).toNat := by
  unfold ramificationIndexValue Ring.ord
  rw [← ha, Ideal.map_span, Set.image_singleton]

private def canonicalIso {X S : Scheme.{u}} (p : X ⟶ S) :
    relativeDifferentials p ≅ relativeDifferentialForms p 1 :=
  (SchemeFoundations.exteriorPowerOneIso (relativeDifferentials p)).symm

private theorem degree_toWeil {k : Type u} [Field k] (X : NormalProperCurve k)
    (D : CartierDiv X.scheme) :
    degreeValue X (toWeil X.scheme D) = cartierDegree X.structureMap D := by
  unfold degreeValue cartierDegree
  change (∑ᶠ x : X.scheme, X.structureMap.residueDegree x •
    weilCoefficient (toWeil X.scheme D) x) = _
  refine finsum_congr fun x ↦ congrArg (X.structureMap.residueDegree x • ·) ?_
  let c := D.toMul.val ⟨x, trivial⟩
  change (fiberOrder x c).toAdd = Scheme.ord c.out.val x
  have hr : equationClass x c.out = c := Quotient.out_eq' c
  rw [← fiberOrder_equation, hr]

private theorem degree_toWeil_principal {k : Type u} [Field k] (X : NormalProperCurve k)
    {D : CartierDiv X.scheme} (hD : D ∈ (principalCartierHom X.scheme).range) :
    degreeValue X (toWeil X.scheme D) = 0 := by
  obtain ⟨a, rfl⟩ := hD
  rw [toWeil_principal]
  exact DegreeOfCurvePullback.principalDegreeZero X _ ⟨a.toMul, fun _ ↦ rfl⟩

private theorem pullback_unique {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] {a b : CartierDiv Y →+ CartierDiv X}
    (ha : ∀ (D : CartierDiv Y) (V : Y.Opens) (s : Y.functionFieldˣ), HasEquation D V s →
      HasEquation (a D) (f ⁻¹ᵁ V) (Units.map (functionFieldPullback f).toMonoidHom s))
    (hb : ∀ (D : CartierDiv Y) (V : Y.Opens) (s : Y.functionFieldˣ), HasEquation D V s →
      HasEquation (b D) (f ⁻¹ᵁ V) (Units.map (functionFieldPullback f).toMonoidHom s)) :
    a = b := by
  apply AddMonoidHom.ext
  intro D
  apply Additive.toMul.injective
  apply Subtype.ext
  funext x
  obtain ⟨V, hx, s, hs⟩ := exists_equation D (f x.1)
  exact (ha D V s hs ⟨x.1, hx⟩).trans (hb D V s hs ⟨x.1, hx⟩).symm

private theorem tame_coefficient {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (p : Y ⟶ Spec (.of k)) [IsFinite f] [Smooth p] [Smooth (f ≫ p)]
    (hX : Curve X (f ≫ p)) (hY : Curve Y p) (hnc : Nonconstant f) (hsep : Separable f)
    {df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶ relativeDifferentials (f ≫ p)}
    (hdf : IsDifferential f p df) (x : X) (hx : IsClosed ({x} : Set X))
    (htame : IsUnit (ramificationIndexValue f x : k)) :
    coefficient df x = ((ramificationIndexValue f x - 1 : ℕ) : ℕ∞) := by
  obtain ⟨dg, hdg, hlocal⟩ := LocalRamificationOrders.completedOrders f p
    hX.projective hX.dimension hY.projective hY.dimension hnc hsep
  have heq := differential_unique f p hdf hdg
  subst dg
  obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩, hparam⟩ := hlocal x hx
  obtain ⟨_, _, _, _, e, _, _,
    _, _, _, _, _, he, _, _, _, _, _, _, _, _, ht, _⟩ := hparam a b ha hb
  have hindex : ramificationIndexValue f x = e := by
    rw [index_eq_order_toNat f x a ha, he]
    simp
  rw [hindex] at htame ⊢
  exact ht htame

/-- The Riemann–Hurwitz identities conditional on the frozen Riemann–Roch
statement. -/
theorem riemannHurwitz_conditional (rr : RiemannRochStatement.{u}) :
    RiemannHurwitzStatement.{u} := by
  intro k _ _ X Y _ _ f p _ _ _ hprojX hdimX hprojY hdimY hnc hsep
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have hX := curveOfProjective (f ≫ p) hprojX hdimX
  have hY := curveOfProjective p hprojY hdimY
  let CX := normalProperCurve (f ≫ p) hX
  let CY := normalProperCurve p hY
  obtain ⟨df, hd, hdf, _, _, _, _, _, hN, R, _, W, _, hWeil, hcoeff, _, pull, hpull, hclass⟩ :=
    RelativeDifferentialRamification.ramification f p hX hY hnc hsep
  letI : IsDominant f := hd
  letI : Algebra Y.functionField X.functionField := (genericStalkMap f).hom.toAlgebra
  obtain ⟨hd', pull', hpull', hdeg⟩ :=
    DegreeOfCurvePullback.divisorPullback CX CY f rfl hnc
  have hEq : pull' = pull := pullback_unique f hpull' hpull
  subst pull'
  refine ⟨df, R, W, hd, pull, hdf, hWeil, hcoeff, hpull, ?_, ?_,
    tame_coefficient f p hX hY hnc hsep hdf⟩
  · intro KX KY hKX hKY
    exact hclass KX KY ⟨hKX.some ≪≫ (canonicalIso (f ≫ p)).symm⟩
      ⟨hKY.some ≪≫ (canonicalIso p).symm⟩
  · obtain ⟨KX, hKX⟩ := CartierPicard.representsLineBundles X
      ⟨relativeDifferentials (f ≫ p), RelativeDifferentialRamification.differentialLine (f ≫ p) hX⟩
    obtain ⟨KY, hKY⟩ := CartierPicard.representsLineBundles Y
      ⟨relativeDifferentials p, RelativeDifferentialRamification.differentialLine p hY⟩
    have hKdegX := (rr k X (f ≫ p) hprojX hdimX).2.2 KX
      ⟨hKX.some ≪≫ canonicalIso (f ≫ p)⟩ |>.1
    have hKdegY := (rr k Y p hprojY hdimY).2.2 KY
      ⟨hKY.some ≪≫ canonicalIso p⟩ |>.1
    have hsum : degreeValue CX (toWeil CX.scheme KX) =
        degreeValue CX (toWeil CX.scheme (pull KY)) + degreeValue CX (toWeil CX.scheme R) := by
      simpa only [map_sub, map_add, sub_eq_zero] using
        degree_toWeil_principal CX (hclass KX KY hKX hKY)
    have hCY : IsWeilImage CY KY (toWeil CY.scheme KY) :=
      fun _ _ h x ↦ toWeil_equation h x
    have hCX : IsWeilImage CX (pull KY) (toWeil CX.scheme (pull KY)) :=
      fun _ _ h x ↦ toWeil_equation h x
    have hpdeg := ((hdeg KY (toWeil CY.scheme KY) hCY).2 _ hCX).2
    have hdY := (degree_toWeil CY KY).trans hKdegY
    calc
      _ = degreeValue CX (toWeil CX.scheme KX) :=
        hKdegX.symm.trans (degree_toWeil CX KX).symm
      _ = degreeValue CX (toWeil CX.scheme (pull KY)) + degreeValue CX (toWeil CX.scheme R) :=
        hsum
      _ = _ := congrArg₂ (· + ·)
        (hpdeg.trans (congrArg ((Module.finrank Y.functionField X.functionField : ℤ) * ·) hdY))
        (degree_toWeil CX R)

/-- The wild example uses the actual projective morphism and its stalk map. -/
theorem artinSchreier_conditional : ArtinSchreierStatement.{u} := by
  refine ⟨LocalRamificationOrders.artinSchreierInfinity, ?_⟩
  intro k _ _ p _ _
  obtain ⟨C, e, a, f, hcharts, hbase, hpoly, hfinite, hnc, hsep, hx, hfix,
    i, g, hi, hmap, hfrac, hv, horder, df, hdf, _, _, hlength⟩ :=
    LocalRamificationOrders.artinSchreierProjectiveLine k p
  refine ⟨C, e, a, f, hcharts, hbase, hpoly, hfinite, hnc, hsep, hx, hfix, i, g, hi, hmap, hfrac, hv,
    ?_, df, hdf, hlength⟩
  rw [index_eq_order_toNat f _ _ hv, horder]
  simp

end SchemeFoundations.RiemannHurwitz

universe v8_closure_1758a18ad4e018c3_u0
theorem _root_.«SchemeFoundations».«RiemannHurwitz».«artinSchreier» : _root_.«Specs».«SchemeFoundations».«RiemannHurwitz».«ArtinSchreierStatement».{v8_closure_1758a18ad4e018c3_u0} :=
  @_root_.«SchemeFoundations».«RiemannHurwitz».«artinSchreier_conditional».{v8_closure_1758a18ad4e018c3_u0}
theorem _root_.«SchemeFoundations».«RiemannHurwitz».«riemannHurwitz» : _root_.«Specs».«SchemeFoundations».«RiemannHurwitz».«RiemannHurwitzStatement».{v8_closure_1758a18ad4e018c3_u0} :=
  @_root_.«SchemeFoundations».«RiemannHurwitz».«riemannHurwitz_conditional».{v8_closure_1758a18ad4e018c3_u0} (@_root_.«SchemeFoundations».«CurveRiemannRoch».«riemannRoch».{v8_closure_1758a18ad4e018c3_u0})
