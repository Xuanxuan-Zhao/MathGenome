import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractedCurveCartierDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineTwistSectionProducts
import Mathlib.RingTheory.KrullDimension.Polynomial
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace SchemeFoundations.ContractedCurveCartierDegree

open Specs.SchemeFoundations.ContractedCurveCartierDegree
open Specs.SchemeFoundations.SurfaceDivisorIntersection
open Specs.SchemeFoundations.ContractingLinearSystem (HasSelfIntersection)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace CoordinateIndices)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model P model_eq modelTwist twist)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open DivisorSpecs LineBundleSpecs

/-- The equation condition determines the Cartier divisor of an effective ideal pointwise. -/
theorem representedEffectiveDivisor_eq : representedEffectiveDivisor_eqType.{u} := by
  intro X _ I hI hI' D D' hD hD'
  apply Additive.toMul.injective
  apply Subtype.ext
  funext x
  obtain ⟨U, hx, a, ha, hspan⟩ := hI x.val
  let : Nonempty U.val := ⟨⟨x.val, hx⟩⟩
  exact (hD U a ha hspan ⟨x.val, hx⟩).trans (hD' U a ha hspan ⟨x.val, hx⟩).symm

/-- Specialize the surface formula to the divisor in the given self-intersection premise. -/
theorem selfIntersection_restrictionDegree : selfIntersection_restrictionDegreeType.{u} := by
  intro k _ _ X E _ _ p _ hp hn i _ hE r h
  obtain ⟨hX, A, hI, D, hD, hDself⟩ := h
  let := hX
  obtain ⟨hI', D', hD', _, _, hE', hN, hNI, hres⟩ := SurfaceDivisorIntersection.curveRestriction p hp A i hE
  let := hE'
  let := hN
  let := hNI
  have hDD' := @representedEffectiveDivisor_eq X _ i.ker hI hI' D D' hD hD'
  subst D'
  have hd := (hres D).1
  rw [hDself] at hd
  exact ⟨hE', hI, D, hD, hd⟩

/-- Pullback preserves the tensor cancellation of opposite Cartier lines. -/
theorem pullback_cartier_inverse {X T : Scheme.{u}} [IsIntegral X]
    (b : T ⟶ X) (D : CartierDiv X) :
    Nonempty (tensor ((Scheme.Modules.pullback b).obj (associatedModule (-D)))
      ((Scheme.Modules.pullback b).obj (associatedModule D)) ≅ unit T) := by
  let p := Scheme.Modules.pullback b
  obtain ⟨e, _⟩ := CartierAndWeilDivisors.associatedTensor X (-D) D
  obtain ⟨t⟩ := CartierPicard.principalIso (1 : X.functionFieldˣ)
  have h0 : principalCartierHom X (Additive.ofMul (1 : X.functionFieldˣ)) = 0 :=
    map_zero (principalCartierHom X)
  have hmod : Nonempty (associatedModule (0 : CartierDiv X) ≅ unit X) := by
    rw [h0] at t
    exact ⟨t.symm⟩
  obtain ⟨z⟩ := hmod
  obtain ⟨c⟩ := LineBundles.linePullbackTensor b _ _
    (CartierAndWeilDivisors.associatedLine X (-D)) (CartierAndWeilDivisors.associatedLine X D)
  have h : associatedModule (-D + D) = associatedModule (0 : CartierDiv X) :=
    congrArg associatedModule (neg_add_cancel D)
  exact ⟨c.symm ≪≫ p.mapIso (e ≪≫ eqToIso h ≪≫ z) ≪≫ LineBundles.pullbackUnitIso b⟩

section PicardDegree

open ChowCycleSpecs
open Specs.SchemeFoundations.ProjectiveLineTwistSectionProducts (SectionComparison)
open private chart_mem from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineTwistSectionProducts

attribute [local instance] Classical.propDecidable

private theorem closedPoint_cycleDegree {k : Type u} [Field k] {C : Scheme.{u}}
    [CompactSpace C] (p : C ⟶ Spec (.of k)) (x : C)
    (hx : IsClosed ({x} : Set C)) (hr : p.residueDegree x = 1) (W : WeilDiv C)
    (hw : ∀ y : C, W.val y = if y = x then 1 else 0) :
    degree p (cutCycle 0 W.val) = 1 := by
  classical
  have hdim : HasDimension (pointDim x) 0 := by
    refine ⟨le_rfl, ?_⟩
    unfold pointDim
    rw [hx.closure_eq]
    let : Unique ({x} : Set C) := Set.uniqueSingleton x
    change topologicalKrullDim ({x} : Set C) = 0
    let : Nonempty (IrreducibleCloseds ({x} : Set C)) :=
      ⟨⟨{⟨x, rfl⟩}, isIrreducible_singleton, isClosed_singleton⟩⟩
    exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) Order.krullDim_nonneg
  let cx : CyclePoint C 0 := ⟨x, hdim⟩
  have hc : cutCycle 0 W.val = Finsupp.single cx 1 := by
    ext y
    change W.val y.1 = _
    rw [hw]
    by_cases hy : y = cx
    · subst y
      simp [cx]
    · have hv : y.1 ≠ x := fun eq ↦ hy (Subtype.ext eq)
      simp [Finsupp.single_eq_of_ne hy, hv]
  rw [hc]
  simp [degree, hr, cx, zmultiplesHom_apply]

private theorem modelTwist_isLineBundle {A : CommRingCat.{u}}
    (M : ProjectiveComparison A 1) (S : SectionComparison M) :
    IsLineBundle (modelTwist M.p 1) := by
  intro x
  obtain ⟨i, hi⟩ := chart_mem M x
  let h := ProjectiveLineTwistSectionProducts.projectiveLine_coordinateFrames M S i
  exact ⟨_, hi, ⟨(@asIso _ _ _ _ _ h).symm⟩⟩

private theorem inverseCartier_on_model
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (M : ProjectiveComparison (.of k) 1) (S : SectionComparison M)
    [IsIntegral (P M.p)] [IsNoetherian (P M.p)]
    (hDim : topologicalKrullDim (P M.p) = 1)
    (f : P M.p ⟶ X) (D : CartierDiv X)
    (hD : IsCurveDegree (Model M.p).hom ((Scheme.Modules.pullback f).obj (associatedModule D)) (-1)) :
    Nonempty (((Scheme.Modules.pullback f).obj (associatedModule (-D))) ≅ modelTwist M.p 1) := by
  classical
  obtain ⟨hline, ⟨s, Ds, Ws, hs, hw⟩, hdeg⟩ := hD
  let L : LineBundle (P M.p) := ⟨_, hline⟩
  let N := LineBundles.pullbackLineBundle f
    ⟨associatedModule (-D), CartierAndWeilDivisors.associatedLine X (-D)⟩
  let T : LineBundle (P M.p) := ⟨_, modelTwist_isLineBundle M S⟩
  obtain ⟨G, hone, hmul, d, hd, hzero, _, _⟩ :=
    ProjectiveLineDegreeAndTwists.projectiveLineDegree (Model M.p).hom hDim
      ⟨eqToIso (model_eq (.of k) 1 M.p).symm⟩
  let : CommGroup (Pic (P M.p)) := G
  have hdL : d (Additive.ofMul (picClass L)) = -1 := (hd L s Ds Ws hs hw).trans (hdeg s Ds Ws hs hw).symm
  obtain ⟨_, _, x, rt, Dt, Wt, _, _, hx, hr, _, hs', hw', hcoeff⟩ :=
    ProjectiveLineTwistSectionProducts.projectiveLine_coordinateDivisor M S
  have hdT : d (Additive.ofMul (picClass T)) = 1 :=
    (hd T rt Dt Wt hs' hw').trans (closedPoint_cycleDegree _ x hx hr Wt hcoeff)
  let hNL := LineBundles.tensorIsLineBundle (P M.p) N.val L.val N.property L.property
  have hNLclass : picClass N * picClass L = (1 : Pic (P M.p)) := by
    rw [hmul N L hNL, hone (LineBundles.unitIsLineBundle _)]
    exact Quotient.sound (pullback_cartier_inverse f D)
  have hdN : d (Additive.ofMul (picClass N)) = 1 := by
    have h := congrArg (fun v : Pic (P M.p) ↦ d (Additive.ofMul v)) hNLclass
    change d (Additive.ofMul (picClass N) + Additive.ofMul (picClass L)) = d 0 at h
    rw [map_add, map_zero, hdL] at h
    omega
  obtain ⟨R, hR⟩ := Quotient.exists_rep (s := lineBundleIso (P M.p)) (picClass N / picClass T)
  change picClass R = _ at hR
  have hdR : d (Additive.ofMul (picClass R)) = 0 := by
    rw [hR]
    change d (Additive.ofMul (picClass N) - Additive.ofMul (picClass T)) = 0
    rw [map_sub, hdN, hdT, sub_self]
  have hRone : picClass R = 1 :=
    (Quotient.sound (hzero R hdR)).trans (hone (LineBundles.unitIsLineBundle _)).symm
  have he : picClass N = picClass T := div_eq_one.mp (hR.symm.trans hRone)
  exact @Quotient.exact _ (lineBundleIso (P M.p)) N T he

end PicardDegree

open private chartToSpec projectiveLine_proper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists

private theorem projectiveLine_dimension {k : Type u} [Field k]
    [IsIntegral ((projectiveSpace (Spec (.of k)) 1).left)] :
    topologicalKrullDim ((projectiveSpace (Spec (.of k)) 1).left) = 1 := by
  let P := projectiveSpace (Spec (.of k)) 1
  let charts := Classical.choice (RelativeProjectiveSpace.standardCharts (Spec (.of k)) 1)
  let i : Fin 2 := 0
  let U := charts.opens i
  let e := chartToSpec charts i
  let R := MvPolynomial (ULift.{u} (CoordinateIndices i)) k
  let : Nonempty U := ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec (.of R))))⟩
  let : IsProper P.hom := projectiveLine_proper
  rw [← IntegralSchemeDimension.open_dimension k P.left P.hom U,
    e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom]
  change topologicalKrullDim (PrimeSpectrum R) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_congr Equiv.ulift,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

private theorem transportTwistOnModel {S : Scheme.{u}} {P Q : Over S} (h : P = Q)
    (L : Q.left.Modules) :
    Nonempty (((Scheme.Modules.pullback (eqToHom h).left).obj L) ≅
      cast (congrArg (fun T : Over S ↦ T.left.Modules) h.symm) L) := by
  subst Q
  exact ⟨(Scheme.Modules.pullbackId P.left).app L⟩

private theorem selfIntersection_congr_ker {k : Type u} [Field k] {X C E : Scheme.{u}}
    [IsIntegral X] (p : X ⟶ Spec (.of k)) (hn : topologicalKrullDim X = 2)
    {f : C ⟶ X} {i : E ⟶ X} (h : f.ker = i.ker) (n : ℤ) :
    HasSelfIntersection p hn f n = HasSelfIntersection p hn i n := by
  unfold HasSelfIntersection
  rw [h]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restrictionDegree_of_curve_iso
    {k : Type u} [Field k] [IsAlgClosed k] {X C E : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = 2) (i : E ⟶ X) [IsClosedImmersion i]
    (e : E ≅ C) (pp : C ⟶ Spec (.of k)) (he : (e.inv ≫ i) ≫ p = pp)
    (hDim : topologicalKrullDim C = 1) (hs : HasSelfIntersection p hn i (-1)) :
    ∃ hC : IsNoetherian C, letI := hC
    ∃ (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
      RepresentsEffective ⟨i.ker, hI⟩ D ∧
      IsCurveDegree pp ((Scheme.Modules.pullback (e.inv ≫ i)).obj (associatedModule D)) (-1) := by
  let f := e.inv ≫ i
  let : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (e.inv ≫ i))
  have hfker : f.ker = i.ker := Scheme.Hom.ker_comp_of_isIso e.inv i
  have hself' : HasSelfIntersection p hn f (-1) :=
    (selfIntersection_congr_ker p hn hfker (-1)).mpr hs
  obtain ⟨hC, hI, D, hD, hdeg⟩ :=
    selfIntersection_restrictionDegree p hp hn f hDim (-1) hself'
  let := hC
  let hI' : IsEffectiveCartier i.ker := hfker ▸ hI
  have hEq : (⟨f.ker, hI⟩ : EffectiveCartier X) = ⟨i.ker, hI'⟩ := Subtype.ext hfker
  have hD' : RepresentsEffective ⟨i.ker, hI'⟩ D :=
    (congrArg (fun I ↦ RepresentsEffective I D) hEq).mp hD
  exact ⟨hC, hI', D, hD', (congrArg (fun q ↦
    IsCurveDegree q ((Scheme.Modules.pullback f).obj (associatedModule D)) (-1)) he).mp hdeg⟩

set_option backward.isDefEq.respectTransparency false in
private theorem transport_from_model {A : CommRingCat.{u}} {X E : Scheme.{u}}
    {p : E ⟶ Spec A} (eP : Over.mk p ≅ projectiveSpace (Spec A) 1)
    (M : ProjectiveComparison A 1) (i : E ⟶ X) (N : X.Modules) :
    let eM := eP ≪≫ eqToIso (model_eq A 1 M.p)
    let eM' : E ≅ P M.p := (Over.forget (Spec A)).mapIso eM
    ((Scheme.Modules.pullback (eM'.inv ≫ i)).obj N ≅ modelTwist M.p 1) →
      Nonempty ((Scheme.Modules.pullback i).obj N ≅
        (Scheme.Modules.pullback eP.hom.left).obj (twist A 1 1)) := by
  dsimp only
  intro degIso
  let eM := eP ≪≫ eqToIso (model_eq A 1 M.p)
  let eM' : E ≅ P M.p := (Over.forget (Spec A)).mapIso eM
  let f := eM'.inv ≫ i
  let F := Scheme.Modules.pullback eM'.hom
  have hF : eM'.hom ≫ f = i := eM'.hom_inv_id_assoc i
  let prep : F.obj ((Scheme.Modules.pullback f).obj N) ≅
      (Scheme.Modules.pullback i).obj N :=
    (Scheme.Modules.pullbackComp eM'.hom f).app N ≪≫ (Scheme.Modules.pullbackCongr hF).app N
  obtain ⟨tr⟩ := transportTwistOnModel (model_eq A 1 M.p) (modelTwist M.p 1)
  have hactual : cast (congrArg (fun T : Over (Spec A) ↦ T.left.Modules) (model_eq A 1 M.p).symm)
      (modelTwist M.p 1) = twist A 1 1 := (M.actual_twist 1).symm
  let swap : F.obj (modelTwist M.p 1) ≅ (Scheme.Modules.pullback eP.hom.left).obj (twist A 1 1) :=
    (Scheme.Modules.pullbackComp eP.hom.left (eqToHom (model_eq A 1 M.p)).left).symm.app _ ≪≫
      (Scheme.Modules.pullback eP.hom.left).mapIso (tr ≪≫ eqToIso hactual)
  exact ⟨prep.symm ≪≫ F.mapIso degIso ≪≫ swap⟩

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the negative of the actual Cartier divisor of the rational curve. -/
theorem inverseCartier_on_curve
    {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = 2) (i : E ⟶ X) [IsClosedImmersion i]
    (eP : Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1)
    (hself : HasSelfIntersection p hn i (-1)) :
    ∃ (_ : IsIntegral E) (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
      RepresentsEffective ⟨i.ker, hI⟩ D ∧
      Nonempty ((Scheme.Modules.pullback i).obj (associatedModule (-D)) ≅
        (Scheme.Modules.pullback eP.hom.left).obj (twist (.of k) 1 1)) := by
  let A := CommRingCat.of k
  obtain ⟨M, ⟨S⟩⟩ := ProjectiveLineTwistSectionProducts.projectiveLine_sectionComparison A
  let P₀ := projectiveSpace (Spec A) 1
  let eM := eP ≪≫ eqToIso (model_eq A 1 M.p)
  let eM' : E ≅ P M.p := (Over.forget (Spec A)).mapIso eM
  obtain ⟨hInt, _, _⟩ := ProjectiveLineTwistSectionProducts.projectiveLine_coordinateDivisor M S
  let : IsIntegral (P M.p) := hInt
  let r : P₀.left ≅ P M.p := (Over.forget (Spec A)).mapIso (eqToIso (model_eq A 1 M.p))
  let : IsIntegral P₀.left := IsIntegral.of_isIso r.inv
  have hDim : topologicalKrullDim (P M.p) = 1 :=
    (r.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq r.hom).symm.trans projectiveLine_dimension
  have hfP : (eM'.inv ≫ i) ≫ p = (Model M.p).hom := by
    rw [Category.assoc]
    exact Over.w eM.inv
  obtain ⟨hNoeth, hI, D, hD, hdeg⟩ := restrictionDegree_of_curve_iso
    p hp hn i eM' (Model M.p).hom hfP hDim hself
  let := hNoeth
  obtain ⟨degIso⟩ := inverseCartier_on_model M S hDim (eM'.inv ≫ i) D hdeg
  exact ⟨IsIntegral.of_isIso eM'.inv, hI, D, hD, transport_from_model eP M i _ degIso⟩

end SchemeFoundations.ContractedCurveCartierDegree
