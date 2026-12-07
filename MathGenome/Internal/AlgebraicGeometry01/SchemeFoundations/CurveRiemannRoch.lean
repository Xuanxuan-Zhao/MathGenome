import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CurveRiemannRoch
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveFieldEquivalence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGlobalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularLocalLowDimension
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TraceDualityForLineBundles
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.CurveRiemannRoch
open Specs.SchemeFoundations.TraceDualityForLineBundles
open Specs.SchemeFoundations.SmoothProjectiveDuality (HSheaf dualCoefficients)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentialForms)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open SchemeFoundations.DerivedSchemeSections (baseScalars)
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve)
open scoped AlgebraicGeometry ZeroObject

universe u

namespace SchemeFoundations.CurveRiemannRoch

open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
open private existsFiniteModel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveFieldEquivalence
open private fiberOrder fiberOrder_equation from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open private eulerOfBound from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem proper_of_projective (p : X ⟶ Spec (CommRingCat.of k))
    (hp : IsProjectiveOver p) : IsProper p := by
  obtain ⟨n, i, hi, rfl⟩ := hp
  let : IsClosedImmersion i := hi
  let := ProperProjectiveSpace.isProper (Spec (CommRingCat.of k)) n
  infer_instance

private def normalCurve [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [IsProper p] (h : topologicalKrullDim X = 1) : NormalProperCurve k where
  scheme := X
  structureMap := p
  isCurve := ⟨inferInstance, inferInstance, inferInstance, h⟩
  normal x := by
    let := regularStalks_of_smooth p x
    apply AdvCommAlg.Normality.regularLocal_low_dimension_integrallyClosed
    rw [ringKrullDim_stalk_eq_coheight,
      ← Order.coheight_orderIso (irreducibleSetEquivPoints (α := X)).symm]
    exact (Order.coheight_le_krullDim _).trans_eq h

private theorem scalarGlobalSections [IsAlgClosed k] [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] :
    ∃ e : k ≃ₗ[k] HSheaf p (unit X) 0, e 1 = globalOne p := by
  let s := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop).hom
  let e : k ≃+* Γ(X, ⊤) := RingEquiv.ofBijective s (ProperGlobalFunctions.schemeConstants k X p)
  let T := baseScalars p ⊤
  let S := SchemeFoundations.DerivedSchemeSections.sections (⊤ : X.Opens)
  let e' : k ≃ₗ[k] T.obj (S.obj (unit X)) :=
    { __ := e.toEquiv
      map_add' := e.map_add
      map_smul' a b := by
        change e (a * b) =
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ ⊤ le_top).hom a * e b
        have hp : p.appLE ⊤ ⊤ le_top = p.appTop := p.appLE_eq_app
        rw [hp, map_mul]
        rfl }
  refine ⟨e'.trans (globalSectionsIso p).symm.toLinearEquiv, ?_⟩
  change (globalSectionsIso p).inv (e 1) = (globalSectionsIso p).inv (1 : Γ(X, ⊤))
  rw [map_one]

private theorem higherCohomologyZero (C : NormalProperCurve k) :
    ∀ (F : C.scheme.Modules), F.IsQuasicoherent → ∀ q : ℕ, 2 ≤ q →
      IsZero (HSheaf C.structureMap F q) := by
  let P := Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace
    (Spec (CommRingCat.of k)) 1
  obtain ⟨Y, f, hf, _, ⟨e⟩⟩ := existsFiniteModel k (IntegralCurves.functionField C)
  obtain ⟨faithful⟩ := NormalCurveExtension.functionFieldFunctor_fullyFaithful k
  let a : C ≅ Y := (faithful.preimageIso (Y := Opposite.op C) e).unop
  let j : C.scheme ≅ Y.scheme :=
    { hom := a.hom.val
      inv := a.inv.val
      hom_inv_id := congrArg (fun g : C ⟶ C ↦ g.val) a.hom_inv_id
      inv_hom_id := congrArg (fun g : Y ⟶ Y ↦ g.val) a.inv_hom_id }
  let g : C.scheme ⟶ P.left := j.hom ≫ f
  let : IsIso j.hom := j.isIso_hom
  let : IsFinite f := hf
  let : IsFinite g := inferInstanceAs (IsFinite (j.hom ≫ f))
  obtain ⟨A⟩ := RelativeProjectiveSpace.standardCharts (Spec (CommRingCat.of k)) 1
  let U (i : ULift.{u} (Fin 2)) : C.scheme.Opens := g ⁻¹ᵁ A.opens i.down
  have hcover : (⨆ i, U i) = ⊤ := by
    apply g.iSup_preimage_eq_top
    rw [← A.cover]
    exact Function.Surjective.iSup_congr (fun i : ULift.{u} (Fin 2) ↦ i.down)
      (fun i ↦ ⟨ULift.up i, rfl⟩) (fun _ ↦ rfl)
  have hAffine (i : ULift.{u} (Fin 2)) : IsAffineOpen (U i) := by
    obtain ⟨b, _, _⟩ := A.affineCoordinates i.down
    have h : IsAffineOpen (A.opens i.down) :=
      IsAffine.of_isIso ((A.affineIso i.down).hom ≫ b.hom)
    exact h.preimage g
  obtain ⟨cmp, _, _⟩ :=
    AffineCoverCohomology.separatedCoverComparison C.structureMap U hcover hAffine
  intro F hF q hq
  let B := (Specs.SchemeFoundations.AffineCoverCohomology.orderedCechValue
    C.structureMap U).obj F
  have hz : IsZero (B.X q) :=
    LinearAlgebraicGroups.OrderedCechComparison.isZero_sheafCech_X_of_card_le
      (X := Over.mk C.structureMap) U F q (by simpa using hq)
  exact ((B.sc q).isZero_homology_of_isZero_X₂ hz).of_iso (cmp F hF q)

private theorem complementaryRanks (trace : TraceDualityStatement.{u}) [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsProper p]
    (hp : IsProjectiveOver p) (hd : topologicalKrullDim X = 1) :
    ∀ (L : X.Modules), IsLineBundle L → ∀ (a b : ℕ), (b : ℤ) = 1 - (a : ℤ) →
      Module.finrank k (HSheaf p L a) =
        Module.finrank k (HSheaf p (dualCoefficients (relativeDifferentialForms p 1) L) b) := by
  obtain ⟨n, M, i, _, hi, B, Q, τ, h⟩ := trace k X p 1 hp (by simpa using hd)
  subst p
  obtain ⟨_, _, hpairs⟩ := h
  intro L hL a b hab
  obtain ⟨_, pair, perfect, _, _⟩ := hpairs L hL
  let p := i ≫ Specs.SchemeFoundations.AmbientProjectiveTraceDuality.structuralMap M
  let W := relativeDifferentialForms p 1
  let left := cohomologyNatIso p L a
  let right := cohomologyAtNat p (dualCoefficients W L) hab
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : Module.Finite k (HSheaf p L a) :=
    (ProperCohomologyFiniteness.affineFiniteness p L
      (FiniteTwistPresentations.lineBundle_coherent L hL) a).1
  let : Module.Finite k (H p L (a : ℤ)) := Module.Finite.equiv left.symm.toLinearEquiv
  let := perfect (a : ℤ)
  exact left.toLinearEquiv.finrank_eq.symm.trans
    ((Module.finrank_of_isPerfPair (pair (a : ℤ))).trans right.toLinearEquiv.finrank_eq)

private theorem rankCongr (p : X ⟶ Spec (CommRingCat.of k)) {F G : X.Modules}
    (e : F ≅ G) (q : ℕ) :
    Module.finrank k (HSheaf p F q) = Module.finrank k (HSheaf p G q) :=
  ((baseCohomologyValue p ⊤ q).mapIso e).toLinearEquiv.finrank_eq

private theorem divisorComplementIso [IsIntegral X] {W : X.Modules} {K : CartierDiv X}
    (eK : associatedModule K ≅ W) (D : CartierDiv X) :
    Nonempty (dualCoefficients W (associatedModule D) ≅ associatedModule (K - D)) := by
  let L := associatedModule D
  let M := associatedModule (K - D)
  obtain ⟨a, _⟩ := CartierAndWeilDivisors.associatedTensor X D (K - D)
  have hadd : D + (K - D) = K := by abel
  let e : tensor L M ≅ W := a ≪≫ eqToIso (congrArg associatedModule hadd) ≪≫ eK
  obtain ⟨ev, _, hev⟩ :=
    LineBundles.dualEvaluation X L (CartierAndWeilDivisors.associatedLine X D)
  exact ⟨LineBundles.tensorIso (Iso.refl (dual L)) e.symm ≪≫
    (LineBundles.tensorAssociator (dual L) L M).symm ≪≫
    LineBundles.tensorIso (asIso ev) (Iso.refl M) ≪≫ LineBundles.tensorUnitLeft M⟩

private theorem unitComplementIso (W : X.Modules) :
    Nonempty (dualCoefficients W (unit X) ≅ W) := by
  let O := unit X
  obtain ⟨ev, _, hev⟩ := LineBundles.dualEvaluation X O (LineBundles.unitIsLineBundle X)
  let e : dual O ≅ O :=
    (LineBundles.tensorSymmetry (dual O) O ≪≫ LineBundles.tensorUnitLeft (dual O)).symm ≪≫ asIso ev
  exact ⟨LineBundles.tensorIso e (Iso.refl W) ≪≫ LineBundles.tensorUnitLeft W⟩

private theorem degreeEuler (C : NormalProperCurve k) (D : CartierDiv C.scheme) :
    cartierDegree C.structureMap D =
      CurveDivisorDegree.eulerCharacteristic C (associatedModule D) -
        CurveDivisorDegree.eulerCharacteristic C (unit C.scheme) := by
  let W := CartierWeilComparison.toWeil C.scheme D
  have hW : Specs.SchemeFoundations.CurveDivisorDegree.IsWeilImage C D W :=
    fun _ _ h ↦ CartierWeilComparison.toWeil_equation h
  have he := (CurveDivisorDegree.eulerFormula C).2 D W hW
  refine Eq.trans ?_ he
  change cartierDegree C.structureMap D = AlgebraicCycle.degree C.structureMap W.val
  rw [AlgebraicCycle.degree_apply]
  apply finsum_congr
  intro x
  congr 1
  let c := D.toMul.val ⟨x, trivial⟩
  have hc : equationClass x c.out = c := Quotient.out_eq c
  change Scheme.ord c.out.val x = (fiberOrder x c).toAdd
  rw [← fiberOrder_equation x c.out, hc]

private theorem eulerTwoTerms (C : NormalProperCurve k)
    (F : C.scheme.Modules) (hF : F.IsQuasicoherent) :
    CurveDivisorDegree.eulerCharacteristic C F =
      (Module.finrank k (HSheaf C.structureMap F 0) : ℤ) -
        (Module.finrank k (HSheaf C.structureMap F 1) : ℤ) := by
  rw [eulerOfBound C F 2 (higherCohomologyZero C F hF)]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-- Curve Riemann–Roch from the specified cup-and-trace perfect pairings. -/
theorem riemannRoch_conditional (trace : TraceDualityStatement.{u}) :
    RiemannRochStatement.{u} := by
  intro k _ _ X _ p _ hp hd
  let : IsProper p := proper_of_projective p hp
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let C := normalCurve p hd
  have hscalar := scalarGlobalSections p
  refine ⟨hscalar, higherCohomologyZero C, ?_⟩
  obtain ⟨e, _⟩ := hscalar
  have h0O : Module.finrank k (HSheaf p (unit X) 0) = 1 :=
    e.finrank_eq.symm.trans (CommSemiring.finrank_self k)
  let W := relativeDifferentialForms p 1
  have hpair := complementaryRanks trace p hp hd
  have hO := LineBundles.unitIsLineBundle X
  obtain ⟨eW⟩ := unitComplementIso W
  have h0W : Module.finrank k (HSheaf p W 0) = genus p :=
    ((hpair (unit X) hO 1 0 (by decide)).trans (rankCongr p eW 0)).symm
  have h1W : Module.finrank k (HSheaf p W 1) = 1 :=
    ((hpair (unit X) hO 0 1 (by decide)).trans (rankCongr p eW 1)).symm.trans h0O
  have hQC (F : X.Modules) (hF : IsLineBundle F) : F.IsQuasicoherent :=
    coherent_isQuasicoherent (FiniteTwistPresentations.lineBundle_coherent F hF)
  have hEulerO : CurveDivisorDegree.eulerCharacteristic C (unit X) = 1 - (genus p : ℤ) := by
    rw [eulerTwoTerms C (unit X) (hQC _ hO)]
    change (Module.finrank k (HSheaf p (unit X) 0) : ℤ) - (genus p : ℤ) = _
    rw [h0O, Nat.cast_one]
  have degreeFormula (D : CartierDiv X) : cartierDegree p D =
      (h0 p D : ℤ) - (Module.finrank k (HSheaf p (associatedModule D) 1) : ℤ) -
        (1 - (genus p : ℤ)) := by
    have he := degreeEuler C D
    rw [eulerTwoTerms C (associatedModule D)
      (hQC _ (CartierAndWeilDivisors.associatedLine X D))] at he
    change cartierDegree p D =
      (h0 p D : ℤ) - (Module.finrank k (HSheaf p (associatedModule D) 1) : ℤ) -
        CurveDivisorDegree.eulerCharacteristic C (unit X) at he
    rwa [hEulerO] at he
  intro K hK
  obtain ⟨eK⟩ := hK
  constructor
  · have hdeg := degreeFormula K
    rw [show h0 p K = genus p from (rankCongr p eK 0).trans h0W,
      show Module.finrank k (HSheaf p (associatedModule K) 1) = 1 from
        (rankCongr p eK 1).trans h1W] at hdeg
    omega
  · intro D
    have hL := CartierAndWeilDivisors.associatedLine X D
    obtain ⟨eD⟩ := divisorComplementIso eK D
    have h1D : Module.finrank k (HSheaf p (associatedModule D) 1) = h0 p (K - D) :=
      (hpair (associatedModule D) hL 1 0 (by decide)).trans (rankCongr p eD 0)
    have hdeg := degreeFormula D
    rw [h1D] at hdeg
    omega

end SchemeFoundations.CurveRiemannRoch

universe v8_closure_b8904dae7dadfc5f_u0
theorem _root_.«SchemeFoundations».«CurveRiemannRoch».«riemannRoch» : _root_.«Specs».«SchemeFoundations».«CurveRiemannRoch».«RiemannRochStatement».{v8_closure_b8904dae7dadfc5f_u0} :=
  @_root_.«SchemeFoundations».«CurveRiemannRoch».«riemannRoch_conditional».{v8_closure_b8904dae7dadfc5f_u0} (@_root_.«SchemeFoundations».«TraceDualityForLineBundles».«traceDuality».{v8_closure_b8904dae7dadfc5f_u0})
