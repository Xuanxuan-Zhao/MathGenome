import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractingLinearSystem
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceDivisorIntersection
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SteinFactorization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperQuasiFiniteIsFinite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceLocalFactoriality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.RingTheory.KrullDimension.Polynomial
import MathGenome.Internal.AdvancedHomologicalAlgebra.Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ContractingLinearSystem

set_option linter.style.haveILetI false

open Specs.SchemeFoundations.ContractingLinearSystem
open Specs.SchemeFoundations.AssociatedAffineSheaves (structureMap ringSheafPushforward)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open Specs.SchemeFoundations.SteinFactorization (steinFactorizationType)

/-- A section ring on a nonempty open of a normal integral scheme is integrally closed.
Local representatives of an integral element agree on overlaps in the function field. -/
theorem isIntegrallyClosed_on_open {X : Scheme.{u}} [IsIntegral X] (hX : isNormal X)
    (U : X.Opens) [hne : Nonempty U] : IsIntegrallyClosed Γ(X, U) := by
  classical
  have hfaithful : FaithfulSMul Γ(X, U) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (X.germToFunctionField_injective U)
  have hlocal : IsIntegrallyClosedIn Γ(X, U) X.functionField := by
    apply isIntegrallyClosedIn_iff.mpr
    refine ⟨X.germToFunctionField_injective U, ?_⟩
    intro z hz
    have hrepr (x : U) : ∃ (W : X.Opens) (_ : W ≤ U) (hx : x.val ∈ W)
        (s : Γ(X, W)), algebraMap (X.presheaf.stalk x.val) X.functionField (X.presheaf.germ W x.val hx s) = z := by
      haveI := functionField_isScalarTower X U x
      obtain ⟨t, ht⟩ := (isIntegrallyClosed_iff X.functionField).mp (hX x.val).2
        (IsIntegral.tower_top (A := X.presheaf.stalk x.val) hz)
      obtain ⟨W, hWU, hx, s, hs⟩ := X.presheaf.exists_le_germ_eq t x.property
      exact ⟨W, hWU, hx, s, by rw [hs, ht]⟩
    choose W hWU hx s hs using hrepr
    have hW (x : U) : Nonempty (W x) := ⟨⟨x.val, hx x⟩⟩
    have hgen (x : U) : genericPoint X ∈ W x :=
      ((genericPoint_spec X).mem_open_set_iff (W x).isOpen).mpr ⟨x.val, trivial, hx x⟩
    have hvalue (x : U) : X.presheaf.germ (W x) (genericPoint X) (hgen x) (s x) = z := by
      letI := hW x
      exact (X.algebraMap_germ_eq_germToFunctionField (hx x) (s x)).symm.trans (hs x)
    have hcomp : TopCat.Presheaf.IsCompatible X.presheaf W s := by
      intro x y
      have hgen' : genericPoint X ∈ W x ⊓ W y := ⟨hgen x, hgen y⟩
      apply germ_injective_of_isIntegral X (genericPoint X) hgen'
      simpa only [TopCat.Presheaf.germ_res_apply] using (hvalue x).trans (hvalue y).symm
    obtain ⟨t, ht, _⟩ := X.sheaf.existsUnique_gluing' W U (fun x ↦ homOfLE (hWU x))
      (fun x hxU ↦ Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx _⟩) s hcomp
    let x : U := Nonempty.some hne
    refine ⟨t, ?_⟩
    have htx : X.presheaf.map (homOfLE (hWU x)).op t = s x := ht x
    change X.germToFunctionField U t = z
    have h := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (hWU x))
      (genericPoint X) (hgen x) t
    rw [htx] at h
    exact h.symm.trans (hvalue x)
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn Γ(X, U) X.functionField

private theorem isIso_app_of_structureMap {X Y : Scheme.{u}} (g : X ⟶ Y)
    (hg : IsIso (structureMap g)) (U : Y.Opens) : IsIso (g.app U) := by
  letI := hg
  change IsIso (((TopCat.Sheaf.forget _ _).map (structureMap g)).app (op U))
  infer_instance

private theorem integral_of_structureMap {X Y : Scheme.{u}} [IsIntegral X]
    (g : X ⟶ Y) [Surjective g] (hg : IsIso (structureMap g)) : IsIntegral Y := by
  refine ⟨⟨g (Nonempty.some inferInstance : X)⟩, ?_⟩
  intro U hU
  obtain ⟨y, hy⟩ := hU
  obtain ⟨x, hx⟩ := g.surjective y
  letI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨x, show g x ∈ U from hx.symm ▸ hy⟩⟩
  letI := isIso_app_of_structureMap g hg U
  exact Function.Injective.isDomain _ (asIso (g.app U)).commRingCatIsoToRingEquiv.injective

private theorem isIso_restrict_of_finite_of_structureMap {X Y : Scheme.{u}}
    (g : X ⟶ Y) (hg : IsIso (structureMap g)) (U : Y.Opens) [IsFinite (g ∣_ U)] :
    IsIso (g ∣_ U) := by
  let V (j : U.toScheme.affineCover.I₀) := (U.toScheme.affineCover.f j).opensRange
  have hcover : ⨆ j, V j = ⊤ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ Opens.mem_iSup.mpr
      ⟨U.toScheme.affineCover.idx x, U.toScheme.affineCover.covers x⟩⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) V hcover).mpr ?_
  intro j
  have hVaff : IsAffineOpen (V j) := isAffineOpen_opensRange _
  letI : IsAffine (V j).toScheme := hVaff
  letI : IsAffine ((g ∣_ U) ⁻¹ᵁ V j).toScheme := isAffine_of_isAffineHom (f := g ∣_ U ∣_ V j)
  have hV (W : U.toScheme.Opens) : IsIso ((g ∣_ U).app W) := by
    rw [morphismRestrict_app, eqToHom_op]
    exact IsIso.comp_isIso' (isIso_app_of_structureMap g hg _) (Functor.map_isIso _ _)
  letI : IsIso ((g ∣_ U ∣_ V j).appTop) := by
    rw [morphismRestrict_appTop, eqToHom_op]
    exact IsIso.comp_isIso' (hV _) (Functor.map_isIso _ _)
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (arrowIsoSpecΓOfIsAffine (g ∣_ U ∣_ V j))).mpr
    (inferInstanceAs (IsIso (Spec.map (g ∣_ U ∣_ V j).appTop)))

/-- The finite Stein factor of a projective-space map with a single exceptional fibre.
The section-ring normality hypothesis is stated on the source. -/
theorem contractionOfProjectiveMap (stein : steinFactorizationType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}} [IsIntegral X]
    [PreconnectedSpace E] [Nonempty E] (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : E ⟶ X) (hn : topologicalKrullDim X = 2)
    (hE : (Set.range i)ᶜ.Nonempty)
    (hNormal : ∀ U : X.Opens, Nonempty U → IsIntegrallyClosed Γ(X, U))
    (n : ℕ) (f : Over.mk p ⟶ projectiveSpace (Spec (.of k)) n)
    (z : (projectiveSpace (Spec (.of k)) n).left)
    (hz : IsClosed ({z} : Set (projectiveSpace (Spec (.of k)) n).left))
    (hfiber : f.left ⁻¹' {z} = Set.range i)
    (hinj : Set.InjOn f.left (Set.range i)ᶜ) :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y),
      g ≫ q = p ∧ IsIntegral Y ∧ isNormal Y ∧ topologicalKrullDim Y = 2 ∧
      ClassicallyProjective q ∧ IsProper g ∧ IsIso (structureMap g) ∧
      ∃! y : Spec (.of k) ⟶ Y, IsContractionPoint i q g y := by
  classical
  let P := projectiveSpace (Spec (CommRingCat.of k)) n
  letI : IsProper P.hom := ProperProjectiveSpace.isProper _ _
  have hw : f.left ≫ P.hom = p := Over.w f
  letI : IsProper (f.left ≫ P.hom) := hw.symm ▸ inferInstance
  letI : IsProper f.left := IsProper.of_comp f.left P.hom
  letI : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  obtain ⟨T, a, _, hfin, hprop, hconn, hstruct, _⟩ := stein f.left
  let Y := T.left
  let g : X ⟶ Y := a.left
  let q : Y ⟶ Spec (.of k) := T.hom ≫ P.hom
  have hg : g ≫ T.hom = f.left := Over.w a
  have hover : g ≫ q = p := by
    change g ≫ T.hom ≫ P.hom = p
    rw [← Category.assoc, hg, hw]
  letI : IsFinite T.hom := hfin
  letI : IsProper g := hprop
  letI : GeometricallyConnected g := hconn
  letI : IsProper q := inferInstanceAs (IsProper (T.hom ≫ P.hom))
  letI : IsIntegral Y := integral_of_structureMap g hstruct
  have hclass : ClassicallyProjective q := by
    obtain ⟨_, _, _, _, _, _, _, m, j, hj⟩ :=
      FinitePullbackAmple.projectiveSpaceModel.{u} k n Y T.hom
    exact ⟨m, j.left, hj, Over.w j⟩
  let xE : E := Nonempty.some inferInstance
  let y₀ : Y := g (i xE)
  have himage : Set.range (g ∘ i) ⊆ T.hom ⁻¹' {z} := by
    rintro _ ⟨e, rfl⟩
    change T.hom (g (i e)) ∈ ({z} : Set P.left)
    rw [← Scheme.Hom.comp_apply, hg]
    change i e ∈ f.left ⁻¹' {z}
    rw [hfiber]
    exact Set.mem_range_self e
  have hsub : (Set.range (g ∘ i)).Subsingleton :=
    ((isPreconnected_range (g.continuous.comp i.continuous)).isDiscrete_iff_subsingleton).mp
      ((T.hom.isDiscrete_preimage_singleton z).mono himage)
  have hfT : T.hom ⁻¹' {z} = {y₀} := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := g.surjective y
      change T.hom (g x) ∈ ({z} : Set P.left) at hy
      rw [← Scheme.Hom.comp_apply, hg, ← Set.mem_preimage, hfiber] at hy
      obtain ⟨e, rfl⟩ := hy
      exact hsub (Set.mem_range_self e) (Set.mem_range_self xE)
    · exact Set.singleton_subset_iff.mpr (himage (Set.mem_range_self xE))
  have hclosed : IsClosed ({y₀} : Set Y) := hfT ▸ hz.preimage T.hom.continuous
  have hgfiber : g ⁻¹' {y₀} = Set.range i := by
    rw [← hfT, ← Set.preimage_comp]
    change (g ≫ T.hom) ⁻¹' {z} = _
    rw [hg, hfiber]
  let U : Y.Opens := ⟨{y₀}ᶜ, hclosed.isOpen_compl⟩
  have hpre : ((g ⁻¹ᵁ U : X.Opens) : Set X) = (Set.range i)ᶜ := by
    exact congrArg Set.compl hgfiber
  have hginj : Function.Injective (g ∣_ U) := by
    intro x x' hxx'
    apply Subtype.ext
    apply hinj (hpre ▸ x.2) (hpre ▸ x'.2)
    have h : g x.1 = g x'.1 := by
      simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hxx'
    simpa only [← hg, Scheme.Hom.comp_apply] using congrArg T.hom h
  letI : LocallyQuasiFinite (g ∣_ U) := LocallyQuasiFinite.of_injective hginj
  letI : IsFinite (g ∣_ U) := isFinite_of_isProper_of_locallyQuasiFinite (g ∣_ U)
  letI : IsIso (g ∣_ U) := isIso_restrict_of_finite_of_structureMap g hstruct U
  letI : Nonempty (g ⁻¹ᵁ U) := by
    obtain ⟨x, hx⟩ := hE
    exact ⟨⟨x, show x ∈ ((g ⁻¹ᵁ U : X.Opens) : Set X) from hpre.symm ▸ hx⟩⟩
  letI : Nonempty U := ⟨(g ∣_ U) (Nonempty.some inferInstance)⟩
  have hdim : topologicalKrullDim Y = 2 := by
    rw [← IntegralSchemeDimension.open_dimension k Y q U,
      ← (g ∣_ U).homeomorph.isHomeomorph.topologicalKrullDim_eq,
      IntegralSchemeDimension.open_dimension k X p (g ⁻¹ᵁ U), hn]
  have hNor : isNormal Y := by
    intro y
    let V := (Y.affineCover.f (Y.affineCover.idx y)).opensRange
    let v : V := ⟨y, Y.affineCover.covers y⟩
    have hV : IsAffineOpen V := isAffineOpen_opensRange _
    letI : Nonempty V := ⟨v⟩
    have hNV : Nonempty (g ⁻¹ᵁ V) := by
      obtain ⟨x, hx⟩ := g.surjective y
      exact ⟨⟨x, show g x ∈ V from hx.symm ▸ v.2⟩⟩
    letI := isIso_app_of_structureMap g hstruct V
    have : IsIntegrallyClosed Γ(Y, V) :=
      (hNormal (g ⁻¹ᵁ V) hNV).of_equiv (asIso (g.app V)).commRingCatIsoToRingEquiv.symm
    letI := Y.presheaf.algebra_section_stalk v
    haveI := hV.isLocalization_stalk v
    exact ⟨inferInstance, isIntegrallyClosed_of_isLocalization (Y.presheaf.stalk y)
      (hV.primeIdealOf v).asIdeal.primeCompl (hV.primeIdealOf v).asIdeal.primeCompl_le_nonZeroDivisors⟩
  let y := pointOfClosedPoint q y₀ hclosed
  have hy : y (closedPoint k) = y₀ := pointOfClosedPoint_apply q y₀ hclosed _
  have hyq : y ≫ q = 𝟙 _ := pointOfClosedPoint_comp q y₀ hclosed
  refine ⟨Y, q, g, hover, inferInstance, hNor, hdim, hclass, hprop, hstruct,
    y, ⟨hyq, hy.symm ▸ hclosed, hy.symm ▸ hgfiber, ?_⟩, ?_⟩
  · let V : Y.Opens := ⟨{y (closedPoint k)}ᶜ, (hy.symm ▸ hclosed).isOpen_compl⟩
    have heq : V = U := SetLike.coe_injective (congrArg (fun a : Y ↦ ({a} : Set Y)ᶜ) hy)
    change IsIso (g ∣_ V)
    rw [heq]
    infer_instance
  · intro y' hy'
    apply ext_of_apply_closedPoint_eq q hy'.over hyq
    rw [hy]
    have h : i xE ∈ g ⁻¹' {y' (closedPoint k)} := hy'.fiber.symm ▸ Set.mem_range_self xE
    exact h.symm

open Specs.SchemeFoundations.SurfaceDivisorIntersection
open DivisorSpecs (CartierDiv associatedModule IsEffectiveCartier)
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

/-- Local generators of the same effective Cartier ideal give the same Cartier divisor. -/
theorem divisor_eq_of_represents {X : Scheme.{u}} [IsIntegral X]
    (I : X.IdealSheafData) (hI hI' : IsEffectiveCartier I) {D D' : CartierDiv X}
    (hD : RepresentsEffective ⟨I, hI⟩ D) (hD' : RepresentsEffective ⟨I, hI'⟩ D') : D = D' := by
  apply Additive.toMul.injective
  apply Subtype.ext
  funext x
  obtain ⟨U, hx, a, ha, hgen⟩ := hI x.val
  letI : Nonempty U.1 := ⟨⟨x.val, hx⟩⟩
  exact (hD U a ha hgen ⟨x.val, hx⟩).trans (hD' U a ha hgen ⟨x.val, hx⟩).symm

/-- The self-intersection gives the rational-section degree of the restricted divisor line. -/
theorem restricted_selfIntersection (restrictCurve : curveRestrictionType.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}}
    [IsIntegral X] [IsNoetherian X] [IsIntegral E]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hp : ClassicallyProjective p)
    (hn : topologicalKrullDim X = 2) (A : SurfaceChow p hn)
    (i : E ⟶ X) [IsClosedImmersion i] (hE : topologicalKrullDim E = 1)
    (hI : IsEffectiveCartier i.ker) (D : CartierDiv X)
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D) :
    ∃ hN : IsNoetherian E, letI := hN
      IsCurveDegree (i ≫ p) ((Scheme.Modules.pullback i).obj (associatedModule D))
        (intersectionPairingValue A (divisorClass D) (divisorClass D)) := by
  obtain ⟨hI', D', hD', _, _, hN, _, _, hdeg⟩ := restrictCurve p hp A i hE
  cases divisor_eq_of_represents i.ker hI hI' hD hD'
  exact ⟨hN, (hdeg D).1⟩

private theorem normal_of_smooth_surface {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hn : topologicalKrullDim X = 2) : isNormal X := by
  intro x
  letI : IsRegularLocalRing (X.presheaf.stalk x) := regularStalks_of_smooth p x
  obtain ⟨d, h, r, hdim, hlocal, _, hadd⟩ :=
    IntegralSchemeDimension.stalk_dimension k X p x
  have hh : (h : WithBot ℕ∞) ≤ d := by exact_mod_cast (show h ≤ d by omega)
  obtain ⟨_, hf⟩ := regularLocal_factorial_of_dim_le_two (X.presheaf.stalk x)
    (hlocal.trans_le (hh.trans (hdim.symm.trans hn).le))
  letI := hf
  exact ⟨inferInstance, inferInstance⟩

section ProjectiveLine

open Specs.SchemeFoundations.RelativeProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem integral_affineProjectiveSpace (k : Type u) [Field k] (n : ℕ) :
    IsIntegral (affineProj (CommRingCat.of k) n).left := by
  let G := grading k n
  letI : GradedRing G := inferInstanceAs (GradedRing (grading k n))
  let x : Proj G :=
    { asHomogeneousIdeal := ⊥
      isPrime := inferInstanceAs (Ideal.IsPrime (⊥ : Ideal (MvPolynomial (Fin (n + 1)) k)))
      not_irrelevant_le := by
        intro h
        let X₀ : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X 0
        have hn : X₀ ∈ HomogeneousIdeal.irrelevant G :=
          HomogeneousIdeal.mem_irrelevant_of_mem G Nat.zero_lt_one
            (MvPolynomial.isHomogeneous_X k 0)
        exact MvPolynomial.X_ne_zero 0 (show X₀ = 0 from h hn) }
  have hcl : closure ({x} : Set (Proj G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    apply (ProjectiveSpectrum.le_iff_mem_closure G x y).mp
    exact bot_le (a := y.asHomogeneousIdeal)
  have hi : IsIrreducible (Set.univ : Set (Proj G)) := hcl ▸ isIrreducible_singleton.closure
  letI : PreirreducibleSpace (Proj G) := ⟨hi.isPreirreducible⟩
  letI : IrreducibleSpace (Proj G) := { toNonempty := ⟨x⟩ }
  letI (y : Proj G) : _root_.IsReduced ((Proj G).presheaf.stalk y) := by
    let I := y.asHomogeneousIdeal.toIdeal
    letI : I.IsPrime := y.isPrime
    let H := HomogeneousLocalization.AtPrime G I
    haveI : IsDomain (Localization.AtPrime I) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ I.primeCompl_le_nonZeroDivisors
    haveI : IsDomain H :=
      (HomogeneousLocalization.val_injective I.primeCompl).isDomain (algebraMap H (Localization.AtPrime I))
    letI : IsDomain ((Proj G).presheaf.stalk y) :=
      (Proj.stalkIso G y).commRingCatIsoToRingEquiv.injective.isDomain
        (Proj.stalkIso G y).commRingCatIsoToRingEquiv.toRingHom
    infer_instance
  letI : IsReduced (Proj G) := isReduced_of_isReduced_stalk _
  change IsIntegral (Proj G)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The relative projective line over a field is integral and of dimension one. -/
theorem projectiveLine_integral_and_dimension
    (k : Type u) [Field k] :
    let P := projectiveSpace (Spec (CommRingCat.of k)) 1
    IsIntegral P.left ∧ topologicalKrullDim P.left = 1 := by
  let A := CommRingCat.of k
  let P := projectiveSpace (Spec A) 1
  obtain ⟨e⟩ := RelativeProjectiveSpace.projectiveSpecialization A 1
  haveI : IsIntegral (affineProj A 1).left := integral_affineProjectiveSpace k 1
  letI : IsIntegral P.left := IsIntegral.of_isIso e.inv.left
  refine ⟨inferInstance, ?_⟩
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec A) 1
  obtain ⟨e₀⟩ := RelativeProjectiveSpace.standardChartDimension C 0
  obtain ⟨e₁⟩ := RelativeProjectiveSpace.affineSpecialization A (ULift.{u} (Fin 1))
  let e₂ : (C.opens 0).toScheme ≅ Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) k)) :=
    (Over.forget _).mapIso (e₀ ≪≫ e₁)
  letI : Nonempty (C.opens 0) :=
    ⟨e₂.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
  letI := ProperProjectiveSpace.isProper (Spec A) 1
  rw [← IntegralSchemeDimension.open_dimension k P.left P.hom (C.opens 0),
    e₂.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (ULift.{u} (Fin 1)) k)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  simp [Nat.card_eq_fintype_card]

/-- A curve identified with the projective line has dimension one and has a
nonempty complement in the ambient integral surface. -/
theorem rationalCurve_geometry {k : Type u} [Field k] {X E : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (i : E ⟶ X) [IsClosedImmersion i]
    (hn : topologicalKrullDim X = 2)
    (e : Over.mk (i ≫ p) ≅ projectiveSpace (Spec (.of k)) 1) :
    IsIntegral E ∧ topologicalKrullDim E = 1 ∧ (Set.range i)ᶜ.Nonempty := by
  obtain ⟨hInt, hdim⟩ := projectiveLine_integral_and_dimension k
  letI := hInt
  have hd : topologicalKrullDim E = 1 :=
    e.hom.left.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans hdim
  refine ⟨IsIntegral.of_isIso e.inv.left, hd, ?_⟩
  by_contra h
  have hsurj : Function.Surjective i := fun x ↦ by
    by_contra hx
    exact h ⟨x, hx⟩
  have hf : IsHomeomorph i :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, hsurj⟩
  exact (show (1 : WithBot ℕ∞) ≠ 2 by decide) (hd.symm.trans (hf.topologicalKrullDim_eq.trans hn))

end ProjectiveLine

section Cohomology

open CategoryTheory.Limits
open _root_.Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors

universe v w

/-- Vanishing of the first cohomology of the intermediate quotients permits a lift
through the last restriction map in a succession of short exact sequences. -/
theorem surjective_final_restriction {C : Type u} [Category.{v} C] [Abelian C]
    {R : Type w} [CommRing R] (T : CohomologicalSystem C (ModuleCat.{w} R))
    (hT : IsCohomological T) (S : ℕ → ShortComplex C)
    (hS : ∀ j, (S j).ShortExact) (hlink : ∀ j, (S j).X₂ = (S (j + 1)).X₁)
    (h₀ : IsZero ((T.value 1).obj (S 0).X₁)) (n : ℕ)
    (hvanish : ∀ j < n, IsZero ((T.value 1).obj (S j).X₃)) :
    Function.Surjective ((T.value 0).map (S n).g) := by
  have hfirst (j : ℕ) (hj : j ≤ n) : IsZero ((T.value 1).obj (S j).X₁) := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      have hz₁ := ih (Nat.le_of_succ_le hj)
      have hz₃ := hvanish j hj
      rw [← hlink]
      exact (hT.exact₂ (hS j) 1).exact.isZero_X₂ (hz₁.eq_of_src _ _) (hz₃.eq_of_tgt _ _)
  exact (ModuleCat.epi_iff_surjective _).mp <|
    (hT.exact₃ (hS n) 0).exact.epi_f ((hfirst n le_rfl).eq_of_tgt _ _)

end Cohomology

section AugmentedLinearSystem

open LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple)

/-- Multiply the coordinates of a linear system by the same section and append a
section generating along its vanishing locus. -/
noncomputable def augmentedLinearSystem {X : Scheme.{u}} {n : ℕ}
    (q : Tuple X n) (B : LineBundle X) (t : Section B.val ⊤)
    (s : Section (tensor q.line.val B.val) ⊤)
    (hs : ∀ x : X, x ∉ nonvanishing t → x ∈ nonvanishing s) : Tuple X (n + 1) := by
  let L : LineBundle X :=
    ⟨tensor q.line.val B.val, LineBundles.tensorIsLineBundle X _ _ q.line.property B.property⟩
  let a : Fin (n + 2) → Section L.val ⊤ :=
    Fin.lastCases s (fun j ↦ tensorSection _ _ ⊤ (q.sectionAt j) t)
  refine ⟨L, a, (LineBundles.generationCover X L _ _).mpr ?_⟩
  apply top_unique
  intro x _
  by_cases ht : x ∈ nonvanishing t
  · have hc := (LineBundles.generationCover X q.line _ _).mp q.generates
    have hx : x ∈ ⨆ j : ULift.{u} (Fin (n + 1)), nonvanishing (q.sectionAt j.down) := hc.symm ▸ trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    refine Opens.mem_iSup.mpr ⟨ULift.up j.down.castSucc, ?_⟩
    change x ∈ nonvanishing (a j.down.castSucc)
    simp only [a, Fin.lastCases_castSucc, LineBundles.nonvanishing_tensor q.line.property B.property]
    exact ⟨hj, ht⟩
  · refine Opens.mem_iSup.mpr ⟨ULift.up (Fin.last (n + 1)), ?_⟩
    change x ∈ nonvanishing (a (Fin.last (n + 1)))
    simpa only [a, Fin.lastCases_last] using hs x ht

end AugmentedLinearSystem


section ChartOrigin

open Specs.SchemeFoundations.RelativeProjectiveSpace
open private chartIso chartIso_over chartIso_coord inclusion_pull_coord
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

private theorem prime_eq_constantCoeff_ker {k σ : Type u} [Field k]
    (x : PrimeSpectrum (MvPolynomial σ k)) (hx : ∀ j, MvPolynomial.X j ∈ x.asIdeal) :
    x.asIdeal = RingHom.ker MvPolynomial.constantCoeff := by
  let q := Ideal.Quotient.mk x.asIdeal
  let c : k →+* (MvPolynomial σ k ⧸ x.asIdeal) := q.comp MvPolynomial.C
  have hq : q = c.comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [c]
    · intro j
      simpa using (Ideal.Quotient.eq_zero_iff_mem).2 (hx j)
  letI : x.asIdeal.IsPrime := x.isPrime
  ext f
  change f ∈ x.asIdeal ↔ MvPolynomial.constantCoeff f = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q f = 0 ↔ _
  rw [hq, RingHom.comp_apply, ← map_zero c, c.injective.eq_iff]

/-- The origin of a projective coordinate chart is the unique point in that
chart lying in none of the others. It is closed over the field. -/
theorem projectiveChartOrigin {k : Type u} [Field k] {n : ℕ}
    (C : StandardCharts (Spec (.of k)) n) (i : Fin (n + 1)) :
    ∃ z : (projectiveSpace (Spec (.of k)) n).left,
      IsClosed ({z} : Set (projectiveSpace (Spec (.of k)) n).left) ∧
      ∀ x, x = z ↔ x ∈ C.opens i ∧ ∀ l ≠ i, x ∉ C.opens l := by
  let A := CommRingCat.of k
  let P := projectiveSpace (Spec A) n
  let σ := ULift.{u} (CoordinateIndices i)
  let R := CommRingCat.of (MvPolynomial σ k)
  let e : (C.opens i).toScheme ≅ Spec R := chartIso C i ≪≫ AffineSpace.SpecIso σ A
  let j : Spec R ⟶ P.left := e.inv ≫ (C.opens i).ι
  let c : R ⟶ A := CommRingCat.ofHom MvPolynomial.constantCoeff
  let x₀ : PrimeSpectrum R := ⟨RingHom.ker c.hom, RingHom.ker_isPrime _⟩
  let y₀ : Spec A := closedPoint k
  let z := j x₀
  have hi (x : Spec R) : j x ∈ C.opens i := (e.inv x).2
  have hj : j ≫ P.hom = Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
    change ((AffineSpace.SpecIso σ A).inv ≫ (chartIso C i).inv ≫ (C.opens i).ι) ≫
      (projectiveSpace (Spec A) n).hom = _
    simp only [Category.assoc]
    rw [← chartIso_over C i, Iso.inv_hom_id_assoc, AffineSpace.SpecIso_inv_over]
  have hpre (l : Fin (n + 1)) (hl : l ≠ i) :
      j ⁻¹ᵁ C.opens l = PrimeSpectrum.basicOpen (MvPolynomial.X (ULift.up ⟨l, hl⟩ : σ)) := by
    have hjtop : ⊤ ≤ j ⁻¹ᵁ C.opens i := fun x _ ↦ hi x
    have he := Scheme.basicOpen_appLE j ⊤ (C.opens i) hjtop (C.coord i l)
    rw [RelativeProjectiveSpace.standardCharts_overlapOpen, Scheme.Hom.preimage_inf,
      top_unique hjtop, top_inf_eq, top_inf_eq] at he
    rw [inclusion_pull_coord] at he
    have hc : e.inv.appTop ((C.opens i).topIso.inv (C.coord i l)) =
        (Scheme.ΓSpecIso R).inv (MvPolynomial.X (ULift.up ⟨l, hl⟩ : σ)) := by
      rw [← chartIso_coord C i ⟨l, hl⟩]
      change ((e.inv ≫ (chartIso C i).hom).appTop _) = _
      have heq : e.inv ≫ (chartIso C i).hom = (AffineSpace.SpecIso σ A).inv := by simp [e]
      rw [heq, AffineSpace.SpecIso_inv_appTop_coord]
    rw [hc, basicOpen_eq_of_affine] at he
    exact he.symm
  have hpoint : (Spec.map c) y₀ = x₀ := by
    apply PrimeSpectrum.ext
    change Ideal.comap c.hom (maximalIdeal k) = RingHom.ker c.hom
    rw [IsLocalRing.maximalIdeal_eq_bot]
    rfl
  have hsection : (Spec.map c ≫ j) ≫ P.hom = 𝟙 (Spec A) := by
    rw [Category.assoc, hj, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    exact MvPolynomial.constantCoeff_comp_C (σ := σ) (R := k)
  letI : IsClosedImmersion (Spec.map c ≫ j) := isClosedImmersion_of_comp_eq_id P.hom _ hsection
  refine ⟨z, ?_, ?_⟩
  · have h := (Spec.map c ≫ j).isClosedEmbedding.isClosed_range
    have hr : Set.range (Spec.map c ≫ j) = {z} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rw [Subsingleton.elim y y₀]
        exact Set.mem_singleton_iff.mpr (congrArg j hpoint)
      · rintro (rfl : x = z)
        exact ⟨y₀, congrArg j hpoint⟩
    rwa [hr] at h
  · intro x
    constructor
    · rintro rfl
      refine ⟨hi x₀, fun l hl h ↦ ?_⟩
      change x₀ ∈ j ⁻¹ᵁ C.opens l at h
      rw [hpre l hl] at h
      exact h (show MvPolynomial.X (ULift.up ⟨l, hl⟩ : σ) ∈ x₀.asIdeal from
        MvPolynomial.constantCoeff_X k _)
    · rintro ⟨hx, hl⟩
      let y := e.hom ⟨x, hx⟩
      have hy : j y = x := by
        change (e.hom ≫ e.inv ≫ (C.opens i).ι) ⟨x, hx⟩ = _
        rw [Iso.hom_inv_id_assoc]
        rfl
      suffices heq : y = x₀ by rw [← hy, heq]
      apply PrimeSpectrum.ext
      apply prime_eq_constantCoeff_ker
      rintro ⟨l, hli⟩
      have h := hl l hli
      rw [← hy] at h
      change y ∉ j ⁻¹ᵁ C.opens l at h
      rw [hpre l hli] at h
      exact Classical.not_not.mp h

end ChartOrigin

section AugmentedChartGeometry

open LineBundleSpecs
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple HasChartCoordinates)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open private restrictModule_comp restrictModule_smul restrict_appLE
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private exists_chart_hom chart_hom_ext coefficient_injective inclusion_pull_coord
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private inclusion_appLE_top from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

private theorem chart_pullback_on_open
    {S : Scheme.{u}} {n : ℕ} {C : StandardCharts S n} {T : Over S}
    {q : Tuple T.left n} {f : T ⟶ projectiveSpace S n}
    (hf : HasChartCoordinates C q f) (i : Fin (n + 1))
    {U : T.left.Opens} (hU : U ≤ nonvanishing (q.sectionAt i))
    (k : Fin (n + 1)) :
    let hi : U ≤ f.left ⁻¹ᵁ C.opens i := hU.trans (hf i).choose.le
    restrictModule (V := U) le_top (q.sectionAt k) =
      f.left.appLE (C.opens i) U hi (C.coord i k) •
        restrictModule (V := U) le_top (q.sectionAt i) := by
  have h := congrArg (restrictModule (M := q.line.val) hU) ((hf i).choose_spec k)
  rw [restrictModule_comp, restrictModule_smul, restrictModule_comp, restrict_appLE] at h
  exact h

private theorem chart_pullback_comp_inclusion
    {X Y : Scheme.{u}} (U : X.Opens) (g : X ⟶ Y) (V : Y.Opens)
    (hu : U ≤ g ⁻¹ᵁ V) (r : Γ(Y, V)) :
    let h : ⊤ ≤ (U.ι ≫ g) ⁻¹ᵁ V := fun x _ ↦ hu x.2
    (U.ι ≫ g).appLE V ⊤ h r = U.topIso.inv (g.appLE V U hu r) := by
  have h := Scheme.Hom.appLE_comp_appLE U.ι g V U ⊤ hu (by simp)
  rw [inclusion_appLE_top] at h
  exact congrArg (fun a : Γ(Y, V) ⟶ Γ(U.toScheme, ⊤) ↦ a r) h.symm

private theorem augmented_section_nonvanishing
    {X : Scheme.{u}} {n : ℕ}
    (q : Tuple X n) (B : LineBundle X) (t : Section B.val ⊤)
    (s : Section (tensor q.line.val B.val) ⊤)
    (hs : ∀ x : X, x ∉ nonvanishing t → x ∈ nonvanishing s)
    (j : Fin (n + 1)) :
    nonvanishing ((augmentedLinearSystem q B t s hs).sectionAt j.castSucc) =
      nonvanishing (q.sectionAt j) ⊓ nonvanishing t := by
  change nonvanishing (Fin.lastCases s (fun j ↦ tensorSection _ _ ⊤ (q.sectionAt j) t)
    j.castSucc) = _
  rw [Fin.lastCases_castSucc]
  exact LineBundles.nonvanishing_tensor q.line.property B.property _ _

set_option backward.isDefEq.respectTransparency false in
/-- The map given by the augmented family has the vanishing set of the common
factor as its fibre over the last chart's origin. On the complement it has the
injectivity of the original map. -/
theorem augmentedLinearSystem_map
    {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ} (p : X ⟶ Spec (.of k))
    (q : Tuple X n) (B : LineBundle X) (t : Section B.val ⊤)
    (s : Section (tensor q.line.val B.val) ⊤)
    (hs : ∀ x : X, x ∉ nonvanishing t → x ∈ nonvanishing s)
    {C : StandardCharts (Spec (.of k)) n}
    (f : Over.mk p ⟶ projectiveSpace (Spec (.of k)) n)
    (hf : HasChartCoordinates C q f) (hf_inj : Function.Injective f.left) :
    ∃ (g : Over.mk p ⟶ projectiveSpace (Spec (.of k)) (n + 1))
      (z : (projectiveSpace (Spec (.of k)) (n + 1)).left),
      IsClosed ({z} : Set (projectiveSpace (Spec (.of k)) (n + 1)).left) ∧
      g.left ⁻¹' {z} = ((nonvanishing t : X.Opens) : Set X)ᶜ ∧
      Set.InjOn g.left (nonvanishing t : Set X) := by
  let S := Spec (CommRingCat.of k)
  let a := augmentedLinearSystem q B t s hs
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts S (n + 1)
  obtain ⟨g, hg, _⟩ := RepresentableProjectivePoints.chartMap D (Over.mk p) a
  let l := Fin.last (n + 1)
  obtain ⟨z, hz, hzmem⟩ := projectiveChartOrigin D l
  have hcover := (LineBundles.generationCover X q.line _ _).mp q.generates
  have ho (j : Fin (n + 1)) :
      g.left ⁻¹ᵁ D.opens j.castSucc = nonvanishing (q.sectionAt j) ⊓ nonvanishing t :=
    ((hg j.castSucc).choose).symm.trans (augmented_section_nonvanishing q B t s hs j)
  have hlast : g.left ⁻¹ᵁ D.opens l = nonvanishing s := by
    rw [← (hg l).choose]
    change nonvanishing (Fin.lastCases s (fun j ↦ tensorSection _ _ ⊤ (q.sectionAt j) t)
      (Fin.last (n + 1))) = _
    rw [Fin.lastCases_last]
  refine ⟨g, z, hz, ?_, ?_⟩
  · ext x
    change g.left x = z ↔ x ∉ nonvanishing t
    rw [hzmem]
    constructor
    · rintro ⟨_, hx⟩ hxt
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.symm ▸ (show x ∈ (⊤ : X.Opens) by trivial))
      have h : x ∈ g.left ⁻¹ᵁ D.opens j.down.castSucc := by rw [ho]; exact ⟨hj, hxt⟩
      exact hx j.down.castSucc (Fin.castSucc_ne_last _) h
    · intro hxt
      refine ⟨show x ∈ g.left ⁻¹ᵁ D.opens l by rw [hlast]; exact hs x hxt, ?_⟩
      intro j
      refine Fin.lastCases (motive := fun j ↦ j ≠ l → g.left x ∉ D.opens j)
        (fun hj ↦ (hj rfl).elim) (fun j _ h ↦ ?_) j
      change x ∈ g.left ⁻¹ᵁ D.opens j.castSucc at h
      rw [ho] at h
      exact hxt h.2
  · intro x hxt x' hx't heq
    obtain ⟨j₀, hj₀⟩ := Opens.mem_iSup.mp (hcover.symm ▸ (show x ∈ (⊤ : X.Opens) by trivial))
    let j := j₀.down
    let U := nonvanishing (a.sectionAt j.castSucc)
    have hu : U = nonvanishing (q.sectionAt j) ⊓ nonvanishing t :=
      augmented_section_nonvanishing q B t s hs j
    have hUg : U = g.left ⁻¹ᵁ D.opens j.castSucc := (hg j.castSucc).choose
    have hxU : x ∈ U := hu.symm ▸ ⟨hj₀, hxt⟩
    have hx'U : x' ∈ U := by
      rw [hUg]
      change g.left x' ∈ D.opens j.castSucc
      have hxg : x ∈ g.left ⁻¹ᵁ D.opens j.castSucc := hUg ▸ hxU
      exact heq ▸ hxg
    have hUf : U ≤ f.left ⁻¹ᵁ C.opens j := hu.le.trans (inf_le_left.trans (hf j).choose.le)
    let fU := U.ι ≫ f.left
    let gU := g.left.resLE (D.opens j.castSucc) U hUg.le
    let V := D.opens j.castSucc
    let r (l' : Fin (n + 1)) : Γ(V.toScheme, ⊤) := V.topIso.inv (D.coord j.castSucc l'.castSucc)
    have hr : r j = 1 := by simp [r, D.self]
    obtain ⟨m, hm, hm_base, hm_coord⟩ := exists_chart_hom C j
      (V.ι ≫ (projectiveSpace S (n + 1)).hom) r hr
    have himage : ⊤ ≤ fU ⁻¹ᵁ C.opens j := fun y _ ↦ hUf y.2
    have hcomp : ⊤ ≤ (gU ≫ m) ⁻¹ᵁ C.opens j := fun y _ ↦ hm (show gU y ∈ ⊤ from trivial)
    have hcomm : fU = gU ≫ m := by
      refine chart_hom_ext C j himage hcomp ?_ (fun k ↦ ?_)
      · change (U.ι ≫ f.left) ≫ (projectiveSpace S n).hom =
          (gU ≫ m) ≫ (projectiveSpace S n).hom
        rw [Category.assoc, Category.assoc, Over.w f, hm_base]
        change U.ι ≫ p = gU ≫ (D.opens j.castSucc).ι ≫ (projectiveSpace S (n + 1)).hom
        dsimp only [gU]
        rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w g]
        rfl
      · change (U.ι ≫ f.left).appLE (C.opens j) ⊤ _ (C.coord j k) = _
        rw [chart_pullback_comp_inclusion U f.left (C.opens j) hUf]
        have hright := congrArg (fun φ : Γ((projectiveSpace S n).left, C.opens j) ⟶
            Γ(U.toScheme, ⊤) ↦ φ (C.coord j k))
          (Scheme.Hom.appLE_comp_appLE gU m (C.opens j) ⊤ ⊤ hm (by simp))
        have htop : gU.appLE ⊤ ⊤ (by simp) = gU.appTop :=
          Scheme.Hom.appLE_eq_app (U := ⊤) gU
        rw [CommRingCat.comp_apply, htop, hm_coord] at hright
        rw [← hright]
        have hgu : gU.appTop (r k) =
            U.topIso.inv (g.left.appLE V U hUg.le (D.coord j.castSucc k.castSucc)) := by
          dsimp only [gU, Scheme.Hom.appTop, r, V]
          rw [Scheme.Hom.resLE_app_top, CommRingCat.comp_apply, CommRingCat.hom_inv_apply]
          rfl
        rw [hgu]
        apply congrArg (fun c : Γ(X, U) ↦ U.topIso.inv c)
        apply coefficient_injective a j.castSucc le_rfl
        have eqn := chart_pullback_on_open hf j (hu.le.trans inf_le_left) k
        have eqn' := chart_pullback_on_open hg j.castSucc (le_refl U) k.castSucc
        refine Eq.trans ?_ eqn'
        change f.left.appLE (C.opens j) U hUf (C.coord j k) •
          restrictModule (V := U) le_top
            (Fin.lastCases s (fun j ↦ tensorSection _ _ ⊤ (q.sectionAt j) t) j.castSucc) =
          restrictModule (V := U) le_top
            (Fin.lastCases s (fun j ↦ tensorSection _ _ ⊤ (q.sectionAt j) t) k.castSucc)
        simp only [Fin.lastCases_castSucc]
        let h : U ⟶ (⊤ : X.Opens) := homOfLE le_top
        let c := f.left.appLE (C.opens j) U hUf (C.coord j k)
        change c • restrictSection h (tensorSection _ _ ⊤ (q.sectionAt j) t) =
          restrictSection h (tensorSection _ _ ⊤ (q.sectionAt k) t)
        have hres (v : Fin (n + 1)) :=
          LineBundles.restrictSection_tensorSection (M := q.line.val) (N := B.val)
            h (q.sectionAt v) t
        have hk : restrictSection h (q.sectionAt k) = c • restrictSection h (q.sectionAt j) := eqn
        have hten := tensorSection_smul (M := q.line.val) (N := B.val) U c 1
          (restrictSection h (q.sectionAt j)) (restrictSection h t)
        rw [one_smul, mul_one] at hten
        exact (congrArg (fun z : Section (tensor q.line.val B.val) U ↦ c • z) (hres j)).trans
          (hten.symm.trans ((congrArg
            (fun z ↦ tensorSection q.line.val B.val U z (restrictSection h t)) hk.symm).trans
              (hres k).symm))
    have hsame : gU ⟨x, hxU⟩ = gU ⟨x', hx'U⟩ := by
      apply Subtype.ext
      simpa only [gU, Scheme.Hom.coe_resLE_apply] using heq
    apply hf_inj
    change fU ⟨x, hxU⟩ = fU ⟨x', hx'U⟩
    rw [hcomm]
    exact congrArg m hsame

end AugmentedChartGeometry

section RestrictionNonvanishing

open LineBundleSpecs
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open private isIso_sectionMap_iff nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private frame_le_nonvanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private pullSection_nonvanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple

set_option backward.isDefEq.respectTransparency false in
/-- A surjective restriction map to a trivial line on the closed curve lifts a
section generating the original line along the curve. -/
theorem lift_frame_of_surjective {X E : Scheme.{u}} (i : E ⟶ X)
    {M : X.Modules} (hM : IsLineBundle M)
    (e : (Scheme.Modules.pullback i).obj M ≅ unit E)
    (hs : Function.Surjective (pullSection i (M := M) (V := ⊤))) :
    ∃ s : Section M ⊤, Set.range i ⊆ (nonvanishing s : Set X) := by
  let P := (Scheme.Modules.pullback i).obj M
  let U : E.Opens := i ⁻¹ᵁ ⊤
  let t : Section P U := e.inv.app U (1 : Γ(E, U))
  obtain ⟨s, hst⟩ := hs t
  refine ⟨s, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hN := LineBundles.pullbackIsLineBundle i M hM
  have hunit : nonvanishing (M := unit E) (1 : Γ(E, U)) = U := by
    apply le_antisymm (LineBundles.nonvanishingLe E _ U _)
    apply frame_le_nonvanishing le_rfl
    rw [show restrictModule (le_refl U) (M := unit E) (1 : Γ(E, U)) =
      (1 : Γ(E, U)) from LineBundles.restrictSection_self (M := unit E) _]
    apply (isIso_sectionMap_iff _).mpr
    intro W hW
    change Function.Bijective (fun r : Γ(E, W) ↦ r * E.presheaf.map (homOfLE hW).op 1)
    simp only [map_one, mul_one]
    exact Function.bijective_id
  change x ∈ i ⁻¹ᵁ nonvanishing s
  rw [← pullSection_nonvanishing i hM s, hst]
  change x ∈ nonvanishing (e.symm.hom.app U (1 : Γ(E, U)))
  have h := nonvanishing_iso (LineBundles.unitIsLineBundle E) hN e.symm
    (show Section (unit E) U from (1 : Γ(E, U)))
  have hv : nonvanishing (e.symm.hom.app U (1 : Γ(E, U))) = U := h.trans hunit
  rw [hv]
  trivial

end RestrictionNonvanishing


section RestrictionLift

open CategoryTheory.Limits
open _root_.Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open Specs.SchemeFoundations.DerivedSchemeSections
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open LineBundleSpecs

/-- The cohomology induction yields surjectivity on ordinary global sections
of the last short exact sequence. -/
theorem surjective_last_globalSections {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (S : ℕ → ShortComplex X.Modules)
    (hS : ∀ j, (S j).ShortExact) (hlink : ∀ j, (S j).X₂ = (S (j + 1)).X₁)
    (h₀ : IsZero ((baseCohomologyValue p ⊤ 1).obj (S 0).X₁)) (n : ℕ)
    (hvanish : ∀ j < n, IsZero ((baseCohomologyValue p ⊤ 1).obj (S j).X₃)) :
    Function.Surjective ((S n).g.app ⊤) := by
  obtain ⟨e, he⟩ := DerivedSchemeSections.cohomologyLongExact.2.2 p ⊤
  have h := surjective_final_restriction _ he S hS hlink h₀ n hvanish
  change Function.Surjective ((baseCohomologyValue p ⊤ 0).map (S n).g) at h
  let d : baseCohomologyValue p ⊤ 0 ≅ sections ⊤ ⋙ baseScalars p ⊤ :=
    Functor.isoWhiskerRight (sections (⊤ : X.Opens)).rightDerivedZeroIsoSelf (baseScalars p ⊤)
  intro t
  obtain ⟨s, hs⟩ := h (d.inv.app (S n).X₃ t)
  refine ⟨d.hom.app (S n).X₂ s, ?_⟩
  have hh := congrArg (fun a => a s) (d.hom.naturality (S n).g)
  change d.hom.app (S n).X₃ ((baseCohomologyValue p ⊤ 0).map (S n).g s) =
      (S n).g.app ⊤ (d.hom.app (S n).X₂ s) at hh
  rw [← hh, hs]
  exact ConcreteCategory.congr_hom (d.app (S n).X₃).inv_hom_id t

end RestrictionLift


section HighEmbedding

open CategoryTheory.Limits
open LineBundleSpecs
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProjectiveTwistSheaves (modelTwist model_eq twist embeddedTwist)
open Specs.SchemeFoundations.SerreVanishingFiniteness (VanishingAndGenerationStatement)
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open private pullbackPowerIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple

private noncomputable def tensorPowerCongr {X : Scheme.{u}} {L M : X.Modules} (e : L ≅ M) :
    ∀ m : ℕ, tensorPower L m ≅ tensorPower M m
  | 0 => Iso.refl _
  | m + 1 => LineBundles.tensorIso (tensorPowerCongr e m) e

private noncomputable def pullback_cast_module {S X : Scheme.{u}} {T T' : Over S}
    (h : T = T') (j : X ⟶ T.left) (M : T.left.Modules) :
    (Scheme.Modules.pullback (j ≫ (eqToHom h).left)).obj
      (cast (congrArg (fun V : Over S ↦ V.left.Modules) h) M) ≅
        (Scheme.Modules.pullback j).obj M := by
  subst T'
  simpa using (Iso.refl ((Scheme.Modules.pullback j).obj M))

set_option backward.isDefEq.respectTransparency false in
/-- A high power of the pullback of the universal projective line gives a closed
immersion and has zero first cohomology. -/
theorem exists_acyclic_projective_tuple (serre : VanishingAndGenerationStatement.{u})
    {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (hp : ClassicallyProjective p) (hunit : IsCoherent (unit X)) :
    ∃ (n : ℕ) (C : StandardCharts (Spec (.of k)) n) (q : Tuple X n)
      (f : Over.mk p ⟶ projectiveSpace (Spec (.of k)) n),
      IsClosedImmersion f.left ∧ HasChartCoordinates C q f ∧
        IsZero ((baseCohomologyValue p ⊤ 1).obj q.line.val) := by
  classical
  let A := CommRingCat.of k
  let S := Spec A
  obtain ⟨n, j, hj, hjp⟩ := hp
  letI : IsClosedImmersion j := hj
  let P := projectiveSpace S n
  letI : IsProper P.hom := ProperProjectiveSpace.isProper S n
  letI : IsProper p := hjp ▸ inferInstanceAs (IsProper (j ≫ P.hom))
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨C, Q, K, hQ, hK, _, ⟨_, hamp⟩, _⟩ := FinitePullbackAmple.projectiveSpaceModel k n X j
  obtain ⟨_, _, _, e, _, a, _⟩ := hQ
  let T := Specs.SchemeFoundations.ProjectiveTwistSheaves.Model C.pieces
  let h : T = P := (model_eq A n C.pieces).symm
  let jT : X ⟶ T.left := j ≫ e.inv.left
  let j' : X ⟶ P.left := jT ≫ (eqToHom h).left
  letI : IsClosedImmersion jT := inferInstanceAs (IsClosedImmersion (j ≫ e.inv.left))
  haveI : IsIso (eqToHom h).left := inferInstanceAs (IsIso ((Over.forget S).map (eqToHom h)))
  letI : IsClosedImmersion j' := inferInstanceAs (IsClosedImmersion (jT ≫ (eqToHom h).left))
  have hover : j' ≫ P.hom = p := by
    change (j ≫ e.inv.left) ≫ (eqToHom h).left ≫ P.hom = _
    rw [Over.w (eqToHom h), Category.assoc]
    have he : e.inv.left ≫ T.hom = P.hom := Over.w e.inv
    rw [he]
    exact hjp
  obtain ⟨d₀, hvan⟩ := serre A n j' (unit X) hunit
  obtain ⟨m₀, hm₀, himm⟩ := AmpleProjectiveImmersion.eventualProjectiveImmersion A X p K hamp
  let m := max m₀ d₀.toNat
  have hm : d₀ ≤ (m : ℤ) := by
    have h : d₀.toNat ≤ m := le_max_right _ _
    omega
  obtain ⟨d, D, _, q, f, hfq, _, _, hf, _, hclosed⟩ := himm m (le_max_left _ _)
  refine ⟨d, D, q, f, hclosed inferInstance, hf, ?_⟩
  have hz := (hvan m hm).2 1 Nat.one_pos
  have htwist : twist A n m =
      cast (congrArg (fun V : Over S ↦ V.left.Modules) h) (modelTwist C.pieces m) := by
    unfold twist
    rw [dite_eq_left C.pieces]
  let L := LineBundles.pullbackLineBundle e.hom.left Q.line
  have hL : (Scheme.Modules.pullback jT).obj L.val ≅ K.val := by
    refine ((Scheme.Modules.pullbackComp jT e.hom.left).app Q.line.val) ≪≫ ?_
    have he : jT ≫ e.hom.left = j := by
      dsimp only [jT]
      rw [Category.assoc]
      have he' : e.inv.left ≫ e.hom.left = 𝟙 P.left :=
        congrArg (fun b : P ⟶ P ↦ b.left) e.inv_hom_id
      rw [he', Category.comp_id]
    rw [he, hK]
  let b : (Scheme.Modules.pullback j').obj (twist A n m) ≅
      (Scheme.Modules.pullback jT).obj (modelTwist C.pieces m) :=
    eqToIso (congrArg ((Scheme.Modules.pullback j').obj) htwist) ≪≫
      pullback_cast_module h jT _
  let e' : embeddedTwist j' (unit X) m ≅ q.line.val :=
    LineBundles.tensorUnitLeft _ ≪≫ b ≪≫
      (Scheme.Modules.pullback jT).mapIso (tensorPowerCongr a.symm m) ≪≫
      pullbackPowerIso jT L m ≪≫ tensorPowerCongr hL m ≪≫ eqToIso hfq.symm
  exact (hover ▸ hz).of_iso ((baseCohomologyValue p ⊤ 1).mapIso e').symm

end HighEmbedding


section RestrictionSequences

open CategoryTheory.Limits
open LineBundleSpecs
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.CartierDivisorRestrictionSequences (twist)
open DivisorSpecs (FractionalSection fractionalValue)

private theorem lift_last_restriction
    {k : Type u} [Field k] {X E : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) (i : E ⟶ X) [IsClosedImmersion i]
    (hI : IsEffectiveCartier i.ker) (D : CartierDiv X)
    (hD : RepresentsEffective ⟨i.ker, hI⟩ D)
    (s : FractionalSection D ⊤) (hs : ∀ x, fractionalValue s x = 1)
    (L : LineBundle X) (h₀ : IsZero ((baseCohomologyValue p ⊤ 1).obj L.val))
    (n : ℕ)
    (hvan : ∀ j < n, IsZero ((baseCohomologyValue (i ≫ p) ⊤ 1).obj
      ((Scheme.Modules.pullback i).obj (twist L.val D (j + 1))))) :
    Function.Surjective (pullSection i (M := twist L.val D (n + 1)) (V := ⊤)) := by
  classical
  let T := twist L.val D
  let g (j : ℕ) : T (j + 1) ⟶
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj (T (j + 1))) :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (T (j + 1))
  have hseq (j : ℕ) : ∃ (f : T j ⟶ T (j + 1)) (w : f ≫ g j = 0),
      (ShortComplex.mk f (g j) w).ShortExact ∧
        (∀ t : Section (T (j + 1)) ⊤, (g j).app ⊤ t = pullSection i t) := by
    obtain ⟨f, w, _, he, hg⟩ :=
      CartierDivisorRestrictionSequences.restrictionSequence i hI D hD s hs L.val L.property j
    exact ⟨f, w, he, hg⟩
  choose f w he hg using hseq
  let S (j : ℕ) := ShortComplex.mk (f j) (g j) (w j)
  obtain ⟨e⟩ := CartierDivisorRestrictionSequences.twist_zero L.val D
  have hzero : IsZero ((baseCohomologyValue p ⊤ 1).obj (S 0).X₁) :=
    h₀.of_iso ((baseCohomologyValue p ⊤ 1).mapIso e)
  have hvan' (j : ℕ) (hj : j < n) : IsZero ((baseCohomologyValue p ⊤ 1).obj (S j).X₃) :=
    CartierDivisorRestrictionSequences.pushedRestriction_H1 p i _ (hvan j hj)
  have h := surjective_last_globalSections p S he (fun _ ↦ rfl) hzero n hvan'
  intro t
  obtain ⟨a, ha⟩ := h t
  exact ⟨a, (hg n a).symm.trans ha⟩

end RestrictionSequences

section PicardDegree

open Specs.SchemeFoundations.SurfaceDivisorIntersection (IsCurveDegree)
open Specs.SchemeFoundations.CartierDivisorRestrictionSequences (twist)
open Specs.SchemeFoundations.ChowFirstChernAction (RationalSection IsSectionDivisor IsDivisorCycle)
open ChowCycleSpecs (degree cutCycle)
open DivisorSpecs (CartierDiv WeilDiv associatedModule)
open LineBundleSpecs

private theorem degree_of_curveDegree {k : Type u} [Field k] {E : Scheme.{u}}
    [IsIntegral E] [IsNoetherian E] [CommGroup (Pic E)]
    (p : E ⟶ Spec (.of k)) (d : Additive (Pic E) →+ ℤ)
    (hdegree : ∀ (L : LineBundle E) (s : RationalSection L.val)
      (D : CartierDiv E) (W : WeilDiv E), IsSectionDivisor s D → IsDivisorCycle D W →
      d (Additive.ofMul (picClass L)) = degree p (cutCycle 0 W.val))
    (L : LineBundle E) {n : ℤ} (hL : IsCurveDegree p L.val n) :
    d (Additive.ofMul (picClass L)) = n := by
  obtain ⟨_, ⟨s, D, W, hD, hW⟩, h⟩ := hL
  exact (hdegree L s D W hD hW).trans (h s D W hD hW).symm

private theorem degree_eq_of_iso {E : Scheme.{u}} [CommGroup (Pic E)]
    (d : Additive (Pic E) →+ ℤ) (L M : LineBundle E) (e : L.val ≅ M.val) :
    d (Additive.ofMul (picClass L)) = d (Additive.ofMul (picClass M)) := by
  have h : picClass L = picClass M := Quotient.sound ⟨e⟩
  rw [h]

private theorem degree_pullback_twist {X E : Scheme.{u}} [IsIntegral X] [CommGroup (Pic E)]
    (i : E ⟶ X) (L : LineBundle X) (D : CartierDiv X) (d : Additive (Pic E) →+ ℤ)
    (hunit : ∀ h : IsLineBundle (unit E), (1 : Pic E) = picClass ⟨unit E, h⟩)
    (hmul : ∀ (L M : LineBundle E) (h : IsLineBundle (tensor L.val M.val)),
      picClass L * picClass M = picClass ⟨tensor L.val M.val, h⟩)
    (j : ℕ) (hj : IsLineBundle (twist L.val D j)) :
    d (Additive.ofMul (picClass (LineBundles.pullbackLineBundle i ⟨twist L.val D j, hj⟩))) =
      d (Additive.ofMul (picClass (LineBundles.pullbackLineBundle i L))) +
        (j : ℤ) * d (Additive.ofMul (picClass (LineBundles.pullbackLineBundle i
          ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩))) := by
  let B : LineBundle X := ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩
  let P (n : ℕ) : LineBundle X := ⟨tensorPower B.val n,
    LineBundles.powerIsLineBundle X B.val B.property (Int.ofNat n)⟩
  let deg (K : LineBundle E) := d (Additive.ofMul (picClass K))
  let pull := LineBundles.pullbackLineBundle i
  have hadd (K N : LineBundle X) (hh : IsLineBundle (tensor K.val N.val)) :
      deg (pull ⟨tensor K.val N.val, hh⟩) = deg (pull K) + deg (pull N) := by
    let T : LineBundle E := ⟨tensor (pull K).val (pull N).val,
      LineBundles.tensorIsLineBundle E _ _ (pull K).property (pull N).property⟩
    have he := degree_eq_of_iso d (pull ⟨tensor K.val N.val, hh⟩) T
      (@asIso _ _ _ _ (LineBundles.pullbackTensorHom i K.val N.val)
        (LineBundles.isIso_pullbackTensorHom i K.property N.property))
    calc
      deg (pull ⟨tensor K.val N.val, hh⟩) = deg T := he
      _ = d (Additive.ofMul (picClass (pull K) * picClass (pull N))) :=
        congrArg (fun a : Pic E ↦ d (Additive.ofMul a)) (hmul (pull K) (pull N) T.property).symm
      _ = deg (pull K) + deg (pull N) :=
        d.map_add (Additive.ofMul (picClass (pull K))) (Additive.ofMul (picClass (pull N)))
  have hpower (n : ℕ) : deg (pull (P n)) = (n : ℤ) * deg (pull B) := by
    induction n with
    | zero =>
      let U : LineBundle E := ⟨unit E, LineBundles.unitIsLineBundle E⟩
      have he : deg (pull (P 0)) = deg U :=
        degree_eq_of_iso d (pull (P 0)) U (LineBundles.pullbackUnitIso i)
      rw [he]
      change d (Additive.ofMul (picClass U)) = (0 : ℤ) * _
      rw [← hunit U.property, zero_mul]
      exact d.map_zero
    | succ n ih =>
      change deg (pull ⟨tensor (P n).val B.val, (P (n + 1)).property⟩) = _
      rw [hadd (P n) B (P (n + 1)).property, ih, Nat.cast_succ, add_mul, one_mul]
  change deg (pull ⟨tensor L.val (P j).val, hj⟩) =
    deg (pull L) + (j : ℤ) * deg (pull B)
  rw [hadd L (P j) hj, hpower j]


end PicardDegree

section PullbackTuple

open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace StandardCharts)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple HasChartCoordinates)
open private pullTuple chartCoordinates_pullback from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restrict_projective_tuple
    {S X E : Scheme.{u}} {n : ℕ} (p : X ⟶ S)
    (i : E ⟶ X) [IsClosedImmersion i]
    (C : StandardCharts S n) (q : Tuple X n)
    (f : Over.mk p ⟶ projectiveSpace S n)
    (hf : IsClosedImmersion f.left) (hq : HasChartCoordinates C q f) :
    ∃ (r : Tuple E n) (e : Over.mk (i ≫ p) ⟶ projectiveSpace S n),
      r.line = SchemeFoundations.LineBundles.pullbackLineBundle i q.line ∧
        IsClosedImmersion e.left ∧ HasChartCoordinates C r e := by
  let g : Over.mk (i ≫ p) ⟶ Over.mk p := Over.homMk i rfl
  let r : Tuple E n := pullTuple i q
  have hc : HasChartCoordinates C r (g ≫ f) :=
    chartCoordinates_pullback (C := C) (T := Over.mk p) (T' := Over.mk (i ≫ p)) q f hq g
  refine ⟨r, g ≫ f, rfl, ?_, hc⟩
  change IsClosedImmersion (i ≫ f.left)
  letI := hf
  infer_instance

end PullbackTuple

section Contraction

open CategoryTheory.Limits
open LineBundleSpecs
open DivisorSpecs (toAssociatedModule)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.SchemeFoundations.CartierDivisorRestrictionSequences
  (sectionPower twist)

set_option backward.isDefEq.respectTransparency false in
/-- The high very ample linear system twisted by the exceptional divisor contracts
the curve to a unique rational point on a projective normal surface. -/
theorem contraction : contractionType.{u} := by
  classical
  intro k _ _ X E _ p _ hp hn i _ hrat hself
  obtain ⟨e⟩ := hrat
  obtain ⟨hInt, hdim, hE⟩ := rationalCurve_geometry p i hn e
  letI := hInt
  obtain ⟨hX, hself⟩ := hself
  letI := hX
  obtain ⟨A, hI, D, hD, hint⟩ := hself
  obtain ⟨hN, hdegree⟩ := restricted_selfIntersection
    SurfaceDivisorIntersection.curveRestriction p hp hn A i hdim hI D hD
  letI := hN
  rw [hint] at hdegree
  obtain ⟨G, hunit, hmul, d, hcycle, htrivial, hacyclic, hpositive⟩ :=
    ProjectiveLineDegreeAndTwists.projectiveLineDegree (i ≫ p) hdim ⟨e⟩
  letI := G
  let B : LineBundle X := ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩
  have hB : d (Additive.ofMul (picClass (LineBundles.pullbackLineBundle i B))) = -1 :=
    degree_of_curveDegree (i ≫ p) d hcycle _ hdegree
  obtain ⟨n, C, q, f, hf, hcoords, h₀⟩ :=
    exists_acyclic_projective_tuple SerreVanishingFiniteness.eventuallyGeneratedAndAcyclic p hp
      (CoherentModules.coherent_structure_sheaf X)
  letI := hf
  obtain ⟨r, fE, hr, hfE, hcoordsE⟩ := restrict_projective_tuple p i C q f hf hcoords
  let b := d (Additive.ofMul (picClass (LineBundles.pullbackLineBundle i q.line)))
  have hb : 0 < b := by
    simpa only [hr] using hpositive n C r fE hfE hcoordsE
  let m := b.toNat - 1
  have hm : (↑(m + 1) : ℤ) = b := by
    have hbn : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
    dsimp only [m]
    omega
  let T (j : ℕ) : LineBundle X :=
    ⟨twist q.line.val D j, CartierDivisorRestrictionSequences.twist_line q.line.val D q.line.property j⟩
  have hdeg (j : ℕ) :
      d (Additive.ofMul (picClass (LineBundles.pullbackLineBundle i (T j)))) = b - j := by
    calc
      _ = b + (j : ℤ) * d (Additive.ofMul (picClass (LineBundles.pullbackLineBundle i B))) :=
        degree_pullback_twist i q.line D d hunit hmul j (T j).property
      _ = b - j := by rw [hB]; omega
  have hvan (j : ℕ) (hj : j < m) : IsZero ((baseCohomologyValue (i ≫ p) ⊤ 1).obj
      ((Scheme.Modules.pullback i).obj (twist q.line.val D (j + 1)))) := by
    apply hacyclic (LineBundles.pullbackLineBundle i (T (j + 1)))
    rw [hdeg]
    omega
  obtain ⟨triv⟩ := htrivial (LineBundles.pullbackLineBundle i (T (m + 1))) (by rw [hdeg, hm, sub_self])
  obtain ⟨σ, hσ, hnonvan⟩ := CartierDivisorRestrictionSequences.effectiveDivisorSection i hI D hD
  have hsurj := lift_last_restriction p i hI D hD σ hσ q.line h₀ m hvan
  obtain ⟨s, hs⟩ := lift_frame_of_surjective i (T (m + 1)).property triv hsurj
  let t : Section B.val ⊤ := (toAssociatedModule D).app (op (⊤ : X.Opens)) σ
  let P : LineBundle X := ⟨tensorPower B.val (m + 1),
    LineBundles.powerIsLineBundle X B.val B.property (Int.ofNat (m + 1))⟩
  have ht : (nonvanishing (sectionPower t (m + 1)) : Set X) = (Set.range i)ᶜ := by
    rw [CartierDivisorRestrictionSequences.sectionPower_nonvanishing
      B.property t (m + 1) (Nat.succ_pos m)]
    exact hnonvan
  have hgen (x : X) (hx : x ∉ nonvanishing (sectionPower t (m + 1))) :
      x ∈ nonvanishing s := by
    apply hs
    by_contra h
    apply hx
    change x ∈ (nonvanishing (sectionPower t (m + 1)) : Set X)
    rw [ht]
    exact h
  obtain ⟨g, z, hz, hfiber, hinj⟩ :=
    augmentedLinearSystem_map p q P (sectionPower t (m + 1)) s hgen f hcoords
      f.left.isClosedEmbedding.injective
  simp only [ht, compl_compl] at hfiber
  rw [ht] at hinj
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  have hNormal (U : X.Opens) (hU : Nonempty U) : IsIntegrallyClosed Γ(X, U) := by
    letI := hU
    exact isIntegrallyClosed_on_open (normal_of_smooth_surface p hn) U
  exact contractionOfProjectiveMap SteinFactorization.steinFactorization p i hn hE hNormal
    (n + 1) g z hz hfiber hinj

end Contraction

/-- The isomorphism off the contraction point is a partial isomorphism over the
base induced by the actual contraction morphism. -/
theorem contractionPoint_birational {k : Type u} [Field k] {X E Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y]
    (i : E ⟶ X) (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y)
    (y : Spec (.of k) ⟶ Y) (hy : IsContractionPoint i q g y)
    (hdim : topologicalKrullDim Y = 2) :
    ∃ e : X.PartialIso Y, e.iso.hom ≫ e.target.ι = e.source.ι ≫ g ∧
      e.IsOver (g ≫ q) q := by
  let U : Y.Opens := ⟨({y (closedPoint k)} : Set Y)ᶜ, hy.closed.isOpen_compl⟩
  letI : IsIso (g ∣_ U) := hy.off
  have hU : (U : Set Y).Nonempty := by
    by_contra h
    have hh (a : Y) : a = y (closedPoint k) := by
      by_contra hne
      exact h ⟨a, by simpa [U] using hne⟩
    letI : Subsingleton Y := ⟨fun a b ↦ (hh a).trans (hh b).symm⟩
    have hl := topologicalKrullDim_zero_of_discreteTopology Y
    rw [hdim] at hl
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 0) hl
  obtain ⟨z, hz⟩ := hU
  let x := (asIso (g ∣_ U)).inv ⟨z, hz⟩
  have hV : ((g ⁻¹ᵁ U : X.Opens) : Set X).Nonempty := ⟨x.1, x.2⟩
  refine ⟨⟨g ⁻¹ᵁ U, (g ⁻¹ᵁ U).isOpen.dense hV, U, U.isOpen.dense ⟨z, hz⟩,
    asIso (g ∣_ U)⟩, ?_, ?_⟩
  · exact morphismRestrict_ι g U
  · change (g ∣_ U) ≫ U.ι ≫ q = (g ⁻¹ᵁ U).ι ≫ g ≫ q
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]

end SchemeFoundations.ContractingLinearSystem
