import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPerfectCohomologyModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PerfectFlatComplex
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechDerivedUnit
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCechTensorNaturality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.AffineCoverCohomology
open scoped TensorProduct ChangeOfRings

universe u

namespace SchemeFoundations.ProperPerfectCohomologyModel

attribute [local instance] HasDerivedCategory.standard

set_option linter.style.haveILetI false

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}

open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

theorem exists_finite_affine_cover (p : X ⟶ Spec A) [IsProper p] :
    ∃ (k : ℕ) (U : ULift.{u} (Fin k) → X.Opens),
      (⨆ i, U i) = ⊤ ∧ ∀ i, IsAffineOpen (U i) := by
  classical
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let V := X.affineCover.finiteSubcover
  let e : ULift.{u} (Fin (Fintype.card V.I₀)) ≃ V.I₀ :=
    Equiv.ulift.trans (Fintype.equivFin V.I₀).symm
  refine ⟨Fintype.card V.I₀, fun i => (V.f (e i)).opensRange, ?_, fun i => ?_⟩
  · exact (e.surjective.iSup_comp (fun i => (V.f i).opensRange)).trans V.iSup_opensRange
  · letI : IsAffine (V.X (e i)) := inferInstance
    exact isAffineOpen_opensRange _

/-- On an affine base extension, the projection to the original scheme is affine. -/
theorem affine_projection {p : X ⟶ Spec A} {φ : A ⟶ B} (T : BaseExtension p φ) :
    IsAffineHom T.projection :=
  MorphismProperty.of_isPullback T.cartesian.flip inferInstance

theorem affine_base_intersections (p : X ⟶ Spec A) {φ : A ⟶ B}
    (T : BaseExtension p φ) {J : Type u} [LinearOrder J] {U : J → X.Opens}
    (hU : AffineIntersections U) : AffineIntersections (T.cover U) := by
  letI := affine_projection T
  intro n e
  let Sh : SchemeOverRing A := Over.mk p
  let Th : SchemeOverRing B := Over.mk T.structureMap
  rw [show tupleOpen (T.cover U) e = T.projection ⁻¹ᵁ tupleOpen U e from
    tupleOpen_pullback (X := Sh) (Y := Th) T.projection U e]
  exact (hU n e).preimage T.projection

/-- Negative cohomology of the integer extension of a nonnegative
complex is a zero module. -/
private theorem isZero_homology_extend_of_neg {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) {n : ℤ} (hn : n < 0) :
    IsZero ((C.extend intEmbedding).homology n) :=
  (ShortComplex.exact_iff_isZero_homology _).1
    (ShortComplex.exact_of_isZero_X₂ ((C.extend intEmbedding).sc n) (C.isZero_extend_X intEmbedding n
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).2 hn)))

set_option backward.isDefEq.respectTransparency false in
theorem finite_cech_cohomology [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p]
    (F : X.Modules) (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens)
    (hU : (⨆ j, U j) = ⊤) (hAff : AffineIntersections U) (n : ℤ) :
    Module.Finite A (((cechNat p U F).extend intEmbedding).homology n) := by
  by_cases hn : n < 0
  · letI := (ModuleCat.isZero_iff_subsingleton.mp
      (isZero_homology_extend_of_neg (cechNat p U F) hn))
    exact Module.Finite.of_surjective
      (0 : A →ₗ[A] ((cechNat p U F).extend intEmbedding).homology n)
      (fun x => ⟨0, Subsingleton.elim _ x⟩)
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_not_gt hn)
    obtain ⟨e, _, _⟩ := SchemeFoundations.AffineCoverCohomology.affineCoverComparison p U hU hAff
    have hQC := coherent_isQuasicoherent hF
    let b := (cechNat p U F).extendHomologyIso intEmbedding
      (show intEmbedding.f q = (q : ℤ) by simp [intEmbedding])
    letI := (SchemeFoundations.ProperCohomologyFiniteness.affineFiniteness p F hF q).1
    exact Module.Finite.equiv (e F hQC q ≪≫ b.symm).toLinearEquiv

section Stalks

set_option backward.isDefEq.respectTransparency false in
/-- The action of the coordinate ring on a stalk factors through the stalk
of the affine base. Its localization is flat over the coordinate ring. -/
theorem flat_stalk_over_base (p : X ⟶ Spec A) (F : X.Modules) (hF : RelativelyFlat p F) (x : X) :
    Module.Flat A
      ((ModuleCat.restrictScalars ((p.stalkMap x).hom.comp (StructureSheaf.toStalk A (p x)).hom)).obj
        (Specs.SchemeFoundations.HigherImageBaseChangeMap.moduleAtPoint x F)) := by
  let S := (Spec A).presheaf.stalk (p x)
  let M := Specs.SchemeFoundations.HigherImageBaseChangeMap.moduleAtPoint x F
  let g := (StructureSheaf.toStalk A (p x)).hom
  let f := (p.stalkMap x).hom
  let N := (ModuleCat.restrictScalars f).obj M
  letI : Algebra A S := g.toAlgebra
  haveI : IsLocalization (p x : PrimeSpectrum A).asIdeal.primeCompl S :=
    StructureSheaf.IsLocalization.to_stalk A (p x)
  haveI : Module.Flat A S :=
    IsLocalization.flat S (p x : PrimeSpectrum A).asIdeal.primeCompl
  letI : Module A N := Module.compHom N g
  haveI : IsScalarTower A S N := IsScalarTower.of_compHom A S N
  haveI : Module.Flat S N := hF x
  exact Module.Flat.trans A S N

end Stalks

section FlatOnAffine

set_option backward.isDefEq.respectTransparency false in
/-- The local flatness test applied to all the stalks of an associated module.
The module structures here are the restrictions along the displayed map. -/
theorem flat_of_tilde_stalks {R : CommRingCat.{u}} (χ : A ⟶ R) (M : ModuleCat.{u} R)
    (h : ∀ x : PrimeSpectrum.Top R, Module.Flat A
      ((restriction χ).obj (ModuleCat.of R ((tilde M).presheaf.stalk x)))) :
    Module.Flat A ((restriction χ).obj M) := by
  letI : Algebra A R := χ.hom.toAlgebra
  letI : Module A M := Module.compHom M χ.hom
  haveI : IsScalarTower A R M := IsScalarTower.of_compHom A R M
  let x (P : Ideal R) [P.IsMaximal] : PrimeSpectrum.Top R := ⟨P, Ideal.IsMaximal.isPrime' P⟩
  let N (P : Ideal R) [P.IsMaximal] : Type u := ((tilde M).presheaf.stalk (x P))
  let Nadd (P : Ideal R) [P.IsMaximal] : AddCommGroup (N P) := inferInstanceAs
    (AddCommGroup ((tilde M).presheaf.stalk (x P)))
  letI (P : Ideal R) [P.IsMaximal] : AddCommGroup (N P) := Nadd P
  let NR (P : Ideal R) [P.IsMaximal] : Module R (N P) := inferInstanceAs
    (Module R ((tilde M).presheaf.stalk (x P)))
  letI (P : Ideal R) [P.IsMaximal] : Module R (N P) := NR P
  let NA (P : Ideal R) [P.IsMaximal] : Module A (N P) := Module.compHom (N P) χ.hom
  letI (P : Ideal R) [P.IsMaximal] : Module A (N P) := NA P
  have Nt (P : Ideal R) [P.IsMaximal] : IsScalarTower A R (N P) :=
    IsScalarTower.of_compHom A R (N P)
  let f (P : Ideal R) [P.IsMaximal] : M →ₗ[R] N P := (tilde.toStalk M (x P)).hom
  have Nloc (P : Ideal R) [P.IsMaximal] : IsLocalizedModule.AtPrime P (f P) := by
    change IsLocalizedModule (x P).asIdeal.primeCompl (tilde.toStalk M (x P)).hom
    exact tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk M (x P)
  exact @Module.flat_of_isLocalized_maximal A R _ _ _ M _ _ _ _ N
    (fun P _ => (Nadd P).toAddCommMonoid) NA NR Nt f Nloc (fun P _ => h (x P))

end FlatOnAffine
section ChartScalars

open Opposite

set_option backward.isDefEq.respectTransparency false in
private theorem affine_chart_stalk_scalars (p : X ⟶ Spec A) {W : X.Opens}
    (hW : IsAffineOpen W) (y : Spec Γ(X, W)) :
    (StructureSheaf.toStalk Γ(X, W) y).hom.comp (groundRingHomOpen (Over.mk p) W) =
      (hW.fromSpec.stalkMap y).hom.comp
        ((p.stalkMap (hW.fromSpec y)).hom.comp (StructureSheaf.toStalk A (p (hW.fromSpec y))).hom) := by
  let j := hW.fromSpec
  let x := j y
  have hx : x ∈ W := by
    change y ∈ j ⁻¹ᵁ W
    rw [show j ⁻¹ᵁ W = ⊤ from hW.fromSpec_preimage_self]
    trivial
  have hj : X.presheaf.germ W x hx ≫ j.stalkMap y = StructureSheaf.toStalk Γ(X, W) y := by
    rw [j.germ_stalkMap W y hx]
    change hW.fromSpec.app W ≫ _ = _
    rw [hW.fromSpec_app_self, Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  have hp : StructureSheaf.toStalk A (p x) ≫ p.stalkMap x =
      ((Scheme.ΓSpecIso A).inv ≫ p.appTop) ≫ X.presheaf.Γgerm x := by
    change ((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.Γgerm (p x)) ≫ p.stalkMap x = _
    have ht : (Spec A).presheaf.Γgerm (p x) ≫ p.stalkMap x =
        p.appTop ≫ X.presheaf.Γgerm x := p.germ_stalkMap ⊤ x trivial
    rw [Category.assoc, ht, ← Category.assoc]
  have hs : ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ W le_top) ≫ X.presheaf.germ W x hx =
      StructureSheaf.toStalk A (p x) ≫ p.stalkMap x := by
    rw [hp, Scheme.Hom.appLE]
    simp only [Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  rw [groundRingHomOpen_eq, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  change (((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ W le_top) ≫
    StructureSheaf.toStalk Γ(X, W) y).hom = _
  rw [← hj, ← Category.assoc, hs]

end ChartScalars
section FlatSections

open private moduleStalk pullbackStalk moduleStalk_germ_smul moduleStalk_representatives from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

open Specs.SchemeFoundations.HigherImageBaseChangeMap (moduleAtPoint)

set_option backward.isDefEq.respectTransparency false in
private def stalkModelIso (x : X) (F : X.Modules) :
    moduleAtPoint x F ≅ (moduleStalk x).obj F := by
  let S := moduleAtPoint x F
  let T := (moduleStalk x).obj F
  let e : S ≃ₗ[X.presheaf.stalk x] T :=
    { __ := AddEquiv.refl _
      map_smul' := by
        intro r m
        obtain ⟨V, hx, a, s, rfl, rfl⟩ := moduleStalk_representatives x F r m
        exact (PresheafOfModules.germ_smul F.val x V hx a s).symm.trans
          (moduleStalk_germ_smul x F V hx a s) }
  exact e.toModuleIso

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent module which is flat over the base on every stalk has
flat sections over every affine open. -/
theorem flat_affine_sections (p : X ⟶ Spec A) (F : X.Modules) [F.IsQuasicoherent]
    (hFlat : RelativelyFlat p F) {W : X.Opens} (hW : IsAffineOpen W) :
    Module.Flat A (localSections (X := Over.mk p) F W) := by
  let R := Γ(X, W)
  let j := hW.fromSpec
  let J := Scheme.Modules.restrictFunctor j
  let M := moduleSpecΓFunctor.obj (J.obj F)
  let χ := CommRingCat.ofHom (groundRingHomOpen (Over.mk p) W)
  haveI : (J.obj F).IsQuasicoherent := inferInstanceAs ((F.restrict j).IsQuasicoherent)
  let t : tilde M ≅ J.obj F := asIso (J.obj F).fromTildeΓ
  have hM : Module.Flat A ((restriction χ).obj M) := by
    apply flat_of_tilde_stalks χ
    intro y
    let a : X.presheaf.stalk (j y) →+* (Spec R).presheaf.stalk y := (j.stalkMap y).hom
    let b := (p.stalkMap (j y)).hom.comp (StructureSheaf.toStalk A (p (j y))).hom
    let c : A →+* (Spec R).presheaf.stalk y := (StructureSheaf.toStalk R y).hom.comp χ.hom
    let E := ModuleCat.extendScalars.{u,u,u} a
    let L := ModuleCat.restrictScalars.{u} a
    let K := (moduleStalk (j y)).obj F
    let Aadj := ModuleCat.extendRestrictScalarsAdj.{u,u,u} a
    letI : L.IsEquivalence :=
      ModuleCat.restrictScalars_isEquivalence_of_ringEquiv
        ((asIso (j.stalkMap y)).commRingCatIsoToRingEquiv)
    letI : E.IsEquivalence := Aadj.isEquivalence_left_of_isEquivalence_right
    let d : (moduleStalk y).obj (J.obj F) ≅ E.obj K :=
      (moduleStalk y).mapIso ((Scheme.Modules.restrictFunctorIsoPullback j).app F) ≪≫
        (pullbackStalk j y).app F
    let z : L.obj ((moduleStalk y).obj (tilde M)) ≅ K :=
      L.mapIso ((moduleStalk y).mapIso t ≪≫ d) ≪≫ (asIso (Aadj.unit.app K)).symm
    have h : c = a.comp b := affine_chart_stalk_scalars p hW y
    let e : (ModuleCat.restrictScalars c).obj (moduleAtPoint y (tilde M)) ≅
        (ModuleCat.restrictScalars b).obj (moduleAtPoint (j y) F) :=
      (ModuleCat.restrictScalars c).mapIso (stalkModelIso y (tilde M)) ≪≫
        ModuleCat.restrictScalarsComp'App b a c h _ ≪≫
        (ModuleCat.restrictScalars b).mapIso (z ≪≫ (stalkModelIso (j y) F).symm)
    haveI : Module.Flat A ((ModuleCat.restrictScalars b).obj (moduleAtPoint (j y) F)) :=
      flat_stalk_over_base p F hFlat (j y)
    exact Module.Flat.of_linearEquiv e.toLinearEquiv
  obtain ⟨d, _⟩ := SchemeFoundations.AffineModuleOperations.chart_sections hW
  let e : (restriction χ).obj M ≅ localSections (X := Over.mk p) F W :=
    (restriction χ).mapIso (d.app F)
  letI := hM
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv

end FlatSections

section Algebra

private theorem flat_of_isZero {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (h : IsZero M) : Module.Flat R M := by
  letI := ModuleCat.isZero_iff_subsingleton.mp h
  exact Module.Flat.of_retract (0 : M →ₗ[R] R) (0 : R →ₗ[R] M)
    (LinearMap.ext fun x => Subsingleton.elim _ _)

private theorem flat_finite_product {ι : Type u} [Fintype ι]
    (M : ι → ModuleCat.{u} A) (h : ∀ i, Module.Flat A (M i)) :
    Module.Flat A (∀ i, M i) := by
  classical
  letI := h
  exact Module.Flat.of_linearEquiv
    (DFinsupp.linearEquivFunOnFintype (R := A) (M := fun i => M i)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Products in ordered Čech degrees preserve flatness since the tuples form
a finite set. The same statement includes the zero terms of the extension. -/
theorem flat_cech_terms (p : X ⟶ Spec A) (F : X.Modules)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens)
    (h : ∀ (n : ℕ) (e : Fin (n + 1) ↪o J),
      Module.Flat A (localSections (X := Over.mk p) F (tupleOpen U e))) (n : ℤ) :
    Module.Flat A (((cechNat p U F).extend intEmbedding).X n) := by
  classical
  by_cases hn : n < 0
  · apply flat_of_isZero
    exact (cechNat p U F).isZero_extend_X _ n
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).2 hn)
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_not_gt hn)
    let e := (cechNat p U F).extendXIso intEmbedding
      (show intEmbedding.f q = (q : ℤ) by simp [intEmbedding])
    haveI : Module.Flat A ((cechNat p U F).X q) := by
      change Module.Flat A (∀ e : Fin (q + 1) ↪o J,
        localSections (X := Over.mk p) F (tupleOpen U e))
      exact flat_finite_product _ (h q)
    exact Module.Flat.of_linearEquiv e.toLinearEquiv

open Specs.SchemeFoundations.PerfectFlatComplex (termTensor termTensorMap)

set_option backward.isDefEq.respectTransparency false in
private def scalarTensorComm (φ : A ⟶ B) (M : ModuleCat.{u} A) :
    (restriction φ).obj ((extension φ).obj M) ≅
      ModuleCat.of A (M ⊗[A] (restriction φ).obj (ModuleCat.of B B)) := by
  letI := φ.hom.toAlgebra
  exact (TensorProduct.comm A B M).toModuleIso

set_option backward.isDefEq.respectTransparency false in
private def scalarTensorComplex (φ : A ⟶ B) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    ((restriction φ).mapHomologicalComplex (.up ℤ)).obj ((extendComplex φ).obj K) ≅
      termTensor K ((restriction φ).obj (ModuleCat.of B B)) := by
  letI := φ.hom.toAlgebra
  refine HomologicalComplex.Hom.isoOfComponents (fun i => scalarTensorComm φ (K.X i)) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  simp only [termTensor, CochainComplex.of_d]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b x
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem quasiIso_extend_of_termTensor (φ : A ⟶ B)
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L)
    [QuasiIso (termTensorMap f (𝟙 ((restriction φ).obj (ModuleCat.of B B))))] :
    QuasiIso ((extendComplex φ).map f) := by
  let R := restriction φ
  let N := R.obj (ModuleCat.of B B)
  let e := scalarTensorComplex φ K
  let d := scalarTensorComplex φ L
  let g := (R.mapHomologicalComplex (.up ℤ)).map ((extendComplex φ).map f)
  have comm : g ≫ d.hom = e.hom ≫ termTensorMap f (𝟙 N) := by
    apply HomologicalComplex.hom_ext
    intro i
    letI := φ.hom.toAlgebra
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    rfl
  have h : QuasiIso (g ≫ d.hom) := by
    rw [comm]
    infer_instance
  have : QuasiIso g := quasiIso_of_comp_right g d.hom
  exact (quasiIso_map_iff_of_preservesHomology ((extendComplex φ).map f) R).1 this

end Algebra

section CechTensor

open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f)

variable {ι : Type*} {shape : ComplexShape ι}

set_option backward.isDefEq.respectTransparency false in
/-- Take the scalar-extension adjoint of a cochain map degreewise. -/
def cochainScalarAdjoint (φ : A ⟶ B) {K : HomologicalComplex (ModuleCat.{u} A) shape}
    {L : HomologicalComplex (ModuleCat.{u} B) shape}
    (f : K ⟶ ((restriction φ).mapHomologicalComplex shape).obj L) :
    ((extension φ).mapHomologicalComplex shape).obj K ⟶ L := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u,u,u} φ.hom
  refine HomologicalComplex.Hom.mk (fun i => (adj.homEquiv (K.X i) (L.X i)).symm (f.f i)) ?_
  intro i j _
  apply (adj.homEquiv (K.X i) (L.X j)).injective
  change (adj.homEquiv (K.X i) (L.X j))
      ((adj.homEquiv (K.X i) (L.X i)).symm (f.f i) ≫ L.d i j) =
    (adj.homEquiv (K.X i) (L.X j))
      ((extension φ).map (K.d i j) ≫ (adj.homEquiv (K.X j) (L.X j)).symm (f.f j))
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact f.comm i j

@[simp]
theorem cochainScalarAdjoint_adj (φ : A ⟶ B)
    {K : HomologicalComplex (ModuleCat.{u} A) shape}
    {L : HomologicalComplex (ModuleCat.{u} B) shape}
    (f : K ⟶ ((restriction φ).mapHomologicalComplex shape).obj L) (i : ι) :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv (K.X i) (L.X i)
      ((cochainScalarAdjoint φ f).f i) = f.f i :=
  Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- A degreewise scalar extension of a Čech complex yields the Čech tensor
comparison in integer degrees. -/
theorem exists_cech_tensor_comparison (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    {F : X.Modules} {G : Y.Modules} (α : F ⟶ (Scheme.Modules.pushforward g).obj G)
    (h : ∀ n : ℕ, IsIso
      ((cochainScalarAdjoint φ (cechRestriction φ p q g w U (F := F) (G := G) α)).f n)) :
    ∃ c : (extendComplex φ).obj ((cechNat p U F).extend intEmbedding) ≅
          (cechNat q (pullCover g U) G).extend intEmbedding,
      IsCechTensorComparison φ p q g w U (F := F) (G := G) α c.hom := by
  let K := cechNat p U F
  let L := cechNat q (pullCover g U) G
  let a := cechRestriction φ p q g w U α
  let b := cochainScalarAdjoint φ a
  haveI (n : ℕ) : IsIso (b.f n) := h n
  haveI : IsIso b := HomologicalComplex.Hom.isIso_of_components b
  let c := mapExtendIso (extension φ) K intEmbedding ≪≫
    (intEmbedding.extendFunctor _).mapIso (asIso b)
  refine ⟨c, ?_⟩
  intro n
  dsimp only [c, Iso.trans_hom, Functor.mapIso_hom, HomologicalComplex.comp_f]
  simp only [ComplexShape.Embedding.extendFunctor_map, asIso_hom, extendMap_f _ _
    (show intEmbedding.f n = (n : ℤ) by simp [intEmbedding])]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc ((mapExtendIso (extension φ) K intEmbedding).hom.f (n : ℤ)),
    mapExtendIso_hom_f]
  simp only [K, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  exact cochainScalarAdjoint_adj φ a n

set_option backward.isDefEq.respectTransparency false in
/-- The canonical maps on the sections of the intersections determine the
Čech tensor comparison, including its zero terms in negative degrees. -/
theorem cech_tensor_comparison_unique (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    {F : X.Modules} {G : Y.Modules} (α : F ⟶ (Scheme.Modules.pushforward g).obj G)
    {c d : (extendComplex φ).obj ((cechNat p U F).extend intEmbedding) ⟶
          (cechNat q (pullCover g U) G).extend intEmbedding}
    (hc : IsCechTensorComparison φ p q g w U (F := F) (G := G) α c)
    (hd : IsCechTensorComparison φ p q g w U (F := F) (G := G) α d) : c = d := by
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : j < 0
  · apply IsZero.eq_of_tgt
    exact (cechNat q (pullCover g U) G).isZero_extend_X intEmbedding j
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 j).2 hj)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_not_gt hj)
    let K := cechNat p U F
    let L := cechNat q (pullCover g U) G
    have h : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
    let e := (extension φ).mapIso (K.extendXIso intEmbedding h)
    let l := L.extendXIso intEmbedding h
    have hcd := (hc n).trans (hd n).symm
    have eq := ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv (K.X n) (L.X n)).injective hcd
    change e.inv ≫ c.f (n : ℤ) ≫ l.hom = e.inv ≫ d.f (n : ℤ) ≫ l.hom at eq
    exact (cancel_mono l.hom).1 ((cancel_epi e.inv).1 eq)


end CechTensor

section Models

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a base extension preserves quasi-coherence, checked on
the affine inverse images by the affine pullback formula. -/
theorem base_coefficient_quasicoherent {p : X ⟶ Spec A} {φ : A ⟶ B}
    (T : BaseExtension p φ) (F : X.Modules) (hF : F.IsQuasicoherent)
    {J : Type u} (U : J → X.Opens) (hU : (⨆ j, U j) = ⊤)
    (hAff : ∀ j, IsAffineOpen (U j)) : (T.coefficient F).IsQuasicoherent := by
  letI := affine_projection T
  apply (SchemeFoundations.QuasiCoherentAffineTest.module_affine_test T.scheme _).1.mpr
  refine ⟨J, T.cover U, TopologicalSpace.IsOpenCover.mk
    (T.projection.iSup_preimage_eq_top hU), fun j => (hAff j).preimage T.projection, ?_⟩
  intro j
  obtain ⟨⟨e, _⟩, _⟩ := SchemeFoundations.AffineModuleOperations.affine_chart_formulas
    T.projection (hAff j)
  exact ⟨_, ⟨(e.app ⟨F, hF⟩).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_perfect_cech_complex [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p]
    (F : X.Modules) (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F)
    {k : ℕ} (U : ULift.{u} (Fin k) → X.Opens)
    (hU : (⨆ j, U j) = ⊤) (hAff : AffineIntersections U)
    (hFlat : ∀ (n : ℕ) (e : Fin (n + 1) ↪o ULift.{u} (Fin k)),
      Module.Flat A (localSections (X := Over.mk p) F (tupleOpen U e))) :
    ∃ (K : CochainComplex (ModuleCat.{u} A) ℤ) (f : K ⟶ (cechNat p U F).extend intEmbedding),
      (∀ n, n < 0 ∨ (k : ℤ) < n → IsZero (K.X n)) ∧
      (∀ n, Module.Finite A (K.X n) ∧ Module.Projective A (K.X n)) ∧
      QuasiIso f ∧
      (∀ {B : CommRingCat.{u}} (φ : A ⟶ B), QuasiIso ((extendComplex φ).map f)) := by
  let C := (cechNat p U F).extend intEmbedding
  have hBound : ∀ n, n < 0 ∨ (k : ℤ) < n → IsZero (C.X n) := by
    intro n hn
    exact SchemeFoundations.AffineCoverCohomology.cechBounded p U F n (by
      rw [Fintype.card_ulift, Fintype.card_fin]
      exact hn.imp_right le_of_lt)
  obtain ⟨K, f, hK, hProj, hf, ht, _⟩ := SchemeFoundations.perfectFlatComplex.{u,u}
    A C 0 k (Int.natCast_nonneg k) hBound (flat_cech_terms p F U hFlat)
    (finite_cech_cohomology p F hF U hU hAff)
  refine ⟨K, f, hK, hProj, hf, ?_⟩
  intro B φ
  letI := ht ((restriction φ).obj (ModuleCat.of B B))
  exact quasiIso_extend_of_termTensor φ f

end Models

section AffineBaseChange

open scoped AlgebraicGeometry
open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- The section-ring square on an affine intersection of the original
cover is a pushout for every scalar extension. -/
theorem affine_section_ring_pushout (p : X ⟶ Spec A) {φ : A ⟶ B}
    (T : BaseExtension p φ) {W : X.Opens} (hW : IsAffineOpen W) :
    IsPushout ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ W le_top) φ
      (T.projection.app W)
      ((Scheme.ΓSpecIso B).inv ≫ T.structureMap.appLE ⊤ (T.projection ⁻¹ᵁ W) le_top) := by
  have eqOpen : T.projection ⁻¹ᵁ W =
      T.projection ⁻¹ᵁ W ⊓ T.structureMap ⁻¹ᵁ (⊤ : (Spec B).Opens) := by simp
  have hs := isIso_pushoutSection_of_isAffineOpen T.cartesian
    (US := ⊤) (UT := ⊤) (UX := W) le_top le_top eqOpen
    (isAffineOpen_top _) (isAffineOpen_top _) hW
  have h := (isIso_pushoutSection_iff T.cartesian le_top le_top eqOpen).1 hs
  refine h.of_iso (Scheme.ΓSpecIso A) (Iso.refl _) (Scheme.ΓSpecIso B) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · have he : (Spec.map φ).appLE ⊤ (⊤ : (Spec B).Opens) le_top =
        (Spec.map φ).appTop := by
      change (Spec.map φ).appTop ≫ (Spec B).presheaf.map ((𝟙 (⊤ : (Spec B).Opens)).op) = _
      simp
    rw [he, Scheme.ΓSpecIso_naturality]
  · simp [Scheme.Hom.appLE_eq_app]
  · simp

section Modules

variable {R S C D : Type*} [CommRing R] [CommRing S] [CommRing C] [CommRing D]
  [Algebra R S] [Algebra R C] [Algebra R D] [Algebra S D] [Algebra C D]
  [IsScalarTower R C D] [IsScalarTower R S D] [Algebra.IsPushout R S C D]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module C M]
  [Module R N] [Module C N] [Module S N] [Module D N] [IsScalarTower R C M]
  [IsScalarTower R C N] [IsScalarTower R S N] [IsScalarTower C D N] [IsScalarTower S D N]

/-- Across a pushout of rings, the same section map that extends
scalars from the chart ring also extends scalars from the base ring. -/
theorem isBaseChange_restrictScalars_of_pushout (l : M →ₗ[C] N) (h : IsBaseChange D l) :
    IsBaseChange S (l.restrictScalars R) := by
  refine IsBaseChange.of_equiv
    ((Algebra.IsPushout.cancelBaseChange R S C D M).symm.trans (h.equiv.restrictScalars S)) ?_
  intro m
  simp

end Modules

end AffineBaseChange

section Cycles

open Specs.SchemeFoundations.HigherImageBaseChangeMap (compareCycles compareHomology compareHomology_π)

variable (φ : A ⟶ B)
variable {S : ShortComplex (ModuleCat.{u} A)} {T : ShortComplex (ModuleCat.{u} B)}

/-- The scalar adjoint of the map induced on cycles by a semilinear map. -/
def scalarCycleMap (v : S ⟶ T.map (restriction φ)) :
    (extension φ).obj S.cycles ⟶ T.cycles :=
  ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm
    (ShortComplex.cyclesMap v ≫ compareCycles (restriction φ) T)

/-- The scalar adjoint of the map induced on cohomology by a semilinear map. -/
def scalarCohomologyMap (v : S ⟶ T.map (restriction φ)) :
    (extension φ).obj S.homology ⟶ T.homology :=
  ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm
    (ShortComplex.homologyMap v ≫ compareHomology (restriction φ) T)

/-- The scalar adjoint sends a tensored cycle to the class of its image.
In particular, for the scalar-extension unit this is the ordinary
cycle-to-cohomology map, for arbitrary extensions of the base ring. -/
theorem scalarCohomologyMap_on_cycles (v : S ⟶ T.map (restriction φ)) :
    (extension φ).map S.homologyπ ≫ scalarCohomologyMap φ v =
      scalarCycleMap φ v ≫ T.homologyπ := by
  let adj := ModuleCat.extendRestrictScalarsAdj φ.hom
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  dsimp only [scalarCycleMap, scalarCohomologyMap, adj]
  simp only [Equiv.apply_symm_apply]
  rw [ShortComplex.homologyπ_naturality_assoc, Category.assoc, compareHomology_π]

end Cycles

section AffineCechBaseChange

open Opposite
open LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange
  (isIso_affineSectionsBaseChangeMap)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar-extension map on sections induced by the pullback unit. -/
def affineCechSectionMap (p : X ⟶ Spec A) {φ : A ⟶ B} (T : BaseExtension p φ)
    (F : X.Modules) (W : X.Opens) :
    (extension φ).obj (localSections (X := Over.mk p) F W) ⟶
      localSections (X := Over.mk T.structureMap) (T.coefficient F) (T.projection ⁻¹ᵁ W) :=
  ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm
    ((coefficientPullback (X := Over.mk p) (Y := Over.mk T.structureMap)
      φ.hom T.projection T.cartesian.w
      ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F)).app (op W))

set_option backward.isDefEq.respectTransparency false in
theorem affineCechSectionMap_unit_tensor (p : X ⟶ Spec A) {φ : A ⟶ B}
    (T : BaseExtension p φ) (F : X.Modules) (W : X.Opens)
    (m : localSections (X := Over.mk p) F W) :
    affineCechSectionMap p T F W ((1 : B) ⊗ₜ[A,φ.hom] m) =
      ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F).app W m := by
  change (((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _)
    (affineCechSectionMap p T F W)) m = _
  rw [affineCechSectionMap, Equiv.apply_symm_apply]
  rfl

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem isIso_affineCechSectionMap (p : X ⟶ Spec A) {φ : A ⟶ B}
    (T : BaseExtension p φ) (F : X.Modules) [F.IsQuasicoherent]
    {W : X.Opens} (hW : IsAffineOpen W) : IsIso (affineCechSectionMap p T F W) := by
  let g := T.projection
  let V := g ⁻¹ᵁ W
  let G := T.coefficient F
  let R := Γ(X, W)
  let S := Γ(T.scheme, V)
  let r := groundRingHomOpen (Over.mk p) W
  let s := groundRingHomOpen (Over.mk T.structureMap) V
  let ρ := (g.app W).hom
  letI : Algebra A B := φ.hom.toAlgebra
  letI : Algebra A R := r.toAlgebra
  letI : Algebra B S := s.toAlgebra
  letI : Algebra R S := ρ.toAlgebra
  letI : Algebra A S := (s.comp φ.hom).toAlgebra
  letI : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq'
    (groundRingHomOpen_over (X := Over.mk p) (Y := Over.mk T.structureMap)
      φ.hom g T.cartesian.w W).symm
  have hp := affine_section_ring_pushout p T hW
  have hp' : IsPushout (CommRingCat.ofHom r) φ (g.app W) (CommRingCat.ofHom s) := by
    simpa only [r, s, V, g, groundRingHomOpen_eq, CommRingCat.ofHom_hom] using hp
  letI : Algebra.IsPushout A B R S := CommRingCat.isPushout_iff_isPushout.mp hp'.flip
  let M : ModuleCat.{u} R := F.val.obj (op W)
  let N : ModuleCat.{u} S := G.val.obj (op V)
  let M' : ModuleCat.{u} A := localSections (X := Over.mk p) F W
  letI : Module A M := M'.isModule
  letI : IsScalarTower A R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let α : F ⟶ (Scheme.Modules.pushforward g).obj G :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
  let adj := ModuleCat.extendRestrictScalarsAdj ρ
  let amp : M ⟶ (ModuleCat.restrictScalars ρ).obj N := α.val.app (op W)
  let b := (adj.homEquiv M N).symm amp
  letI := affine_projection T
  letI : IsIso b := isIso_affineSectionsBaseChangeMap g hW (hW.preimage g) F
  let e : (extension φ).obj M' ≅
      (ModuleCat.restrictScalars s).obj ((ModuleCat.extendScalars ρ).obj M) :=
    (Algebra.IsPushout.cancelBaseChange A B R S M).symm.toModuleIso
  have hb : affineCechSectionMap p T F W = e.hom ≫ (ModuleCat.restrictScalars s).map b := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    rw [affineCechSectionMap_unit_tensor]
    change α.app W m =
      b ((Algebra.IsPushout.cancelBaseChange A B R S M).symm ((1 : B) ⊗ₜ[A] (m : M)))
    rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]
    have h := (adj.homEquiv M N).apply_symm_apply amp
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) m).symm
  rw [hb]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The actual affine base-change comparison of ordered Čech complexes. -/
theorem exists_cech_base_tensor (p : X ⟶ Spec A) {φ : A ⟶ B} (T : BaseExtension p φ)
    (F : X.Modules) [F.IsQuasicoherent] {J : Type u} [LinearOrder J] [Fintype J]
    (U : J → X.Opens) (hAff : AffineIntersections U) :
    ∃ c : (extendComplex φ).obj ((cechNat p U F).extend intEmbedding) ≅
          (cechNat T.structureMap (T.cover U) (T.coefficient F)).extend intEmbedding,
      IsCechTensorComparison φ p T.structureMap T.projection T.cartesian.w U
        (F := F) (G := T.coefficient F)
        ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F) c.hom := by
  classical
  let q := T.structureMap
  let g := T.projection
  let G := T.coefficient F
  let α := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
  let a := cechRestriction φ p q g T.cartesian.w U (F := F) (G := G) α
  apply exists_cech_tensor_comparison φ p q g T.cartesian.w U (F := F) (G := G) α
  intro n
  let I := Fin (n + 1) ↪o J
  let M (e : I) := localSections (X := Over.mk p) F (tupleOpen U e)
  let N (e : I) := localSections (X := Over.mk q) G (tupleOpen (T.cover U) e)
  letI := φ.hom.toAlgebra
  let d (e : I) : (extension φ).obj (M e) ≅ N e := by
    let d₁ := affineCechSectionMap p T F (tupleOpen U e)
    letI : IsIso d₁ := isIso_affineCechSectionMap p T F (hAff n e)
    let j := pullbackToIntersection (X := Over.mk p) (Y := Over.mk q) g U e
    haveI : IsIso j := inferInstanceAs (IsIso (eqToHom _))
    let d₂ := (coefficientPresheaf (X := Over.mk q) G).map j.op
    letI : IsIso d₂ := Functor.map_isIso _ _
    exact asIso d₁ ≪≫ asIso d₂
  let e : (extension φ).obj ((cechNat p U F).X n) ≅ (cechNat q (T.cover U) G).X n :=
    (TensorProduct.piRight A B B (fun e => M e) ≪≫ₗ
      LinearEquiv.piCongrRight (fun e => (d e).toLinearEquiv)).toModuleIso
  have he : (cochainScalarAdjoint φ a).f n = e.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    funext k
    have ht := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (cochainScalarAdjoint_adj φ a n)) x
    change (cochainScalarAdjoint φ a).f n ((1 : B) ⊗ₜ[A,φ.hom] x) = a.f n x at ht
    refine (congrFun ht k).trans ?_
    change _ = (d k).hom (TensorProduct.piRight A B B (fun e => M e) ((1 : B) ⊗ₜ[A] x) k)
    rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    change _ = (coefficientPresheaf (X := Over.mk q) G).map
      (pullbackToIntersection (X := Over.mk p) (Y := Over.mk q) g U k).op
      (affineCechSectionMap p T F (tupleOpen U k) ((1 : B) ⊗ₜ[A,φ.hom] (x k)))
    rw [affineCechSectionMap_unit_tensor]
    rfl
  exact he.symm ▸ inferInstance

end AffineCechBaseChange

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Existence of the perfect representative and of the tensor comparisons
on the pulled-back covers. -/
theorem exists_perfect_model_over_affine_extensions [IsNoetherianRing A]
    (p : X ⟶ Spec A) [IsProper p] (F : X.Modules)
    (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F)
    (hFlat : RelativelyFlat p F) :
    ∃ (k : ℕ) (U : ULift.{u} (Fin k) → X.Opens),
      (⨆ j, U j) = ⊤ ∧ (∀ j, IsAffineOpen (U j)) ∧
      ∃ (K : CochainComplex (ModuleCat.{u} A) ℤ) (f : K ⟶ (cechNat p U F).extend intEmbedding),
        (∀ n, n < 0 ∨ (k : ℤ) < n → IsZero (K.X n)) ∧
        (∀ n, Module.Finite A (K.X n) ∧ Module.Projective A (K.X n)) ∧
        QuasiIso f ∧
        (∀ {B : CommRingCat.{u}} (φ : A ⟶ B), QuasiIso ((extendComplex φ).map f)) ∧
        ∃ c : TensorComparisons p F U,
          ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ),
            IsCechTensorComparison φ p T.structureMap T.projection T.cartesian.w U
              (F := F) (G := T.coefficient F)
              ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F)
              (@c B φ T).hom := by
  classical
  haveI hQC := coherent_isQuasicoherent hF
  obtain ⟨k, U, hU, hAff⟩ := exists_finite_affine_cover p
  have hInter := SchemeFoundations.AffineCoverCohomology.affineIntersections p U hAff
  obtain ⟨K, f, hBound, hProj, hf, ht⟩ :=
    exists_perfect_cech_complex p F hF U hU hInter
      (fun n e => flat_affine_sections p F hFlat (hInter n e))
  let c : TensorComparisons p F U := fun {_ _} T =>
    Classical.choose (exists_cech_base_tensor p T F U hInter)
  refine ⟨k, U, hU, hAff, K, f, hBound, hProj, hf, ht, c, ?_⟩
  intro B φ T
  exact Classical.choose_spec (exists_cech_base_tensor p T F U hInter)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem tensorComparisonsNatural (p : X ⟶ Spec A) (F : X.Modules)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (c : TensorComparisons p F U)
    (hc : ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ),
      IsCechTensorComparison φ p T.structureMap T.projection T.cartesian.w U
        (F := F) (G := T.coefficient F)
        ((Scheme.Modules.pullbackPushforwardAdjunction T.projection).unit.app F)
        (@c B φ T).hom) :
    TensorComparisonsNatural p F U c := by
  intro B D φ ψ T S g hg w
  obtain ⟨Z, a, q, hS⟩ := S
  change Z ⟶ T.scheme at g
  change g ≫ T.structureMap = q ≫ Spec.map ψ at w
  change g ≫ T.projection = a at hg
  subst a
  let S : BaseExtension p (φ ≫ ψ) := ⟨Z, g ≫ T.projection, q, hS⟩
  have h := SchemeFoundations.ProperCechTensorNaturality.cechTensorComparison_transitive
    φ ψ p T.structureMap q T.projection g T.cartesian.w w hS.w U F
    (@c B φ T) (@c D (φ ≫ ψ) S) (@hc B φ T) (@hc D (φ ≫ ψ) S)
  dsimp only [S, Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id]
  exact h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Proper cohomology of a relatively flat coherent module has a finite
projective model compatible with arbitrary affine base change. -/
theorem perfectCohomologyModel : perfectCohomologyModelType.{u} := by
  classical
  intro A _ X p _ F hF hFlat
  obtain ⟨k, U, hU, hAff, K, f, hBound, hProj, hf, ht, c, hc⟩ :=
    exists_perfect_model_over_affine_extensions p F hF hFlat
  have hInter := SchemeFoundations.AffineCoverCohomology.affineIntersections p U hAff
  have hQC := coherent_isQuasicoherent hF
  obtain ⟨r, hr⟩ := SchemeFoundations.ProperCechDerivedUnit.comparison p U hU hInter F hQC
  have targetComparison {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ) :
      ∃ s : CechModelIso T.structureMap (T.cover U) (T.coefficient F),
        CechModelsComputeUnit φ p U F T r s :=
    hr φ T.structureMap T.projection T.cartesian.w
      (affine_base_intersections p T hInter) (base_coefficient_quasicoherent T F hQC U hU hAff)
  let rBase {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ) :=
    Classical.choose (targetComparison T)
  refine ⟨k, U, hU, hAff, K, f, hBound, hProj, hf, ht, r, rBase, c, ?_, ?_⟩
  · intro B φ T
    exact ⟨@hc B φ T, Classical.choose_spec (targetComparison T)⟩
  · exact tensorComparisonsNatural p F U c hc

end SchemeFoundations.ProperPerfectCohomologyModel
