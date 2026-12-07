import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HomogeneousChartOverlaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveDehomogenization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj
import Mathlib.RingTheory.MvPolynomial.Ideal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeSpectrum
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GluedAffineLines
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! Relative projective space and its standard coordinates (GEO-01 Proposition 6.6). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MvPolynomial HomogeneousLocalization
open Specs.SchemeFoundations.RelativeProjectiveSpace

universe u

namespace SchemeFoundations.RelativeProjectiveSpace

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

section LaurentCharts

open Specs.SchemeFoundations.ProjectiveDehomogenization
open SchemeFoundations.ProjectiveDehomogenization
  (gradedIdentification toLaurentHomogeneousFraction toLaurentRatios toLaurentBijective)
open SchemeFoundations.HomogeneousAffineChartPoints (awayEquiv mem_piece)

theorem laurentGrading : LaurentGradingStatement.{u} := by
  intro A _ n i
  refine ⟨toLaurentBijective A i, ?_, toLaurentHomogeneousFraction A i, ?_, ?_⟩
  · intro z x
    rw [mem_piece (grading A n) (isHomogeneous_X A i) Nat.one_pos]
    rw [← gradedIdentification A i x z]
    change (∃ (d m : ℕ) (H : PolynomialRing A n),
      H.IsHomogeneous d ∧ (d : ℤ) - (m : ℤ) * 1 = z ∧
        x = Specs.SchemeFoundations.HomogeneousAffineChartPoints.fraction (X i) H m) ↔ _
    simp only [mul_one, Specs.SchemeFoundations.HomogeneousAffineChartPoints.fraction,
      Localization.mk_eq_mk'_apply]
    constructor
    · rintro ⟨d, m, H, hh, hdeg, heq⟩
      exact ⟨H, d, m, hh, hdeg, heq⟩
    · rintro ⟨H, d, m, hh, hdeg, heq⟩
      exact ⟨d, m, H, hh, hdeg, heq⟩
  · obtain ⟨E, hE⟩ := awayEquiv (grading A n) (isHomogeneous_X A i) Nat.one_pos
    exact ⟨(SchemeFoundations.ProjectiveDehomogenization.chartEquiv A i).toRingEquiv.trans E, fun q => hE ((SchemeFoundations.ProjectiveDehomogenization.chartEquiv A i) q)⟩
  · intro j
    exact aeval_X (Specs.SchemeFoundations.ProjectiveDehomogenization.ratio A i) j

end LaurentCharts

section DegreeSheaves

/-- The monomials of fixed degree index a finite product of the structure sheaf. -/
private abbrev Monomial (n d : ℕ) :=
  ULift.{u} {m : Fin (n + 1) →₀ ℕ // m.degree = d}

private instance (n d : ℕ) : Finite (Monomial.{u} n d) := by
  let : Finite {m : Fin (n + 1) →₀ ℕ // m.degree = d} :=
    (Finsupp.finite_of_degree_eq d).to_subtype
  infer_instance

private abbrev degreeFamily (S : Scheme.{u}) (n d : ℕ) :
    Monomial.{u} n d → S.Modules :=
  fun _ => SheafOfModules.unit S.ringCatSheaf

private def degreeSheaf (S : Scheme.{u}) (n d : ℕ) : S.Modules :=
  ∏ᶜ degreeFamily S n d

private theorem degreeSheaf_qc (S : Scheme.{u}) (n d : ℕ) : (degreeSheaf S n d).IsQuasicoherent := by
  classical
  let : HasFiniteBiproducts S.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  let h : (SheafOfModules.free (R := S.ringCatSheaf) (Monomial.{u} n d)).IsQuasicoherent :=
    inferInstance
  exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    (biproductIso (degreeFamily S n d)).symm h

private def evalModule (S : Scheme.{u}) (U : S.Opens) : S.Modules ⥤ ModuleCat Γ(S, U) :=
  SheafOfModules.evaluation S.ringCatSheaf (op U)

private instance (S : Scheme.{u}) (U : S.Opens) (n d : ℕ) :
    PreservesLimitsOfShape (Discrete (Monomial.{u} n d)) (evalModule S U) := by
  dsimp [evalModule]
  exact SheafOfModules.evaluationPreservesLimitsOfShape.{u} _ _ _

private def sectionTupleIso (S : Scheme.{u}) (U : S.Opens) (n d : ℕ) :
    (evalModule S U).obj (degreeSheaf S n d) ≅
      ModuleCat.of Γ(S, U) (Monomial.{u} n d → Γ(S, U)) :=
  PreservesProduct.iso (evalModule S U) (degreeFamily S n d) ≪≫ ModuleCat.piIsoPi _

private def sectionTuple (S : Scheme.{u}) (U : S.Opens) (n d : ℕ) :
    Γ(degreeSheaf S n d, U) ≃ₗ[Γ(S, U)] (Monomial.{u} n d → Γ(S, U)) :=
  (sectionTupleIso S U n d).toLinearEquiv

private theorem sectionTuple_apply (S : Scheme.{u}) (U : S.Opens) (n d : ℕ)
    (x : Γ(degreeSheaf S n d, U)) (m : Monomial.{u} n d) :
    sectionTuple S U n d x m = (Pi.π (degreeFamily S n d) m).app U x := by
  let F := evalModule S U
  let q := degreeFamily S n d
  have h :
      (sectionTupleIso S U n d).hom ≫ ModuleCat.ofHom (LinearMap.proj m) =
        F.map (Pi.π q m) := by
    change (PreservesProduct.iso F q).hom ≫ (ModuleCat.piIsoPi _).hom ≫
        ModuleCat.ofHom (LinearMap.proj m) = _
    rw [ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom, piComparison_comp_π]
  exact congrArg (fun f : F.obj (degreeSheaf S n d) ⟶ (F.obj (q m)) => f x) h

private def monomialTuple (A : Type u) [CommRing A] (n d : ℕ) :
    grading A n d ≃ₗ[A] (Monomial.{u} n d → A) :=
  (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin (n + 1)) A d)).trans
    ((AddMonoidAlgebra.supportedEquivFinsupp _).trans
      ((Finsupp.domLCongr (Equiv.ulift.symm)).trans (@Finsupp.linearEquivFunOnFinite A A (Monomial.{u} n d) (inferInstance : Finite (Monomial.{u} n d)) _ _ _)))

private theorem monomialTuple_apply (A : Type u) [CommRing A] (n d : ℕ)
    (p : grading A n d) (m : Monomial.{u} n d) :
    monomialTuple A n d p m = (p : MvPolynomial (Fin (n + 1)) A).coeff m.down.1 := by
  simp [monomialTuple, AddMonoidAlgebra.supportedEquivFinsupp, Finsupp.supportedEquivFinsupp]
  rfl

private def degreeSectionEquiv (S : Scheme.{u}) (U : S.Opens) (n d : ℕ) :
    Γ(degreeSheaf S n d, U) ≃ₗ[Γ(S, U)] grading Γ(S, U) n d :=
  (sectionTuple S U n d).trans (monomialTuple Γ(S, U) n d).symm

private theorem degreeSectionEquiv_coeff {S : Scheme.{u}} {U : S.Opens} {n d : ℕ}
    (x : Γ(degreeSheaf S n d, U)) (m : Monomial.{u} n d) :
    (degreeSectionEquiv S U n d x : MvPolynomial (Fin (n + 1)) Γ(S, U)).coeff m.down.1 =
      (Pi.π (degreeFamily S n d) m).app U x := by
  rw [← monomialTuple_apply _ n d (degreeSectionEquiv S U n d x) m]
  exact (congrFun ((monomialTuple Γ(S, U) n d).apply_symm_apply (sectionTuple S U n d x)) m).trans
    (sectionTuple_apply S U n d x m)

private def polynomialDegreeSheaves (S : Scheme.{u}) (n : ℕ) : PolynomialPieces S n where
  degree := degreeSheaf S n
  qc := degreeSheaf_qc S n
  sections U d := degreeSectionEquiv S U n d
  restrict {U V} h d x := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_map]
    by_cases hm : m.degree = d
    · let m' : Monomial.{u} n d := ⟨⟨m, hm⟩⟩
      change (degreeSectionEquiv S V n d ((degreeSheaf S n d).presheaf.map (homOfLE h).op x) :
            MvPolynomial (Fin (n + 1)) Γ(S, V)).coeff m'.down.1 =
        S.presheaf.map (homOfLE h).op
          ((degreeSectionEquiv S U n d x : MvPolynomial (Fin (n + 1)) Γ(S, U)).coeff m'.down.1)
      rw [degreeSectionEquiv_coeff, degreeSectionEquiv_coeff]
      have eq := (Pi.π (degreeFamily S n d) m').val.naturality (homOfLE h).op
      exact congrArg (fun f => ModuleCat.Hom.hom f x) eq
    · have zV := (degreeSectionEquiv S V n d
          ((degreeSheaf S n d).presheaf.map (homOfLE h).op x)).property.coeff_eq_zero hm
      have zU := (degreeSectionEquiv S U n d x).property.coeff_eq_zero hm
      rw [zV, zU, map_zero]

theorem polynomialPieces : PolynomialPiecesStatement.{u} :=
  fun S n => ⟨polynomialDegreeSheaves S n⟩

end DegreeSheaves

section AffineSpaceModel

open Specs.SchemeFoundations.QuasiCoherentAffineTest
open Specs.SchemeFoundations.AssociatedAffineSheaves
open Specs.SchemeFoundations.RelativeSpectrum (testAlgebra testAlgebraFunctor)

set_option backward.isDefEq.respectTransparency false

private theorem pullbackAlgebraOpen_eq {P Q S T : Scheme.{u}}
    {p : P ⟶ S} {q : Q ⟶ T} {g : T ⟶ S} {a : Q ⟶ P}
    [IsOpenImmersion a] [IsOpenImmersion g] (h : IsPullback a q p g) (U : T.Opens) :
    a ''ᵁ (q ⁻¹ᵁ U) = p ⁻¹ᵁ (g ''ᵁ U) :=
  IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h.flip U

/-- Restriction of the sheaf of functions of a scheme over the base to a base open. -/
private def pullbackAlgebraOpenIso {P Q S T : Scheme.{u}}
    {p : P ⟶ S} {q : Q ⟶ T} {g : T ⟶ S} {a : Q ⟶ P}
    [IsOpenImmersion a] [IsOpenImmersion g] (h : IsPullback a q p g) :
    (algebraRestrict g).obj (testAlgebra (Over.mk p)) ≅ testAlgebra (Over.mk q) := by
  have hle (U : T.Opens) : q ⁻¹ᵁ U ≤ a ⁻¹ᵁ (p ⁻¹ᵁ (g ''ᵁ U)) := by
    rw [← pullbackAlgebraOpen_eq h U, a.preimage_image_eq]
  let eApp (U : T.Opens) : Γ(P, p ⁻¹ᵁ (g ''ᵁ U)) ≅ Γ(Q, q ⁻¹ᵁ U) :=
    P.presheaf.mapIso (eqToIso (pullbackAlgebraOpen_eq h U)).op ≪≫
      a.appIso (q ⁻¹ᵁ U)
  have eApp_hom (U : T.Opens) : (eApp U).hom = a.appLE _ _ (hle U) := by
    change P.presheaf.map (eqToHom (pullbackAlgebraOpen_eq h U)).op ≫
        (a.appIso (q ⁻¹ᵁ U)).hom = _
    rw [Scheme.Hom.appIso_hom']
    exact Scheme.Hom.map_appLE _ _ _
  let e : ((algebraRestrict g).obj (testAlgebra (Over.mk p))).right ≅
      (testAlgebra (Over.mk q)).right :=
    ObjectProperty.isoMk _ (NatIso.ofComponents (fun U => eApp U.unop) (by
      intro U V i
      change P.presheaf.map _ ≫ (eApp V.unop).hom =
        (eApp U.unop).hom ≫ Q.presheaf.map _
      rw [eApp_hom, eApp_hom]
      exact (Scheme.Hom.map_appLE _ _ _).trans (Scheme.Hom.appLE_map _ _ _).symm))
  refine Under.isoMk e ?_
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change ((g.appIso U.unop).inv ≫ p.app (g ''ᵁ U.unop)) ≫ (eApp U.unop).hom = q.app U.unop
  rw [Category.assoc, ← cancel_epi (g.appIso U.unop).hom, Iso.hom_inv_id_assoc, eApp_hom,
    ← Scheme.Hom.comp_appLE]
  have e' : q ⁻¹ᵁ U.unop ≤ (q ≫ g) ⁻¹ᵁ (g ''ᵁ U.unop) :=
    q.preimage_mono (g.preimage_image_eq U.unop).ge
  calc
    _ = (q ≫ g).appLE _ _ e' := by congr 1; exact h.w
    _ = _ := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE (f := q)]
      exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm

private def affineSpecModel (A : CommRingCat.{u}) (ι : Type u) :
    Over.mk (AffineSpace ι (Spec A) ↘ Spec A) ≅ affinePolynomialSpec A ι :=
  (Over.isoMk (AffineSpace.SpecIso ι A).symm (AffineSpace.SpecIso_inv_over (n := ι) A)).symm

theorem polynomialSheaf_affine : PolynomialSheafAffineStatement.{u} := by
  intro S ι U
  let g := U.2.fromSpec
  let a := AffineSpace.map ι g
  have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion U.2.fromSpec)
  have : IsOpenImmersion a :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := ι) g).flip ‹IsOpenImmersion g›
  let h := pullbackAlgebraOpenIso (AffineSpace.isPullback_map (n := ι) g)
  let e := (testAlgebraFunctor (Spec Γ(S, U.1))).mapIso (affineSpecModel Γ(S, U.1) ι).op
  exact ⟨e ≪≫ h.symm⟩

theorem polynomialSheaf_quasiCoherent : PolynomialSheafStatement.{u} := by
  intro S ι
  apply ((SchemeFoundations.QuasiCoherentAffineTest.algebra_affine_test S (polynomialSheaf S ι)).1).mpr
  refine ⟨S.affineOpens, Subtype.val, S.isBasis_affineOpens.isOpenCover, Subtype.property, ?_⟩
  intro U
  exact ⟨Under.mk (CommRingCat.ofHom (C : Γ(S, U.1) →+* MvPolynomial ι Γ(S, U.1))),
    polynomialSheaf_affine S ι U⟩

open Specs.SchemeFoundations.RelativeSpectrum (Gluing chartDiagram)
open private sectionEquiv sectionEquiv_chartOfAlgebra sectionEquiv_toSpecΓ
  chartOfAlgebra chartOfAlgebra_transition testOpen testCover testCoverIso testCoverIso_hom_ι
  fromAlgebraMap liftToChart_fromAlgebraMap liftToChart_ι from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeSpectrum

/-- If an affine morphism supplies the structure algebra, the gluing of section
spectra recovers its source over the base. -/
private def recoverAffine {S : Scheme.{u}} (P Q : Over S) [IsAffineHom P.hom]
    (G : Gluing (testAlgebra P) Q) : Q ≅ P := by
  let h (U : S.affineOpens) : IsAffineOpen (testOpen P U) := U.2.preimage P.hom
  let e (U : S.affineOpens) : (testOpen P U).toScheme ≅ (chartDiagram (testAlgebra P)).obj U :=
    (h U).isoSpec
  have he (U : S.affineOpens) : chartOfAlgebra (𝟙 (testAlgebra P)) U = (e U).hom := by
    apply (sectionEquiv (testOpen P U) _).injective
    rw [sectionEquiv_chartOfAlgebra]
    change 𝟙 _ = sectionEquiv _ _ (testOpen P U).toSpecΓ
    rw [sectionEquiv_toSpecΓ]
  let j : P ⟶ Q := fromAlgebraMap G (𝟙 (testAlgebra P))
  have hj (U : S.affineOpens) : (testOpen P U).ι ≫ j.left = (e U).hom ≫ G.ι.app U := by
    rw [← liftToChart_ι G j U, liftToChart_fromAlgebraMap, he]
  let c : Cocone (chartDiagram (testAlgebra P)) := Cocone.mk P.left {
    app := fun U => (e U).inv ≫ (testOpen P U).ι
    naturality := fun U V i => by
      have hi := chartOfAlgebra_transition (𝟙 (testAlgebra P)) i
      rw [he, he] at hi
      dsimp
      rw [Category.comp_id, ← cancel_epi (e U).hom, ← Category.assoc, ← hi]
      simp [Category.assoc] }
  let r := G.isColimit.desc c
  have hr (U : S.affineOpens) : G.ι.app U ≫ r = (e U).inv ≫ (testOpen P U).ι :=
    G.isColimit.fac c U
  have hP : j.left ≫ r = 𝟙 _ := by
    apply (testCover P).hom_ext
    intro U
    rw [← testCoverIso_hom_ι, Category.assoc, ← Category.assoc (testOpen P U).ι,
      hj, Category.assoc (e U).hom, hr]
    simp
  have hQ : r ≫ j.left = 𝟙 _ := by
    apply G.isColimit.hom_ext
    intro U
    change G.ι.app U ≫ r ≫ j.left = G.ι.app U ≫ 𝟙 _
    rw [← Category.assoc, hr, Category.assoc, hj]
    simp
  exact Over.isoMk ⟨r, j.left, hQ, hP⟩ (by
    rw [← Over.w j, ← Category.assoc, hQ, Category.id_comp])

theorem affineModel : AffineModelStatement.{u} := by
  intro S ι
  let P : Over S := Over.mk (AffineSpace ι S ↘ S)
  have h := polynomialSheaf_quasiCoherent S ι
  let B : QCAlgebra S := ⟨polynomialSheaf S ι, h⟩
  have eq : affineSpace S ι = Specs.SchemeFoundations.RelativeSpectrum.relativeSpectrum S B := by
    unfold affineSpace
    rw [dite_eq_left h]
  obtain ⟨G⟩ := SchemeFoundations.RelativeSpectrum.relativeSpectrum_gluing S B
  rw [eq]
  have : IsAffineHom P.hom := inferInstanceAs (IsAffineHom (AffineSpace ι S ↘ S))
  exact ⟨recoverAffine P _ G⟩

theorem affineSpecialization : AffineSpecializationStatement.{u} := by
  intro A ι
  obtain ⟨e⟩ := affineModel (Spec A) ι
  exact ⟨e ≪≫ affineSpecModel A ι⟩

end AffineSpaceModel

section PolynomialProj

open Specs.SchemeFoundations
open RelativeProj.QCGradedAlgebra

set_option backward.isDefEq.respectTransparency false

private theorem irrelevant_le_span_variables {R ι : Type*} [CommRing R]
    {σ : Type*} [SetLike σ (MvPolynomial ι R)] [AddSubgroupClass σ (MvPolynomial ι R)]
    (G : ℕ → σ) [GradedRing G]
    (hG : ∀ (x : MvPolynomial ι R) d, x ∈ G d ↔ x.IsHomogeneous d) :
    (HomogeneousIdeal.irrelevant G).toIdeal ≤ Ideal.span (Set.range (X : ι → MvPolynomial ι R)) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le G).mpr
  intro d hd x hx
  change x ∈ MvPolynomial.idealOfVars ι R
  rw [← pow_one (MvPolynomial.idealOfVars ι R), MvPolynomial.mem_pow_idealOfVars_iff]
  intro m hm
  rw [Finsupp.degree_eq_weight_one]
  exact hd.trans_eq ((hG x d).mp hx (MvPolynomial.mem_support_iff.mp hm)).symm

private theorem polynomialCover (A : Type u) [CommRing A] (n : ℕ) :
    ⨆ i : Fin (n + 1), Proj.basicOpen (grading A n) (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (irrelevant_le_span_variables _ fun _ _ => Iff.rfl)

private theorem irrelevant_le_map_of_inverse
    {R S σ τ : Type u} [CommRing R] [CommRing S]
    [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
    {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]
    (f : G →+*ᵍ H) (g : H →+*ᵍ G) (e : ∀ x, f (g x) = x) :
    HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro d hd x hx
  rw [← e x]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem G hd (g.map_mem hx))

private def projIsoOfGradedInverse
    {R S σ τ : Type u} [CommRing R] [CommRing S]
    [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
    {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]
    (f : G →+*ᵍ H) (g : H →+*ᵍ G) (ef : ∀ x, g (f x) = x) (eg : ∀ x, f (g x) = x) :
    Proj H ≅ Proj G := by
  have hf := irrelevant_le_map_of_inverse f g eg
  have hg := irrelevant_le_map_of_inverse g f ef
  refine ⟨Proj.map f hf, Proj.map g hg, ?_, ?_⟩
  · have h : f.comp g = GradedRingHom.id H := by ext x; exact eg x
    rw [← Proj.map_comp]
    simp only [h, Proj.map_id]
  · have h : g.comp f = GradedRingHom.id G := by ext x; exact ef x
    rw [← Proj.map_comp]
    simp only [h, Proj.map_id]

open private map_toSpecZero mapZero from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange

private theorem map_structureMap {R S P Q : Type u} [CommRing R] [CommRing S]
    [CommRing P] [CommRing Q] [Algebra R P] [Algebra S Q]
    {G : ℕ → Submodule R P} {H : ℕ → Submodule S Q} [GradedAlgebra G] [GradedAlgebra H]
    (f : G →+*ᵍ H) (hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f)
    (r : R →+* S) (e : ∀ a, f (algebraMap R P a) = algebraMap S Q (r a)) :
    Proj.map f hf ≫ ProjAffineBaseChange.structureMap G =
      ProjAffineBaseChange.structureMap H ≫ Spec.map (CommRingCat.ofHom r) := by
  simp only [ProjAffineBaseChange.structureMap, ← Category.assoc]
  rw [map_toSpecZero, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg (fun r : CommRingCat.of R ⟶ CommRingCat.of (H 0) => Spec.map r)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact Subtype.ext (e a)

private abbrev topAffine (A : CommRingCat.{u}) : (Spec A).affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

private def affineProjFromTop {A : CommRingCat.{u}} {n : ℕ} (D : PolynomialPieces (Spec A) n) :
    (affineProj A n).left ≅ D.algebra.chart (topAffine A) := by
  let b := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  let f : D.algebra.grading ⊤ →+*ᵍ grading A n :=
    { __ := MvPolynomial.map b.toRingHom
      map_mem := fun h => MvPolynomial.IsHomogeneous.map h b.toRingHom }
  let g : grading A n →+*ᵍ D.algebra.grading ⊤ :=
    { __ := MvPolynomial.map b.symm.toRingHom
      map_mem := fun h => MvPolynomial.IsHomogeneous.map h b.symm.toRingHom }
  exact projIsoOfGradedInverse f g (MvPolynomial.mapEquiv (Fin (n + 1)) b).symm_apply_apply
    (MvPolynomial.mapEquiv (Fin (n + 1)) b).apply_symm_apply

private theorem affineProjFromTop_over {A : CommRingCat.{u}} {n : ℕ}
    (D : PolynomialPieces (Spec A) n) :
    (affineProjFromTop D).hom ≫ D.algebra.chartBase (topAffine A) ≫ (topAffine A).1.ι =
      (affineProj A n).hom := by
  rw [RelativeProj.QCGradedAlgebra.chartBase, Category.assoc, ← IsAffineOpen.fromSpec]
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc]
  unfold affineProjFromTop
  dsimp only [projIsoOfGradedInverse]
  rw [map_structureMap _ _ ((Scheme.ΓSpecIso A).hom).hom]
  · rw [Category.assoc, ← Spec.map_comp]
    simp
    rfl
  · intro a
    apply MvPolynomial.map_C

private def projectiveGluing (S : Scheme.{u}) (n : ℕ) (D : Nonempty (PolynomialPieces S n)) :
    RelativeProj.Gluing (Classical.choice D).algebra (projectiveSpace S n) := by
  unfold projectiveSpace
  rw [dite_eq_left D]
  exact Classical.choice (SchemeFoundations.RelativeProj.gluing S (Classical.choice D).algebra)

private def projectiveIsoOfTop {A : CommRingCat.{u}} {n : ℕ} {D : PolynomialPieces (Spec A) n}
    {P : Over (Spec A)} (G : RelativeProj.Gluing D.algebra P) : affineProj A n ≅ P := by
  let U := topAffine A
  haveI : IsIso U.1.ι := inferInstanceAs (IsIso (Scheme.topIso (Spec A)).hom)
  haveI : IsIso (G.ι.app U) := (G.isPullback U).isIso_snd_of_isIso
  refine Over.isoMk (affineProjFromTop D ≪≫ asIso (G.ι.app U)) ?_
  change ((affineProjFromTop D).hom ≫ G.ι.app U) ≫ P.hom = _
  rw [Category.assoc, ← (G.isPullback U).w]
  exact affineProjFromTop_over D

theorem projectiveSpecialization : ProjectiveSpecializationStatement.{u} := by
  intro A n
  let D := polynomialPieces (Spec A) n
  exact ⟨(projectiveIsoOfTop (projectiveGluing (Spec A) n D)).symm⟩

theorem fieldModel : FieldModelStatement.{u} := by
  intro k _ n
  obtain ⟨e⟩ := projectiveSpecialization (CommRingCat.of k) n
  let b := MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{u} (Fin (n + 1)) ≃ _)
  let f : homogeneousSubmodule (ULift.{u} (Fin (n + 1))) k →+*ᵍ grading k n :=
    { __ := b.toRingEquiv.toRingHom
      map_mem := fun h => MvPolynomial.IsHomogeneous.rename_isHomogeneous h }
  let g : grading k n →+*ᵍ homogeneousSubmodule (ULift.{u} (Fin (n + 1))) k :=
    { __ := b.symm.toRingEquiv.toRingHom
      map_mem := fun h => MvPolynomial.IsHomogeneous.rename_isHomogeneous h }
  refine ⟨e ≪≫ Over.isoMk (projIsoOfGradedInverse f g b.symm_apply_apply b.apply_symm_apply) ?_⟩
  change Proj.map f _ ≫
    ProjAffineBaseChange.structureMap (homogeneousSubmodule (ULift.{u} (Fin (n + 1))) k) = _
  rw [map_structureMap _ _ (RingHom.id k)]
  · simp
    rfl
  · exact fun r => MvPolynomial.rename_C _ _

end PolynomialProj

section PolynomialBaseChange

open Specs.SchemeFoundations.RelativeProj
open Specs.SchemeFoundations.RelativeProj.QCGradedAlgebra

set_option backward.isDefEq.respectTransparency false

private def polynomialSectionMap {S T : Scheme.{u}} (f : T ⟶ S) {n : ℕ}
    (D : PolynomialPieces S n) (E : PolynomialPieces T n) :
    SectionMap f D.algebra E.algebra where
  app U := {
    __ := MvPolynomial.map (f.app U).hom
    map_mem := fun h => MvPolynomial.IsHomogeneous.map h _ }
  scalar U a := MvPolynomial.map_C _ _
  naturality {U V} h := by
    ext x
    change MvPolynomial.map (T.presheaf.map (homOfLE (f.preimage_mono h)).op).hom
          (MvPolynomial.map (f.app U).hom x) =
      MvPolynomial.map (f.app V).hom (MvPolynomial.map (S.presheaf.map (homOfLE h).op).hom x)
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    congr 2
    exact congrArg CommRingCat.Hom.hom (f.naturality (homOfLE h).op).symm

private theorem polynomialSectionMap_onPair {S T : Scheme.{u}} (f : T ⟶ S) {n : ℕ}
    (D : PolynomialPieces S n) (E : PolynomialPieces T n)
    {U : S.Opens} {V : T.Opens} (h : V ≤ f ⁻¹ᵁ U) (x : D.algebra.ring U) :
    (polynomialSectionMap f D E).onPair h x =
      MvPolynomial.map (σ := Fin (n + 1)) (f.appLE U V h).hom x :=
  (MvPolynomial.map_map _ _ x)

private def degreeProductIso {S : Scheme.{u}} {n : ℕ} (D : PolynomialPieces S n)
    (d : ℕ) : D.degree d ≅ degreeSheaf S n d :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (PresheafOfModules.isoMk
    (fun U => ((D.sections U.unop d).trans (degreeSectionEquiv S U.unop n d).symm).toModuleIso)
    (by
      intro U V i
      ext x
      let equ := degreeSectionEquiv S V.unop n d
      apply equ.injective
      apply Subtype.ext
      change (equ ((degreeSectionEquiv S V.unop n d).symm
          (D.sections V.unop d ((D.degree d).presheaf.map i x)))).val =
        (equ ((degreeSheaf S n d).presheaf.map i
          ((degreeSectionEquiv S U.unop n d).symm (D.sections U.unop d x)))).val
      rw [LinearEquiv.apply_symm_apply]
      rw [show i = (homOfLE i.unop.le).op from Subsingleton.elim _ _]
      rw [D.restrict]
      let x' := (degreeSectionEquiv S U.unop n d).symm (D.sections U.unop d x)
      have h := (polynomialDegreeSheaves S n).restrict i.unop.le d x'
      change (equ ((degreeSheaf S n d).presheaf.map (homOfLE i.unop.le).op x')).val =
        MvPolynomial.map (S.presheaf.map (homOfLE i.unop.le).op).hom
          ((degreeSectionEquiv S U.unop n d x').val) at h
      rw [show degreeSectionEquiv S U.unop n d x' = D.sections U.unop d x from
        (degreeSectionEquiv S U.unop n d).apply_symm_apply _] at h
      exact h.symm))

private def degreeProjection {S : Scheme.{u}} {n : ℕ} (D : PolynomialPieces S n)
    (d : ℕ) (m : Monomial.{u} n d) : D.degree d ⟶ SheafOfModules.unit S.ringCatSheaf :=
  (degreeProductIso D d).hom ≫ Pi.π (degreeFamily S n d) m

private theorem degreeProjection_app {S : Scheme.{u}} {n : ℕ} (D : PolynomialPieces S n)
    (U : S.Opens) (d : ℕ) (m : Monomial.{u} n d) (x : Γ(D.degree d, U)) :
    (degreeProjection D d m).app U x =
      (D.sections U d x : MvPolynomial (Fin (n + 1)) Γ(S, U)).coeff m.down.1 := by
  change (Pi.π (degreeFamily S n d) m).app U
      ((degreeSectionEquiv S U n d).symm (D.sections U d x)) = _
  rw [← degreeSectionEquiv_coeff]
  simp

private def pullbackUnit {S T : Scheme.{u}} (f : T ⟶ S) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit S.ringCatSheaf) ≅
      SheafOfModules.unit T.ringCatSheaf :=
  by
    let M := TopologicalSpace.Opens.map f.base
    let e := (isTerminalTop (α := S.Opens)).uniqueUpToIso terminalIsTerminal
    let e' := (isTerminalTop (α := T.Opens)).uniqueUpToIso terminalIsTerminal
    let : PreservesLimit (Functor.empty.{0} S.Opens) M :=
      preservesTerminal_of_iso M ((M.mapIso e.symm) ≪≫
        (eqToIso (TopologicalSpace.Opens.map_top f.base)) ≪≫ e')
    let : (TopologicalSpace.Opens.map f.base).Final := inferInstanceAs M.Final
    change (SheafOfModules.pullback f.toRingCatSheafHom).obj
      (SheafOfModules.unit S.ringCatSheaf) ≅ SheafOfModules.unit T.ringCatSheaf
    exact asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)

private instance {S T : Scheme.{u}} (f : T ⟶ S) : (Scheme.Modules.pullback f).Additive := by
  let : HasBinaryBiproducts S.Modules := HasBinaryBiproducts.of_hasBinaryProducts
  let : PreservesBinaryBiproducts (Scheme.Modules.pullback f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

private def pullbackDegrees {S T : Scheme.{u}} (f : T ⟶ S) (n d : ℕ) :
    (Scheme.Modules.pullback f).obj (degreeSheaf S n d) ≅ degreeSheaf T n d :=
  PreservesProduct.iso (Scheme.Modules.pullback f) (degreeFamily S n d) ≪≫
    Pi.mapIso (fun _ => pullbackUnit f)

private theorem pullbackDegrees_hom_π {S T : Scheme.{u}} (f : T ⟶ S) (n d : ℕ)
    (m : Monomial.{u} n d) :
    (pullbackDegrees f n d).hom ≫ Pi.π (degreeFamily T n d) m =
      (Scheme.Modules.pullback f).map (Pi.π (degreeFamily S n d) m) ≫ (pullbackUnit f).hom := by
  simp [pullbackDegrees, PreservesProduct.iso_hom]

private theorem polynomialSectionMap_degreewise {S T : Scheme.{u}} (f : T ⟶ S) {n : ℕ}
    (D : PolynomialPieces S n) (E : PolynomialPieces T n) :
    (polynomialSectionMap f D E).IsDegreewisePullback := by
  intro d
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pushforward f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let e := F.mapIso (degreeProductIso D d) ≪≫ pullbackDegrees f n d ≪≫ (degreeProductIso E d).symm
  have proj (m : Monomial.{u} n d) :
      e.hom ≫ degreeProjection E d m = F.map (degreeProjection D d m) ≫ (pullbackUnit f).hom := by
    simp [e, degreeProjection, pullbackDegrees_hom_π, Category.assoc]
    rfl
  refine ⟨e, fun U x => ?_⟩
  let v := (adj.homEquiv _ _ e.hom).app U x
  change (E.sections (f ⁻¹ᵁ U) d v : MvPolynomial (Fin (n + 1)) Γ(T, f ⁻¹ᵁ U)) =
    MvPolynomial.map (f.app U).hom (D.sections U d x : MvPolynomial (Fin (n + 1)) Γ(S, U))
  apply MvPolynomial.ext
  intro m
  rw [coeff_map]
  by_cases hm : m.degree = d
  · let m' : Monomial.{u} n d := ⟨⟨m, hm⟩⟩
    have ha : adj.homEquiv _ _ e.hom ≫ G.map (degreeProjection E d m') =
        degreeProjection D d m' ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
      rw [← adj.homEquiv_naturality_right, proj, adj.homEquiv_naturality_left]
      simp only [pullbackUnit]
      change degreeProjection D d m' ≫ (((SheafOfModules.pullbackPushforwardAdjunction
        f.toRingCatSheafHom).homEquiv _ _) (SheafOfModules.pullbackObjUnitToUnit
          f.toRingCatSheafHom)) = _
      rw [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
    have hav := congrArg (fun k : D.degree d ⟶ G.obj (SheafOfModules.unit T.ringCatSheaf) => k.app U x) ha
    change (degreeProjection E d m').app (f ⁻¹ᵁ U) v =
      f.app U ((degreeProjection D d m').app U x) at hav
    rw [degreeProjection_app, degreeProjection_app] at hav
    exact hav
  · rw [(E.sections (f ⁻¹ᵁ U) d v).property.coeff_eq_zero hm,
      (D.sections U d x).property.coeff_eq_zero hm, map_zero]

private theorem polynomialSectionMap_tensor {S T : Scheme.{u}} (f : T ⟶ S) {n : ℕ}
    (D : PolynomialPieces S n) (E : PolynomialPieces T n) :
    (polynomialSectionMap f D E).IsAffineTensor :=
  SchemeFoundations.RelativeProj.isAffineTensor_of_isDegreewisePullback _
    (polynomialSectionMap_degreewise f D E)

private theorem projectiveSpace_eq {S : Scheme.{u}} {n : ℕ}
    (h : Nonempty (PolynomialPieces S n)) :
    projectiveSpace S n = relativeProj S (Classical.choice h).algebra := by
  unfold projectiveSpace
  rw [dite_eq_left h]

private theorem polynomialProj_comparison {S T : Scheme.{u}} (f : T ⟶ S) (n : ℕ)
    (D : Nonempty (PolynomialPieces S n)) (E : Nonempty (PolynomialPieces T n))
    {P : Over S} {Q : Over T}
    (G : Gluing (Classical.choice D).algebra P) (H : Gluing (Classical.choice E).algebra Q)
    (hP : P = relativeProj S (Classical.choice D).algebra)
    (hQ : Q = relativeProj T (Classical.choice E).algebra) :
    ∃! g : Q.left ⟶ P.left, IsComparison (polynomialSectionMap f _ _) G H g ∧
      IsPullback g Q.hom P.hom f := by
  subst P Q
  exact SchemeFoundations.RelativeProj.baseChange f _ _ _ (polynomialSectionMap_tensor f _ _) G H

end PolynomialBaseChange

section AbsoluteCharts

open Specs.SchemeFoundations

set_option backward.isDefEq.respectTransparency false

private def affineRatioSection (A : Type u) [CommRing A] {n : ℕ} (i k : Fin (n + 1)) :
    Γ(Proj (grading A n), Proj.basicOpen (grading A n) (X i)) :=
  Proj.awayToSection (grading A n) (X i) (ratio A i k)

private theorem affineRatioSelf (A : Type u) [CommRing A] {n : ℕ} (i : Fin (n + 1)) :
    ratio A i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [ratio, Away.val_mk, HomogeneousLocalization.val_one]
  rw [Localization.mk_eq_mk'_apply]
  let x : Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) A) := ⟨X i, ⟨1, pow_one _⟩⟩
  simpa only [pow_one, x] using IsLocalization.mk'_self'
    (Localization.Away (X i : MvPolynomial (Fin (n + 1)) A)) (x := x)

private theorem affineRatio_on_overlap (A : Type u) [CommRing A] {n : ℕ}
    (i j k : Fin (n + 1)) :
    let G := grading A n
    let hi : (X i : MvPolynomial (Fin (n + 1)) A) ∈ G 1 := isHomogeneous_X A i
    let hj : (X j : MvPolynomial (Fin (n + 1)) A) ∈ G 1 := isHomogeneous_X A j
    let a := awayMap G hj (rfl : X i * X j = X i * X j)
    let b := awayMap G hi (mul_comm (X i) (X j))
    b (ratio A j k) * a (ratio A i j) = a (ratio A i k) := by
  dsimp only
  apply HomogeneousLocalization.val_injective
  simp only [ratio, HomogeneousLocalization.val_mul, awayMap_mk, Away.val_mk,
    pow_one, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]; ring⟩

private theorem affineRatio_restrict (A : Type u) [CommRing A] {n : ℕ}
    (i j k : Fin (n + 1)) :
    let G := grading A n
    let X₁ := Proj.basicOpen G (X i)
    let X₂ := Proj.basicOpen G (X j)
    let p := Proj.basicOpen G (X i * X j)
    let l : p ≤ X₁ := Proj.basicOpen_mono G _ _ ⟨X j, rfl⟩
    let r : p ≤ X₂ := Proj.basicOpen_mono G _ _ ⟨X i, mul_comm _ _⟩
    let a := (Proj G).presheaf.map (homOfLE l).op
    let b := (Proj G).presheaf.map (homOfLE r).op
    b (affineRatioSection A j k) * a (affineRatioSection A i j) = a (affineRatioSection A i k) := by
  dsimp only [affineRatioSection]
  have hi := Proj.awayMap_awayToSection (grading A n) (f := X i)
    (isHomogeneous_X A j) (rfl : X i * X j = X i * X j)
  have hj := Proj.awayMap_awayToSection (grading A n) (f := X j)
    (isHomogeneous_X A i) (mul_comm (X i) (X j))
  change (_ ≫ Proj.awayToSection _ _) = _ ≫ _ at hi hj
  have hi' (s : ProjectiveDehomogenization.DegreeZero A i) :
      Proj.awayToSection (grading A n) (X i * X j) (awayMap _ (isHomogeneous_X A j) rfl s) =
        (Proj (grading A n)).presheaf.map
          (homOfLE (Proj.basicOpen_mono _ _ _ ⟨X j, rfl⟩)).op
          (Proj.awayToSection (grading A n) (X i) s) :=
    congrArg (fun a : CommRingCat.of (ProjectiveDehomogenization.DegreeZero A i) ⟶ _ => a s) hi
  have hj' (s : ProjectiveDehomogenization.DegreeZero A j) :
      Proj.awayToSection (grading A n) (X i * X j)
          (awayMap _ (isHomogeneous_X A i) (mul_comm (X i) (X j)) s) =
        (Proj (grading A n)).presheaf.map
          (homOfLE (Proj.basicOpen_mono _ _ _ ⟨X i, mul_comm _ _⟩)).op
          (Proj.awayToSection (grading A n) (X j) s) :=
    congrArg (fun a : CommRingCat.of (ProjectiveDehomogenization.DegreeZero A j) ⟶ _ => a s) hj
  rw [← hi' (ratio A i j), ← hi' (ratio A i k), ← hj' (ratio A j k), ← map_mul]
  exact congrArg (fun s => Proj.awayToSection (grading A n) (X i * X j) s)
    (affineRatio_on_overlap A i j k)

private def affineChartToAffineSpace (A : CommRingCat.{u}) {n : ℕ} (i : Fin (n + 1)) :
    Spec (CommRingCat.of (ProjectiveDehomogenization.DegreeZero A i)) ≅
      AffineSpace (ULift.{u} (CoordinateIndices i)) (Spec A) :=
  let rename := MvPolynomial.renameEquiv A (Equiv.ulift : ULift.{u} (CoordinateIndices i) ≃ _)
  let ringIso := (rename.trans (SchemeFoundations.ProjectiveDehomogenization.chartEquiv A i)).toRingEquiv
  Scheme.Spec.mapIso ringIso.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso (ULift.{u} (CoordinateIndices i)) A).symm

private theorem affineChartToAffineSpace_over (A : CommRingCat.{u}) {n : ℕ}
    (i : Fin (n + 1)) :
    (affineChartToAffineSpace A i).hom ≫
        AffineSpace (ULift.{u} (CoordinateIndices i)) (Spec A) ↘ Spec A =
      affineChartInclusion A i ≫ (affineProj A n).hom := by
  simp only [affineChartToAffineSpace, Iso.trans_hom, Iso.symm_hom,
    AffineSpace.SpecIso_inv_over, Category.assoc, Functor.mapIso_hom, Iso.op_hom,
    Quiver.Hom.unop_op, Scheme.Spec_map]
  change _ = Proj.awayι _ _ (isHomogeneous_X A i) Nat.one_pos ≫
    ProjAffineBaseChange.structureMap _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change SchemeFoundations.ProjectiveDehomogenization.chartEquiv A i
    (MvPolynomial.rename Equiv.ulift (C a)) = _
  rw [MvPolynomial.rename_C]
  exact (SchemeFoundations.ProjectiveDehomogenization.chartEquiv A i).commutes a

private theorem affineChartToAffineSpace_coord (A : CommRingCat.{u}) {n : ℕ}
    (i : Fin (n + 1)) (k : CoordinateIndices i) :
    (affineChartToAffineSpace A i).hom.appTop (AffineSpace.coord (Spec A) (ULift.up k)) =
      (Scheme.ΓSpecIso _).inv (ratio A i k) := by
  let t := CommRingCat.ofHom ((MvPolynomial.renameEquiv A (Equiv.ulift :
    ULift.{u} (CoordinateIndices i) ≃ _)).trans
    (SchemeFoundations.ProjectiveDehomogenization.chartEquiv A i)).toRingEquiv.toRingHom
  change ((Spec.map t ≫ (AffineSpace.SpecIso (ULift.{u} (CoordinateIndices i)) A).inv).appTop)
    (AffineSpace.coord (Spec A) (ULift.up k)) = _
  rw [Scheme.Hom.comp_appTop]
  change (Spec.map t).appTop ((AffineSpace.SpecIso _ A).inv.appTop
    (AffineSpace.coord (Spec A) (ULift.up k))) = _
  rw [AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  change SchemeFoundations.ProjectiveDehomogenization.chartEquiv A i
    (MvPolynomial.rename Equiv.ulift (X (ULift.up k))) = _
  rw [MvPolynomial.rename_X]
  exact aeval_X _ k

end AbsoluteCharts

section ChartFunctions

set_option backward.isDefEq.respectTransparency false

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]

private def fractionSection {x y : A} (hx : x ∈ G 1) (hy : y ∈ G 1) :
    Γ(Proj G, Proj.basicOpen G x) :=
  Proj.awayToSection G x (Away.mk G hx 1 y hy)

private theorem map_fractionSection (φ : G →+*ᵍ H)
    (hφ : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map φ)
    {x y : A} (hx : x ∈ G 1) (hy : y ∈ G 1)
    {x' y' : B} (ex : φ x = x') (ey : φ y = y')
    (hx' : x' ∈ H 1) (hy' : y' ∈ H 1)
    (h : Proj.basicOpen H x' ≤ Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen G x) :
    (Proj.map φ hφ).appLE _ _ h (fractionSection hx hy) = fractionSection hx' hy' := by
  subst x' y'
  have eq := Proj.awayToSection_comp_appLE φ hφ hx
  have im := congrArg (fun k : CommRingCat.of (Away G x) ⟶ _ => k (Away.mk G hx 1 y hy)) eq
  exact im.trans (congrArg (fun s => Proj.awayToSection H (φ x) s)
    (Away.map_mk φ x hx 1 y hy))

private theorem awayι_appLE_fractionSection {x y : A} (hx : x ∈ G 1) (hy : y ∈ G 1)
    (h : ⊤ ≤ (Proj.awayι G x hx Nat.one_pos) ⁻¹ᵁ Proj.basicOpen G x) :
    (Proj.awayι G x hx Nat.one_pos).appLE _ _ h (fractionSection hx hy) =
      (Scheme.ΓSpecIso _).inv (Away.mk G hx 1 y hy) := by
  let U := Proj.basicOpen G x
  let e := Proj.basicOpenIsoSpec G x hx Nat.one_pos
  have hι : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have happ : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection G x ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top G x
  have hcomp : Proj.awayToSection G x ≫ U.topIso.inv ≫ e.inv.appTop =
      (Scheme.ΓSpecIso _).inv := by
    calc
      _ = (Scheme.ΓSpecIso _).inv ≫ e.hom.appTop ≫ e.inv.appTop := by
        rw [happ]
        simp
      _ = _ := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]; simp
  change (e.inv ≫ U.ι).appLE U ⊤ h (fractionSection hx hy) = _
  have H : U.ι.appLE U ⊤ (by simp) ≫ e.inv.appTop = (e.inv ≫ U.ι).appLE U ⊤ h := by
    have he' : e.inv.appTop = e.inv.appLE ⊤ ⊤ (by simp) := by
      unfold Scheme.Hom.appTop Scheme.Hom.appLE
      simp
    rw [he']
    exact Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ ⊤ (by simp) (by simp)
  rw [← H, hι]
  exact congrArg (fun k : CommRingCat.of (Away G x) ⟶ _ => k (Away.mk G hx 1 y hy)) hcomp

end ChartFunctions

section RelativeCharts

open Specs.SchemeFoundations
open RelativeProj.QCGradedAlgebra

set_option backward.isDefEq.respectTransparency false

private abbrev integerRing : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)

private def toIntegerBase (S : Scheme.{u}) : S ⟶ Spec (integerRing.{u}) :=
  specULiftZIsTerminal.from S

private theorem appLE_of_hom_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g)
    {U : Y.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

private theorem restricted_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = U.topIso.hom ≫ f.app U := by
  rw [← Scheme.Hom.resLE_eq_morphismRestrict]
  change (f.resLE U (f ⁻¹ᵁ U) le_rfl).app ⊤ ≫ (f ⁻¹ᵁ U).topIso.hom = _
  rw [Scheme.Hom.resLE_app_top, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appLE_eq_app]

private def absoluteChartIso (A : CommRingCat.{u}) {n : ℕ} (i : Fin (n + 1)) :
    (Proj.basicOpen (grading A n) (X i)).toScheme ≅
      AffineSpace (ULift.{u} (CoordinateIndices i)) (Spec A) :=
  Proj.basicOpenIsoSpec (grading A n) _ (isHomogeneous_X _ i) Nat.one_pos ≪≫
    affineChartToAffineSpace A i

private theorem absoluteChartIso_over (A : CommRingCat.{u}) {n : ℕ} (i : Fin (n + 1)) :
    (absoluteChartIso A i).hom ≫ AffineSpace (ULift.{u} (CoordinateIndices i)) (Spec A) ↘ Spec A =
      (Proj.basicOpen (grading A n) (X i)).ι ≫ (affineProj A n).hom := by
  rw [absoluteChartIso, Iso.trans_hom, Category.assoc, affineChartToAffineSpace_over]
  simp [affineChartInclusion, Proj.awayι]

private theorem absoluteChartIso_coord (A : CommRingCat.{u}) {n : ℕ}
    (i : Fin (n + 1)) (k : CoordinateIndices i) :
    (Proj.basicOpen (grading A n) (X i)).topIso.hom
      ((absoluteChartIso A i).hom.appTop (AffineSpace.coord (Spec A) (ULift.up k))) =
      affineRatioSection A i k := by
  rw [absoluteChartIso, Iso.trans_hom, Scheme.Hom.comp_appTop]
  change (Proj.basicOpen (grading A n) (X i)).topIso.hom
    ((Proj.basicOpenToSpec (grading A n) (X i)).appTop
      ((affineChartToAffineSpace A i).hom.appTop (AffineSpace.coord (Spec A) (ULift.up k)))) = _
  rw [affineChartToAffineSpace_coord, Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top]
  simp [affineRatioSection, ← CommRingCat.comp_apply]

private theorem affineProjFromTop_inv_comparison {A : CommRingCat.{u}} {n : ℕ}
    (D : PolynomialPieces (Spec A) n) :
    ∃ (φ : grading A n →+*ᵍ D.algebra.grading ⊤)
      (hφ : HomogeneousIdeal.irrelevant (D.algebra.grading ⊤) ≤
        (HomogeneousIdeal.irrelevant (grading A n)).map φ),
      (∀ i : Fin (n + 1), φ (X i) = X i) ∧ (affineProjFromTop D).inv = Proj.map φ hφ := by
  let b := (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  let f : D.algebra.grading ⊤ →+*ᵍ grading A n :=
    { __ := MvPolynomial.map b.toRingHom
      map_mem := fun h => MvPolynomial.IsHomogeneous.map h b.toRingHom }
  let g : grading A n →+*ᵍ D.algebra.grading ⊤ :=
    { __ := MvPolynomial.map b.symm.toRingHom
      map_mem := fun h => MvPolynomial.IsHomogeneous.map h b.symm.toRingHom }
  have hg := irrelevant_le_map_of_inverse g f (MvPolynomial.mapEquiv (Fin (n + 1)) b).symm_apply_apply
  exact ⟨g, hg, fun i => MvPolynomial.map_X _ i, rfl⟩

private theorem absoluteComparison (S : Scheme.{u}) (n : ℕ) (D : Nonempty (PolynomialPieces S n))
    (G : RelativeProj.Gluing (Classical.choice D).algebra (projectiveSpace S n)) :
    ∃ g : (projectiveSpace S n).left ⟶ (affineProj integerRing n).left,
      IsPullback g (projectiveSpace S n).hom (affineProj integerRing n).hom (toIntegerBase S) ∧
      ∀ V : S.affineOpens, ∃ (φ : grading (integerRing.{u}) n →+*ᵍ (Classical.choice D).algebra.grading V.1)
        (hφ : HomogeneousIdeal.irrelevant ((Classical.choice D).algebra.grading V.1) ≤
          (HomogeneousIdeal.irrelevant (grading (integerRing.{u}) n)).map φ),
        (∀ i : Fin (n + 1), φ (X i) = X i) ∧ G.ι.app V ≫ g = Proj.map φ hφ := by
  let A := integerRing.{u}
  let Z := Spec A
  let E := polynomialPieces Z n
  let H := projectiveGluing Z n E
  let e := projectiveIsoOfTop H
  let f := toIntegerBase S
  obtain ⟨g, ⟨hg', hpb⟩, _⟩ := polynomialProj_comparison f n E D H G
    (projectiveSpace_eq E) (projectiveSpace_eq D)
  refine ⟨g ≫ e.inv.left, ?_, ?_⟩
  · exact hpb.of_iso (Iso.refl _) ((Over.forget Z).mapIso e.symm) (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm (by simp)
      (by change _ ≫ 𝟙 _ = e.inv.left ≫ _; rw [Category.comp_id]; exact (Over.w e.inv).symm)
      (by change f ≫ 𝟙 _ = 𝟙 _ ≫ toIntegerBase S; simp [f])
  · intro V
    let U := topAffine A
    have hV : V.1 ≤ f ⁻¹ᵁ U.1 := by simp [U]
    obtain ⟨k, hk⟩ := hg' U V hV
    obtain ⟨φ, hφ, hφX, eφ⟩ := affineProjFromTop_inv_comparison (Classical.choice E)
    let ψ := (polynomialSectionMap f (Classical.choice E) (Classical.choice D)).onPair hV
    refine ⟨ψ.comp φ, HomogeneousIdeal.irrelevant_le_map_comp hφ k, ?_, ?_⟩
    · intro i
      change ψ (φ (X i)) = _
      rw [hφX]
      exact (polynomialSectionMap_onPair f _ _ hV _).trans (MvPolynomial.map_X _ _)
    · have : IsIso U.1.ι := inferInstanceAs (IsIso (Scheme.topIso Z).hom)
      have : IsIso (H.ι.app U) := (H.isPullback U).isIso_snd_of_isIso
      have he : H.ι.app U ≫ e.inv.left = (affineProjFromTop (Classical.choice E)).inv := by
        change H.ι.app U ≫ inv (H.ι.app U) ≫ _ = _
        simp
      rw [← Category.assoc, hk, Category.assoc, he, eφ, Proj.map_comp]

private theorem relativeChartPullback {S : Scheme.{u}} {n : ℕ}
    {g : (projectiveSpace S n).left ⟶ (affineProj integerRing n).left}
    (h : IsPullback g (projectiveSpace S n).hom (affineProj integerRing n).hom (toIntegerBase S))
    (i : Fin (n + 1)) :
    let O := Proj.basicOpen (grading (integerRing.{u}) n) (X i)
    IsPullback ((g ∣_ O) ≫ (absoluteChartIso integerRing i).hom)
      ((g ⁻¹ᵁ O).ι ≫ (projectiveSpace S n).hom)
      (AffineSpace (ULift.{u} (CoordinateIndices i)) (Spec integerRing) ↘ Spec integerRing)
      (toIntegerBase S) := by
  let O := Proj.basicOpen (grading (integerRing.{u}) n) (X i)
  let e := absoluteChartIso (integerRing.{u}) i
  exact ((isPullback_morphismRestrict g O).paste_vert h).of_iso
    (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (by exact (Category.id_comp _).symm) (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
    (by change _ ≫ 𝟙 _ = e.hom ≫ _; rw [Category.comp_id]; exact (absoluteChartIso_over _ _).symm)
    (by change toIntegerBase S ≫ 𝟙 _ = 𝟙 _ ≫ toIntegerBase S; simp)

private def relativeChartIso {S : Scheme.{u}} {n : ℕ}
    {g : (projectiveSpace S n).left ⟶ (affineProj integerRing n).left}
    (h : IsPullback g (projectiveSpace S n).hom (affineProj integerRing n).hom (toIntegerBase S))
    (i : Fin (n + 1)) :
    (g ⁻¹ᵁ Proj.basicOpen (grading integerRing n) (X i)).toScheme ≅
      AffineSpace (ULift.{u} (CoordinateIndices i)) S :=
  (relativeChartPullback h i).isoIsPullback _ _
    (AffineSpace.isPullback_map (n := ULift.{u} (CoordinateIndices i)) (toIntegerBase S))

private theorem relativeChartIso_coord {S : Scheme.{u}} {n : ℕ}
    {g : (projectiveSpace S n).left ⟶ (affineProj integerRing n).left}
    (h : IsPullback g (projectiveSpace S n).hom (affineProj integerRing n).hom (toIntegerBase S))
    (i : Fin (n + 1)) (k : CoordinateIndices i) :
    let O := Proj.basicOpen (grading (integerRing.{u}) n) (X i)
    (g ⁻¹ᵁ O).topIso.hom ((relativeChartIso h i).hom.appTop (AffineSpace.coord S (ULift.up k))) =
      g.app O (affineRatioSection integerRing i k) := by
  let O := Proj.basicOpen (grading (integerRing.{u}) n) (X i)
  let e := absoluteChartIso (integerRing.{u}) i
  let f := toIntegerBase S
  have w : (relativeChartIso h i).hom ≫ AffineSpace.map _ f = (g ∣_ O) ≫ e.hom :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have w' := congrArg
    (fun q : (g ⁻¹ᵁ O).toScheme ⟶ AffineSpace (ULift.{u} (CoordinateIndices i)) (Spec integerRing) =>
      q.appTop (AffineSpace.coord (Spec integerRing) (ULift.up k))) w
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord] at w'
  rw [w']
  calc
    _ = (O.topIso.hom ≫ g.app O)
        (e.hom.appTop (AffineSpace.coord (Spec integerRing) (ULift.up k))) :=
      congrArg (fun b : Γ(O, ⊤) ⟶ Γ((projectiveSpace S n).left, g ⁻¹ᵁ O) =>
        b (e.hom.appTop (AffineSpace.coord (Spec integerRing) (ULift.up k)))) (restricted_appTop g O)
    _ = _ := by rw [CommRingCat.comp_apply, absoluteChartIso_coord]; rfl

private theorem affineRatio_overlap_inf (A : Type u) [CommRing A] {n : ℕ}
    (i j k : Fin (n + 1)) :
    let G := grading A n
    let P := Proj G
    let U := Proj.basicOpen G (X i)
    let V := Proj.basicOpen G (X j)
    P.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op (affineRatioSection A j k) *
      P.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op (affineRatioSection A i j) =
      P.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op (affineRatioSection A i k) := by
  let P := Proj (grading A n)
  let U := Proj.basicOpen (grading A n) (X i)
  let V := Proj.basicOpen (grading A n) (X j)
  let Goal (W : P.Opens) (hl : W ≤ U) (hr : W ≤ V) :=
    P.presheaf.map (homOfLE hr).op (affineRatioSection A j k) *
      P.presheaf.map (homOfLE hl).op (affineRatioSection A i j) =
      P.presheaf.map (homOfLE hl).op (affineRatioSection A i k)
  have tr (W : P.Opens) (hl : W ≤ U) (hr : W ≤ V) (e : W = U ⊓ V) :
      Goal W hl hr → Goal (U ⊓ V) inf_le_left inf_le_right := by
    subst W
    exact id
  exact tr _ _ _ (Proj.basicOpen_mul (grading A n) (X i) (X j)) (affineRatio_restrict A i j k)

private theorem affineRatio_pullback_overlap (A : Type u) [CommRing A] {n : ℕ}
    {P : Scheme.{u}} (g : P ⟶ Proj (grading A n)) (i j k : Fin (n + 1)) :
    let U := Proj.basicOpen (grading A n) (X i)
    let V := Proj.basicOpen (grading A n) (X j)
    let W := g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V
    P.presheaf.map (homOfLE (inf_le_right : W ≤ g ⁻¹ᵁ V)).op (g.app V (affineRatioSection A j k)) *
      P.presheaf.map (homOfLE (inf_le_left : W ≤ g ⁻¹ᵁ U)).op (g.app U (affineRatioSection A i j)) =
      P.presheaf.map (homOfLE (inf_le_left : W ≤ g ⁻¹ᵁ U)).op (g.app U (affineRatioSection A i k)) := by
  let U := Proj.basicOpen (grading A n) (X i)
  let V := Proj.basicOpen (grading A n) (X j)
  have nat {K N : (Proj (grading A n)).Opens} (v : K ≤ N) (s : Γ(Proj (grading A n), N)) :
      g.app K ((Proj (grading A n)).presheaf.map (homOfLE v).op s) =
        P.presheaf.map (homOfLE (g.preimage_mono v)).op (g.app N s) :=
    congrArg (fun q : Γ(Proj (grading A n), N) ⟶ Γ(P, g ⁻¹ᵁ K) => q s)
      (g.naturality (homOfLE v).op)
  change P.presheaf.map (homOfLE (g.preimage_mono (inf_le_right : U ⊓ V ≤ V))).op
      (g.app V (affineRatioSection A j k)) *
    P.presheaf.map (homOfLE (g.preimage_mono (inf_le_left : U ⊓ V ≤ U))).op
      (g.app U (affineRatioSection A i j)) =
    P.presheaf.map (homOfLE (g.preimage_mono (inf_le_left : U ⊓ V ≤ U))).op
      (g.app U (affineRatioSection A i k))
  rw [← nat (inf_le_right : U ⊓ V ≤ V), ← nat (inf_le_left : U ⊓ V ≤ U),
    ← nat (inf_le_left : U ⊓ V ≤ U), ← map_mul]
  exact congrArg (fun s => g.app (U ⊓ V) s) (affineRatio_overlap_inf A i j k)

theorem standardCharts : StandardChartsStatement.{u} := by
  intro S n
  let D := polynomialPieces S n
  let G := projectiveGluing S n D
  obtain ⟨g, hpb, hlocal⟩ := absoluteComparison S n D G
  let O (i : Fin (n + 1)) := Proj.basicOpen (grading (integerRing.{u}) n) (X i)
  let W (i : Fin (n + 1)) := g ⁻¹ᵁ O i
  let e (i : Fin (n + 1)) :=
    Classical.choice (affineModel S (ULift.{u} (CoordinateIndices i)))
  let e' (i : Fin (n + 1)) := (Over.forget S).mapIso (e i)
  let c (i k : Fin (n + 1)) := g.app (O i) (affineRatioSection integerRing i k)
  have hc (i : Fin (n + 1)) : c i i = 1 := by
    simp [c, affineRatioSection, affineRatioSelf]
  have hw (U : S.affineOpens) (i : Fin (n + 1)) :
      letI := (Classical.choice D).algebra.graded U.1
      G.ι.app U ⁻¹ᵁ W i = Proj.basicOpen ((Classical.choice D).algebra.grading U.1) (X i) := by
    obtain ⟨φ, hφ, hX, he⟩ := hlocal U
    change (G.ι.app U ≫ g) ⁻¹ᵁ O i = _
    rw [he]
    dsimp only [O]
    rw [Proj.map_preimage_basicOpen, hX]
  refine ⟨{
    pieces := D
    gluing := G
    opens := W
    cover := g.iSup_preimage_eq_top (polynomialCover integerRing n)
    affineIso := fun i => relativeChartIso hpb i ≪≫ (e' i).symm
    over := ?_
    coord := c
    self := hc
    affineCoordinates := ?_
    localOpen := hw
    localCoord := ?_
    overlapUnit := ?_
    overlap := affineRatio_pullback_overlap integerRing g }⟩
  · intro i
    change ((relativeChartIso hpb i).hom ≫ (e i).inv.left) ≫ _ = _
    rw [Category.assoc, Over.w (e i).inv]
    exact IsPullback.isoIsPullback_hom_snd _ _ _ _
  · intro i
    refine ⟨e' i, Over.w (e i).hom, fun k => ?_⟩
    change (W i).topIso.hom (((relativeChartIso hpb i).hom ≫ (e' i).inv ≫ (e' i).hom).appTop
      (AffineSpace.coord S (ULift.up k))) = _
    rw [Iso.inv_hom_id, Category.comp_id]
    exact relativeChartIso_coord hpb i k
  · intro U i k
    let B := (Classical.choice D).algebra
    let := B.graded U.1
    let V := Proj.basicOpen (B.grading U.1) (X i)
    let m := Proj.awayι (B.grading U.1) (X i) (isHomogeneous_X _ i) Nat.one_pos
    have hm : ⊤ ≤ m ⁻¹ᵁ V := fun x _ =>
      (Proj.opensRange_awayι (B.grading U.1) _ (isHomogeneous_X _ i) Nat.one_pos).le
        (show m x ∈ m.opensRange from ⟨x, rfl⟩)
    have hv : V ≤ G.ι.app U ⁻¹ᵁ W i := (hw U i).ge
    refine ⟨hm.trans (m.preimage_mono hv), ?_⟩
    have hg' : (G.ι.app U).appLE (W i) V hv (c i k) =
        fractionSection (G := B.grading U.1) (isHomogeneous_X _ i) (isHomogeneous_X _ k) := by
      obtain ⟨φ, hφ, hX, he⟩ := hlocal U
      have hφ' : V ≤ Proj.map φ hφ ⁻¹ᵁ O i := by
        dsimp only [O]
        rw [Proj.map_preimage_basicOpen, hX]
      change (G.ι.app U).appLE (W i) V hv (g.app (O i) (affineRatioSection integerRing i k)) = _
      have w := Scheme.Hom.comp_appLE (G.ι.app U) g (O i) V hv
      have w' := (appLE_of_hom_eq he hv hφ')
      exact (congrArg (fun q : Γ((affineProj integerRing n).left, O i) ⟶ _ =>
        q (affineRatioSection integerRing i k)) (w.symm.trans w')).trans
        (map_fractionSection φ hφ (isHomogeneous_X _ i) (isHomogeneous_X _ k)
          (hX i) (hX k) (isHomogeneous_X _ i) (isHomogeneous_X _ k) hφ')
    have w := Scheme.Hom.appLE_comp_appLE m (G.ι.app U) (W i) V ⊤ hv hm
    have w' := congrArg (fun q : Γ((projectiveSpace S n).left, W i) ⟶ _ => q (c i k)) w
    change (m ≫ G.ι.app U).appLE _ _ _ (c i k) = _
    exact w'.symm.trans ((congrArg (fun z => m.appLE V ⊤ hm z) hg').trans
      (awayι_appLE_fractionSection (isHomogeneous_X _ i) (isHomogeneous_X _ k) hm))
  · intro i j
    have h := affineRatio_pullback_overlap integerRing g i j i
    change _ * _ = (projectiveSpace S n).left.presheaf.map _ (c i i) at h
    rw [hc i, map_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact h⟩

end RelativeCharts

section ChartComparisons

open Specs.SchemeFoundations
open RelativeProj.QCGradedAlgebra

set_option backward.isDefEq.respectTransparency false

private theorem appLE_top_injective {X Y : Scheme.{u}} (m : X ⟶ Y) [IsOpenImmersion m]
    {U : Y.Opens} (eq : m.opensRange = U) (h : ⊤ ≤ m ⁻¹ᵁ U) :
    Function.Injective (m.appLE U ⊤ h) := by
  have e : m ''ᵁ (⊤ : X.Opens) = U := (m.image_top_eq_opensRange).trans eq
  have hi : m.appLE U ⊤ h = Y.presheaf.map (eqToHom e).op ≫ (m.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom']
    exact (Scheme.Hom.map_appLE _ _ _).symm
  have : IsIso (m.appLE U ⊤ h) := by rw [hi]; infer_instance
  exact (ConcreteCategory.bijective_of_isIso _).injective

private theorem chart_affineRatio {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
    (U : S.affineOpens) (i k : Fin (n + 1)) :
    let B := (Classical.choice C.pieces).algebra
    letI := B.graded U.1
    ∀ h : Proj.basicOpen (B.grading U.1) (X i) ≤ C.gluing.ι.app U ⁻¹ᵁ C.opens i,
      (C.gluing.ι.app U).appLE _ _ h (C.coord i k) =
        fractionSection (G := B.grading U.1) (isHomogeneous_X _ i) (isHomogeneous_X _ k) := by
  let B := (Classical.choice C.pieces).algebra
  let := B.graded U.1
  dsimp only
  intro h
  let O := Proj.basicOpen (B.grading U.1) (X i)
  let m := Proj.awayι (B.grading U.1) (X i) (isHomogeneous_X _ i) Nat.one_pos
  have range : m.opensRange = O := Proj.opensRange_awayι _ _ _ _
  have hm : ⊤ ≤ m ⁻¹ᵁ O := fun x _ => range.le (show m x ∈ m.opensRange from ⟨x, rfl⟩)
  have : IsOpenImmersion m := inferInstanceAs (IsOpenImmersion (Proj.awayι (B.grading U.1)
    (X i) (isHomogeneous_X _ i) Nat.one_pos))
  apply appLE_top_injective m range hm
  obtain ⟨h', eq⟩ := C.localCoord U i k
  calc
    _ = (localChartInclusion C.gluing U i).appLE _ _ h' (C.coord i k) :=
      congrArg (fun q : Γ((projectiveSpace S n).left, C.opens i) ⟶ _ => q (C.coord i k))
        (Scheme.Hom.appLE_comp_appLE m (C.gluing.ι.app U) _ _ _ h hm)
    _ = (Scheme.ΓSpecIso _).inv (localRatio (Classical.choice C.pieces) U i k) := eq
    _ = _ := (awayι_appLE_fractionSection (isHomogeneous_X _ i) (isHomogeneous_X _ k) hm).symm

private theorem gluing_chart_range {S : Scheme.{u}} {B : RelativeProj.QCGradedAlgebra S}
    {P : Over S} (G : RelativeProj.Gluing B P) (U : S.affineOpens) :
    Set.range (G.ι.app U) = (P.hom ⁻¹ᵁ U.1 : Set P.left) := by
  let e := (G.isPullback U).isoPullback
  have h := (G.isPullback U).isoPullback_hom_snd
  calc
    _ = Set.range (e.hom ≫ pullback.snd U.1.ι P.hom) :=
      congrArg (fun m : B.chart U ⟶ P.left => Set.range m) h.symm
    _ = Set.range (pullback.snd U.1.ι P.hom) := by
      change Set.range ((pullback.snd U.1.ι P.hom : _ → _) ∘ e.hom) = _
      have hs : Function.Surjective e.hom := e.hom.homeomorph.surjective
      rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ]
    _ = _ := by simpa using IsOpenImmersion.range_pullbackSnd U.1.ι P.hom

private theorem exists_affine_pair_point {S T : Scheme.{u}} (f : T ⟶ S)
    {B : RelativeProj.QCGradedAlgebra T} {P : Over T} (G : RelativeProj.Gluing B P) (x : P.left) :
    ∃ (U : S.affineOpens) (V : T.affineOpens), V.1 ≤ f ⁻¹ᵁ U.1 ∧ x ∈ Set.range (G.ι.app V) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (P.hom x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show P.hom x ∈ f ⁻¹ᵁ U from hxU) (f ⁻¹ᵁ U).isOpen
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hVU, (gluing_chart_range G ⟨V, hV⟩).ge hxV⟩

private theorem appLE_restrict_eq {X Y : Scheme.{u}} (g : X ⟶ Y)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ U)
    [IsOpenImmersion g] {s t : Γ(Y, U)}
    (e : g.appLE U V h s = g.appLE U V h t) :
    Y.presheaf.map (homOfLE ((g.image_mono h).trans (g.image_preimage_le U))).op s =
      Y.presheaf.map (homOfLE ((g.image_mono h).trans (g.image_preimage_le U))).op t := by
  have w := g.appLE_appIso_inv h
  exact (congrArg (fun q : Γ(Y, U) ⟶ Γ(Y, g ''ᵁ V) => q s) w).symm.trans
    ((congrArg (fun a => (g.appIso V).inv a) e).trans
      (congrArg (fun q : Γ(Y, U) ⟶ Γ(Y, g ''ᵁ V) => q t) w))

theorem baseChange :
    BaseChangeStatement.{u} := by
  intro S T f n C D
  let B := (Classical.choice C.pieces).algebra
  let E := (Classical.choice D.pieces).algebra
  let a := polynomialSectionMap f (Classical.choice C.pieces) (Classical.choice D.pieces)
  obtain ⟨g, ⟨hg, hpb⟩, _⟩ := polynomialProj_comparison f n C.pieces D.pieces C.gluing D.gluing
    (projectiveSpace_eq C.pieces) (projectiveSpace_eq D.pieces)
  refine ⟨a, g, fun _ _ => rfl, polynomialSectionMap_degreewise f _ _,
    polynomialSectionMap_tensor f _ _, hg, hpb, ?_⟩
  intro i
  have localPreimage (U : S.affineOpens) (V : T.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1) :
      D.gluing.ι.app V ⁻¹ᵁ (g ⁻¹ᵁ C.opens i) = D.gluing.ι.app V ⁻¹ᵁ D.opens i := by
    let := B.graded U.1
    let := E.graded V.1
    obtain ⟨k, hk⟩ := hg U V h
    have hx : a.onPair h (X i) = X i :=
      (polynomialSectionMap_onPair f _ _ h _).trans (MvPolynomial.map_X _ _)
    have h' := congrArg (fun m : E.chart V ⟶ (projectiveSpace S n).left => m ⁻¹ᵁ C.opens i) hk
    change D.gluing.ι.app V ⁻¹ᵁ (g ⁻¹ᵁ C.opens i) =
      Proj.map (a.onPair h) k ⁻¹ᵁ (C.gluing.ι.app U ⁻¹ᵁ C.opens i) at h'
    rw [C.localOpen, Proj.map_preimage_basicOpen, hx, ← D.localOpen] at h'
    exact h'
  have eq : D.opens i = g ⁻¹ᵁ C.opens i := by
    ext x
    obtain ⟨U, V, h, z, rfl⟩ := exists_affine_pair_point f D.gluing x
    exact SetLike.ext_iff.mp (localPreimage U V h).symm z
  refine ⟨eq, fun j => ?_⟩
  apply (projectiveSpace T n).left.IsSheaf.section_ext
  intro x hx
  obtain ⟨U, V, h, z, hz⟩ := exists_affine_pair_point f D.gluing x
  let := B.graded U.1
  let := E.graded V.1
  let m := D.gluing.ι.app V
  let O := Proj.basicOpen (E.grading V.1) (X i)
  let R := Proj.basicOpen (B.grading U.1) (X i)
  have : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (D.gluing.isPullback V) inferInstance
  have hD : O ≤ m ⁻¹ᵁ D.opens i := (D.localOpen V i).ge
  refine ⟨m ''ᵁ O, (m.image_mono hD).trans (m.image_preimage_le _), ⟨z, ?_, hz⟩, ?_⟩
  · change z ∈ Proj.basicOpen (E.grading V.1) (X i)
    rw [← D.localOpen V i]
    change m z ∈ D.opens i
    rwa [hz]
  apply appLE_restrict_eq m hD
  obtain ⟨k, hk⟩ := hg U V h
  have hx (j : Fin (n + 1)) : a.onPair h (X j) = X j :=
    (polynomialSectionMap_onPair f _ _ h _).trans (MvPolynomial.map_X _ _)
  have hφ : O ≤ Proj.map (a.onPair h) k ⁻¹ᵁ R := by
    change O ≤ Proj.map (a.onPair h) k ⁻¹ᵁ Proj.basicOpen (B.grading U.1) (X i)
    rw [Proj.map_preimage_basicOpen, hx]
  have hC : R ≤ C.gluing.ι.app U ⁻¹ᵁ C.opens i := (C.localOpen U i).ge
  calc
    _ = (m ≫ g).appLE (C.opens i) O (hD.trans (m.preimage_mono eq.le)) (C.coord i j) :=
      congrArg (fun q : Γ((projectiveSpace S n).left, C.opens i) ⟶ _ => q (C.coord i j))
        (Scheme.Hom.appLE_comp_appLE m g _ _ _ eq.le hD)
    _ = (Proj.map (a.onPair h) k ≫ C.gluing.ι.app U).appLE _ _
        (hφ.trans ((Proj.map (a.onPair h) k).preimage_mono hC)) (C.coord i j) :=
      congrArg (fun q : Γ((projectiveSpace S n).left, C.opens i) ⟶ _ => q (C.coord i j))
        (appLE_of_hom_eq hk _ _)
    _ = (Proj.map (a.onPair h) k).appLE _ _ hφ
        ((C.gluing.ι.app U).appLE _ _ hC (C.coord i j)) :=
      (congrArg (fun q : Γ((projectiveSpace S n).left, C.opens i) ⟶ _ => q (C.coord i j))
        (Scheme.Hom.appLE_comp_appLE (Proj.map (a.onPair h) k) (C.gluing.ι.app U) _ _ _ hC hφ)).symm
    _ = _ := by
      rw [chart_affineRatio C U i j hC, chart_affineRatio D V i j hD]
      exact map_fractionSection (a.onPair h) k (isHomogeneous_X _ i) (isHomogeneous_X _ j)
        (hx i) (hx j) (isHomogeneous_X _ i) (isHomogeneous_X _ j) hφ

private theorem fractionSection_unitOpen {A σ : Type u} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {G : ℕ → σ} [GradedRing G]
    {x y : A} (hx : x ∈ G 1) (hy : y ∈ G 1) :
    (Proj G).basicOpen (fractionSection hx hy) = Proj.basicOpen G x ⊓ Proj.basicOpen G y := by
  let m := Proj.awayι G x hx Nat.one_pos
  have range : m.opensRange = Proj.basicOpen G x := Proj.opensRange_awayι _ _ _ _
  have hm : ⊤ ≤ m ⁻¹ᵁ Proj.basicOpen G x := fun p _ =>
    range.le (show m p ∈ m.opensRange from ⟨p, rfl⟩)
  have he : m ⁻¹ᵁ (Proj G).basicOpen (fractionSection hx hy) = m ⁻¹ᵁ Proj.basicOpen G y := by
    have h := Scheme.basicOpen_appLE m (⊤ : (Spec (CommRingCat.of (Away G x))).Opens)
      (Proj.basicOpen G x) hm (fractionSection hx hy)
    rw [awayι_appLE_fractionSection hx hy, top_inf_eq, basicOpen_eq_of_affine] at h
    rw [← h, show m = Proj.awayι G x hx Nat.one_pos from rfl,
      Proj.awayι_preimage_basicOpen _ _ _ hy Nat.one_pos]
    congr 1
    apply HomogeneousLocalization.val_injective
    simp [Away.val_mk]
  ext p
  constructor
  · intro hp
    have hp' : p ∈ Proj.basicOpen G x := (Scheme.basicOpen_le (Proj G) (fractionSection hx hy)) hp
    obtain ⟨q, rfl⟩ : p ∈ m.opensRange := range.ge hp'
    exact ⟨hp', SetLike.ext_iff.mp he q |>.mp hp⟩
  · rintro ⟨hp, hp'⟩
    obtain ⟨q, rfl⟩ : p ∈ m.opensRange := range.ge hp
    exact SetLike.ext_iff.mp he q |>.mpr hp'

theorem standardCharts_overlapOpen {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
    (i j : Fin (n + 1)) :
    (projectiveSpace S n).left.basicOpen (C.coord i j) = C.opens i ⊓ C.opens j := by
  let B := (Classical.choice C.pieces).algebra
  ext x
  obtain ⟨_, U, _, z, rfl⟩ := exists_affine_pair_point (𝟙 S) C.gluing x
  let := B.graded U.1
  let m := C.gluing.ι.app U
  let O := Proj.basicOpen (B.grading U.1) (X i)
  have hm : O ≤ m ⁻¹ᵁ C.opens i := (C.localOpen U i).ge
  have e := Scheme.basicOpen_appLE m O (C.opens i) hm (C.coord i j)
  rw [chart_affineRatio C U i j hm] at e
  change (Proj (B.grading U.1)).basicOpen
    (fractionSection (isHomogeneous_X _ i) (isHomogeneous_X _ j)) =
      O ⊓ m ⁻¹ᵁ (projectiveSpace S n).left.basicOpen (C.coord i j) at e
  rw [fractionSection_unitOpen] at e
  have e' : m ⁻¹ᵁ C.opens i ⊓ m ⁻¹ᵁ C.opens j =
      m ⁻¹ᵁ (projectiveSpace S n).left.basicOpen (C.coord i j) :=
    ((congrArg₂ (· ⊓ ·) (C.localOpen U i) (C.localOpen U j)).trans e).trans
      (inf_eq_right.mpr ((m.preimage_mono
        (Scheme.basicOpen_le (projectiveSpace S n).left (C.coord i j))).trans
        (C.localOpen U i).le))
  exact (SetLike.ext_iff.mp e' z).symm

end ChartComparisons

section ProjectiveLine

open Specs.SchemeFoundations

set_option backward.isDefEq.respectTransparency false

private theorem isPushout_of_openCover_pair {P U V W : Scheme.{u}}
    {a : W ⟶ U} {b : W ⟶ V} {l : U ⟶ P} {r : V ⟶ P}
    [IsOpenImmersion l] [IsOpenImmersion r]
    (h : IsPullback a b l r) (cover : ∀ p : P, p ∈ Set.range l ∨ p ∈ Set.range r) :
    IsPushout a b l r := by
  let Obj : Bool → Scheme.{u} | false => U | true => V
  let j : (i : Bool) → Obj i ⟶ P | false => l | true => r
  let 𝒰 : P.OpenCover := Scheme.Cover.mkOfCovers Bool Obj j
    (by
      intro p
      rcases cover p with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨false, x, rfl⟩
      · exact ⟨true, x, rfl⟩)
    (by intro i; cases i <;> infer_instance)
  apply IsPushout.of_isColimit' h.toCommSq
  refine PushoutCocone.isColimitAux' _ fun s => ?_
  let k : (i : Bool) → 𝒰.X i ⟶ s.pt | false => s.inl | true => s.inr
  have hk (i j : Bool) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ k i = pullback.snd _ _ ≫ k j := by
    cases i <;> cases j
    · change pullback.fst l l ≫ s.inl = pullback.snd l l ≫ s.inl
      exact congrArg (fun m : pullback l l ⟶ U => m ≫ s.inl)
        ((cancel_mono l).mp pullback.condition)
    · change pullback.fst l r ≫ s.inl = pullback.snd l r ≫ s.inr
      rw [← cancel_epi h.isoPullback.hom, h.isoPullback_hom_fst_assoc, h.isoPullback_hom_snd_assoc]
      exact s.condition
    · change pullback.fst r l ≫ s.inr = pullback.snd r l ≫ s.inl
      rw [← cancel_epi h.flip.isoPullback.hom,
        h.flip.isoPullback_hom_fst_assoc, h.flip.isoPullback_hom_snd_assoc]
      exact s.condition.symm
    · change pullback.fst r r ≫ s.inr = pullback.snd r r ≫ s.inr
      exact congrArg (fun m : pullback r r ⟶ V => m ≫ s.inr)
        ((cancel_mono r).mp pullback.condition)
  refine ⟨𝒰.glueMorphisms k hk, 𝒰.ι_glueMorphisms k hk false, 𝒰.ι_glueMorphisms k hk true, ?_⟩
  intro m hl hr
  apply 𝒰.hom_ext m _
  intro i
  rw [𝒰.ι_glueMorphisms]
  cases i
  · exact hl
  · exact hr

private theorem lineIndex_ne (b : Bool) : lineIndex (!b) ≠ lineIndex b := by
  cases b <;> decide

private def lineVar (b : Bool) : CoordinateIndices (lineIndex b) :=
  ⟨lineIndex (!b), lineIndex_ne b⟩

private instance (b : Bool) : Unique (ULift.{u} (CoordinateIndices (lineIndex b))) where
  default := ⟨lineVar b⟩
  uniq z := by
    apply ULift.ext
    apply Subtype.ext
    obtain ⟨⟨j, hj⟩⟩ := z
    cases b <;> fin_cases j <;> simp_all [lineIndex, lineVar]
    all_goals exact hj (by decide)

private abbrev lineBase (k : Type u) [Field k] : GluedAffineLines.affineLine k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

private def lineToAffineSpace (k : Type u) [Field k] (b : Bool) :
    GluedAffineLines.affineLine k ≅ AffineSpace (ULift.{u} (CoordinateIndices (lineIndex b)))
      (Spec (CommRingCat.of k)) :=
  Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv k
    (ULift.{u} (CoordinateIndices (lineIndex b)))).toRingEquiv.toCommRingCatIso.op ≪≫
      (AffineSpace.SpecIso _ (CommRingCat.of k)).symm

private theorem lineToAffineSpace_over (k : Type u) [Field k] (b : Bool) :
    (lineToAffineSpace k b).hom ≫ AffineSpace (ULift.{u} (CoordinateIndices (lineIndex b)))
      (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k) = lineBase k := by
  simp only [lineToAffineSpace, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    AffineSpace.SpecIso_inv_over, Functor.mapIso_hom, Iso.op_hom, Quiver.Hom.unop_op, Scheme.Spec_map,
    ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of (Polynomial k) => Spec.map f)
  exact CommRingCat.hom_ext (RingHom.ext fun a => MvPolynomial.eval₂_C _ _ _)

private theorem lineToAffineSpace_coord (k : Type u) [Field k] (b : Bool) :
    (lineToAffineSpace k b).hom.appTop
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (lineVar b))) =
      (Scheme.ΓSpecIso _).inv (Polynomial.X : Polynomial k) := by
  let r := CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv k
    (ULift.{u} (CoordinateIndices (lineIndex b)))).toRingEquiv.toRingHom
  change (Spec.map r ≫ (AffineSpace.SpecIso _ (CommRingCat.of k)).inv).appTop
    (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (lineVar b))) = _
  rw [Scheme.Hom.comp_appTop]
  change (Spec.map r).appTop ((AffineSpace.SpecIso _ _).inv.appTop
    (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (lineVar b)))) = _
  rw [AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact congrArg ((Scheme.ΓSpecIso _).inv) (MvPolynomial.eval₂_X _ _ _)

private theorem lineChart_model (k : Type u) [Field k] (C : StandardCharts (Spec (CommRingCat.of k)) 1)
    (b : Bool) :
    ∃ a : GluedAffineLines.affineLine k ≅ (C.opens (lineIndex b)).toScheme,
      a.hom ≫ (C.opens (lineIndex b)).ι ≫ (projectiveSpace (Spec (CommRingCat.of k)) 1).hom =
        lineBase k ∧
      a.hom.appTop ((C.opens (lineIndex b)).topIso.inv (C.coord (lineIndex b) (lineIndex (!b)))) =
        (Scheme.ΓSpecIso _).inv Polynomial.X := by
  let Z := Spec (CommRingCat.of k)
  let O := C.opens (lineIndex b)
  obtain ⟨e, he, hec⟩ := C.affineCoordinates (lineIndex b)
  let e' := C.affineIso (lineIndex b) ≪≫ e
  have he' : e'.hom ≫ AffineSpace (ULift.{u} (CoordinateIndices (lineIndex b))) Z ↘ Z =
      O.ι ≫ (projectiveSpace Z 1).hom := by
    change ((C.affineIso _).hom ≫ e.hom) ≫ _ = _
    rw [Category.assoc, he, C.over]
  let a := lineToAffineSpace k b ≪≫ e'.symm
  refine ⟨a, ?_, ?_⟩
  · change ((lineToAffineSpace k b).hom ≫ e'.inv) ≫ O.ι ≫ (projectiveSpace Z 1).hom = _
    rw [← he', Category.assoc, Iso.inv_hom_id_assoc]
    exact lineToAffineSpace_over k b
  · have hec' := hec (lineVar b)
    change O.topIso.hom (e'.hom.appTop (AffineSpace.coord Z (ULift.up (lineVar b)))) =
      C.coord (lineIndex b) (lineIndex (!b)) at hec'
    rw [← hec']
    change a.hom.appTop (O.topIso.inv (O.topIso.hom
      (e'.hom.appTop (AffineSpace.coord Z (ULift.up (lineVar b)))))) = _
    rw [Iso.hom_inv_id_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    change (((lineToAffineSpace k b).hom ≫ e'.inv) ≫ e'.hom).appTop
      (AffineSpace.coord Z (ULift.up (lineVar b))) = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact lineToAffineSpace_coord k b

private theorem inclusion_appLE_top {X : Scheme.{u}} (O : X.Opens) :
    O.ι.appLE O ⊤ (by simp) = O.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  congr 1

private theorem lineChart_appLE {k : Type u} [Field k]
    (C : StandardCharts (Spec (CommRingCat.of k)) 1) (b : Bool)
    (a : GluedAffineLines.affineLine k ≅ (C.opens (lineIndex b)).toScheme)
    (ha : a.hom.appTop ((C.opens (lineIndex b)).topIso.inv (C.coord (lineIndex b) (lineIndex (!b)))) =
      (Scheme.ΓSpecIso _).inv Polynomial.X) :
    ∀ h : ⊤ ≤ (a.hom ≫ (C.opens (lineIndex b)).ι) ⁻¹ᵁ C.opens (lineIndex b),
      (a.hom ≫ (C.opens (lineIndex b)).ι).appLE _ _ h (C.coord (lineIndex b) (lineIndex (!b))) =
        (Scheme.ΓSpecIso _).inv Polynomial.X := by
  intro h
  let O := C.opens (lineIndex b)
  have w := Scheme.Hom.appLE_comp_appLE a.hom O.ι O ⊤ ⊤ (by simp) (by simp)
  have happ : a.hom.appLE ⊤ ⊤ (by simp) = a.hom.appTop := by
    unfold Scheme.Hom.appTop Scheme.Hom.appLE
    simp
  rw [inclusion_appLE_top, happ] at w
  exact (congrArg (fun r : Γ((projectiveSpace (Spec (CommRingCat.of k)) 1).left, O) ⟶ _ =>
    r (C.coord (lineIndex b) (lineIndex (!b)))) w.symm).trans ha

private theorem lineChart_oppPreimage {k : Type u} [Field k]
    (C : StandardCharts (Spec (CommRingCat.of k)) 1) (b : Bool)
    (a : GluedAffineLines.affineLine k ≅ (C.opens (lineIndex b)).toScheme)
    (ha : a.hom.appTop ((C.opens (lineIndex b)).topIso.inv (C.coord (lineIndex b) (lineIndex (!b)))) =
      (Scheme.ΓSpecIso _).inv Polynomial.X) :
    (a.hom ≫ (C.opens (lineIndex b)).ι) ⁻¹ᵁ C.opens (lineIndex (!b)) =
      GluedAffineLines.puncturedOpen k := by
  let O := C.opens (lineIndex b)
  let m := a.hom ≫ O.ι
  have hO : m ⁻¹ᵁ O = ⊤ := by simp [m]
  have w := Scheme.basicOpen_appLE m ⊤ O hO.ge (C.coord (lineIndex b) (lineIndex (!b)))
  rw [lineChart_appLE C b a ha, basicOpen_eq_of_affine, top_inf_eq,
    standardCharts_overlapOpen] at w
  change GluedAffineLines.puncturedOpen k = m ⁻¹ᵁ O ⊓ m ⁻¹ᵁ C.opens (lineIndex (!b)) at w
  rw [hO, top_inf_eq] at w
  exact w.symm

private theorem pullback_inverse_coordinates {k : Type u} [Field k]
    (C : StandardCharts (Spec (CommRingCat.of k)) 1)
    {X : Scheme.{u}} (m : X ⟶ (projectiveSpace (Spec (CommRingCat.of k)) 1).left)
    (h0 : ⊤ ≤ m ⁻¹ᵁ C.opens 0) (h1 : ⊤ ≤ m ⁻¹ᵁ C.opens 1) :
    m.appLE _ _ h1 (C.coord 1 0) * m.appLE _ _ h0 (C.coord 0 1) = 1 := by
  have e := C.overlap 0 1 0
  rw [C.self, map_one] at e
  let O := C.opens 0 ⊓ C.opens 1
  have h : ⊤ ≤ m ⁻¹ᵁ O := le_inf h0 h1
  have mapL (s : Γ((projectiveSpace (Spec (CommRingCat.of k)) 1).left, C.opens 0)) :
      m.appLE O ⊤ h ((projectiveSpace (Spec (CommRingCat.of k)) 1).left.presheaf.map
        (homOfLE (inf_le_left : O ≤ C.opens 0)).op s) =
        m.appLE _ _ h0 s :=
    congrArg (fun r : Γ((projectiveSpace (Spec (CommRingCat.of k)) 1).left, C.opens 0) ⟶ _ => r s)
      (Scheme.Hom.map_appLE m h _)
  have mapR (s : Γ((projectiveSpace (Spec (CommRingCat.of k)) 1).left, C.opens 1)) :
      m.appLE O ⊤ h ((projectiveSpace (Spec (CommRingCat.of k)) 1).left.presheaf.map
        (homOfLE (inf_le_right : O ≤ C.opens 1)).op s) =
        m.appLE _ _ h1 s :=
    congrArg (fun r : Γ((projectiveSpace (Spec (CommRingCat.of k)) 1).left, C.opens 1) ⟶ _ => r s)
      (Scheme.Hom.map_appLE m h _)
  have e' := congrArg (fun z => m.appLE O ⊤ h z) e
  rw [map_mul, map_one, mapR, mapL] at e'
  exact e'

private theorem line_hom_ext {k : Type u} [Field k] {X : Scheme.{u}}
    {m m' : X ⟶ GluedAffineLines.affineLine k} (base : m ≫ lineBase k = m' ≫ lineBase k)
    (coord : m.appTop ((Scheme.ΓSpecIso _).inv Polynomial.X) =
      m'.appTop ((Scheme.ΓSpecIso _).inv Polynomial.X)) :
    m = m' := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv ≫ m.appTop =
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv ≫ m'.appTop
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext' 
  · have h := congrArg (fun z : X ⟶ Spec (CommRingCat.of k) => z.appTop) base
    simp only [Scheme.Hom.comp_appTop, lineBase] at h
    have h' := congrArg (fun z : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(X, ⊤) =>
      (Scheme.ΓSpecIso _).inv ≫ z) h
    simp only [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality] at h'
    exact congrArg CommRingCat.Hom.hom h'
  · exact coord

private theorem puncture_coord (k : Type u) [Field k] :
    (GluedAffineLines.punctureInclusion k).appTop ((Scheme.ΓSpecIso _).inv Polynomial.X) =
      (Scheme.ΓSpecIso _).inv (LaurentPolynomial.T (R := k) 1) := by
  rw [show GluedAffineLines.punctureInclusion k = _ from
    SchemeFoundations.GluedAffineLines.puncture_inclusion_eq_spec_map k,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact congrArg ((Scheme.ΓSpecIso _).inv) Polynomial.toLaurent_X

private theorem inversionPuncture_coord (k : Type u) [Field k] :
    ((GluedAffineLines.overlapIso k .inversion).hom ≫ GluedAffineLines.punctureInclusion k).appTop
      ((Scheme.ΓSpecIso _).inv Polynomial.X) =
      (Scheme.ΓSpecIso _).inv (LaurentPolynomial.T (R := k) (-1)) := by
  rw [Scheme.Hom.comp_appTop]
  change (Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := k)).toRingEquiv.toRingHom)).appTop
    ((GluedAffineLines.punctureInclusion k).appTop ((Scheme.ΓSpecIso _).inv Polynomial.X)) = _
  rw [puncture_coord, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  exact congrArg ((Scheme.ΓSpecIso _).inv) (LaurentPolynomial.invert_T 1)

private theorem inversionPuncture_over (k : Type u) [Field k] :
    (GluedAffineLines.overlapIso k .inversion).hom ≫ GluedAffineLines.punctureInclusion k ≫ lineBase k =
      GluedAffineLines.punctureInclusion k ≫ lineBase k := by
  rw [show GluedAffineLines.punctureInclusion k = _ from
    SchemeFoundations.GluedAffineLines.puncture_inclusion_eq_spec_map k]
  change Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := k)).toRingEquiv.toRingHom) ≫
      Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  simp only [← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of (LaurentPolynomial k) => Spec.map f)
  apply CommRingCat.hom_ext
  ext a
  simp [Polynomial.toLaurent_C]

private theorem lineChart_coord_after {k : Type u} [Field k]
    (C : StandardCharts (Spec (CommRingCat.of k)) 1) (b : Bool)
    (a : GluedAffineLines.affineLine k ≅ (C.opens (lineIndex b)).toScheme)
    (ha : a.hom.appTop ((C.opens (lineIndex b)).topIso.inv (C.coord (lineIndex b) (lineIndex (!b)))) =
      (Scheme.ΓSpecIso _).inv Polynomial.X)
    {X : Scheme.{u}} (q : X ⟶ GluedAffineLines.affineLine k)
    {m : X ⟶ (projectiveSpace (Spec (CommRingCat.of k)) 1).left}
    (e : q ≫ (a.hom ≫ (C.opens (lineIndex b)).ι) = m)
    (h : ⊤ ≤ m ⁻¹ᵁ C.opens (lineIndex b)) :
    m.appLE _ _ h (C.coord (lineIndex b) (lineIndex (!b))) =
      q.appTop ((Scheme.ΓSpecIso _).inv Polynomial.X) := by
  subst m
  let j := a.hom ≫ (C.opens (lineIndex b)).ι
  have h' : ⊤ ≤ j ⁻¹ᵁ C.opens (lineIndex b) := by simp [j]
  have w := Scheme.Hom.appLE_comp_appLE q j (C.opens (lineIndex b)) ⊤ ⊤ h' (by simp)
  have hq : q.appLE ⊤ ⊤ (by simp) = q.appTop := by
    unfold Scheme.Hom.appLE Scheme.Hom.appTop
    simp
  rw [hq] at w
  exact (congrArg (fun r : Γ((projectiveSpace (Spec (CommRingCat.of k)) 1).left,
      C.opens (lineIndex b)) ⟶ _ => r (C.coord (lineIndex b) (lineIndex (!b)))) w.symm).trans
    (congrArg (fun z => q.appTop z) (lineChart_appLE C b a ha h'))

theorem projectiveLine : ProjectiveLineStatement.{u} := by
  intro k _ C
  let Z := Spec (CommRingCat.of k)
  let P := (projectiveSpace Z 1).left
  let p := (projectiveSpace Z 1).hom
  obtain ⟨a0, ha0, hc0⟩ := lineChart_model k C false
  obtain ⟨a1, ha1, hc1⟩ := lineChart_model k C true
  let l := a0.hom ≫ (C.opens 0).ι
  let r := a1.hom ≫ (C.opens 1).ι
  let t := GluedAffineLines.punctureInclusion k
  let u := (GluedAffineLines.overlapIso k .inversion).hom ≫ t
  have hl : l ≫ p = lineBase k := ha0
  have hr : r ≫ p = lineBase k := ha1
  have : IsOpenImmersion l := IsOpenImmersion.comp _ _
  have : IsOpenImmersion r := IsOpenImmersion.comp _ _
  have : IsOpenImmersion u := IsOpenImmersion.comp _ _
  have rl : l.opensRange = C.opens 0 := by simp [l, Scheme.Hom.opensRange_comp_of_isIso]
  have rr : r.opensRange = C.opens 1 := by simp [r, Scheme.Hom.opensRange_comp_of_isIso]
  have rt : t.opensRange = GluedAffineLines.puncturedOpen k := by
    exact TopologicalSpace.Opens.ext (SchemeFoundations.GluedAffineLines.puncture_range k)
  have ru : u.opensRange = GluedAffineLines.puncturedOpen k :=
    (Scheme.Hom.opensRange_comp_of_isIso _ _).trans rt
  have cl : l ⁻¹ᵁ C.opens 1 = GluedAffineLines.puncturedOpen k := lineChart_oppPreimage C false _ hc0
  have cr : r ⁻¹ᵁ C.opens 0 = GluedAffineLines.puncturedOpen k := lineChart_oppPreimage C true _ hc1
  let m := t ≫ l
  have h0 : ⊤ ≤ m ⁻¹ᵁ C.opens 0 := fun x _ =>
    rl.le (show l (t x) ∈ l.opensRange from ⟨_, rfl⟩)
  have h1 : ⊤ ≤ m ⁻¹ᵁ C.opens 1 := fun x _ =>
    cl.ge (rt.le (show t x ∈ t.opensRange from ⟨_, rfl⟩))
  have hR : Set.range m ⊆ Set.range (C.opens 1).ι := by
    rintro y ⟨x, rfl⟩
    exact ⟨⟨m x, h1 trivial⟩, rfl⟩
  let lift := IsOpenImmersion.lift (C.opens 1).ι m hR
  let v := lift ≫ a1.inv
  have hv : v ≫ r = m := by
    simp [v, r, lift, Category.assoc]
  have hvbase : v ≫ lineBase k = u ≫ lineBase k := by
    calc
      _ = (v ≫ r) ≫ p :=
        (congrArg (fun y => v ≫ y) hr.symm).trans (Category.assoc v r p).symm
      _ = t ≫ lineBase k := (congrArg (fun y => y ≫ p) hv).trans
        ((Category.assoc t l p).trans (congrArg (fun y => t ≫ y) hl))
      _ = _ := by simpa only [u, Category.assoc] using (inversionPuncture_over k).symm
  have hvcoord : v.appTop ((Scheme.ΓSpecIso _).inv Polynomial.X) =
      u.appTop ((Scheme.ΓSpecIso _).inv Polynomial.X) := by
    rw [inversionPuncture_coord]
    have h := pullback_inverse_coordinates C m h0 h1
    have hlc : m.appLE (C.opens 0) ⊤ h0 (C.coord 0 1) =
        t.appTop ((Scheme.ΓSpecIso _).inv Polynomial.X) :=
      lineChart_coord_after C false a0 hc0 t rfl h0
    have hrc : m.appLE (C.opens 1) ⊤ h1 (C.coord 1 0) =
        v.appTop ((Scheme.ΓSpecIso _).inv Polynomial.X) :=
      lineChart_coord_after C true a1 hc1 v hv h1
    rw [hlc, puncture_coord, hrc] at h
    let x := v.appTop ((Scheme.ΓSpecIso _).inv Polynomial.X)
    let T (z : ℤ) := (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv (LaurentPolynomial.T z)
    have hinv : T 1 * T (-1) = 1 := by
      dsimp [T]
      rw [← map_mul, ← LaurentPolynomial.T_add]
      norm_num [LaurentPolynomial.T_zero]
    change x = T (-1)
    change x * T 1 = 1 at h
    calc
      _ = x * T 1 * T (-1) := by rw [mul_assoc, hinv, mul_one]
      _ = _ := by rw [h, one_mul]
  have eq : t ≫ l = u ≫ r := hv.symm.trans (congrArg (fun v => v ≫ r) (line_hom_ext hvbase hvcoord))
  have hp : IsPullback t u l r := IsOpenImmersion.isPullback _ _ _ _ eq.symm
    (by rw [rl, cr, ru])
  have hcover (x : P) : x ∈ Set.range l ∨ x ∈ Set.range r := by
    have hx : x ∈ ⨆ i : Fin 2, C.opens i := C.cover.ge trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    fin_cases i
    · exact .inl (rl.ge hi)
    · exact .inr (rr.ge hi)
  let h := SchemeFoundations.GluedAffineLines.gluing_is_pushout k .inversion
  let h' := isPushout_of_openCover_pair hp hcover
  let e := h.isoIsPushout _ _ h'
  refine ⟨e, fun b => ?_⟩
  cases b
  · exact ⟨a0, (IsPushout.inl_isoIsPushout_hom _ _ h h').symm, ha0, hc0⟩
  · exact ⟨a1, (IsPushout.inr_isoIsPushout_hom _ _ h h').symm, ha1, hc1⟩

end ProjectiveLine

theorem projectiveLine_reciprocal : ProjectiveLineReciprocalStatement.{u} := by
  intro S C
  simpa only [C.self 0, map_one] using C.overlap 0 1 0

/-- The ordered list of the remaining projective coordinates has length the projective dimension. -/
def coordinateIndicesEquiv {n : ℕ} (i : Fin (n + 1)) : Fin n ≃ CoordinateIndices i :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, i.succAbove_ne j⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h), fun j => by
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨a, Subtype.ext ha⟩⟩

/-- Each coordinate chart, reindexed in the natural order, is affine n-space over the base. -/
theorem standardChartDimension {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n)
    (i : Fin (n + 1)) :
    Nonempty (Over.mk ((C.opens i).ι ≫ (projectiveSpace S n).hom) ≅
      affineSpace S (ULift.{u} (Fin n))) := by
  let j : ULift.{u} (Fin n) ≃ ULift.{u} (CoordinateIndices i) :=
    Equiv.ulift.trans ((coordinateIndicesEquiv i).trans Equiv.ulift.symm)
  let a : AffineSpace (ULift.{u} (CoordinateIndices i)) S ≅ AffineSpace (ULift.{u} (Fin n)) S :=
    { hom := AffineSpace.reindex j S
      inv := AffineSpace.reindex j.symm S
      hom_inv_id := by
        apply AffineSpace.hom_ext
        · simp
        · intro x
          rw [Scheme.Hom.comp_appTop]
          change (AffineSpace.reindex j S).appTop
              ((AffineSpace.reindex j.symm S).appTop (AffineSpace.coord S x)) = _
          rw [AffineSpace.reindex_appTop_coord, AffineSpace.reindex_appTop_coord,
            Equiv.apply_symm_apply, Scheme.Hom.id_appTop, CommRingCat.id_apply]
      inv_hom_id := by
        apply AffineSpace.hom_ext
        · simp
        · intro x
          rw [Scheme.Hom.comp_appTop]
          change (AffineSpace.reindex j.symm S).appTop
              ((AffineSpace.reindex j S).appTop (AffineSpace.coord S x)) = _
          rw [AffineSpace.reindex_appTop_coord, AffineSpace.reindex_appTop_coord,
            Equiv.symm_apply_apply, Scheme.Hom.id_appTop, CommRingCat.id_apply] }
  obtain ⟨e⟩ := affineModel S (ULift.{u} (CoordinateIndices i))
  obtain ⟨f⟩ := affineModel S (ULift.{u} (Fin n))
  let ar : Over.mk (AffineSpace (ULift.{u} (CoordinateIndices i)) S ↘ S) ≅
      Over.mk (AffineSpace (ULift.{u} (Fin n)) S ↘ S) :=
    Over.isoMk a (AffineSpace.reindex_over j S)
  exact ⟨Over.isoMk (C.affineIso i) (C.over i) ≪≫ e ≪≫ ar ≪≫ f.symm⟩

def projectiveSpace : ProjectiveSpaceType.{u} :=
  Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace

def affineSpace : AffineSpaceType.{u} :=
  Specs.SchemeFoundations.RelativeProjectiveSpace.affineSpace

end

end SchemeFoundations.RelativeProjectiveSpace
