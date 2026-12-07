import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PolynomialTensorSheafCoproduct
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.Data.Finsupp.ToDFinsupp

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry DirectSum TensorProduct

universe u

namespace SchemeFoundations.PolynomialTensorSheafCoproduct

open Specs.SchemeFoundations.AffineModuleOperations (chart sectionsOn)

private def adjointCoproduct {C D J : Type*} [Category* C] [Category* D]
    [HasCoproductsOfShape J C] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [L.Full] [L.Faithful] {F : J → D} {M : D} (ι : ∀ j, F j ⟶ M)
    (hc : IsColimit (Cofan.mk M ι)) (hF : ∀ j, IsIso (adj.counit.app (F j))) :
    IsColimit (Cofan.mk (R.obj M) (fun j => R.map (ι j))) := by
  letI := adj.isLeftAdjoint
  let F' := fun j => R.obj (F j)
  let c : Cofan F' := Cofan.mk (∐ F') (Sigma.ι F')
  let hc' : IsColimit c := coproductIsCoproduct _
  let h₁ := isColimitCofanMkObjOfIsColimit L F' (Sigma.ι F') hc'
  let c₂ : Cofan (fun j => L.obj (F' j)) :=
    Cofan.mk M (fun j => adj.counit.app (F j) ≫ ι j)
  let h₂ : IsColimit c₂ := Cofan.IsColimit.mk _
    (fun s => hc.desc (Cofan.mk s.pt (fun j => inv (adj.counit.app (F j)) ≫ s.inj j)))
    (fun s j => by
      change (adj.counit.app (F j) ≫ ι j) ≫ _ = s.inj j
      rw [Category.assoc]
      erw [hc.fac _ ⟨j⟩]
      simp)
    (fun s m hm => Cofan.IsColimit.hom_ext hc _ _ (fun j => by
      have hj := hm j
      change (adj.counit.app (F j) ≫ ι j) ≫ m = s.inj j at hj
      erw [hc.fac _ ⟨j⟩]
      change ι j ≫ m = inv (adj.counit.app (F j)) ≫ s.inj j
      rw [← hj]
      simp))
  let e := h₁.coconePointUniqueUpToIso h₂
  let eu := asIso (adj.unit.app (∐ F'))
  let er := eu ≪≫ R.mapIso e
  refine hc'.ofIsoColimit (Cofan.ext er ?_)
  intro j
  change Sigma.ι F' j ≫ adj.unit.app (∐ F') ≫ R.map e.hom = R.map (ι j)
  have hn := adj.unit.naturality (Sigma.ι F' j)
  change Sigma.ι F' j ≫ adj.unit.app (∐ F') =
    adj.unit.app (F' j) ≫ R.map (L.map (Sigma.ι F' j)) at hn
  have he := h₁.comp_coconePointUniqueUpToIso_hom h₂ ⟨j⟩
  change L.map (Sigma.ι F' j) ≫ e.hom = adj.counit.app (F j) ≫ ι j at he
  rw [← Category.assoc, hn, Category.assoc, ← R.map_comp, he]
  change adj.unit.app (R.obj (F j)) ≫ R.map (adj.counit.app (F j) ≫ ι j) = _
  simp only [R.map_comp, ← Category.assoc, adj.right_triangle_components]
  exact Category.id_comp _


set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on an affine open preserves coproducts of quasi-coherent sheaves. -/
def affineCoproductSections {X : Scheme.{u}} {J : Type}
    {U : X.Opens} (hU : IsAffineOpen U) {M : J → X.Modules} {N : X.Modules}
    (ι : ∀ j, M j ⟶ N) (hι : IsColimit (Cofan.mk N ι))
    (hM : ∀ j, (M j).IsQuasicoherent) :
    IsColimit (Cofan.mk ((sectionsOn X U).obj N) (fun j => (sectionsOn X U).map (ι j))) := by
  let E := chart hU
  let H := moduleSpecΓFunctor (R := Γ(X, U))
  let h₁ := isColimitCofanMkObjOfIsColimit E M ι hι
  let h₂ := adjointCoproduct (tilde.adjunction (R := Γ(X, U)))
    (fun j => E.map (ι j)) h₁ (fun j => by
      let : (M j).IsQuasicoherent := hM j
      exact inferInstanceAs (IsIso ((E.obj (M j)).fromTildeΓ)))
  let e' : E ⋙ H ≅ sectionsOn X U := (SchemeFoundations.AffineModuleOperations.chart_sections hU).choose
  apply (isColimitMapCoconeCofanMkEquiv _ _ _).toFun
  exact IsColimit.mapCoconeEquiv e'
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm h₂)


theorem affineCoproductSections_nonempty :
    Specs.SchemeFoundations.PolynomialTensorSheafCoproduct.affineCoproductSections.{u} := by
  intro X J U hU M N ι hι hM
  exact ⟨affineCoproductSections hU ι hι hM⟩

private def polynomialTensorDirectSum (A M : Type u) [CommRing A] [AddCommGroup M]
    [Module A M] : (Polynomial A ⊗[A] M) ≃+ (⨁ _ : ℕ, M) := by
  classical
  exact (PolynomialModule.polynomialTensorProductLEquivPolynomialModule A M).toAddEquiv.trans
    ((PolynomialModule.coeffAddEquiv (R := A) (M := M)).trans finsuppAddEquivDFinsupp)

private lemma polynomialTensorDirectSum_monomial (A M : Type u) [CommRing A] [AddCommGroup M]
    [Module A M] (m : ℕ) (x : M) :
    polynomialTensorDirectSum A M (Polynomial.monomial m 1 ⊗ₜ[A] x) =
      DirectSum.of (fun _ : ℕ => M) m x := by
  classical
  have h :
      PolynomialModule.polynomialTensorProductLEquivPolynomialModule A M
        (Polynomial.monomial m 1 ⊗ₜ[A] x) = PolynomialModule.lsingle A m x := by
    change LinearMap.liftBaseChange (Polynomial A)
      (PolynomialModule.lsingle A (M := M) 0) (Polynomial.monomial m 1 ⊗ₜ[A] x) = _
    simp [LinearMap.liftBaseChange_tmul,
      PolynomialModule.monomial_smul_lsingle]
  change Finsupp.toDFinsupp (PolynomialModule.coeff
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule A M
      (Polynomial.monomial m 1 ⊗ₜ[A] x))) = _
  rw [h]
  have hc : (PolynomialModule.lsingle A m x).coeff = Finsupp.single m x := rfl
  rw [hc, Finsupp.toDFinsupp_single]
  rfl

private lemma isIso_of_affineSections {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ (U : X.Opens), IsAffineOpen U → IsIso (φ.app U)) : IsIso φ := by
  have hB : Opens.IsBasis (Set.range ((↑) : X.affineOpens → X.Opens)) := by
    rw [Subtype.range_coe_subtype]
    exact X.isBasis_affineOpens
  let M' : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  let N' : TopCat.Sheaf AddCommGrpCat X := ⟨N.presheaf, N.isSheaf⟩
  let φ' : M' ⟶ N' := ⟨φ.mapPresheaf⟩
  have : IsIso φ' := TopCat.Sheaf.isIso_iff_isIso_basis hB (fun U => h U.val U.property)
  have : IsIso ((Scheme.Modules.toPresheaf X).map φ) :=
    inferInstanceAs (IsIso ((TopCat.Sheaf.forget AddCommGrpCat X).map φ'))
  exact isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)

set_option backward.isDefEq.respectTransparency false in
theorem polynomialCoproductOfAffineSections :
    Specs.SchemeFoundations.PolynomialTensorSheafCoproduct.polynomialCoproductOfAffineSections.{u} := by
  classical
  intro A X f F N d hF h
  let D : ℕ → X.Modules := fun _ => F
  let φ : (∐ D) ⟶ N := Sigma.desc d
  have hφ (m : ℕ) : Sigma.ι D m ≫ φ = d m := Sigma.ι_comp_desc d m
  have : IsIso φ := by
    apply isIso_of_affineSections
    intro U hU
    let S := sectionsOn X U
    let M := S.obj F
    let : Module A M :=
      Module.compHom M ((Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ U le_top).hom
    obtain ⟨e, he⟩ := h U hU
    let c := affineCoproductSections hU (Sigma.ι D) (coproductIsCoproduct D) (fun _ => hF)
    let c₀ := ModuleCat.coproductCoconeIsColimit (fun _ : ℕ => M)
    let i := c₀.coconePointUniqueUpToIso c
    let E := e.trans (polynomialTensorDirectSum A M)
    have hcompare : E.toAddMonoidHom.comp
        (((S.map φ).hom.comp i.hom.hom).toAddMonoidHom) = AddMonoidHom.id _ := by
      apply DirectSum.addHom_ext
      intro m x
      have hi := c₀.comp_coconePointUniqueUpToIso_hom c ⟨m⟩
      have hi' : i.hom (DirectSum.of (fun _ : ℕ => M) m x) = S.map (Sigma.ι D m) x :=
        congrArg (fun t : M ⟶ S.obj (∐ D) => t x) hi
      change E (S.map φ (i.hom (DirectSum.of (fun _ : ℕ => M) m x))) = _
      rw [hi']
      have hm := congrArg (fun t : M ⟶ S.obj N => t x) ((S.map_comp _ _).symm.trans
        (congrArg (fun t => S.map t) (hφ m)))
      change S.map φ (S.map (Sigma.ι D m) x) = (d m).app U x at hm
      rw [hm]
      change polynomialTensorDirectSum A M (e ((d m).app U x)) = _
      rw [he m x, polynomialTensorDirectSum_monomial]
      rfl
    have hE : (E ∘ S.map φ) ∘ i.hom = id :=
      funext (DFunLike.congr_fun hcompare)
    have hb : Function.Bijective ((E ∘ S.map φ) ∘ i.hom) := by
      rw [hE]
      exact Function.bijective_id
    have hb' := (Function.Bijective.of_comp_iff (E ∘ S.map φ)
      (ConcreteCategory.bijective_of_isIso i.hom)).mp hb
    exact (ConcreteCategory.isIso_iff_bijective (f := φ.app U)).mpr
      ((E.bijective.of_comp_iff' (S.map φ)).mp hb')
  exact ⟨(coproductIsCoproduct D).ofIsoColimit (Cofan.ext (asIso φ) hφ)⟩

end SchemeFoundations.PolynomialTensorSheafCoproduct
