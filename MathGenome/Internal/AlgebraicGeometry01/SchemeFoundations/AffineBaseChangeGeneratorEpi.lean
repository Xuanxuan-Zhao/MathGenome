import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineBaseChangeGeneratorEpi
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.AffineBaseChangeGeneratorEpi

open Specs.SchemeFoundations.AffineBaseChangeTensorSections (baseSection)
open Specs.SchemeFoundations.AffineModuleOperations (QC inclusion chart sectionsOn)
open SchemeFoundations.AffineModuleOperations (affineEquivalence chart_sections affine_chart_formulas)
open SchemeFoundations.AffineBaseChangeTensorSections (baseChangeSections)

private theorem epi_of_affine_sections_surjective {X : Scheme.{u}} {M N : X.Modules}
    (k : M ⟶ N) (hk : ∀ {U : X.Opens}, IsAffineOpen U → Function.Surjective (k.app U)) :
    Epi k := by
  constructor
  intro P a b hab
  have hAffine (V : X.Opens) (hV : IsAffineOpen V) : a.app V = b.app V := by
    ext y
    obtain ⟨x, rfl⟩ := hk hV y
    exact ConcreteCategory.congr_hom (congrArg (fun l : M ⟶ P => l.app V) hab) x
  apply Scheme.Modules.hom_ext
  intro U
  obtain ⟨𝒱, h𝒱, hU⟩ := Opens.isBasis_iff_cover.mp X.isBasis_affineOpens U
  let V (i : 𝒱) : X.Opens := i
  let incl (i : 𝒱) : V i ⟶ U := homOfLE (hU ▸ le_sSup i.property)
  ext x
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨P.presheaf, P.isSheaf⟩ V U incl
  · rw [sSup_eq_iSup'] at hU
    exact hU.le
  · intro i
    change P.presheaf.map (incl i).op (a.app U x) =
      P.presheaf.map (incl i).op (b.app U x)
    have ha := ConcreteCategory.congr_hom (a.mapPresheaf.naturality (incl i).op) x
    have hb := ConcreteCategory.congr_hom (b.mapPresheaf.naturality (incl i).op) x
    exact ha.symm.trans ((ConcreteCategory.congr_hom (hAffine (V i) (h𝒱 i.property)) _).trans hb)

private theorem affine_sections_surjective {Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) {M G : Y.Modules} (r : M ⟶ G) [Epi r]
    (hM : ((chart hV).obj M).IsQuasicoherent)
    (hG : ((chart hV).obj G).IsQuasicoherent) :
    Function.Surjective (r.app V) := by
  let R := Γ(Y, V)
  let M' : QC R := ⟨(chart hV).obj M, hM⟩
  let G' : QC R := ⟨(chart hV).obj G, hG⟩
  let r' : M' ⟶ G' := ObjectProperty.homMk ((chart hV).map r)
  have : (inclusion R).Faithful := ObjectProperty.faithful_ι _
  have : Epi r' := Functor.epi_of_epi_map (inclusion R) (f := r')
    (show Epi ((chart hV).map r) from inferInstance)
  obtain ⟨e, _⟩ := chart_sections hV
  have : Epi ((chart hV ⋙ moduleSpecΓFunctor).map r) :=
    show Epi ((affineEquivalence R).inverse.map r') from inferInstance
  have hr : Epi ((sectionsOn Y V).map r) :=
    epi_of_epi_fac (e.hom.naturality r).symm
  exact (ModuleCat.epi_iff_surjective ((sectionsOn Y V).map r)).1 hr

private theorem tensor_mem_of_generators {A B N P : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup N] [Module A N]
    [AddCommGroup P] (s : Set B) (hs : AddSubgroup.closure s = ⊤)
    (L : B ⊗[A] N →+ P) (H : AddSubgroup P)
    (h : ∀ b ∈ s, ∀ x : N, L (b ⊗ₜ[A] x) ∈ H) :
    ∀ z, L z ∈ H := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => rw [map_add]; exact H.add_mem hz hw
  | tmul b x =>
    let l := L.comp ((TensorProduct.mk A B N).flip x).toAddMonoidHom
    have hle : AddSubgroup.closure s ≤ H.comap l :=
      (AddSubgroup.closure_le _).2 (fun b hb => h b hb x)
    exact hle (hs.symm ▸ AddSubgroup.mem_top b)

set_option backward.isDefEq.respectTransparency false in
theorem affineBaseChangeGeneratorEpi :
    Specs.SchemeFoundations.AffineBaseChangeGeneratorEpi.GeneratorEpi.{u} := by
  intro A B X Y f p g φ sq F G hF hG r hr J b hb j hj
  let : IsAffineHom p := MorphismProperty.of_isPullback sq.flip
    (show IsAffineHom (Spec.map φ) from inferInstance)
  let D (m : ℕ) := ∐ (fun _ : J m => F)
  let k : (∐ D) ⟶ (pushforward p).obj G := Sigma.desc (fun m => Sigma.desc (j m))
  apply epi_of_affine_sections_surjective k
  intro U hU
  let V := p ⁻¹ᵁ U
  let hV := hU.preimage p
  obtain ⟨⟨c, _⟩, _⟩ := affine_chart_formulas p hU
  let F' : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory := ⟨F, hF⟩
  have hPull : ((chart hV).obj ((Scheme.Modules.pullback p).obj F)).IsQuasicoherent := by
    refine (SheafOfModules.isQuasicoherent (Spec Γ(Y, V)).ringCatSheaf).prop_of_iso
      (c.app F').symm ?_
    change (tilde ((ModuleCat.extendScalars (p.app U).hom).obj
      ((sectionsOn X U).obj F))).IsQuasicoherent
    infer_instance
  let : G.IsQuasicoherent := hG
  have hrV := affine_sections_surjective hV r hPull inferInstance
  let N := (sectionsOn X U).obj F
  let : Module A N := Module.compHom N (baseSection f U).hom
  let : Algebra A B := φ.hom.toAlgebra
  obtain ⟨e, he⟩ := baseChangeSections sq hU F hF
  let L : B ⊗[A] N →+ Γ(G, V) := (r.app V).hom.comp e.symm.toAddMonoidHom
  let H : AddSubgroup Γ(G, V) := (k.app U).hom.range
  have hGen (m : ℕ) (a : J m) (x : N) : L (b m a ⊗ₜ[A] x) ∈ H := by
    let i : F ⟶ ∐ D := Sigma.ι (fun _ : J m => F) a ≫ Sigma.ι D m
    have hi : i ≫ k = j m a := by
      simp [i, k, D, Category.assoc]
    refine ⟨i.app U x, ?_⟩
    change k.app U (i.app U x) = r.app V (e.symm (b m a ⊗ₜ[A] x))
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, hi, hj m a hU]
    rw [← he (b m a) x, AddEquiv.symm_apply_apply, Hom.app_smul]
  have hAll := tensor_mem_of_generators _ hb L H (by
    rintro _ ⟨⟨m, a⟩, rfl⟩ x
    exact hGen m a x)
  intro y
  obtain ⟨z, hz⟩ := hrV y
  have hzH := hAll (e z)
  change r.app V (e.symm (e z)) ∈ H at hzH
  rw [AddEquiv.symm_apply_apply, hz] at hzH
  exact hzH

end SchemeFoundations.AffineBaseChangeGeneratorEpi
