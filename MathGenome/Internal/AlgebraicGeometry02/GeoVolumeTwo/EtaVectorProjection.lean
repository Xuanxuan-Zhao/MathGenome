import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaVectorProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSumSections
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup Category Functor.LaxMonoidal
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.EtaVectorProjection
open GeoVolumeTwo.EtaCup
open private constMonoidal from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

section
variable {C : Type*} [Category* C] {ι : Type*} {A B P Q : C}

private def changeSummand (e : A ⟶ B) [IsIso e] (f : ι → (B ⟶ P))
    (h : IsColimit (Cofan.mk (f := fun _ : ι => B) P f)) :
    IsColimit (Cofan.mk (f := fun _ : ι => A) P fun i => e ≫ f i) := by
  refine Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc h (fun i => inv e ≫ s.inj i)) ?_ ?_
  · intro s i
    simp only [cofan_mk_inj, assoc]
    erw [Cofan.IsColimit.fac h]
    simp
  · intro s m hm
    apply Cofan.IsColimit.hom_ext h
    intro i
    rw [Cofan.IsColimit.fac, ← hm i]
    simp

private lemma compare (f : ι → (A ⟶ P)) (g : ι → (A ⟶ Q))
    (h : IsColimit (Cofan.mk (f := fun _ : ι => A) P f))
    (k : IsColimit (Cofan.mk (f := fun _ : ι => A) Q g))
    (m : P ⟶ Q) (w : ∀ i, f i ≫ m = g i) : IsIso m := by
  have eq : m = (h.coconePointUniqueUpToIso k).hom := by
    apply Cofan.IsColimit.hom_ext h
    intro i
    exact (w i).trans (h.fac (Cofan.mk (f := fun _ : ι => A) Q g) ⟨i⟩).symm
  rw [eq]
  infer_instance
end

private lemma basisSum (R : Type u) [Field R] (M : ModuleCat.{u} R) :
    ∃ (ι : Type u) (f : ι → (𝟙_ (ModuleCat.{u} R) ⟶ M)),
      Nonempty (IsColimit (Cofan.mk (f := fun _ : ι => 𝟙_ (ModuleCat.{u} R)) M f)) := by
  let b := Module.Free.chooseBasis R M
  let f : Module.Free.ChooseBasisIndex R M → (ModuleCat.of R R ⟶ M) :=
    fun i => ModuleCat.ofHom (LinearMap.id.smulRight (b i))
  refine ⟨_, f, ⟨?_⟩⟩
  refine Cofan.IsColimit.mk _ (fun s => ModuleCat.ofHom
    (b.constr R (fun i => (s.inj i).hom (1 : R)))) ?_ ?_
  · intro s i
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (b.constr R (fun j => (s.inj j).hom (1 : R))) ((1 : R) • b i) = _
    rw [one_smul, Module.Basis.constr_basis]
    rfl
  · intro s m hm
    apply ModuleCat.hom_ext
    apply b.ext
    intro i
    rw [ModuleCat.hom_ofHom, Module.Basis.constr_basis]
    have hi := ConcreteCategory.congr_hom (hm i) (1 : R)
    change m.hom ((1 : R) • b i) = _ at hi
    rwa [one_smul] at hi

section
variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {H : D ⥤ C} [F.Monoidal] (a : F ⊣ H)

/-- On one basis vector the transpose is the section map of the corresponding
 inclusion. Naturality of the counit and the left unit law fix the normalization. -/
private lemma component {M : C} (f : 𝟙_ C ⟶ M) (J : D) :
    ((λ_ (H.obj J)).inv ≫ f ▷ H.obj J) ≫
      a.homEquiv _ _ (inv (μ F M (H.obj J)) ≫ F.obj M ◁ a.counit.app J) =
    H.map (((λ_ J).inv ≫ ε F ▷ J) ≫ F.map f ▷ J) := by
  apply (a.homEquiv _ _).symm.injective
  rw [a.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    a.homEquiv_counit, ← Functor.comp_map H F]
  erw [a.counit.naturality (((λ_ J).inv ≫ ε F ▷ J) ≫ F.map f ▷ J)]
  simp only [Functor.id_map, Functor.map_comp, ← left_unitality_inv, assoc, Functor.Monoidal.inv_μ,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]
  erw [← whisker_exchange (F.map f) (a.counit.app J), ← whisker_exchange_assoc (ε F) (a.counit.app J)]
  erw [leftUnitor_inv_naturality_assoc (a.counit.app J)]
  rfl

/-- Transport the basis cofan through tensoring and apply the section functor
 only to the resulting coproduct of copies of J. -/
private lemma projection {ι : Type u} {M : C} (f : ι → (𝟙_ C ⟶ M))
    (h : IsColimit (Cofan.mk (f := fun _ : ι => 𝟙_ C) M f)) (J : D)
    [PreservesColimitsOfSize.{u,u} F]
    [PreservesColimitsOfSize.{u,u} (tensorRight J)]
    [PreservesColimitsOfSize.{u,u} (tensorRight (H.obj J))]
    [PreservesColimit (Discrete.functor (fun _ : ι => J)) H]
    (P : D → Prop) (hp : ∀ c : Cofan (fun _ : ι => J), Nonempty (IsColimit c) → P c.pt) :
    P (F.obj M ⊗ J) ∧
    IsIso (a.homEquiv _ _ (inv (μ F M (H.obj J)) ≫ F.obj M ◁ a.counit.app J)) := by
  let g := fun i => ((λ_ J).inv ≫ ε F ▷ J) ≫ F.map (f i) ▷ J
  have k : IsColimit (Cofan.mk (f := fun _ : ι => J) (F.obj M ⊗ J) g) :=
    changeSummand ((λ_ J).inv ≫ ε F ▷ J) (fun i => F.map (f i) ▷ J)
      (isColimitCofanMkObjOfIsColimit (F ⋙ tensorRight J) _ f h)
  refine ⟨hp _ ⟨k⟩, ?_⟩
  exact compare (fun i => (λ_ (H.obj J)).inv ≫ f i ▷ H.obj J) (fun i => H.map (g i))
    (changeSummand (λ_ (H.obj J)).inv (fun i => f i ▷ H.obj J)
      (isColimitCofanMkObjOfIsColimit (tensorRight (H.obj J)) _ f h))
    (isColimitCofanMkObjOfIsColimit H (fun _ : ι => J) g k) _ (fun i => component a (f i) J)
end

/-- Tensoring preserves coproducts in the universe of the basis. -/
private lemma preservesRight {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [HasColimitsOfSize.{u,u} C]
    {I : Type*} (G : I → C ⥤ D) (h : JointlyReflectIsomorphisms G)
    [∀ i, (G i).Monoidal] [∀ i, PreservesColimitsOfSize.{u,u} (G i)]
    [∀ A : D, PreservesColimitsOfSize.{u,u} (tensorRight A)] (M : C) :
    PreservesColimitsOfSize.{u,u} (tensorRight M) := by
  constructor
  intro K _
  constructor
  intro L
  constructor
  intro c hc
  refine ⟨h.jointlyReflectsColimit fun i => ?_⟩
  have : PreservesColimitsOfSize.{u,u} (tensorRight M ⋙ G i) :=
    preservesColimits_of_natIso (Functor.Monoidal.commTensorRight (G i) M)
  exact isColimitOfPreserves (tensorRight M ⋙ G i) hc

private lemma sheafRight (X : Scheme.{u}) (R : Type u) [Field R] (J : ModSheaf X R) :
    PreservesColimitsOfSize.{u,u} (tensorRight J) := by
  have h := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    (ModuleCat.{u} R)
  have : HasColimitsOfSize.{u,u} (ModSheaf X R) := ⟨fun {K} [_] =>
    ⟨fun L => HasColimit.mk ⟨Sheaf.sheafifyCocone (colimit.cocone (L ⋙ sheafToPresheaf _ _)),
      Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩⟩
  exact preservesRight _ h J

theorem vectorProjection : Specs.GeoVolumeTwo.EtaVectorProjection.vectorProjection.{u} := by
  intro X _ _ R _ _ _
  let F := constantMod X R
  let H := Derived.sections (ModuleCat.{u} R) X
  let : F.Monoidal := by
    letI := constMonoidal X.Etaleᵒᵖ (ModuleCat.{u} R)
    unfold F constantMod constantSheaf
    infer_instance
  refine ⟨fun M N => inferInstanceAs (IsIso (μ F M N)), ?_⟩
  intro ht M J _
  let a : F ⊣ H := constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) ht
  have : F.IsLeftAdjoint := a.isLeftAdjoint
  obtain ⟨ι, f, ⟨h⟩⟩ := basisSum R M
  have := EtaSumSections.sectionsCopies X R J ι
  have := sheafRight X R J
  exact projection a f h J (fun A => ∀ n : ℕ, 0 < n → IsZero ((Derived.higher H n).obj A))
    (EtaSumSections.acyclicCopies X R J ι)

end GeoVolumeTwo.EtaVectorProjection
