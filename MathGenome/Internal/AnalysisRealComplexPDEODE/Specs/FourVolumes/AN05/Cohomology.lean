import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Sheaves
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u v
namespace FourVolumes.AN05.Godement
variable {X : TopCat.{u}} {A B : AbSheaf X}

def families (A : AbSheaf X) : X.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (∀ x : U.unop, ↥(TopCat.Presheaf.stalk A.obj x.val))
  map {_ V} i := AddCommGrpCat.ofHom
    { toFun := fun g (x : V.unop) => g (i.unop x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

def discontinuous (A : AbSheaf X) : AbSheaf X :=
  ⟨families A, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mpr
    (TopCat.Presheaf.toTypes_isSheaf X fun x => ↥(TopCat.Presheaf.stalk A.obj x))⟩

open TopCat.Presheaf

def onFamilies (f : A ⟶ B) : discontinuous A ⟶ discontinuous B :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom
       { toFun := fun g (x : U.unop) => (stalkFunctor AddCommGrpCat x.val).map f.hom (g x)
         map_zero' := funext fun x => map_zero ((stalkFunctor AddCommGrpCat x.val).map f.hom).hom
         map_add' := fun a b => funext fun x =>
           map_add ((stalkFunctor AddCommGrpCat x.val).map f.hom).hom (a x) (b x) }
     naturality := by intros; rfl }⟩

def C (X : TopCat.{u}) : AbSheaf X ⥤ AbSheaf X where
  obj := discontinuous
  map := onFamilies
  map_id A := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro g
    funext x
    change (stalkFunctor AddCommGrpCat x.val).map (𝟙 A.obj) (g x) = g x
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {A B D} f g := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro a
    funext x
    change (stalkFunctor AddCommGrpCat x.val).map (f.hom ≫ g.hom) (a x) = _
    rw [Functor.map_comp]
    rfl

instance (X : TopCat.{u}) : (C X).Additive where
  map_add {A B f g} := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro a
    funext x
    change (stalkFunctor AddCommGrpCat x.val).map (f.hom + g.hom) (a x) = _
    rw [Functor.map_add]
    rfl

def germs (X : TopCat.{u}) : 𝟭 (AbSheaf X) ⟶ C X where
  app A := ⟨{
    app := fun U => AddCommGrpCat.ofHom
      { toFun := fun s (x : U.unop) => germ A.obj U.unop x.val x.property s
        map_zero' := funext fun x => map_zero (germ A.obj U.unop x.val x.property).hom
        map_add' := fun a b => funext fun x =>
          map_add (germ A.obj U.unop x.val x.property).hom a b }
    naturality := by
      intro U V i
      apply AddCommGrpCat.ext
      intro s
      funext x
      exact germ_res_apply' A.obj i x.val x.property s }⟩
  naturality := by
    intro A B f
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro s
    funext x
    exact (stalkFunctor_map_germ_apply U.unop x.val x.property f.hom s).symm

section Iteration
variable {D : Type (u+1)} [Category.{u} D] [Preadditive D] [HasCokernels D]
  {T : D ⥤ D} (e : 𝟭 D ⟶ T)

def quotient : D ⥤ D where
  obj A := cokernel (e.app A)
  map {A B} f := cokernel.map (e.app A) (e.app B) f (T.map f) (e.naturality f).symm
  map_id A := by
    apply (cancel_epi (cokernel.π (e.app A))).mp
    simp only [cokernel.map, cokernel.π_desc, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  map_comp {A B F} f g := by
    apply (cancel_epi (cokernel.π (e.app A))).mp
    simp only [cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc,
      CategoryTheory.Functor.map_comp, Category.assoc]

instance [T.Additive] : (quotient e).Additive where
  map_add {A B f g} := by
    apply (cancel_epi (cokernel.π (e.app A))).mp
    simp only [quotient, cokernel.map, cokernel.π_desc,
      Preadditive.add_comp, Functor.map_add]
    erw [Preadditive.comp_add, cokernel.π_desc, cokernel.π_desc]

def stage : ℕ → D ⥤ D
  | 0 => 𝟭 D
  | n + 1 => stage n ⋙ quotient e

instance [T.Additive] (n : ℕ) : (stage e n).Additive := by
  induction n with
  | zero => change (𝟭 D).Additive; infer_instance
  | succ n ih => change (stage e n ⋙ quotient e).Additive; infer_instance

def term (n : ℕ) := stage e n ⋙ T
instance [T.Additive] (n : ℕ) : (term e n).Additive := by unfold term; infer_instance

def projection : T ⟶ quotient e where
  app A := cokernel.π (e.app A)
  naturality _ _ _f := (cokernel.π_desc _ _ _).symm

def differential (n : ℕ) : term e n ⟶ term e (n+1) where
  app A := (projection e).app ((stage e n).obj A) ≫ e.app ((stage e (n+1)).obj A)
  naturality A B f := by
    change T.map ((stage e n).map f) ≫ _ = _ ≫ T.map ((stage e (n+1)).map f)
    erw [← Category.assoc, (projection e).naturality, Category.assoc, Category.assoc ((projection e).app ((stage e n).obj A)) (e.app _) _]
    exact congrArg ((projection e).app ((stage e n).obj A) ≫ ·)
      (e.naturality ((stage e (n+1)).map f))

theorem square (A : D) (n : ℕ) :
    (differential e n).app A ≫ (differential e (n+1)).app A = 0 := by
  dsimp only [differential, projection]
  erw [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero]

def resolutionObj (A : D) : CochainComplex D ℕ :=
  CochainComplex.of (fun n => (term e n).obj A) (fun n => (differential e n).app A)
    (square e A)

def resolution : D ⥤ CochainComplex D ℕ where
  obj := resolutionObj e
  map {A B} f := CochainComplex.ofHom (fun n => (term e n).map f) (by
    intro n
    simp only [resolutionObj, CochainComplex.of, CochainComplex.of_d]
    exact (differential e n).naturality f)
  map_id A := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (term e n).map_id A
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (term e n).map_comp f g

instance [T.Additive] : (resolution e).Additive where
  map_add := by
    intro A B f g
    apply HomologicalComplex.hom_ext
    intro n
    exact (term e n).map_add
end Iteration

def complex (X : TopCat.{u}) : AbSheaf X ⥤ CochainComplex (AbSheaf X) ℕ :=
  resolution (germs X)

instance (X : TopCat.{u}) : (complex X).Additive := by unfold complex; infer_instance

def globalSections (X : TopCat.{u}) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget _ X ⋙ (evaluation _ _).obj (op ⊤)

instance (X : TopCat.{u}) : (globalSections X).Additive := by
  exact ⟨by intros; rfl⟩

def cochains (X : TopCat.{u}) : AbSheaf X ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  complex X ⋙ (globalSections X).mapHomologicalComplex (ComplexShape.up ℕ)

instance (X : TopCat.{u}) : (cochains X).Additive := by unfold cochains; infer_instance

def H (X : TopCat.{u}) (q : ℕ) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  cochains X ⋙ HomologicalComplex.homologyFunctor _ _ q

instance (X : TopCat.{u}) (q : ℕ) : (H X q).Additive := by
  unfold H
  infer_instance

section Scalars
variable {R : Type v} [Ring R]

/-- A scalar action by sheaf endomorphisms acts on every additive invariant. -/
def inducedAction (F : AbSheaf X ⥤ AddCommGrpCat.{u}) [F.Additive]
    (ρ : R →+* CategoryTheory.End A) : R →+* AddMonoid.End (F.obj A) where
  toFun r := (F.map (ρ r).asHom).hom
  map_one' := by rw [map_one]; exact congrArg AddCommGrpCat.Hom.hom (F.map_id A)
  map_mul' r s := by
    rw [map_mul]
    exact congrArg AddCommGrpCat.Hom.hom (F.map_comp (ρ s).asHom (ρ r).asHom)
  map_zero' := by
    rw [map_zero]
    exact congrArg AddCommGrpCat.Hom.hom (F.map_zero A A)
  map_add' r s := by
    rw [map_add]
    exact congrArg AddCommGrpCat.Hom.hom (F.map_add (f := (ρ r).asHom) (g := (ρ s).asHom))

@[instance_reducible] def moduleH (q : ℕ) (ρ : R →+* CategoryTheory.End A) : Module R ((H X q).obj A) :=
  Module.compHom _ (inducedAction (H X q) ρ)

def linearMapH (q : ℕ) (ρ : R →+* CategoryTheory.End A) (σ : R →+* CategoryTheory.End B)
    (f : A ⟶ B) (hf : ∀ r, (ρ r).asHom ≫ f = f ≫ (σ r).asHom) :
    letI := moduleH q ρ
    letI := moduleH q σ
    ((H X q).obj A) →ₗ[R] ((H X q).obj B) := by
  letI := moduleH q ρ
  letI := moduleH q σ
  refine { ((H X q).map f).hom with map_smul' := ?_ }
  intro r x
  have w := congrArg (H X q).map (hf r)
  rw [Functor.map_comp, Functor.map_comp] at w
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom w) x
end Scalars

def familiesType := type_of% (@families.{u})
def discontinuousType := type_of% (@discontinuous.{u})
def onFamiliesType := type_of% (@onFamilies.{u})
def CType := type_of% (@C.{u})
def germsType := type_of% (@germs.{u})
def quotientType := type_of% (@quotient.{u})
def stageType := type_of% (@stage.{u})
def termType := type_of% (@term.{u})
def projectionType := type_of% (@projection.{u})
def differentialType := type_of% (@differential.{u})
def resolutionObjType := type_of% (@resolutionObj.{u})
def resolutionType := type_of% (@resolution.{u})
def complexType := type_of% (@complex.{u})
def globalSectionsType := type_of% (@globalSections.{u})
def cochainsType := type_of% (@cochains.{u})
def HType := type_of% (@H.{u})
def inducedActionType := type_of% (@inducedAction.{u,v})
def moduleHType := type_of% (@moduleH.{u,v})
def linearMapHType := type_of% (@linearMapH.{u,v})
end FourVolumes.AN05.Godement
