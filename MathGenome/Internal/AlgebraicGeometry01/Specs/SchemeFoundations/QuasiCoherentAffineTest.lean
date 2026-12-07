import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociatedAffineSheaves

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace Specs.SchemeFoundations.QuasiCoherentAffineTest

open Specs.SchemeFoundations.AssociatedAffineSheaves

noncomputable section

def QCModuleType := Scheme.{u} → Type (u + 1)

abbrev QCModule : QCModuleType.{u} := fun X =>
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory

abbrev AlgebraSheaf (X : Scheme.{u}) := AlgebraSheaves X

/-- The underlying module uses the given structural ring maps on every open. -/
def underlyingModuleType := ∀ X : Scheme.{u}, AlgebraSheaf X ⥤ X.Modules

abbrev algebraAdditivePresheaf {X : Scheme.{u}} (B : AlgebraSheaf X) :=
  B.right.obj ⋙ (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})

set_option backward.isDefEq.respectTransparency false in
def algebraModulePresheaf {X : Scheme.{u}} (B : AlgebraSheaf X) : X.PresheafOfModules :=
  letI (U : X.Opensᵒᵖ) :
      Module (X.ringCatSheaf.obj.obj U) ((algebraAdditivePresheaf B).obj U) :=
    (B.hom.hom.app U).hom.toModule
  PresheafOfModules.ofPresheaf (algebraAdditivePresheaf B) (by
    intro U V i r s
    let b : B.right.obj.obj U := s
    change B.right.obj.map i (B.hom.hom.app U r * b) =
      B.hom.hom.app V (X.presheaf.map i r) * B.right.obj.map i b
    rw [map_mul]
    congr 1
    exact congrArg (fun f : X.presheaf.obj U ⟶ B.right.obj.obj V => f r)
      (B.hom.hom.naturality i).symm)

set_option backward.isDefEq.respectTransparency false in
def underlyingModule : underlyingModuleType := fun X =>
  { obj := fun B =>
      { val := algebraModulePresheaf B
        isSheaf := by
          change Presheaf.IsSheaf _ (algebraAdditivePresheaf B)
          exact Presheaf.isSheaf_comp_of_isSheaf _ _
            (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}) B.right.property }
    map := fun {B C} g => ⟨PresheafOfModules.homMk
      (Functor.whiskerRight g.right.hom
        (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})) (by
        intro U r s
        let b : B.right.obj.obj U := s
        change g.right.hom.app U (B.hom.hom.app U r * b) =
          C.hom.hom.app U r * g.right.hom.app U b
        rw [map_mul]
        congr 1
        exact congrArg (fun f : X.presheaf.obj U ⟶ C.right.obj.obj U => f r)
          (NatTrans.congr_app (congrArg (fun f => f.hom) (Under.w g)) U))⟩
    map_id := by intros; rfl
    map_comp := by intros; rfl }

abbrev IsQCAlgebra {X : Scheme.{u}} (B : AlgebraSheaf X) :=
  ((underlyingModule X).obj B).IsQuasicoherent

def QCAlgebraType := Scheme.{u} → Type (u + 1)

abbrev QCAlgebra : QCAlgebraType.{u} := fun X =>
  (show ObjectProperty (AlgebraSheaf X) from @IsQCAlgebra X).FullSubcategory

/-- Restriction along an open immersion by taking sections on the images of opens. -/
def algebraRestrictType := ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f],
  AlgebraSheaf Y ⥤ AlgebraSheaf X

set_option backward.isDefEq.respectTransparency false in
def algebraRestrict : algebraRestrictType := fun {X Y} f _ =>
  let G := f.opensFunctor.sheafPushforwardContinuous CommRingCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let α : X.sheaf ⟶ G.obj Y.sheaf := ⟨
    { app := fun U => (f.appIso U.unop).inv
      naturality := fun {U V} i => by
        change X.presheaf.map i ≫ (f.appIso V.unop).inv =
          (f.appIso U.unop).inv ≫ Y.presheaf.map (f.opensFunctor.op.map i)
        rw [← cancel_epi (f.appIso U.unop).hom, ← cancel_mono (f.appIso V.unop).hom]
        simp }⟩
  Under.post G ⋙ Under.map α

abbrev moduleOnAffine {X : Scheme.{u}} (M : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) := M.restrict hU.fromSpec

abbrev algebraOnAffine {X : Scheme.{u}} (B : AlgebraSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) := (algebraRestrict hU.fromSpec).obj B

/-- A sheaf on a spectrum is associated if it belongs to the image up to isomorphism. -/
def IsAssociatedAlgebra {R : CommRingCat.{u}} (B : AlgebraSheaf (Spec R)) : Prop :=
  ∃ A : Under R, Nonempty (algebraSheaf R A ≅ B)

/-- The normalized comparison from the algebra associated to the section algebra.
Its map on global sections, precomposed with the canonical map of constants, is the identity. -/
def AlgebraComparisonIsIso {R : CommRingCat.{u}} (B : AlgebraSheaf (Spec R)) : Prop :=
  ∃ e : algebraSheaf R ((algebraΓ R).obj B) ≅ B,
    algebraGlobal ((algebraΓ R).obj B) ≫ ((algebraΓ R).map e.hom).right = 𝟙 _

def module_affine_test : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules),
    (M.IsQuasicoherent ↔
      ∃ (ι : Type u) (U : ι → X.Opens) (_ : IsOpenCover U)
        (hU : ∀ i, IsAffineOpen (U i)),
        ∀ i, (moduleFunctor Γ(X, U i)).essImage (moduleOnAffine M (hU i))) ∧
    (M.IsQuasicoherent ↔ ∀ (U : X.Opens) (hU : IsAffineOpen U),
      IsIso (moduleOnAffine M hU).fromTildeΓ)

def algebra_affine_test : Prop :=
  ∀ (X : Scheme.{u}) (B : AlgebraSheaf X),
    (IsQCAlgebra B ↔
      ∃ (ι : Type u) (U : ι → X.Opens) (_ : IsOpenCover U)
        (hU : ∀ i, IsAffineOpen (U i)),
        ∀ i, IsAssociatedAlgebra (algebraOnAffine B (hU i))) ∧
    (IsQCAlgebra B ↔ ∀ (U : X.Opens) (hU : IsAffineOpen U),
      AlgebraComparisonIsIso (algebraOnAffine B hU))

abbrev ringRes {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    Γ(X, U) ⟶ Γ(X, V) := X.presheaf.map (homOfLE h).op

abbrev algebraSections {X : Scheme.{u}} (B : AlgebraSheaf X) (U : X.Opens) : Under Γ(X, U) :=
  Under.mk (B.hom.hom.app (op U))

abbrev algebraRes {X : Scheme.{u}} (B : AlgebraSheaf X) {U V : X.Opens} (h : V ≤ U) :
    (algebraSections B U).right ⟶ (algebraSections B V).right :=
  B.right.obj.map (homOfLE h).op

def module_tensor_restriction : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (_ : M.IsQuasicoherent)
    (U V : X.Opens) (_ : IsAffineOpen U) (_ : IsAffineOpen V) (i : V ≤ U),
    letI := (ringRes i).hom.toAlgebra
    ∃ e : (Γ(X, V) ⊗[Γ(X, U)] Γ(M, U)) ≃ₗ[Γ(X, V)] Γ(M, V),
      ∀ (s : Γ(X, V)) (m : Γ(M, U)), e (s ⊗ₜ m) = s • M.presheaf.map (homOfLE i).op m

def algebra_tensor_restriction : Prop :=
  ∀ (X : Scheme.{u}) (B : AlgebraSheaf X) (_ : IsQCAlgebra B)
    (U V : X.Opens) (_ : IsAffineOpen U) (_ : IsAffineOpen V) (i : V ≤ U),
    letI := (ringRes i).hom.toAlgebra
    letI := (algebraSections B U).hom.hom.toAlgebra
    letI := (algebraSections B V).hom.hom.toAlgebra
    ∃ e : (Γ(X, V) ⊗[Γ(X, U)] (algebraSections B U).right) ≃ₐ[Γ(X, V)]
        (algebraSections B V).right,
      ∀ (s : Γ(X, V)) (b : (algebraSections B U).right),
        e (s ⊗ₜ b) = (algebraSections B V).hom s * algebraRes B i b

/-- Compatibility on a chain of restrictions, on the pure tensors which determine the maps. -/
def module_restriction_compatibility : Prop :=
  ∀ (X : Scheme.{u}) (M : X.Modules) (U V W : X.Opens) (i : V ≤ U) (j : W ≤ V)
    (t : Γ(X, W)) (s : Γ(X, V)) (m : Γ(M, U)),
    t • M.presheaf.map (homOfLE j).op (s • M.presheaf.map (homOfLE i).op m) =
      (t * ringRes j s) • M.presheaf.map (homOfLE (j.trans i)).op m

def algebra_restriction_compatibility : Prop :=
  ∀ (X : Scheme.{u}) (B : AlgebraSheaf X) (U V W : X.Opens) (i : V ≤ U) (j : W ≤ V)
    (t : Γ(X, W)) (s : Γ(X, V)) (b : (algebraSections B U).right),
    (algebraSections B W).hom t * algebraRes B j ((algebraSections B V).hom s * algebraRes B i b) =
      (algebraSections B W).hom (t * ringRes j s) * algebraRes B (j.trans i) b

end

end Specs.SchemeFoundations.QuasiCoherentAffineTest
