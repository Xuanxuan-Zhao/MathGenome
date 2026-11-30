import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Yoneda
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.NonemptyEquationalModels

universe s u v w z b a t

namespace UniversalAlgebra.NonemptyEquationalFilteredColimitSpec

open CategoryTheory CategoryTheory.Limits
open IdentitySemanticsSpec (contextualIdentityValue satisfiesIdentitiesValue)
open NonemptyEquationalModelSpec (objectValue categoryValue forgetValue)

local instance (S : Signature.{s}) (E : Set (contextualIdentityValue S)) :
    Category.{u} (objectValue.{s, u} S E) :=
  categoryValue S E

/-- The colimiting carrier is nonempty and has the unique interpretation that
makes each carrier injection a homomorphism. This interpretation satisfies the
given equations. The operation formula includes the empty input tuple. -/
def UniqueAlgebraOnCarrier : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J]
    (D : J ⥤ objectValue.{s, u} S E)
    (c : Cocone (D ⋙ forgetValue S E)), IsColimit c →
    Nonempty c.pt ∧
    ∃ M : Algebra S c.pt,
      (∀ j σ (a : Fin (S.arity σ) → (D.obj j).val.val.Carrier),
        c.ι.app j ((D.obj j).val.val.algebra.op σ a) =
          M.op σ (fun i => c.ι.app j (a i))) ∧
      satisfiesIdentitiesValue M E ∧
      ∀ N : Algebra S c.pt,
        (∀ j σ (a : Fin (S.arity σ) → (D.obj j).val.val.Carrier),
          c.ι.app j ((D.obj j).val.val.algebra.op σ a) =
            N.op σ (fun i => c.ι.app j (a i))) → N = M

/-- Every colimiting carrier cocone lifts to a colimit of nonempty models. -/
def CreatesFilteredColimits : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J],
    Nonempty (CreatesColimitsOfShape J (forgetValue.{s, u} S E))

/-- Nonempty models admit filtered colimits small in the carrier universe. -/
def HasFilteredColimits : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] [Small.{u} J],
    HasColimitsOfShape J (objectValue.{s, u} S E)

/-- The colimit cocone of a small filtered diagram is sent to a carrier colimit. -/
def PreservesFilteredColimits : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] [Small.{u} J],
    PreservesColimitsOfShape J (forgetValue.{s, u} S E)

local instance (S : Signature.{s}) (E : Set (contextualIdentityValue S)) :
    ConcreteCategory (objectValue.{s, u} S E)
      (fun A B => Hom A.val.val.algebra B.val.val.algebra)
      (CC := fun A => A.val.val.Carrier) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

section CrossUniverse

open NonemptyEquationalModelSpec (ofAlgebraValue liftValue)
open HomomorphismSpec (compValue isoHomValue isoSymmValue)

variable {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
variable {J : Type v} [Category.{w} J]
variable (D : J ⥤ objectValue.{s, u} S E)

abbrev carrierDiagram := D ⋙ forgetValue S E

/-- The basic operation formula on tuples represented at a single stage. -/
def AlgebraLegs (c : (carrierDiagram D).CoconeTypes.{z}) (M : Algebra S c.pt) : Prop :=
  ∀ j σ (x : Fin (S.arity σ) → (D.obj j).val.val.Carrier),
    c.ι j ((D.obj j).val.val.algebra.op σ x) = M.op σ (fun k => c.ι j (x k))

/-- Creation on a colimiting carrier cocone with an independently sized point. -/
def CrossUniverseCreation : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] (D : J ⥤ objectValue.{s, u} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}), c.IsColimit →
    Nonempty c.pt ∧
    ∃ M : Algebra S c.pt, AlgebraLegs D c M ∧ satisfiesIdentitiesValue M E ∧
      ∀ N : Algebra S c.pt, AlgebraLegs D c N → N = M

/-- The actual quotient of the disjoint union of stages carries the colimit operations. -/
def ActualColimit : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] (D : J ⥤ objectValue.{s, u} S E),
    let F := carrierDiagram D
    Nonempty F.ColimitType ∧
    ∃ M : Algebra S F.ColimitType, AlgebraLegs D F.coconeTypes M ∧
      satisfiesIdentitiesValue M E ∧
      ∀ N : Algebra S F.ColimitType, AlgebraLegs D F.coconeTypes N → N = M

/-- A compatible family of original homomorphisms factors through the carrier
colimit as a unique homomorphism, at any target carrier universe. -/
def CrossUniverseFactorization : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] (D : J ⥤ objectValue.{s, u} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}), c.IsColimit →
    ∀ (M : Algebra S c.pt), AlgebraLegs D c M →
    ∀ (B : objectValue.{s, b} S E)
      (f : ∀ j, Hom (D.obj j).val.val.algebra B.val.val.algebra),
      (∀ {i j} (g : i ⟶ j) (x : (D.obj i).val.val.Carrier), f j (D.map g x) = f i x) →
      ∃! h : Hom M B.val.val.algebra, ∀ j x, h (c.ι j x) = f j x

/-- The original hom sets and their postcomposition transition maps. -/
def homDiagramValue (A : objectValue.{s, a} S E) : J ⥤ Type (max a u) where
  obj j := Hom A.val.val.algebra (D.obj j).val.val.algebra
  map g := ↾(fun f => compValue (D.map g) f)
  map_id j := by
    rw [D.map_id]
    ext f
    apply DFunLike.coe_injective
    rfl
  map_comp g h := by
    rw [D.map_comp]
    ext f
    apply DFunLike.coe_injective
    rfl

/-- The comparison into the hom set to the carrier colimit sends a representative
to its composite with the original leg. -/
def homCoconeValue (A : objectValue.{s, a} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}) (M : Algebra S c.pt)
    (hM : AlgebraLegs D c M) : (homDiagramValue D A).CoconeTypes.{max a z} where
  pt := Hom A.val.val.algebra M
  ι j f := compValue ⟨c.ι j, hM j⟩ f
  ι_naturality {i} {j} g := by
    funext f
    change Hom A.val.val.algebra (D.obj i).val.val.algebra at f
    apply DFunLike.coe_injective
    funext x
    exact c.ι_naturality_apply g (f x)

/-- The original algebra and its enlarged carrier are identified by ULift.up. -/
def liftIsoValue (A : objectValue.{s, u} S E) :
    AlgIso A.val.val.algebra (liftValue.{s, u, t} A).val.val.algebra where
  toEquiv := Equiv.ulift.symm
  map_op' _ _ := rfl

/-- Conjugate a homomorphism by carrier isomorphisms at both ends. -/
def homCongrValue {X : Type a} {Y : Type z} {X' : Type b} {Y' : Type t}
    {M : Algebra S X} {N : Algebra S Y} {M' : Algebra S X'} {N' : Algebra S Y'}
    (e : AlgIso M M') (f : AlgIso N N') : Hom M N ≃ Hom M' N' where
  toFun h := compValue (isoHomValue f) (compValue h (isoHomValue (isoSymmValue e)))
  invFun h := compValue (isoHomValue (isoSymmValue f)) (compValue h (isoHomValue e))
  left_inv h := by
    apply DFunLike.coe_injective
    funext x
    change f.toEquiv.symm (f (h (e.toEquiv.symm (e x)))) = h x
    rw [e.toEquiv.symm_apply_apply, f.toEquiv.symm_apply_apply]
  right_inv h := by
    apply DFunLike.coe_injective
    funext x
    change f (f.toEquiv.symm (h (e (e.toEquiv.symm x)))) = h x
    rw [e.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply]

/-- Enlarge each model and conjugate every arrow by the same carrier equivalences. -/
def liftFunctorValue (S : Signature.{s}) (E : Set (contextualIdentityValue S)) :
    objectValue.{s, u} S E ⥤ objectValue.{s, max u t} S E where
  obj := liftValue.{s, u, t}
  map f := homCongrValue (liftIsoValue _) (liftIsoValue _) f
  map_id A := by
    change @Eq (Hom (liftValue.{s,u,t} A).val.val.algebra
      (liftValue.{s,u,t} A).val.val.algebra) _ _
    apply DFunLike.coe_injective
    rfl
  map_comp {A} {_} {C} _ _ := by
    change @Eq (Hom (liftValue.{s,u,t} A).val.val.algebra
      (liftValue.{s,u,t} C).val.val.algebra) _ _
    apply DFunLike.coe_injective
    rfl

/-- In a common ambient level the ordinary algebra colimit is isomorphic to
the algebra on the original carrier cocone, on the original elements. -/
def OrdinaryCarrierTransport : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] (D : J ⥤ objectValue.{s, u} S E)
    (c : (carrierDiagram D).CoconeTypes.{z}), c.IsColimit →
    ∀ (M : Algebra S c.pt), AlgebraLegs D c M →
    let K := D ⋙ liftFunctorValue.{s, u, max s v w z t} S E
    ∀ [HasColimit K],
      ∃ e : AlgIso M (colimit K).val.val.algebra,
        ∀ j x, e (c.ι j x) = colimit.ι K j (ULift.up x)

/-- The natural hom-set equivalences carry the mixed-universe quotient and its
comparison to the ordinary covariant hom comparison in the ambient category. -/
def OrdinaryHomTransport : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {J : Type v} [Category.{w} J] [IsFiltered J] (D : J ⥤ objectValue.{s, u} S E)
    (A : objectValue.{s, a} S E) (c : (carrierDiagram D).CoconeTypes.{z})
    (M : Algebra S c.pt) (hM : AlgebraLegs D c M),
    let K := D ⋙ liftFunctorValue.{s, u, max s a v w z t} S E
    let A' := liftValue.{s, a, max s u a v w z t} A
    let G := coyoneda.obj (Opposite.op A')
    let H := homDiagramValue D A
    let eStage := fun j => homCongrValue
      (liftIsoValue.{s, a, max s u a v w z t} A)
      (liftIsoValue.{s, u, max s a v w z t} (D.obj j))
    ∀ [HasColimit K] [HasColimit (K ⋙ G)]
      (e : AlgIso M (colimit K).val.val.algebra),
      (∀ j x, e (c.ι j x) = colimit.ι K j (ULift.up x)) →
      (∀ {i j} (g : i ⟶ j) (f : H.obj i),
        eStage j (H.map g f) = (K ⋙ G).map g (eStage i f)) ∧
      (∃ q : H.ColimitType ≃ colimit (K ⋙ G),
        (∀ j f, q (H.ιColimitType j f) = colimit.ι (K ⋙ G) j (eStage j f)) ∧
        ∀ x, homCongrValue (liftIsoValue.{s, a, max s u a v w z t} A) e
          (H.descColimitType (homCoconeValue D A c M hM) x) =
            colimit.post K G (q x)) ∧
      ((homCoconeValue D A c M hM).IsColimit ↔ PreservesColimit K G)

end CrossUniverse

end UniversalAlgebra.NonemptyEquationalFilteredColimitSpec
