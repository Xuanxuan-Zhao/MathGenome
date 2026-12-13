import Mathlib.CategoryTheory.Filtered.Connected
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresSections
import Mathlib.CategoryTheory.Limits.Connected

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.FiniteSite GeoVolumeTwo.EtaFiniteSite
open GeoVolumeTwo.EtaLimitAcyclic
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPresSections
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {X : Scheme.{u}} {A : Type (u+1)} [Category.{u} A]
  {J : Type u} [Category.{u} J] (d : continuousChange.{u})

abbrev unitMap (H : Sh X A) := (EtaImages.directId A d X).inv.app H

lemma unit_push {G H : Sh X A} (x : G ⟶ (direct A d (𝟙 X)).obj H) :
    unitMap d G ≫ push x (𝟙 X) (𝟙 X) (Category.id_comp _).symm = x :=
  idLeg_left (𝟙 X) rfl x

lemma unit_nat {G H : Sh X A} (f : G ⟶ H) :
    unitMap d G ≫ (direct A d (𝟙 X)).map f = f ≫ unitMap d H :=
  ((EtaImages.directId A d X).inv.naturality f).symm

lemma push_unit {G H : Sh X A} (f : G ⟶ H) :
    push (f ≫ unitMap d H) (𝟙 X) (𝟙 X) (Category.id_comp _).symm =
      (direct A d (𝟙 X)).map f := by
  rw [← cancel_epi (unitMap d G), unit_push, unit_nat]

variable (F : J ⥤ Sh X A)

/-- Encode a diagram of sheaves over the constant inverse system of schemes. -/
def constantSystem : System ((Functor.const Jᵒᵖ).obj X) A d where
  F i := F.obj i.unop
  tr {i j} a := F.map a.unop ≫ unitMap d _
  unit i U := by
    change (F.map (𝟙 i.unop) ≫ unitMap d _).hom.app (op U) = _
    rw [F.map_id, Category.id_comp]
    exact idLeg_app (d := d) (𝟙 X) rfl _ U
  comp {i j k} a b := by
    change F.map (a.unop ≫ b.unop) ≫ unitMap d _ =
      (F.map a.unop ≫ unitMap d _) ≫
        push (F.map b.unop ≫ unitMap d _) (𝟙 X) (𝟙 X) (Category.id_comp _).symm
    rw [F.map_comp, Category.assoc, Category.assoc, unit_push]

variable {F} (c : Cocone F)
abbrev constantLegs : Legs (constantSystem d F) (constCone Jᵒᵖ X) c.pt :=
  fun i => c.ι.app i.unop ≫ unitMap d _

/-- Compatible legs to H are ordinary cocone maps to the direct image along the identity. -/
lemma constantColimit (hc : IsColimit c) :
    ColimitSheaf (constantSystem d F) (constCone Jᵒᵖ X) (constantLegs d c) := by
  constructor
  · intro i j a
    change c.ι.app i.unop ≫ unitMap d _ = (F.map a.unop ≫ unitMap d _) ≫
      push (c.ι.app j.unop ≫ unitMap d _) (𝟙 X) (𝟙 X) (Category.id_comp _).symm
    rw [Category.assoc, unit_push, ← Category.assoc, c.w]
  intro H m hm
  let s : Cocone F := {
    pt := (direct A d (𝟙 X)).obj H
    ι := {
      app i := m (op i)
      naturality := by
        intro i j a
        have e := hm a.op
        change m (op i) = (F.map a ≫ unitMap d _) ≫
          push (m (op j)) (𝟙 X) (𝟙 X) (Category.id_comp _).symm at e
        rw [Category.assoc, unit_push] at e
        exact e.symm.trans (Category.comp_id _).symm } }
  have iff' (f : c.pt ⟶ H) :
      (∀ i, constantLegs d c i ≫ (direct A d (𝟙 X)).map f = m i) ↔
        f ≫ unitMap d H = hc.desc s := by
    constructor
    · intro h
      apply hc.hom_ext
      intro i
      rw [hc.fac, ← unit_nat, ← Category.assoc]
      exact h (op i)
    · intro h i
      change (c.ι.app i.unop ≫ unitMap d _) ≫ _ = _
      erw [Category.assoc, unit_nat, h]
      exact hc.fac s i.unop
  refine ⟨hc.desc s ≫ (EtaImages.directId A d X).hom.app H, (iff' _).mpr ?_, ?_⟩
  · erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  · intro f hf
    erw [← (iff' f).mp hf, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

variable (U : X.Etale)

abbrev changed := (change (𝟙 X)).obj U

/-- Both the transition maps and the legs in the finite-site formula have this form. -/
def component {G H : Sh X A} (f : G ⟶ H) :
    G.obj.obj (op (changed U)) ⟶ H.obj.obj (op (changed U)) :=
  (f ≫ unitMap d H).hom.app (op (changed U)) ≫
    H.obj.map ((cmp (show 𝟙 X = 𝟙 X ≫ 𝟙 X from (Category.id_comp _).symm)).app U).op

lemma component_eq [HasColimitsOfSize.{u,u} A] {G H : Sh X A} (f : G ⟶ H) :
    component d U f = f.hom.app (op (changed U)) := by
  unfold component changed
  rw [← push_app, push_unit]
  rfl

def sectionFamily : ETAA08.Family Jᵒᵖ A where
  V i := (F.obj i.unop).obj.obj (op (changed U))
  L := c.pt.obj.obj (op (changed U))
  f a := component d U (F.map a.unop)
  l i := component d U (c.ι.app i.unop)

abbrev evalAt (A : Type (u+1)) [Category.{u} A] (U : X.Etale) :=
  (sheafSections X.smallEtaleTopology A).obj (op U)

include d in
lemma preserveChanged [HasColimitsOfSize.{u,u} A] [IsFiltered J] [Abelian A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    (formula : Formula ((Functor.const Jᵒᵖ).obj X) (constCone Jᵒᵖ X) A)
    (hu : qcqs X U) (hc : IsColimit c) :
    Nonempty (IsColimit ((evalAt A (changed U)).mapCocone c)) := by
  -- The formula supplies the universal property over every slice of the index category.
  have good : (sectionFamily d c U).Good := by
    apply ETAA08.Family.of_over
    intro i
    exact (formula d (constantSystem d F)).2 c.pt (constantLegs d c)
      (constantColimit d c hc) i U hu
  refine ⟨IsColimit.ofExistsUnique ?_⟩
  intro s
  obtain ⟨f,hf,uniq⟩ := good.2.2.2 s.pt (fun i => s.ι.app i.unop) (by
    intro i j a
    change component d U (F.map a.unop) ≫ _ = _
    rw [component_eq]
    exact s.w a.unop)
  refine ⟨f,fun i => ?_,fun g hg => uniq g ?_⟩
  · have h := hf (op i)
    change component d U (c.ι.app i) ≫ _ = _ at h
    rw [component_eq] at h
    exact h
  · intro i
    change component d U (c.ι.app i.unop) ≫ _ = _
    rw [component_eq]
    exact hg i.unop

theorem sections : Specs.GeoVolumeTwo.EtaPresSections.sections.{u} := by
  intro X _ _ R _ U hu
  constructor
  intro J _ _
  let D := (Functor.const Jᵒᵖ).obj X
  have := IsCofiltered.isConnected Jᵒᵖ
  have : ∀ {i j : Jᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a) :=
    fun _ => inferInstanceAs (IsAffineHom (𝟙 X))
  have : ∀ i, CompactSpace (D.obj i) := fun _ => inferInstanceAs (CompactSpace X)
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun _ => inferInstanceAs (QuasiSeparatedSpace X)
  have formula := (EtaFiniteSite.sections D (constCone Jᵒᵖ X) (isLimitConstCone Jᵒᵖ X)).2 R
  have h : PreservesColimitsOfShape J (evalAt (ModuleCat.{u} R) (changed U)) := by
    constructor
    intro F
    constructor
    intro c hc
    exact preserveChanged EtaImages.continuity.1 c U formula hu hc
  -- Transport evaluation along the canonical identity base change isomorphism.
  exact preservesColimitsOfShape_of_natIso
    ((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).mapIso
      ((EtaImages.changeId X).app U).symm.op)

theorem compactFree : Specs.GeoVolumeTwo.EtaPresSections.compactFree.{u} := by
  intro X _ _ R _ U hu
  have h := sections X R U hu
  obtain ⟨e⟩ := EtaBasis.evaluationMod X R U
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso e.symm

end GeoVolumeTwo.EtaPresSections
