import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaObstruction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLowEdge
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA03

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus GeoVolumeTwo.Etale.Obstruction
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Etale.Pieces
open Low
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {V S U T O : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U) (j : O ⟶ T)

abbrev e := pullback.fst g (vertical p b)
abbrev k := pullback.snd g (vertical p b)
def align : pullback g (vertical p b) ≅ pullback p (g ≫ b) :=
  ((IsPullback.of_hasPullback g (vertical p b)).paste_vert
    (IsPullback.of_hasPullback p b).flip).flip.isoPullback

abbrev l := pullback.fst j (vertical p (g ≫ b))
abbrev d := pullback.snd j (vertical p (g ≫ b)) ≫ (align p b g).inv

lemma top : l p b g j ≫ j = d p b g j ≫ e p b g := by
  unfold d e align
  rw [Category.assoc, IsPullback.isoPullback_inv_snd]
  exact pullback.condition

lemma outer : l p b g j ≫ j ≫ g = (d p b g j ≫ k p b g) ≫ vertical p b := by
  rw [← Category.assoc, top, Category.assoc, Category.assoc, show e p b g ≫ g =
    k p b g ≫ vertical p b from pullback.condition, Category.assoc (d p b g j)]
  exact (Category.assoc _ _ _).symm

abbrev target {C D : Type*} [Category* C] [Category* D] {A B : C ⥤ D} (_ : A ⟶ B) := B
abbrev mate (q : ℕ) (F : AbSheaf T) := (comparisonAt s p b g q).app F

abbrev onPiece (q : ℕ) (M : AbSheaf O) :=
  (homologyFunctor _ (q : ℤ)).map ((s.bc (outer p b g j)).app (one M))

/-- Pullback on the right side of the comparison, via the unit for j and
the base change mate for the upper square, followed by composition. -/
def restrictD {F : AbSheaf T} {M : AbSheaf O}
    (f : F ⟶ (direct AddCommGrpCat.{u} c j).obj M) :=
  (push AddCommGrpCat.{u} c (k p b g)).map
    ((s.pull (e p b g)).map ((singleFunctor _ 0).map f ≫ row s j M) ≫
      (s.bc (top p b g j)).app (one M)) ≫
    (s.comp (d p b g j) (k p b g) _ rfl).hom.app _

def survives (q : ℕ) (F : AbSheaf T) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (v : Point (pullback p b) Ω) (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F)) : Prop :=
  (stalkAb v).map ((homologyFunctor _ (q : ℤ)).map
    (restrictD s p b g j ((s.adj j).unit.app F)) ≫
      cokernel.π (onPiece s p b g j q ((inverseImage AddCommGrpCat.{u} j).obj F))) x ≠ 0
end GeoVolumeTwo.Etale.Pieces

namespace Specs.GeoVolumeTwo.EtaSurvivalPieces
open _root_.GeoVolumeTwo.Etale.Pieces
def result : Prop :=
  ∀ {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    {V S : Scheme.{u}} (p : V ⟶ S) (n : ℤ) (q : ℕ), 0 < q → lower s p n q →
  ∀ {U T O Z : Scheme.{u}} (b : U ⟶ S) (g : T ⟶ U) [QuasiCompact g] [QuasiSeparated g]
    (j : O ⟶ T) [IsOpenImmersion j] [QuasiCompact j] (i : Z ⟶ T) [IsClosedImmersion i],
    Set.range i = (Set.range j)ᶜ →
  ∀ (F : AbSheaf T), n • 𝟙 F = 0 →
  ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (v : Point (pullback p b) Ω)
    (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F)),
    (stalkAb v).map (cokernel.π (mate s p b g q F)) x ≠ 0 →
    survives s p b g j q F v x ∨ survives s p b g i q F v x
end Specs.GeoVolumeTwo.EtaSurvivalPieces
