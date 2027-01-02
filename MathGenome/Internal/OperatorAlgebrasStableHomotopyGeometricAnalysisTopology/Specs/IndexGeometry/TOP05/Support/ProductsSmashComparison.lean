import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.ProductPairs
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains
open Top03.Products.Expected
open scoped unitInterval
universe u v

namespace IndexGeometry.TOP05.SmashSpec
open OrdinarySpec
set_option backward.isDefEq.respectTransparency false
open private continuous_from_kification_id from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable (X Y : BasedSpace.{u})
abbrev pt : Pair := ⟨X.space,{X.point}⟩
abbrev prod (P Q : Pair.{u}) := (productSubspaces P Q).unionPair
abbrev fat := prod (pt X) (pt Y)
abbrev kFat : Pair := ⟨(Spaces.product X Y).space,(fat X Y).subspace⟩
def forgetK : kFat X Y ⟶ fat X Y :=
  ⟨@TopCat.ofHom (X × Y) (X × Y) (TopologicalSpace.compactlyGenerated.{u} _) instTopologicalSpaceProd (@ContinuousMap.mk _ _ (TopologicalSpace.compactlyGenerated.{u} (X × Y)) instTopologicalSpaceProd id (@continuous_from_kification_id (X × Y) instTopologicalSpaceProd)),fun _ h => h⟩
def collapse : kFat X Y ⟶ pt (Spaces.smashProduct X Y) :=
  letI : TopologicalSpace (X × Y) := TopologicalSpace.compactlyGenerated.{u} (X × Y)
  ⟨TopCat.ofHom ⟨fun p => SpaceBridge.smashPoint X Y p.1 p.2, continuous_quot_mk⟩,
    by intro p h; exact Quot.sound (r := collapseRel fun p : X × Y => p.1 = X.point ∨ p.2 = Y.point) ⟨h,Or.inl rfl⟩⟩

abbrev W := {p : I × X // p.1 = 0 ∨ p.2 = X.point}
abbrev tip : BasedSpace := based (W X) ⟨(1,X.point),Or.inr rfl⟩
abbrev thick : Pair := ⟨(tip X).space,{p : W X | (1/2 : ℝ) < p.val.1.val}⟩
def down : thick X ⟶ pt X :=
  ⟨TopCat.ofHom ⟨fun p => p.val.2,continuous_snd.comp continuous_subtype_val⟩,by
    intro p h
    exact p.property.resolve_left (by
      intro e
      change (1/2 : ℝ) < p.val.1.val at h
      rw [e] at h
      norm_num at h)⟩
def downProd : prod (thick X) (thick Y) ⟶ fat X Y :=
  (productPairMap (down X) (down Y)).unionMap

variable {X Y} {X' Y' : BasedSpace.{u}}
def pointed (f : BasedMap X X') : pt X ⟶ pt X' :=
  ⟨TopCat.ofHom f.hom,by rintro _ rfl; exact f.point_eq⟩
def thickMap (f : BasedMap X X') : thick X ⟶ thick X' :=
  ⟨TopCat.ofHom ⟨fun p => ⟨(p.val.1,f p.val.2),p.property.imp_right fun e =>
    (congrArg f e).trans f.point_eq⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (f.hom.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩,
    fun _ h => h⟩
def fatMap (f : BasedMap X X') (g : BasedMap Y Y') : fat X Y ⟶ fat X' Y' :=
  (productPairMap (pointed f) (pointed g)).unionMap

def natural : Prop :=
  ∀ {X Y X' Y' : BasedSpace.{u}} (f : BasedMap X X') (g : BasedMap Y Y'),
    thickMap f ≫ down X' = down X ≫ pointed f ∧
    (productPairMap (thickMap f) (thickMap g)).unionMap ≫ downProd X' Y' =
      downProd X Y ≫ fatMap f g ∧
    ∃ (p : kFat X Y ⟶ kFat X' Y') (s : BasedMap (Spaces.smashProduct X Y)
      (Spaces.smashProduct X' Y')),
      p ≫ forgetK X' Y' = forgetK X Y ≫ fatMap f g ∧
      p ≫ collapse X' Y' = collapse X Y ≫ pointed s

def comparison : Prop :=
  ∀ (X Y : BasedSpace.{u}), Nonempty (Spaces.basedCells X) →
    Nonempty (Spaces.basedCells Y) →
    IsOpen (thick X).subspace ∧ IsOpen (thick Y).subspace ∧
    ∀ (k : Type v) [Field k],
      isoOnGroups (relativeMap sing (down X)) k ∧
      isoOnGroups (relativeMap sing (down Y)) k ∧
      isoOnGroups (relativeMap sing (downProd X Y)) k ∧
      isoOnGroups (relativeMap sing (forgetK X Y)) k ∧
      isoOnGroups (relativeMap sing (collapse X Y)) k
end IndexGeometry.TOP05.SmashSpec
