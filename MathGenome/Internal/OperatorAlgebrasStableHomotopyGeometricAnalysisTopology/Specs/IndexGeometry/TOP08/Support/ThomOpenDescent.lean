import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomSectionChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomAcyclicModels

noncomputable section
open CategoryTheory P202Specs.RelativeSingularChains IndexGeometry.TOP05.OrdinarySpec
namespace IndexGeometry.TOP08.ThomOpenDescent
open ThomFamily ThomSectionChains ThomAcyclicModels.Spec
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A B D X Y Z : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)} {r : C(D,Z)}

lemma chainComp (s : Square p q) (t : Square q r) :
    ThomSectionChains.map s ≫ ThomSectionChains.map t = ThomSectionChains.map (t.comp s) := by
  have e : pairMap (t.comp s) = pairMap s ≫ pairMap t := by
    apply PairMap.ext
    ext z
    induction z using Quot.ind with
    | _ w => rcases w with (x|x)|⟨t,a⟩ <;> rfl
  unfold ThomSectionChains.map
  rw [e]
  exact ((relativeFunctor sing).map_comp _ _).symm

def arrow (p : C(A,X)) {H J : Over X} (g : H ⟶ J) :
    Square (pull p H.hom.hom) (pull p J.hom.hom) :=
  overMap p _ _ g.left.hom (fun y => ConcreteCategory.congr_hom (Over.w g) y)

def changeBase (s : Square p q) (H : Over X) :
    Square (pull p H.hom.hom) (pull q ((Over.map (TopCat.ofHom s.base)).obj H).hom.hom) :=
  ⟨⟨fun z => ⟨(z.val.1,s.total z.val.2),
    (congrArg s.base z.property).trans (s.comm _).symm⟩,
    (continuous_subtype_val.fst.prodMk (s.total.continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩,
    .id _,fun _ => rfl⟩

def restrict (H : Over X) (U : Set H.left) : Over X :=
  Over.mk (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(TopCat.of U,H.left)) ≫ H.hom)

namespace Expected
def raw (p : C(A,X)) : Over X ⥤ Ch.{u} where
  obj H := K (pull p H.hom.hom)
  map g := ThomSectionChains.map (arrow p g)
  map_id H := by
    have e : pairMap (arrow p (𝟙 H)) = 𝟙 _ := by
      apply PairMap.ext
      ext z
      induction z using Quot.ind with
      | _ w => rcases w with (x|x)|⟨t,a⟩ <;> rfl
    unfold ThomSectionChains.map
    rw [e]
    exact (relativeFunctor sing).map_id _
  map_comp g h := (chainComp (arrow p g) (arrow p h)).symm

def diagram (p : C(A,X)) (k : ℤ) := raw p ⋙ up k
def diagramType := ∀ {A X : TopCat.{u}}, C(A,X) → ℤ → Over X ⥤ Ch.{u}

def diagramMap (s : Square p q) (k : ℤ) :
    diagram p k ⟶ Over.map (TopCat.ofHom s.base) ⋙ diagram q k where
  app H := (up k).map (ThomSectionChains.map (changeBase s H))
  naturality H J g := by
    change (up k).map _ ≫ (up k).map _ = (up k).map _ ≫ (up k).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (up k).map
    exact (chainComp (arrow p g) (changeBase s J)).trans
      (chainComp (changeBase s H) (arrow q ((Over.map (TopCat.ofHom s.base)).map g))).symm

def diagramMapType := ∀ {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)}
  (s : Square p q) (k : ℤ), diagram p k ⟶ Over.map (TopCat.ofHom s.base) ⋙ diagram q k

def glue : Prop := ∀ {A X : TopCat.{u}} (p : C(A,X)) (k : ℤ)
  (F : S X ⟶ diagram p k) (H : Over X) (U V : Set H.left),
  IsOpen U → IsOpen V → U ∪ V = Set.univ →
  QuasiIso (F.app (restrict H U)) → QuasiIso (F.app (restrict H V)) →
  QuasiIso (F.app (restrict H (U ∩ V))) → QuasiIso (F.app H)

def empty : Prop := ∀ {A X : TopCat.{u}} (p : C(A,X)) (k : ℤ)
  (F : S X ⟶ diagram p k) (H : Over X), IsEmpty H.left → QuasiIso (F.app H)
