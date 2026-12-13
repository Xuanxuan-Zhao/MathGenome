import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversion
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOT03
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotation

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial AlgebraicGeometry
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Stabilization
open Extension CompactSmash Motivic MotSite

variable {k : Type u} [Field k] {M : Model k}

/-- Pointed objects presented by collapsing the freely pointed section. -/
def Marked (p : Pointed.Construction M) {X Y : Site k} (s : X ⟶ Y)
    (x : Vertex (category p)) : Prop :=
  Cofiber ((generators p).app _ (nerve.edgeMk s).edge) x

def One (d : MOT03.Coordinates k) (s : d.T ⟶ d.W) : Prop :=
  MotSite.arrow s ≫ MotSite.arrow d.puncture ≫ d.affine.hom =
    AffineSpace.homOfVector (obj d.T).hom (fun _ : PUnit.{u+1} => 1)

def Factors (p : Pointed.Construction M) (T G S : Vertex (category p)) : Prop :=
  ∃ (z e : Vertex (category p)) (susp : category p ⟶ category p),
    Rotation.Zero z ∧ UnitObject p.sm e ∧ Rotation.Suspension z susp ∧
    Inverse.Same (susp.app _ e) S ∧ Inverse.Same (susp.app _ G) T ∧
    Inverse.Same (p.sm.app _ (S,G)) T

def StableTarget (D : SM.{u}) (t g s : Vertex (base D)) : Prop :=
  ∃ (z e v w : Vertex (base D)) (m : base D ⊗ base D ⟶ base D)
      (S : base D ⟶ base D),
    Rotation.Zero z ∧ Rotation.FiniteComplete (base D) ∧
    Inverse.UnitAt D.val e ∧ Inverse.ProductAt D.val t v e ∧
    Inverse.ProductAt D.val g v w ∧ Inverse.ProductAt D.val s w e ∧
    Day.Tensor D m ∧ Day.Separately.{u,u+1} m ∧
    Rotation.Suspension z S ∧ NaturallyEquivalent S (lift (SSet.const s) (𝟙 _) ≫ m) ∧
    CategoricalEquivalence S ∧ Rotation.Stable (base D)

def Expected.stabilization : Prop :=
  ∀ (k : Type u) [Field k], ∃ (M : Model k) (p : Pointed.Construction M)
      (d : MOT03.Coordinates k) (a : d.T ⟶ d.W) (T G S : Vertex (category p)),
    MOT03.Nisnevich M ∧ MOT03.Cofiber M d ∧ One d a ∧
    Marked p d.infinity T ∧ Marked p a G ∧ Factors p T G S ∧
    ∃ (C D : SM.{u}) (e : base C ⟶ category p) (x : Vertex (base C))
      (j : Vertex (strong C D)) (F : base C ⟶ base D) (σ : category p ⟶ base D),
      Tensor C p.sm e ∧ Inverse.Same (e.app _ x) T ∧ Presentable.{u+1,u} (base D) ∧
      Underlying j F ∧ Relations.Preserves.{u+1,u} F ∧ NaturallyEquivalent (e ≫ σ) F ∧
      Relations.Preserves.{u+1,u} σ ∧ Inversion.Universal x j ∧
      StableTarget D (σ.app _ T) (σ.app _ G) (σ.app _ S)

end GeoVolumeTwo.Mot.Stabilization
