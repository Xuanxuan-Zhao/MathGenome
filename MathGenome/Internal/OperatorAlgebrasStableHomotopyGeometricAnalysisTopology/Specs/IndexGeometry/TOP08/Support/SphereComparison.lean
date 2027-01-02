import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FamilyExtension
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.Whitehead
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

noncomputable section
open CategoryTheory Limits HomotopicalAlgebra SSet MonoidalCategory CartesianMonoidalCategory
open scoped ContinuousMap Simplicial unitInterval SSet.modelCategoryQuillen
namespace IndexGeometry.TOP08.SphereSpec
open Ordered
set_option backward.isDefEq.respectTransparency false

abbrev BallBoundary (r : Rank) := ULift.{1} (TOP05.Spaces.sphere (r.val-1)).space
def Evaluation : Prop := ∀ r : Rank,
  P202Specs.Topology.HasHomotopyInverse (sSetTopAdj.counit.app (TopCat.of (BallBoundary r))).hom

variable {B L : Base} {E F : TopCat.{1}}

def HLP {Y : TopCat.{1}} (p : E ⟶ Y) : Prop :=
  ∀ (X : Type 1) [TopologicalSpace X] (a : C(X,E)) (h : C(I × X,Y)),
    (∀ x, p (a x) = h (0,x)) →
    ∃ k : C(I × X,E), (∀ x, k (0,x) = a x) ∧ ∀ z, p (k z) = h z

def Spherical (r : Rank) (p : E ⟶ |B|) : Prop :=
  HLP p ∧ ∀ b : |B|, Nonempty ({x : E // p x = b} ≃ₕ BallBoundary r)

abbrev total (p : E ⟶ |B|) := pullback (sSetTopAdj.unit.app B) (TopCat.toSSet.map p)
abbrev proj (p : E ⟶ |B|) : total p ⟶ B := pullback.fst _ _
abbrev ev (p : E ⟶ |B|) : total p ⟶ TopCat.toSSet.obj E := pullback.snd _ _

def Horns : Prop := ∀ (B : Base) (E : TopCat.{1}) (p : E ⟶ |B|),
  HLP p → Fibration (proj p)

def Fibres : Prop := ∀ (r : Rank) (B : Base) (E : TopCat.{1}) (p : E ⟶ |B|),
  Spherical r p → ∀ b : Δ[0] ⟶ B, SameType (pullback b (proj p)) (Sphere r)

variable (p : E ⟶ |B|) (q : F ⟶ |B|) (L : Base)
abbrev Ordinary := {f : C(E × |L|, F) // ∀ z, q (f z) = p z.1}
abbrev SimplicialMap := {f : total p ⊗ L ⟶ total q //
  f ≫ proj q = fst _ _ ≫ proj p}

def sample : C(|total p ⊗ L|, E × |L|) :=
  ((SSet.toTop.map (fst _ _ ≫ ev p) ≫ sSetTopAdj.counit.app E).hom.prodMk
    (SSet.toTop.map (snd _ _)).hom)

def Represents (f : Ordinary p q L) (g : SimplicialMap p q L) : Prop :=
  g.val ≫ ev q = sSetTopAdj.homEquiv _ _ (TopCat.ofHom (f.val.comp (sample p L)))

/- Prescribe faces in the base and in the finite parameter. -/
variable (A : B.Subcomplex) (K : L.Subcomplex)
def fixed (z : E × |L|) : Prop :=
  p z.1 ∈ Set.range (SSet.toTop.map A.ι) ∨ z.2 ∈ Set.range (SSet.toTop.map K.ι)

def agrees (g h : SimplicialMap p q L) : Prop :=
  ∀ i z, (proj p).app i z.1 ∈ A.obj i ∨ z.2 ∈ K.obj i → g.val.app i z = h.val.app i z

def simRel (g h : SimplicialMap p q L) : Prop :=
  ∃ H : (total p ⊗ L) ⊗ Δ[1] ⟶ total q,
    ι₀ ≫ H = g.val ∧ ι₁ ≫ H = h.val ∧ H ≫ proj q = fst _ _ ≫ g.val ≫ proj q ∧
    ∀ i z t, (proj p).app i z.1 ∈ A.obj i ∨ z.2 ∈ K.obj i →
      H.app i (z,t) = g.val.app i z

def topRel (f h : Ordinary p q L) : Prop :=
  ∃ H : f.val.Homotopy h.val, (∀ z, q (H z) = p z.2.1) ∧
    ∀ t z, fixed p L A K z → H (t,z) = f.val z

def Comparison : Prop :=
  ∀ (r s : Rank) (B L : Base) [B.Finite] [L.Finite] (E F : TopCat.{1})
    (p : E ⟶ |B|) (q : F ⟶ |B|), Spherical r p → Spherical s q →
    (∀ f : Ordinary p q L, ∃! g, Represents p q L f g) ∧
    ∀ (A : B.Subcomplex) (K : L.Subcomplex),
    (∀ (f h : Ordinary p q L) (g j : SimplicialMap p q L), Represents p q L f g → Represents p q L h j →
      (topRel p q L A K f h ↔ simRel p q L A K g j)) ∧
    ∀ (u : C({z // fixed p L A K z}, F)) (g : SimplicialMap p q L),
      (∀ z, q (u z) = p z.val.1) →
      (∀ z (hz : fixed p L A K (sample p L z)),
        (SSet.toTop.map (g.val ≫ ev q) ≫ sSetTopAdj.counit.app F) z = u ⟨sample p L z,hz⟩) →
      ∃ (f : Ordinary p q L) (j : SimplicialMap p q L), Represents p q L f j ∧
        (∀ z : {z // fixed p L A K z}, f.val z.val = u z) ∧ simRel p q L A K g j
end IndexGeometry.TOP08.SphereSpec
