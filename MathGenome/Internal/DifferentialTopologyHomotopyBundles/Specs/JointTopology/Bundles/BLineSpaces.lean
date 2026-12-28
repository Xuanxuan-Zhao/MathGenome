import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology

noncomputable section
namespace JointTopology.Bundles.LineSpaces
open Grass Projective P202.Cellular P202Specs.CohomologyPairs P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

/-- Projective space of finite-support lines with the final topology. -/
abbrev Infinite (K : Type) [RCLike K] := Grass.Plane K 1 ⊤

def incl (K : Type) [RCLike K] : C(Lines K 1, Infinite K) :=
  ⟨extendPlane le_top, continuous_iSup_rng (i := 2) continuous_coinduced_rng⟩

def labelled (K : Type) [RCLike K] (A : Type) [AddCommGroup A] (j : ℕ) : Prop :=
  ∃ S : Schubert.Model K 1, letI := S.cw
    Nonempty (Homotopy.HEM.Spec.Model (Multiplicative A) j (Infinite K))

def realEMType : Prop := labelled ℝ (ZMod 2) 0
def complexEMType : Prop := labelled ℂ ℤ 1

def halfTurnType : Prop :=
  ∃ (v : C(I, Projective.Sphere ℝ 1)) (l : C(I, Lines ℝ 1)),
    (∀ t, (v t).val 0 = Real.cos (Real.pi * t) ∧ (v t).val 1 = Real.sin (Real.pi * t)) ∧
    (∀ t, (l t).space = Submodule.span ℝ {pad (n := 1) (fun i => (v t).val i)}) ∧
    l 0 = l 1 ∧ (v 1).val = -(v 0).val ∧ v 0 ≠ v 1

open P202Specs.RealProjectiveHomology in
/-- The hemisphere attaches along the antipodal quotient. Its cellular
incidence in degree two reduces to zero. -/
def realCellsType : Prop :=
  (∃ C, StandardCW 2 C ∧ CellularCalculation 2 C) ∧
  (∀ x y, quotientMap 1 x = quotientMap 1 y ↔ x.val = y.val ∨ x.val = -y.val) ∧
  incidence 2 = 2 ∧ (incidence 2 : ZMod 2) = 0

def complexCellsType : Prop :=
  ∃ S : Schubert.Model ℂ 1, letI := S.cw
    ∀ j : ℕ, Nonempty (Unique (Cell (Infinite ℂ) (2*j))) ∧ IsEmpty (Cell (Infinite ℂ) (2*j+1))

abbrev res (K R : Type) [RCLike K] [CommRing R] (q : ℤ) :=
  ((ordinaryCohomologyFunctor R R q).map (TopCat.ofHom (incl K)).op).hom

def realRestrictionType : Prop :=
  Function.Bijective (res ℝ (ZMod 2) 1) ∧
  ∃! w, res ℝ (ZMod 2) 1 w ≠ 0

abbrev CP := Lines ℂ 1
abbrev eval := P202Specs.UniversalCoefficientsCohomology.evaluation ℤ ℤ
  (ordinaryComplex ℤ ℤ (TopCat.of CP)) 2

def fundamental (g : homology ℤ ℤ (TopCat.of CP) 2) : Prop :=
  ∃ (G : Geometry ℂ 1 2) (s : DetData.LocalSigns G.model)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth G.model)),
    (∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im) ∧
    (∀ i p, s.sign (G.chart i) (G.smooth i) p = true) ∧
    OrientationSpec.Matches ℤ s o.val ∧
    HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ CP 2 g)

def complexRestrictionType : Prop :=
  Function.Bijective (res ℂ ℤ 2) ∧
  ∃ g, fundamental g ∧ Function.Bijective (fun a => eval a g) ∧
    ∃! c, eval (res ℂ ℤ 2 c) g = -1

end JointTopology.Bundles.LineSpaces
