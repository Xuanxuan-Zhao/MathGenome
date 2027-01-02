import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HomotopyLES
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHopf

noncomputable section
open JointGeometry.Spectra.Specs JointTopology JointTopology.Homotopy HHopf
open JointTopology.Bundles Projective P202Specs.Topology P202Specs.CupProduct
namespace IndexGeometry.TOP05.HopfSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def Projection (p : C(S,L)) : Prop :=
  ∃ a : C(S,F), (∀ x j, Grass.columns (a x) 0 (j : Fin 2).val = x.val j) ∧
    ∀ x, p x = Grass.spanMap (a x)

abbrev source (x : S) := based S x
abbrev target (p : C(S,L)) (x : S) := based L (p x)
abbrev eta (p : C(S,L)) (x : S) : BasedMap (source x) (target p x) := ⟨p,rfl⟩

def fibration : Prop :=
  Nonempty (S ≃ₜ Spaces.sphere 3) ∧
  ∃ p : C(S,L), Projection p ∧ Nonempty (L ≃ₜ B) ∧ (∃ h : CompactlyGeneratedSpace L, letI := h; C1_5.Spec.IsSerreFibration p) ∧
    (∀ l, Nonempty (Circle ≃ₜ {y : S // p y = l})) ∧
    ∀ x, Function.Bijective (higherInduced 2 (C1_8.Spec.proj p x))

abbrev Gen {A : Type} [AddCommGroup A] (a : A) :=
  Function.Bijective (fun k : ℤ => k • a)

abbrev pull {X Y : BasedSpace.{0}} (f : BasedMap X Y) (n : ℕ) :=
  hPullback ℤ (TopCat.ofHom f.hom) n

def Degree {x : S} (g : BasedMap (source x) (source x)) (k : ℤ) :=
  ∀ a, pull g 3 a = k • a

def classification : Prop :=
  ∀ p, Projection p → ∀ x : S,
    (∃ a : H ℤ (TopCat.of S) 3, Gen a) ∧
    ∃ u : HigherPi 3 S x,
      Function.Bijective (fun k : ℤ => u ^ k) ∧
      Function.Bijective (fun k : ℤ => higherInduced 2 (C1_8.Spec.proj p x) u ^ k) ∧
      (∀ k, ∃ g : BasedMap (source x) (source x), Degree g k) ∧
      (∀ (g : BasedMap (source x) (source x)) k,
        Degree g k ↔ higherInduced 2 (⟨g.hom,g.point_eq⟩ : PointedMap S S x x) u = u ^ k) ∧
      ∀ f : BasedMap (source x) (target p x), ∃! k : ℤ,
        ∃ g : BasedMap (source x) (source x), Degree g k ∧
          f.hom.HomotopicRel ((eta p x).comp g).hom {x}

abbrev RingData := NaturalCohomologyRing.{0,0} ℤ
abbrev square (μ : RingData) {X : TopCat.{0}} (a : H ℤ X 2) :=
  (μ.ring X).product 2 2 a a

def positive : Prop :=
  Nonempty RingData ∧ ∀ μ : RingData, ∃ v : H ℤ (TopCat.of (Lines ℂ 2)) 2,
    ComplexProjectiveSpec.finitePresentation μ 2 v ∧ Gen v ∧ Gen (square μ v)

abbrev cp (p : C(S,L)) (x : S) :=
  based (Lines ℂ 2) (Projective.inclusion (n := 1) (m := 2) (by decide) (p x))

def cone : Prop :=
  ∀ p, Projection p → ∀ x : S,
    ∃ (q : BasedMap (cp p x) (mappingCone (eta p x)))
      (r : BasedMap (mappingCone (eta p x)) (cp p x)),
      (q.comp r).hom.HomotopicRel (ContinuousMap.id _) {(mappingCone (eta p x)).point} ∧
      (r.comp q).hom.HomotopicRel (ContinuousMap.id _) {(cp p x).point} ∧
      (∀ y : L, q (Projective.inclusion (n := 1) (m := 2) (by decide) y) =
        coneInclusion (eta p x) y) ∧
      ∀ μ : RingData, ∃ a : H ℤ (mappingCone (eta p x)).space 2,
        Gen a ∧ Gen (square μ a) ∧
        ComplexProjectiveSpec.finitePresentation μ 2 (pull q 2 a)

/-- A single suspension orientation fixes the sign simultaneously on all cones. -/
def invariant : Prop :=
  ∀ p, Projection p → ∀ (x : S) (μ : RingData),
    ∃ b : H ℤ (suspension (source x)).space 4, Gen b ∧
      ∀ (g : BasedMap (source x) (source x)) (k : ℤ), Degree g k →
      ∀ f : BasedMap (source x) (target p x), f.hom.HomotopicRel ((eta p x).comp g).hom {x} →
      ∃ (d : BasedMap (mappingCone f) (suspension (source x)))
        (a : H ℤ (mappingCone f).space 2),
        CofiberSpec.Boundary f d ∧ Gen a ∧ Gen (pull (coneInclusion f) 2 a) ∧
        Gen (pull d 4 b) ∧ square μ a = k • pull d 4 b

end IndexGeometry.TOP05.HopfSpec
