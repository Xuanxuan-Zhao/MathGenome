import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEM
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBarCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureOne
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCup
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace JointTopology.Homotopy.Bar.Rational
open P202.Cellular P202Specs.Topology P202Specs.SingularChains P202Specs.CupProduct
open P202Specs.CohomologyPairs P202Specs.HurewiczOne
open P202Specs.UniversalCoefficientsCohomology (evaluation)
universe u
set_option backward.isDefEq.respectTransparency false
abbrev Z := Multiplicative ℤ
abbrev Q := Multiplicative ℚ

def stage (j : ℕ) : Z →* Q :=
  AddMonoidHom.toMultiplicative
    { toFun := fun z : ℤ => (z : ℚ) / (j.factorial : ℚ)
      map_zero' := by simp
      map_add' := by intros; simp [add_div] }

def stagesSpec : Prop :=
  (∀ j, Function.Injective (stage j)) ∧
  Monotone (fun j => (stage j).range) ∧ (∀ x : Q, ∃ j, x ∈ (stage j).range) ∧
  ∀ j z, stage (j+1) (Multiplicative.ofAdd (((j+1 : ℕ) : ℤ) * z)) =
    stage j (Multiplicative.ofAdd z)

def circleSpec : Prop := Nonempty (ContinuousMap.HomotopyEquiv (BG Z) Circle)

/-- In particular the stage transitions act by multiplication by j+1. -/
def transitionsSpec : Prop :=
  ∃ e : ∀ (G : Type) [CommGroup G], Additive G ≃+ HHureOne.Spec.H₁.obj (BG G),
    ∀ {G A : Type} [CommGroup G] [CommGroup A] (f : G →* A) (g : G),
      HHureOne.Spec.H₁.map (mapB f) (e G (Additive.ofMul g)) =
        e A (Additive.ofMul (f g))

def dualSpec : Prop :=
  ∀ (X : TopCat.{u}) (n : ℕ), Function.Bijective
    (evaluation ℚ ℚ (ordinaryComplex ℚ ℚ X) (n : ℤ))

/-- The homogeneous basis 1,v with v²=0, normalized on every based loop. -/
def exteriorSpec : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (m : HEM.Spec.Model Q 0 X),
    let Y := TopCat.of X
    ∃ (r : CohomologyRing ℚ Y) (v : H ℚ Y 1),
      letI := r.gradedRing
      Function.Bijective (fun t : ℚ => t • (GradedMonoid.GOne.one : H ℚ Y 0)) ∧
      Function.Bijective (fun t : ℚ => t • v) ∧
      (∀ n : ℕ, Subsingleton (H ℚ Y (n+2))) ∧ r.product 1 1 v v = 0 ∧
      ∃ c : (ordinaryCochains ℚ ℚ Y).cycles (1 : ℤ),
        (ordinaryCochains ℚ ℚ Y).homologyπ 1 c = v ∧
        ∀ a : Path m.point m.point,
          cocycleValue ℚ Y 1 c (Finsupp.single (pathSimplex (X := Y) a) 1) =
            (m.label ((HPi.Spec.oneEquiv m.point).symm (loopClass a))).toAdd

end JointTopology.Homotopy.Bar.Rational
