import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_10

noncomputable section
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.Characteristic
open ProjectiveFormula Bundles.LineEuler Bundles.LineSpaces
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe w
variable {K R : Type} [RCLike K] [CommRing R] {d : ℕ}
  (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
  {X : Type w} [TopologicalSpace X] (V : VBundle K X)

def IsCoeff (a : Coeff V R d) : Prop :=
  ∃ π : P V ⟶ TopCat.of X, Projection V π ∧
    ∃ v : H R (P V) d, Euler V std v ∧ Equation V π μ v a

def coeff : Coeff V R d :=
  Classical.epsilon (IsCoeff μ std V)

def classes (i : ℕ) : H R (TopCat.of X) (d*i) := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  by_cases h : i = 0
  · exact (show 0 = d*i by simp [h]) ▸ (GradedMonoid.GOne.one : H R (TopCat.of X) 0)
  by_cases k : i ≤ V.rank
  · exact (show d*(V.rank - (V.rank-i)) = d*i by rw [Nat.sub_sub_self k]) ▸
      coeff μ std V ⟨V.rank-i, by omega⟩
  exact 0

abbrev sw (ν : NaturalCohomologyRing.{0,w} (ZMod 2)) {B : Type w} [TopologicalSpace B]
    (W : VBundle ℝ B) := classes ν (d := 1) (fun z => z 0) W
abbrev chern (ν : NaturalCohomologyRing.{0,w} ℤ) {B : Type w} [TopologicalSpace B]
    (W : VBundle ℂ B) := classes ν (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) W

def Laws : Prop :=
  letI := (μ.ring (TopCat.of X)).gradedRing
  IsCoeff μ std V (coeff μ std V) ∧
  (∀ a, IsCoeff μ std V a → a = coeff μ std V) ∧
  (∀ j : Fin V.rank, classes μ std V (V.rank-j.val) = coeff μ std V j) ∧
  classes μ std V 0 = (GradedMonoid.GOne.one : H R (TopCat.of X) 0) ∧
  (∀ i, V.rank < i → classes μ std V i = 0) ∧
  ∀ {Y : Type w} [TopologicalSpace Y] (g : C(Y,X)) (i : ℕ),
    classes μ std (V.pullback g) i = hPullback R (TopCat.ofHom g) _ (classes μ std V i)

def realType : Prop := ∀ (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    {B : Type w} [TopologicalSpace B] (W : VBundle ℝ B),
    Laws ν (d := 1) (fun z => z 0) W

def complexType : Prop := ∀ (ν : NaturalCohomologyRing.{0,w} ℤ)
    {B : Type w} [TopologicalSpace B] (W : VBundle ℂ B),
    Laws ν (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) W

attribute [-instance] AddCommGroup.toIntModule
open Bundles.LineClass (Classifies AdditiveLaws Taut)
def realLineType : Prop :=
  ∃ E : Classes ℝ (ZMod 2) 1,
    (∀ {Y : Type} [TopologicalSpace Y] (V : VBundle ℝ Y) (h : V.rank = 1),
      RealEuler V h (E V h) ∧ (∀ ν : NaturalCohomologyRing.{0,0} (ZMod 2), sw ν V 1 = E V h) ∧
      (∃ d, E V.dual d = E V h) ∧
      ∀ (W : VBundle ℝ Y) (k : W.rank = 1), ∃ t, E (V.tensor W) t = E V h + E W k) ∧
    ∃ w, res ℝ (ZMod 2) 1 w ≠ 0 ∧
      Classifies w (fun V h => E V h) ∧ AdditiveLaws (fun V h => E V h)

def complexLineType : Prop :=
  ∃ E : Classes ℂ ℤ 2,
    (∀ {Y : Type} [TopologicalSpace Y] (V : VBundle ℂ Y) (h : V.rank = 1),
      ComplexEuler V h (E V h) ∧ (∀ ν : NaturalCohomologyRing.{0,0} ℤ, chern ν V 1 = E V h) ∧
      (∃ d, E V.dual d = -E V h) ∧
      (∀ (W : VBundle ℂ Y) (k : W.rank = 1), Conjugate V W → E W k = -E V h) ∧
      ∀ (W : VBundle ℂ Y) (k : W.rank = 1), ∃ t, E (V.tensor W) t = E V h + E W k) ∧
    ∃ a, Classifies a (fun V h => E V h) ∧ AdditiveLaws (fun V h => E V h) ∧
      ∃ g, fundamental g ∧ eval (res ℂ ℤ 2 a) g = -1 ∧
        ∀ (T : VBundle ℂ (Infinite ℂ)), Taut T → T.rank = 1 →
          ∃ d, eval (E (T.pullback (incl ℂ)).dual d) g = 1

end JointTopology.Characteristic
