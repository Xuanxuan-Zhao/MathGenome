import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Hopf

noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Homotopy.HHopf
namespace IndexGeometry.TOP05.WhiteheadSpec
open HopfSpec

def vec (a b : ℂ) : V := WithLp.toLp 2 ![a,b]

def base : S := ⟨vec 1 0, by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, vec]⟩

abbrev z (x : S) := x.val 0
abbrev w (x : S) := x.val 1
def u (x : S) := z x + w x
def v (x : S) := z x - w x
def radius (x : S) := max ‖u x‖ ‖v x‖

/-- Homogeneous coordinates on CP¹. -/
def Represents (p : C(S,L)) (a b : ℂ) (l : L) : Prop :=
  ∃ y : S, p y = l ∧ ∃ c : ℂ, c ≠ 0 ∧ y.val = c • vec a b

/-- Radial identification with the bidisk boundary uses (-u/R,v/R).
On either face, fold takes the noncollapsed disk coordinate t to [t:1-|t|].
Multiplying homogeneous coordinates by -R or R clears the denominator. -/
def Fold (p : C(S,L)) (f : BasedMap (source base) (target p base)) : Prop :=
  ∀ x : S,
    (‖v x‖ = radius x → Represents p (u x) (↑‖u x‖ - ↑(radius x)) (f x)) ∧
    (‖u x‖ = radius x → Represents p (v x) (↑(radius x) - ↑‖v x‖) (f x))

def whitehead : Prop :=
  ∀ p, Projection p →
    ∃ f : BasedMap (source base) (target p base), Fold p f ∧
      (∃ g : BasedMap (source base) (source base), Degree g 2 ∧
        f.hom.HomotopicRel ((eta p base).comp g).hom {base}) ∧
      (suspMap f).hom.HomotopicRel (ContinuousMap.const _ (suspension (target p base)).point)
        {(suspension (source base)).point}

end IndexGeometry.TOP05.WhiteheadSpec
