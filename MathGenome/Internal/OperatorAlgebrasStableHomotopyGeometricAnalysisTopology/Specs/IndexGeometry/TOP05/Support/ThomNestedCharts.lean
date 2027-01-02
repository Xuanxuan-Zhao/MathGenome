import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSmashGeometry

noncomputable section
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Block Filtration Filtration.Reedy
open JointTopology.Bundles.Grass
variable {B : BU}

namespace OrderedSmash.Transition
def nextCompact (E : Exhaustion B) (n : ℕ) :
    Over (compactBase E ⟨n⟩) (compactBase E ⟨n+1⟩) :=
  ⟨⟨fun x => ⟨x.val,E.mono (leNext n) x.property⟩,continuous_subtype_val.subtype_mk _⟩,
    fun _ => rfl⟩
end OrderedSmash.Transition

structure FiniteChartBase (B : BU) where
  m : ℕ
  N : ℕ
  haus : T2Space (Plane ℂ m ↑N)
  j : C(Plane ℂ m ↑N,B.Space)
  inc : ∀ w, j w = B.tower.inc m (extendPlane le_top w)

def FiniteChartBase.base (D : FiniteChartBase B) : Base B :=
  letI := D.haus
  ⟨Plane ℂ D.m ↑D.N,D.j⟩

open OrderedSmash.Transition

def nestedChartsSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (T : Realization B) (E : Exhaustion B)
    (R : ThomRingSpec.Ring T.A),
  ∃ D : ℕ → FiniteChartBase B,
  let G := fun n => (D n).base
  ∃ (l : ∀ n : ℕ, Over (compactBase E ⟨n⟩) (G n))
    (u : ∀ n, Over (G n) (G (n+1)))
    (a : Filtration.Index → ℕ)
    (z : ∀ n, C((G n).X × (G n).X,B.Space))
    (d : ∀ n, ContinuousMap.Homotopy (z n) (box F (G n) (G n)).f)
    (c : ChartsAt F T E R),
    StrictMono a ∧ c.rank = a ∧
    ∀ n : ℕ, (l n).thenMap (u n) = (nextCompact E n).thenMap (l (n+1)) ∧
      Presented (G n) (a ⟨n⟩) ∧
      Placed R (G n) (G n) (a ⟨n⟩) (a ⟨n⟩) (z n) ∧
      Presented (target (G n) (G n) (z n)) (a ⟨n⟩ + a ⟨n⟩) ∧
      c.z ⟨n⟩ = (z n).comp (onPair (l n) (l n)) ∧
      ∀ t p, c.path ⟨n⟩ (t,p) = d n (t,onPair (l n) (l n) p)

end IndexGeometry.TOP05.ThomFunctor.Exterior
