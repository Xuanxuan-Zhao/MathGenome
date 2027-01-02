import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RelativeK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_1

noncomputable section
namespace IndexGeometry.TOP05.GluingSpec
open RelativeKSpec BundleKSpec JointGeometry.Spectra.Specs
universe u
variable {X : Type u} [TopologicalSpace X] {A : Set X}

def collapse (A : Set X) (h : IsClosed A) : C(X, pairSpace A h) := by
  classical
  unfold pairSpace
  by_cases ha : A.Nonempty
  · rw [dif_pos ha]
    exact ⟨Quot.mk (collapseRel (· ∈ A)), continuous_quot_mk⟩
  · rw [dif_neg ha]
    exact ⟨Sum.inl, continuous_inl⟩

def Represents (D : Family X) (E : PlaneBundle ℂ X) : Prop :=
  Nonempty (Identification D (single E) (ContinuousMap.id X) (ContinuousMap.id X))

/-- The even bundle descends after adding the same complement to both
sides. In the chosen frame at the basepoint, the descended identification
on A is exactly the stabilized seam. -/
def Descends (h : IsClosed A) (a : Triple A) (G : PlaneBundle ℂ (pairSpace A h))
    (r : ℕ) : Prop :=
  ∃ D : PlaneBundle ℂ X,
    let b := directSum a (neutral A (single D) (.atom D))
    ∃ (l : Identification b.E (single G) (ContinuousMap.id X) (collapse A h))
      (k : Identification b.F (single (.trivial ℂ X r)) (ContinuousMap.id X) (ContinuousMap.id X))
      (s : (Fin r → ℂ) ≃ₗ[ℂ] G.Fiber (pairSpace A h).point),
      ∀ (x : A) v, G.point (collapse A h x.val) (l.e x.val v) =
        G.point (pairSpace A h).point (s (k.e x.val (b.seam.e x v)))

def gluingType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : Set X) (h : IsClosed A),
    ∃ (e : RelativeKSpec.Classes A ≃ RelativeKSpec.relative A h)
      (p : Group ℂ (pairSpace A h) →+ K0 X),
      (∀ G, p (ofBundle G) = ofBundle (G.pullback (collapse A h))) ∧
      (∀ a b, e (add a b) = e a + e b) ∧
      (∀ a : Triple A, ∃ E F, Represents a.E E ∧ Represents a.F F ∧
        p (e (RelativeKSpec.mk a)).val = ofBundle E - ofBundle F) ∧
      ∀ (a : Triple A) (z : RelativeKSpec.relative A h),
        e (RelativeKSpec.mk a) = z ↔ ∃ G r, Descends h a G r ∧
          z.val = ofBundle G - ofBundle (.trivial ℂ (pairSpace A h) r)

end IndexGeometry.TOP05.GluingSpec
