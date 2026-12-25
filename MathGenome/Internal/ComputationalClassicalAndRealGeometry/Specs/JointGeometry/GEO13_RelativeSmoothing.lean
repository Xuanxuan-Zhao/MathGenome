import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Grassmann
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Homotopy.Basic

open Set Matrix Topology
open scoped Matrix.Norms.Elementwise ContDiff Manifold

namespace JointGeometry.RelativeSmoothing

open UniversalBundle

/-- Matrix and vector coordinates of the disk, scaled by the distance parameter
(1-\|v\|^2) so that they descend continuously across the collapsed sphere. -/
abbrev ThomCoordinates (N : ℕ) := ℝ × (Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ))

def diskCoordinates {n N : ℕ} (d : Disk n (Fin N)) : ThomCoordinates N :=
  let a := 1 - squaredLength d.val.val.2
  (a, a • d.val.val.1.val, a • d.val.val.2)

def coordinates {n N : ℕ} : FiniteThom n (Fin N) → ThomCoordinates N :=
  Quot.lift (Sum.elim (fun _ => 0) diskCoordinates) (by
    intro a b hab
    have hzero : ∀ z : Unit ⊕ Disk n (Fin N),
        Sum.elim (fun _ => True) onSphere z →
          Sum.elim (fun _ => (0 : ThomCoordinates N)) diskCoordinates z = 0 := by
      intro z hz
      cases z with
      | inl => rfl
      | inr d =>
        change squaredLength d.val.val.2 = 1 at hz
        simp [diskCoordinates, hz]
    exact (hzero a hab.1).trans (hzero b hab.2).symm)

/-- The image of the zero vectors in the actual finite-stage quotient. -/
def zeroSection (n N : ℕ) : Set (FiniteThom n (Fin N)) :=
  diskClass onSphere '' {d : Disk n (Fin N) | d.val.val.2 = 0}

/-- Smoothness in the ambient Euclidean coordinates, using the identity chart. -/
abbrev smoothOn {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
    (f : M → ThomCoordinates N) (s : Set M) : Prop :=
  @ContMDiffOn ℝ _ _ _ _ _ _ I _ _ _ _ _ _ _ _ (𝓘(ℝ, ThomCoordinates N))
    _ _ (chartedSpaceSelf _) ∞ f s

/-- Relative smoothing on a compact smooth source, including a sphere and a
sphere times the interval. A closed collar to be held fixed is contained,
where smoothing is required, in an open region already smooth for the map.
Smoothness in the noncollapsed bundle can be measured by the displayed
coordinates, which recover the projector and vector by dividing by the
positive first coordinate. -/
def relativeSmoothingType : Prop :=
  ∀ (n N : ℕ) (E H M : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    (f : C(M, FiniteThom n (Fin N))) (V U A F : Set M) (ε : ℝ),
    IsOpen V → IsOpen U → IsOpen A → IsClosed F →
    f ⁻¹' zeroSection n N ⊆ V → closure V ⊆ U →
    U ⊆ {x | f x ≠ basepoint onSphere} →
    F ∩ closure V ⊆ A → smoothOn I (coordinates ∘ f) A → 0 < ε →
    ∃ (g : C(M, FiniteThom n (Fin N)))
      (h : f.HomotopyRel g (Uᶜ ∪ F)),
      smoothOn I (coordinates ∘ g) V ∧
      (∀ t : unitInterval, ∀ x : M,
        dist (coordinates (h (t, x))) (coordinates (f x)) < ε) ∧
      (∀ t : unitInterval, ∀ x ∈ U, h (t, x) ≠ basepoint onSphere) ∧
      ∀ t : unitInterval, ∀ x : M, h (t, x) ∈ zeroSection n N → x ∈ V

end JointGeometry.RelativeSmoothing
