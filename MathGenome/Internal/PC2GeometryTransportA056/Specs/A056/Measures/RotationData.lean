import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056
section
variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

abbrev Orthogonal := H ≃ₗᵢ[ℝ] H
def toUnitary : Orthogonal H ≃* unitary (H →L[ℝ] H) := Unitary.linearIsometryEquiv.symm
instance orthogonalTopology : TopologicalSpace (Orthogonal H) :=
  TopologicalSpace.induced (toUnitary H) inferInstance
instance : MeasurableSpace (Orthogonal H) := borel _
instance : BorelSpace (Orthogonal H) := ⟨rfl⟩
instance : IsTopologicalGroup (Orthogonal H) := isTopologicalGroup_induced (toUnitary H)

theorem toUnitary_embedding : Topology.IsEmbedding (toUnitary H) :=
  ⟨⟨rfl⟩, (toUnitary H).injective⟩
instance : T2Space (Orthogonal H) := (toUnitary_embedding H).t2Space
instance : SecondCountableTopology (Orthogonal H) :=
  (toUnitary_embedding H).secondCountableTopology

instance : CompactSpace (Orthogonal H) := by
  have hc : IsCompact (unitary (H →L[ℝ] H) : Set (H →L[ℝ] H)) := by
    refine (isCompact_closedBall (0 : H →L[ℝ] H) 1).of_isClosed_subset isClosed_unitary ?_
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Unitary.linearIsometryEquiv (⟨f, hf⟩ : unitary (H →L[ℝ] H))).toLinearIsometry.norm_toContinuousLinearMap_le
  let : CompactSpace (unitary (H →L[ℝ] H)) := isCompact_iff_compactSpace.mp hc
  exact ((toUnitary H).toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩).symm.compactSpace

def orthogonalHaar : Measure (Orthogonal H) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
end

variable {n m : ℕ}
instance : MeasurableSpace (G n m) := borel _
instance : BorelSpace (G n m) := ⟨rfl⟩

abbrev O (n : ℕ) := Orthogonal (E n)
abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : E n) 1

def rotateSphere (x : UnitSphere n) (g : O n) : UnitSphere n :=
  ⟨g x.val, by simp⟩

def rotatePlane (V : G n m) (g : O n) : G n m :=
  let U := (planeSubspace V).map g.toLinearEquiv.toLinearMap
  ⟨U.starProjection, isStarProjection_starProjection, by
    rw [U.range_starProjection]
    exact (g.toLinearEquiv.finrank_map_eq _).trans V.property.2⟩

def extendRotation (W : Submodule ℝ (E n)) (k : Orthogonal ↥Wᗮ) : O n :=
  (W.orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ W) k)).trans
      W.orthogonalDecomposition.symm

def sphereLaw (x : UnitSphere n) : Measure (UnitSphere n) :=
  (orthogonalHaar (E n)).map (rotateSphere x)

def planeLaw (V : G n m) : Measure (G n m) :=
  (orthogonalHaar (E n)).map (rotatePlane V)

def stabilizerLaw (W : Submodule ℝ (E n)) : Measure (O n) :=
  (orthogonalHaar ↥Wᗮ).map (extendRotation W)

namespace RotationDataSpec

def OrthogonalType := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H], Type
def OrthogonalValue : OrthogonalType := fun H _ _ => H ≃ₗᵢ[ℝ] H

def orthogonalHaarType := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H], Measure (Orthogonal H)
def orthogonalHaarValue : orthogonalHaarType := fun H _ _ _ =>
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def OType := ℕ → Type
def OValue : OType := fun d => E d ≃ₗᵢ[ℝ] E d
def UnitSphereType := ℕ → Type
def UnitSphereValue : UnitSphereType := fun d => ↥(Metric.sphere (0 : E d) 1)

def rotateSphereType := ∀ {d : ℕ}, UnitSphere d → O d → UnitSphere d
def rotateSphereValue : rotateSphereType := fun x g =>
  ⟨g x.val, by simp⟩
def rotatePlaneType := ∀ {d r : ℕ}, G d r → O d → G d r
def rotatePlaneValue : rotatePlaneType := fun V g =>
  let U := V.val.range.map g.toLinearEquiv.toLinearMap
  ⟨U.starProjection, isStarProjection_starProjection, by
    rw [U.range_starProjection]
    exact (g.toLinearEquiv.finrank_map_eq _).trans V.property.2⟩
def extendRotationType := ∀ {d : ℕ} (W : Submodule ℝ (E d)), Orthogonal ↥Wᗮ → O d
def extendRotationValue : extendRotationType := fun W k =>
  (W.orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ W) k)).trans
      W.orthogonalDecomposition.symm

def sphereLawType := ∀ {d : ℕ}, UnitSphere d → Measure (UnitSphere d)
def sphereLawValue : sphereLawType := fun {d} x =>
  (orthogonalHaar (E d)).map (rotateSphere x)
def planeLawType := ∀ {d r : ℕ}, G d r → Measure (G d r)
def planeLawValue : planeLawType := fun {d _} V =>
  (orthogonalHaar (E d)).map (rotatePlane V)
def stabilizerLawType := ∀ {d : ℕ}, Submodule ℝ (E d) → Measure (O d)
def stabilizerLawValue : stabilizerLawType := fun W =>
  (orthogonalHaar ↥Wᗮ).map (extendRotation W)

def orthogonalHaar_probability : Prop := ∀ (H : Type) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [FiniteDimensional ℝ H], IsProbabilityMeasure (orthogonalHaar H)
def sphereLaw_probability : Prop := ∀ {d : ℕ} (x : UnitSphere d), IsProbabilityMeasure (sphereLaw x)
def planeLaw_probability : Prop := ∀ {d r : ℕ} (V : G d r), IsProbabilityMeasure (planeLaw V)
def stabilizerLaw_probability : Prop := ∀ {d : ℕ} (W : Submodule ℝ (E d)),
  IsProbabilityMeasure (stabilizerLaw W)
end RotationDataSpec
end A056
