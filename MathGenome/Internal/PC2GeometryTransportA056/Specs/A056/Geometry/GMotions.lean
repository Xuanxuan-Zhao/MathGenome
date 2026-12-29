import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RotationData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace A056.Geometry

def SO (n : ℕ) : Subgroup (O n) where
  carrier := {g | LinearMap.det g.toLinearEquiv.toLinearMap = 1}
  one_mem' := LinearMap.det.map_one
  mul_mem' := by
    intro g h hg hh
    exact (LinearMap.det_comp g.toLinearEquiv.toLinearMap h.toLinearEquiv.toLinearMap).trans
      ((congrArg₂ (· * ·) hg hh).trans (one_mul _))
  inv_mem' := by
    intro g hg
    have he := g.toLinearEquiv.det_mul_det_symm
    change LinearMap.det g.toLinearEquiv.toLinearMap = 1 at hg
    rw [hg, one_mul] at he
    exact he

instance compactSO (n : ℕ) : CompactSpace (SO n) := by
  have hc : Continuous (fun g : O n => (g : E n →L[ℝ] E n)) :=
    continuous_subtype_val.comp (toUnitary_embedding (E n)).continuous
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq (ContinuousLinearMap.continuous_det.comp hc) (continuous_const (y := (1 : ℝ)))).isCompact

def rotationHaar (n : ℕ) : Measure (SO n) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def σ (n : ℕ) : Measure (UnitSphere n) := (euclideanVolume n).toSphere

def σ₀ (n : ℕ) [NeZero n] : Measure (UnitSphere n) :=
  sphereLaw (n := n) ⟨EuclideanSpace.single 0 1, by simp⟩

variable {n k : ℕ}

def ν (V : G n k) : Measure (G n k) := planeLaw V

def affinePlane (V : G n k) (x : ↥(planeSubspace V)ᗮ) : Set (E n) :=
  {y | y - x.val ∈ planeSubspace V}

def translationVolume (V : G n k) : Measure ↥(planeSubspace V)ᗮ := volume

def affineIntegral (V : G n k) (f : Set (E n) → ℝ) : ℝ :=
  ∫ W, ∫ x, f (affinePlane W x) ∂translationVolume W ∂ν V

namespace GMotionsSpec

def SOType := (d : ℕ) → Subgroup (O d)
def SOValue (n : ℕ) : Subgroup (O n) where
  carrier := {g | LinearMap.det g.toLinearEquiv.toLinearMap = 1}
  one_mem' := LinearMap.det.map_one
  mul_mem' := by
    intro g h hg hh
    exact (LinearMap.det_comp g.toLinearEquiv.toLinearMap h.toLinearEquiv.toLinearMap).trans
      ((congrArg₂ (· * ·) hg hh).trans (one_mul _))
  inv_mem' := by
    intro g hg
    have he := g.toLinearEquiv.det_mul_det_symm
    change LinearMap.det g.toLinearEquiv.toLinearMap = 1 at hg
    rw [hg, one_mul] at he
    exact he

def rotationHaarType := (d : ℕ) → Measure (SO d)
def rotationHaarValue (n : ℕ) : Measure (SO n) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def σType := (d : ℕ) → Measure (UnitSphere d)
def σValue (n : ℕ) : Measure (UnitSphere n) := (euclideanVolume n).toSphere

def σ₀Type := ∀ (d : ℕ) [NeZero d], Measure (UnitSphere d)
def σ₀Value (n : ℕ) [NeZero n] : Measure (UnitSphere n) :=
  sphereLaw (n := n) ⟨EuclideanSpace.single 0 1, by simp⟩

def νType := ∀ {d r : ℕ}, G d r → Measure (G d r)
def νValue (V : G n k) : Measure (G n k) := planeLaw V

def affinePlaneType := ∀ {d r : ℕ} (W : G d r), ↥(planeSubspace W)ᗮ → Set (E d)
def affinePlaneValue (V : G n k) (x : ↥(planeSubspace V)ᗮ) : Set (E n) :=
  {y | y - x.val ∈ planeSubspace V}

def translationVolumeType := ∀ {d r : ℕ} (W : G d r), Measure ↥(planeSubspace W)ᗮ
def translationVolumeValue (V : G n k) : Measure ↥(planeSubspace V)ᗮ := volume

def affineIntegralType := ∀ {d r : ℕ}, G d r → (Set (E d) → ℝ) → ℝ
def affineIntegralValue (V : G n k) (f : Set (E n) → ℝ) : ℝ :=
  ∫ W, ∫ x, f (affinePlane W x) ∂translationVolume W ∂ν V

def rotationHaar_probability : Prop := ∀ d : ℕ, IsProbabilityMeasure (rotationHaar d)

def σ₀_probability : Prop := ∀ (d : ℕ) [NeZero d], IsProbabilityMeasure (σ₀ d)

def ν_probability : Prop := ∀ {d r : ℕ} (V : G d r), IsProbabilityMeasure (ν V)

def σ₀_invariant : Prop := ∀ {d : ℕ} [NeZero d] (g : O d),
  (σ₀ d).map (fun x => rotateSphere x g) = σ₀ d

def ν_invariant : Prop := ∀ {d r : ℕ} (V : G d r) (g : O d),
  (ν V).map (fun W => rotatePlane W g) = ν V

end GMotionsSpec
end A056.Geometry
