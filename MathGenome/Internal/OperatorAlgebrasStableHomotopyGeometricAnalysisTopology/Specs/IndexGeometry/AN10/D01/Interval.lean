import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.SixTerm

noncomputable section
namespace IndexGeometry.AN10.D01.Interval.Spec
open StableData.Spec Star.Spec StableOperations.Spec Groups.Spec Basics.Spec Suspension.Spec
open ClutchMap.Spec (cls)
open BottMap.Spec (phase value)
set_option maxHeartbeats 3000000

abbrev A := C(unitInterval, ℂ)
abbrev D := ℂ × ℂ

def ends : A →⋆ₙₐ[ℂ] D where
  toFun f := (f 0, f 1)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

def inc : SA ℂ →⋆ₙₐ[ℂ] A where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

def point (d : D) : AugMat D 1 :=
  amplify (inclusion D) (CStarMatrix.ofMatrix (Matrix.diagonal fun _ => d))

def interval : Prop :=
  IsExtension inc ends ∧
  ∃ (p : projectionMonoid.{0}) (r : scalarRank.{0}) (g : unitaryGroup.{0}),
  letI : ∀ (C : Type) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (B : Type) [NonUnitalCStarAlgebra B], AddCommGroup (K1 B) := k1GroupWith g
  ∃ (basis : (ℤ × ℤ) ≃+ K0With p r D) (wind : ℤ ≃+ K1 (SA ℂ))
    (δ : K0With p r D →+ K1 (SA ℂ))
    (l : Projection (ForcedUnitization D) (point (1,0)))
    (h : Projection (ForcedUnitization D) (point (0,1))),
    (basis (1,0)).val = gen p l ∧ (basis (0,1)).val = gen p h ∧
    (∃ (y : AugMat (SA ℂ) 1) (hy : RelativeUnitary (SA ℂ) y),
      wind 1 = cls hy ∧ ∀ t, value y t = phase (amplify (inclusion ℂ) (1 : Mat ℂ 1)) t) ∧
    (∀ (b : K0With p r D) {n} {x : AugMat D n} (hx : Projection (ForcedUnitization D) x)
      (hP : Projection (ForcedUnitization D) (scalarLift D (scalarPart D x))),
      b.val = gen p hx - gen p hP →
      ∀ a : AugMat A n, star a = a → amplify (Unitization.starMap ends) a = x →
        scalarPart A a = scalarPart D x →
        ∃ (e : AugMat (SA ℂ) n) (he : RelativeUnitary (SA ℂ) e),
          amplify (Unitization.starMap inc) e = NormedSpace.exp ((2 * Real.pi * Complex.I) • a) ∧
          δ b = cls he) ∧
    ∀ m n : ℤ, δ (basis (m,n)) = wind (n-m)

end IndexGeometry.AN10.D01.Interval.Spec
