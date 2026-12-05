import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CharacterData
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.Instances.ZMod

/-! The period-one circle, integer lattice and positive-order cyclic duals. -/

namespace Specs.AN06.Groups

open Multiplicative

def circleCharacterType :=
  Multiplicative ℤ →* PontryaginDual (Multiplicative (AddCircle (1 : ℝ)))

/-- The integer frequency paired with an element of the period-one circle. -/
noncomputable def circleCharacter :
    Multiplicative ℤ →* PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) :=
  { toFun := fun n =>
      { toFun := fun t => AddCircle.toCircle (n.toAdd • t.toAdd)
        map_one' := by simp
        map_mul' := fun t u => by
          change AddCircle.toCircle (n.toAdd • (t.toAdd + u.toAdd)) = _
          rw [smul_add, AddCircle.toCircle_add]
        continuous_toFun := AddCircle.continuous_toCircle.comp
          ((continuous_const_smul n.toAdd).comp continuous_toAdd) }
    map_one' := PontryaginDual.ext fun t => by
      change AddCircle.toCircle ((0 : ℤ) • t.toAdd) = 1
      simp
    map_mul' := fun n m => PontryaginDual.ext fun t => by
      change AddCircle.toCircle ((n.toAdd + m.toAdd) • t.toAdd) =
        AddCircle.toCircle (n.toAdd • t.toAdd) * AddCircle.toCircle (m.toAdd • t.toAdd)
      rw [add_zsmul, AddCircle.toCircle_add] }

def latticeCharacterType :=
  Multiplicative (AddCircle (1 : ℝ)) →* PontryaginDual (Multiplicative ℤ)

/-- A point of the period-one circle parametrizes a character of the lattice. -/
noncomputable def latticeCharacter :
    Multiplicative (AddCircle (1 : ℝ)) →* PontryaginDual (Multiplicative ℤ) :=
  { toFun := fun t =>
      { toFun := fun n => AddCircle.toCircle (n.toAdd • t.toAdd)
        map_one' := by simp
        map_mul' := fun n m => by
          change AddCircle.toCircle ((n.toAdd + m.toAdd) • t.toAdd) = _
          rw [add_zsmul, AddCircle.toCircle_add]
        continuous_toFun := continuous_of_discreteTopology }
    map_one' := PontryaginDual.ext fun n => by
      change AddCircle.toCircle (n.toAdd • (0 : AddCircle (1 : ℝ))) = 1
      simp
    map_mul' := fun t u => PontryaginDual.ext fun n => by
      change AddCircle.toCircle (n.toAdd • (t.toAdd + u.toAdd)) =
        AddCircle.toCircle (n.toAdd • t.toAdd) * AddCircle.toCircle (n.toAdd • u.toAdd)
      rw [smul_add, AddCircle.toCircle_add] }

def cyclicCharacterType :=
  (N : ℕ) → [NeZero N] → Multiplicative (ZMod N) →* PontryaginDual (Multiplicative (ZMod N))

/-- The positive cyclic pairing, for every positive order including one. -/
noncomputable def cyclicCharacter (N : ℕ) [NeZero N] :
    Multiplicative (ZMod N) →* PontryaginDual (Multiplicative (ZMod N)) where
  toFun j :=
    { __ := (AddChar.zmod N j.toAdd).toMonoidHom
      continuous_toFun := continuous_of_discreteTopology }
  map_one' := PontryaginDual.ext fun k => by
    change AddChar.zmod N 0 k.toAdd = 1
    simp
  map_mul' j k := PontryaginDual.ext fun l => by
    change AddChar.zmod N (j.toAdd + k.toAdd) l.toAdd =
      AddChar.zmod N j.toAdd l.toAdd * AddChar.zmod N k.toAdd l.toAdd
    rw [AddChar.zmod_add]
    rfl

def circleCharacterIsHomeomorphProp : Prop :=
  IsHomeomorph (circleCharacter : Multiplicative ℤ → PontryaginDual (Multiplicative (AddCircle (1 : ℝ))))

def latticeCharacterIsHomeomorphProp : Prop :=
  IsHomeomorph (latticeCharacter : Multiplicative (AddCircle (1 : ℝ)) → PontryaginDual (Multiplicative ℤ))

def cyclicCharacterIsHomeomorphProp : Prop :=
  ∀ (N : ℕ) [NeZero N],
    IsHomeomorph (cyclicCharacter N : Multiplicative (ZMod N) → PontryaginDual (Multiplicative (ZMod N)))

def circleCharacterFormulaProp : Prop :=
  ∀ (n : ℤ) (t : ℝ), circleCharacter (ofAdd n) (ofAdd (t : AddCircle (1 : ℝ))) =
    Circle.exp (2 * Real.pi * (n : ℝ) * t)

def latticeCharacterFormulaProp : Prop :=
  ∀ (t : ℝ) (n : ℤ), latticeCharacter (ofAdd (t : AddCircle (1 : ℝ))) (ofAdd n) =
    Circle.exp (2 * Real.pi * (n : ℝ) * t)

def cyclicCharacterFormulaProp : Prop :=
  ∀ (N : ℕ) [NeZero N] (j k : ℤ),
    cyclicCharacter N (ofAdd (j : ZMod N)) (ofAdd (k : ZMod N)) =
      Circle.exp (2 * Real.pi * ((j : ℝ) * (k : ℝ) / (N : ℝ)))

end Specs.AN06.Groups
