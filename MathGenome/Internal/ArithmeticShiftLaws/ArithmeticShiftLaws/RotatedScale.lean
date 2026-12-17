import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotatedScale
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitCocycle
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Factorization.Induction
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

open Filter
open scoped Topology

namespace ArithmeticShiftLaws.RotatedScale

noncomputable section

open CoreSpec RetainedModuleSpec RotatedScaleSpec
open private embed_scalars from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule

abbrev scalarUnits := @RotatedScaleSpec.scalarUnits
abbrev rotationPhase := @RotatedScaleSpec.rotationPhase
abbrev rotation := @RotatedScaleSpec.rotation
abbrev limitPhase := @RotatedScaleSpec.limitPhase
abbrev limitRotation := @RotatedScaleSpec.limitRotation
abbrev rotatedObservation := @RotatedScaleSpec.rotatedObservation
abbrev primePowerLabels := @RotatedScaleSpec.primePowerLabels

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)

theorem scalarUnitsEmbed : scalarUnitsEmbedStatement := by
  intro A _ _ W D G v
  exact embed_scalars D G (fun j => (v j : ℂ))

theorem rotationMultiplicative : rotationMultiplicativeStatement := by
  intro A _ _ W D G t i
  constructor
  · have h : rotationPhase D G t i 1 = 1 :=
      funext fun j => (ShiftLimits.Phase.twist (t i j)).one_apply
    simp [RotatedScaleSpec.rotation, h]
  · intro a b ha hb
    have h : rotationPhase D G t i (a * b) =
        rotationPhase D G t i a * rotationPhase D G t i b :=
      funext fun j => (ShiftLimits.Phase.twist (t i j)).map_mul ha hb
    simp [RotatedScaleSpec.rotation, h]

theorem limitPhase_prime (c : Nat.Primes → Torus D G) (p : Nat.Primes) :
    RotatedScaleSpec.limitPhase D G c p = c p := by
  rcases p with ⟨p, hp⟩
  funext j
  simp only [RotatedScaleSpec.limitPhase]
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp, dite_eq_left hp]

private theorem limitPhase_mul (c : Nat.Primes → Torus D G) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    RotatedScaleSpec.limitPhase D G c (a * b) =
      RotatedScaleSpec.limitPhase D G c a * RotatedScaleSpec.limitPhase D G c b := by
  funext j
  exact (ShiftLimits.Phase.ofPrimeValues
    (fun p => if hp : p.Prime then c ⟨p, hp⟩ j else 1)).map_mul ha hb

theorem limitRotationMultiplicative : limitRotationMultiplicativeStatement := by
  intro A _ _ W D G c
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h : limitPhase D G c 1 = 1 := by
      funext j
      exact ShiftLimits.Phase.one_apply _
    simp [RotatedScaleSpec.limitRotation, h]
  · intro a b ha hb
    simp [RotatedScaleSpec.limitRotation, limitPhase_mul D G c ha hb]
  · intro p
    exact congrArg (scalarUnits D G) (limitPhase_prime D G c p)

theorem limitPhaseTendsto : limitPhaseTendstoStatement := by
  intro A _ _ W D G t c hc n
  have hzero : Tendsto (fun i => rotationPhase D G t i 0) atTop
      (𝓝 (limitPhase D G c 0)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [RotatedScaleSpec.rotationPhase, RotatedScaleSpec.limitPhase,
      ShiftLimits.Phase.zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Circle)) atTop (𝓝 1))
  induction n using Nat.recOnMul with
  | zero => exact hzero
  | one =>
      apply tendsto_pi_nhds.mpr
      intro j
      simpa only [RotatedScaleSpec.rotationPhase, RotatedScaleSpec.limitPhase,
        ShiftLimits.Phase.one_apply] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Circle)) atTop (𝓝 1))
  | prime p hp =>
      rw [limitPhase_prime D G c ⟨p, hp⟩]
      exact hc ⟨p, hp⟩
  | mul a b ha hb =>
      by_cases h₁ : a = 0
      · simpa [h₁] using hzero
      by_cases h₂ : b = 0
      · simpa [h₂] using hzero
      have h (i : ℕ) : rotationPhase D G t i (a * b) =
          rotationPhase D G t i a * rotationPhase D G t i b :=
        funext fun j => (ShiftLimits.Phase.twist (t i j)).map_mul
          (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂)
      rw [limitPhase_mul D G c (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂)]
      exact (ha.mul hb).congr (fun i => (h i).symm)

theorem rotatedObservationAction : rotatedObservationActionStatement := by
  intro A _ _ W D G V r L t act rightAct hact hright i n
  let a : B D G := ↑((rotation D G t i n)⁻¹)
  ext x k
  change (L i ((x : A) * (embed D G (H D G n * a) : A))) k =
    (rightAct a (xi D G V L i n) x) k
  rw [hright]
  change (L i ((x : A) * (embed D G (H D G n * a) : A))) k =
    (L i ((act a x : A) * (embed D G (H D G n) : A))) k
  have hembed : embed D G (a * H D G n) = embed D G a * embed D G (H D G n) :=
    RetainedModule.embed_mul D G a (H D G n)
  rw [hact, mul_comm (H D G n) a, hembed, Subalgebra.coe_mul, mul_assoc]

/-- The labels with their unit and normalization witnesses supplied by the
retained factor splitting theorem for multiplicative G. -/
def labels (hG : IsMultiplicative G) (c : Nat.Primes → Torus D G) :
    UnitCocycle.PrimePowerLabels (B D G) :=
  let h := RetainedModule.split W D G hG
  primePowerLabels D G h.2.2.1 h.1.1 c

theorem labels_coe (hG : IsMultiplicative G) (c : Nat.Primes → Torus D G)
    (p : Nat.Primes) (k : ℕ) :
    (↑((labels D G hG c).val p k) : B D G) =
      H D G ((p : ℕ) ^ k) * (↑((limitRotation D G c p)⁻¹) : B D G) ^ k := by
  have hp := (limitRotationMultiplicative D G c).2 p
  change (↑((RotatedScaleSpec.primePowerLabels D G
    (RetainedModule.split W D G hG).2.2.1 (RetainedModule.split W D G hG).1.1 c).val p k) :
      B D G) = H D G ((p : ℕ) ^ k) * (↑((RotatedScaleSpec.limitRotation D G c p)⁻¹) : B D G) ^ k
  rw [hp]
  simp [RotatedScaleSpec.primePowerLabels]

end

end ArithmeticShiftLaws.RotatedScale
