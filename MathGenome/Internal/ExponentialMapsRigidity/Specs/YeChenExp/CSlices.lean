import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulusDef
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section

open Filter Function Set
open scoped Topology

universe u

namespace Specs.YeChenExp.CSlices

open CAnnulusDef CReturnDef

def annulusTime_periodic_type : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q →
    Periodic (annulusTime p q) (returnSliceCount p q : ℤ)

def annulusTime_succ_type : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ j : ℤ,
    annulusTime p q (j + 1) =
      if annulusTime p q j < q then annulusTime p q j + p else annulusTime p q j - q

def annulusTime_traversal_type : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q →
    Set.BijOn (fun j : ℕ => annulusTime p q j)
      (Iio (returnSliceCount p q)) {t | t < returnTime p q ∧ returnGCD p q ∣ t}

def annulusStep_counts_type : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q →
    ((Finset.range (returnSliceCount p q)).filter (fun j : ℕ => annulusTime p q j < q)).card =
      q / returnGCD p q ∧
    ((Finset.range (returnSliceCount p q)).filter (fun j : ℕ => q ≤ annulusTime p q j)).card =
      p / returnGCD p q

def annulusSlice_periodic_type : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (f chart : ℂ → ℂ) (U V : Set ℂ) (a b : ℝ),
    Periodic (annulusIterateChart f chart p q) (returnSliceCount p q : ℤ) ∧
    Periodic (annulusSliceHeight p q a b) (returnSliceCount p q : ℤ) ∧
    Periodic (annulusTransition f chart U V p q) (returnSliceCount p q : ℤ) ∧
    Periodic (annulusSliceCoordinate f chart U V p q a b) (returnSliceCount p q : ℤ) ∧
    Periodic (annulusSliceMap f chart U V p q a b) (returnSliceCount p q : ℤ) ∧
    ∀ j : ℤ, annulusBaseHeight p q a b (j + (returnSliceCount p q : ℤ)) =
      annulusBaseHeight p q a b j + returnHeight p q a b

def annulusSlices_two_three_type : Prop :=
  List.map (annulusTime 2 3) [0, 1, 2, 3, 4, 5] = [0, 2, 4, 1, 3, 0] ∧
    ∀ a b : ℝ, annulusBaseHeight 2 3 a b 5 = 3 * a + 2 * b ∧
      returnHeight 2 3 a b = 3 * a + 2 * b

/-- The prescribed inverse is taken in the univalent source piece of the
backward return. Both transition maps are represented on one chart neighborhood. -/
def annulusReturnBranches_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ},
    ReturnData l f I chart p q a b →
    ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
    ∃ (W : Set ℂ) (U V : ι → Set ℂ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ returnStrip I ∧
      (∀ᶠ i in l.toFilter,
        Base.UnivalentOn (U i) (chart i) ∧ W ⊆ U i ∧
        V i ⊆ returnMapDomain f (chart i) (U i) (q i) ∧
        Base.UnivalentOn (V i) (returnMap f (chart i) (U i) (q i)) ∧
        W ⊆ returnMapDomain f (chart i) (U i) (p i) ∧
        W ⊆ returnMap f (chart i) (U i) (q i) '' V i ∧
        D12Complex.HolomorphicOn W (returnMap f (chart i) (U i) (p i)) ∧
        D12Complex.HolomorphicOn W (annulusBackwardReturn f (chart i) (U i) (V i) (q i))) ∧
      (∀ k : ℕ,
        Limits.CompactConvergesOn l.toFilter (fun _ => W) W
          (fun i => iteratedDeriv k (returnMap f (chart i) (U i) (p i)))
          (iteratedDeriv k (fun z => z + (a : ℂ) * Complex.I)) ∧
        Limits.CompactConvergesOn l.toFilter (fun _ => W) W
          (fun i => iteratedDeriv k (annulusBackwardReturn f (chart i) (U i) (V i) (q i)))
          (iteratedDeriv k (fun z => z + (b : ℂ) * Complex.I))) ∧
      (∀ᶠ i in l.toFilter, ∀ j : ℤ,
        D12Complex.HolomorphicOn W (annulusIterateChart f (chart i) (p i) (q i) j) ∧
        ∀ z ∈ W, deriv (annulusIterateChart f (chart i) (p i) (q i) j) z ≠ 0)

def annulusTransition_identity_type : Prop :=
  ∀ {f chart : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ},
    0 < p → 0 < q → ∀ {z : ℂ},
    z ∈ returnMapDomain f chart U p →
    z ∈ returnMap f chart U q '' (V ∩ returnMapDomain f chart U q) →
    ∀ j : ℤ, annulusIterateChart f chart p q j (annulusTransition f chart U V p q j z) =
      annulusIterateChart f chart p q (j + 1) z

/-- Both closed-slice formulas hold at each seam, including the period seam. -/
def annulusGlue_type : Prop :=
  ∀ {f chart : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ} {a b α γ : ℝ},
    0 < p → 0 < q → 0 < a → 0 < b →
    (∀ j : ℤ, ContinuousOn (fun z : ℝ × ℝ => annulusSliceMap f chart U V p q a b j z.1 z.2)
      (Icc α γ ×ˢ Icc 0 (annulusSliceHeight p q a b j))) →
    (∀ j : ℤ, ∀ x ∈ Icc α γ,
      annulusSliceMap f chart U V p q a b j x (annulusSliceHeight p q a b j) =
        annulusSliceMap f chart U V p q a b (j + 1) x 0) →
    Continuous (annulusCylinderMap (annulusPhi f chart U V p q a b) α γ) ∧
    ∀ (j : ℤ) (x : ℝ), x ∈ Icc α γ → ∀ v ∈ Icc 0 (annulusSliceHeight p q a b j),
      annulusPhi f chart U V p q a b x (↑(annulusBaseHeight p q a b j + v)) =
        annulusSliceMap f chart U V p q a b j x v

/-- In neighboring slices the incoming and outgoing arcs, written in one chart,
extend smoothly through the parameter value of the seam and point upwards there. -/
def annulusSlices_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ : ℝ},
    ReturnData l f I chart p q a b → IsAnnulusInterval I α γ →
    ∃ U V : ι → Set ℂ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l.toFilter, ∀ j : ℤ, ∀ x ∈ Icc α γ,
        ∀ v ∈ Icc 0 (annulusSliceHeight (p i) (q i) a b j),
        let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b j
        ‖Z x v - ((x : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
        ‖deriv (fun s : ℝ => Z s v) x - 1‖ < ε ∧
        ‖deriv (Z x) v - Complex.I‖ < ε ∧
        ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => Z z.1 z.2) (x, v)) ∧
      (∀ᶠ i in l.toFilter,
        let t := p i
        let s := q i
        let C := annulusTransition f (chart i) (U i) (V i) t s
        let Z := annulusSliceCoordinate f (chart i) (U i) (V i) t s a b
        let Xi := annulusIterateChart f (chart i) t s
        let Phi := annulusPhi f (chart i) (U i) (V i) t s a b
        Continuous (annulusCylinderMap Phi α γ) ∧
        ∀ (j : ℤ) (x : ℝ), x ∈ Icc α γ →
          let h := annulusSliceHeight t s a b j
          let incoming := fun v : ℝ => Z j x (h + v)
          let outgoing := fun v : ℝ => C j (Z (j + 1) x v)
          (∀ v ∈ Icc 0 h,
            Phi x (↑(annulusBaseHeight t s a b j + v)) = Xi j (Z j x v)) ∧
          (Xi j ∘ C j) =ᶠ[𝓝 (x : ℂ)] Xi (j + 1) ∧
          incoming 0 = outgoing 0 ∧
          ContDiffAt ℝ ⊤ incoming 0 ∧ ContDiffAt ℝ ⊤ outgoing 0 ∧
          0 < (deriv incoming 0).im ∧ 0 < (deriv outgoing 0).im ∧
          (∃ N : Set ℂ, incoming 0 ∈ N ∧ Base.UnivalentOn N (Xi j)) ∧
          ∀ u : ℕ, ∀ N : Set ℂ, incoming 0 ∈ N →
            Base.UnivalentOn N ((f^[u]) ∘ Xi j) →
            let A := ((f^[u]) ∘ Xi j) ∘ incoming
            let B := ((f^[u]) ∘ Xi j) ∘ outgoing
            ContDiffAt ℝ ⊤ A 0 ∧ ContDiffAt ℝ ⊤ B 0 ∧
            deriv A 0 ≠ 0 ∧ deriv B 0 ≠ 0 ∧
            ∀ r : ℝ, 0 < r → deriv A 0 ≠ -(r : ℂ) * deriv B 0)

end Specs.YeChenExp.CSlices
