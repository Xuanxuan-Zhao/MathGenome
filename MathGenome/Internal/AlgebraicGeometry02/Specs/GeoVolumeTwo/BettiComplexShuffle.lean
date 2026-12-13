import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.LocalOrientation
import Mathlib.Analysis.Complex.Basic

noncomputable section
open CategoryTheory P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation
namespace GeoVolumeTwo.Betti.ComplexShuffle

abbrev Space (d : ℕ) := Fin d → ℂ

def Centered {d : ℕ} (a : Space d) (σ : Simplex (TopCat.of (Space d)) (2*d)) : Prop :=
  ∀ z i, simplexEquiv _ _ σ z i = a i +
    ((z.weights ⟨2*i.val+1, by omega⟩ - (2*(d : ℝ)+1)⁻¹ : ℝ) : ℂ) +
    ((z.weights ⟨2*i.val+2, by omega⟩ - (2*(d : ℝ)+1)⁻¹ : ℝ) : ℂ) * Complex.I

def concat {d e : ℕ} (a : Space d) (b : Space e) :
    (box (localPair _ a) (localPair _ b)).unionPair ⟶ localPair _ (Fin.append a b) :=
  ⟨TopCat.ofHom (X := TopCat.of (Space d × Space e)) (Y := TopCat.of (Space (d+e)))
    ⟨fun x => Fin.append x.1 x.2, by
      apply continuous_pi
      intro i
      cases i using Fin.addCases with
      | left i => simp only [Fin.append_left]; exact (continuous_apply i).comp continuous_fst
      | right i => simp only [Fin.append_right]; exact (continuous_apply i).comp continuous_snd⟩,
    by
      intro x hx h
      change Space d × Space e at x
      change x.1 ≠ a ∨ x.2 ≠ b at hx
      change Fin.append x.1 x.2 = Fin.append a b at h
      rcases hx with hx|hx
      · apply hx
        funext i
        simpa using congrFun h (Fin.castAdd e i)
      · apply hx
        funext i
        simpa using congrFun h (Fin.natAdd d i)⟩

def product : Prop :=
  ∀ (C : Cross.{0}) (d e : ℕ) (a : Space d) (b : Space e)
    (σ : Simplex (TopCat.of (Space d)) (2*d))
    (τ : Simplex (TopCat.of (Space e)) (2*e))
    (υ : Simplex (TopCat.of (Space (d+e))) (2*(d+e))),
    Centered a σ → Centered b τ → Centered (Fin.append a b) υ →
    ∀ (x : H (localPair _ a) (2*d : ℕ)) (y : H (localPair _ b) (2*e : ℕ)),
    Represents (localPair _ a) (2*d) (Finsupp.single σ 1) x →
    Represents (localPair _ b) (2*e) (Finsupp.single τ 1) y →
    Represents (localPair _ (Fin.append a b)) (2*(d+e)) (Finsupp.single υ 1)
      ((show 2*d+2*e = 2*(d+e) by omega) ▸
        push (concat a b) (2*d+2*e : ℕ) (cross C _ _ (2*d) (2*e) x y))
end GeoVolumeTwo.Betti.ComplexShuffle
