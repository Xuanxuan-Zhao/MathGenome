import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_13

noncomputable section
open CategoryTheory P202Specs.CupProduct P202Specs.LocalOrientation
open Top03Specs.LocalSingular (vertex)
namespace JointTopology.Characteristic
open ProjectiveFormula EulerSpec BOrientationSpec LocalSystems
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [-instance] AddCommGroup.toIntModule
universe w
variable {X : Type w} [TopologicalSpace X]

/-- Apply the coefficient map to the twisted integral Euler cocycle. -/
def ReadsTop (V : VBundle ℝ X) {R : Type} [CommRing R] {n : ℕ}
    (h : V.rank = n) (hr : 0 < V.rank) (O : Orientation V)
    (φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (e : H R (TopCat.of X) n) : Prop :=
  ∀ a : ThomSpec.cycles ℤ (base X) O.system V.rank,
    Submodule.Quotient.mk a = integralEuler V O hr →
    Rep (n := V.rank) (h.symm ▸ e) (fun s => φ.app ⟨vertex s 0⟩ (a.val.val s))

def ZeroTop (V : VBundle ℝ X) {R : Type} [CommRing R] {n : ℕ}
    (h : V.rank = 0) (k : n = 0) (e : H R (TopCat.of X) n) : Prop :=
  unitTest (zeroEuler V h) ∧ Rep (n := 0) (k ▸ e) (fun _ => (1 : R))

/-- Ordered real coordinates v₁, iv₁, ..., vₘ, ivₘ. -/
def ComplexFrame (W : VBundle ℂ X) (h : W.underlyingReal.rank = 2 * W.rank)
    (x : X) (b : Frame W.underlyingReal x) : Prop :=
  ∃ v : Module.Basis (Fin W.rank) ℂ (W.E x), ∀ z,
    b z = ∑ j : Fin W.rank,
      ((z ⟨2*j.val, by omega⟩ : ℂ) + Complex.I * z ⟨2*j.val+1, by omega⟩) • v j

def topRealType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} (ZMod 2)) {B : Type w} [TopologicalSpace B]
    (V : VBundle ℝ B),
    (∀ h : V.rank = 0, ZeroTop V h (by simp [h]) (sw μ V V.rank)) ∧
    ∀ hr : 0 < V.rank, ∀ O : Orientation V,
      ∃ φ : O.system ⟶ constant (TopCat.of B) (ModuleCat.of ℤ (ZMod 2)),
        (∀ x a, IsGenerator ℤ a → φ.app ⟨x⟩ (O.fiber x a) = (1 : ZMod 2)) ∧
        ReadsTop V (Nat.one_mul V.rank).symm hr O φ (sw μ V V.rank)

def topComplexType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {B : Type w} [TopologicalSpace B]
    (W : VBundle ℂ B),
    ∃ h : W.underlyingReal.rank = 2 * W.rank,
      (∀ k : W.rank = 0, ZeroTop W.underlyingReal (by omega) (by omega)
        (chern μ W W.rank)) ∧
      ∀ hr : 0 < W.underlyingReal.rank, ∀ O : Orientation W.underlyingReal,
        ∃ φ : O.system ⟶ constant (TopCat.of B) (ModuleCat.of ℤ ℤ),
          (∀ x b, ComplexFrame W h x b → ∀ a, LinearSignSpec.Oriented ℤ b 1 a →
            φ.app ⟨x⟩ (O.fiber x a) = (1 : ℤ)) ∧
          ReadsTop W.underlyingReal h hr O φ (chern μ W W.rank)
end JointTopology.Characteristic
