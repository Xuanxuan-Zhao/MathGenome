import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveLiftPowers

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.ProjectiveLiftEuler
open Bundles.Projective DiskSpec LinearSignSpec EulerSpec LocalSystems
  Top03Specs.LocalSingular ProjectiveRingSpec ProjectiveLiftPowers
universe w
attribute [-instance] AddCommGroup.toIntModule
variable {K R : Type} [RCLike K] [CommRing R] {n d : ℕ} {std : E d → K}
abbrev F (K : Type) [RCLike K] (n : ℕ) := ULift.{w} (Lines K n)

structure Model (K R : Type) [RCLike K] [CommRing R] (n d : ℕ) (std : E d → K) where
  W : VBundle ℝ (F.{w} K n)
  rank : W.rank = d
  pos : 0 < W.rank
  identify : ∀ p : F K n, W.E p ≃+ (p.down.space →ₗ[K] K)
  scalar : ∀ p (t : ℝ) v, identify p (t • v) = (RCLike.ofReal t : K) • identify p v
  coord : Fin (n+1) → ∀ p : F K n, K → W.E p
  formula : ∀ i p t v, identify p (coord i p t) v = t * v.val i.val
  cont : ∀ i, Continuous (fun z : F K n × K => (⟨z.1, coord i z.1 z.2⟩ : W.Total))
  O : BOrientationSpec.Orientation W
  φ : O.system ⟶ constant (TopCat.of (F K n)) (ModuleCat.of ℤ R)
  normalized : ∀ i (p : F K n), p.down ∈ domain i → ∃ b : BOrientationSpec.Frame W p,
    (∀ z, b z = coord i p (std (rank ▸ z))) ∧
    ∀ g, Oriented ℤ b 1 g → φ.app ⟨p⟩ (O.fiber p g) = (1 : R)

def LiftMatches (D : Model.{w} K R n d std) (v : H R (TopCat.of (F.{w} K n)) d) : Prop :=
  ∀ a : ThomSpec.cycles ℤ (base (F K n)) D.O.system D.W.rank,
    Submodule.Quotient.mk a = integralEuler D.W D.O D.pos →
    ProjectiveFormula.Rep (n := D.W.rank) (D.rank.symm ▸ v)
      (fun s => D.φ.app ⟨vertex s 0⟩ (a.val.val s))

def Expected.transport : Prop :=
  ∀ {K R : Type} [RCLike K] [CommRing R] {n d : ℕ} {std : E d → K}
    (D : Data K R n d std) (v : H R (X K n) d), Matches D v →
    ∀ e : H R (X K n) d ≃ₗ[R] H R (TopCat.of (F.{w} K n)) d,
      (∀ v f, ProjectiveFormula.Rep v f →
        ProjectiveFormula.Rep (e v) (fun t => f (downSimplex t))) →
      ∃ B : Model.{w} K R n d std, LiftMatches B (e v)
end JointTopology.ProjectiveLiftEuler
