import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DiskProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.CohomologyPairs P202Specs.ChainLES JointTopology.DiskSpec
namespace JointTopology.DiskDegree

abbrev H (n : ℕ) := relativeHomologyFunctor ℤ ℤ n
abbrev B (n : ℕ) := reducedHomologyFunctor ℤ ℤ ((n : ℤ)-1)
abbrev Gen {A : Type} [AddCommGroup A] (a : A) :=
  Function.Bijective (fun d : ℤ => d • a)

def radial (n : ℕ) : (punctured n).sub ⟶ (diskPair n).sub := by
  let v : (punctured n).sub → E n := fun x => x.val
  have ne (x) : v x ≠ 0 := x.property
  have hv : Continuous v := continuous_subtype_val
  let u := fun x => ‖v x‖⁻¹ • v x
  have hu (x) : ‖u x‖ = 1 := by
    simp [u, norm_smul, ne x]
  exact TopCat.ofHom ⟨fun x => ⟨⟨u x, by simpa only [Metric.mem_closedBall, dist_zero_right] using (hu x).le⟩, hu x⟩,
    by apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact (hv.norm.inv₀ fun x => norm_ne_zero_iff.mpr (ne x)).smul hv⟩

abbrev SectionMap (n : ℕ) := diskPair n ⟶ punctured n
def normalized {n : ℕ} (s : SectionMap n) := s.restrict ≫ radial n

def value {n : ℕ} (s : SectionMap n)
    (U : relativeCohomology ℤ ℤ (punctured n) n)
    (a : (H n).obj (diskPair n)) : ℤ :=
  Chains.relativePairing_value ℤ ℤ (diskPair n) n
    ((relativeCohomologyFunctor ℤ ℤ n).map s.op U) a

/-- The disk orientation induces the outward orientation by the positive
connecting map, with the identity comparison on quotient chains. -/
def Outward (n : ℕ) (δ : (H n).obj (diskPair n) ≅ (B n).obj (diskPair n).sub) : Prop :=
  ∃ (e : reduced ℤ ℤ (diskPair n) ≅ ordinary ℤ ℤ (diskPair n))
    (h : DegreewiseShortExact (sequence (reducedFunctor ℤ ℤ) (diskPair n))),
    (∀ k : ℕ, e.hom.f (k : ℤ) ≫ (ordinaryDegreeIso ℤ ℤ (diskPair n) k).hom =
      (reducedDegreeIso ℤ ℤ (diskPair n) k).hom) ∧
    δ.hom = homologyMap e.inv (n : ℤ) ≫ connecting h (n : ℤ) ((n : ℤ)-1) (by simp)

def diskDegreeType : Prop :=
  ∀ n : ℕ, ∃ δ, Outward n δ ∧
    ∀ (s : SectionMap n) (a b : (H n).obj (diskPair n))
      (U : relativeCohomology ℤ ℤ (punctured n) n),
      Gen a → Gen b →
      Chains.relativePairing_value ℤ ℤ (punctured n) n U ((H n).map (intoLocal n) b) = 1 →
      (∀ d : ℤ, value s U a = d ↔ (H n).map s a = d • (H n).map (intoLocal n) b) ∧
      (∀ d : ℤ, value s U a = d ↔
        (B n).map (normalized s) (δ.hom a) = d • δ.hom b) ∧
      (n = 0 → (value s U a = 1 ∧ a = b) ∨ (value s U a = -1 ∧ a = -b))

end JointTopology.DiskDegree
