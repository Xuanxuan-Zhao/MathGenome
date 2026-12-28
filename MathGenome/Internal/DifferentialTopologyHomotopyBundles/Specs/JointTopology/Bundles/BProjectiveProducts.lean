import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCells

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory P202Specs P202Specs.CupProduct P202.Cellular
open JointTopology.Bundles.Grass JointTopology.Bundles.Projective
open JointTopology.Homotopy.HCG JointTopology.ProjectiveRingSpec
namespace JointTopology.ProjectiveProducts
abbrev Line (K : Type) [RCLike K] := Plane K 1 ⊤
abbrev infinite (K : Type) [RCLike K] := TopCat.of (Line K)
abbrev power (Y : TopCat.{0}) (r : ℕ) := TopCat.of (Fin r → Y)
def proj (Y : TopCat.{0}) {r : ℕ} (i : Fin r) : power Y r ⟶ Y :=
  TopCat.ofHom ⟨fun x => x i, continuous_apply i⟩
def stage (K : Type) [RCLike K] (n : ℕ) : X K n ⟶ infinite K :=
  TopCat.ofHom ⟨extendPlane le_top, by
    apply continuous_iSup_rng (i := n+1)
    exact continuous_coinduced_rng⟩
def stages (K : Type) [RCLike K] (n r : ℕ) : power (X K n) r ⟶ power (infinite K) r :=
  TopCat.ofHom ⟨fun x i => stage K n (x i),
    continuous_pi fun i => (stage K n).hom.continuous.comp (continuous_apply i)⟩

def weakType : Prop := ∀ (K : Type) [RCLike K] (r : ℕ),
  let Y := Fin r → Line K
  Nonempty (CWStructure (JointTopology.Homotopy.HCG.K Y)) ∧
  ∀ n : ℕ, ∃ e : C(↥(stdSimplex ℝ (Fin (n+1))), JointTopology.Homotopy.HCG.K Y) ≃
      C(↥(stdSimplex ℝ (Fin (n+1))), Y), ∀ f t, e f t = forgetK (f t)

def stabilityType : Prop := ∀ (K : Type) [RCLike K] (R : Type) [CommRing R] (r n k : ℕ),
  k+1 < Module.finrank ℝ K * (n+1) → Function.Bijective (hPullback R (stages K n r) k)

variable {R : Type} [CommRing R] {Y : TopCat.{0}} {d : ℕ}
abbrev Exponents (r d k : ℕ) (bound : ℕ → Prop) :=
  {a : Fin r → ℕ // (∀ i, bound (a i)) ∧ ∑ i, d * a i = k}

/-- Commuting variables with an ordered monomial basis in every degree. -/
def Presentation (μ : NaturalCohomologyRing.{0,0} R) (v : H R Y d)
    (r : ℕ) (bound : ℕ → Prop) : Prop :=
  letI := (μ.ring (power Y r)).gradedRing
  let x := fun i : Fin r => DirectSum.of (H R (power Y r)) d (hPullback R (proj Y i) d v)
  (∀ i j, Commute (x i) (x j)) ∧
  (∀ i m, ¬ bound m → x i ^ m = 0) ∧
  ∀ k, ∃ b : Module.Basis (Exponents r d k bound) R (H R (power Y r) k),
    ∀ a, DirectSum.of _ k (b a) = (List.ofFn fun i => x i ^ a.val i).prod

def Products {K : Type} [RCLike K] (μ : NaturalCohomologyRing.{0,0} R)
    (v : H R (infinite K) d) : Prop :=
  ∀ r, Presentation μ v r (fun _ => True) ∧
    ∀ n, Presentation μ (hPullback R (stage K n) d v) r (· ≤ n)

def realType : Prop := ∀ μ : NaturalCohomologyRing.{0,0} (ZMod 2),
  ∃ v : H (ZMod 2) (infinite ℝ) 1,
    (∀ D : RealData 1, Matches D (-(hPullback _ (stage ℝ 1) 1 v))) ∧ Products μ v

def complexType : Prop := ∀ (R : Type) [CommRing R] (μ : NaturalCohomologyRing.{0,0} R),
  ∃ (v : H R (infinite ℂ) 2) (u : H ℤ (X ℂ 1) 2),
    (∀ D : ComplexData 1, Matches D u) ∧
    (∀ f, Rep u f → Rep (-(hPullback R (stage ℂ 1) 2 v)) (fun s => (f s : R))) ∧ Products μ v
end JointTopology.ProjectiveProducts
