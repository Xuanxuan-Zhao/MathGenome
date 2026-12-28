import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_10

noncomputable section
open P202.Cellular P202Specs.SingularChains P202Specs.CupProduct
namespace JointTopology.ProjectiveLiftPowers
universe u w
variable {A : Type} [TopologicalSpace A] {S : Type u} [CommRing S]

def downSimplex {n : ℕ} (t : Simplex (TopCat.of (ULift.{w} A)) n) :
    Simplex (TopCat.of A) n :=
  (simplexEquiv _ n).symm
    ((⟨ULift.down, Homeomorph.ulift.continuous⟩ : C(ULift.{w} A, A)).comp (simplexEquiv _ n t))

def Expected.cells : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [CWStructure A] [Finite (Σ j, Cell A j)],
    ∃ _ : CWStructure (ULift.{w} A), Finite (Σ j, Cell (ULift.{w} A) j)

def PowerBasis {X : TopCat.{w}} (μ : NaturalCohomologyRing S)
    {d : ℕ} (v : H S X d) (r : ℕ) : Prop :=
  letI := (μ.ring X).gradedRing
  Function.Bijective (fun c : Fin r → S =>
    ∑ j, c j • (DirectSum.of (H S X) d v)^j.val)

def Expected.transport : Prop :=
  ∀ (S : Type u) [CommRing S] (A : Type) [TopologicalSpace A] (d : ℕ),
    ∃ e : H S (TopCat.of A) d ≃ₗ[S] H S (TopCat.of (ULift.{w} A)) d,
      (∀ v f, ProjectiveFormula.Rep v f →
        ProjectiveFormula.Rep (e v) (fun t => f (downSimplex t))) ∧
      ∀ (μ : NaturalCohomologyRing.{u,0} S) (ν : NaturalCohomologyRing.{u,w} S)
        (v : H S (TopCat.of A) d) (r : ℕ), PowerBasis μ v r → PowerBasis ν (e v) r
