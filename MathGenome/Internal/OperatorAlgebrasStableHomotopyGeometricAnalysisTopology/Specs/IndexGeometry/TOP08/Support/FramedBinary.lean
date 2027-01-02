import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedBands

noncomputable section
namespace IndexGeometry.TOP08.FramedBinarySpec
open FramedSumSpec Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000

variable {P : Space} {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M} {S : FramedSumSpec.Sphere P}
  {h : P.dim + P.dim = R.M.dim} {ι : Type}

def family (l r : Sheet S R b h) (o : ι → Sheet S R b h) :
    Option (Option ι) → Sheet S R b h
  | none => l
  | some none => r
  | some (some i) => o i

/-- The restriction to the closed interval is an increasing homeomorphism
by continuity, strict monotonicity and the two endpoint identities. -/
def Latitude (S : FramedSumSpec.Sphere P) (L : P ≃ P) (f : ℝ → ℝ) : Prop :=
  ContMDiff P.model P.model ∞ L ∧ ContMDiff P.model P.model ∞ L.symm ∧
  ContinuousOn f (Set.Icc (-1) 1) ∧ StrictMonoOn f (Set.Icc (-1) 1) ∧
  f (-1) = -1 ∧ f 1 = 1 ∧ ∀ x, S.radial (L x) 0 = f (S.radial x 0)

def joinTwoType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    (R : NormalMapSpec.Representative m A) [ConnectedSpace R.M] (b : R.M)
    (P : Space) (S : FramedSumSpec.Sphere P) (h : P.dim + P.dim = R.M.dim)
    (l r : Sheet S R b h) {ι : Type} [Finite ι] (o : ι → Sheet S R b h),
    let p := family l r o
    (∀ i k j x y z, baseMap (p i).lift x = baseMap (p k).lift y →
      baseMap (p i).lift x = baseMap (p j).lift z →
      (i,x) = (k,y) ∨ (i,x) = (j,z) ∨ (k,y) = (j,z)) →
    (Pairwise fun i k => ∀ x y, baseMap (p i).lift x = baseMap (p k).lift y →
      (IntersectionSpec.block h (derivative (p i).lift x) (derivative (p k).lift y)).det ≠ 0) →
    ∀ c : ℝ, 0 < c → c < 1 →
    (∀ i k x y, i = none ∨ i = some none → (i,x) ≠ (k,y) →
      baseMap (p i).lift x = baseMap (p k).lift y → |S.radial x 0| < c) →
    ∃ (z : Sheet S R b h) (u v : ℝ) (L T : P ≃ P) (f g : ℝ → ℝ),
      Join l.toCore r.toCore z.toCore ∧
      c < u ∧ u < 1 ∧ -1 < v ∧ v < -c ∧
      Latitude S L f ∧ Latitude S T g ∧ f u < g v ∧
      (∀ x, S.radial x 0 ≤ u → z.lift (L x) = l.lift x ∧ ∀ i, z.N i (L x) = l.N i x) ∧
      (∀ x, v ≤ S.radial x 0 → z.lift (T x) = r.lift x ∧ ∀ i, z.N i (T x) = r.N i x) ∧
      ∀ x, ((∃ y, x ≠ y ∧ baseMap z.lift x = baseMap z.lift y) ∨
        (∃ i y, baseMap z.lift x = baseMap (o i).lift y)) →
        x ∈ L '' {y | |S.radial y 0| < c} ∪ T '' {y | |S.radial y 0| < c}

end IndexGeometry.TOP08.FramedBinarySpec
