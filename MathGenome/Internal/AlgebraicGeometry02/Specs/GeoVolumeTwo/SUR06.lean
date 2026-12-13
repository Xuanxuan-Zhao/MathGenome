import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BIR01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricOrbits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ChainNormal

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace GeoVolumeTwo.SUR06Spec
open Toric
universe u
variable {N : Type u} [AddCommGroup N] {k : Type u} [Field k]
  {σ : Set (RealSpace N)} {Γ : Set (Set (RealSpace N))}

/-- The full affine target chart identifies the target with Spec of the
semigroup algebra. The projective-space factorization is over the whole
target.
Pullbacks along a cover of the orbit complement express the isomorphism there. -/
def Resolved (A : Model k Γ) (B : Model k {τ | FaceOf τ σ})
    (p : A.X.left ⟶ B.X.left) : Prop :=
  Subdivides Γ {τ | FaceOf τ σ} ∧ Smooth A.X.hom ∧
  Induced A B (RingHom.id k) LinearMap.id p ∧
  A.embedding.left ≫ p = B.embedding.left ∧ IsProper p ∧
  IsAffine B.X.left ∧ ClassicallyProjective p ∧
  ∃ s, IsIso (B.j σ s) ∧
  ∃ i, OrbitFamily B i ∧ IsClosed (Set.range (i σ s).left) ∧
    ∀ x : B.X.left, x ∉ Set.range (i σ s).left ↔
      ∃ τ, ∃ t : τ ∈ Γ, ∃ h : FaceOf τ σ, τ ≠ σ ∧ x ∈ Set.range (B.j τ h) ∧
        IsPullback (A.j τ t) (𝟙 (chartSpec k τ)) p (B.j τ h)

def surface : Prop :=
  ∀ (k N : Type u) [Field k] [AddCommGroup N], IsLattice N →
    Module.finrank ℤ N = 2 → ∀ σ : Set (RealSpace N), IsCone σ → coneDim σ = 2 →
    ∃ Γ, ∃ (A : Model k Γ) (B : Model k {τ | FaceOf τ σ})
      (p : A.X.left ⟶ B.X.left), Resolved A B p

open Chain
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple IsUniversal HasChartCoordinates)

/-- The components are specified by compatible principal ideals in the
covering planes. Each pair of affine axes with reciprocal parameters
presents one P¹. AxisChange and MatchingFrames identify the conormal
by its transition in these very parameters. -/
def hypersurface : Prop :=
  ∀ (k : Type u) [Field k] (r : ℕ), 2 ≤ r →
  ∃ (A : Model k (chain.{u} r)) (B : Model k (base.{u} r)) (p : A.X.left ⟶ B.X.left),
    Resolved (σ := sector 0 r) A B p ∧
    (∀ x : A.X.left, ∃ i < r, ∃ s, x ∈ Set.range (A.j (plane i) s)) ∧
    ∃ f, Presentation k r f ∧ ∃ c, AxisCharts r f c ∧
    let eqn := fun j i : ℕ => if j = i then (c i).a else if j = i+1 then (c i).b else 1
    (∀ i, i < r → ∃ (h : plane.{u} i ⊆ sector 0 r), ∃ s t,
      A.j (plane i) s ≫ p = faceMap k h ≫ B.j (sector 0 r) t ∧
      let g := (restrictRing k h).comp f
      Ideal.span {g (MvPolynomial.X 0), g (MvPolynomial.X 1), g (MvPolynomial.X 2)} =
        Ideal.span {∏ j ∈ Finset.Ioo 0 r, eqn j i}) ∧
    (∀ j i n, ∀ F : Set (RealSpace Chain.N.{u}), ∀ (l : F ⊆ plane i) (h : F ⊆ plane n),
      Ideal.span {restrictRing k l (eqn j i)} = Ideal.span {restrictRing k h (eqn j n)}) ∧
    ∀ i, i+1 < r →
      let P := projectiveSpace (Spec (.of k)) 1
      IsProper P.hom ∧
      ∃ (C : StandardCharts (Spec (.of k)) 1) (q : Tuple P.left 1),
        IsUniversal C q ∧ HasChartCoordinates C q (𝟙 P) ∧
        ∃ (h : IsLineBundle (tensor q.line.val q.line.val))
          (hd : IsLineBundle (dual (tensor q.line.val q.line.val))),
          let L : LineBundle P.left := ⟨_, h⟩
          let D : LineBundle P.left := ⟨_, hd⟩
          AxisChange (c i) (c (i+1)) 2 ∧ MatchingFrames C L 2 ∧
          lineBundleDegree P.hom L = 2 ∧ lineBundleDegree P.hom D = -2
end GeoVolumeTwo.SUR06Spec
