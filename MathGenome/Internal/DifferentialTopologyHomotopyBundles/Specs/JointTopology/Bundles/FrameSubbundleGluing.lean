import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothFrames
namespace JointTopology.Bundles.FrameSubbundleGluing
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence SmoothFrames

def statement : Prop :=
  framesType →
  ∀ {K : Type} [RCLike K] {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {W : VBundle K X} (D : Lift S W)
    (k : ℕ) (N : ∀ x, Submodule K (W.E x)),
    (∀ {P : Type} [TopologicalSpace P]
      {C : MatrixModel (MonoidHom.id (GeneralLinear K k))}
      {B : Principal C S P} {R : VBundle K X} {F : Lift S R} {m : Option R.Metric}
      {J : Link (MonoidHom.id (GeneralLinear K k)) B.toPrincipalBundle R m},
      Evaluates (B := B) F J →
      ∀ {t : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold t .euclidean Y)
        (p : Y → P), IsSmooth T B.totalManifold p →
        ∀ w : Y → R.Total, Plot F T w → (∀ y, B.proj (p y) = (w y).1) →
          ∃ v : Y → Std K k, SmoothOnBase T v Set.univ ∧ ∀ y, J.ev (p y) (v y) = w y) →
    (∀ x : X, ∃ (U : Set X) (_ho : IsOpen U), x ∈ U ∧
        ∃ a : ∀ z : U, Std K k ≃ₗ[K] ↥(N z.val),
        ∀ {t : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold t .euclidean Y)
          (p : Y → U), IsSmooth T S (fun y => (p y).val) →
          ∀ v : Y → Std K k, SmoothOnBase T v Set.univ ↔
            Plot D T (fun y => ⟨(p y).val,(a (p y) (v y)).val⟩)) →
    ∃ (R : VBundle K X) (F : Lift S R) (j : ∀ x, R.E x ≃ₗ[K] ↥(N x)),
      Carries F D (fun z => ⟨z.1,(j z.1 z.2).val⟩)
end JointTopology.Bundles.FrameSubbundleGluing
