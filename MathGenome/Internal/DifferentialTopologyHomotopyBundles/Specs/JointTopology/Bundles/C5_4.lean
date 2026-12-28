import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTransgress

noncomputable section
namespace JointTopology.Bundles.ChernWeil
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds ModelData InvariantData FormData FormRules InvariantRules Transgression
universe u
variable {n m d k : ℕ} {M N G P R : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P] [TopologicalSpace R]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  (B : SmoothPrincipalBundle S L H P)

abbrev ClosedForm (S : Manifold n .euclidean M) (r : ℕ) :=
  ↥((canonicalCalculusValue S).val.closed r)

def restrictForm {U : Set M} (hu : IsOpen U) (α : smoothFormValue S k) :=
  pullbackValue (S := openManifold S U hu) (T := S) Subtype.val
    (exists_openSubset_smoothManifold S U hu).choose_spec.2.2 k α

/-- Homogeneous components of the graded homomorphism and their closed representatives. -/
structure Assignment where
  form : ∀ k, homogeneous H k → PrincipalConnection B → ClosedForm S (2*k)
  glues : ∀ k Q ω {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu),
    restrictForm hu (form k Q ω).val = characteristicForm Q (localForm B ω s)
  projects : ∀ k Q ω, pullbackValue B.proj B.smooth_proj _ (form k Q ω).val =
    characteristicForm Q ω.form
  transgression : ∀ k (Q : homogeneous H (k+1)) (ω η : PrincipalConnection B),
    ∃ I : smoothFormValue S (2*k+1),
      (∀ {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu),
        Integral (integrand Q (localForm B ω s) (localForm B η s)) (restrictForm hu I)) ∧
      (form _ Q η).val - (form _ Q ω).val =
        Transgression.diff S k (((k+1 : ℕ) : ℝ) • I)
  hom : ∀ k, homogeneous H k →ₗ[ℝ] deRhamValue S (.ofNat (2*k))
  represents : ∀ k Q ω, hom k Q = deRhamClassValue S _ (form k Q ω)
  unit : hom 0 (constant H 1) = (deRhamAlgebraValue S).val.one
  mul : ∀ k l (Q : homogeneous H k) (Z : homogeneous H l),
    cast (congrArg (fun r => deRhamValue S (.ofNat r)) (Nat.mul_add 2 k l))
      (hom _ (product Q Z)) =
    (deRhamAlgebraValue S).val.mul (.ofNat (2*k)) (.ofNat (2*l)) (hom k Q) (hom l Z)

def resultType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P),
    Nonempty (Assignment B) ∧
    ∀ {m : ℕ} {N R : Type u} [TopologicalSpace N] [TopologicalSpace R]
      {T : Manifold m .euclidean N} (D : SmoothPrincipalBundle T L H R)
      (f : N → M) (hf : IsSmooth T S f) (g : R → P) (_ : IsSmooth D.totalManifold B.totalManifold g),
      (∀ x, B.proj (g x) = f (D.proj x)) →
      (∀ x h, g (D.action.act x h) = B.action.act (g x) h) →
      ∀ (A : Assignment B) (C : Assignment D) k (Q : homogeneous H k),
        deRhamPullbackValue f hf _ (A.hom k Q) = C.hom k Q

end JointTopology.Bundles.ChernWeil
