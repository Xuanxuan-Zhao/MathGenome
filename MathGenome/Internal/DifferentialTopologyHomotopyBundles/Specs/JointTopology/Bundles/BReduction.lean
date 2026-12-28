import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCoset

noncomputable section
namespace JointTopology.Bundles.Reduction
open Specs.Geo0702.Core.Principal SmoothManifolds.ModelData
universe u
variable {G X P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace P] (B : PrincipalBundle G X P) (H : Subgroup G)

def orbits : Setoid P where
  r p q := ∃ h : H, B.action.act p h.val = q
  iseqv := by
    refine ⟨fun p => ⟨1,B.action.act_one p⟩, ?_, ?_⟩
    · rintro p _ ⟨h,rfl⟩
      exact ⟨h⁻¹, by simp [B.action.act_mul, B.action.act_one]⟩
    · rintro p _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨g*h,(B.action.act_mul _ _ _).symm⟩

abbrev Space := Quotient (orbits B H)
def proj : Space B H → X := Quotient.lift B.proj (by
  rintro p _ ⟨h,rfl⟩
  exact (B.proj_act _ _).symm)

abbrev Sections := {s : C(X,Space B H) // ∀ x, proj B H (s x) = x}

def Restricted (Q : Set P) (D : PrincipalBundle H X Q) : Prop :=
  (∀ q, D.proj q = B.proj q.val) ∧
  ∀ q h, (D.action.act q h).val = B.action.act q.val h.val

abbrev Subbundles := {Q : Set P // ∃ D : PrincipalBundle H X Q, Restricted B H Q D}

def reductionType : Prop :=
  ∀ {n : ℕ} {G X P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace P] (S : Manifold n .euclidean G), LieStructure S →
    ∀ (B : PrincipalBundle G X P) (H : Subgroup G), IsClosed (H : Set G) →
    (∃ (R : ContinuousRepresentation G (G ⧸ H))
       (e : Space B H ≃ₜ AssociatedTotal B R.rep),
      (∀ g v, R.rep g v = g • v) ∧
      (∀ p, e (Quotient.mk (orbits B H) p) = associatedMk B R.rep p (QuotientGroup.mk 1)) ∧
      ∀ z, associatedProj B R.rep (e z) = proj B H z) ∧
    (∃ E : Sections B H ≃ Subbundles B H,
      (∀ s p, p ∈ (E s).val ↔ Quotient.mk (orbits B H) p = s.val (B.proj p)) ∧
      ∀ Q (q : Q.val), (E.symm Q).val (B.proj q.val) = Quotient.mk (orbits B H) q.val) ∧
    ∀ (Q : Set P) (D : PrincipalBundle H X Q), Restricted B H Q D →
      ∃ (A : Change.Extension D H.subtype) (e : PrincipalIso A.bundle B),
        ∀ q g, e.toHomeomorph (Change.mk D H.subtype q g) = B.action.act q.val g

end JointTopology.Bundles.Reduction
