import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_4
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory P202Specs.AlexanderWhitney P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex)
open scoped TensorProduct
namespace JointTopology.SelfIntersectionSpec
open EmbeddingSpec
open ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
  SmoothManifolds ModelData AtlasData BundleOperationsData AbstractTubularData
  BundleMetricData TubeContracts Set
attribute [local instance] normalTopology
universe u v w w'

variable {R : Type u} [CommRing R] {X Y : TopCat.{w}}
variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (L : System.{u,v} R M)


open CupCapSpec
def contraction (B : System.{u,u,w} R P)
    (e : tensor (X := TopCat.of P) B B ≅ constLine R P) (x : FundamentalGroupoid P) :=
  (TensorProduct.assoc R ((res i L).obj x) (B.obj x) (B.obj x)).trans
    ((TensorProduct.congr (LinearEquiv.refl R ((res i L).obj x)) (e.app x).toLinearEquiv).trans
      (TensorProduct.rid R ((res i L).obj x)))

variable (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (O : Orientation D.V)

def clopenConstruction (G : ∀ q, Coh (res i L) q →ₗ[R] Coh (X := TopCat.of M) L (q+0)) : Prop :=
  IsClopen (range i) ∧
  
    formula (TopCat.ofHom i) L (res i L) 0 G ∧
    ∀ q (a : Z (res i L) q), ∃ c : cycles R (supportPair i) L q,
      CupCapSpec.restrictAlong (TopCat.ofHom i) (A := L) c.val.val = a.val.val ∧
      ∃ b : Z (X := TopCat.of M) L q, b.val.val = c.val.val ∧
        G q (Submodule.Quotient.mk a) = Submodule.Quotient.mk b

def normalConstruction (G : ∀ q, Coh (input i L N D O) q →ₗ[R] Coh (X := TopCat.of M) L (q+D.V.rank)) : Prop :=
  ∃ (e : Lift D.V) (_ : ∀ x, LiftCompatible D.V x (e x))
    (a : cycles ℤ (punctured D.V) (coeff D.V O) D.V.rank)
    (b : cycles R (punctured D.V) (twist D.V R O.system) D.V.rank),
    normalized D.V O e (Submodule.Quotient.mk a) ∧ ThomIsoSpec.reduces D.V O R a b ∧
    
      formula (TopCat.ofHom i) L (input i L N D O) D.V.rank G ∧
      ∀ q, ∃ (Φ : Coh (input i L N D O) q ≃ₗ[R]
          localH R (punctured D.V) (output i L N D O) (q+D.V.rank))
        (E : localH R (punctured D.V) (output i L N D O) (q+D.V.rank) ≃ₗ[R]
          localH R (supportPair i) L (q+D.V.rank)),
        (∀ c : Z (input i L N D O) q,
          ∃ d : cycles R (punctured D.V) (output i L N D O) (q+D.V.rank),
            d.val.val = ThomIsoSpec.right D.V O R (input i L N D O) q c.val.val b.val.val ∧
            Φ (Submodule.Quotient.mk c) = Submodule.Quotient.mk d) ∧
        (∀ A : TubularNeighborhood N, NormalCompatible N A →
          ∃ j : (tubePair i N A).space ⟶ (punctured D.V).space,
            (∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) ∧
            matching i L N D O A j (q+D.V.rank) E) ∧
        ∀ c (d : cycles R (supportPair i) L (q+D.V.rank)),
          E (Φ c) = Submodule.Quotient.mk d →
          ∃ t : Z (X := TopCat.of M) L (q+D.V.rank), t.val.val = d.val.val ∧
            G q c = Submodule.Quotient.mk t


def selfIntersectionType : Prop :=
  ∀ {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
    (T : Manifold m .euclidean P) (S : Manifold n .euclidean M) (i : C(P,M)),
    IsSmoothEmbedding T S i → IsClosed (range i) →
    ∃ N : NormalBundle T S i, (∃ A, NormalCompatible N A) ∧
    Nonempty (Comparison.Presentation (normalBundle N)) ∧
    ∀ (R : Type u) [CommRing R] (L : System.{u,v} R M)
      (D : Comparison.Presentation (normalBundle N)), D.V.rank = n-m ∧
    (∀ hr : D.V.rank = 0, (∃ G, clopenConstruction i L G) ∧
      ∀ G, clopenConstruction i L G → ∀ q (a : Z (res i L) q),
    ∃ (y : Z (X := TopCat.of M) L q) (p : Z (res i L) q)
      (b : Z (X := TopCat.of P) (constLine R P) 0),
      G q (Submodule.Quotient.mk a) = Submodule.Quotient.mk y ∧
      p.val.val = restrictAlong (TopCat.ofHom i) (A := L) y.val.val ∧
      Submodule.Quotient.mk b = EulerSpec.signedEuler D.V R hr (Iso.refl _) ∧
      ∀ s, p.val.val s = (show R from readFace b.val.val (intervalInclusion q 0 q le_rfl) s) •
        readFace a.val.val (intervalInclusion 0 q q (by omega)) s) ∧
    ∀ (hr : 0 < D.V.rank) (O : Orientation D.V),
      (∃ G, normalConstruction i L N D O G) ∧
      ∀ G, normalConstruction i L N D O G → ∀ q (a : Z (input i L N D O) q),
    ∀ e : tensor (X := TopCat.of P) (line D.V O R) (line D.V O R) ≅ constLine R P,
    (∀ x (z : H D.V x), P202Specs.LocalOrientation.IsGenerator ℤ z →
      e.hom.app ⟨x⟩ (BundleOrientationSpec.image D.V O R x z ⊗ₜ[R]
        BundleOrientationSpec.image D.V O R x z) = (1:R)) →
    ∃ (y : Z (X := TopCat.of M) L (q+D.V.rank))
      (r p : Z (res i L) (q+D.V.rank)) (b₀ : Z (X := TopCat.of P) (line D.V O R) D.V.rank),
      G q (Submodule.Quotient.mk a) = Submodule.Quotient.mk y ∧
      r.val.val = restrictAlong (TopCat.ofHom i) (A := L) y.val.val ∧
      Submodule.Quotient.mk b₀ = EulerSpec.euler D.V O R hr ∧
      (∀ s, p.val.val s = contraction i L (line D.V O R) e ⟨vertex s 0⟩
        (readFace a.val.val (intervalInclusion 0 q _ (by omega)) s ⊗ₜ[R]
         readFace b₀.val.val (intervalInclusion q D.V.rank _ le_rfl) s)) ∧
      (Submodule.Quotient.mk r : Coh (res i L) _) = Submodule.Quotient.mk p

end JointTopology.SelfIntersectionSpec
