import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTubeTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VCompare

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory P202Specs.AlexanderWhitney P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex)
open scoped TensorProduct
namespace JointTopology.EmbeddingSpec
open ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
  SmoothManifolds ModelData AtlasData BundleOperationsData AbstractTubularData
  BundleMetricData TubeContracts Set
attribute [local instance] normalTopology
universe u v w w'

abbrev absPair := ThomProductSpec.base
variable {R : Type u} [CommRing R] {X Y : TopCat.{w}}
abbrev Z (L : System.{u,v} R X) := cycles R (absPair X) L
abbrev Coh (L : System.{u,v} R X) := localH R (absPair X) L

def left (L : System.{u,v} R X) {d q k : ℕ} (h : d+q=k)
    (b : Cochain (constLine R X) d) (a : Cochain L q) : Cochain L k :=
  fun s => (show R from CupCapSpec.readFace b (intervalInclusion 0 d k (by omega)) s) •
    CupCapSpec.readFace a (intervalInclusion d q k (by omega)) s

def formula (f : X ⟶ Y) (L : System.{u,v} R Y) (K : System.{u,w'} R X)
    (r : ℕ) (G : ∀ q, Coh K q →ₗ[R] Coh L (q+r)) : Prop :=
  ∀ d q (b : Z (constLine R Y) d) (a : Z K q) (c : Z L (q+r)),
    G q (Submodule.Quotient.mk a) = Submodule.Quotient.mk c →
    ∃ (s : Z K (d+q)) (t : Z L (d+q+r)),
      s.val.val = left K rfl (CupCapSpec.restrictAlong f (A := constLine R Y) b.val.val) a.val.val ∧
      t.val.val = left L (Nat.add_assoc d q r).symm b.val.val c.val.val ∧
      G (d+q) (Submodule.Quotient.mk s) = Submodule.Quotient.mk t

variable {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (L : System.{u,v} R M)

def supportPair : Pair := ⟨TopCat.of M, (range i)ᶜ⟩
abbrev res := pullback (TopCat.ofHom i) L

def extension : Prop :=
  IsClopen (range i) ∧
  ∃ G : ∀ q, Coh (res i L) q →ₗ[R] Coh (X := TopCat.of M) L (q+0),
    formula (TopCat.ofHom i) L (res i L) 0 G ∧
    ∀ q (a : Z (res i L) q), ∃ c : cycles R (supportPair i) L q,
      CupCapSpec.restrictAlong (TopCat.ofHom i) (A := L) c.val.val = a.val.val ∧
      ∃ b : Z (X := TopCat.of M) L q, b.val.val = c.val.val ∧
        G q (Submodule.Quotient.mk a) = Submodule.Quotient.mk b

variable (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (O : Orientation D.V)
abbrev input := tensor (X := TopCat.of P) (res i L) (line D.V O R)
abbrev output := ThomIsoSpec.target D.V O R (input i L N D O)

def tubePair (A : TubularNeighborhood N) : Pair :=
  ⟨TopCat.of A.domain, {z | z.val.snd ≠ 0}⟩
def chartMap (A : TubularNeighborhood N) : (tubePair i N A).space ⟶ TopCat.of M :=
  TopCat.ofHom ⟨fun z => (A.homeomorph z).val, continuous_subtype_val.comp A.homeomorph.continuous⟩

def matching (A : TubularNeighborhood N) (j : (tubePair i N A).space ⟶ (punctured D.V).space)
    (k : ℕ) (E : localH R (punctured D.V) (output i L N D O) k ≃ₗ[R]
      localH R (supportPair i) L k) : Prop :=
  ∃ scaleMap : ∀ z : A.domain, (output i L N D O).obj ⟨j z⟩ ≃ₗ[R] L.obj ⟨chartMap i N A z⟩,
    (∀ z : A.domain, ∃
        (p : Path (i (j z : D.V.Total).proj) (chartMap i N A z)),
      (∀ t, ∃ h, p t = (A.homeomorph ⟨normalScale N t.val z.val,h⟩).val) ∧
      ∀ a : H D.V (j z : D.V.Total).proj, P202Specs.LocalOrientation.IsGenerator ℤ a →
      ∀ y : L.obj ⟨i (j z : D.V.Total).proj⟩,
        let o := BundleOrientationSpec.image D.V O R (j z : D.V.Total).proj a
        scaleMap z ((y ⊗ₜ[R] o) ⊗ₜ[R] o) = transport (X := TopCat.of M) L (.mk p) y) ∧
    ∃ B : localH R (supportPair i) L k ≃ₗ[R]
        localH R (tubePair i N A) (pullback (chartMap i N A) L) k,
      (∀ c : cycles R (supportPair i) L k,
        ∃ b : cycles R (tubePair i N A) (pullback (chartMap i N A) L) k,
          b.val.val = CupCapSpec.restrictAlong (chartMap i N A) (A := L) c.val.val ∧
          B (Submodule.Quotient.mk c) = Submodule.Quotient.mk b) ∧
      ∀ c : cycles R (punctured D.V) (output i L N D O) k,
        ∃ b : cycles R (tubePair i N A) (pullback (chartMap i N A) L) k,
          (∀ s, b.val.val s = scaleMap (vertex s 0)
            (CupCapSpec.restrictAlong j (A := output i L N D O) c.val.val s)) ∧
          B (E (Submodule.Quotient.mk c)) = Submodule.Quotient.mk b

def positive : Prop :=
  ∃ (e : Lift D.V) (_ : ∀ x, LiftCompatible D.V x (e x))
    (a : cycles ℤ (punctured D.V) (coeff D.V O) D.V.rank)
    (b : cycles R (punctured D.V) (twist D.V R O.system) D.V.rank),
    normalized D.V O e (Submodule.Quotient.mk a) ∧ ThomIsoSpec.reduces D.V O R a b ∧
    ∃ G : ∀ q, Coh (input i L N D O) q →ₗ[R] Coh (X := TopCat.of M) L (q+D.V.rank),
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

def gysinType : Prop :=
  ∀ {m n : ℕ} {P M : Type w} [TopologicalSpace P] [TopologicalSpace M]
    (T : Manifold m .euclidean P) (S : Manifold n .euclidean M) (i : C(P,M)),
    IsSmoothEmbedding T S i → IsClosed (range i) →
    ∃ N : NormalBundle T S i, (∃ A, NormalCompatible N A) ∧
    Nonempty (Comparison.Presentation (normalBundle N)) ∧
    ∀ (R : Type u) [CommRing R] (L : System.{u,v} R M),
      (n-m = 0 → extension i L) ∧
      ∀ D : Comparison.Presentation (normalBundle N), D.V.rank = n-m ∧
        (0 < D.V.rank → ∀ O : Orientation D.V, positive i L N D O)

end JointTopology.EmbeddingSpec
