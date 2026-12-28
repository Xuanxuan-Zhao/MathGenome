import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_4

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory P202Specs.AlexanderWhitney P202Specs.LocalOrientation
open Top03Specs.LocalSingular (vertex postcompose)
open scoped TensorProduct
namespace JointTopology.SphereGysinSpec
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems EulerSpec
universe u v w
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {R : Type u} [CommRing R]

abbrev Space (V : VBundle ℝ X) (g : V.Metric) := ↥(diskPair V g).subspace
def incl (V : VBundle ℝ X) (g : V.Metric) : TopCat.of (Space V g) ⟶ (diskPair V g).space :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
abbrev piS (V : VBundle ℝ X) (g : V.Metric) :=
  incl V g ≫ (diskIn V g).map ≫ projection V

abbrev Coh (L : System.{u,v} R X) := localH R (base X) L
abbrev Z (L : System.{u,v} R X) := cycles R (base X) L
abbrev Cc (L : System.{u,v} R X) := Cochain (X := TopCat.of X) L
abbrev cl {L : System.{u,v} R X} {k : ℕ} (a : Z L k) : Coh L k := Submodule.Quotient.mk a

def Induced (f : TopCat.of X ⟶ TopCat.of Y) {L : System.{u,v} R X}
    {K : System.{u,v} R Y} (η : pullback f K ⟶ L) (k : ℕ)
    (F : Coh K k →ₗ[R] Coh L k) : Prop :=
  ∀ a : Z K k, ∃ b : Z L k, b.val.val = pull f (K := K) η k a.val.val ∧ F (cl a) = cl b

def left {L : System.{u,v} R X} {d k : ℕ}
    (b : Cc (constLine R X) d) (a : Cc L k) : Cc L (d+k) := fun s =>
  @SMul.smul R (Fiber L s) _ (CupCapSpec.readFace (X := TopCat.of X) (L := constLine R X) b
    (intervalInclusion 0 d _ (by omega)) s : R)
  (CupCapSpec.readFace (X := TopCat.of X) (L := L) a (intervalInclusion d k _ le_rfl) s)

variable (V : VBundle ℝ X) (g : V.Metric) (O : Orientation V) (M : System.{u,v} R X)
abbrev T := tensor (X := TopCat.of X) M (line V O R)
abbrev S := pullback (piS V g) M
abbrev D := pullback (diskIn V g).map (pullback (projection V) M)
abbrev contraction := ∀ x : X, (tensor (X := TopCat.of X) (T V O M) (line V O R)).obj ⟨x⟩ ≃ₗ[R] M.obj ⟨x⟩

def Canonical (c : contraction V O M) : Prop :=
  ∀ x (a : BOrientationSpec.H V x), IsGenerator ℤ a → ∀ m : M.obj ⟨x⟩,
    c x ((m ⊗ₜ[R] image V O R x a) ⊗ₜ[R] image V O R x a) = m

def contracted (c : contraction V O M) {q : ℕ} (a : Cc (T V O M) q)
    (b : Cc (line V O R) V.rank) : Cc M (q+V.rank) := fun s =>
  c (vertex s 0)
    (CupCapSpec.readFace (X := TopCat.of X) (L := T V O M) a
      (intervalInclusion 0 q _ (by omega)) s ⊗ₜ[R]
     CupCapSpec.readFace (X := TopCat.of X) (L := line V O R) b
      (intervalInclusion q V.rank _ le_rfl) s)

structure Maps where
  mul : ∀ q, Coh (T V O M) q →ₗ[R] Coh M (q+V.rank)
  res : ∀ k, Coh M k →ₗ[R] Coh (S V g M) k
  push : ∀ k q : ℕ, q+V.rank = k+1 → Coh (S V g M) k →ₗ[R] Coh (T V O M) q

variable (A : Maps V g O M)
def Exact : Prop :=
  (∀ q, Function.Exact (A.mul q) (A.res (q+V.rank))) ∧
  (∀ k, k < V.rank → Function.Injective (A.res k)) ∧
  (∀ k, k+1 < V.rank → Function.Surjective (A.res k)) ∧
  ∀ k q h, Function.Exact (A.res k) (A.push k q h) ∧
    ∀ y, A.mul q y = 0 ↔ y ∈ Set.range (A.push k q h)

def EulerMap (h : 0 < V.rank) (c : contraction V O M) : Prop :=
  ∀ q (a : Z (T V O M) q) (b : Z (line V O R) V.rank), cl b = euler V O R h →
    ∃ z : Z M (q+V.rank), z.val.val = contracted V O M c a.val.val b.val.val ∧
      A.mul q (cl a) = cl z

/-- The connecting class is represented by the differential of an extension.
Changing the extension by a relative cochain absorbs a relative coboundary. -/
def Connecting (c : contraction V O M)
    (b : cycles R (punctured V) (twist V R O.system) V.rank) : Prop :=
  ∀ k q h (x : Z (S V g M) k),
    ∃ (a : Z (T V O M) q) (z : Cochain (D V g M) k),
      A.push k q h (cl x) = cl a ∧
      (∀ s, z (postcompose (incl V g) s) = x.val.val s) ∧
      cast (congrArg (Cochain (D V g M)) h.symm) (coboundary (D V g M) k z) =
        (-1 : ℤ)^q • (fun s => c (V.proj (vertex (postcompose (diskIn V g).map s) 0))
          (ThomIsoSpec.right V O R (T V O M) q a.val.val b.val.val
            (postcompose (diskIn V g).map s)) : Cochain (D V g M) (q+V.rank))

def Projection : Prop :=
  ∀ d k (b : Z (constLine R X) d) (x : Z (S V g M) k),
    ∃ z : Z (S V g M) (d+k),
      z.val.val = left (L := S V g M)
        (fun s => b.val.val (postcompose (piS V g) s)) x.val.val ∧
      (∀ q (h : q+V.rank = k+1) (a : Z (T V O M) q), A.push k q h (cl x) = cl a →
        ∃ y : Z (T V O M) (d+q), y.val.val = left (L := T V O M) b.val.val a.val.val ∧
          A.push (d+k) (d+q) (by omega) (cl z) = cl y) ∧
      (k+1 < V.rank → ∀ m h, A.push (d+k) m h (cl z) = 0)

def Laws (h : 0 < V.rank) : Prop :=
  Exact V g O M A ∧ Projection V g O M A ∧
  (∀ k, Induced (piS V g) (K := M) (𝟙 _) k (A.res k)) ∧
  ∃ (c : contraction V O M) (e : Lift V)
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles R (punctured V) (twist V R O.system) V.rank),
    Canonical V O M c ∧ EulerMap V g O M A h c ∧
    (∀ x, LiftCompatible V x (e x)) ∧ normalized V O e (Submodule.Quotient.mk a) ∧
    ThomIsoSpec.reduces V O R a b ∧ Connecting V g O M A c b

variable (W : VBundle ℝ Y) (j : W.Metric) (B : Orientation W) (N : System.{u,v} R Y)
  (F : Maps W j B N)
def Natural : Prop :=
  ∀ (f : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] W.E (f x))
    (_ : Continuous (fun p : V.Total => (⟨f p.1,a p.1 p.2⟩ : W.Total)))
    (_ : ∀ x v, j.inner (f x) (a x v) (a x v) = g.inner x v v)
    (hr : V.rank = W.rank) (η : pullback (TopCat.ofHom f) N ⟶ M),
    ∃ (s : TopCat.of (Space V g) ⟶ TopCat.of (Space W j))
      (σ : pullback s (S W j N) ⟶ S V g M)
      (τ : pullback (TopCat.ofHom f) (T W B N) ⟶ T V O M),
      (∀ p : Space V g, (s p).val.val = (⟨f p.val.val.1,a _ p.val.val.2⟩ : W.Total)) ∧
      (∀ p : Space V g, HEq (σ.app ⟨p⟩) (η.app ⟨p.val.val.1⟩)) ∧
      (∀ x m z, τ.app ⟨x⟩ (m ⊗ₜ[R] image W B R (f x) (homologyMap V W f a hr x z)) =
        η.app ⟨x⟩ m ⊗ₜ[R] image V O R x z) ∧
      ∃ (l : ∀ k, Coh N k →ₗ[R] Coh M k)
        (t : ∀ q, Coh (T W B N) q →ₗ[R] Coh (T V O M) q)
        (p : ∀ k, Coh (S W j N) k →ₗ[R] Coh (S V g M) k),
        (∀ k, Induced (TopCat.ofHom f) (K := N) η k (l k) ∧
          Induced (TopCat.ofHom f) (K := T W B N) τ k (t k) ∧
          Induced s (K := S W j N) σ k (p k)) ∧
        (∀ k x, p k (F.res k x) = A.res k (l k x)) ∧
        (∀ q y, HEq (l _ (F.mul q y)) (A.mul q (t q y))) ∧
        ∀ k q h x, t q (F.push k q h x) = A.push k q (by omega) (p k x)

def sequenceType : Prop :=
  ∀ (R : Type u) [CommRing R],
    ∃ G : ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (g : V.Metric)
      (O : Orientation V) (M : System.{u,v} R X), 0 < V.rank → Maps V g O M,
      (∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (g : V.Metric)
        (O : Orientation V) (M : System.{u,v} R X) h, Laws V g O M (G V g O M h) h) ∧
      ∀ {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
        (V : VBundle ℝ X) (g : V.Metric) (O : Orientation V) (M : System.{u,v} R X) h
        (W : VBundle ℝ Y) (j : W.Metric) (B : Orientation W) (N : System.{u,v} R Y) i,
        Natural V g O M (G V g O M h) W j B N (G W j B N i)

/-- With the canonical unit identification the maps are identity, zero, zero.
All squares and the projection identity then hold definitionally or by uniqueness. -/
def zeroType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (g : V.Metric) (h : V.rank = 0)
    (R : Type u) [CommRing R] (M : System.{u,v} R X),
    IsEmpty (Space V g) ∧
    (∃ b : Z (constLine R X) 0, cl b = signedEuler V R h (Iso.refl _) ∧ ∀ s, b.val.val s = (1:R)) ∧
    ∀ k, Subsingleton (Coh (S V g M) k) ∧
      Function.Exact (LinearMap.id : Coh M k →ₗ[R] Coh M k)
        (0 : Coh M k →ₗ[R] Coh (S V g M) k) ∧
      Function.Exact (0 : Coh M k →ₗ[R] Coh (S V g M) k)
        (0 : Coh (S V g M) k →ₗ[R] Coh M (k+1)) ∧
      Function.Exact (0 : Coh (S V g M) k →ₗ[R] Coh M (k+1))
        (LinearMap.id : Coh M (k+1) →ₗ[R] Coh M (k+1))
end JointTopology.SphereGysinSpec
