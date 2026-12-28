import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HIncSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellCover

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ShuffleModel
open scoped TensorProduct
universe u
namespace JointTopology.Homotopy.HAttachBoundary
open HReplacements.Spec HLayer C4_2.Spec Incidence Incidence.Splitting
set_option maxHeartbeats 800000

abbrev Ori (p : ℕ) := Chains ℤ (P202Specs.SpheresDisks.disk p) p
abbrev S (m : ℕ) := (upPair.{u} (spherePair m)).space
def rim (m : ℕ) : S.{u} m ⟶ bigDisk (m+1) :=
  TopCat.ofHom ⟨fun x => ULift.up (boundaryInclusion _ x.down), by
    unfold boundaryInclusion
    fun_prop⟩

variable {B : Type u} [TopologicalSpace B] [CWStructure B] {m n : ℕ}
  (a : Cell B (m+1))

/-- The last map gives actual inverse disks. The paths for their centers
are the radial paths followed by the tracks of this homotopy. -/
structure Normalization (n : ℕ) where
  D : Family (spherePair m) m n
  c : Fin n → Cell B m
  G : C(Sphere (m+1) × unitInterval,B)
  start : ∀ x, G (x,0) = characteristic B (m+1) a (boundaryInclusion _ x)
  stays : ∀ x, G x ∈ skeletonLT B (m+1)
  rest : ∀ x ∈ D.rest, G (x,1) ∈ skeletonLT B m
  piece : ∀ i z, G (D.param i z,1) = characteristic B m (c i) z
  endpoints : m = 0 → n = 2 ∧ ∀ x t, G (x,t) = G (x,0)

variable {a}
def route (N : Normalization a n) (i : Fin n) :
    Path (characteristic B (m+1) a (origin _)) (characteristic B m (N.c i) (origin m)) :=
  let x := N.D.param i (origin m)
  (spoke _ a (boundaryInclusion _ x)).trans
    ⟨⟨fun t => N.G (x,t), N.G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      N.start x,N.piece i _⟩

/-- Use the actual orientations of both layers. The disk sum differs from
the attaching cycle by a complement chain and a boundary. -/
def Signs (N : Normalization a n) (η : Ori (m+1)) (θ : Cell B m → Ori m)
    (w : Fin n → ℤ) : Prop :=
  (∀ i, w i = 1 ∨ w i = -1) ∧
  ∃ (b : C (S.{u} m) m) (r : C (restPair.{u} N.D).sub m) (v : C (S.{u} m) ((m : ℤ)+1)),
    (absC (bigDisk (m+1))).d ((m+1 : ℕ) : ℤ) m (insertChain (raiseChain (m+1) η)) =
      (K.map (rim m)).f m b ∧
    b = (∑ i, w i • (K.map (enter N.D i)).f m (insertChain (raiseChain m (θ (N.c i))))) +
      (show C (S.{u} m) m from inc (restPair N.D) m r) + (K.obj (S.{u} m)).d ((m : ℤ)+1) m v

/-- The normalization lifts along with the chosen source disk. Restriction
to each inverse disk gives the characteristic lift at the end of the route. -/
def Lifts (N : Normalization a n) : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (p : Y → B), P202Specs.Topology.Covering p →
    ∀ f : C(Disk (m+1),Y), (∀ z, p (f z) = characteristic B (m+1) a z) →
    ∃ H : C(Sphere (m+1) × unitInterval,Y),
      (∀ x, p (H x) = N.G x) ∧ ∀ x, H (x,0) = f (boundaryInclusion _ x)

variable {E : Type u} [TopologicalSpace E] (s : C(E,B))

lemma stage_mem (m : ℕ) (x : (layer s m).space) :
    pathProj s x.val ∈ skeletonLT B (m+1+1) := by
  have hx : pathProj s x.val ∈ skeletonLT B (m+1) := x.property
  simp only [skeletonLT,Set.mem_iUnion] at hx ⊢
  obtain ⟨k,hk,c,hc⟩ := hx
  exact ⟨k,by omega,c,hc⟩

def inclusionStage (m : ℕ) : (layer s m).space ⟶ (layer s (m+1)).space :=
  TopCat.ofHom ⟨fun x => ⟨x.val, stage_mem s m x⟩,
    continuous_subtype_val.subtype_mk _⟩

variable {p : ℕ}
abbrev Lift (c : Cell B p) := ∀ j : ℤ, (shifted p (fiber s p c)).X j ⟶ C (layer s p).space j

def ProductLift (c : Cell B p) (η : Ori p) (L : Lift s c) : Prop :=
  ∃ g : diskProduct p (fiber s p c) ⟶ layer s p, TransportFormula s p c g ∧
    ∀ (q : ℕ) (z : Chains ℤ (fiber s p c) q),
      L ((p+q : ℕ) : ℤ) (((absC (fiber s p c)).XIsoOfEq
        (show (q : ℤ) = ((p+q : ℕ) : ℤ) - p by omega)).hom (insertChain z)) =
      (K.map g.map).f _ (insertChain (shuffleComponent ℤ (bigDisk p) (fiber s p c) p q
        (raiseChain p η ⊗ₜ[ℤ] z)))

def shiftedMove {X Y : TopCat.{u}} (m : ℕ) (f : X ⟶ Y) (j : ℤ) :
    (shifted (m+1) X).X (j+1) ⟶ (shifted m Y).X j :=
  ((absC X).XIsoOfEq (show j+1-((m+1 : ℕ) : ℤ) = j-m by omega)).hom ≫
    (K.map f).f (j-m)

def Comparison (N : Normalization a n) (w : Fin n → ℤ)
    (η : Ori (m+1)) (θ : Cell B m → Ori m) : Prop :=
  let A := shifted (m+1) (fiber s (m+1) a)
  let P := layer s m
  let Q := layer s (m+1)
  ∃ (L : Lift s a) (M : ∀ c : Cell B m, Lift s c)
    (T : ∀ i, fiber s (m+1) a ⟶ fiber s m (N.c i))
    (δ : ∀ j : ℤ, A.X (j+1) ⟶ C P.space j)
    (H : ∀ j : ℤ, A.X j ⟶ (relC P).X j),
    ProductLift s a η L ∧ (∀ c, ProductLift s c (θ c) (M c)) ∧
    (∀ i x, T i x = move s (route N i) x) ∧
    ∀ j : ℤ,
      L (j+1) ≫ (K.obj (layer s (m+1)).space).d (j+1) j - (shifted (m+1) (fiber s (m+1) a)).d (j+1) j ≫ L j =
        δ j ≫ (K.map (inclusionStage s m)).f j ∧
      δ j ≫ proj P j - (∑ i, w i • (shiftedMove m (T i) j ≫ M (N.c i) j ≫ proj P j)) =
        H (j+1) ≫ (relC P).d (j+1) j - (shifted (m+1) (fiber s (m+1) a)).d (j+1) j ≫ H j

def result : Prop :=
  ∀ {B : Type u} [TopologicalSpace B] [CWStructure B] (m : ℕ) (a : Cell B (m+1))
    (η : Ori (m+1)) (θ : Cell B m → Ori m), Fundamental (m+1) η →
    (∀ c, Fundamental m (θ c)) →
    ∃ (n : ℕ) (N : Normalization a n) (w : Fin n → ℤ),
      Signs N η θ w ∧ Lifts N ∧
      ∀ {E : Type u} [TopologicalSpace E] (s : C(E,B)), Comparison s N w η θ
end JointTopology.Homotopy.HAttachBoundary
