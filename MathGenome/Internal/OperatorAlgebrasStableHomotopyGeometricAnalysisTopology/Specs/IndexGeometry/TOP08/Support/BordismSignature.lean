import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature

noncomputable section
namespace IndexGeometry.TOP08.Bordism
open DualCells P202Specs.SingularChains Module
open scoped Classical TensorProduct
variable (K : Type) [Field K] (X : Type) [TopologicalSpace X]

abbrev C (n : ℕ) := S X n → K

def diff (n : ℕ) : C K X n →ₗ[K] C K X (n+1) where
  toFun a s := ∑ i : Fin (n+2), (-1 : ℤ)^i.val • a (face i s)
  map_add' a b := by ext s; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext s; simp [Finset.mul_sum, mul_left_comm]

abbrev Z (n : ℕ) := LinearMap.ker (diff K X n)
/-- Coboundaries in the cocycle submodule, including degree zero. -/
def cob (n : ℕ) : Submodule K (Z K X n) := match n with
  | 0 => ⊥
  | m+1 => (LinearMap.range (diff K X m)).comap (Z K X (m+1)).subtype

abbrev H (n : ℕ) := (Z K X n) ⧸ cob K X n

variable {K X} {n : ℕ}
abbrev cl (a : Z K X n) : H K X n := (cob K X n).mkQ a

/-- A linear section of the quotient. The realization statement below
ensures that every choice gives the same pairing. -/
def rep (K : Type) [Field K] (X : Type) [TopologicalSpace X] (n : ℕ) :
    H K X n →ₗ[K] Z K X n :=
  ((cob K X n).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cob K X n).mkQ_surjective)).choose

/-- Front and back faces of the integral fundamental chain. -/
def pairing (w : ZChain X (n+n)) (a b : C K X n) : K :=
  w.sum fun s m => m • (a (front (p := n) (q := n) rfl s) * b (back (p := n) (q := n) rfl s))

def raw (K : Type) [Field K] (w : ZChain X (n+n)) : LinearMap.BilinForm K (C K X n) where
  toFun a :=
    { toFun := fun b => pairing w a b
      map_add' := by
        intro b c
        simp [pairing, Finsupp.sum, mul_add, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r b
        simp [pairing, Finsupp.sum, Finset.mul_sum, mul_assoc, mul_comm] }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    simp [pairing, Finsupp.sum, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro b
    simp [pairing, Finsupp.sum, Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm]

def form (K : Type) [Field K] (w : ZChain X (n+n)) : LinearMap.BilinForm K (H K X n) :=
  let f := (Z K X n).subtype.comp (rep K X n)
  (raw K w).compl₁₂ f f

def realizes (K : Type) [Field K] (w : ZChain X (n+n)) : Prop :=
  ∀ a b : Z K X n, form K w (cl a) (cl b) = pairing w a.val b.val

variable {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
abbrev post (f : C(X,Y)) (s : S X n) : S Y n :=
  P202Specs.AlexanderWhitney.postSimplex (TopCat.ofHom f) n s

/-- Classes represented by restrictions of ambient cocycles. -/
def image (K : Type) [Field K] (A : Set X) (n : ℕ) : Submodule K (H K A n) where
  carrier := {x | ∃ a : Z K X n, ∃ b : Z K A n, x = cl b ∧
    ∀ s, b.val s = a.val (post (⟨Subtype.val, continuous_subtype_val⟩ : C(A,X)) s)}
  zero_mem' := ⟨0,0,(map_zero _).symm,fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl,h⟩ ⟨c,d,rfl,k⟩
    exact ⟨a+c,b+d,(map_add _ _ _).symm,fun s => congrArg₂ (· + ·) (h s) (k s)⟩
  smul_mem' := by
    rintro r _ ⟨a,b,rfl,h⟩
    exact ⟨r • a,r • b,(map_smul _ _ _).symm,fun s => congrArg (r • ·) (h s)⟩

def compares (w : ZChain X (n+n)) : Prop :=
  ∃ e : (ℝ ⊗[ℚ] H ℚ X n) ≃ₗ[ℝ] H ℝ X n,
    (∀ a : Z ℚ X n, ∀ b : Z ℝ X n, (∀ s, b.val s = (a.val s : ℝ)) →
      e (1 ⊗ₜ[ℚ] cl a) = cl b) ∧
    (∀ x y, form ℝ w (e x) (e y) = (form ℚ w).baseChange ℝ x y)

def boundaryResult (A : Set X) (w : ZChain A (n+n)) : Prop :=
  FiniteDimensional ℚ (H ℚ A n) ∧ FiniteDimensional ℝ (H ℝ A n) ∧
  realizes ℚ w ∧ realizes ℝ w ∧ compares w ∧
  (form ℚ w).orthogonal (image ℚ A n) = image ℚ A n ∧
  2 * finrank ℚ (image ℚ A n) = finrank ℚ (H ℚ A n) ∧
  rationalSignature (form ℚ w) = 0 ∧ signature (form ℝ w) = 0

/-- The first marking is outgoing and the second is incoming.
The orientation condition is equality in integral homology. -/
def endsResult (w : ZChain X (n+n)) : Prop :=
  ∀ {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    (f : C(Y,X)) (g : C(T,X)), Topology.IsEmbedding f → Topology.IsEmbedding g →
    IsOpen (Set.range f) → IsOpen (Set.range g) →
    Disjoint (Set.range f) (Set.range g) → Set.range f ∪ Set.range g = Set.univ →
    ∀ (u : ZChain Y (n+n)) (v : ZChain T (n+n)),
    fundamental ∅ u → fundamental ∅ v →
    relZero ∅ (w - ((show ZChain X (n+n) from SmoothPDSpec.push f _ u) - (show ZChain X (n+n) from SmoothPDSpec.push g _ v))) →
    realizes ℝ u ∧ realizes ℝ v ∧
    FiniteDimensional ℝ (H ℝ Y n) ∧ FiniteDimensional ℝ (H ℝ T n) ∧
    (∃ e : H ℝ X n ≃ₗ[ℝ] (H ℝ Y n × H ℝ T n),
      ∀ x y, orthogonalSum (form ℝ u) (-form ℝ v) (e x) (e y) = form ℝ w x y) ∧
    signature (form ℝ w) = signature (form ℝ u) - signature (form ℝ v)

def expected : Prop :=
  ∀ (M : Geometry.Space) [CompactSpace M] (r : ℕ), M.dim = 2*r+2*r+1 →
    let A := M.model.boundary M
    ∀ z : ZChain M (2*r+2*r+1), fundamental A z →
    ∃ w : ZChain A (2*r+2*r), relCycle ∅ w ∧
      boundary ℤ ℤ (TopCat.of M) _ z = SmoothPDSpec.push
        (⟨Subtype.val, continuous_subtype_val⟩ : C(A,M)) _ w ∧
      boundaryResult A w ∧ endsResult w

end IndexGeometry.TOP08.Bordism
