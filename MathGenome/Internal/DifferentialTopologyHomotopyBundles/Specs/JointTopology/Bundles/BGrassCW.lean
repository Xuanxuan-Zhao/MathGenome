import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellCover

noncomputable section
namespace JointTopology.Bundles.Grass.Schubert
open P202.Cellular Charts Set Topology
variable {K : Type} [RCLike K] {r N : ℕ} {s : WithTop ℕ}

def flag (K : Type) [RCLike K] (n : ℕ) : Submodule K (ℕ → K) where
  carrier := {v | ∀ i, n ≤ i → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

/-- Both the pivot coordinates and the positions are zero based. -/
def pivots (a : Index r) (w : Plane K r s) : Prop :=
  ∀ n, Module.finrank K ↥(w.space ⊓ flag K n) =
    (Finset.univ.filter fun j => a j < n).card

def dim (K : Type) [RCLike K] (a : Index r) :=
  Module.finrank ℝ K * ∑ j, (a j - j.val)

def bounded (a : Index r) (N : ℕ) := ∀ j, a j < N

structure Model (K : Type) [RCLike K] (r : ℕ) where
  cw : CWStructure (Plane K r ⊤)
  label : (Σ n, @Cell _ _ cw.toCellStructure n) ≃ Index r
  dimension : letI := cw
              ∀ n (c : Cell (Plane K r ⊤) n), dim K (label ⟨n,c⟩) = n
  strata : letI := cw
           ∀ n (c : Cell (Plane K r ⊤) n), openCell _ n c = {w | pivots (label ⟨n,c⟩) w}
  stages : letI := cw
           ∀ N : ℕ, ∃ A : Subcomplex (Plane K r ⊤),
             A.carrier = range (extendPlane (s := ↑N) le_top) ∧
             (∀ n c, c ∈ A.cells n ↔ bounded (label ⟨n,c⟩) N) ∧
             IsEmbedding (extendPlane (𝕜 := K) (r := r) (s := ↑N) le_top) ∧
             ∃ (_ : CWStructure (Plane K r ↑N)) (e : ∀ n, Cell (Plane K r ↑N) n ≃ A.cells n),
               ∀ n c z, extendPlane le_top (characteristic _ n c z) =
                 characteristic _ n (e n c).val z

def lengthSq (N : ℕ) (z : ℕ → K) := ∑ i ∈ Finset.range N, ‖z i‖ ^ 2

def fiber (N : ℕ) (w : Plane K r ⊤) : Set (ℕ → K) :=
  {z | z ∈ flag K N ∧ lengthSq N z ≤ 1 ∧
    ∀ v ∈ w.space, ∑ i ∈ Finset.range N, star (v i) * z i = 0}

/-- Characteristic disks for a last pivot at coordinate N, in ambient dimension N+1. -/
def recursiveDisks (M : ∀ r, Model K r) : Prop :=
  ∀ r N : ℕ, letI := (M r).cw
             letI := (M (r+1)).cw
             ∀ n (c : Cell (Plane K r ⊤) n) m (b : Cell (Plane K (r+1) ⊤) m),
    (∀ j : Fin r, (M (r+1)).label ⟨m,b⟩ j.castSucc = (M r).label ⟨n,c⟩ j) →
    (M (r+1)).label ⟨m,b⟩ (Fin.last r) = N →
    let k := Module.finrank ℝ K * (N-r)
    ∃ (e : (↥(Disk n) × ↥(Disk k)) ≃ₜ Disk m)
      (z : C(↥(Disk n) × ↥(Disk k), ℕ → K)),
      ∀ x : Disk n, let w := characteristic (Plane K r ⊤) n c x
                    BijOn (fun y => z (x,y)) univ (fiber N w) ∧
                    ∀ y : Disk k,
                      (‖(e (x,y)).val‖ < 1 ↔ ‖x.val‖ < 1 ∧ ‖y.val‖ < 1) ∧
                      (lengthSq N (z (x,y)) < 1 ↔ ‖y.val‖ < 1) ∧
                      (characteristic _ m b (e (x,y))).space =
                        w.space ⊔ Submodule.span K {(z (x,y) +
                          Pi.single N ((Real.sqrt (1 - lengthSq N (z (x,y)))) : K))}

def ordinaryType : Prop :=
  ∀ (K : Type) [RCLike K], ∃ M : ∀ r, Model K r, recursiveDisks M

def startType : Prop :=
  ∀ (K : Type) [RCLike K], (∀ s, Nonempty (Unique (Plane K 0 s))) ∧
    ∀ N : ℕ, Nonempty (Unique (Plane K N ↑N))

def lifted {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [CWStructure X]
    (p : E → X) : Prop :=
  ∃ (_ : CWStructure E) (e : ∀ n, Homotopy.HCellCover.Spec.Lifts p n ≃ Cell E n),
    (∀ n f, characteristic E n (e n f) = f.val) ∧
    ∀ A : Subcomplex X, ∃ B : Subcomplex E, B.carrier = p ⁻¹' A.carrier

def orientedType : Prop :=
  ∀ r, 1 ≤ r →
    (∀ N : ℕ, ∀ [_inst : CWStructure (Plane ℝ r ↑N)], lifted (forget (r := r) (s := ↑N))) ∧
    (∀ [_inst : CWStructure (Plane ℝ r ⊤)], lifted (forget (r := r) (s := ⊤))) ∧
    ∀ N : ℕ, (forget (r := r) (s := ⊤)) ⁻¹' range (extendPlane (s := ↑N) le_top) =
      range (extendOriented (s := ↑N) le_top) ∧
      IsEmbedding (extendOriented (r := r) (s := ↑N) le_top)

end JointTopology.Bundles.Grass.Schubert
