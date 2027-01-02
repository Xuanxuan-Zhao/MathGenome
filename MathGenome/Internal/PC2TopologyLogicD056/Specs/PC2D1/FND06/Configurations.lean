import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GZero
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_02

namespace PC2D1.FND06.Configurations
open PC2D1.FND05.SequenceTrees Analytic Set
universe u
variable {X : Type u}

/-- The newest (last) bit is stored first. -/
def Bits (n : ℕ) : Type := Nat.rec Unit (fun _ T => Bool × T) n

/-- None is the new split. Some (b,e) appends b to the common suffix of e. -/
def Split (n : ℕ) : Type := Nat.rec Empty (fun _ T => Option (Bool × T)) n

instance bitsFinite : (n : ℕ) → Fintype (Bits n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI := bitsFinite n
    exact inferInstanceAs (Fintype (Bool × Bits n))

instance splitFinite : (n : ℕ) → Fintype (Split n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n+1 => by
    letI := splitFinite n
    exact inferInstanceAs (Fintype (Option (Bool × Split n)))

def readBits (x : Cantor) : (n : ℕ) → Bits n
  | 0 => ()
  | n+1 => (x n, readBits x n)

def node (s : ℕ → Word Bool) (n : ℕ) : Bits n :=
  readBits (fun i => (s n)[i]?.getD false) n

abbrev Config (X : Type u) (n : ℕ) := (Bits n → X) × (Split n → Baire)

def copy {n : ℕ} (b : Bool) (c : Config X (n+1)) : Config X n :=
  (fun i => c.1 (b,i), fun e => c.2 (some (b,e)))

def bridge (s : ℕ → Word Bool) {n : ℕ} (c : Config X (n+1)) : (X × X) × Baire :=
  ((c.1 (false,node s n), c.1 (true,node s n)), c.2 none)

def Valid (s : ℕ → Word Bool) (F : Set ((X × X) × Baire)) :
    (n : ℕ) → Config X n → Prop
  | 0, _ => True
  | n+1, c => (∀ b, Valid s F n (copy b c)) ∧ bridge s c ∈ F

def extend (s : ℕ → Word Bool) (F : Set ((X × X) × Baire)) {n : ℕ}
    (A : Set (Config X n)) : Set (Config X (n+1)) :=
  {c | (∀ b, copy b c ∈ A) ∧ bridge s c ∈ F}

def Independent (G : Set (X × X)) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (x,y) ∉ G

variable [TopologicalSpace X]

def Small (G : Set (X × X)) (A : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ i, @MeasurableSet X (borel X) (U i) ∧ Independent G (U i)) ∧
    A ⊆ ⋃ i, U i

def Large (G : Set (X × X)) {n : ℕ} (A : Set (Config X n)) : Prop :=
  ∀ B, Small G B → ∃ c ∈ A, ∀ i, c.1 i ∉ B

namespace Expected
def closedWitness : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {G : Set (X × X)}, analytic G →
    ∃ F : Set ((X × X) × Baire), IsClosed F ∧ G = Prod.fst '' F

def independentHull : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {G : Set (X × X)}, analytic G →
    (∀ x y, (x,y) ∈ G → (y,x) ∈ G) → ∀ {A : Set X}, analytic A → Independent G A →
    ∃ B, @MeasurableSet X (borel X) B ∧ A ⊆ B ∧ Independent G B

def extension : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {s : ℕ → Word Bool}
    {G : Set (X × X)} {F : Set ((X × X) × Baire)}, IsClosed F → G = Prod.fst '' F →
    (∀ x y, (x,y) ∈ G → (y,x) ∈ G) → ∀ {n : ℕ} {A : Set (Config X n)},
    A ⊆ {c | Valid s F n c} → analytic A → Large G A →
    extend s F A ⊆ {c | Valid s F (n+1) c} ∧ analytic (extend s F A) ∧ Large G (extend s F A)

attribute [local instance] PiNat.metricSpaceNatNat

/-- Applies in particular to any chosen compatible complete metric on X.
The witness metric is the complete Baire ultrametric. -/
def thin : Prop :=
  ∀ {X : Type u} [MetricSpace X] [PolishSpace X] {G : Set (X × X)}
    {m : ℕ} {A : Set (Config X m)}, analytic A → Large G A → ∀ ε : ℝ, 0 < ε →
    ∃ D ⊆ A, analytic D ∧ Large G D ∧
      ∃ r : ℝ, r < ε ∧ ∀ c ∈ D, ∀ d ∈ D,
        (∀ i, dist (c.1 i) (d.1 i) ≤ r) ∧ (∀ e, dist (c.2 e) (d.2 e) ≤ r)
end Expected
end PC2D1.FND06.Configurations
