import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelDuality

noncomputable section
namespace IndexGeometry.TOP08.CapFrameChangeSpec
open SimpleMaps SmoothPDSpec DeckSpec DualCells KernelDualitySpec
open P202.Cellular P202Specs.Topology P202Specs.AlexanderWhitney
open JointTopology.Homotopy KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section
variable {X Y : TopCat.{0}} [CWStructure X]
    {f : C(X,Y)} {b : Y} {R : Subcomplex X} {ω : ∀ k, DiskOrientation.{0} k}
    {a : Choices f b R}

abbrev Basis (c : CWStructure (DeckSpec.Space f b)) (P : @Frame X _ _ Y _ f b R ω a c)
    (M : Chains (Pi1 Y b)) : Type := by
  letI := c
  exact Enumeration P M

abbrev value (c : CWStructure (DeckSpec.Space f b)) {P : @Frame X _ _ Y _ f b R ω a c}
    {M : Chains (Pi1 Y b)} (m : Basis (X := X) (Y := Y) c P M) :=
  letI := c
  readFace (X := X) (Y := Y) m
end

def TableSimple {Z G : Type} [TopologicalSpace Z] [Group G] {n : ℕ}
    {M C V : Chains G} (E : Dual n M V) (w : ZChain Z n)
    (u : ∀ i : ℕ, S Z i → M.V i) (v : ∀ i : ℕ, S Z i → C.V i) : Prop :=
  ∃ h : Map V C, torsion h 0 ∧ ∀ (p q : ℕ) (e : p+q=n) j k,
    h.app q (Pi.single (E.index p q (by omega) j) 1) k =
      w.sum fun s l => l • (bar (u p (front e s) j) * v q (back e s) k)

def Independent : Prop :=
  ∀ {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (A : Subcomplex X) (n : ℕ) (f : C(X,Y)) (b : Y) (R : Subcomplex X),
    R.carrier = ∅ → ∀ (ω : ∀ k, DiskOrientation.{0} k)
    (x : PDSpec.cycles A.carrier n) (w : ZChain (DeckSpec.Space f b) n),
    push (⟨projection f b, continuous_fst.comp continuous_subtype_val⟩ :
      C(DeckSpec.Space f b,X)) n w = x.val →
    (∀ (a : Choices f b R) (a' : Choices f b A) [c : CWStructure (DeckSpec.Space f b)]
      (P : Frame f b R ω a) (P' : Frame f b A ω a')
      {M C V : Chains (Pi1 Y b)} (m : Enumeration P M) (m' : Enumeration P' C)
      (E : Dual n M V), TableSimple (C := C) E w
        (value (X := X) (Y := Y) c m) (value (X := X) (Y := Y) c m')) →
    ∀ (a : Choices f b R) (a' : Choices f b A)
      (c d : CWStructure (DeckSpec.Space f b))
      (P : @Frame X _ _ Y _ f b R ω a c) (P' : @Frame X _ _ Y _ f b A ω a' d)
      {M C V : Chains (Pi1 Y b)} (m : Basis (X := X) (Y := Y) c P M)
      (m' : Basis (X := X) (Y := Y) d P' C) (E : Dual n M V),
      TableSimple (C := C) E w (value (X := X) (Y := Y) c m) (value (X := X) (Y := Y) d m')
end IndexGeometry.TOP08.CapFrameChangeSpec
