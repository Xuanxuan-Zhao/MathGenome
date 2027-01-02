import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleSimple

noncomputable section
namespace IndexGeometry.TOP08.HandleSimple
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec SimpleMaps
open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open scoped MonoidAlgebra
variable {X Z : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace Z]
  {p : C(X,Z)} {b : Z} {A : Subcomplex X} {ω : ∀ n, DiskOrientation.{0} n}
  {l : Choices p b A} [CWStructure (DeckSpec.Space p b)] {t : ℕ}

/-- Stage zero is the entire relative subcomplex, including any marked side. -/
structure CellStages (A : Subcomplex X) (t : ℕ) where
  stage : ℕ → Subcomplex X
  start : stage 0 = A
  mono : ∀ {k m}, k ≤ m → (stage k).carrier ⊆ (stage m).carrier
  finish : (stage t).carrier = Set.univ

/-- Only the entries between cells born in the same step are specified. -/
structure CellPiece (S : CellStages A t) (L : Frame p b A ω l) (k : ℕ)
    (P : Piece (Pi1 Z b)) where
  negative : ∀ i, i < 0 → P.r i = 0
  j : ∀ n : ℕ, Fin (P.r n) → RelCell A n
  inj : ∀ n, Function.Injective (j n)
  fresh : ∀ n c, c ∈ Set.range (j n) ↔
    c.val ∈ (S.stage (k+1)).cells n ∧ c.val ∉ (S.stage k).cells n
  entry : ∀ (n : ℕ) i a, P.d n (Pi.single i 1) a =
    L.diff n (Finsupp.single (j (n+1) i) 1) (j n a)

def cellularBlocksSpec : Prop :=
  ∀ {X Z : Type} [TopologicalSpace X] [CWStructure X] [Finite (Σ n, Cell X n)]
    [TopologicalSpace Z] {p : C(X,Z)} {b : Z} {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{0} n} {l : Choices p b A} [CWStructure (DeckSpec.Space p b)]
    {t : ℕ} (S : CellStages A t) (L : Frame p b A ω l),
    (∀ k (h : ∀ n, A.cells n ⊆ (S.stage k).cells n),
      Nonempty (Frame p b (S.stage k) ω (fun n c => l n ⟨c.val,fun hc => c.property (h n hc)⟩))) →
    ∀ (P : ℕ → Piece (Pi1 Z b)) (a : ∀ k, k < t → CellPiece S L k (P k)),
    ∃ (C : Chains (Pi1 Z b)) (E : Enumeration L C) (F : Filtration C)
      (u : ∀ k, Columns C (P k).r),
      (∀ k (n : ℕ) x, x ∈ F.part k n ↔
        ∀ i, (E.index n i).val ∉ (S.stage k).cells n → x i = 0) ∧
      (∀ k (hk : k < t) (n : ℕ) x i, u k n x i =
        Finsupp.mapDomain ((a k hk).j n) (Finsupp.equivFunOnFinite.symm x) (E.index n i)) ∧
      (∀ k < t, Placed F k (u k)) ∧
      (∀ k < t, ∀ i x, C.d i (u k (i+1) x) - u k i ((P k).d i x) ∈ F.part k i) ∧
      ∀ i, C.r i = ∑ k ∈ Finset.range t, (P k).r i

end IndexGeometry.TOP08.HandleSimple
