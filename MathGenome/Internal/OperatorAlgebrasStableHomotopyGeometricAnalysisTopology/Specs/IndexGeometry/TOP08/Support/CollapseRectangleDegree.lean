import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleMaps
noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
namespace RectangleSpec
open CellPages FibreStableCone JointGeometry.Spectra.Specs JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec

def degree : Prop :=
    ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
      (n : ℕ) (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
      (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (hp : Spherical p k) (hq : Spherical q l)
      (op : Orientation p k) (oq : Orientation q l),
      let D := bundle n z h p k hp op
      ∀ (C : Data D n), compatible C →
      ∀ (a : Collapse D n l) (w : PDSpec.cycles (X := X) ∅ n),
      (PDSpec.cls w = z ∨ PDSpec.cls w = -z) →
      PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w) → Normalized C l a (PDSpec.cls w) →
      ∀ (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n),
      letI : Finite (Σ j, Cell X j) := h.1
      let e : r.toNat + ((n:ℤ)-r).toNat = n := by omega
      ∀ (A : RectangleModel G r i) (ω : ∀ j, DiskOrientation.{u} j),
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ α : ℤˣ,
      ∀ (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)
        (f : Maps (LSource p l n i m) (M G i m u t)), incoming A u t f →
      ∀ π : Maps (M G i m u t) (S n k l i m),
      (∀ Z y, π.map (tag (G := G) (r := r) (i := i) (m := m) u t Z y) = y) →
      ∀ v : Maps (stage (sphere (n+k+l)) ((-i).toNat+m)) (LSource p l n i m),
      G.model.lift.b = cls (D := sphere (n+k+l)) (E := FilteredPairing.R (liftSource p l n))
        ((-i).toNat+m) v →
      ∀ c : PDSpec.cycles (X := sk X n) ∅ n, EvaluationSpec.supported G z h hp op C c →
      let b := n+k+l+(-i).toNat
      let g : Maps (S n k l i m) (S n k l i m) :=
        renameMap (liftSphere (n+k+l) (-i).toNat m) rfl (comp π (comp f v))
      ∀ y : ThomFamily.R (pointed (S n k l i m)) ((b:ℤ)+m),
        (push (underlying g) ((b:ℤ)+m)).hom y =
          (α:ℤ) • productDegrees ω e G.model.d₁ G.model.d₂ c u t • y

end RectangleSpec
end IndexGeometry.TOP08.CollapseCap
