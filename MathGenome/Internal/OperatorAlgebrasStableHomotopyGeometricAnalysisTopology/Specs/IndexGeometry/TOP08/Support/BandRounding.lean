import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Bands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandTubes

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.BandRoundingSpec
open Geometry Surgery Set CategoryTheory BandSpec
open P202Specs.RelativeSingularChains
open JointTopology.DiskCopies JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open scoped Topology InnerProductSpace

variable {M : Space} {q r : ℕ}

inductive Adjust (previous : Set (Datum M q r)) (a b : M) (γ : Path a b) :
    Path a b → Prop where
  | start : Adjust previous a b γ γ
  | deform {δ η} : Adjust previous a b γ δ → δ.Homotopic η → Adjust previous a b γ η
  | prefixLoop {δ} : Adjust previous a b γ δ → ∀ W ∈ previous, ∀ (z : S q)
      (σ : Path a (core W z)) (α : Path z z),
      Adjust previous a b γ ((σ.trans ((α.map (show Continuous (core W) from
        W.embedding.continuous.comp (continuous_id.prodMk continuous_const))).trans σ.symm)).trans δ)

def Comparison (previous : Set (Datum M q r)) (C R T : Datum M q r) (x y : S q)
    (γ : Path (core C x) (core T y)) (ε : ℤˣ) : Prop :=
  ∃ η, Adjust previous _ _ γ η ∧
  ∃ (e : S q) (ρ : spherePair q ⟶ spherePair q),
    (∀ v : S q, (ρ.map v : S q).val =
      if ε = 1 then v.val else v.val - (2 * ⟪e.val, v.val⟫_ℝ) • e.val) ∧
  ∃ U V : Set (S q), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ x ∈ U ∧
  ∃ c d : spherePair q ⟶ spherePair q,
    pushH q c = 𝟙 _ ∧ pushH q d = 𝟙 _ ∧ c.map x = x ∧
    (∀ u ∈ V, c.map u = x) ∧ (∀ u ∈ U, ρ.map (d.map u) = y) ∧
  ∃ G J : C(unitInterval × S q,M),
    (∀ u, G (0,u) = core T (ρ.map (d.map u))) ∧
    (∀ u ∈ U, ∀ t, G (t,u) = η.symm t) ∧
    (∀ u ∈ U, J (0,u) = core C (c.map u)) ∧
    (∀ u ∈ V, J (0,u) = G (1,u)) ∧
    (∀ t, J (t,x) = core C x) ∧ (∀ u, J (1,u) = core R u)

def result : Prop :=
  ∀ {M : Space} {q r : ℕ}, ClosedSpace M → Nonempty (GEO12.Orientation M) →
    5 ≤ M.dim → 1 ≤ q → 1 ≤ r →
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      (T : I → Datum M q r) (A : J → Datum M q r) (F : K → Datum M q r),
    let family := Sum.elim T (Sum.elim A F)
    Pairwise (fun i j => Disjoint (range (family i).a) (range (family j).a)) →
    ∀ (n : ℕ) (i : Fin n → I) (j : Fin n → J) (x : J → S q) (y : I → S q)
      (γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k))))
      (ε : Fin n → ℤˣ),
    ∀ (c : BandArcSpec.Interval) (H : BandArcSpec.System c T A F i j x y γ),
    BandTubeSpec.System H ε →
    ∃ (B : Set (Fin n) → J → Datum M q r) (U : Fin n → Set (S q)),
      B ∅ = A ∧ (∀ k, IsOpen (U k) ∧ x (j k) ∉ closure (U k)) ∧
      (∀ k l, k ≠ l → j k = j l → Disjoint (closure (U k)) (closure (U l))) ∧
      (∀ s, let family' := Sum.elim T (Sum.elim (B s) F)
            Pairwise (fun a b => Disjoint (range (family' a).a) (range (family' b).a))) ∧
      (∀ s a, core (B s a) (x a) = core (A a) (x a)) ∧
      ∀ s k, k ∉ s →
      let C := B s (j k)
      let R := B (insert k s) (j k)
      let fixedSet := (⋃ a, range (F a).a) ∪ (⋃ a ≠ i k, range (T a).a) ∪
        (⋃ a ≠ j k, range (B s a).a)
      (∀ a, a ≠ j k → B (insert k s) a = B s a) ∧
      (∀ z : Foot q r, z.1 ∉ U k → R.a z = C.a z) ∧
      (s = ∅ → Route (A (j k)) R (T (i k)) (x (j k)) (y (i k)) (γ k) (U k)) ∧
      Across C R (T (i k)) fixedSet (U k) ∧
      ∃ h : core C (x (j k)) = core (A (j k)) (x (j k)),
        Comparison ((fun a => T (i a)) '' s) C R (T (i k)) (x (j k)) (y (i k)) ((γ k).cast h rfl) (ε k)

end IndexGeometry.TOP08.BandRoundingSpec
