import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_11

noncomputable section
open JointTopology Characteristic ProjectiveFormula P202Specs.CupProduct
namespace IndexGeometry.TOP05.ChernSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

abbrev ZRing := NaturalCohomologyRing.{0,0} ℤ
abbrev QRing := NaturalCohomologyRing.{0,0} ℚ
variable {X : Type} [TopologicalSpace X]

abbrev allC (μ : ZRing) (V : VBundle ℂ X) :=
  total μ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) V

abbrev root (μ : ZRing) (V : VBundle ℂ X) :=
  DirectSum.of (H ℤ (TopCat.of X)) (2*1) (chern μ V 1)

def integral : Prop :=
  Nonempty ZRing ∧ Nonempty QRing ∧ Characteristic.complexType.{0} ∧
  complexLineType ∧ splitComplexType.{0} ∧ whitneyComplexType.{0} ∧
  comparisonConjugateType.{0} ∧ comparisonComplexType.{0} ∧
  complexificationExistsType.{0} ∧ pontryaginNaturalType.{0} ∧
  pontryaginZeroType.{0} ∧ pontryaginTopType.{0} ∧
  ∀ (μ : ZRing) {B : Type} [TopologicalSpace B] (V W : VBundle ℂ B),
    V.rank = W.rank → V.Iso W → ∀ i, chern μ V i = chern μ W i

/-- Apply also on each clopen rank stratum for locally varying ranks. -/
def common : Prop :=
  ∀ (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] (V W : VBundle ℂ B),
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y,B)),
      FlagSplitting.Injects R p ∧
      (∃ L, Nonempty (LineSplitting (V.pullback p) L)) ∧
      (∃ M, Nonempty (LineSplitting (W.pullback p) M))

def tensor : Prop :=
  ∀ (μ : ZRing) {B : Type} [TopologicalSpace B] (V W : VBundle ℂ B)
    (L : Fin V.rank → VBundle ℂ B) (M : Fin W.rank → VBundle ℂ B),
    LineSplitting V L → LineSplitting W M →
    letI := (μ.ring (TopCat.of B)).gradedRing
    ∃ e : Fin (V.tensor W).rank ≃ Fin V.rank × Fin W.rank,
      Nonempty (LineSplitting (V.tensor W) (fun k => (L (e k).1).tensor (M (e k).2))) ∧
      allC μ (V.tensor W) = ((List.finRange (V.tensor W).rank).map fun k =>
        1 + (root μ (L (e k).1) + root μ (M (e k).2))).prod

abbrev pClass (μ : ZRing) {V : VBundle ℝ X} (A : Complexification V) (i : ℕ) :=
  DirectSum.of (H ℤ (TopCat.of X)) (4*i) (pontryaginValue μ A i)

def rational : Prop :=
  ∀ (μ : ZRing) (ν : QRing) (B : Type) [TopologicalSpace B],
    let Y := TopCat.of B
    letI := (μ.ring Y).gradedRing
    letI := (ν.ring Y).gradedRing
    ∃ ρ : HStar ℤ Y →+* HStar ℚ Y,
      (∀ n (a : H ℤ Y n), ∃ b : H ℚ Y n,
        ρ (DirectSum.of _ n a) = DirectSum.of _ n b ∧
        ∀ f, Rep a f → Rep b (fun s => (f s : ℚ))) ∧
      (∀ V W : VBundle ℂ B, ρ (allC μ (V.sum W)) = ρ (allC μ V) * ρ (allC μ W)) ∧
      (∀ (V : VBundle ℂ B) L, LineSplitting V L →
        ρ (allC μ V) = ((List.finRange V.rank).map fun j => 1 + ρ (root μ (L j))).prod) ∧
      (∀ {V W : VBundle ℝ B} (A : Complexification V) (D : Complexification W)
        (S : Complexification (V.sum W)) (k : ℕ),
        ρ (pClass μ S k) = ∑ i : Fin (k+1), ρ (pClass μ A i.val) * ρ (pClass μ D (k-i.val))) ∧
      ∀ {V : VBundle ℝ B} (A : Complexification V) L, LineSplitting A.W L →
        ∀ k, ρ (pClass μ A k) = (-1 : ℤ)^k • DirectSum.of (H ℚ Y) (4*k)
          (((List.finRange A.W.rank).map fun j => 1 + ρ (root μ (L j))).prod (4*k))

def inclusion (r : C(X,ℕ)) (i : ℕ) : C(Level r i,X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction to clopen pieces detects equality and allows arbitrary gluing,
including the case of infinitely many distinct ranks. -/
def strata : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (r : C(B,ℕ)) (R : Type) [CommRing R] (d : ℕ),
    Function.Bijective (fun u : H R (TopCat.of B) d =>
      fun i => hPullback R (TopCat.ofHom (inclusion r i)) d u)

def Reads (μ : ZRing) (V : PlaneBundle ℂ X) (j : ℕ) (c : H ℤ (TopCat.of X) (2*j)) : Prop :=
  ∀ i, hPullback ℤ (TopCat.ofHom (inclusion V.rank i)) _ c = chern μ (V.part i) j

def varying : Prop :=
  ∀ (μ : ZRing) {B : Type} [TopologicalSpace B] (V : PlaneBundle ℂ B) (j : ℕ),
    ∃! c, Reads μ V j c ∧ ∀ {Y : Type} [TopologicalSpace Y] (f : C(Y,B)),
      Reads μ (V.pullback f) j (hPullback ℤ (TopCat.ofHom f) _ c)

open PlaneBundle
section Assembly
variable {I K : Type} [TopologicalSpace I] [DiscreteTopology I] [RCLike K]
  (f : C(X,I)) (D : ∀ i, VBundle K (Level f i)) (i : I)

def pieceMap : C(Level f i, Level (Assembly.assemble f D).rank (D i).rank) :=
  ⟨fun x => ⟨x.val, congrArg (fun t => (D t).rank) x.property⟩, continuous_subtype_val.subtype_mk _⟩

def pieceInclusion : C(Level f i,X) := ⟨Subtype.val, continuous_subtype_val⟩

def assemblyIso : Prop :=
  ∀ {B K J : Type} [TopologicalSpace B] [RCLike K] [TopologicalSpace J] [DiscreteTopology J]
    (g : C(B,J)) (A : ∀ j, VBundle K (Level g j)) (j : J),
    Nonempty ((A j).Iso (((Assembly.assemble g A).part (A j).rank).pullback (pieceMap g A j)))
end Assembly

def OnPiece (μ : ZRing) (V : PlaneBundle ℂ X) {Y : Type} [TopologicalSpace Y]
    (p : C(Y,X)) (A : VBundle ℂ Y) : Prop :=
  ∀ j c, Reads μ V j c → hPullback ℤ (TopCat.ofHom p) _ c = chern μ A j

/-- Joint restrictions identify all four lists of classes, even if distinct pairs
give the same output rank. The fixed-rank laws then apply on this common base. -/
def jointClasses : Prop :=
  ∀ (μ : ZRing) {B : Type} [TopologicalSpace B] (V W : PlaneBundle ℂ B) (i : ℕ × ℕ),
    let p := pieceInclusion (V.rank.prodMk W.rank) i
    let A := jointLeft V W i
    let D := jointRight V W i
    OnPiece μ V p A ∧ OnPiece μ W p D ∧
    OnPiece μ (V.sum W) p (A.sum D) ∧ OnPiece μ (V.tensor W) p (A.tensor D)
end IndexGeometry.TOP05.ChernSpec
