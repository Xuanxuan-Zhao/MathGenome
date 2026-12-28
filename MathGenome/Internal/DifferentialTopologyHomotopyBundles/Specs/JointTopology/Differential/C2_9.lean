import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_8

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JointTopology.CupPairing
open CategoryTheory SmoothManifolds ModelData OrientationData BundleOperationsData AbstractTubularData
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.SingularChains
open P202Specs.RelativeSingularChains P202Specs.ThomClass P202Specs.CupProduct
open P202Specs.RelativeCupProduct DetData CountData
attribute [local instance] normalTopology
variable {R : Type} [CommRing R] {n r k : ℕ} {Y : Type} [TopologicalSpace Y]
  {U : JointTopology.Manifold n .euclidean Y} {s t : Set Y}

structure Fundamental (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {m : ℕ} (M : JointTopology.Manifold m .euclidean X) where
  o : P202Specs.LocalOrientation.Orientation R (forgetSmooth M)
  z : homology R R (TopCat.of X) m
  localValues : HasLocalValues R o.val Set.univ (absoluteToSupported R X m z)

/-- Normal-first order in signed charts, transported along the dimension equation. -/
def induced (e : r+k = n) (G : Fundamental R U)
    {M : JointTopology.Manifold k .euclidean s} (F : Fundamental R M)
    (N : NormalBundle M U Subtype.val) (K : TubularNeighborhood N)
    (w : P202Specs.ThomClass.Orientation R N r) : Prop := by
  subst n
  exact ThomCap.normalSigns R N K F.o.val G.o.val w

structure Sheet (G : Fundamental R U) (s : Set Y) (r k : ℕ) where
  dim : r+k = n
  M : JointTopology.Manifold k .euclidean s
  closed : IsClosedManifold M
  emb : IsSmoothEmbedding M U Subtype.val
  F : Fundamental R M
  N : NormalBundle M U Subtype.val
  K : TubularNeighborhood N
  tube : NormalCompatible N K
  w : P202Specs.ThomClass.Orientation R N r
  signs : induced dim G F N K w
  u : HR R (ambientPair (@Subtype.val Y s)) r
  thom : ThomSpec.embedded R N w u

/-- The tangent and quotient rays representing the same signed generators
as the fundamental and normal classes, including exterior degree zero. -/
structure Signed {G : Fundamental ℤ U} (S : Sheet G s r k) where
  v : SmoothOrientation S.M
  l : SignedCharts S.M
  charts : RepresentsSignedCharts v.val l
  matchesLocal : OrientationSpec.Matches ℤ l S.F.o.val
  ν : Coorientation S.M U Subtype.val S.N.differential
  matchesNormal : ThomCount.Compatible S.N ν S.w

variable {G : Fundamental R U}
def inc (s : Set Y) : TopCat.of s ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def bar (S : Sheet G s r k) : H R (TopCat.of Y) r :=
  forget R (ambientPair (@Subtype.val Y s)) r S.u

def formula (S : Sheet G s r k) (T : Sheet G t k r)
    (A : CohomologyRing R (TopCat.of Y)) (d : R) : Prop :=
  d = Chains.ordinaryPairing_value R R (TopCat.of Y) k (bar T)
    ((homologyFunctor R R k).map (inc s) S.F.z) ∧
  d = Chains.ordinaryPairing_value R R (TopCat.of Y) (r+k : ℕ)
    (A.product r k (bar S) (bar T))
    (DCupSpec.shiftH R _ (congrArg Nat.cast S.dim.symm) G.z)

def pairingType : Prop :=
  ∀ {n r k : ℕ} {Y : Type} [TopologicalSpace Y]
    {U : JointTopology.Manifold n .euclidean Y} {s t : Set Y}, IsClosedManifold U →
  (∀ {G : Fundamental ℤ U} (S : Sheet G s r k) (T : Sheet G t k r)
    (a : Signed S) (b : Signed T)
    (h : HasFiniteTransversePreimageValue S.M U T.M Subtype.val)
    (j : HasFiniteTransversePreimageValue T.M U S.M Subtype.val)
    (A : CohomologyRing ℤ (TopCat.of Y)),
    let d := signedCountValue S.M U T.M a.v b.ν Subtype.val h
    formula S T A d ∧ signedCountValue T.M U S.M b.v a.ν Subtype.val j =
      (-1 : ℤ)^(r*k) * d) ∧
  (∀ {G : Fundamental (ZMod 2) U} (S : Sheet G s r k) (T : Sheet G t k r)
    (h : HasFiniteTransversePreimageValue S.M U T.M Subtype.val)
    (j : HasFiniteTransversePreimageValue T.M U S.M Subtype.val)
    (A : CohomologyRing (ZMod 2) (TopCat.of Y)),
    let d := modTwoCountValue S.M U T.M Subtype.val h
    formula S T A d ∧ modTwoCountValue T.M U S.M Subtype.val j = d ∧
      d = ∑ _x ∈ h.2.2.2.2.toFinset, (1 : ZMod 2))

end JointTopology.CupPairing
