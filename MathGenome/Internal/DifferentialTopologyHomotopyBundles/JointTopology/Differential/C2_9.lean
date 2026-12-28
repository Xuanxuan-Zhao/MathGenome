import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCup

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
namespace JointTopology.CupPairing
open CategoryTheory SmoothManifolds ModelData OrientationData BundleOperationsData AbstractTubularData
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.SingularChains
open P202Specs.RelativeSingularChains P202Specs.ThomClass P202Specs.CupProduct
open P202Specs.RelativeCupProduct DetData CountData
attribute [local instance] normalTopology
variable {R : Type} [CommRing R] {n r k : ℕ} {Y : Type} [TopologicalSpace Y]
  {U : JointTopology.Manifold n .euclidean Y} {s t : Set Y} {G : Fundamental R U}

lemma inclusion (S : Sheet G s r k) (T : Sheet G t k r) :
    ThomCount.number R (inc s).hom T.u S.F.z =
    Chains.ordinaryPairing_value R R (TopCat.of Y) k (bar T)
      ((homologyFunctor R R k).map (inc s) S.F.z) := by
  rw [ThomCount.number_eq_ordinary]
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural R R R
    ((ordinaryFunctor R R).map (inc s)) LinearMap.id k (bar T) S.F.z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h

lemma cap_pairing {X : TopCat.{0}} (A : CohomologyRing R X)
    (a : H R X r) (b : H R X k) (z : homology R R X (r+k : ℕ))
    (D : ∀ p : ℤ, P202Specs.CohomologyPairs.ordinaryCohomology R R X p ≃ₗ[R]
      homology R R X (((r+k : ℕ) : ℤ)-p))
    (hd : SubmanifoldDual.ByCap R X (r+k) z D) :
    Chains.ordinaryPairing_value R R X k b
      (DCupSpec.shiftH R _ (by omega : ((r+k : ℕ) : ℤ)-r=(k : ℤ)) (D r a)) =
    Chains.ordinaryPairing_value R R X (r+k : ℕ) (A.product r k a b) z := by
  obtain ⟨d⟩ := P202.CapProducts.pairProducts.{0,0} R
  obtain ⟨c,hc⟩ := ((DCup.mixed R).emptyIso X r).2 a
  subst a
  rw [SubmanifoldDual.cap_forget R d (DCupSpec.empty X) r (r+k) z D hd c]
  exact DCup.ordinary_pairing R d X A r k c b z

lemma shift_self (X : TopCat.{0}) (i : ℤ) (x : homology R R X i) :
    DCupSpec.shiftH R (ordinaryComplex R R X) (rfl : i = i) x = x := rfl

lemma cap_eval [IsDomain R] [IsPrincipalIdealRing R] (hu : IsClosedManifold U)
    (S : Sheet G s r k) (A : CohomologyRing R (TopCat.of Y)) (b : H R (TopCat.of Y) k) :
    Chains.ordinaryPairing_value R R (TopCat.of Y) k b
      ((homologyFunctor R R k).map (inc s) S.F.z) =
    Chains.ordinaryPairing_value R R (TopCat.of Y) (r+k : ℕ)
      (A.product r k (bar S) b)
      (DCupSpec.shiftH R _ (congrArg Nat.cast S.dim.symm) G.z) := by
  have e := S.dim
  subst n
  let : CompactSpace Y := hu.1
  let : CompactSpace s := S.closed.1
  obtain ⟨D,hd,hD⟩ := SubmanifoldDual.smooth R r k s Y S.M U Subtype.val S.emb
    S.N S.K S.tube S.F.o G.o S.w S.signs S.F.z G.z S.F.localValues G.localValues S.u S.thom
  rw [shift_self]
  have he := cap_pairing A (bar S) b G.z D hd
  erw [hD] at he
  exact he

lemma combine [IsDomain R] [IsPrincipalIdealRing R] (hu : IsClosedManifold U)
    (S : Sheet G s r k) (T : Sheet G t k r) (A : CohomologyRing R (TopCat.of Y))
    {d : R} (h : d = ThomCount.number R (inc s).hom T.u S.F.z) : formula S T A d :=
  let e := h.trans (inclusion S T)
  ⟨e,e.trans (cap_eval hu S A (bar T))⟩

lemma eval_eq {i j : ℕ} (u : H R (TopCat.of Y) i) (v : H R (TopCat.of Y) j)
    (h : GradedMonoid.mk i u = GradedMonoid.mk j v) (ei : i = n) (ej : j = n)
    (z : homology R R (TopCat.of Y) n) :
    Chains.ordinaryPairing_value R R (TopCat.of Y) i u
      (DCupSpec.shiftH R _ (congrArg Nat.cast ei.symm) z) =
    Chains.ordinaryPairing_value R R (TopCat.of Y) j v
      (DCupSpec.shiftH R _ (congrArg Nat.cast ej.symm) z) := by
  subst i j
  have huv : u = v := eq_of_heq (Sigma.mk.inj h).2
  rw [huv]

lemma reverse (S : Sheet G s r k) (T : Sheet G t k r)
    (A : CohomologyRing R (TopCat.of Y)) {d e : R}
    (h : formula S T A d) (j : formula T S A e) : e = (-1 : ℤ)^(r*k) • d := by
  have he := eval_eq _ _ (A.graded_commutative k r (bar T) (bar S)) T.dim S.dim G.z
  rw [map_zsmul, LinearMap.smul_apply, Nat.mul_comm k r] at he
  exact j.2.trans (he.trans (congrArg _ h.2.symm))

lemma signed (hu : IsClosedManifold U) {G : Fundamental ℤ U}
    (S : Sheet G s r k) (T : Sheet G t k r) (a : Signed S) (b : Signed T)
    (h : HasFiniteTransversePreimageValue S.M U T.M Subtype.val)
    (A : CohomologyRing ℤ (TopCat.of Y)) :
    formula S T A (signedCountValue S.M U T.M a.v b.ν Subtype.val h) := by
  let : T2Space Y := U.topologicalManifold.hausdorff
  have ht : IsCompact t := isCompact_iff_compactSpace.mpr T.closed.1
  apply combine hu S T A
  have H := (ThomCount.thomCount S.M U T.M S.closed h.1 ht.isClosed ht hu.2 T.closed.2
    T.emb T.N).2 a.v b.ν
  exact H.2 a.l a.charts S.F.o a.matchesLocal T.w b.matchesNormal T.u T.thom S.F.z
    S.F.localValues (inc s).hom S.emb.1 _ ⟨Subtype.val,h,fun p => p.2.val,
      continuous_subtype_val.comp continuous_snd,fun _ => rfl,fun _ => rfl,rfl⟩

lemma modTwo (hu : IsClosedManifold U) {G : Fundamental (ZMod 2) U}
    (S : Sheet G s r k) (T : Sheet G t k r)
    (h : HasFiniteTransversePreimageValue S.M U T.M Subtype.val)
    (A : CohomologyRing (ZMod 2) (TopCat.of Y)) :
    formula S T A (modTwoCountValue S.M U T.M Subtype.val h) := by
  let : T2Space Y := U.topologicalManifold.hausdorff
  have ht : IsCompact t := isCompact_iff_compactSpace.mpr T.closed.1
  apply combine hu S T A
  have H := (ThomCount.thomCount S.M U T.M S.closed h.1 ht.isClosed ht hu.2 T.closed.2
    T.emb T.N).1 S.F.o T.w
  exact H T.u T.thom S.F.z S.F.localValues (inc s).hom S.emb.1 _
    ⟨Subtype.val,h,fun p => p.2.val,continuous_subtype_val.comp continuous_snd,
      fun _ => rfl,fun _ => rfl,rfl⟩

theorem pairing : pairingType := by
  intro n r k Y _ U s t hu
  constructor
  · intro G S T a b h j A
    have f := signed hu S T a b h A
    exact ⟨f,reverse S T A f (signed hu T S b a j A)⟩
  · intro G S T h j A
    have f := modTwo hu S T h A
    refine ⟨f,?_,?_⟩
    · have e := reverse S T A f (modTwo hu T S j A)
      simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
        show (-1 : ZMod 2) = 1 by decide,one_pow,one_mul] using e
    · simp [modTwoCountValue]

end JointTopology.CupPairing
