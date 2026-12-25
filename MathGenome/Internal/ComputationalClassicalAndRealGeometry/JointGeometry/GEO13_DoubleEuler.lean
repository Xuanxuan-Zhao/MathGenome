import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_DoubleEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FiniteHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.MayerVietoris
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace JointGeometry.DoubleEuler

open CategoryTheory CategoryTheory.Limits Set Topology
open JointGeometry.Homology (H homologyFunctor ordinaryEuler eulerNumber_eq_sum)
open JointGeometry.RetractFinite.Specs (FieldFinite)
open JointGeometry.Collars
open Specs.JointGeometry.GEO13_DoubleEuler
open Specs.Geo06.CollarDouble
open P202Specs.MayerVietoris (CoverPair theoryFunctor homologyMiddle)
open scoped BigOperators

noncomputable section

universe u

private abbrev K := ZMod 2

private abbrev betti (X : TopCat.{u}) (n : ℕ) : ℤ :=
  Module.finrank K (H K X (n : ℤ))

private abbrev imageRank {A B : ModuleCat.{u} K} (f : A ⟶ B) : ℤ :=
  Module.finrank K (LinearMap.range f.hom)

private theorem rank_of_exact {A B C : ModuleCat.{u} K} {f : A ⟶ B} {g : B ⟶ C}
    [FiniteDimensional K B] (h : LinearMap.range f.hom = LinearMap.ker g.hom) :
    (Module.finrank K B : ℤ) = imageRank f + imageRank g := by
  have hr := g.hom.finrank_range_add_finrank_ker
  rw [← h, add_comm] at hr
  exact_mod_cast hr.symm

private theorem alternating_sum_adjacent (r : ℕ → ℤ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (-1 : ℤ)^n * (r n + r (n+1))) =
      r 0 - (-1 : ℤ)^N * r N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private def deformationHomologyIso {D : Type u} [TopologicalSpace D]
    {A U : Set D} (h : StrongDeformationRetract A U) (n : ℤ) :
    H K (TopCat.of A) n ≅ H K (TopCat.of U) n := by
  let J := h.deformation.choose
  obtain ⟨hJ, h0, h1, hfix⟩ := h.deformation.choose_spec
  let i : TopCat.of A ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun x => ⟨x.val, h.subset x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : TopCat.of U ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun x => ⟨(J (1, x)).val, h1 x⟩,
      (continuous_subtype_val.comp (hJ.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hir : i ≫ r = 𝟙 (TopCat.of A) := by
    ext x
    change (J (1, i x)).val = x.val
    exact congrArg Subtype.val (hfix 1 (i x) x.property)
  let Hri : TopCat.Homotopy (𝟙 (TopCat.of U)) (r ≫ i) :=
    { toFun := J
      continuous_toFun := hJ
      map_zero_left := h0
      map_one_left := fun x => Subtype.ext rfl }
  letI : IsIso ((homologyFunctor K n).map i) :=
    (P202.PrismHomotopy.equivalence K K i r
      (hir ▸ TopCat.Homotopy.refl (𝟙 (TopCat.of A))) Hri.symm n).1
  exact asIso ((homologyFunctor K n).map i)

private theorem transportFinite {X Y : TopCat.{u}} (h : FieldFinite K X)
    (e : ∀ n : ℤ, H K X n ≅ H K Y n) : FieldFinite K Y := by
  obtain ⟨hf, N, hz⟩ := h
  refine ⟨fun n => ?_, N, fun n hn => (hz n hn).of_iso (e n).symm⟩
  let := hf n
  exact Module.Finite.equiv (e n).toLinearEquiv

private theorem transportEuler {X Y : TopCat.{u}} (hX : FieldFinite K X)
    (hY : FieldFinite K Y) (e : ∀ n : ℤ, H K X n ≅ H K Y n) :
    ordinaryEuler K X hX = ordinaryEuler K Y hY := by
  change (∑ᶠ n : ℕ, (-1 : ℤ)^n * betti X n) = ∑ᶠ n : ℕ, (-1 : ℤ)^n * betti Y n
  congr 1
  funext n
  dsimp only [betti]
  rw [(e n).toLinearEquiv.finrank_eq]


/-- Ordinary homology additivity for a two-member open cover of finite type. -/
private theorem coverEuler (X : TopCat.{u}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (fX : FieldFinite K X) (fU : FieldFinite K (TopCat.of U))
    (fV : FieldFinite K (TopCat.of V)) (fI : FieldFinite K (TopCat.of (↑(U ∩ V) : Type u))) :
    ordinaryEuler K X fX =
      ordinaryEuler K (TopCat.of U) fU + ordinaryEuler K (TopCat.of V) fV -
        ordinaryEuler K (TopCat.of (↑(U ∩ V) : Type u)) fI := by
  let C : CoverPair.{u,0} := CoverPair.ofSets ⟨X, ∅⟩ U V hU hV hUV
  let F := theoryFunctor.{0,u} K .ordinary
  obtain ⟨⟨δ, hex, _, _⟩, _, _, hzero⟩ :=
    P202.MayerVietoris.mayerVietoris.{0,u,0} K .ordinary
  let first (n : ℤ) := P202Specs.MayerVietoris.first F C n
  let sum (n : ℤ) := P202Specs.MayerVietoris.sum F C n
  -- The rank of the connecting map out of degree n. At degree zero the
  -- ordinary sequence ends in a surjection onto the ambient homology.
  let connectingRank : ℕ → ℤ
    | 0 => 0
    | n + 1 => imageRank (δ C (n : ℤ))
  have hRanks (n : ℕ) :
      betti (TopCat.of (↑(U ∩ V) : Type u)) n - betti (TopCat.of U) n -
        betti (TopCat.of V) n + betti X n =
      connectingRank n + connectingRank (n+1) := by
    let e := ModuleCat.biprodIsoProd (H K (TopCat.of U) n) (H K (TopCat.of V) n)
    let := fU.1 n
    let := fV.1 n
    let : FiniteDimensional K (homologyMiddle F C n) :=
      Module.Finite.equiv e.toLinearEquiv.symm
    let : FiniteDimensional K ((F.obj C.pair).homology n) := fX.1 n
    let : FiniteDimensional K ((F.obj C.intersectionPair).homology n) := fI.1 n
    have hMiddle :
        (Module.finrank K (homologyMiddle F C n) : ℤ) =
          betti (TopCat.of U) n + betti (TopCat.of V) n := by
      exact_mod_cast e.toLinearEquiv.finrank_eq.trans Module.finrank_prod
    have hB := rank_of_exact (f := first n) (g := sum n)
      ((hex.2 C n).exact 0 (by decide)).moduleCat_range_eq_ker
    have hA : betti (TopCat.of (↑(U ∩ V) : Type u)) n =
        connectingRank (n+1) + imageRank (first n) :=
      rank_of_exact (f := δ C n) (g := first n)
        ((hex.1 C n).exact 2 (by decide)).moduleCat_range_eq_ker
    have hD : betti X n = imageRank (sum n) + connectingRank n := by
      cases n with
      | zero =>
        let : Epi (sum 0) := hzero (Or.inl rfl) C
        have hs : LinearMap.range (sum 0).hom = ⊤ :=
          LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective (sum 0)).mp inferInstance)
        change (Module.finrank K ((F.obj C.pair).homology 0) : ℤ) =
          imageRank (sum 0) + 0
        dsimp only [imageRank]
        rw [hs, finrank_top, add_zero]
      | succ n =>
        let : FiniteDimensional K ((F.obj C.pair).homology ((n : ℤ)+1)) := by
          rw [← Nat.cast_succ]
          exact fX.1 _
        have h : (Module.finrank K ((F.obj C.pair).homology ((n : ℤ)+1)) : ℤ) =
            imageRank (sum ((n : ℤ)+1)) + imageRank (δ C n) := rank_of_exact (f := sum ((n : ℤ)+1)) (g := δ C n)
          ((hex.1 C n).exact 1 (by decide)).moduleCat_range_eq_ker
        change (Module.finrank K ((F.obj C.pair).homology ((n+1 : ℕ) : ℤ)) : ℤ) =
          imageRank (sum ((n+1 : ℕ) : ℤ)) + imageRank (δ C n)
        rwa [Nat.cast_succ]
    linarith
  obtain ⟨NX, hNX⟩ := fX.2
  obtain ⟨NU, hNU⟩ := fU.2
  obtain ⟨NV, hNV⟩ := fV.2
  obtain ⟨NI, hNI⟩ := fI.2
  let N := max (max NX NU) (max NV NI)
  have hX (n : ℕ) (hn : N ≤ n) := hNX n (by dsimp [N] at hn; omega)
  have hU' (n : ℕ) (hn : N ≤ n) := hNU n (by dsimp [N] at hn; omega)
  have hV' (n : ℕ) (hn : N ≤ n) := hNV n (by dsimp [N] at hn; omega)
  have hI (n : ℕ) (hn : N ≤ n) := hNI n (by dsimp [N] at hn; omega)
  -- The last connecting map has zero source at the common cutoff.
  have hEnd : connectingRank N = 0 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h, connectingRank]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      have hz : IsZero ((F.obj C.pair).homology ((m : ℤ)+1)) := by
        rw [← Nat.cast_succ]
        exact hX (m+1) hm.le
      have hz' : δ C m = 0 := hz.eq_of_src _ _
      have hr : LinearMap.range (δ C m).hom = ⊥ := by
        rw [hz', ModuleCat.hom_zero, LinearMap.range_zero]
      rw [hm]
      change (Module.finrank K (LinearMap.range (δ C m).hom) : ℤ) = 0
      rw [hr, finrank_bot, Nat.cast_zero]
  have hCancel : (∑ n ∈ Finset.range N, (-1 : ℤ)^n *
      (betti (TopCat.of (↑(U ∩ V) : Type u)) n - betti (TopCat.of U) n -
        betti (TopCat.of V) n + betti X n)) = 0 := by
    simp_rw [hRanks]
    rw [alternating_sum_adjacent, hEnd]
    simp [connectingRank]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hCancel
  have eulerSum (Y : TopCat.{u}) (fY : FieldFinite K Y)
      (hY : ∀ n : ℕ, N ≤ n → IsZero (H K Y (n : ℤ))) :
      ordinaryEuler K Y fY = ∑ n ∈ Finset.range N, (-1 : ℤ)^n * betti Y n :=
    eulerNumber_eq_sum K _ fY N hY
  rw [eulerSum X fX hX, eulerSum _ fU hU', eulerSum _ fV hV', eulerSum _ fI hI]
  linarith

/-- GEO13-D02-05, the Euler characteristic identity for the smooth double. -/
theorem doubleEuler : doubleEulerType.{u} := by
  intro n a M _ _ S
  obtain ⟨B, _, _⟩ := JointGeometry.Smooth.inducedBoundaryExists S
  obtain ⟨c, j, D, hClosed, _, hCopy, _, _, _⟩ := smoothDoubleExists S
  obtain ⟨hOpen, hCover, _, hHalf, hSeam⟩ := collarOpenCover j
  obtain ⟨eSeam, _⟩ := (signedCollarSeam j).2
  let : CompactSpace (JointGeometry.Smooth.boundary S) := JointGeometry.Smooth.boundaryCompact S
  let : CompactSpace (Double S) := hClosed.1
  let fW := JointGeometry.FiniteHomology.manifoldFiniteHomology K S
  let fB := JointGeometry.FiniteHomology.manifoldFiniteHomology K B
  let fD := JointGeometry.FiniteHomology.manifoldFiniteHomology K D
  let eHalf (s : Bool) (k : ℤ) :
      H K (TopCat.of M) k ≅ H K (TopCat.of (enlargedHalf c s)) k :=
    (homologyFunctor K k).mapIso (TopCat.isoOfHomeo (hCopy s).isEmbedding.toHomeomorph) ≪≫
      deformationHomologyIso (hHalf s) k
  let eOverlap (k : ℤ) :
      H K (TopCat.of (JointGeometry.Smooth.boundary S)) k ≅
        H K (TopCat.of (↑(enlargedHalf c true ∩ enlargedHalf c false) : Type u)) k :=
    (homologyFunctor K k).mapIso (TopCat.isoOfHomeo eSeam) ≪≫
      deformationHomologyIso hSeam k
  let fU := transportFinite fW (eHalf true)
  let fV := transportFinite fW (eHalf false)
  let fI := transportFinite fB eOverlap
  refine ⟨fW, fD, fB, ?_⟩
  have he := coverEuler (TopCat.of (Double S)) _ _ (hOpen true) (hOpen false) hCover
    fD fU fV fI
  rw [← transportEuler fW fU (eHalf true), ← transportEuler fW fV (eHalf false),
    ← transportEuler fB fI eOverlap] at he
  linarith

end

end JointGeometry.DoubleEuler
