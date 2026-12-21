import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.HomogeneousSpace
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanQuotient

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven.D01.CartanQuotient

open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie Specs.GeoEleven.D01.CartanData Specs.GeoEleven.D01.AdjointPolar
open Specs.GeoEleven.D01.CartanQuotient

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

section Descent

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (K : Subgroup G) [T2Space (G ⧸ K)] [SecondCountableTopology (G ⧸ K)]
  [ChartedSpace F (G ⧸ K)] [IsManifold 𝓘(ℝ, F) ∞ (G ⧸ K)]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)
local notation "q" => (QuotientGroup.mk : G → G ⧸ K)

private theorem polar_diffeomorph_coset
    {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ChartedSpace A K] [IsManifold 𝓘(ℝ, A) ∞ K]
    (hq : SmoothSubmersion I IF q) (s : P → G)
    (r : (P × K) ≃ₘ⟮𝓘(ℝ, P).prod 𝓘(ℝ, A), I⟯ G)
    (hr : ∀ x k, r (x, k) = s x * k.val) :
    ∃ e : P ≃ₘ⟮𝓘(ℝ, P), IF⟯ (G ⧸ K), ∀ x, e x = q (s x) := by
  let f (g : G) : P := (r.symm g).1
  have hf : ContMDiff I 𝓘(ℝ, P) ∞ f := contMDiff_fst.comp r.symm.contMDiff
  have hrq (x : P) (k : K) : q (r (x, k)) = q (s x) := by
    rw [hr]
    exact QuotientGroup.mk_mul_of_mem _ k.prop
  have hfr (x : P) (k : K) : f (r (x, k)) = x :=
    congrArg Prod.fst (r.symm_apply_apply (x, k))
  -- Right multiplication by K changes only the second polar coordinate.
  have hfiber (g h : G) (heq : q g = q h) : f g = f h := by
    let k : K := ⟨g⁻¹ * h, QuotientGroup.eq.mp heq⟩
    have hg : r (f g, (r.symm g).2) = g := r.apply_symm_apply g
    have hh : r (f g, (r.symm g).2 * k) = h := by
      rw [hr, Subgroup.coe_mul, ← mul_assoc, ← hr, hg]
      exact mul_inv_cancel_left _ _
    rw [← hh, hfr]
  obtain ⟨v, ⟨hv, hvq⟩, _⟩ := GeoEleven.cosetDescend (E := E) (F := F) K hq f hf hfiber
  have hvs (x : P) : v (q (s x)) = x := by
    rw [← hrq x 1]
    exact (congrFun hvq _).trans (hfr x 1)
  have hsv (z : G ⧸ K) : q (s (v z)) = z := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    rw [show v (q g) = f g from congrFun hvq g, ← hrq (f g) (r.symm g).2]
    exact congrArg q (r.apply_symm_apply g)
  have hs : ContMDiff 𝓘(ℝ, P) I ∞ s := by
    have h := r.contMDiff.comp (contMDiff_id.prodMk
      (contMDiff_const : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, A) ∞ (fun _ : P => (1 : K))))
    have heq : (fun x : P => r (x, (1 : K))) = s := by
      funext x
      rw [hr, Subgroup.coe_one, mul_one]
    exact heq ▸ h
  exact ⟨⟨⟨fun x => q (s x), v, hvs, hsv⟩, hq.1.comp hs, hv⟩, fun _ => rfl⟩

private theorem localDiffeomorph_coset
    {B H C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group H] [TopologicalSpace H] [ChartedSpace B H] [IsManifold 𝓘(ℝ, B) ∞ H]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (S : Subgroup H) (a : G →* H) (hK : K = S.comap a)
    [T2Space (H ⧸ S)] [SecondCountableTopology (H ⧸ S)]
    [ChartedSpace C (H ⧸ S)] [IsManifold 𝓘(ℝ, C) ∞ (H ⧸ S)]
    (ha : IsLocalDiffeomorph I 𝓘(ℝ, B) ∞ a) (haSurj : Surjective a)
    (hq : SmoothSubmersion I IF q)
    (hqbar : SmoothSubmersion 𝓘(ℝ, B) 𝓘(ℝ, C) (QuotientGroup.mk : H → H ⧸ S)) :
    ∃ D : (G ⧸ K) ≃ₘ⟮IF, 𝓘(ℝ, C)⟯ (H ⧸ S),
      (∀ g, D (q g) = QuotientGroup.mk (a g)) ∧
      ∀ (g : G) (z : G ⧸ K), D (g • z) = a g • D z := by
  let p : G → H ⧸ S := (QuotientGroup.mk : H → H ⧸ S) ∘ a
  have hfiber (x y : G) : q x = q y ↔ p x = p y := by
    change q x = q y ↔ QuotientGroup.mk (s := S) (a x) = QuotientGroup.mk (a y)
    rw [QuotientGroup.eq, QuotientGroup.eq, hK, Subgroup.mem_comap, map_mul, map_inv]
  have hpSurj : Surjective p := QuotientGroup.mk_surjective.comp haSurj
  -- Both projections from G have the same fibers and are surjective submersions.
  have hp : SmoothSubmersion I 𝓘(ℝ, C) p := by
    refine ⟨hqbar.1.comp ha.contMDiff, fun x => ?_⟩
    change Surjective (mfderiv I 𝓘(ℝ, C)
      ((QuotientGroup.mk : H → H ⧸ S) ∘ (a : G → H)) x)
    rw [mfderiv_comp x (hqbar.1.mdifferentiableAt (by simp))
      (ha.contMDiff.mdifferentiableAt (by simp))]
    exact (hqbar.2 (a x)).comp
      ((ha.mfderivToContinuousLinearEquiv (by simp) x).surjective)
  obtain ⟨f, ⟨hf, hfq⟩, _⟩ :=
    GeoEleven.cosetDescend (E := E) (F := F) K hq p hp.1 (fun x y => (hfiber x y).mp)
  obtain ⟨v, ⟨hv, hvp⟩, _⟩ :=
    GeoEleven.surjectiveSubmersion_descend hp hpSurj q hq.1 (fun x y => (hfiber x y).mpr)
  have hleft (z : G ⧸ K) : v (f z) = z := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact (congrArg v (congrFun hfq g)).trans (congrFun hvp g)
  have hright (z : H ⧸ S) : f (v z) = z := by
    obtain ⟨g, rfl⟩ := hpSurj z
    exact (congrArg f (congrFun hvp g)).trans (congrFun hfq g)
  have hmk (g : G) : f (q g) = QuotientGroup.mk (a g) := congrFun hfq g
  refine ⟨⟨⟨f, v, hleft, hright⟩, hf, hv⟩, hmk, ?_⟩
  intro g z
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective z
  change f (q (g * h)) = a g • f (q h)
  rw [hmk, hmk]
  change QuotientGroup.mk (s := S) (a (g * h)) = QuotientGroup.mk (a g * a h)
  rw [map_mul]

end Descent

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

universe u v

set_option maxHeartbeats 1200000 in
theorem cartanQuotient : cartanQuotientType.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ I L
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hZ
  let R := End L
  let H := identityComponentValue L
  let Kbar := (compactSubgroupValue d).comap H.subtype
  let P : Submodule ℝ E := pValue L d
  obtain ⟨B, b, mb, gb, _, j, hj, a, ha, hsurj, has, hal, _, _, _, _, hD⟩ :=
    (GeoEleven.D01.adjointCover (E := E) (G := G)) d.radical_eq_bot hZ
  let J := 𝓘(ℝ, B)
  letI : ChartedSpace B H := b
  letI : IsManifold J ∞ H := mb
  letI : LieGroup J ∞ H := gb
  let K := Kbar.comap a
  obtain ⟨a', ha', hcomp, _, _, _, T, _, cK, mK, _, _, _, _, r, hr⟩ :=
    (GeoEleven.D01.CartanPolar.cartanPolar (E := E) (G := G)) d hZ
  have haa : a' = a := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    let topL := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L topL _ L topL _ _ _
    intro x
    exact (ha' g x).trans (ha g x).symm
  subst a'
  let A : Submodule ℝ E := T.toSubmodule
  letI : ChartedSpace A K := cK
  letI : IsManifold 𝓘(ℝ, A) ∞ K := mK
  letI : T2Space Rˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology Rˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : T2Space H := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have hK : IsClosed (K : Set G) := hcomp.isClosed
  have hKbar : IsClosed (Kbar : Set H) :=
    (GeoEleven.D01.AdjointPolar.compactAndFixed d).1.isClosed.preimage continuous_subtype_val
  obtain ⟨t, sc, _, F, _, _, c, m, _, hq⟩ := GeoEleven.exists_homogeneousSpace (E := E) K hK
  obtain ⟨tbar, scbar, _, Fbar, _, _, cbar, mbar, _, hqbar⟩ :=
    GeoEleven.exists_homogeneousSpace (E := B) Kbar hKbar
  letI := t
  letI := sc
  letI := tbar
  letI := scbar
  letI := c
  letI := m
  letI := cbar
  letI := mbar
  obtain ⟨e, he⟩ := polar_diffeomorph_coset K hq
    (fun X : P => Specs.GeoEleven.Exponential.expValue (E := E) (G := G) X.val) r hr
  obtain ⟨D, hco, heq⟩ := localDiffeomorph_coset K Kbar a rfl hal hsurj hq hqbar
  refine ⟨a, ha, B, b, mb, gb, hal, hsurj, F, Fbar, c, cbar, m, mbar,
    t, sc, tbar, scbar, hq, hqbar, ⟨e, he⟩, D, hco, heq, ?_, ?_⟩
  · intro X y
    exact (hj _ y).symm.trans
      ((congrArg (fun D : LieDerivation ℝ L L => D y) (hD X)).trans
        (DFunLike.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℝ) X) y))
  · intro X
    let q : G → G ⧸ K := QuotientGroup.mk
    let qbar : H → H ⧸ Kbar := QuotientGroup.mk
    have hfun : (D : G ⧸ K → H ⧸ Kbar) ∘ q = qbar ∘ (a : G → H) := funext hco
    have h1 := mfderiv_comp_apply (f := q) (g := (D : G ⧸ K → H ⧸ Kbar)) (1 : G)
      (D.contMDiff.mdifferentiableAt (by simp)) (hq.1.mdifferentiableAt (by simp)) X
    have h2 := mfderiv_comp_apply_of_eq (f := (a : G → H)) (g := qbar) (1 : G)
      (hqbar.1.mdifferentiableAt (by simp)) (has.mdifferentiableAt (by simp)) a.map_one X
    have hchain := congrArg (fun f : G → H ⧸ Kbar =>
      (show Fbar from mfderiv I 𝓘(ℝ, Fbar) f 1 X)) hfun
    have haX := GeoEleven.groupHomDifferential_apply (E := E) (F := B) a X
    exact h1.symm.trans (hchain.trans (h2.trans (congrArg (fun v : TangentSpace J (1 : H) =>
      mfderiv J 𝓘(ℝ, Fbar) qbar 1 v) haX.symm)))

end GeoEleven.D01.CartanQuotient
