import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiChains
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SimplicialComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.EulerPoincare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import Mathlib.LinearAlgebra.Contraction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.TopologicalKunneth
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ExcisionMayerVietoris
import MathGenome.Internal.AlgebraCore.P103.Ch11.VanishingAndFlatness

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
open P202Specs P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs P202Specs.AlexanderWhitney P202Specs.RelativeCupProduct
namespace GeoVolumeTwo.Betti
universe w

theorem exactPairsThm : exactPairs.{w} :=
  ⟨P202.RelativeSingularChains.ordinary_les ℚ ℚ, P202.CohomologyPairs.long_exact ℚ ℚ⟩

theorem excisionThm : excision.{w} := fun D =>
  ⟨P202.CohomologyExcisionMV.excision_chain_quasiIso ℚ D,
   P202.CohomologyExcisionMV.excision ℚ ℚ D⟩

theorem chainLawsThm : chainLaws.{w} :=
  ⟨P202.CupProduct.cochainLaws ℚ, P202.CapProducts.formula, P202.CapProducts.pairing,
   P202.CapProducts.ordinaryBoundary, P202.CapProducts.ordinaryNaturality,
   P202.CapProducts.zeroAbove, P202.CapProducts.pairProducts ℚ,
   P202.CupProduct.cohomologyRing ℚ, P202.RelativeCupProduct.product ℚ⟩

theorem fieldKunnethThm : fieldKunneth.{w} := by
  obtain ⟨P,T,⟨s⟩,_⟩ := P202.TopologicalKunneth.kunneth.{0,w} ℚ
  refine ⟨P,T,s,fun X Y n => ⟨s.injective_α X Y n, ?_⟩⟩
  have (i : TopologicalKunneth.TailDiagonal n) :
      Subsingleton (TopologicalKunneth.TorSummand ℚ P X Y i.val) :=
    P103.Ch11.VanishingAndFlatness.tor_left_flat ℚ _ (TopologicalKunneth.H ℚ Y i.val.2)
      (P103.Ch02.FlatnessTests.projective_flat ℚ _ inferInstance)
      (P X i.val.1).val (P X i.val.1).property 0
  have : Subsingleton (TopologicalKunneth.TorSum ℚ P T X Y n) := by
    unfold TopologicalKunneth.TorSum
    infer_instance
  exact fun x => (s.exact X Y n x).mp (Subsingleton.elim _ _)

open P202.RelativeCupProduct

theorem openComparisonThm : openComparison.{w} := by
  intro D h
  let := sumToUnion_quasiIso ℚ D h
  exact ⟨this, unionComparison_quasiIso_of_chain ℚ D⟩

/-- The inverse comparison is available for any excisive triad. -/
def transportedCup (D : TwoSubspaces.{w}) (h : Excisive D) (p q : ℕ) :
    HC D.leftPair p →ₗ[ℚ] HC D.rightPair q →ₗ[ℚ] HC D.unionPair (p+q) := by
  have := h.2
  exact (LinearMap.llcomp ℚ _ _ _
    (inv (homologyMap (unionComparison ℚ D) ((p+q : ℕ) : ℤ))).hom).comp (sumHCup ℚ D p q)

lemma transportedCup_image (D : TwoSubspaces.{w}) (h : Excisive D) (p q : ℕ)
    (a : HC D.leftPair p) (b : HC D.rightPair q) :
    homologyMap (unionComparison ℚ D) ((p+q : ℕ) : ℤ) (transportedCup D h p q a b) =
    sumHCup ℚ D p q a b := by
  have := h.2
  exact IsIso.inv_hom_id_apply (homologyMap (unionComparison ℚ D) ((p+q : ℕ) : ℤ)) _

theorem relativeProductsThm : relativeProducts.{w} := by
  refine ⟨⟨transportedCup, ?_, ?_⟩⟩
  · intro D h p q a b
    exact ⟨relativeCycleCup ℚ D p q a b, relativeCycleCup_value ℚ D p q a b,
      (transportedCup_image D h p q _ _).trans (sumHCup_rep ℚ D p q a b)⟩
  intro D E h k f p q a b
  have := h.2
  let n : ℤ := ((p+q : ℕ) : ℤ)
  apply (ModuleCat.mono_iff_injective (homologyMap (unionComparison ℚ D) n)).mp inferInstance
  have sq := congrArg (fun g => homologyMap g n) (unionComparison_natural ℚ f)
  rw [homologyMap_comp, homologyMap_comp] at sq
  change homologyMap (unionComparison ℚ D) n
    (homologyMap ((relativeCochainFunctor ℚ ℚ).map f.unionMap.op) n _) = _
  rw [← ModuleCat.comp_apply, sq, ModuleCat.comp_apply]
  exact (congrArg (fun z => homologyMap (sumCochainMap ℚ f) n z)
    (transportedCup_image E k p q a b)).trans
      ((sumHCup_natural ℚ f p q a b).trans (transportedCup_image D h p q _ _).symm)

open P202.CapProducts P202Specs.CupProduct
open P202Specs.CapProducts (castOrdinary)

lemma iteratedCapAt (X : TopCat.{w}) (p q k : ℕ)
    (a : Cochain ℚ X p) (b : Cochain ℚ X q) (c : Chains ℚ X (p+(q+k))) :
    capAt ℚ X (p+q) _ k (Nat.add_assoc p q k) (cup ℚ X p q a b) c =
      capAt ℚ X q _ k rfl b (capAt ℚ X p _ (q+k) rfl a c) := by
  apply chains_ext ℚ
  intro d
  rw [cap_pairing, P202.CupProduct.cup_associative, cap_pairing]
  exact (cap_pairing ℚ X p _ (q+k) rfl a (cup ℚ X q k b d) c).symm

lemma iteratedCap (X : TopCat.{w}) (p q : ℕ) (n : ℤ)
    (a : Cochain ℚ X p) (b : Cochain ℚ X q) (c : (ordinaryComplex ℚ ℚ X).X n) :
    castOrdinary ℚ (show n-((p+q : ℕ) : ℤ) = n-p-q by omega)
      (cap ℚ X (p+q) n (cup ℚ X p q a b) c) =
    cap ℚ X q (n-p) b (cap ℚ X p n a c) := by
  by_cases hn : n-p-q < 0
  · have := ModuleCat.subsingleton_of_isZero
      (P202.SingularChains.ordinary_negative_chains ℚ ℚ X (n-p-q) hn)
    exact Subsingleton.elim _ _
  let k := (n-p-q).toNat
  have hk : n-p-q = (k : ℤ) := by omega
  have h : n = ((p+(q+k) : ℕ) : ℤ) := by omega
  apply castOrdinary_injective ℚ hk
  rw [castOrdinary_comp, cap_degree_formula ℚ X (p+q) n (p+(q+k)) k h,
    cap_degree_formula ℚ X q (n-p) (q+k) k (by omega),
    cap_degree_formula ℚ X p n (p+(q+k)) (q+k) h, Iso.inv_hom_id_apply, iteratedCapAt]

private lemma class_heq (P : Pair.{w}) {i j : ℤ} (e : i=j)
    (u : (ordinary ℚ ℚ P).cycles i) (v : (ordinary ℚ ℚ P).cycles j)
    (c : (ordinaryComplex ℚ ℚ P.space).X i)
    (hu : (ordinary ℚ ℚ P).iCycles _ u = (projection (ordinaryFunctor ℚ ℚ) P).f i c)
    (hv : (ordinary ℚ ℚ P).iCycles _ v =
      (projection (ordinaryFunctor ℚ ℚ) P).f j (castOrdinary ℚ e c)) :
    HEq ((ordinary ℚ ℚ P).homologyπ _ u) ((ordinary ℚ ℚ P).homologyπ _ v) := by
  subst j
  have : u = v := cycles_injective _ _ (hu.trans hv.symm)
  subst v
  rfl

theorem capCupThm : capCup.{w} := by
  intro A R P p q n a b x
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains ℚ ℚ P.space).homologyπ (p : ℤ))).mp inferInstance a
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains ℚ ℚ P.space).homologyπ (q : ℤ))).mp inferInstance b
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinary ℚ ℚ P).homologyπ n)).mp inferInstance x
  obtain ⟨c,hc⟩ := projection_surjective ℚ P n ((ordinary ℚ ℚ P).iCycles _ x)
  obtain ⟨d,hd,hprod⟩ := (R.ring P.space).represents p q a b
  obtain ⟨u,hu,eu⟩ := A.absolute_represents P (p+q) n d x c hc
  obtain ⟨v,hv,ev⟩ := A.absolute_represents P p n a x c hc
  obtain ⟨z,hz,ez⟩ := A.absolute_represents P q (n-p) b v _ hv.symm
  rw [hprod, eu, ev, ez]
  rw [hd] at hu
  refine class_heq P (by omega) u z _ hu ?_
  rw [iteratedCap]
  exact hz

open CategoryTheory.Limits

private lemma sumSurj (D : TwoSubspaces.{w}) (q : ℤ) :
    Function.Surjective ((sumProjection ℚ D).f q) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private lemma mixedVanish (D : TwoSubspaces.{w}) (p : ℕ) (q : ℤ)
    (a : (relativeCochains ℚ ℚ D.leftPair).X (p : ℤ))
    (c : (ordinaryComplex ℚ ℚ D.space).X q) (hc : (sumProjection ℚ D).f q c = 0) :
    (projection (ordinaryFunctor ℚ ℚ) D.rightPair).f (q-p)
      (cap ℚ D.space p q (relativeValue ℚ D.leftPair p a) c) = 0 := by
  have hm : c ∈ ((sumInclusion ℚ D).f q).hom.range := by
    have eq : ((sumInclusion ℚ D).f q).hom.range = ((sumProjection ℚ D).f q).hom.ker :=
      ((ShortComplex.cokernelSequence_exact (sumInclusion ℚ D)).map
        (HomologicalComplex.eval (ModuleCat ℚ) _ q)).moduleCat_range_eq_ker
    rw [eq]
    exact hc
  unfold sumInclusion at hm
  rw [range_biprod_desc_f] at hm
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hm
  rw [map_add, cap_annihilates_subspace ℚ D.leftPair p q _
    (relativeValue_vanishing ℚ D.leftPair p a) u hu, zero_add]
  exact (projection_kernel ℚ D.rightPair _ _).mpr
    (cap_preserves_subspace ℚ D.rightPair p q _ v hv)

def mixedChain (D : TwoSubspaces.{w}) (p : ℕ) (q : ℤ) :
    (relativeCochains ℚ ℚ D.leftPair).X (p : ℤ) →ₗ[ℚ]
    (sumQuotient ℚ D).X q →ₗ[ℚ] (ordinary ℚ ℚ D.rightPair).X (q-p) :=
  P202.CupProduct.descendBilinear LinearMap.id ((sumProjection ℚ D).f q).hom
    Function.surjective_id (sumSurj D q)
    ((LinearMap.llcomp ℚ _ _ _ ((projection (ordinaryFunctor ℚ ℚ) D.rightPair).f (q-p)).hom).comp
      ((cap ℚ D.space p q).comp (relativeValue ℚ D.leftPair p)))
    (by intro a h; change a = 0 at h; subst a; exact map_zero _)
    (mixedVanish D p q)

lemma mixedChain_lift (D : TwoSubspaces.{w}) (p : ℕ) (q : ℤ)
    (a : (relativeCochains ℚ ℚ D.leftPair).X (p : ℤ))
    (c : (ordinaryComplex ℚ ℚ D.space).X q) :
    mixedChain D p q a ((sumProjection ℚ D).f q c) =
    (projection (ordinaryFunctor ℚ ℚ) D.rightPair).f (q-p)
      (cap ℚ D.space p q (relativeValue ℚ D.leftPair p a) c) :=
  P202.CupProduct.descendBilinear_apply _ _ _ _ _ _ _ a c

private lemma mixedLiftCast (D : TwoSubspaces.{w}) (p : ℕ) (q k : ℤ) (h : q-p=k)
    (a : (relativeCochains ℚ ℚ D.leftPair).X (p : ℤ))
    (c : ((ordinaryFunctor ℚ ℚ).obj D.space).X q) :
    complexCast ℚ (ordinary ℚ ℚ D.rightPair) h
      (mixedChain D p q a ((sumProjection ℚ D).f q c)) =
    (projection (ordinaryFunctor ℚ ℚ) D.rightPair).f k
      (castOrdinary ℚ h (cap ℚ D.space p q (relativeValue ℚ D.leftPair p a) c)) := by
  subst k
  exact mixedChain_lift D p q a c

set_option maxHeartbeats 200000 in
def mixedSystem (D : TwoSubspaces.{w}) :
    CapSystem (relativeCochains ℚ ℚ D.leftPair) (sumQuotient ℚ D)
      (ordinary ℚ ℚ D.rightPair) where
  op p q k e := (LinearMap.llcomp ℚ _ _ _ (complexCast ℚ (ordinary ℚ ℚ D.rightPair) e)).comp
    (mixedChain D p q)
  negative := (P202.CohomologyPairs.negative ℚ ℚ).2 D.leftPair (-1) (by omega) |>.1
  boundary := by
    intro p q n k hn hk a z
    obtain ⟨c,rfl⟩ := sumSurj D q z
    have hd := congrArg (fun g => g c) ((sumProjection ℚ D).comm q (q-1))
    simp only [ModuleCat.comp_apply] at hd
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, hd]
    rw [mixedLiftCast D p q n hn a c, mixedLiftCast D p (q-1) k (by omega) a,
      mixedLiftCast D (p+1) q k (by omega), relativeValue_d]
    rw [← ModuleCat.comp_apply, Hom.comm, ModuleCat.comp_apply]
    exact (congrArg (fun t => (projection (ordinaryFunctor ℚ ℚ) D.rightPair).f k t)
      (cap_boundary_degrees ℚ D.space p q n k hn hk (relativeValue ℚ D.leftPair p a) c)).trans
        (by rw [map_zsmul, map_sub]; rfl)

def mixedCap (D : TwoSubspaces.{w}) (h : Excisive D) (p : ℕ) (q : ℤ) :
    HC D.leftPair p →ₗ[ℚ] H D.unionPair q →ₗ[ℚ] H D.rightPair (q-p) := by
  have := h.1
  exact ((mixedSystem D).homologyOp p q).compl₂ (inv (homologyMap (sumToUnion ℚ D) q)).hom

lemma mixedRep (D : TwoSubspaces.{w}) (h : Excisive D) (p : ℕ) (q : ℤ)
    (a : (relativeCochains ℚ ℚ D.leftPair).cycles (p : ℤ))
    (z : (sumQuotient ℚ D).cycles q) (c : (ordinaryComplex ℚ ℚ D.space).X q)
    (hc : (sumProjection ℚ D).f q c = (sumQuotient ℚ D).iCycles q z) :
    ∃ v : (ordinary ℚ ℚ D.rightPair).cycles (q-p),
      (ordinary ℚ ℚ D.rightPair).iCycles _ v =
        (projection (ordinaryFunctor ℚ ℚ) D.rightPair).f (q-p)
          (cap ℚ D.space p q (relativeCocycleValue ℚ D.leftPair p a) c) ∧
      mixedCap D h p q ((relativeCochains ℚ ℚ D.leftPair).homologyπ _ a)
        (homologyMap (sumToUnion ℚ D) q ((sumQuotient ℚ D).homologyπ _ z)) =
        (ordinary ℚ ℚ D.rightPair).homologyπ _ v := by
  refine ⟨(mixedSystem D).cycleOp p q a z, ?_, ?_⟩
  · rw [CapSystem.cycleOp_i, ← hc]
    exact mixedChain_lift D p q _ c
  · have := h.1
    unfold mixedCap
    simp only [LinearMap.compl₂_apply]
    erw [IsIso.hom_inv_id_apply, CapSystem.homologyOp_rep]

private lemma pushSum {D E : TwoSubspaces.{w}} (f : D.Map E) (q : ℤ)
    (z : (sumQuotient ℚ D).cycles q) :
    push f.unionMap q (homologyMap (sumToUnion ℚ D) q ((sumQuotient ℚ D).homologyπ q z)) =
    homologyMap (sumToUnion ℚ E) q ((sumQuotient ℚ E).homologyπ q
      (cyclesMap (sumChainMap ℚ f) q z)) := by
  have sq := congrArg (fun g => homologyMap g q) (sumChainMap_union ℚ f)
  rw [homologyMap_comp, homologyMap_comp] at sq
  change homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) f.unionMap) q _ = _
  rw [← ModuleCat.comp_apply, ← sq, ModuleCat.comp_apply]
  exact congrArg (fun t => homologyMap (sumToUnion ℚ E) q t)
    (congrArg (fun g => g z) (homologyπ_naturality (sumChainMap ℚ f) q))

private lemma mapLift {D E : TwoSubspaces.{w}} (f : D.Map E) (q : ℤ)
    (z : (sumQuotient ℚ D).cycles q) (c : (ordinaryComplex ℚ ℚ D.space).X q)
    (hc : (sumProjection ℚ D).f q c = (sumQuotient ℚ D).iCycles q z) :
    (sumProjection ℚ E).f q (((ordinaryFunctor ℚ ℚ).map f.map).f q c) =
    (sumQuotient ℚ E).iCycles q (cyclesMap (sumChainMap ℚ f) q z) := by
  have sq := congrArg (fun g => g.f q c) (sumProjection_map ℚ f)
  change (sumChainMap ℚ f).f q ((sumProjection ℚ D).f q c) = _ at sq
  rw [hc] at sq
  exact sq.symm.trans (congrArg (fun g => g z) (cyclesMap_i (sumChainMap ℚ f) q)).symm

private lemma projectedCapNatural {D E : TwoSubspaces.{w}} (f : D.Map E) (p : ℕ) (q : ℤ)
    (a : (relativeCochains ℚ ℚ E.leftPair).cycles (p : ℤ))
    (c : (ordinaryComplex ℚ ℚ D.space).X q) :
    (relativeMap (ordinaryFunctor ℚ ℚ) f.rightMap).f (q-p)
      ((projection (ordinaryFunctor ℚ ℚ) D.rightPair).f (q-p)
        (cap ℚ D.space p q (relativeCocycleValue ℚ D.leftPair p
          (cyclesMap ((relativeCochainFunctor ℚ ℚ).map f.leftMap.op) (p : ℤ) a)) c)) =
    (projection (ordinaryFunctor ℚ ℚ) E.rightPair).f (q-p)
      (cap ℚ E.space p q (relativeCocycleValue ℚ E.leftPair p a)
        (((ordinaryFunctor ℚ ℚ).map f.map).f q c)) := by
  rw [relativeCocycleValue_pullback]
  refine (congrArg (fun g => g.f (q-p) (cap ℚ D.space p q
    (CupProduct.pullback ℚ f.map p (relativeCocycleValue ℚ E.leftPair p a)) c))
    (projection_map (ordinaryFunctor ℚ ℚ) f.rightMap)).trans ?_
  exact congrArg (fun t => (projection (ordinaryFunctor ℚ ℚ) E.rightPair).f (q-p) t)
    (ordinaryNatural ℚ f.map p q _ c)

theorem mixedProductsThm : mixedProducts.{w} := by
  refine ⟨⟨mixedCap, mixedRep, ?_⟩⟩
  intro D E h k f p q a x
  have := h.1
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℚ ℚ E.leftPair).homologyπ (p : ℤ))).mp inferInstance a
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective
    (homologyMap (sumToUnion ℚ D) q)).mp inferInstance x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((sumQuotient ℚ D).homologyπ q)).mp inferInstance x
  obtain ⟨c,hc⟩ := sumSurj D q ((sumQuotient ℚ D).iCycles _ z)
  let g := (relativeCochainFunctor ℚ ℚ).map f.leftMap.op
  have hp : pull f.leftMap p ((relativeCochains ℚ ℚ E.leftPair).homologyπ _ a) =
      (relativeCochains ℚ ℚ D.leftPair).homologyπ _ (cyclesMap g (p : ℤ) a) :=
    congrArg (fun t => t a) (homologyπ_naturality g (p : ℤ))
  obtain ⟨u,hu,eu⟩ := mixedRep D h p q (cyclesMap g (p : ℤ) a) z c hc
  obtain ⟨v,hv,ev⟩ := mixedRep E k p q a _ _ (mapLift f q z c hc)
  rw [hp, eu, pushSum, ev]
  let j := relativeMap (ordinaryFunctor ℚ ℚ) f.rightMap
  refine (congrArg (fun t => t u) (homologyπ_naturality j (q-p))).trans ?_
  apply congrArg (fun t => (ordinary ℚ ℚ E.rightPair).homologyπ (q-p) t)
  apply cycles_injective
  refine (congrArg (fun t => t u) (cyclesMap_i j (q-p))).trans ?_
  exact (congrArg (fun t => j.f (q-p) t) hu).trans
    ((projectedCapNatural f p q a c).trans hv.symm)


open P202.PrismHomotopy P202Specs.PrismHomotopy
namespace Thickening

variable {D : TwoSubspaces.{w}} {f : D.Map D}

structure Deformation (f : D.Map D) where
  path : TopCat.Homotopy (𝟙 D.space) f.map
  left : ∀ t (x : D.left), path (t,x.val) ∈ D.left
  right : ∀ t (x : D.right), path (t,x.val) ∈ D.right

def prism (h : Deformation f) := ordinaryPrism ℚ ℚ h.path

set_option maxHeartbeats 180000
private lemma prism_aux {P : Pair.{w}} {g : P ⟶ P} (L : PairHomotopy (𝟙 P) g)
    (i j : ℤ) {Y : ModuleCat.{w} ℚ} (b : ((ordinaryFunctor ℚ ℚ).obj P.space).X j ⟶ Y)
    (hz : (inclusion (ordinaryFunctor ℚ ℚ) P).f j ≫ b = 0) :
    ((inclusion (ordinaryFunctor ℚ ℚ) P).f i ≫
      (ordinaryPrism ℚ ℚ L.homotopy).hom i j) ≫ b = 0 := by
  rw [ordinaryPrism_subspace ℚ ℚ L, Category.assoc, hz, comp_zero]

lemma prism_zero (h : Deformation f) (i j : ℤ) :
    (sumInclusion ℚ D).f i ≫ (prism h).hom i j ≫ (sumProjection ℚ D).f j = 0 := by
  have annihilate : (sumInclusion ℚ D).f j ≫ (sumProjection ℚ D).f j = 0 :=
    congrArg (fun g => g.f j) (cokernel.condition (sumInclusion ℚ D))
  have hl := congrArg (fun g => (biprod.inl : (ordinaryFunctor ℚ ℚ).obj D.leftPair.sub ⟶ (ordinaryFunctor ℚ ℚ).obj D.leftPair.sub ⊞ (ordinaryFunctor ℚ ℚ).obj D.rightPair.sub).f j ≫ g) annihilate
  have hr := congrArg (fun g => (biprod.inr : (ordinaryFunctor ℚ ℚ).obj D.rightPair.sub ⟶ (ordinaryFunctor ℚ ℚ).obj D.leftPair.sub ⊞ (ordinaryFunctor ℚ ℚ).obj D.rightPair.sub).f j ≫ g) annihilate
  simp only [comp_zero, ← Category.assoc, sumInclusion, biprod_inl_desc_f,
    biprod_inr_desc_f] at hl hr
  apply HomologicalComplex.biprodX_ext_from
  · simp only [comp_zero, ← Category.assoc, sumInclusion, biprod_inl_desc_f]
    let L : PairHomotopy (𝟙 D.leftPair) f.leftMap := ⟨h.path,h.left⟩
    exact prism_aux L i j ((sumProjection ℚ D).f j) hl
  · simp only [comp_zero, ← Category.assoc, sumInclusion, biprod_inr_desc_f]
    let R : PairHomotopy (𝟙 D.rightPair) f.rightMap := ⟨h.path,h.right⟩
    exact prism_aux R i j ((sumProjection ℚ D).f j) hr

lemma sum_fixed (h : Deformation f) (q : ℤ) :
    homologyMap (sumChainMap ℚ f) q = 𝟙 _ := by
  let s (i j : ℤ) : (sumQuotient ℚ D).X i ⟶ (sumQuotient ℚ D).X j :=
    (PreservesCokernel.iso (HomologicalComplex.eval _ _ i) (sumInclusion ℚ D)).hom ≫
      cokernel.desc _ ((prism h).hom i j ≫ (sumProjection ℚ D).f j) (prism_zero h i j)
  have hs (i j : ℤ) : (sumProjection ℚ D).f i ≫ s i j =
      (prism h).hom i j ≫ (sumProjection ℚ D).f j := by
    unfold s
    rw [← Category.assoc]
    change ((HomologicalComplex.eval _ _ i).map (cokernel.π (sumInclusion ℚ D)) ≫ _) ≫ _ = _
    rw [PreservesCokernel.π_iso_hom, cokernel.π_desc]
  suffices Nonempty (_root_.Homotopy (sumChainMap ℚ f) (𝟙 _)) by
    obtain ⟨H⟩ := this
    rw [H.homologyMap_eq, homologyMap_id]
  refine ⟨⟨s, ?_, ?_⟩⟩
  · intro i j hij
    apply (cancel_epi ((sumProjection ℚ D).f i)).mp
    rw [hs, (prism h).zero i j hij, zero_comp, comp_zero]
  intro i
  apply (cancel_epi ((sumProjection ℚ D).f i)).mp
  have hf : (sumProjection ℚ D).f i ≫ (sumChainMap ℚ f).f i =
      ((ordinaryFunctor ℚ ℚ).map f.map).f i ≫ (sumProjection ℚ D).f i :=
    congrArg (fun g => g.f i) (sumProjection_map ℚ f)
  rw [hf, Preadditive.comp_add, Preadditive.comp_add, ← dNext_comp_left, ← prevD_comp_left]
  simp_rw [hs]
  rw [dNext_comp_right, prevD_comp_right, (prism h).comm]
  simp [Preadditive.add_comp]

lemma union_fixed (h : Deformation f) (q : ℤ) :
    homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) f.unionMap) q = 𝟙 _ := by
  have H : PairHomotopy (𝟙 D.unionPair) f.unionMap := by
    refine ⟨h.path, ?_⟩
    intro t x
    exact Or.elim x.property (fun hx => Or.inl (h.left t ⟨x.val,hx⟩))
      (fun hx => Or.inr (h.right t ⟨x.val,hx⟩))
  exact (P202.PrismHomotopy.relativeHomology ℚ ℚ H q).1.symm.trans
    ((relativeHomologyFunctor ℚ ℚ q).map_id _)

private lemma retractIso {C : Type*} [Category* C] {X Y U V : C}
    (a : X ⟶ Y) (b : U ⟶ V) [IsIso b] (i : X ⟶ U) (j : Y ⟶ V)
    (r : U ⟶ X) (s : V ⟶ Y) (hi : i ≫ b = a ≫ j) (hr : r ≫ a = b ≫ s)
    (hx : i ≫ r = 𝟙 X) (hy : j ≫ s = 𝟙 Y) : IsIso a := by
  refine ⟨j ≫ inv b ≫ r, ?_, ?_⟩
  · rw [← Category.assoc, ← hi, Category.assoc, IsIso.hom_inv_id_assoc, hx]
  · rw [Category.assoc, Category.assoc, hr, IsIso.inv_hom_id_assoc, hy]

lemma of_open_retract {E : TwoSubspaces.{w}} (he : E.IsOpen)
    (i : D.Map E) (r : E.Map D)
    (h : Deformation (D := D) (⟨i.map ≫ r.map, r.left.comp i.left,
      r.right.comp i.right⟩ : D.Map D)) : Excisive D := by
  let a : D.Map D := ⟨i.map ≫ r.map, r.left.comp i.left, r.right.comp i.right⟩
  have hs : sumChainMap ℚ i ≫ sumChainMap ℚ r = sumChainMap ℚ a := by
    apply (cancel_epi (sumProjection ℚ D)).mp
    rw [sumProjection_map_assoc, sumProjection_map, sumProjection_map]
    simp [a]
  have hu : relativeMap (ordinaryFunctor ℚ ℚ) i.unionMap ≫
      relativeMap (ordinaryFunctor ℚ ℚ) r.unionMap = relativeMap (ordinaryFunctor ℚ ℚ) a.unionMap :=
    ((relativeFunctor (ordinaryFunctor ℚ ℚ)).map_comp i.unionMap r.unionMap).symm
  have hb := (openComparisonThm E he).1
  have ha : QuasiIso (sumToUnion ℚ D) := by
    rw [quasiIso_iff]
    intro q
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    refine retractIso _ (homologyMap (sumToUnion ℚ E) q)
      (homologyMap (sumChainMap ℚ i) q)
      (homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) i.unionMap) q)
      (homologyMap (sumChainMap ℚ r) q)
      (homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) r.unionMap) q) ?_ ?_ ?_ ?_
    · rw [← homologyMap_comp, ← homologyMap_comp, sumChainMap_union]
    · rw [← homologyMap_comp, ← homologyMap_comp, sumChainMap_union]
    · rw [← homologyMap_comp, hs]
      exact sum_fixed h q
    · rw [← homologyMap_comp, hu]
      exact union_fixed h q
  exact ⟨ha, unionComparison_quasiIso_of_chain ℚ D⟩

open P202.Cellular P202Specs.RelativeParametrizations.Simplicial
variable {m : ℕ} {K : AbstractSimplicialComplex (Fin m)}

def cut (t : unitInterval) (x : K.Realization) (v : Fin m) : ℝ :=
  max (x.val.weights v - (t : ℝ) / (m+1 : ℝ)) 0

lemma cut_pos (t : unitInterval) (x : K.Realization) : 0 < ∑ v, cut t x v := by
  have h : ∑ v, x.val.weights v = 1 :=
    (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).symm.trans x.val.total
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => le_max_left (x.val.weights v - (t : ℝ) / (m+1 : ℝ)) 0))
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_div_assoc, sub_pos]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < m+1)).mpr
  nlinarith [t.property.2]

def clipped (t : unitInterval) (x : K.Realization) : Convexity.StdSimplex ℝ (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm (fun v => cut t x v / ∑ u, cut t x u)
  nonneg := by
    intro v
    exact div_nonneg (le_max_right _ _) (cut_pos t x).le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change ∑ v, cut t x v / (∑ u, cut t x u) = 1
    rw [← Finset.sum_div, div_self (cut_pos t x).ne']

lemma clipped_subset (t : unitInterval) (x : K.Realization) :
    (clipped t x).weights.support ⊆ x.val.weights.support := by
  intro v hv
  rw [Finsupp.mem_support_iff] at hv ⊢
  intro h
  apply hv
  change cut t x v / _ = 0
  unfold cut
  rw [h, max_eq_right (sub_nonpos.mpr (div_nonneg t.property.1 (by positivity))), zero_div]

def shrink (t : unitInterval) (x : K.Realization) : K.Realization :=
  ⟨clipped t x, K.face x.property (clipped_subset t x)
    (Convexity.StdSimplex.support_weights_nonempty _)⟩

lemma shrink_zero (x : K.Realization) : shrink 0 x = x := by
  have h : ∑ v, x.val.weights v = 1 :=
    (Finsupp.sum_fintype _ (fun _ a => a) (fun _ => rfl)).symm.trans x.val.total
  have hz (v : Fin m) : cut 0 x v = x.val.weights v := by
    simp [cut]
  apply Subtype.ext
  ext v
  change cut 0 x v / (∑ u, cut 0 x u) = x.val.weights v
  simp_rw [hz, h, div_one]

lemma continuous_shrink (K : AbstractSimplicialComplex (Fin m)) :
    Continuous (fun z : unitInterval × K.Realization => shrink z.1 z.2) := by
  apply (P202.Topology.finiteRealization_coordinateEmbedding K (Set.toFinite _)).continuous_iff.mpr
  have hc (v : Fin m) : Continuous (fun z : unitInterval × K.Realization => cut z.1 z.2 v) :=
    (((P202.Topology.continuous_realization_weight K v).comp continuous_snd).sub
      ((continuous_subtype_val.comp continuous_fst).div_const _)).max continuous_const
  exact continuous_pi fun v => (hc v).div (continuous_finsetSum _ fun u _ => hc u)
    (fun z => (cut_pos z.1 z.2).ne')

def neighborhood (A : Subcomplex K) : Set K.Realization :=
  {x | ∃ s ∈ A.complex.simplices, ∀ v ∉ s, x.val.weights v < 1 / (m+1 : ℝ)}

lemma neighborhood_open (A : Subcomplex K) : IsOpen (neighborhood A) := by
  have e : neighborhood A = ⋃ s ∈ A.complex.simplices,
      ⋂ v : {v : Fin m // v ∉ s}, {x : K.Realization | x.val.weights v.val < 1 / (m+1 : ℝ)} := by
    ext x
    simp [neighborhood]
  rw [e]
  exact isOpen_iUnion fun s => isOpen_iUnion fun _ => isOpen_iInter_of_finite fun v =>
    isOpen_lt (P202.Topology.continuous_realization_weight K v.val) continuous_const

lemma neighborhood_contains (A : Subcomplex K) : A.carrier K ⊆ neighborhood A := by
  intro x hx
  refine ⟨_,hx,fun v hv => ?_⟩
  rw [Finsupp.notMem_support_iff.mp hv]
  positivity

lemma shrink_mem (A : Subcomplex K) (x : K.Realization) (hx : x ∈ A.carrier K)
    (t : unitInterval) : shrink t x ∈ A.carrier K :=
  A.complex.face hx (clipped_subset t x) (Convexity.StdSimplex.support_weights_nonempty _)

lemma shrink_end (A : Subcomplex K) (x : K.Realization) (hx : x ∈ neighborhood A) :
    shrink 1 x ∈ A.carrier K := by
  obtain ⟨s,hs,h⟩ := hx
  apply A.complex.face hs _ (Convexity.StdSimplex.support_weights_nonempty (clipped 1 x))
  intro v hv
  by_contra hn
  apply Finsupp.mem_support_iff.mp hv
  change cut 1 x v / _ = 0
  have ht : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [cut, ht, max_eq_right (sub_nonpos.mpr (h v hn).le), zero_div]

lemma of_shrink (U V : Set D.space) (hu : IsOpen U) (hv : IsOpen V)
    (lu : D.left ⊆ U) (rv : D.right ⊆ V)
    (s : unitInterval → D.space → D.space)
    (hc : Continuous (fun z : unitInterval × D.space => s z.1 z.2))
    (hz : ∀ x, s 0 x = x)
    (hl : ∀ t, Set.MapsTo (s t) D.left D.left)
    (hr : ∀ t, Set.MapsTo (s t) D.right D.right)
    (hu1 : Set.MapsTo (s 1) U D.left) (hv1 : Set.MapsTo (s 1) V D.right) :
    Excisive D := by
  let E : TwoSubspaces := ⟨D.space,U,V⟩
  let i : D.Map E := ⟨𝟙 D.space,lu,rv⟩
  let r : E.Map D := ⟨TopCat.ofHom ⟨s 1,hc.comp (continuous_const.prodMk continuous_id)⟩,hu1,hv1⟩
  apply of_open_retract (show E.IsOpen from ⟨hu,hv⟩) i r
  exact ⟨⟨⟨fun z => s z.1 z.2,hc⟩,hz,fun _ => rfl⟩,
    fun t x => hl t x.property,fun t x => hr t x.property⟩

variable {X : TopCat.{w}}
def onSpace (e : X ≃ₜ K.Realization) (t : unitInterval) (x : X) : X :=
  e.symm (shrink t (e x))

lemma continuous_onSpace (e : X ≃ₜ K.Realization) :
    Continuous (fun z : unitInterval × X => onSpace (X := X) e z.1 z.2) :=
  by
    have h : Continuous (fun z : unitInterval × X => (z.1, e z.2)) :=
      continuous_fst.prodMk (e.continuous.comp continuous_snd)
    have g := (continuous_shrink K).comp h
    exact e.symm.continuous.comp g

private lemma productContinuous {Y : TopCat.{w}}
    (a : unitInterval → X → X) (b : unitInterval → Y → Y)
    (ha : Continuous (fun z : unitInterval × X => a z.1 z.2))
    (hb : Continuous (fun z : unitInterval × Y => b z.1 z.2)) :
    Continuous (fun z : unitInterval × (X × Y) => (a z.1 z.2.1,b z.1 z.2.2)) := by
  have l : Continuous (fun z : unitInterval × (X × Y) => (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have r : Continuous (fun z : unitInterval × (X × Y) => (z.1,z.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  exact (ha.comp l).prodMk (hb.comp r)

lemma onSpace_zero (e : X ≃ₜ K.Realization) (x : X) : onSpace (X := X) e 0 x = x := by
  simp [onSpace, shrink_zero]

lemma onSpace_mem (e : X ≃ₜ K.Realization) (A : Subcomplex K)
    {S : Set X} (hs : S = e ⁻¹' A.carrier K) (t : unitInterval) :
    Set.MapsTo (onSpace (X := X) e t) S S := by
  subst S
  intro x hx
  change e (e.symm _) ∈ A.carrier K
  rw [e.apply_symm_apply]
  exact shrink_mem A _ hx t

lemma onSpace_end (e : X ≃ₜ K.Realization) (A : Subcomplex K)
    {S : Set X} (hs : S = e ⁻¹' A.carrier K) :
    Set.MapsTo (onSpace (X := X) e 1) (e ⁻¹' neighborhood A) S := by
  subst S
  intro x hx
  change e (e.symm _) ∈ A.carrier K
  rw [e.apply_symm_apply]
  exact shrink_end A _ hx

end Thickening

open Thickening

set_option maxHeartbeats 180000 in
theorem finiteComparisonThm : finiteComparison.{w} := by
  constructor
  · rintro D ⟨m,K,A,B,e,ha,hb⟩
    exact of_shrink (e ⁻¹' neighborhood A) (e ⁻¹' neighborhood B)
      ((neighborhood_open A).preimage e.continuous) ((neighborhood_open B).preimage e.continuous)
      (by rw [ha]; exact Set.preimage_mono (neighborhood_contains A))
      (by rw [hb]; exact Set.preimage_mono (neighborhood_contains B))
      (onSpace e) (continuous_onSpace e) (onSpace_zero e)
      (onSpace_mem e A ha) (onSpace_mem e B hb) (onSpace_end e A ha) (onSpace_end e B hb)
  rintro P Q ⟨m,K,A,e,ha⟩ ⟨n,L,B,d,hb⟩
  let U := e ⁻¹' neighborhood A
  let V := d ⁻¹' neighborhood B
  have hu : P.subspace ⊆ U := by rw [ha]; exact Set.preimage_mono (neighborhood_contains A)
  have hv : Q.subspace ⊆ V := by rw [hb]; exact Set.preimage_mono (neighborhood_contains B)
  refine of_shrink (D := box P Q) (Prod.fst ⁻¹' U) (Prod.snd ⁻¹' V)
    (((neighborhood_open A).preimage e.continuous).preimage continuous_fst)
    (((neighborhood_open B).preimage d.continuous).preimage continuous_snd)
    (Set.preimage_mono hu) (Set.preimage_mono hv)
    (fun t x => (onSpace e t x.1, onSpace d t x.2)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Thickening.productContinuous (X := P.space) (Y := Q.space) (onSpace e) (onSpace d)
      (continuous_onSpace e) (continuous_onSpace d)
  · exact fun x => Prod.ext (onSpace_zero e x.1) (onSpace_zero d x.2)
  · exact fun t _ hx => onSpace_mem e A ha t hx
  · exact fun t _ hx => onSpace_mem d B hb t hx
  · exact fun _ hx => onSpace_end e A ha hx
  · exact fun _ hx => onSpace_end d B hb hx


namespace Duality

def evaluate (P : Pair.{w}) (n : ℕ) : HC P n ≃ₗ[ℚ] Module.Dual ℚ (H P n) :=
  LinearEquiv.ofBijective (UniversalCoefficients.evaluation ℚ ℚ (ordinary ℚ ℚ P) (n : ℤ))
    (P202.UniversalCoefficients.evaluation_bijective ℚ _ _)

abbrev FiniteHomology (P : Pair.{w}) := ∀ n : ℕ, Module.Finite ℚ (H P n)

def dualSummand (P Q : Pair.{w}) (hp : FiniteHomology P) (hq : FiniteHomology Q)
    (p q : ℕ) : HC P p ⊗[ℚ] HC Q q ≃ₗ[ℚ] Module.Dual ℚ (H P p ⊗[ℚ] H Q q) := by
  have := hp p
  have := hq q
  exact (TensorProduct.congr (evaluate P p) (evaluate Q q)).trans
    (TensorProduct.dualDistribEquiv ℚ _ _)

def diagonalDual (P Q : Pair.{w}) (hp : FiniteHomology P) (hq : FiniteHomology Q)
    (n : ℕ) : CDiag P Q n ≃ₗ[ℚ] Module.Dual ℚ (HDiag P Q n) :=
  (DirectSum.congrLinearEquiv (fun i : Diagonal n =>
    dualSummand P Q hp hq i.val.1 i.val.2)).trans
      ((DirectSum.linearEquivFunOnFintype ℚ _ _).trans (DFinsupp.lsum ℚ))

def cohomologyEquiv (C : Cross.{w}) (P Q : Pair.{w}) (hp : FiniteHomology P)
    (hq : FiniteHomology Q) (h : Excisive (box P Q)) (n : ℕ) :
    CDiag P Q n ≃ₗ[ℚ] HC (box P Q).unionPair n :=
  (diagonalDual P Q hp hq n).trans
    ((LinearEquiv.ofBijective (C.hom P Q n) (C.bijective P Q h n)).symm.dualMap.trans
      (evaluate (box P Q).unionPair n).symm)

lemma cohomologyEquiv_spec (C : Cross.{w}) (P Q : Pair.{w}) (hp : FiniteHomology P)
    (hq : FiniteHomology Q) (h : Excisive (box P Q)) (n : ℕ)
    (a : CDiag P Q n) (x : HDiag P Q n) :
    evaluate (box P Q).unionPair n (cohomologyEquiv C P Q hp hq h n a) (C.hom P Q n x) =
      diagonalDual P Q hp hq n a x := by
  let e := LinearEquiv.ofBijective (C.hom P Q n) (C.bijective P Q h n)
  change evaluate _ _ ((evaluate _ _).symm (e.symm.dualMap _)) (e x) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  rfl

lemma diagonalDual_same (P Q : Pair.{w}) (hp : FiniteHomology P) (hq : FiniteHomology Q)
    (n : ℕ) (i : Diagonal n) (a : HC P i.val.1) (b : HC Q i.val.2)
    (x : H P i.val.1) (y : H Q i.val.2) :
    diagonalDual P Q hp hq n (DirectSum.lof ℚ _ _ i (a ⊗ₜ[ℚ] b))
      (DirectSum.lof ℚ _ _ i (x ⊗ₜ[ℚ] y)) =
      evaluate P _ a x * evaluate Q _ b y := by
  simp only [diagonalDual, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, DirectSum.linearEquivFunOnFintype_lof]
  rw [DirectSum.lof_eq_of]
  change DFinsupp.lsum ℚ _ (DFinsupp.single (β := fun j : Diagonal n => H P j.val.1 ⊗[ℚ] H Q j.val.2) i (x ⊗ₜ[ℚ] y)) = _
  rw [DFinsupp.lsum_single, Pi.single_eq_same, mul_comm]
  rfl

lemma diagonalDual_ne (P Q : Pair.{w}) (hp : FiniteHomology P) (hq : FiniteHomology Q)
    (n : ℕ) (i j : Diagonal n) (hne : j ≠ i) (a : HC P i.val.1) (b : HC Q i.val.2)
    (x : H P j.val.1) (y : H Q j.val.2) :
    diagonalDual P Q hp hq n (DirectSum.lof ℚ _ _ i (a ⊗ₜ[ℚ] b))
      (DirectSum.lof ℚ _ _ j (x ⊗ₜ[ℚ] y)) = 0 := by
  simp only [diagonalDual, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, DirectSum.linearEquivFunOnFintype_lof]
  change DFinsupp.lsum ℚ _ (DFinsupp.single
    (β := fun k : Diagonal n => H P k.val.1 ⊗[ℚ] H Q k.val.2) j (x ⊗ₜ[ℚ] y)) = _
  rw [DFinsupp.lsum_single, Pi.single_eq_of_ne hne]
  rfl

/-- The cohomology identification reduces to comparing the two functionals on
shuffle products of individual homology classes, including all other bidegrees. -/
lemma cohomologyEquiv_eq (C : Cross.{w}) (P Q : Pair.{w}) (hp : FiniteHomology P)
    (hq : FiniteHomology Q) (h : Excisive (box P Q)) (n : ℕ)
    (i : Diagonal n) (a : HC P i.val.1) (b : HC Q i.val.2)
    (u : HC (box P Q).unionPair n)
    (same : ∀ (x : H P i.val.1) (y : H Q i.val.2),
      evaluate _ n u (C.hom P Q n (DirectSum.lof ℚ _ _ i (x ⊗ₜ[ℚ] y))) =
      evaluate P _ a x * evaluate Q _ b y)
    (other : ∀ j : Diagonal n, j ≠ i → ∀ (x : H P j.val.1) (y : H Q j.val.2),
      evaluate _ n u (C.hom P Q n (DirectSum.lof ℚ _ _ j (x ⊗ₜ[ℚ] y))) = 0) :
    cohomologyEquiv C P Q hp hq h n (DirectSum.lof ℚ _ _ i (a ⊗ₜ[ℚ] b)) = u := by
  let z : CDiag P Q n := DirectSum.lof ℚ _ _ i (a ⊗ₜ[ℚ] b)
  have he : diagonalDual P Q hp hq n z = (evaluate _ n u).comp (C.hom P Q n) := by
    apply DirectSum.linearMap_ext
    intro j
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    by_cases e : j = i
    · subst j
      exact (diagonalDual_same P Q hp hq n i a b x y).trans (same x y).symm
    · exact (diagonalDual_ne P Q hp hq n i j e a b x y).trans (other j e x y).symm
  apply (evaluate _ n).injective
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (C.bijective P Q h n).2 v
  exact (cohomologyEquiv_spec C P Q hp hq h n z x).trans (LinearMap.congr_fun he x)


open P202.Cellular P202Specs.RelativeParametrizations.Simplicial

lemma finite_realization {V : Type w} [Finite V] (K : AbstractSimplicialComplex V)
    (A : Subcomplex K) :
    FiniteHomology (⟨TopCat.of K.Realization, A.carrier K⟩ : Pair) := by
  classical
  intro n
  let P : Pair := ⟨TopCat.of K.Realization, A.carrier K⟩
  let S := P202Specs.RelativeParametrizations.Simplicial.relativeComplex ℚ ℚ K A
  have fs : Finite (OrientedSimplicialAlgebra.Simplex K n) := by
    let e := OrientedSimplicialAlgebra.simplexEquiv K n
    have : Finite (OrientedSimplicialAlgebra.UnorderedSimplex K n) := by
      unfold OrientedSimplicialAlgebra.UnorderedSimplex
      infer_instance
    exact Finite.of_injective e e.injective
  have ft : FiniteDimensional ℚ (S.sc n).X₂ := by
    let B := (selection ℚ ℚ K A).module n
    change Module.Finite ℚ (OrientedSimplicialAlgebra.Chains K ℚ n ⧸ B)
    infer_instance
  have fh : FiniteDimensional ℚ (S.homology n) :=
    P202.Homology.EulerPoincare.shortComplexHomologyFinite (S.sc n)
  obtain ⟨F,_,hf⟩ := P202.SimplicialComparison.simplicialComparison ℚ ℚ K A
  have := hf n
  let e := P202.Homology.CoefficientExtension.ordinaryRelativeHomologyIso ℚ ℚ P n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (P202.SimplicialComparison.singularRelativeIso ℚ ℚ
      P.space P.subspace) ≪≫ (asIso (homologyMap F.relative n)).symm
  exact e.symm.toLinearEquiv.finiteDimensional

section Reindex
universe v
variable {V : Type v} {W : Type w} [Finite V] [Finite W]
    (K : AbstractSimplicialComplex V) (e : W ≃ V)
open Classical

def relabel : AbstractSimplicialComplex W where
  simplices := {s | s.image e ∈ K.simplices}
  nonempty _s h := Finset.image_nonempty.mp (K.nonempty _ h)
  face h hs ht := K.face h (Finset.image_mono e hs) (ht.image e)

def relabelSub (A : Subcomplex K) : Subcomplex (relabel K e) :=
  ⟨relabel A.complex e, fun _ h => A.subset h⟩

def relabelHomeo : K.Realization ≃ₜ (relabel K e).Realization where
  toFun x := ⟨x.val.map e.symm, by
    change ((x.val.map e.symm).weights.support.image e) ∈ K.simplices
    rw [Convexity.StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.val.nonneg,
      Finset.image_image]
    simpa using x.property⟩
  invFun x := ⟨x.val.map e, by
    rw [Convexity.StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.val.nonneg]
    exact x.property⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val.map e.symm).map e = x.val
    simp [Convexity.StdSimplex.map_map]
    exact Convexity.StdSimplex.map_id _
  right_inv x := by
    apply Subtype.ext
    change (x.val.map e).map e.symm = x.val
    simp [Convexity.StdSimplex.map_map]
    exact Convexity.StdSimplex.map_id _
  continuous_toFun := by
    apply (P202.Topology.finiteRealization_coordinateEmbedding (relabel K e)
      (Set.toFinite _)).continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous (fun x : K.Realization => (x.val.map e.symm).weights i)
    simp only [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply]
    exact P202.Topology.continuous_realization_weight K _
  continuous_invFun := by
    apply (P202.Topology.finiteRealization_coordinateEmbedding K (Set.toFinite _)).continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous (fun x : (relabel K e).Realization => (x.val.map e).weights i)
    simp only [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply]
    exact P202.Topology.continuous_realization_weight _ _

lemma relabel_carrier (A : Subcomplex K) (x : K.Realization) :
    relabelHomeo K e x ∈ (relabelSub K e A).carrier (relabel K e) ↔ x ∈ A.carrier K := by
  change ((x.val.map e.symm).weights.support.image e) ∈ A.complex.simplices ↔
    x.val.weights.support ∈ A.complex.simplices
  rw [Convexity.StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg x.val.nonneg,
    Finset.image_image]
  simp
end Reindex

def pairIso (P Q : Pair.{w}) (e : P.space ≃ₜ Q.space)
    (he : ∀ x, e x ∈ Q.subspace ↔ x ∈ P.subspace) : P ≅ Q where
  hom := ⟨TopCat.ofHom ⟨e,e.continuous⟩, fun x hx => (he x).mpr hx⟩
  inv := ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩, fun x hx => (he (e.symm x)).mp (by simpa using hx)⟩
  hom_inv_id := by
    apply PairMap.ext
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply PairMap.ext
    ext x
    exact e.apply_symm_apply x

theorem finiteHomology_of_polyhedral (P : Pair.{w}) (hp : Polyhedral P) : FiniteHomology P := by
  obtain ⟨m,K,A,e,ha⟩ := hp
  let u : ULift.{w} (Fin m) ≃ Fin m := Equiv.ulift
  let Q : Pair.{w} := ⟨TopCat.of (relabel K u).Realization,
    (relabelSub K u A).carrier (relabel K u)⟩
  let f := pairIso P Q (e.trans (relabelHomeo K u)) (fun x => by
    rw [ha]
    exact relabel_carrier K u A (e x))
  intro n
  have : FiniteDimensional ℚ ((relativeHomologyFunctor ℚ ℚ (n : ℤ)).obj Q) := finite_realization _ (relabelSub K u A) n
  exact ((relativeHomologyFunctor ℚ ℚ (n : ℤ)).mapIso f.symm).toLinearEquiv.finiteDimensional

def polyhedralEquiv (C : Cross.{w}) (P Q : Pair.{w}) (hp : Polyhedral P)
    (hq : Polyhedral Q) (n : ℕ) :
    CDiag P Q n ≃ₗ[ℚ] HC (box P Q).unionPair n :=
  cohomologyEquiv C P Q (finiteHomology_of_polyhedral P hp)
    (finiteHomology_of_polyhedral Q hq) (finiteComparisonThm.2 P Q hp hq) n

end Duality
end GeoVolumeTwo.Betti

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum Simplicial
open P202Specs P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs P202Specs.AlexanderWhitney P202Specs.RelativeCupProduct
open P202Specs.ShuffleModel P202Specs.CupProduct
namespace GeoVolumeTwo.Betti.Shuffles
universe w
open P202.ShuffleBoundary.LatticePath
variable {p q k l : ℕ}

def shift (p : ℕ) (i : Fin (k+l+1)) : Fin (p+k+l+1) := ⟨p+i.val,by omega⟩

def drop (p : ℕ) (i : Fin (p+k+l+1)) : Fin (k+l+1) := ⟨i.val-p, by omega⟩

def prepend (p : ℕ) (t : LatticePath k l) : LatticePath (p+k) l :=
  ⟨(⟨fun i => ⟨min i.val p + (t.horizontal (drop p i)).val, by
       have := (t.horizontal (drop p i)).isLt
       omega⟩, by
       intro i j h
       exact Nat.add_le_add (min_le_min_right p h)
         (t.horizontal.monotone (show drop p i ≤ drop p j from Nat.sub_le_sub_right h p))⟩,
    ⟨fun i => t.vertical (drop p i), by
       intro i j h
       exact t.vertical.monotone (show drop p i ≤ drop p j from Nat.sub_le_sub_right h p)⟩), by
    intro i
    have h := t.rank (drop p i)
    change _ + _ = i.val-p at h
    change min i.val p + (t.horizontal (drop p i)).val + (t.vertical (drop p i)).val = i.val
    omega⟩

lemma pre_front (p : ℕ) (t : LatticePath k l) (i : Fin (p+k+l+1)) (hi : i.val ≤ p) :
    ((prepend p t).horizontal i).val = i.val := by
  have h := t.rank (drop p i)
  change _ + _ = i.val-p at h
  change min i.val p + (t.horizontal (drop p i)).val = _
  omega

lemma pre_tail (p : ℕ) (t : LatticePath k l) (i : Fin (p+k+l+1)) (j : Fin (k+l+1))
    (h : i.val = p+j.val) :
    ((prepend p t).horizontal i).val = p+(t.horizontal j).val ∧
      (prepend p t).vertical i = t.vertical j := by
  have e : drop p i = j := Fin.ext (show i.val-p=j.val by omega)
  change min i.val p + (t.horizontal (drop p i)).val = _ ∧ t.vertical (drop p i) = _
  rw [e, min_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

lemma pre_label (p : ℕ) (t : LatticePath k l) (i : Fin (p+k+l)) (hi : i.val < p) :
    ((prepend p t).stepLabel i).val = i.val := by
  rw [stepLabel_val, pre_front _ _ i.succ (by simp; omega), pre_front _ _ i.castSucc (by simp; omega)]
  simp

lemma pre_label_tail (p : ℕ) (t : LatticePath k l) (i : Fin (p+k+l)) (j : Fin (k+l))
    (h : i.val = p+j.val) :
    ((prepend p t).stepLabel i).val = p+(t.stepLabel j).val := by
  obtain ⟨h₁,h₂⟩ := pre_tail p t i.castSucc j.castSucc h
  have h₃ := (pre_tail p t i.succ j.succ (by simp; omega)).1
  rw [stepLabel_val, stepLabel_val, h₁, h₂, h₃]
  split_ifs <;> omega

def offset (p : ℕ) (i : Fin (k+l)) : Fin (p+k+l) := ⟨p+i.val,by omega⟩

lemma pre_sign (p : ℕ) (t : LatticePath k l) : (prepend p t).sign = t.sign := by
  rw [sign_eq_inversions, sign_eq_inversions]
  congr 1
  symm
  apply Finset.card_bij (fun ij _ => (offset p ij.1, offset p ij.2))
  · rintro ⟨i,j⟩ h
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at h ⊢
    rw [pre_label_tail p t (offset p i) i rfl, pre_label_tail p t (offset p j) j rfl]
    exact ⟨Nat.add_lt_add_left h.1 _, Nat.add_lt_add_left h.2 _⟩
  · rintro ⟨i,j⟩ _ ⟨a,b⟩ _ h
    simp only [Prod.mk.injEq, offset, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · rintro ⟨i,j⟩ h
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at h
    have hi : p ≤ i.val := by
      by_contra! e
      rw [pre_label p t i e] at h
      by_cases hj : j.val < p
      · rw [pre_label p t j hj] at h
        omega
      · rw [pre_label_tail p t j ⟨j.val-p, by omega⟩ (by simp; omega)] at h
        omega
    let a : Fin (k+l) := ⟨i.val-p,by omega⟩
    let b : Fin (k+l) := ⟨j.val-p,by omega⟩
    have ha : i.val = p+a.val := by dsimp [a]; omega
    have hb : j.val = p+b.val := by dsimp [b]; omega
    rw [pre_label_tail p t i a ha, pre_label_tail p t j b hb] at h
    refine ⟨(a,b), ?_, Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm)⟩
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega

def extendPath (p q : ℕ) (t : LatticePath k l) : LatticePath (p+k) (q+l) :=
  prepend p (transpose (prepend q (transpose t)))

lemma extend_sign (p q : ℕ) (t : LatticePath k l) :
    (extendPath p q t).sign = (-1 : ℤ)^(q*k) * t.sign := by
  rw [extendPath, pre_sign, transpose_sign, pre_sign, transpose_sign, Nat.add_mul,
    pow_add, Nat.mul_comm l k, mul_assoc, ← mul_assoc ((-1 : ℤ)^(k*l)), ← mul_pow]
  simp

def Good (p q : ℕ) (s : LatticePath (p+k) (q+l)) : Prop :=
  (∀ i, i.val ≤ p → (s.horizontal i).val = i.val) ∧
  (∀ i, p ≤ i.val → i.val ≤ p+q → (s.vertical i).val = i.val-p)

lemma extend_good (p q : ℕ) (t : LatticePath k l) : Good p q (extendPath p q t) := by
  refine ⟨pre_front _ _, ?_⟩
  intro i hi hj
  let j : Fin (k+(q+l)+1) := ⟨i.val-p,by omega⟩
  rw [extendPath, (pre_tail _ _ i j (by dsimp [j]; omega)).2]
  exact pre_front q (transpose t) (Fin.cast (by omega) j) (by simp [j]; omega)

lemma extend_tail (p q : ℕ) (t : LatticePath k l) (i : Fin (p+k+(q+l)+1))
    (j : Fin (k+l+1)) (h : i.val = p+q+j.val) :
    ((extendPath p q t).horizontal i).val = p+(t.horizontal j).val ∧
    ((extendPath p q t).vertical i).val = q+(t.vertical j).val := by
  let a : Fin (k+(q+l)+1) := ⟨q+j.val,by omega⟩
  have ha := pre_tail p (transpose (prepend q (transpose t))) i a (by dsimp [a]; omega)
  have hb := pre_tail q (transpose t) (Fin.cast (by omega) a) (Fin.cast (by omega) j) rfl
  exact ⟨ha.1.trans (congrArg (fun v : Fin (k+1) => p+v.val) hb.2),
    (congrArg Fin.val ha.2).trans hb.1⟩

lemma extend_inj (p q : ℕ) :
    Function.Injective (extendPath (k := k) (l := l) p q) := by
  intro s t h
  have eq (j : Fin (k+l+1)) : (s.horizontal j).val = (t.horizontal j).val ∧
      (s.vertical j).val = (t.vertical j).val := by
    let i : Fin (p+k+(q+l)+1) := ⟨p+q+j.val,by omega⟩
    have a := extend_tail p q s i j rfl
    have b := extend_tail p q t i j rfl
    rw [h] at a
    omega
  apply Subtype.ext
  exact Prod.ext (DFunLike.ext _ _ fun j => Fin.ext (eq j).1)
    (DFunLike.ext _ _ fun j => Fin.ext (eq j).2)

lemma good_extend {s : LatticePath (p+k) (q+l)} (h : Good p q s) :
    ∃ t : LatticePath k l, extendPath p q t = s := by
  let f : Fin (k+l+1) → Fin (p+k+(q+l)+1) := fun j => ⟨p+q+j.val,by omega⟩
  have mf : Monotone f := fun i j hij => Nat.add_le_add_left hij _
  have hb (j : Fin (k+l+1)) : p ≤ (s.horizontal (f j)).val ∧ q ≤ (s.vertical (f j)).val := by
    have hv := h.2 (f 0) (by simp [f]) (by simp [f])
    have hr := s.rank (f 0)
    have a := s.horizontal.monotone (mf (Fin.zero_le j))
    have b := s.vertical.monotone (mf (Fin.zero_le j))
    have e : (f 0).val = p+q := by simp [f]
    omega
  let t : LatticePath k l :=
    ⟨(⟨fun j => ⟨(s.horizontal (f j)).val-p,by have := (s.horizontal (f j)).isLt; omega⟩,
        fun _ _ h => Nat.sub_le_sub_right (s.horizontal.monotone (mf h)) _⟩,
      ⟨fun j => ⟨(s.vertical (f j)).val-q,by have := (s.vertical (f j)).isLt; omega⟩,
        fun _ _ h => Nat.sub_le_sub_right (s.vertical.monotone (mf h)) _⟩), by
      intro j
      have r := s.rank (f j)
      have := hb j
      change _ + _ = p+q+j.val at r
      change (s.horizontal (f j)).val-p + ((s.vertical (f j)).val-q) = j.val
      omega⟩
  refine ⟨t, ?_⟩
  have eq (i : Fin (p+k+(q+l)+1)) :
      ((extendPath p q t).horizontal i).val = (s.horizontal i).val ∧
      ((extendPath p q t).vertical i).val = (s.vertical i).val := by
    have r := s.rank i
    have r' := (extendPath p q t).rank i
    by_cases a : i.val ≤ p
    · have := h.1 i a
      have := (extend_good p q t).1 i a
      omega
    by_cases b : i.val ≤ p+q
    · have := h.2 i (by omega) b
      have := (extend_good p q t).2 i (by omega) b
      omega
    let j : Fin (k+l+1) := ⟨i.val-(p+q),by omega⟩
    have hi : i = f j := Fin.ext (by dsimp [f,j]; omega)
    rw [hi]
    rw [hi] at r r'
    have ht := extend_tail p q t (f j) j rfl
    have hj : (t.horizontal j).val = (s.horizontal (f j)).val-p := rfl
    have := hb j
    omega
  apply Subtype.ext
  exact Prod.ext (DFunLike.ext _ _ fun i => Fin.ext (eq i).1)
    (DFunLike.ext _ _ fun i => Fin.ext (eq i).2)

variable {X Y : TopCat.{w}} {m n : ℕ}

def Normal (a : Cochain ℚ X p) : Prop :=
  ∀ {m : ℕ} (θ : ⦋p⦌ ⟶ ⦋m⦌), ¬ Function.Injective θ.toOrderHom → ∀ σ : Simplex X m,
    a (Finsupp.single ((TopCat.toSSet.obj X).map θ.op σ) 1) = 0

def front (s : LatticePath m n) (p : ℕ) (hp : p ≤ m+n) : ⦋p⦌ ⟶ ⦋m⦌ :=
  intervalInclusion 0 p (m+n) (by omega) ≫ SimplexCategory.Hom.mk s.horizontal

def middle (s : LatticePath m n) (p q : ℕ) (hp : p+q ≤ m+n) : ⦋q⦌ ⟶ ⦋n⦌ :=
  intervalInclusion p q (m+n) hp ≫ SimplexCategory.Hom.mk s.vertical

lemma mono_bound (f : Fin (p+1) →o Fin (m+1)) (hf : Function.Injective f)
    (i : Fin (p+1)) : i.val ≤ (f i).val := by
  obtain ⟨i,h⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have a := ih (by omega)
    have b := f.monotone.strictMono_of_injective hf
      (show (⟨i,by omega⟩ : Fin (p+1)) < ⟨i+1,h⟩ from Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt a b)

lemma front_eq (s : LatticePath m n) (hp : p ≤ m+n)
    (hf : Function.Injective (front s p hp).toOrderHom)
    (i : Fin (m+n+1)) (hi : i.val ≤ p) : (s.horizontal i).val = i.val := by
  let j : Fin (p+1) := ⟨i.val,by omega⟩
  have b := mono_bound _ hf j
  change j.val ≤ (s.horizontal ((intervalInclusion 0 p (m+n) (by omega)).toOrderHom j)).val at b
  have e : (intervalInclusion 0 p (m+n) (by omega)).toOrderHom j = i :=
    Fin.ext (Nat.zero_add i.val)
  rw [e] at b
  exact Nat.le_antisymm (by have := s.rank i; omega) b

lemma middle_eq (s : LatticePath m n) (hp : p+q ≤ m+n)
    (hf : Function.Injective (front s p (by omega)).toOrderHom)
    (hg : Function.Injective (middle s p q hp).toOrderHom)
    (i : Fin (m+n+1)) (hi : p ≤ i.val) (hi' : i.val ≤ p+q) :
    (s.vertical i).val = i.val-p := by
  let j : Fin (q+1) := ⟨i.val-p,by omega⟩
  have b := mono_bound _ hg j
  change i.val-p ≤ (s.vertical ((intervalInclusion p q (m+n) hp).toOrderHom j)).val at b
  have e : (intervalInclusion p q (m+n) hp).toOrderHom j = i :=
    Fin.ext (Nat.add_sub_of_le hi)
  rw [e] at b
  let u : Fin (m+n+1) := ⟨p,by omega⟩
  have ha : (s.horizontal u).val = p := front_eq s _ hf u le_rfl
  have hc := s.horizontal.monotone (show u ≤ i from hi)
  have := s.rank i
  omega

def extCup (a : Cochain ℚ X p) (b : Cochain ℚ Y q) :=
  cup ℚ (productSpace X Y) p q (pullback ℚ (firstProjection X Y) p a)
    (pullback ℚ (secondProjection X Y) q b)

lemma pull_single (f : X ⟶ Y) (a : Cochain ℚ Y p) (σ : Simplex X p) :
    pullback ℚ f p a (Finsupp.single σ 1) = a (Finsupp.single (postSimplex f p σ) 1) := by
  change a (((chainMap ℚ ℚ f).f p).hom (Finsupp.single σ 1)) = _
  rw [P202.SingularChains.chainMap_single]
  rfl

lemma front_value (s : LatticePath m n) (a : Cochain ℚ X p) (b : Cochain ℚ Y q)
    (σ : Simplex X m) (τ : Simplex Y n) (h : p+q ≤ m+n) :
    extCup a b (Finsupp.single (interval (shuffleSimplex s σ τ) 0 (p+q) (by omega)) 1) =
      a (Finsupp.single ((TopCat.toSSet.obj X).map (front s p (by omega)).op σ) 1) *
      b (Finsupp.single ((TopCat.toSSet.obj Y).map (middle s p q h).op τ) 1) := by
  have hx : postSimplex (firstProjection X Y) _ (shuffleSimplex s σ τ) =
      (TopCat.toSSet.obj X).map (Quiver.Hom.op (SimplexCategory.Hom.mk s.horizontal : ⦋m+n⦌ ⟶ ⦋m⦌)) σ := by
    apply (simplexEquiv X _).injective
    ext z
    exact congrArg Prod.fst (P202.ShuffleModel.simplex_formula s σ τ z)
  have hy : postSimplex (secondProjection X Y) _ (shuffleSimplex s σ τ) =
      (TopCat.toSSet.obj Y).map (Quiver.Hom.op (SimplexCategory.Hom.mk s.vertical : ⦋m+n⦌ ⟶ ⦋n⦌)) τ := by
    apply (simplexEquiv Y _).injective
    ext z
    exact congrArg Prod.snd (P202.ShuffleModel.simplex_formula s σ τ z)
  rw [extCup, P202.CupProduct.cup_single, one_mul, pull_single, pull_single,
    P202.CupProduct.interval_interval, P202.CupProduct.interval_interval,
    P202.AlexanderWhitney.post_interval, P202.AlexanderWhitney.post_interval, hx, hy]
  simp only [front, middle, Nat.zero_add, interval, op_comp, Functor.map_comp]
  rfl

lemma front_good (t : LatticePath k l) (a : Cochain ℚ X p) (b : Cochain ℚ Y q)
    (σ : Simplex X (p+k)) (τ : Simplex Y (q+l)) :
    extCup a b (Finsupp.single (interval (shuffleSimplex (extendPath p q t) σ τ)
      0 (p+q) (by omega)) 1) =
    a (Finsupp.single (interval σ 0 p (by omega)) 1) *
    b (Finsupp.single (interval τ 0 q (by omega)) 1) := by
  have hf : front (extendPath p q t) p (by omega) = intervalInclusion 0 p (p+k) (by omega) := by
    ext i
    change Fin (p+1) at i
    exact (extend_good p q t).1 ((intervalInclusion 0 p (p+k+(q+l)) (by omega)).toOrderHom i)
      (show 0+i.val ≤ p by omega)
  have hg : middle (extendPath p q t) p q (by omega) = intervalInclusion 0 q (q+l) (by omega) := by
    ext i
    change Fin (q+1) at i
    have e := (extend_good p q t).2
      ((intervalInclusion p q (p+k+(q+l)) (by omega)).toOrderHom i)
      (show p ≤ p+i.val by omega) (show p+i.val ≤ p+q by omega)
    exact e.trans (show p+i.val-p = 0+i.val by omega)
  rw [front_value _ _ _ _ _ (by omega), hf, hg]
  rfl

lemma tail_value (t : LatticePath k l) (σ : Simplex X (p+k)) (τ : Simplex Y (q+l)) :
    interval (shuffleSimplex (extendPath p q t) σ τ) (p+q) (k+l) (by omega) =
    shuffleSimplex t (interval σ p k (by omega)) (interval τ q l (by omega)) := by
  apply (simplexEquiv _ _).injective
  ext z
  rw [P202.AlexanderWhitney.interval_continuous, ContinuousMap.comp_apply,
    P202.ShuffleModel.simplex_formula, P202.ShuffleModel.simplex_formula,
    P202.AlexanderWhitney.interval_continuous, P202.AlexanderWhitney.interval_continuous]
  let u := (intervalInclusion (p+q) (k+l) (p+k+(q+l)) (by omega)).toOrderHom
  let v := (intervalInclusion p k (p+k) (by omega)).toOrderHom
  let w := (intervalInclusion q l (q+l) (by omega)).toOrderHom
  change (simplexEquiv X _ σ ((z.map u).map (extendPath p q t).horizontal),
    simplexEquiv Y _ τ ((z.map u).map (extendPath p q t).vertical)) =
    (simplexEquiv X _ σ ((z.map t.horizontal).map v),
     simplexEquiv Y _ τ ((z.map t.vertical).map w))
  have e : (extendPath p q t).horizontal ∘ u = v ∘ t.horizontal :=
    funext fun i => Fin.ext (extend_tail p q t (u i) i rfl).1
  have d : (extendPath p q t).vertical ∘ u = w ∘ t.vertical :=
    funext fun i => Fin.ext (extend_tail p q t (u i) i rfl).2
  simp only [← Convexity.StdSimplex.map_comp, e, d]

lemma front_bad (s : LatticePath (p+k) (q+l)) {a : Cochain ℚ X p} {b : Cochain ℚ Y q}
    (ha : Normal a) (hb : Normal b) (σ : Simplex X (p+k)) (τ : Simplex Y (q+l))
    (hs : ¬ Good p q s) :
    extCup a b (Finsupp.single (interval (shuffleSimplex s σ τ) 0 (p+q) (by omega)) 1) = 0 := by
  rw [front_value _ _ _ _ _ (by omega)]
  by_cases hf : Function.Injective (front s p (by omega)).toOrderHom
  · have hg : ¬ Function.Injective (middle s p q (by omega)).toOrderHom :=
      fun hg => hs ⟨front_eq s _ hf,middle_eq s _ hf hg⟩
    rw [hb _ hg, mul_zero]
  rw [ha _ hf, zero_mul]

open P202.CapProducts

lemma cap_generator {a : Cochain ℚ X p} {b : Cochain ℚ Y q} (ha : Normal a) (hb : Normal b)
    (σ : Simplex X (p+k)) (τ : Simplex Y (q+l)) :
    capAt ℚ (productSpace X Y) (p+q) _ (k+l) (by omega) (extCup a b)
      (shuffleGenerator ℚ σ τ) =
      ((-1 : ℚ)^(q*k)) • ((a (Finsupp.single (interval σ 0 p (by omega)) 1) *
       b (Finsupp.single (interval τ 0 q (by omega)) 1)) •
       shuffleGenerator ℚ (interval σ p k (by omega)) (interval τ q l (by omega))) := by
  simp only [shuffleGenerator, map_sum, map_zsmul, capAt_single, one_mul, Finset.smul_sum]
  symm
  apply Fintype.sum_of_injective (extendPath p q) (extend_inj p q)
  · intro s hs
    rw [front_bad s ha hb σ τ (fun h => hs (good_extend h)), zero_smul, smul_zero]
  intro t
  rw [front_good, tail_value, extend_sign]
  simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, smul_smul]
  ring_nf

lemma cap_shuffle {a : Cochain ℚ X p} {b : Cochain ℚ Y q} (ha : Normal a) (hb : Normal b)
    (c : Chains ℚ X (p+k)) (d : Chains ℚ Y (q+l)) :
    capAt ℚ (productSpace X Y) (p+q) _ (k+l) (by omega) (extCup a b)
      (shuffleComponent ℚ X Y (p+k) (q+l) (c ⊗ₜ[ℚ] d)) =
    ((-1 : ℚ)^(q*k)) • shuffleComponent ℚ X Y k l
      (capAt ℚ X p _ k rfl a c ⊗ₜ[ℚ] capAt ℚ Y q _ l rfl b d) := by
  let f := (capAt ℚ (productSpace X Y) (p+q) (p+k+(q+l)) (k+l) (by omega)
    (extCup a b)).comp (shuffleComponent ℚ X Y (p+k) (q+l))
  let g := ((-1 : ℚ)^(q*k)) • (shuffleComponent ℚ X Y k l).comp
    (TensorProduct.map (capAt ℚ X p _ k rfl a) (capAt ℚ Y q _ l rfl b))
  suffices f = g from LinearMap.congr_fun this (c ⊗ₜ[ℚ] d)
  apply ((Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X (p+k))).tensorProduct
    (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ Y (q+l)))).ext
  rintro ⟨σ,τ⟩
  simp only [f, g, Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne,
    LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
    P202.ShuffleBoundary.component_basis, capAt_single, one_mul, TensorProduct.smul_tmul_smul, map_smul]
  exact cap_generator ha hb σ τ

open AlgebraicTopology.DoldKan
def normMap (X : TopCat.{w}) : complex ℚ ℚ X ⟶ complex ℚ ℚ X :=
  PInfty (X := simplicialChains ℚ ℚ X)

lemma normalize (a : Cochain ℚ X p) : Normal (a.comp ((normMap X).f p).hom) := by
  intro m θ h σ
  have z := degeneracy_comp_PInfty (simplicialChains ℚ ℚ X) p θ
    (by rw [SimplexCategory.mono_iff_injective]; exact h)
  have e : (normMap X).f p ((Finsupp.lmapDomain ℚ ℚ
      ((TopCat.toSSet.obj X).map θ.op)) (Finsupp.single σ 1)) = 0 :=
    congrArg (fun g => g (Finsupp.single σ 1)) z
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at e
  exact (congrArg a e).trans (map_zero a)

lemma normalized_closed (a : Cochain ℚ X p) (h : delta ℚ X p a = 0) :
    delta ℚ X p (a.comp ((normMap X).f p).hom) = 0 := by
  apply LinearMap.ext
  intro x
  change a ((normMap X).f p ((complex ℚ ℚ X).d (p+1) p x)) = 0
  rw [← ModuleCat.comp_apply, ← Hom.comm, ModuleCat.comp_apply]
  exact LinearMap.congr_fun h _

def primitive (a : Cochain ℚ X (p+1)) : Cochain ℚ X p :=
  a.comp ((homotopyPInftyToId (simplicialChains ℚ ℚ X)).hom p (p+1)).hom

lemma norm_diff (a : Cochain ℚ X (p+1)) (h : delta ℚ X (p+1) a = 0) :
    delta ℚ X p (primitive a) = (a.comp ((normMap X).f (p+1)).hom : Cochain ℚ X (p+1)) - a := by
  let H : _root_.Homotopy (normMap X) (𝟙 _) := homotopyPInftyToId (simplicialChains ℚ ℚ X)
  apply LinearMap.ext
  intro x
  have hz : a ((complex ℚ ℚ X).d (p+1+1) (p+1) (H.hom (p+1) (p+1+1) x)) = 0 :=
    LinearMap.congr_fun h _
  have e := H.comm (p+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at e
  change a (H.hom p (p+1) ((complex ℚ ℚ X).d (p+1) p x)) =
    a ((normMap X).f (p+1) x) - a x
  rw [e]
  have add {M N : ModuleCat.{w} ℚ} (f g : M ⟶ N) (v : M) : (f+g) v = f v + g v := rfl
  rw [add, add, ModuleCat.comp_apply, ModuleCat.comp_apply, id_f, ModuleCat.id_apply]
  change Chains ℚ X (p+1) →ₗ[ℚ] ℚ at a
  have aux (u v : Chains ℚ X (p+1)) (hv : a v = 0) :
      a u = a (u + v + x) - a x := by rw [map_add, map_add, hv, add_zero, add_sub_cancel_right]
  exact aux _ _ hz

open P202.CupProduct (cycleOfCochain cocycleValue_cycleOfCochain cocycleValue_delta
  cocycleValueLinear homologyπ_eq_zero_iff_positive)

lemma normal_exists (u : CupProduct.H ℚ X p) :
    ∃ a : (ordinaryCochains ℚ ℚ X).cycles (p : ℤ), Normal (cocycleValue ℚ X p a) ∧
      (ordinaryCochains ℚ ℚ X).homologyπ _ a = u := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains ℚ ℚ X).homologyπ (p : ℤ))).mp inferInstance u
  cases p with
  | zero =>
    exact ⟨a, fun {_} _ h => (h (fun i j _ => @Subsingleton.elim (Fin 1) _ i j)).elim, rfl⟩
  | succ p =>
    let z := cocycleValue ℚ X (p+1) a
    have hz := cocycleValue_delta ℚ X (p+1) a
    let b := cycleOfCochain ℚ X (p+1) _ (normalized_closed z hz)
    have hb : cocycleValue ℚ X (p+1) b = z.comp ((normMap X).f (p+1)).hom :=
      cocycleValue_cycleOfCochain _ _ _ _ _
    refine ⟨b, hb.symm ▸ normalize z, ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    apply (homologyπ_eq_zero_iff_positive ℚ X p _).mpr
    refine ⟨primitive z, (norm_diff z hz).trans ?_⟩
    change _ = cocycleValueLinear ℚ X (p+1) (b-a)
    rw [map_sub]
    exact congrArg (fun x => x - z) hb.symm

lemma exists_rep (P : Pair.{w}) (n : ℕ) (x : Betti.H P n) :
    ∃ c, Represents P n c x := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinary ℚ ℚ P).homologyπ (n : ℤ))).mp inferInstance x
  obtain ⟨c,hc⟩ := projection_surjective ℚ P n ((ordinary ℚ ℚ P).iCycles _ z)
  refine ⟨(ordinaryNonnegativeIso ℚ ℚ P.space n).hom c, z, ?_, rfl⟩
  rw [Iso.hom_inv_id_apply]
  exact hc

lemma rep_unique {P : Pair.{w}} {c : Chains ℚ P.space n} {x y : Betti.H P n}
    (hx : Represents P n c x) (hy : Represents P n c y) : x = y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [cycles_injective _ _ (hu.symm.trans hv)]

lemma rep_scale {P : Pair.{w}} {c : Chains ℚ P.space n} {x : Betti.H P n}
    (hx : Represents P n c x) (r : ℚ) : Represents P n (r • c) (r • x) := by
  obtain ⟨u,hu,rfl⟩ := hx
  refine ⟨r • u, ?_, map_smul _ _ _⟩
  rw [map_smul, map_smul, map_smul, hu]

lemma rep_cast (P : Pair.{w}) (i : ℤ) (n : ℕ) (h : i = (n : ℤ))
    (z : (ordinary ℚ ℚ P).cycles i) (c : (ordinaryComplex ℚ ℚ P.space).X i)
    (hc : (ordinary ℚ ℚ P).iCycles i z = (projection (ordinaryFunctor ℚ ℚ) P).f i c)
    (d : Chains ℚ P.space n)
    (hd : CapProducts.castOrdinary ℚ h c = (ordinaryNonnegativeIso ℚ ℚ P.space n).inv d) :
    Represents P n d (h ▸ (ordinary ℚ ℚ P).homologyπ i z : Betti.H P n) := by
  subst i
  change c = _ at hd
  exact ⟨z, hd ▸ hc.symm, rfl⟩

lemma cap_rep (A : CapProducts.PairProducts.{0,w} ℚ) (P : Pair.{w}) (h : p+k=n)
    (a : (ordinaryCochains ℚ ℚ P.space).cycles (p : ℤ))
    {c : Chains ℚ P.space n} {x : Betti.H P n} (hx : Represents P n c x) :
    Represents P k (capAt ℚ P.space p n k h (cocycleValue ℚ P.space p a) c)
      ((show (n : ℤ)-p = (k : ℤ) by omega) ▸ A.absolute P p n
        ((ordinaryCochains ℚ ℚ P.space).homologyπ _ a ⊗ₜ[ℚ] x) : Betti.H P k) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨v,hv,e⟩ := A.absolute_represents P p n a z _ hz
  rw [e]
  apply rep_cast P _ _ _ v _ hv
  have b := cap_nonnegative ℚ P.space p n k h (cocycleValue ℚ P.space p a)
    ((ordinaryNonnegativeIso ℚ ℚ P.space n).inv c)
  rw [Iso.inv_hom_id_apply] at b
  exact b

lemma cast_heq (P : Pair.{w}) (i j : ℤ) (e : i = j) (x : Betti.H P i) (y : Betti.H P j)
    (h : (e ▸ x : Betti.H P j) = y) : HEq x y := by
  subst j
  exact heq_of_eq h

end GeoVolumeTwo.Betti.Shuffles

namespace GeoVolumeTwo.Betti
open Shuffles
universe w

theorem capCrossThm : capCross.{w} := by
  intro A R C P Q p q k l a b x y
  obtain ⟨a,ha,rfl⟩ := normal_exists (X := P.space) (p := p) a
  obtain ⟨b,hb,rfl⟩ := normal_exists (X := Q.space) (p := q) b
  obtain ⟨c,hc⟩ := exists_rep P (p+k) x
  obtain ⟨d,hd⟩ := exists_rep Q (q+l) y
  let f := firstProjection P.space Q.space
  let g := secondProjection P.space Q.space
  obtain ⟨u,hu,eu⟩ := (R.ring (productSpace P.space Q.space)).represents p q
    (cyclesMap ((ordinaryCochainFunctor ℚ ℚ).map f.op) (p : ℤ) a)
    (cyclesMap ((ordinaryCochainFunctor ℚ ℚ).map g.op) (q : ℤ) b)
  rw [P202.CupProduct.cocycleValue_pullback, P202.CupProduct.cocycleValue_pullback] at hu
  have h := cap_rep (p := p+q) (k := k+l) A (box P Q).unionPair (by omega) u
    (C.shuffle P Q (p+k) (q+l) c d x y hc hd)
  have e : cocycleValue ℚ (productSpace P.space Q.space) (p+q) u =
      extCup (cocycleValue ℚ P.space p a) (cocycleValue ℚ Q.space q b) := hu
  erw [e, cap_shuffle ha hb] at h
  have h' := rep_scale (C.shuffle P Q k l _ _ _ _
    (cap_rep (p := p) (k := k) A P rfl a hc)
    (cap_rep (p := q) (k := l) A Q rfl b hd)) ((-1 : ℚ)^(q*k))
  rw [P202.CupProduct.hPullback_homologyπ, P202.CupProduct.hPullback_homologyπ, eu]
  exact cast_heq (box P Q).unionPair _ _ (by omega) _ _ (rep_unique h h')

end GeoVolumeTwo.Betti

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum Simplicial
open P202Specs P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs P202Specs.AlexanderWhitney P202Specs.RelativeCupProduct
open P202Specs.ShuffleModel P202Specs.CupProduct
namespace GeoVolumeTwo.Betti.Shuffles
universe w
open AlgebraicTopology AlgebraicTopology.DoldKan
open P202.CapProducts P202.RelativeCupProduct

lemma normalization_natural {C : Type*} [Category* C] [Preadditive C]
    {X Y : SimplicialObject C} (f : X ⟶ Y) (n q : ℕ) :
    f.app (Opposite.op ⦋n⦌) ≫ (homotopyPToId Y q).hom n (n+1) =
      (homotopyPToId X q).hom n (n+1) ≫ f.app (Opposite.op ⦋n+1⦌) := by
  induction q with
  | zero => simp [homotopyPToId]
  | succ q ih =>
    simp only [homotopyPToId, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
      Homotopy.add_hom, Homotopy.compLeft_hom, zero_add, add_zero,
      Preadditive.comp_add, Preadditive.add_comp, ih, ← Category.assoc, P_f_naturality]
    simp only [homotopyHσToZero, Homotopy.nullHomotopy'_hom, ComplexShape.down_Rel,
      dite_eq_left, Category.assoc, hσ'_naturality]

lemma norm_hom_natural {C : Type*} [Category* C] [Preadditive C]
    {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    ((alternatingFaceMapComplex C).map f).f n ≫ (homotopyPInftyToId Y).hom n (n+1) =
    (homotopyPInftyToId X).hom n (n+1) ≫ ((alternatingFaceMapComplex C).map f).f (n+1) := by
  simp only [homotopyPInftyToId_hom, alternatingFaceMapComplex_map_f]
  exact normalization_natural f n (n+1+1)

set_option maxHeartbeats 90000 in
lemma primitive_vanish (P : Pair.{w}) (n : ℕ) (a : Cochain ℚ P.space (n+1))
    (ha : a ∈ vanishingCochains ℚ ℚ P (n+1)) :
    primitive a ∈ vanishingCochains ℚ ℚ P n := by
  let f : simplicialChains ℚ ℚ P.sub ⟶ simplicialChains ℚ ℚ P.space :=
    ((SimplicialObject.whiskering _ _).obj (finsuppFunctor ℚ ℚ)).map (TopCat.toSSet.map P.inclusion)
  have sq : (chainMap ℚ ℚ P.inclusion).f n ≫
      (homotopyPInftyToId (simplicialChains ℚ ℚ P.space)).hom n (n+1) =
      (homotopyPInftyToId (simplicialChains ℚ ℚ P.sub)).hom n (n+1) ≫
        (chainMap ℚ ℚ P.inclusion).f (n+1) := norm_hom_natural f n
  change pullback ℚ P.inclusion n (primitive a) = 0
  change pullback ℚ P.inclusion (n+1) a = 0 at ha
  apply LinearMap.ext
  intro c
  exact (congrArg a (congrArg (fun g => g c) sq)).trans
    (LinearMap.congr_fun ha ((homotopyPInftyToId (simplicialChains ℚ ℚ P.sub)).hom n (n+1) c))

lemma liftVanishing (P : Pair.{w}) (n : ℕ) (a : Cochain ℚ P.space n)
    (ha : a ∈ vanishingCochains ℚ ℚ P n) :
    ∃ b, relativeValueLinear ℚ P n b = a := by
  let b := (ordinaryCochainsEquiv ℚ ℚ P.space n).symm a
  have hb : (restriction ℚ ℚ P).f (n : ℤ) b = 0 := by
    apply (ordinaryCochainsEquiv ℚ ℚ P.sub n).injective
    change ordinaryCochainsEquiv ℚ ℚ P.sub n
      (((ordinaryCochainFunctor ℚ ℚ).map P.inclusion.op).f (n : ℤ) b) = _
    rw [P202.CupProduct.ordinaryCochainsEquiv_pullback, map_zero]
    unfold b
    rw [LinearEquiv.apply_symm_apply]
    exact ha
  obtain ⟨c,hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (P202.CohomologyPairs.short_exact ℚ ℚ P (n : ℤ)).exact b hb
  exact ⟨c,(congrArg (ordinaryCochainsEquiv ℚ ℚ P.space n) hc).trans
    (LinearEquiv.apply_symm_apply _ _)⟩

lemma relative_normal_exists (P : Pair.{w}) (p : ℕ) (u : HC P p) :
    ∃ a : (relativeCochains ℚ ℚ P).cycles (p : ℤ), Normal (relativeCocycleValue ℚ P p a) ∧
      (relativeCochains ℚ ℚ P).homologyπ _ a = u := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℚ ℚ P).homologyπ (p : ℤ))).mp inferInstance u
  cases p with
  | zero => exact ⟨a, fun {_} _ h => (h (fun i j _ => @Subsingleton.elim (Fin 1) _ i j)).elim, rfl⟩
  | succ p =>
    let K := relativeCochains ℚ ℚ P
    let z := relativeCocycleValue ℚ P (p+1) a
    have hv : z ∈ vanishingCochains ℚ ℚ P (p+1) :=
      relativeValue_vanishes ℚ P _ (K.iCycles _ a)
    obtain ⟨c,hc⟩ := liftVanishing P p _ (primitive_vanish P p z hv)
    let y := K.d (p : ℤ) ((p+1 : ℕ) : ℤ) c
    have hy : K.d ((p+1 : ℕ) : ℤ) ((p+1+1 : ℕ) : ℤ) y = 0 :=
      congrArg (fun g => g c) (K.d_comp_d (p : ℤ) ((p+1 : ℕ) : ℤ) ((p+1+1 : ℕ) : ℤ))
    let b := cycleOfElement ℚ K (p+1) y hy
    have hb : K.iCycles _ b = y := iCycles_cycleOfElement ℚ K (p+1) y hy
    have hz : K.homologyπ _ b = 0 := (relative_class_zero_iff ℚ P p b).mpr ⟨c,hb.symm⟩
    refine ⟨b + a, ?_, ?_⟩
    · have he : relativeCocycleValue ℚ P (p+1) b = delta ℚ P.space p (primitive z) := by
        change relativeValueLinear ℚ P (p+1) (K.iCycles _ b) = _
        rw [hb, show y = (relativeCochains ℚ ℚ P).d _ _ c from rfl, relativeValueLinear_d, hc]
      rw [relativeCocycleValue_add, he, norm_diff z (relativeCocycleValue_delta ℚ P (p+1) a)]
      change Normal ((_ - z) + z)
      rw [sub_add_cancel]
      exact normalize z
    · change K.homologyπ _ (b+a) = _
      rw [map_add, hz, zero_add]

open P202Specs.UniversalCoefficientsCohomology
open P202.UniversalCoefficientsCohomology (evaluation_formula cycleClass_eq)

lemma eval_on_cycles (K : ChainComplex (ModuleCat.{w} ℚ) ℤ) (n : ℤ)
    (a : (dualChain ℚ ℚ K).cycles n) (z : K.cycles n) :
    evaluation ℚ ℚ K n ((dualChain ℚ ℚ K).homologyπ n a) (K.homologyπ n z) =
      (show K.X n →ₗ[ℚ] ℚ from (dualChain ℚ ℚ K).iCycles n a) (K.iCycles n z) := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    (((dualChain ℚ ℚ K).sc n).moduleCatCyclesIso.inv)).mp inferInstance a
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((K.sc n).moduleCatCyclesIso.inv)).mp inferInstance z
  have e := evaluation_formula ℚ ℚ K n a z
  rw [cycleClass_eq, cycleClass_eq] at e
  refine e.trans ?_
  have ea := congrArg (fun f => f a) (((dualChain ℚ ℚ K).sc n).moduleCatCyclesIso_inv_iCycles)
  have ez := congrArg (fun f => f z) ((K.sc n).moduleCatCyclesIso_inv_iCycles)
  simp only [ModuleCat.comp_apply] at ea ez
  exact (congrArg₂ (fun (f : K.X n →ₗ[ℚ] ℚ) (v : K.X n) => f v) ea ez).symm

lemma evaluate_rep (P : Pair.{w}) (n : ℕ) (a : (relativeCochains ℚ ℚ P).cycles (n : ℤ))
    {c : Chains ℚ P.space n} {x : Betti.H P n} (h : Represents P n c x) :
    Duality.evaluate P n ((relativeCochains ℚ ℚ P).homologyπ _ a) x = relativeCocycleValue ℚ P n a c := by
  obtain ⟨z,hz,rfl⟩ := h
  refine (eval_on_cycles (ordinary ℚ ℚ P) _ a z).trans ?_
  rw [← hz]
  rfl

lemma eval_sum (D : TwoSubspaces.{w}) (n : ℕ) (u : HC D.unionPair n)
    (a : (sumCochains ℚ D).cycles (n : ℤ))
    (ha : homologyMap (unionComparison ℚ D) (n : ℤ) u = (sumCochains ℚ D).homologyπ _ a)
    (z : (sumQuotient ℚ D).cycles (n : ℤ)) (c : Chains ℚ D.space n)
    (hz : (sumProjection ℚ D).f (n : ℤ) ((ordinaryNonnegativeIso ℚ ℚ D.space n).inv c) =
      (sumQuotient ℚ D).iCycles _ z) :
    Duality.evaluate D.unionPair n u
      (homologyMap (sumToUnion ℚ D) (n : ℤ) ((sumQuotient ℚ D).homologyπ _ z)) =
        sumCocycleValue ℚ D n a c := by
  have t := eval_on_cycles (sumQuotient ℚ D) _ a z
  rw [← ha, ← hz] at t
  refine Eq.trans ?_ t
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℚ ℚ D.unionPair).homologyπ (n : ℤ))).mp inferInstance u
  have h₁ := congrArg (fun g => g z) (homologyπ_naturality (sumToUnion ℚ D) (n : ℤ))
  have h₂ := congrArg (fun g => g b) (homologyπ_naturality (unionComparison ℚ D) (n : ℤ))
  simp only [ModuleCat.comp_apply] at h₁ h₂
  rw [h₁,h₂]
  refine (eval_on_cycles (ordinary ℚ ℚ D.unionPair) _ b _).trans
    (Eq.trans ?_ (eval_on_cycles (sumQuotient ℚ D) _ _ z).symm)
  have h₃ := congrArg (fun g => g z) (cyclesMap_i (sumToUnion ℚ D) (n : ℤ))
  have h₄ := congrArg (fun g => g b) (cyclesMap_i (unionComparison ℚ D) (n : ℤ))
  simp only [ModuleCat.comp_apply] at h₃ h₄
  erw [h₃,h₄]
  rfl

variable {X Y : TopCat.{w}} {p q m n : ℕ}

lemma eval_match {a : Cochain ℚ X p} {b : Cochain ℚ Y q} (ha : Normal a) (hb : Normal b)
    (c : Chains ℚ X p) (d : Chains ℚ Y q) :
    extCup a b (shuffleComponent ℚ X Y p q (c ⊗ₜ[ℚ] d)) = a c * b d := by
  suffices (extCup a b).comp (shuffleComponent ℚ X Y p q) = tensorPairing ℚ a b by
    exact LinearMap.congr_fun this (c ⊗ₜ[ℚ] d)
  apply ((Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X p)).tensorProduct
    (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ Y q))).ext
  rintro ⟨σ,τ⟩
  simp only [Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne,
    LinearMap.comp_apply, P202.ShuffleBoundary.component_basis, shuffleGenerator,
    map_sum, map_zsmul]
  erw [Finset.sum_eq_single (extendPath p q (zeroLeft 0))]
  · rw [extend_sign, P202.ShuffleModel.zeroLeft_sign, mul_zero, pow_zero, one_mul, one_smul]
    have h := front_good (zeroLeft 0) a b σ τ
    simp only [Nat.add_zero, P202.AlexanderWhitney.interval_self] at h
    exact h
  · intro s _ hs
    have he : ¬ Good (k := 0) (l := 0) p q s := by
      intro hg
      obtain ⟨t,rfl⟩ := good_extend hg
      exact hs (congrArg (extendPath p q) (P202.ShuffleModel.zeroLeft_unique 0 t))
    have hz := front_bad s ha hb σ τ he
    simp only [Nat.add_zero, P202.AlexanderWhitney.interval_self] at hz
    rw [hz,smul_zero]
  · simp

lemma eval_other {a : Cochain ℚ X p} {b : Cochain ℚ Y q} (ha : Normal a) (hb : Normal b)
    (c : Chains ℚ X m) (d : Chains ℚ Y n) (h : m+n=p+q) (hne : m ≠ p) :
    extCup a b (ShuffleModel.castChains ℚ h (shuffleComponent ℚ X Y m n (c ⊗ₜ[ℚ] d))) = 0 := by
  suffices (extCup a b).comp ((ShuffleModel.castChains ℚ h).comp (shuffleComponent ℚ X Y m n)) = 0 by
    exact LinearMap.congr_fun this (c ⊗ₜ[ℚ] d)
  apply ((Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ X m)).tensorProduct
    (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ Y n))).ext
  rintro ⟨σ,τ⟩
  simp only [Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne,
    LinearMap.comp_apply, P202.ShuffleBoundary.component_basis, shuffleGenerator,
    map_sum, map_zsmul, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro s _
  have e {r : ℕ} (h : r=p+q) (v : Simplex (productSpace X Y) (r)) :
      ShuffleModel.castChains ℚ h (Finsupp.single v 1) =
        Finsupp.single (interval v 0 (p+q) (by omega)) 1 := by
    subst r
    rw [P202.AlexanderWhitney.interval_self]
    rfl
  rw [e h,front_value _ _ _ _ _ h.ge]
  by_cases hf : Function.Injective (front s p (by omega)).toOrderHom
  · have hg : ¬ Function.Injective (middle s p q h.ge).toOrderHom := by
      intro hg
      have e₁ : p+1 ≤ m+1 := by simpa using Fintype.card_le_of_injective _ hf
      have e₂ : q+1 ≤ n+1 := by simpa using Fintype.card_le_of_injective _ hg
      omega
    rw [hb _ hg,mul_zero,smul_zero]
  rw [ha _ hf,zero_mul,smul_zero]

end GeoVolumeTwo.Betti.Shuffles

namespace GeoVolumeTwo.Betti.Relative
universe w
open Shuffles P202.CapProducts P202.RelativeCupProduct
open CategoryTheory.Limits
variable {X Y : TopCat.{w}} {m n p q : ℕ}
    {K : ChainComplex (ModuleCat.{w} ℚ) ℤ}

def project (π : ordinaryComplex ℚ ℚ X ⟶ K) (n : ℕ) :
    Chains ℚ X n →ₗ[ℚ] K.X (n : ℤ) :=
  (π.f (n : ℤ)).hom.comp (ordinaryNonnegativeIso ℚ ℚ X n).inv.hom

abbrev rel (P : Pair.{w}) := projection (ordinaryFunctor ℚ ℚ) P

lemma project_d (π : ordinaryComplex ℚ ℚ X ⟶ K) (n : ℕ) (c : Chains ℚ X (n+1)) :
    project π n (boundary ℚ ℚ X n c) =
    K.d ((n+1 : ℕ) : ℤ) (n : ℤ) (project π (n+1) c) := by
  refine (congrArg (fun x => π.f (n : ℤ) x) (ordinary_boundary_inv ℚ X n c).symm).trans ?_
  exact congrArg (fun g => g ((ordinaryNonnegativeIso ℚ ℚ X (n+1)).inv c))
    (π.comm ((n+1 : ℕ) : ℤ) (n : ℤ)).symm

lemma project_cast (π : ordinaryComplex ℚ ℚ X ⟶ K) (h : m=n) (c : Chains ℚ X m)
    (hc : project π m c = 0) : project π n (ShuffleModel.castChains ℚ h c) = 0 := by
  subst n
  exact hc

lemma project_map (π : ordinaryComplex ℚ ℚ X ⟶ K) (f : Y ⟶ X)
    (h : (ordinaryFunctor ℚ ℚ).map f ≫ π = 0) (c : Chains ℚ Y n) :
    project π n (((chainMap ℚ ℚ f).f n).hom c) = 0 := by
  change π.f (n : ℤ) ((ordinaryNonnegativeIso ℚ ℚ X n).inv _) = 0
  have e := congrArg (fun g => g c) (P202.CupProduct.ordinary_chainMap_degree ℚ f n)
  simp only [ModuleCat.comp_apply] at e
  refine (congrArg (fun x => π.f (n : ℤ) x) e.symm).trans ?_
  exact congrArg (fun g => g.f (n : ℤ) ((ordinaryNonnegativeIso ℚ ℚ Y n).inv c)) h

lemma project_kernel (P : Pair.{w}) (c : Chains ℚ P.space n)
    (hc : project (rel P) n c = 0) :
    ∃ d : Chains ℚ P.sub n, ((chainMap ℚ ℚ P.inclusion).f n).hom d = c := by
  obtain ⟨d,hd⟩ := (projection_kernel ℚ P (n : ℤ)
    ((ordinaryNonnegativeIso ℚ ℚ P.space n).inv c)).mp hc
  refine ⟨(ordinaryNonnegativeIso ℚ ℚ P.sub n).hom d, ?_⟩
  apply (ModuleCat.mono_iff_injective (ordinaryNonnegativeIso ℚ ℚ P.space n).inv).mp inferInstance
  have e := congrArg (fun g => g ((ordinaryNonnegativeIso ℚ ℚ P.sub n).hom d))
    (P202.CupProduct.ordinary_chainMap_degree ℚ P.inclusion n)
  simp only [ModuleCat.comp_apply, Iso.hom_inv_id_apply] at e
  exact e.symm.trans hd

lemma rep_boundary {P : Pair.{w}} {c : Chains ℚ P.space (n+1)}
    {x : Betti.H P (n+1 : ℕ)} (h : Represents P (n+1) c x) :
    project (rel P) n (boundary ℚ ℚ P.space n c) = 0 := by
  obtain ⟨z,hz,_⟩ := h
  rw [project_d]
  change project (rel P) (n+1) c = _ at hz
  rw [hz]
  exact congrArg (fun g => g z) ((ordinary ℚ ℚ P).iCycles_d ((n+1 : ℕ) : ℤ) (n : ℤ))

def sh (c : Chains ℚ X p) (d : Chains ℚ Y q) : Chains ℚ (productSpace X Y) (p+q) :=
  shuffleComponent ℚ X Y p q (c ⊗ₜ[ℚ] d)

lemma sh_natural {X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    (c : Chains ℚ X p) (d : Chains ℚ Y q) :
    ((chainMap ℚ ℚ (productMap f g)).f (p+q)).hom (sh c d) =
    sh (((chainMap ℚ ℚ f).f p).hom c) (((chainMap ℚ ℚ g).f q).hom d) :=
  LinearMap.congr_fun (P202.ShuffleModel.component_natural ℚ f g p q) (c ⊗ₜ[ℚ] d)

lemma sum_zero_left (D : TwoSubspaces.{w}) :
    inclusion (ordinaryFunctor ℚ ℚ) D.leftPair ≫ sumProjection ℚ D = 0 := by
  have e := cokernel.condition (sumInclusion ℚ D)
  rw [sumInclusion] at e
  rw [← biprod.inl_desc (inclusion (ordinaryFunctor ℚ ℚ) D.leftPair)
    (inclusion (ordinaryFunctor ℚ ℚ) D.rightPair), Category.assoc]
  exact (congrArg (fun g => biprod.inl ≫ g) e).trans (comp_zero)

lemma sum_zero_right (D : TwoSubspaces.{w}) :
    inclusion (ordinaryFunctor ℚ ℚ) D.rightPair ≫ sumProjection ℚ D = 0 := by
  have e := cokernel.condition (sumInclusion ℚ D)
  rw [sumInclusion] at e
  rw [← biprod.inr_desc (inclusion (ordinaryFunctor ℚ ℚ) D.leftPair)
    (inclusion (ordinaryFunctor ℚ ℚ) D.rightPair), Category.assoc]
  exact (congrArg (fun g => biprod.inr ≫ g) e).trans (comp_zero)

abbrev boxProj (P Q : Pair.{w}) : ordinaryComplex ℚ ℚ (productSpace P.space Q.space) ⟶ sumQuotient ℚ (box P Q) := sumProjection ℚ (box P Q)

lemma sh_left {P Q : Pair.{w}} {c : Chains ℚ P.space p} (d : Chains ℚ Q.space q)
    (hc : project (rel P) p c = 0) : project (boxProj P Q) (p+q) (sh c d) = 0 := by
  obtain ⟨u,rfl⟩ := project_kernel P c hc
  let f : productSpace P.sub Q.space ⟶ (box P Q).leftPair.sub :=
    TopCat.ofHom ⟨fun x => ⟨(x.1.val,x.2),x.1.property⟩,
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
  have hf : productMap P.inclusion (𝟙 Q.space) = f ≫ (box P Q).leftPair.inclusion := rfl
  have hz : (ordinaryFunctor ℚ ℚ).map (productMap P.inclusion (𝟙 Q.space)) ≫ boxProj P Q = 0 := by
    rw [hf, Functor.map_comp, Category.assoc]
    exact (congrArg (fun g => (ordinaryFunctor ℚ ℚ).map f ≫ g)
      (sum_zero_left (box P Q))).trans comp_zero
  have e := sh_natural P.inclusion (𝟙 Q.space) u d
  have ei : ((chainMap ℚ ℚ (𝟙 Q.space)).f q).hom d = d := by
    rw [chainMap, CategoryTheory.Functor.map_id]
    rfl
  rw [ei] at e
  rw [← e]
  exact project_map _ _ hz _

lemma sh_right {P Q : Pair.{w}} (c : Chains ℚ P.space p) {d : Chains ℚ Q.space q}
    (hd : project (rel Q) q d = 0) : project (boxProj P Q) (p+q) (sh c d) = 0 := by
  obtain ⟨u,rfl⟩ := project_kernel Q d hd
  let f : productSpace P.space Q.sub ⟶ (box P Q).rightPair.sub :=
    TopCat.ofHom ⟨fun x => ⟨(x.1,x.2.val),x.2.property⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hf : productMap (𝟙 P.space) Q.inclusion = f ≫ (box P Q).rightPair.inclusion := rfl
  have hz : (ordinaryFunctor ℚ ℚ).map (productMap (𝟙 P.space) Q.inclusion) ≫ boxProj P Q = 0 := by
    rw [hf, Functor.map_comp, Category.assoc]
    exact (congrArg (fun g => (ordinaryFunctor ℚ ℚ).map f ≫ g)
      (sum_zero_right (box P Q))).trans comp_zero
  have e := sh_natural (𝟙 P.space) Q.inclusion c u
  have ei : ((chainMap ℚ ℚ (𝟙 P.space)).f p).hom c = c := by
    rw [chainMap, CategoryTheory.Functor.map_id]
    rfl
  rw [ei] at e
  rw [← e]
  exact project_map _ _ hz _

def Closed (π : ordinaryComplex ℚ ℚ X ⟶ K) (c : Chains ℚ X n) : Prop :=
  ∀ r (h : n=r+1), project π r (boundary ℚ ℚ X r (ShuffleModel.castChains ℚ h c)) = 0

lemma closed_of_rep {P : Pair.{w}} {c : Chains ℚ P.space n} {x : Betti.H P n}
    (h : Represents P n c x) : Closed (rel P) c := by
  rintro r rfl
  exact rep_boundary h

lemma sh_closed {P Q : Pair.{w}} {c : Chains ℚ P.space p} {d : Chains ℚ Q.space q}
    (hc : Closed (rel P) c) (hd : Closed (rel Q) d) : Closed (boxProj P Q) (sh c d) := by
  intro r h
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      have er : r = q := by omega
      subst r
      unfold sh
      rw [P202.EilenbergZilber.boundary_shuffle_zero_left]
      exact project_cast _ _ _ (sh_right (P := P) (Q := Q) c (d := boundary ℚ ℚ Q.space q d) (hd q rfl))
  | succ p =>
    cases q with
    | zero =>
      have er : r = p := by omega
      subst r
      change project _ _ (boundary _ _ _ _ (shuffleComponent ℚ _ _ (p+1) 0 (c ⊗ₜ[ℚ] d))) = _
      rw [P202.EilenbergZilber.boundary_shuffle_zero_right]
      exact sh_left (P := P) (Q := Q) (c := boundary ℚ ℚ P.space p c) d (hc p rfl)
    | succ q =>
      have er : r = p+q+1 := by omega
      subst r
      unfold sh
      rw [P202.EilenbergZilber.boundary_shuffle_positive, map_add, map_zsmul]
      have h₁ := sh_left (P := P) (Q := Q) (c := boundary ℚ ℚ P.space p c) d (hc p rfl)
      have h₂ := sh_right (P := P) (Q := Q) c (d := boundary ℚ ℚ Q.space q d) (hd q rfl)
      erw [project_cast _ _ _ h₁, project_cast _ _ _ h₂, smul_zero, zero_add]

lemma cycle_exists (π : ordinaryComplex ℚ ℚ X ⟶ K)
    (hn : Subsingleton (K.X (-1))) (c : Chains ℚ X n) (hc : Closed π c) :
    ∃ z : K.cycles (n : ℤ), project π n c = K.iCycles _ z := by
  have hz : K.d (n : ℤ) (n-1) (project π n c) = 0 := by
    cases n with
    | zero =>
      change K.d 0 (-1) _ = 0
      exact Subsingleton.elim _ _
    | succ n =>
      rw [show ((n+1 : ℕ) : ℤ)-1 = n by omega, ← project_d]
      exact hc n rfl
  exact ⟨chainCycle _ _ _ hz,(chainCycle_i _ _ _ hz).symm⟩

lemma union_rep (D : TwoSubspaces.{w}) (c : Chains ℚ D.space n)
    (z : (sumQuotient ℚ D).cycles (n : ℤ))
    (hz : project (sumProjection ℚ D) n c = (sumQuotient ℚ D).iCycles _ z) :
    Represents D.unionPair n c
      (homologyMap (sumToUnion ℚ D) (n : ℤ) ((sumQuotient ℚ D).homologyπ _ z)) := by
  refine ⟨cyclesMap (sumToUnion ℚ D) _ z, ?_,
    (congrArg (fun g => g z) (homologyπ_naturality (sumToUnion ℚ D) (n : ℤ))).symm⟩
  have e : sumProjection ℚ D ≫ sumToUnion ℚ D = rel D.unionPair := cokernel.π_desc _ _ _
  refine (congrArg (fun g => g.f (n : ℤ) ((ordinaryNonnegativeIso ℚ ℚ D.space n).inv c))
    e.symm).trans ?_
  exact (congrArg (fun x => (sumToUnion ℚ D).f (n : ℤ) x) hz).trans
    (congrArg (fun g => g z) (cyclesMap_i (sumToUnion ℚ D) (n : ℤ))).symm

lemma sum_pairing (D : TwoSubspaces.{w}) (u : HC D.unionPair n)
    (a : (sumCochains ℚ D).cycles (n : ℤ))
    (ha : homologyMap (unionComparison ℚ D) (n : ℤ) u = (sumCochains ℚ D).homologyπ _ a)
    (c : Chains ℚ D.space n) (hc : Closed (sumProjection ℚ D) c)
    (x : Betti.H D.unionPair n) (hx : Represents D.unionPair n c x) :
    Duality.evaluate D.unionPair n u x = sumCocycleValue ℚ D n a c := by
  obtain ⟨z,hz⟩ := cycle_exists (sumProjection ℚ D)
    (ModuleCat.subsingleton_of_isZero (sumQuotient_negative ℚ D _ (by decide))) c hc
  rw [rep_unique hx (union_rep D c z hz)]
  exact eval_sum D n u a ha z c hz

lemma cast_closed (π : ordinaryComplex ℚ ℚ X ⟶ K) (e : m=n) {c : Chains ℚ X m}
    (h : Closed π c) : Closed π (ShuffleModel.castChains ℚ e c) := by
  subst n
  exact h

lemma shuffle_rep_cast (C : Cross.{w}) (P Q : Pair.{w}) (h : p+q=n)
    (c : Chains ℚ P.space p) (d : Chains ℚ Q.space q) (x : Betti.H P p) (y : Betti.H Q q)
    (hx : Represents P p c x) (hy : Represents Q q d y) :
    Represents (box P Q).unionPair n (ShuffleModel.castChains ℚ h (sh c d))
      (C.hom P Q n (DirectSum.lof ℚ _ _ (⟨(p,q),h⟩ : Diagonal n) (x ⊗ₜ[ℚ] y))) := by
  subst n
  exact C.shuffle P Q _ _ _ _ _ _ hx hy

lemma cup_rep (C : RelativeCup.{w}) (P Q : Pair.{w}) (h : Excisive (box P Q))
    (a : (relativeCochains ℚ ℚ P).cycles (p : ℤ))
    (b : (relativeCochains ℚ ℚ Q).cycles (q : ℤ)) :
    ∃ z : (sumCochains ℚ (box P Q)).cycles ((p+q : ℕ) : ℤ),
      sumCocycleValue ℚ (box P Q) (p+q) z =
        extCup (relativeCocycleValue ℚ P p a) (relativeCocycleValue ℚ Q q b) ∧
      homologyMap (unionComparison ℚ (box P Q)) ((p+q : ℕ) : ℤ)
        (C.cup (box P Q) h p q
          (pull (first P Q) p ((relativeCochains ℚ ℚ P).homologyπ _ a))
          (pull (second P Q) q ((relativeCochains ℚ ℚ Q).homologyπ _ b))) =
        (sumCochains ℚ (box P Q)).homologyπ _ z := by
  let f := (relativeCochainFunctor ℚ ℚ).map (first P Q).op
  let g := (relativeCochainFunctor ℚ ℚ).map (second P Q).op
  obtain ⟨z,hz,ez⟩ := C.represents (box P Q) h p q
    (cyclesMap f (p : ℤ) a) (cyclesMap g (q : ℤ) b)
  refine ⟨z, ?_, ?_⟩
  · unfold f g at hz
    rw [relativeCocycleValue_pullback, relativeCocycleValue_pullback] at hz
    exact hz
  · have hf : pull (first P Q) p ((relativeCochains ℚ ℚ P).homologyπ _ a) =
        (relativeCochains ℚ ℚ (box P Q).leftPair).homologyπ _ (cyclesMap f (p : ℤ) a) :=
      congrArg (fun k => k a) (homologyπ_naturality f (p : ℤ))
    have hg : pull (second P Q) q ((relativeCochains ℚ ℚ Q).homologyπ _ b) =
        (relativeCochains ℚ ℚ (box P Q).rightPair).homologyπ _ (cyclesMap g (q : ℤ) b) :=
      congrArg (fun k => k b) (homologyπ_naturality g (q : ℤ))
    rw [hf,hg]
    exact ez

theorem relativeKunneth_of_cross (C : Cross.{w}) : relativeKunneth.{w} := by
  refine ⟨⟨C⟩, ?_⟩
  intro R P Q hp hq h n
  refine ⟨Duality.polyhedralEquiv C P Q hp hq n, ?_⟩
  intro p q hpq a b
  subst n
  obtain ⟨a,ha,rfl⟩ := relative_normal_exists P p a
  obtain ⟨b,hb,rfl⟩ := relative_normal_exists Q q b
  obtain ⟨z,hz,ez⟩ := cup_rep (p := p) (q := q) R P Q h a b
  refine Duality.cohomologyEquiv_eq C P Q
    (Duality.finiteHomology_of_polyhedral P hp) (Duality.finiteHomology_of_polyhedral Q hq)
    h (p+q) ⟨(p,q),rfl⟩ _ _ _ ?_ ?_
  · intro x y
    obtain ⟨c,hc⟩ := exists_rep P p x
    obtain ⟨d,hd⟩ := exists_rep Q q y
    refine (sum_pairing (box P Q) _ z ez (sh c d) (sh_closed (closed_of_rep hc) (closed_of_rep hd))
      _ (C.shuffle P Q p q c d x y hc hd)).trans ?_
    rw [hz]
    exact (eval_match ha hb c d).trans (congrArg₂ (· * ·)
      (evaluate_rep P p a hc).symm (evaluate_rep Q q b hd).symm)
  · rintro ⟨⟨m,n⟩,e⟩ hne x y
    change m+n=p+q at e
    have hm : m ≠ p := by
      intro he
      apply hne
      exact Subtype.ext (Prod.ext he (show n=q by omega))
    obtain ⟨c,hc⟩ := exists_rep P m x
    obtain ⟨d,hd⟩ := exists_rep Q n y
    refine (sum_pairing (box P Q) _ z ez _ (cast_closed (boxProj P Q) e
      (sh_closed (closed_of_rep hc) (closed_of_rep hd))) _
      (shuffle_rep_cast C P Q e c d x y hc hd)).trans ?_
    rw [hz]
    exact eval_other ha hb c d e hm
end GeoVolumeTwo.Betti.Relative

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum Simplicial
open P202Specs P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs P202Specs.AlexanderWhitney P202Specs.RelativeCupProduct
open P202Specs.ShuffleModel P202Specs.CupProduct
namespace GeoVolumeTwo.Betti.Relative
universe w
open Shuffles P202.CapProducts P202.RelativeCupProduct
open CategoryTheory.Limits
variable {X Y : TopCat.{w}} {m n p q : ℕ}
    {K : ChainComplex (ModuleCat.{w} ℚ) ℤ}

def classMap (K : ChainComplex (ModuleCat.{w} ℚ) ℤ) (i : ℤ) :
    K.X i →ₗ[ℚ] K.homology i :=
  (K.homologyπ i).hom.comp (K.iCycles i).hom.leftInverse

lemma classMap_i (i : ℤ) (z : K.cycles i) :
    classMap K i (K.iCycles i z) = K.homologyπ i z := by
  have e := LinearMap.leftInverse_apply_of_inj (f := (K.iCycles i).hom)
    (LinearMap.ker_eq_bot.mpr (cycles_injective K i)) z
  exact congrArg (fun t => K.homologyπ i t) e

def cls (π : ordinaryComplex ℚ ℚ X ⟶ K) (n : ℕ) :=
  (classMap K (n : ℤ)).comp (project π n)

lemma cls_boundary (π : ordinaryComplex ℚ ℚ X ⟶ K) (c : Chains ℚ X (n+1)) :
    cls π n (boundary ℚ ℚ X n c) = 0 := by
  rw [cls,LinearMap.comp_apply,project_d]
  let u := project π (n+1) c
  have h : K.d (n : ℤ) (n-1) (K.d ((n+1 : ℕ) : ℤ) n u) = 0 :=
    congrArg (fun g => g u) (K.d_comp_d ((n+1 : ℕ) : ℤ) n (n-1))
  let z := chainCycle K _ _ h
  have e : K.iCycles _ z = K.d ((n+1 : ℕ) : ℤ) n u := chainCycle_i _ _ _ _
  rw [← show K.iCycles _ z = K.d ((n+1 : ℕ) : ℤ) n (project π (n+1) c) from e,classMap_i]
  exact (chain_class_zero_iff _ _ _).mpr ⟨u,e.symm⟩

lemma cls_zero (π : ordinaryComplex ℚ ℚ X ⟶ K) {c : Chains ℚ X n}
    (h : project π n c = 0) : cls π n c = 0 := by
  rw [cls,LinearMap.comp_apply,h,map_zero]

lemma cls_rep {P : Pair.{w}} {c : Chains ℚ P.space n} {x : Betti.H P n}
    (h : Represents P n c x) : cls (rel P) n c = x := by
  obtain ⟨z,hz,rfl⟩ := h
  change project (rel P) n c = _ at hz
  rw [cls,LinearMap.comp_apply,hz,classMap_i]

lemma rel_neg (P : Pair.{w}) : Subsingleton ((ordinary ℚ ℚ P).X (-1)) :=
  ModuleCat.subsingleton_of_isZero (P202.RelativeSingularChains.ordinary_negative ℚ ℚ P (-1) (by decide)).1

lemma rep_cls {P : Pair.{w}} {c : Chains ℚ P.space n} (hc : Closed (rel P) c) :
    Represents P n c (cls (rel P) n c) := by
  obtain ⟨z,hz⟩ := cycle_exists _ (rel_neg P) _ hc
  exact ⟨z,hz,(cls_rep (P := P) (c := c) ⟨z,hz,rfl⟩).symm⟩

lemma lift_project (π : ordinaryComplex ℚ ℚ X ⟶ K) (hs : Function.Surjective (π.f (n : ℤ))) :
    Function.Surjective (project π n) := by
  intro x
  obtain ⟨y,rfl⟩ := hs x
  refine ⟨(ordinaryNonnegativeIso ℚ ℚ X n).hom y, ?_⟩
  change π.f _ ((ordinaryNonnegativeIso ℚ ℚ X n).inv _) = _
  rw [Iso.hom_inv_id_apply]

lemma bound_of_zero (π : ordinaryComplex ℚ ℚ X ⟶ K)
    (hs : Function.Surjective (π.f ((n+1 : ℕ) : ℤ))) (hn : Subsingleton (K.X (-1)))
    {c : Chains ℚ X n} (hc : Closed π c) (hz : cls π n c = 0) :
    ∃ u : Chains ℚ X (n+1), project π n (c - (show Chains ℚ X n from boundary ℚ ℚ X n u)) = 0 := by
  obtain ⟨z,e⟩ := cycle_exists π hn c hc
  rw [cls,LinearMap.comp_apply,e,classMap_i] at hz
  obtain ⟨v,hv⟩ := (chain_class_zero_iff _ _ _).mp hz
  obtain ⟨u,hu⟩ := lift_project (n := n+1) π hs v
  refine ⟨u, ?_⟩
  rw [map_sub,sub_eq_zero,e,project_d,hu]
  exact hv.symm

variable {P Q : Pair.{w}}

def chooseLift {A B : Type w} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (f : A →ₗ[ℚ] B) (h : Function.Surjective f) :=
  (f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)).choose

lemma lift_eq {A B : Type w} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (f : A →ₗ[ℚ] B) (h : Function.Surjective f) (x : B) : f (chooseLift f h x) = x :=
  LinearMap.congr_fun (f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)).choose_spec x

def reprChain (P : Pair.{w}) (n : ℕ) : Betti.H P n →ₗ[ℚ] Chains ℚ P.space n :=
  (chooseLift (project (rel P) n) (lift_project _ (projection_surjective ℚ P _))).comp
    (((ordinary ℚ ℚ P).iCycles (n : ℤ)).hom.comp
      (chooseLift ((ordinary ℚ ℚ P).homologyπ (n : ℤ)).hom
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)))

lemma repr_spec (P : Pair.{w}) (n : ℕ) (x : Betti.H P n) :
    Represents P n (reprChain P n x) x := by
  unfold reprChain
  simp only [LinearMap.comp_apply]
  refine ⟨_,lift_eq (project (rel P) n) _ _,lift_eq ((ordinary ℚ ℚ P).homologyπ (n : ℤ)).hom _ _⟩

lemma cls_cast (π : ordinaryComplex ℚ ℚ X ⟶ K) (h : m=n) (c : Chains ℚ X m) :
    cls π n (ShuffleModel.castChains ℚ h c) = 0 ↔ cls π m c = 0 := by
  subst n
  rfl

lemma sh_bd_left (c : Chains ℚ P.space (p+1)) {d : Chains ℚ Q.space q}
    (hd : Closed (rel Q) d) :
    cls (boxProj P Q) (p+q) (sh (boundary ℚ ℚ P.space p c) d) = 0 := by
  cases q with
  | zero =>
    have e := cls_boundary (n := p) (boxProj P Q) (sh (p := p+1) (q := 0) c d)
    unfold sh at e
    rw [P202.EilenbergZilber.boundary_shuffle_zero_right] at e
    exact e
  | succ q =>
    have e := cls_boundary (n := p+q+1) (boxProj P Q)
      (ShuffleModel.castChains ℚ (by omega : (p+1)+(q+1)=p+q+1+1) (sh c d))
    unfold sh at e
    rw [P202.EilenbergZilber.boundary_shuffle_positive,map_add,map_zsmul] at e
    have h := sh_right (P := P) (Q := Q) c (d := boundary ℚ ℚ Q.space q d) (hd q rfl)
    erw [cls_zero _ (project_cast _ _ _ h),smul_zero,add_zero] at e
    exact (cls_cast _ _ _).mp e

lemma sh_bd_right {c : Chains ℚ P.space p} (d : Chains ℚ Q.space (q+1))
    (hc : Closed (rel P) c) :
    cls (boxProj P Q) (p+q) (sh c (boundary ℚ ℚ Q.space q d)) = 0 := by
  cases p with
  | zero =>
    have e := cls_boundary (n := q) (boxProj P Q)
      (ShuffleModel.castChains ℚ (Nat.zero_add _) (sh c d))
    unfold sh at e
    rw [P202.EilenbergZilber.boundary_shuffle_zero_left] at e
    exact (cls_cast _ _ _).mp e
  | succ p =>
    have e := cls_boundary (n := p+q+1) (boxProj P Q)
      (ShuffleModel.castChains ℚ (by omega : (p+1)+(q+1)=p+q+1+1) (sh c d))
    unfold sh at e
    rw [P202.EilenbergZilber.boundary_shuffle_positive,map_add,map_zsmul] at e
    have h := sh_left (P := P) (Q := Q) (c := boundary ℚ ℚ P.space p c) d (hc p rfl)
    erw [cls_zero _ (project_cast _ _ _ h),zero_add] at e
    rcases Nat.even_or_odd (p+1) with he|he
    · rw [he.neg_one_pow,one_smul] at e
      exact (cls_cast _ _ _).mp e
    · rw [he.neg_one_pow,neg_one_smul,neg_eq_zero] at e
      exact (cls_cast _ _ _).mp e

lemma congr_rep {A : Type w} [AddCommGroup A] [Module ℚ A]
    (f : Chains ℚ P.space n →ₗ[ℚ] A)
    (h₀ : ∀ c, project (rel P) n c = 0 → f c = 0)
    (h₁ : ∀ u, f (boundary ℚ ℚ P.space n u) = 0)
    {c d : Chains ℚ P.space n} {x : Betti.H P n}
    (hc : Represents P n c x) (hd : Represents P n d x) : f c = f d := by
  have h : Closed (rel P) (c-d) := by
    intro r e
    rw [map_sub,map_sub,map_sub,closed_of_rep hc r e,closed_of_rep hd r e,sub_zero]
  obtain ⟨u,hu⟩ := bound_of_zero (rel P) (projection_surjective ℚ P _) (rel_neg P) h
    (by rw [map_sub,cls_rep hc,cls_rep hd,sub_self])
  have e := h₀ _ hu
  rw [map_sub,map_sub,h₁,sub_zero,sub_eq_zero] at e
  exact e

def sc (P Q : Pair.{w}) (p q : ℕ) :=
  (cls (boxProj P Q) (p+q)).comp (shuffleComponent ℚ P.space Q.space p q)

lemma sc_rep {c : Chains ℚ P.space p} {d : Chains ℚ Q.space q}
    {x : Betti.H P p} {y : Betti.H Q q}
    (hc : Represents P p c x) (hd : Represents Q q d y) :
    sc P Q p q (c ⊗ₜ[ℚ] d) =
    sc P Q p q (reprChain P p x ⊗ₜ[ℚ] reprChain Q q y) := by
  refine Eq.trans (b := sc P Q p q (reprChain P p x ⊗ₜ[ℚ] d)) ?_ ?_
  · exact congr_rep ((TensorProduct.curry (sc P Q p q)).flip d)
      (fun _ h => cls_zero _ (sh_left (Q := Q) d h))
      (fun u => sh_bd_left u (closed_of_rep hd)) hc (repr_spec _ _ _)
  · exact congr_rep (TensorProduct.curry (sc P Q p q) (reprChain P p x))
      (fun _ h => cls_zero _ (sh_right (P := P) _ h))
      (fun u => sh_bd_right u (closed_of_rep (repr_spec P p x))) hd (repr_spec _ _ _)


abbrev SumH (P Q : Pair.{w}) (n : ℕ) := (sumQuotient ℚ (box P Q)).homology (n : ℤ)

def sumCross (P Q : Pair.{w}) (n : ℕ) : HDiag P Q n →ₗ[ℚ] SumH P Q n :=
  DirectSum.toModule ℚ _ _ fun i =>
    (cls (boxProj P Q) n).comp ((ShuffleModel.castChains ℚ i.property).comp
      ((shuffleComponent ℚ P.space Q.space i.val.1 i.val.2).comp
        (TensorProduct.map (reprChain P i.val.1) (reprChain Q i.val.2))))

lemma sumCross_rep {c : Chains ℚ P.space p} {d : Chains ℚ Q.space q}
    {x : Betti.H P p} {y : Betti.H Q q}
    (hc : Represents P p c x) (hd : Represents Q q d y) :
    sumCross P Q (p+q) (DirectSum.lof ℚ _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q)) (x ⊗ₜ[ℚ] y)) =
      cls (boxProj P Q) (p+q) (sh c d) := by
  rw [sumCross,DirectSum.toModule_lof]
  exact (sc_rep hc hd).symm

def unionCross (P Q : Pair.{w}) (n : ℕ) : HDiag P Q n →ₗ[ℚ] Betti.H (box P Q).unionPair n :=
  (homologyMap (sumToUnion ℚ (box P Q)) (n : ℤ)).hom.comp (sumCross P Q n)

lemma unionCross_rep {c : Chains ℚ P.space p} {d : Chains ℚ Q.space q}
    {x : Betti.H P p} {y : Betti.H Q q}
    (hc : Represents P p c x) (hd : Represents Q q d y) :
    Represents (box P Q).unionPair (p+q) (sh c d)
      (unionCross P Q (p+q) (DirectSum.lof ℚ _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q)) (x ⊗ₜ[ℚ] y))) := by
  obtain ⟨z,hz⟩ := cycle_exists _ (ModuleCat.subsingleton_of_isZero
    (sumQuotient_negative ℚ (box P Q) _ (by decide))) _
    (sh_closed (closed_of_rep hc) (closed_of_rep hd))
  rw [unionCross,LinearMap.comp_apply,sumCross_rep hc hd,cls,LinearMap.comp_apply,hz,classMap_i]
  exact union_rep _ _ _ hz

lemma rep_push (f : P ⟶ Q) {c : Chains ℚ P.space n} {x : Betti.H P n}
    (hc : Represents P n c x) :
    Represents Q n (((chainMap ℚ ℚ f.map).f n).hom c) (push f n x) := by
  obtain ⟨z,hz,rfl⟩ := hc
  let g := relativeMap (ordinaryFunctor ℚ ℚ) f
  refine ⟨cyclesMap g _ z, ?_, (congrArg (fun k => k z) (homologyπ_naturality g (n : ℤ))).symm⟩
  have e := congrArg (fun k => k c) (P202.CupProduct.ordinary_chainMap_degree ℚ f.map n)
  simp only [ModuleCat.comp_apply] at e
  refine (congrArg (fun t => (rel Q).f (n : ℤ) t) e.symm).trans ?_
  refine (congrArg (fun k => k.f (n : ℤ) ((ordinaryNonnegativeIso ℚ ℚ P.space n).inv c))
    (projection_map (ordinaryFunctor ℚ ℚ) f).symm).trans ?_
  exact (congrArg (fun t => g.f (n : ℤ) t) hz).trans
    (congrArg (fun k => k z) (cyclesMap_i g (n : ℤ))).symm

end GeoVolumeTwo.Betti.Relative

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum Simplicial
open P202Specs P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs P202Specs.AlexanderWhitney P202Specs.RelativeCupProduct
open P202Specs.ShuffleModel P202Specs.CupProduct
namespace GeoVolumeTwo.Betti.Relative
universe w
open Shuffles P202.CapProducts P202.RelativeCupProduct
open CategoryTheory.Limits
variable {X Y : TopCat.{w}} {m n p q : ℕ}
    {K : ChainComplex (ModuleCat.{w} ℚ) ℤ}
variable {P Q : Pair.{w}}
lemma unionCross_natural {P' Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q') (n : ℕ) :
    (push (boxMap f g) n).comp (unionCross P Q n) =
    (unionCross P' Q' n).comp (DirectSum.lmap (fun i : Diagonal n =>
      TensorProduct.map (push f i.val.1) (push g i.val.2))) := by
  apply DirectSum.linearMap_ext
  rintro ⟨⟨p,q⟩,rfl⟩
  apply TensorProduct.ext'
  intro x y
  change push (boxMap f g) (p+q) (unionCross P Q _ _) = unionCross P' Q' (p+q) (DirectSum.lmap _ (DirectSum.lof _ _ _ _ _))
  rw [DirectSum.lmap_lof,TensorProduct.map_tmul]
  obtain ⟨c,hc⟩ := exists_rep P p x
  obtain ⟨d,hd⟩ := exists_rep Q q y
  have h := rep_push (boxMap f g) (unionCross_rep hc hd)
  unfold boxMap at h
  erw [sh_natural] at h
  exact rep_unique (P := (box P' Q').unionPair) h (unionCross_rep (rep_push f hc) (rep_push g hd))

theorem kunneth_of_bijective (hb : ∀ (P Q : Pair.{w}), Excisive (box P Q) →
    ∀ n, Function.Bijective (sumCross P Q n)) : relativeKunneth.{w} := by
  refine relativeKunneth_of_cross ⟨unionCross, ?_, fun _ _ _ _ _ _ _ _ => unionCross_rep,
    fun f g n x => LinearMap.congr_fun (unionCross_natural f g n) x⟩
  intro P Q h n
  have := h.1
  let k := homologyMap (sumToUnion ℚ (box P Q)) (n : ℤ)
  have hk : Function.Bijective k :=
    ⟨(ModuleCat.mono_iff_injective k).mp inferInstance, (ModuleCat.epi_iff_surjective k).mp inferInstance⟩
  exact hk.comp (hb P Q h n)

lemma test_coordinates (R : RelativeCup.{w}) (h : Excisive (box P Q))
    (a : HC P p) (b : HC Q q) (L : Module.Dual ℚ (Betti.H P p ⊗[ℚ] Betti.H Q q))
    (hl : ∀ x y, L (x ⊗ₜ[ℚ] y) = Duality.evaluate P p a x * Duality.evaluate Q q b y) :
    L.comp (DirectSum.component ℚ _ _ (⟨(p,q),rfl⟩ : Diagonal (p+q))) =
    (Duality.evaluate (box P Q).unionPair (p+q)
      (R.cup (box P Q) h p q (pull (first P Q) p a) (pull (second P Q) q b))).comp
        (unionCross P Q (p+q)) := by
  obtain ⟨a,ha,rfl⟩ := relative_normal_exists P p a
  obtain ⟨b,hb,rfl⟩ := relative_normal_exists Q q b
  obtain ⟨z,hz,ez⟩ := cup_rep (p := p) (q := q) R P Q h a b
  symm
  apply DirectSum.linearMap_ext
  intro j
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply,DirectSum.component.of]
  split
  · rename_i e
    subst j
    obtain ⟨c,hc⟩ := exists_rep P p x
    obtain ⟨d,hd⟩ := exists_rep Q q y
    refine (sum_pairing (box P Q) _ z ez (sh c d) (sh_closed (closed_of_rep hc) (closed_of_rep hd))
      _ (unionCross_rep hc hd)).trans ?_
    rw [hz]
    exact (eval_match ha hb c d).trans ((congrArg₂ (· * ·)
      (evaluate_rep P p a hc).symm (evaluate_rep Q q b hd).symm).trans (hl x y).symm)
  · rename_i hne
    rw [map_zero]
    obtain ⟨⟨m,n⟩,e⟩ := j
    change m+n=p+q at e
    have hm : m ≠ p := by
      intro he
      apply hne
      exact Subtype.ext (Prod.ext he (show n=q by omega))
    obtain ⟨c,hc⟩ := exists_rep P m x
    obtain ⟨d,hd⟩ := exists_rep Q n y
    have hu : Represents (box P Q).unionPair (p+q) (ShuffleModel.castChains ℚ e (sh c d))
        (unionCross P Q (p+q) (DirectSum.lof ℚ _ _ (⟨(m,n),e⟩ : Diagonal (p+q)) (x ⊗ₜ[ℚ] y))) := by
      clear hne ez hz z
      change Betti.H P m at x
      change Betti.H Q n at y
      generalize p+q = k at e ⊢
      subst k
      exact unionCross_rep hc hd
    refine (sum_pairing (box P Q) _ z ez _ (cast_closed (boxProj P Q) e
      (sh_closed (closed_of_rep hc) (closed_of_rep hd))) _ hu).trans ?_
    rw [hz]
    exact eval_other ha hb c d e hm

lemma sumCross_injective (P Q : Pair.{w}) (h : Excisive (box P Q)) (n : ℕ) :
    Function.Injective (sumCross P Q n) := by
  obtain ⟨R⟩ := relativeProductsThm.{w}
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hu : unionCross P Q n x = 0 := by rw [unionCross,LinearMap.comp_apply,hx,map_zero]
  apply DFinsupp.ext
  rintro ⟨⟨p,q⟩,rfl⟩
  let B := Module.Free.chooseBasis ℚ (Betti.H P p)
  let C := Module.Free.chooseBasis ℚ (Betti.H Q q)
  apply (B.tensorProduct C).repr.injective
  change _ = (B.tensorProduct C).repr 0
  rw [map_zero]
  ext ⟨i,j⟩
  obtain ⟨a,ha⟩ := (Duality.evaluate P p).surjective (B.coord i)
  obtain ⟨b,hb⟩ := (Duality.evaluate Q q).surjective (C.coord j)
  have ht := test_coordinates R h a b ((B.tensorProduct C).coord (i,j))
    (by intro u v; rw [ha,hb,Module.Basis.coord_apply,Module.Basis.tensorProduct_repr_tmul_apply,
      smul_eq_mul,mul_comm]; rfl)
  have e := LinearMap.congr_fun ht x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hu,map_zero] at e
  exact e

/-- A partial inverse to the boundary, defined on all chains and zero on the subspace. -/
def bd (X : TopCat.{w}) (n : ℕ) : Chains ℚ X (n+1) →ₗ[ℚ] Chains ℚ X n :=
  boundary ℚ ℚ X n

def splitter (P : Pair.{w}) (n : ℕ) : Chains ℚ P.space n →ₗ[ℚ] Chains ℚ P.space (n+1) :=
  let f := (project (rel P) n).comp (bd P.space n)
  (chooseLift f.rangeRestrict f.surjective_rangeRestrict).comp
    (f.range.subtype.leftInverse.comp (project (rel P) n))

lemma split_bd (P : Pair.{w}) (n : ℕ) (c : Chains ℚ P.space (n+1)) :
    project (rel P) n (bd P.space n (splitter P n (bd P.space n c))) =
      project (rel P) n (bd P.space n c) := by
  let f := (project (rel P) n).comp (bd P.space n)
  change f.range.subtype (f.rangeRestrict (chooseLift f.rangeRestrict _
    (f.range.subtype.leftInverse (f.range.subtype (f.rangeRestrict c))))) = _
  rw [LinearMap.leftInverse_apply_of_inj f.range.ker_subtype,lift_eq]
  rfl

lemma split_zero {c : Chains ℚ P.space n} (hc : project (rel P) n c = 0) :
    splitter P n c = 0 := by
  simp only [splitter, LinearMap.comp_apply,hc,map_zero]

def retract (P : Pair.{w}) (n : ℕ) : Chains ℚ P.space n →ₗ[ℚ] Chains ℚ P.space n :=
  Nat.casesOn (motive := fun i => Chains ℚ P.space i →ₗ[ℚ] Chains ℚ P.space i) n LinearMap.id
    (fun i => LinearMap.id - (splitter P i).comp (bd P.space i))

lemma retract_closed (P : Pair.{w}) (n : ℕ) (c : Chains ℚ P.space n) :
    Closed (rel P) (retract P n c) := by
  rintro r rfl
  change project (rel P) r (bd P.space r (c - splitter P r (bd P.space r c))) = 0
  rw [map_sub,map_sub,split_bd,sub_self]

lemma bd_closed (P : Pair.{w}) (n : ℕ) (c : Chains ℚ P.space (n+1)) :
    Closed (rel P) (bd P.space n c) := by
  rintro r rfl
  change project (rel P) r (boundary ℚ ℚ P.space r (boundary ℚ ℚ P.space (r+1) c)) = 0
  rw [project_d,project_d]
  exact congrArg (fun g => g (project (rel P) (r+2) c))
    ((ordinary ℚ ℚ P).d_comp_d ((r+2 : ℕ) : ℤ) ((r+1 : ℕ) : ℤ) (r : ℤ))

def remainder (P : Pair.{w}) (n : ℕ) :=
  retract P n - (bd P.space n).comp (splitter P n)

lemma rem_closed (P : Pair.{w}) (n : ℕ) (c : Chains ℚ P.space n) :
    Closed (rel P) (remainder P n c) := by
  intro r h
  rw [remainder,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,map_sub,map_sub,
    retract_closed P n c r h,bd_closed P n _ r h,sub_zero]

lemma rem_bd (P : Pair.{w}) (n : ℕ) (c : Chains ℚ P.space (n+1)) :
    project (rel P) n (remainder P n (bd P.space n c)) = 0 := by
  have he : retract P n (bd P.space n c) = bd P.space n c := by
    cases n with
    | zero => rfl
    | succ n =>
      change bd _ _ _ - splitter P n (bd P.space n (bd P.space (n+1) c)) = _
      erw [split_zero (P := P) (bd_closed P (n+1) c n rfl),sub_zero]
  rw [remainder,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,he,split_bd,sub_self]

lemma rem_zero {c : Chains ℚ P.space n} (hc : project (rel P) n c = 0) :
    project (rel P) n (remainder P n c) = 0 := by
  rw [remainder,LinearMap.sub_apply,LinearMap.comp_apply,split_zero hc,map_zero,sub_zero]
  cases n with
  | zero => exact hc
  | succ n =>
    have h : project (rel P) n (bd P.space n c) = 0 := by
      exact (project_d (rel P) n c).trans (by rw [hc,map_zero])
    change project (rel P) _ (c - splitter P n (bd P.space n c)) = _
    rw [split_zero h,sub_zero,hc]

variable {V : Type w} [AddCommGroup V] [Module ℚ V]

def entry (h : p+q=n) (F : Total ℚ X Y n →ₗ[ℚ] V) :=
  F.comp (LinearMap.single ℚ (fun i : Diagonal n => Summand ℚ X Y i.val.1 i.val.2) ⟨(p,q),h⟩)

def valT (F : Total ℚ X Y n →ₗ[ℚ] V) (h : p+q=n)
    (c : Chains ℚ X p) (d : Chains ℚ Y q) := entry h F (c ⊗ₜ[ℚ] d)

def primitive (P Q : Pair.{w}) (n : ℕ) (F : Total ℚ P.space Q.space (n+1) →ₗ[ℚ] V) :
    Total ℚ P.space Q.space n →ₗ[ℚ] V :=
  (DirectSum.toModule ℚ _ _ fun i : Diagonal n =>
    (entry (p := i.val.1+1) (q := i.val.2) (by have := i.property; omega) F).comp
      (TensorProduct.map (splitter P i.val.1) LinearMap.id) +
    (-1 : ℤ)^i.val.1 • (entry (p := i.val.1) (q := i.val.2+1) (by have := i.property; omega) F).comp
      (TensorProduct.map (remainder P i.val.1) (splitter Q i.val.2))).comp
      (totalDirectSumEquiv ℚ _ _ n).toLinearMap

lemma primitive_val (F : Total ℚ P.space Q.space (n+1) →ₗ[ℚ] V) (h : p+q=n)
    (c : Chains ℚ P.space p) (d : Chains ℚ Q.space q) :
    valT (primitive P Q n F) h c d =
      valT F (by omega) (splitter P p c) d +
      (-1 : ℤ)^p • valT F (by omega) (remainder P p c) (splitter Q q d) := by
  change primitive _ _ _ _ (Pi.single (⟨(p,q),h⟩ : Diagonal n) (c ⊗ₜ[ℚ] d)) = _
  simp only [primitive,LinearMap.comp_apply,totalDirectSumEquiv,LinearEquiv.coe_coe,
    DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.toModule_lof,LinearMap.add_apply,
    LinearMap.smul_apply,TensorProduct.map_tmul,LinearMap.id_apply]
  rfl

lemma val_pos (F : Total ℚ X Y n →ₗ[ℚ] V) (h : p+1+(q+1)=n+1)
    (c : Chains ℚ X (p+1)) (d : Chains ℚ Y (q+1)) :
    valT (F.comp (totalBoundary ℚ X Y n)) h c d =
      valT F (by omega) (bd X p c) d + (-1 : ℤ)^(p+1) • valT F (by omega) c (bd Y q d) := by
  have he : n=p+q+1 := by omega
  subst n
  unfold valT entry
  simp only [LinearMap.comp_apply,LinearMap.single_apply,
    P202.ShuffleBoundary.totalBoundary_single_positive,map_add,map_zsmul]
  rfl

lemma val_zl (F : Total ℚ X Y n →ₗ[ℚ] V) (h : 0+(q+1)=n+1)
    (c : Chains ℚ X 0) (d : Chains ℚ Y (q+1)) :
    valT (F.comp (totalBoundary ℚ X Y n)) h c d = valT F (by omega) c (bd Y q d) := by
  have he : n=q := by omega
  subst n
  unfold valT entry
  simp only [LinearMap.comp_apply,LinearMap.single_apply,
    P202.ShuffleBoundary.totalBoundary_single_zero_left]
  rfl

lemma val_zr (F : Total ℚ X Y n →ₗ[ℚ] V) (h : p+1+0=n+1)
    (c : Chains ℚ X (p+1)) (d : Chains ℚ Y 0) :
    valT (F.comp (totalBoundary ℚ X Y n)) h c d = valT F (by omega) (bd X p c) d := by
  have he : n=p := by omega
  subst n
  unfold valT entry
  simp only [LinearMap.comp_apply,LinearMap.single_apply,
    P202.ShuffleBoundary.totalBoundary_single_zero_right]
  rfl

structure Vanishes (P Q : Pair.{w}) (n : ℕ) (F : Total ℚ P.space Q.space n →ₗ[ℚ] V) : Prop where
  left : ∀ {i j} (h : i+j=n) (c : Chains ℚ P.space i) (d : Chains ℚ Q.space j),
    project (rel P) i c = 0 → valT F h c d = 0
  right : ∀ {i j} (h : i+j=n) (c : Chains ℚ P.space i) (d : Chains ℚ Q.space j),
    project (rel Q) j d = 0 → valT F h c d = 0
  closed : ∀ {i j} (h : i+j=n) (c : Chains ℚ P.space i) (d : Chains ℚ Q.space j),
    Closed (rel P) c → Closed (rel Q) d → valT F h c d = 0
  boundaries : F.comp (totalBoundary ℚ P.space Q.space n) = 0

lemma val_sub_l (F : Total ℚ X Y n →ₗ[ℚ] V) (h : p+q=n)
    (c c' : Chains ℚ X p) (d : Chains ℚ Y q) :
    valT F h (c-c') d = valT F h c d - valT F h c' d := by
  unfold valT
  rw [TensorProduct.sub_tmul,map_sub]

lemma val_sub_r (F : Total ℚ X Y n →ₗ[ℚ] V) (h : p+q=n)
    (c : Chains ℚ X p) (d d' : Chains ℚ Y q) :
    valT F h c (d-d') = valT F h c d - valT F h c d' := by
  unfold valT
  rw [TensorProduct.tmul_sub,map_sub]

lemma val_split {F : Total ℚ P.space Q.space n →ₗ[ℚ] V} (hf : Vanishes P Q n F)
    (h : p+q=n) (c : Chains ℚ P.space p) (d : Chains ℚ Q.space q) :
    valT F h c d = valT F h (c - retract P p c) d +
      valT F h (bd P.space p (splitter P p c)) d +
      valT F h (remainder P p c) (d - retract Q q d) := by
  rw [val_sub_l,val_sub_r,hf.closed _ _ _ (rem_closed _ _ _) (retract_closed _ _ _),sub_zero,
    remainder,LinearMap.sub_apply,LinearMap.comp_apply,val_sub_l]
  abel

lemma val_zero (h : p+q=n) (c : Chains ℚ X p) (d : Chains ℚ Y q) :
    valT (0 : Total ℚ X Y n →ₗ[ℚ] V) h c d = 0 := rfl

lemma primitive_left {F : Total ℚ P.space Q.space (n+1) →ₗ[ℚ] V} (hf : Vanishes P Q (n+1) F)
    (h : p+q=n) (c : Chains ℚ P.space (p+1)) (d : Chains ℚ Q.space q) :
    valT (primitive P Q n F) h (bd P.space p c) d =
      valT F (by omega) (c - retract P (p+1) c) d := by
  rw [primitive_val,hf.left _ _ _ (rem_bd _ _ _),smul_zero,add_zero]
  change _ = valT F _ (c - (c - splitter P p (bd P.space p c))) d
  rw [sub_sub_cancel]

lemma primitive_right {F : Total ℚ P.space Q.space (n+1) →ₗ[ℚ] V} (hf : Vanishes P Q (n+1) F)
    (h : p+q=n) (c : Chains ℚ P.space p) (d : Chains ℚ Q.space (q+1)) :
    (-1 : ℤ)^p • valT (primitive P Q n F) h c (bd Q.space q d) =
      valT F (by omega) (bd P.space p (splitter P p c)) d +
      valT F (by omega) (remainder P p c) (d - retract Q (q+1) d) := by
  have e := val_pos F (by omega : p+1+(q+1)=n+1+1) (splitter P p c) d
  rw [hf.boundaries,val_zero,pow_succ,mul_neg_one,neg_smul,← sub_eq_add_neg,eq_comm,sub_eq_zero] at e
  rw [primitive_val,smul_add,← e,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  change _ = _ + valT F _ _ (d - (d - splitter Q q (bd Q.space q d)))
  rw [sub_sub_cancel]

lemma primitive_eq {F : Total ℚ P.space Q.space (n+1) →ₗ[ℚ] V} (hf : Vanishes P Q (n+1) F) :
    F = (primitive P Q n F).comp (totalBoundary ℚ P.space Q.space n) := by
  suffices ∀ p q (h : p+q=n+1) (c : Chains ℚ P.space p) (d : Chains ℚ Q.space q),
      valT F h c d = valT ((primitive P Q n F).comp (totalBoundary ℚ P.space Q.space n)) h c d by
    apply P202.ShuffleBoundary.total_basis_ext
    intro i s t
    exact this _ _ i.property (Finsupp.single s 1) (Finsupp.single t 1)
  intro p q h c d
  rw [val_split hf h c d]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [val_zl]
      have e := primitive_right hf (by omega : 0+q=n) c d
      rw [pow_zero,one_smul] at e
      rw [e,show c - retract P 0 c = 0 from sub_self c,hf.left _ _ _ (map_zero _),zero_add]
  | succ p =>
    cases q with
    | zero =>
      have e := val_zr F (by omega : p+1+1+0=n+1+1) (splitter P (p+1) c) d
      rw [hf.boundaries,val_zero] at e
      rw [val_zr,primitive_left hf,← e,add_zero,show d - retract Q 0 d = 0 from sub_self d,
        hf.right _ _ _ (map_zero _),add_zero]
    | succ q =>
      rw [val_pos,primitive_left hf,primitive_right hf,add_assoc]

lemma primitive_map {F : Total ℚ P.space Q.space (n+1) →ₗ[ℚ] V} (hf : Vanishes P Q (n+1) F)
    (f : X ⟶ P.space) (g : Y ⟶ Q.space)
    (h : (ordinaryFunctor ℚ ℚ).map f ≫ rel P = 0 ∨ (ordinaryFunctor ℚ ℚ).map g ≫ rel Q = 0) :
    (primitive P Q n F).comp (totalMap ℚ f g n) = 0 := by
  apply P202.ShuffleBoundary.total_basis_ext
  intro i s t
  rw [LinearMap.comp_apply,P202.EZTensorHomotopy.totalMap_single,TensorProduct.map_tmul]
  let c := ((chainMap ℚ ℚ f).f i.val.1).hom (Finsupp.single s 1)
  let d := ((chainMap ℚ ℚ g).f i.val.2).hom (Finsupp.single t 1)
  change valT (primitive P Q n F) i.property c d = 0
  rw [primitive_val]
  rcases h with h|h
  · have hc : project (rel P) _ c = 0 := project_map _ _ h _
    rw [split_zero hc,hf.left _ _ _ (map_zero _),hf.left _ _ _ (rem_zero hc),smul_zero,zero_add]
  · have hd : project (rel Q) _ d = 0 := project_map _ _ h _
    rw [hf.right _ _ _ hd,split_zero hd,hf.right _ _ _ (map_zero _),smul_zero,zero_add]

abbrev leftInc (P Q : Pair.{w}) := productMap P.inclusion (𝟙 Q.space)
abbrev rightInc (P Q : Pair.{w}) := productMap (𝟙 P.space) Q.inclusion

lemma box_elim (L : Chains ℚ (productSpace P.space Q.space) n →ₗ[ℚ] V)
    (hl : ∀ c, L (((chainMap ℚ ℚ (leftInc P Q)).f n).hom c) = 0)
    (hr : ∀ c, L (((chainMap ℚ ℚ (rightInc P Q)).f n).hom c) = 0)
    {c : Chains ℚ (productSpace P.space Q.space) n} (hc : project (boxProj P Q) n c = 0) :
    L c = 0 := by
  let D := box P Q
  have hm : c ∈ sumChains ℚ D n := by
    rw [← sumInclusion_post_range]
    have eq : ((sumInclusion ℚ D).f (n : ℤ)).hom.range = ((sumProjection ℚ D).f (n : ℤ)).hom.ker :=
      ((ShortComplex.cokernelSequence_exact (sumInclusion ℚ D)).map
        (HomologicalComplex.eval (ModuleCat ℚ) _ (n : ℤ))).moduleCat_range_eq_ker
    obtain ⟨u,hu⟩ := (show (ordinaryNonnegativeIso ℚ ℚ D.space n).inv c ∈
      ((sumInclusion ℚ D).f (n : ℤ)).hom.range by rw [eq]; exact hc)
    refine ⟨u, ?_⟩
    exact (congrArg (fun t => (ordinaryNonnegativeIso ℚ ℚ D.space n).hom t) hu).trans
      (Iso.inv_hom_id_apply _ _)
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hm
  let f : D.leftPair.sub ⟶ productSpace P.sub Q.space :=
    TopCat.ofHom ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2),
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  let g : D.rightPair.sub ⟶ productSpace P.space Q.sub :=
    TopCat.ofHom ⟨fun x => (x.val.1,⟨x.val.2,x.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
  rw [map_add,show D.leftPair.inclusion = f ≫ leftInc P Q from rfl,
    show D.rightPair.inclusion = g ≫ rightInc P Q from rfl]
  unfold chainMap
  rw [Functor.map_comp,Functor.map_comp]
  exact (congrArg₂ (· + ·) (hl (((chainMap ℚ ℚ f).f n).hom u))
    (hr (((chainMap ℚ ℚ g).f n).hom v))).trans (add_zero _)

lemma primitive_aw {F : Total ℚ P.space Q.space (n+1) →ₗ[ℚ] V} (hf : Vanishes P Q (n+1) F)
    {c : Chains ℚ (productSpace P.space Q.space) n} (hc : project (boxProj P Q) n c = 0) :
    primitive P Q n F (aw ℚ P.space Q.space n c) = 0 := by
  apply box_elim (P := P) (Q := Q) ((primitive P Q n F).comp (aw ℚ P.space Q.space n)) _ _ hc
  · intro u
    have e := LinearMap.congr_fun (P202.AlexanderWhitney.naturality ℚ P.inclusion (𝟙 Q.space) n) u
    exact (congrArg (primitive P Q n F) e.symm).trans
      (LinearMap.congr_fun (primitive_map hf P.inclusion (𝟙 Q.space) (Or.inl (cokernel.condition _))) (aw ℚ P.sub Q.space n u))
  · intro u
    have e := LinearMap.congr_fun (P202.AlexanderWhitney.naturality ℚ (𝟙 P.space) Q.inclusion n) u
    exact (congrArg (primitive P Q n F) e.symm).trans
      (LinearMap.congr_fun (primitive_map hf (𝟙 P.space) Q.inclusion (Or.inr (cokernel.condition _))) (aw ℚ P.space Q.sub n u))

lemma homotopy_support (H : P202Specs.EZProductHomotopy.ProductHomotopy.{0,w} ℚ)
    {c : Chains ℚ (productSpace P.space Q.space) n} (hc : project (boxProj P Q) n c = 0) :
    project (boxProj P Q) (n+1) (H.hom P.space Q.space n c) = 0 := by
  apply box_elim (P := P) (Q := Q) ((project (boxProj P Q) (n+1)).comp (H.hom _ _ n)) _ _ hc
  · intro u
    let f : productSpace P.sub Q.space ⟶ (box P Q).leftPair.sub :=
      TopCat.ofHom ⟨fun x => ⟨(x.1.val,x.2),x.1.property⟩,
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
    have hf : productMap P.inclusion (𝟙 Q.space) = f ≫ (box P Q).leftPair.inclusion := rfl
    have hz : (ordinaryFunctor ℚ ℚ).map (productMap P.inclusion (𝟙 Q.space)) ≫ boxProj P Q = 0 := by
      rw [hf, Functor.map_comp, Category.assoc]
      exact (congrArg (fun g => (ordinaryFunctor ℚ ℚ).map f ≫ g)
        (sum_zero_left (box P Q))).trans comp_zero
    exact (congrArg (project (boxProj P Q) (n+1))
      (LinearMap.congr_fun (H.naturality P.inclusion (𝟙 Q.space) n) u).symm).trans
      (project_map _ _ hz _)
  · intro u
    let f : productSpace P.space Q.sub ⟶ (box P Q).rightPair.sub :=
      TopCat.ofHom ⟨fun x => ⟨(x.1,x.2.val),x.2.property⟩,
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
    have hf : productMap (𝟙 P.space) Q.inclusion = f ≫ (box P Q).rightPair.inclusion := rfl
    have hz : (ordinaryFunctor ℚ ℚ).map (productMap (𝟙 P.space) Q.inclusion) ≫ boxProj P Q = 0 := by
      rw [hf, Functor.map_comp, Category.assoc]
      exact (congrArg (fun g => (ordinaryFunctor ℚ ℚ).map f ≫ g)
        (sum_zero_right (box P Q))).trans comp_zero
    exact (congrArg (project (boxProj P Q) (n+1))
      (LinearMap.congr_fun (H.naturality (𝟙 P.space) Q.inclusion n) u).symm).trans
      (project_map _ _ hz _)

lemma cls_shuffle_aw {c : Chains ℚ (productSpace P.space Q.space) n}
    (hc : Closed (boxProj P Q) c) :
    cls (boxProj P Q) n (shuffle ℚ P.space Q.space n (aw ℚ P.space Q.space n c)) =
      cls (boxProj P Q) n c := by
  obtain ⟨H,_⟩ := P202.EZProductHomotopy.naturalHomotopy.{0,w} ℚ
  rw [← sub_eq_zero,← map_sub]
  cases n with
  | zero =>
    have e := LinearMap.congr_fun (H.zero P.space Q.space) c
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply] at e
    rw [e]
    exact cls_boundary _ _
  | succ n =>
    have e := LinearMap.congr_fun (H.succ P.space Q.space n) c
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply,LinearMap.add_apply] at e
    rw [e,map_add]
    exact (congrArg₂ (· + ·) (cls_boundary (boxProj P Q) (H.hom _ _ (n+1) c))
      (cls_zero _ (homotopy_support (P := P) (Q := Q) H (c := bd _ n c) (hc n rfl)))).trans
      (add_zero _)

/-- The shuffle followed by the quotient by products of homology classes. -/
def obstruction (P Q : Pair.{w}) (n : ℕ) :=
  (sumCross P Q n).range.mkQ.comp
    ((cls (boxProj P Q) n).comp (shuffle ℚ P.space Q.space n))

lemma obstruction_val (h : p+q=n) (c : Chains ℚ P.space p) (d : Chains ℚ Q.space q) :
    valT (obstruction P Q n) h c d =
    (sumCross P Q n).range.mkQ
      (cls (boxProj P Q) n (ShuffleModel.castChains ℚ h (sh c d))) := by
  unfold valT entry obstruction
  rw [LinearMap.comp_apply,LinearMap.single_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    P202.ShuffleBoundary.shuffle_single]
  rfl

lemma obstruction_vanishes (P Q : Pair.{w}) (n : ℕ) : Vanishes P Q n (obstruction P Q n) := by
  constructor
  · intro i j h c d hc
    rw [obstruction_val h,cls_zero _ (project_cast _ h _ (sh_left (Q := Q) d hc)),map_zero]
  · intro i j h c d hd
    rw [obstruction_val h,cls_zero _ (project_cast _ h _ (sh_right (P := P) c hd)),map_zero]
  · intro i j h c d hc hd
    subst n
    rw [obstruction_val]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,sumCross_rep (rep_cls hc) (rep_cls hd)⟩
  · apply LinearMap.ext
    intro z
    have e := LinearMap.congr_fun (P202.ShuffleBoundary.chain_identity ℚ P.space Q.space n) z
    change boundary ℚ ℚ (productSpace P.space Q.space) n (shuffle ℚ P.space Q.space (n+1) z) = shuffle ℚ P.space Q.space n (totalBoundary ℚ P.space Q.space n z) at e
    rw [obstruction,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,← e,
      cls_boundary,map_zero,LinearMap.zero_apply]

lemma obstruction_aw {c : Chains ℚ (productSpace P.space Q.space) n}
    (hc : Closed (boxProj P Q) c) : obstruction P Q n (aw ℚ P.space Q.space n c) = 0 := by
  have hf := obstruction_vanishes P Q n
  cases n with
  | zero =>
    suffices obstruction P Q 0 = 0 by rw [this,LinearMap.zero_apply]
    apply P202.ShuffleBoundary.total_basis_ext
    intro i s t
    have e := i.property
    have hl : i.val.1 = 0 := by omega
    have hr : i.val.2 = 0 := by omega
    exact hf.closed i.property (Finsupp.single s 1) (Finsupp.single t 1)
      (by intro r h; omega) (by intro r h; omega)
  | succ n =>
    rw [primitive_eq hf,LinearMap.comp_apply]
    have e := LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity ℚ P.space Q.space n) c
    simp only [LinearMap.comp_apply] at e
    rw [e]
    exact primitive_aw hf (c := bd _ n c) (hc n rfl)

theorem sumCross_surjective (P Q : Pair.{w}) (n : ℕ) :
    Function.Surjective (sumCross P Q n) := by
  intro x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((sumQuotient ℚ (box P Q)).homologyπ (n : ℤ))).mp inferInstance x
  obtain ⟨c,e⟩ := lift_project (n := n) (boxProj P Q)
    ((ModuleCat.epi_iff_surjective _).mp inferInstance) ((sumQuotient ℚ (box P Q)).iCycles _ z)
  have hc : Closed (boxProj P Q) c := by
    rintro r rfl
    change project (boxProj P Q) r (boundary ℚ ℚ _ r c) = 0
    rw [project_d,e]
    exact congrArg (fun g => g z) ((sumQuotient ℚ (box P Q)).iCycles_d ((r+1 : ℕ) : ℤ) (r : ℤ))
  have he := obstruction_aw hc
  rw [obstruction,LinearMap.comp_apply,LinearMap.comp_apply,cls_shuffle_aw hc,cls,
    LinearMap.comp_apply,e,classMap_i] at he
  exact (Submodule.Quotient.mk_eq_zero _).mp he

end GeoVolumeTwo.Betti.Relative

namespace GeoVolumeTwo.Betti
universe w

theorem relativeKunnethThm : relativeKunneth.{w} :=
  Relative.kunneth_of_bijective fun P Q h n =>
    ⟨Relative.sumCross_injective P Q h n,Relative.sumCross_surjective P Q n⟩

end GeoVolumeTwo.Betti
