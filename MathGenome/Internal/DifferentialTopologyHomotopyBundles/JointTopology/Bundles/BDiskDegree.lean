import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiskDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.CohomologyPairs P202Specs.ChainLES JointTopology.DiskSpec
namespace JointTopology.DiskDegree
open P202.GoodPairQuotient
private lemma compareNat {P Q : Pair.{0}} (f : P ⟶ Q) :
    (relativeComparison ℤ P).inv ≫ relativeMap (reducedFunctor ℤ ℤ) f =
    relativeMap (ordinaryFunctor ℤ ℤ) f ≫ (relativeComparison ℤ Q).inv := by
  apply (cancel_epi (relativeComparison ℤ P).hom).mp
  apply (cancel_mono (relativeComparison ℤ Q).hom).mp
  simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | negSucc k =>
    exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ Q _ (by omega)).1.eq_of_tgt _ _
  | ofNat k =>
    rw [show Int.ofNat k = (k : ℤ) from rfl]
    apply (cancel_mono (ordinaryDegreeIso ℤ ℤ Q k).hom).mp
    simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [relativeComparison_coordinates ℤ Q k, reduced_relative_map_degree,
      P202.MayerVietoris.ordinaryDegreeIso_naturality, ← Category.assoc,
      relativeComparison_coordinates ℤ P k]

private abbrev short (P : Pair.{0}) := P202.RelativeSingularChains.reduced_short_exact ℤ ℤ P

private def delta (P : Pair.{0}) (n : ℕ) : (H n).obj P ⟶ (B n).obj P.sub :=
  homologyMap (relativeComparison ℤ P).inv (n : ℤ) ≫
    connecting (short P) (n : ℤ) ((n : ℤ)-1) (by simp)

private lemma natural {P Q : Pair.{0}} (f : P ⟶ Q) (n : ℕ) :
    delta P n ≫ (B n).map f.restrict = (H n).map f ≫ delta Q n := by
  have h := (P202.ChainLES.naturality (sequenceMap (reducedFunctor ℤ ℤ) f)
    (short P) (short Q)).2.2 (n : ℤ) ((n : ℤ)-1) (by simp)
  have g := congrArg (fun k => homologyMap k (n : ℤ)) (compareNat f)
  simp only [homologyMap_comp] at g
  unfold delta
  rw [Category.assoc]
  refine (congrArg (fun k => homologyMap (relativeComparison ℤ P).inv (n : ℤ) ≫ k) h).trans ?_
  rw [← Category.assoc]
  exact (congrArg (fun k => k ≫ connecting (short Q) (n : ℤ) ((n : ℤ)-1) (by simp)) g).trans
    (Category.assoc _ _ _)

private def outwardIso (n : ℕ) : (H n).obj (diskPair n) ≅ (B n).obj (diskPair n).sub := by
  let P := diskPair n
  letI : ContractibleSpace P.space := P202.SpheresDisks.disk_contractible n
  let h := HomologicalComplex.shortExact_of_degreewise_shortExact _ (short P)
  exact (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso (relativeComparison ℤ P).symm ≪≫
    h.δIso (n : ℤ) ((n : ℤ)-1) (by simp)
      (P202.PrismHomotopy.contractible ℤ ℤ P.space _)
      (P202.PrismHomotopy.contractible ℤ ℤ P.space _)

private lemma retract (n : ℕ) : (intoLocal n).restrict ≫ radial n = 𝟙 _ := by
  ext x
  apply Subtype.ext
  change ‖x.val.val‖⁻¹ • x.val.val = x.val.val
  rw [show ‖x.val.val‖ = 1 from x.property, inv_one, one_smul]

private lemma localIso (n : ℕ) : IsIso ((H n).map (intoLocal n)) := by
  have h := (quasiIso_iff _).mp (JointTopology.DiskProduct.diskToLocal ℤ n) (n : ℤ)
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp h

private lemma naturalApply {P Q : Pair.{0}} (f : P ⟶ Q) (n : ℕ) (a : (H n).obj P) :
    (B n).map f.restrict (delta P n a) = delta Q n ((H n).map f a) :=
  congrArg (fun k : (H n).obj P ⟶ (B n).obj Q.sub => k a) (natural f n)

private lemma boundaryEq {n : ℕ} (s : SectionMap n) (a b : (H n).obj (diskPair n))
    (d : ℤ) (hd : (H n).map s a = d • (H n).map (intoLocal n) b) :
    (B n).map (normalized s) ((outwardIso n).hom a) = d • (outwardIso n).hom b := by
  change (B n).map (s.restrict ≫ radial n) (delta (diskPair n) n a) =
    d • delta (diskPair n) n b
  rw [Functor.map_comp, ModuleCat.comp_apply, naturalApply, hd, map_zsmul,
    ← naturalApply, map_zsmul, ← ModuleCat.comp_apply, ← Functor.map_comp, retract, (B n).map_id]
  rfl

private lemma evalEq {n : ℕ} (s : SectionMap n) (a : (H n).obj (diskPair n))
    (U : relativeCohomology ℤ ℤ (punctured n) n) :
    value s U a = Chains.relativePairing_value ℤ ℤ (punctured n) n U ((H n).map s a) := by
  exact P202.UniversalCoefficientsCohomology.evaluation_natural ℤ ℤ ℤ
    (relativeMap (ordinaryFunctor ℤ ℤ) s) LinearMap.id (n : ℤ) U a

private lemma signs {A : Type} [AddCommGroup A] {a b : A} (ha : Gen a) (hb : Gen b)
    {d : ℤ} (h : a = d • b) : (d = 1 ∧ a = b) ∨ (d = -1 ∧ a = -b) := by
  obtain ⟨k,hk⟩ := ha.2 b
  change k • a = b at hk
  have e : d * k = 1 := hb.1 (by
    change (d*k) • b = (1 : ℤ) • b
    rw [mul_comm, mul_smul, ← h, hk, one_smul])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e with rfl | rfl
  · exact Or.inl ⟨rfl, by simpa using h⟩
  · exact Or.inr ⟨rfl, by simpa using h⟩

theorem diskDegree : diskDegreeType := by
  intro n
  refine ⟨outwardIso n, ⟨relativeComparison ℤ _, short _, relativeComparison_coordinates ℤ _, rfl⟩, ?_⟩
  intro s a b U ha hb hu
  let := localIso n
  have bij := (asIso ((H n).map (intoLocal n))).toLinearEquiv.bijective
  change Function.Bijective ((H n).map (intoLocal n)) at bij
  obtain ⟨c,hc⟩ := bij.2 ((H n).map s a)
  obtain ⟨d,hd⟩ := hb.2 c
  change d • b = c at hd
  have h : (H n).map s a = d • (H n).map (intoLocal n) b := by
    rw [← hc, ← hd, map_zsmul]
  have hv : value s U a = d := by
    rw [evalEq, h, map_zsmul, hu, zsmul_eq_mul, mul_one, Int.cast_id]
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · rw [hv, h]
    refine ⟨fun e => by rw [e], fun e => hb.1 (bij.1 ?_)⟩
    simpa only [map_zsmul] using e
  · rw [hv, boundaryEq s a b d h]
    refine ⟨fun e => by rw [e], fun e => hb.1 ((outwardIso n).toLinearEquiv.injective ?_)⟩
    change (outwardIso n).hom (d • b) = (outwardIso n).hom (k • b)
    rw [map_zsmul, map_zsmul, e]
  · intro hn
    subst n
    have hs : s = intoLocal 0 := by
      apply PairMap.ext
      apply ConcreteCategory.hom_ext
      intro x
      exact Subsingleton.elim (α := E 0) _ _
    rw [hs, ← map_zsmul] at h
    rw [hv]
    exact signs ha hb (bij.1 h)

end JointTopology.DiskDegree
