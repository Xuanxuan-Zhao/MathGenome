import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Mathlib.Analysis.InnerProductSpace.ProdL2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BUniversalLinePowers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_7
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.QuaternionEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Quaternion
open JointTopology Characteristic P202Specs.CupProduct
namespace IndexGeometry.TOP08.QuaternionClutch
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
open private productIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16

section Comparison
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.GoodPairQuotient P202.Homology.CellularDegrees
open PositiveComparison
set_option maxRecDepth 4000
abbrev X4 := TopCat.of S4
abbrev K4 := ordinaryComplex ℤ ℤ X4
abbrev G4 := K4.homology 4
abbrev D4 := diskPair 4
abbrev FZ := ordinaryFunctor ℤ ℤ

def horizontal (x : S4) : disk 4 :=
  ⟨quat.symm x.val.1, mem_closedBall_zero_iff.mpr (by
    rw [LinearIsometryEquiv.norm_map]
    nlinarith [x.property,sq_nonneg x.val.2])⟩

def baseRim : D4.sub := (EulerOb.rim 4).symm (sphereFrame.symm 1)
def collapse : X4 ⟶ diskQuot.space :=
  TopCat.ofHom ⟨fun x : S4 => if x.val.2 ≤ 0 then quotientProjection D4 (horizontal x)
    else quotientProjection D4 baseRim.val, by
    apply Continuous.if_le _ continuous_const (by fun_prop) continuous_const
    · intro x hx
      apply (P202.GoodPairQuotient.quotient_eq_iff _ _ _).mpr
      refine Or.inr ⟨?_,baseRim.property⟩
      change ‖quat.symm x.val.1‖ = 1
      rw [LinearIsometryEquiv.norm_map]
      nlinarith [x.property,norm_nonneg x.val.1]
    · exact (quotientProjection D4).hom.continuous.comp
        ((quat.symm.continuous.comp continuous_subtype_val.fst).subtype_mk _)⟩

lemma south : hemisphere true ≫ collapse = quotientProjection D4 := by
  ext x : 1
  change collapse (hemisphere true x) = _
  change (if -Real.sqrt (1 - ‖x.val‖^2) ≤ 0 then quotientProjection D4 (horizontal (hemisphere true x)) else quotientProjection D4 baseRim.val) = quotientProjection D4 x
  rw [ite_eq_left (neg_nonpos.mpr (Real.sqrt_nonneg _))]
  apply congrArg (quotientProjection D4)
  exact Subtype.ext (quat.symm_apply_apply x.val)

lemma north (z : disk 4) : collapse (hemisphere false z) ∈ diskQuot.subspace := by
  change (if Real.sqrt (1 - ‖z.val‖^2) ≤ 0 then quotientProjection D4 (horizontal (hemisphere false z)) else quotientProjection D4 baseRim.val) ∈ diskQuot.subspace
  split
  · rename_i h
    change Real.sqrt (1 - ‖z.val‖^2) ≤ 0 at h
    refine ⟨horizontal (hemisphere false z),?_,rfl⟩
    change ‖quat.symm (quat z.val)‖ = 1
    rw [LinearIsometryEquiv.symm_apply_apply]
    have hz := mem_closedBall_zero_iff.mp z.property
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - ‖z.val‖^2 by nlinarith [norm_nonneg z.val]),
      Real.sqrt_nonneg (1 - ‖z.val‖^2),norm_nonneg z.val]
  · exact ⟨_,baseRim.property,rfl⟩

def sphereModel : S4 ≃ₜ sphere 4 := by
  let V := WithLp 2 (ℍ × ℝ)
  have h : Module.finrank ℝ V = 4+1 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℍ ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_prod,quat.symm.toLinearEquiv.finrank_eq]
    simp
  let e := ((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr
  refine ((WithLp.homeomorphProd 2 ℍ ℝ).symm.trans e.toHomeomorph).subtype ?_
  intro x
  change (‖x.1‖^2 + x.2^2 = 1) ↔ ‖e (WithLp.toLp 2 x) - 0‖ = 1
  rw [sub_zero,LinearIsometryEquiv.norm_map]
  have a := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 x)
  change _ = ‖x.1‖^2 + ‖x.2‖^2 at a
  rw [Real.norm_eq_abs,sq_abs] at a
  constructor <;> intro <;> nlinarith [norm_nonneg (WithLp.toLp 2 x)]

abbrev qMap := relativeMap FZ (quotientPairMap D4)
abbrev cut := FZ.map collapse ≫ projection FZ diskQuot

/-- The entire first disk factors through the collapsed subspace. Passing to
relative chains therefore leaves exactly the positive second summand. -/
lemma cut_double : doubleChain ≫ cut = qMap := by
  let a : disk 4 ⟶ diskQuot.sub :=
    TopCat.ofHom ⟨fun z => ⟨collapse (hemisphere false z),north z⟩,
      (collapse.hom.continuous.comp (hemisphere false).hom.continuous).subtype_mk _⟩
  have h : hemisphere false ≫ collapse = a ≫ diskQuot.inclusion := rfl
  apply (cancel_epi (projection FZ D4)).mp
  unfold qMap cut
  rw [projection_map, ← Category.assoc]
  have hd : projection FZ D4 ≫ doubleChain =
      FZ.map (hemisphere true) - FZ.map (hemisphere false) := cokernel.π_desc _ _ _
  rw [hd,Preadditive.sub_comp,← Category.assoc,← Category.assoc,
    ← FZ.map_comp,← FZ.map_comp,south,h,FZ.map_comp,Category.assoc]
  have hz : FZ.map diskQuot.inclusion ≫ projection FZ diskQuot = 0 :=
    cokernel.condition _
  rw [hz,comp_zero,sub_zero]
  rfl

lemma qIso : IsIso (homologyMap qMap 4) :=
  CoefficientAction.goodPairQuotient_relative ℤ ℤ
    (Geometry.diskGoodPairData 4 (sphereFrame.symm 1)) 4

def modelIso (n : ℕ) : K4.homology ((n+1 : ℕ) : ℤ) ≅
    reducedHomology ℤ ℤ (sphere 4) ((n+1 : ℕ) : ℤ) := by
  letI := reducedToOrdinary_homology_isIso ℤ ℤ X4 n
  exact (asIso (homologyMap (reducedToOrdinary ℤ ℤ X4) ((n+1 : ℕ) : ℤ))).symm ≪≫
    (reducedHomologyFunctor ℤ ℤ _).mapIso (TopCat.isoOfHomeo sphereModel)

lemma topCyclic : Nonempty (G4 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨e⟩ := (P202.SpheresDisks.sphereHomology ℤ ℤ 4 4).1 rfl
  exact ⟨(modelIso 3).toLinearEquiv.trans e⟩

lemma thirdZero : IsZero (K4.homology 3) :=
  (modelIso 2).isZero_iff.mpr ((P202.SpheresDisks.sphereHomology ℤ ℤ 4 3).2 (by decide))

open P202.UniversalCoefficientsCohomology P202Specs.UniversalCoefficientsCohomology
lemma evalIso : Function.Bijective (evaluation ℤ ℤ K4 4) := by
  letI : Subsingleton (K4.homology 3) := ModuleCat.isZero_iff_subsingleton.mp thirdZero
  let P := P103.Ch11.ExtTorDefinitions.resolutionFamily ℤ (K4.homology 3)
  haveI : Subsingleton (actualExt ℤ ℤ K4 3) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (K4.homology 3) ℤ
      inferInstance P.val P.property 0
  obtain ⟨α, σ, _, hx, hs, _, _⟩ :=
    actual_split ℤ ℤ K4 (ordinary_zero ℤ X4) (ordinary_free ℤ X4) 3
  refine ⟨?_, hs⟩
  intro a b hab
  have hz : evaluation ℤ ℤ K4 4 (a-b) = 0 := by rw [map_sub, hab, sub_self]
  obtain ⟨x, hxa⟩ := (hx (a-b)).mp hz
  apply sub_eq_zero.mp
  rw [← hxa, Subsingleton.elim x 0, map_zero]

lemma cyclic_inj (g : G4 →ₗ[ℤ] ℤ) (hg : Function.Surjective g) : Function.Injective g := by
  obtain ⟨e⟩ := topCyclic
  obtain ⟨u,hu⟩ := hg 1
  have h (v : G4) : e v = e u * g v := by
    have he : e v • u = e u • v := by
      apply e.injective
      simp only [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm]
    have a := congrArg g he
    simpa only [map_zsmul,hu,zsmul_eq_mul,Int.cast_id,mul_one] using a
  intro v w hv
  apply e.injective
  rw [h v,h w,hv]

/-- The good-pair quotient isomorphism gives a left inverse to doubling.
Both groups are infinite cyclic, so the left inverse is also injective. -/
lemma doubleBij : Function.Bijective doubled := by
  letI := qIso
  let r := homologyMap cut 4 ≫ (asIso (homologyMap qMap 4)).inv
  have hr : doubled ≫ r = 𝟙 CellH := by
    unfold doubled r
    rw [← Category.assoc,← homologyMap_comp,cut_double]
    exact (asIso (homologyMap qMap 4)).hom_inv_id
  have h (k : CellH) : r (doubled k) = k :=
    congrArg (fun f : CellH ⟶ CellH => f k) hr
  obtain ⟨e⟩ := (P202.SpheresDisks.diskHomology ℤ ℤ 4 4).1 rfl
  have hi : Function.Injective r := by
    have hi := cyclic_inj (e.toLinearMap.comp r.hom)
      (e.surjective.comp (show Function.Surjective r from fun k => ⟨_,h k⟩))
    exact fun _ _ he => hi (congrArg e he)
  exact ⟨Function.LeftInverse.injective h, fun v => ⟨r v,hi (h (r v))⟩⟩

lemma unitGenerator {A : Type} [AddCommGroup A] [Module ℤ A] (L : A →ₗ[ℤ] ℤ)
    (h : Function.Bijective L) :
    ∃ u : A, Function.Bijective (fun n : ℤ => n • u) ∧ L u = 1 := by
  obtain ⟨u,hu⟩ := h.2 1
  have he (n : ℤ) : L (n • u) = n := by simp [hu]
  exact ⟨u,⟨fun m n eq => (he m).symm.trans ((congrArg L eq).trans (he n)),
    fun v => ⟨L v,h.1 (he _)⟩⟩,hu⟩

/-- UCT identifies a cohomology class with its values on integral cycles.
Every cycle class is a multiple of the oriented double. -/
lemma pairingBij (k : CellH) (hk : EulerOb.Positive k) :
    Function.Bijective (evaluateCell k) := by
  have gen : Function.Bijective (fun m : ℤ => m • doubled k) := by
    simpa only [Function.comp_def,map_zsmul] using doubleBij.comp hk.1
  let b := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ G4 (doubled k)) (by
    have eq : ⇑(LinearMap.toSpanSingleton ℤ G4 (doubled k)) = (fun m : ℤ => m • doubled k) := by
      funext m
      have a := map_zsmul (LinearMap.toSpanSingleton ℤ G4 (doubled k)) m (1 : ℤ)
      simpa only [LinearMap.toSpanSingleton_apply_one,zsmul_eq_mul,Int.cast_id,mul_one] using a
    rw [eq]
    exact gen)
  constructor
  · intro x y e
    apply evalIso.1
    apply LinearMap.ext
    intro z
    obtain ⟨m,rfl⟩ := gen.2 z
    rw [map_zsmul,map_zsmul]
    exact congrArg (fun t : ℤ => m • t) e
  · intro n
    obtain ⟨y,hy⟩ := evalIso.2 (n • b.symm.toLinearMap)
    refine ⟨y,?_⟩
    change evaluation ℤ ℤ K4 4 y (doubled k) = n
    have hb : b.symm (doubled k) = 1 := b.symm_apply_eq.mpr (by
      exact (LinearMap.toSpanSingleton_apply_one ℤ G4 (doubled k)).symm)
    rw [hy]
    change n • b.symm (doubled k) = n
    simp [hb]

theorem comparisonProof : signedComparison :=
  ⟨⟨collapse,south,north,cut_double,qIso⟩,doubleBij,
    fun k hk => ⟨pairingBij k hk,unitGenerator (evaluateCell k) (pairingBij k hk)⟩⟩
end Comparison
section Oriented
open CategoryTheory P202Specs.Topology P202Specs.SpheresDisks
open private positiveOf topIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb

def inFrame (g : C(S3,S3)) : C(EulerOb.S 4,EulerOb.S 4) :=
  ⟨fun u => sphereFrame.symm (g (sphereFrame u)),
    sphereFrame.symm.continuous.comp (g.continuous.comp sphereFrame.continuous)⟩

lemma framedDegree (g : C(S3,S3)) (d : ℤ) (hg : HasDegree g d) :
    EulerOb.Degree (inFrame g) d := by
  let p := sphereFrame.symm 1
  let a : PointedMap _ _ p (1 : S3) :=
    ⟨EulerOb.asContinuous sphereFrame, sphereFrame.apply_symm_apply _⟩
  let b : PointedMap _ _ (1 : S3) p := ⟨EulerOb.asContinuous sphereFrame.symm, rfl⟩
  let f : PointedMap _ _ p p := ⟨inFrame g, by
    change sphereFrame.symm (g (sphereFrame (sphereFrame.symm 1))) = _
    rw [sphereFrame.apply_symm_apply,hg.2.1]⟩
  obtain ⟨⟨q,hq⟩,H⟩ := EulerOb.higher 1 p
  obtain ⟨D,hD⟩ := H q hq p
  obtain ⟨w,hw,ew⟩ := hg.2.2 (cubeMap a q)
  have h1 : cubeMap b w = cubeMap f q := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact congrArg sphereFrame.symm (hw t)
  have h2 : cubeMap b (cubeMap a q) = q :=
    Subtype.ext (ContinuousMap.ext fun t => sphereFrame.symm_apply_apply _)
  have eq : cubeClass (cubeMap f q) = cubeClass q ^ d := by
    have e : cubeClass w = cubeClass (cubeMap a q) ^ d := congrArg MulOpposite.op ew
    have eb := congrArg (higherInduced 2 b) e
    rw [map_zpow] at eb
    change cubeClass (cubeMap b w) = cubeClass (cubeMap b (cubeMap a q)) ^ d at eb
    rwa [h1,h2] at eb
  let i : PointedMap _ _ p p := ⟨ContinuousMap.id _,rfl⟩
  intro z
  have hi := hD i z
  change (DiskDegree.B 4).map (𝟙 (TopCat.of (EulerOb.S 4))) z =
    D (Additive.ofMul (cubeClass q)) • z at hi
  rw [(DiskDegree.B 4).map_id] at hi
  change z = _ at hi
  have hf := hD f z
  rw [eq, ofMul_zpow, map_zsmul, zsmul_eq_mul, Int.cast_id, mul_smul, ← hi] at hf
  exact hf

lemma cycle_cancel (k : CellH) (hk : EulerOb.Positive k) (δ : Delta)
    (m n : ℤ) (e : m • outwardCycle δ k = n • outwardCycle δ k) : m = n := by
  let L := (DiskDegree.B 4).mapIso (topIso (EulerOb.rim 4))
  apply hk.1.1
  apply δ.toLinearEquiv.injective
  apply L.toLinearEquiv.injective
  change L.hom (δ.hom (m • k)) = L.hom (δ.hom (n • k))
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul]
  exact e

lemma cell_multiple (k : CellH) (n : ℤ) (x : H4) :
    evaluateCell (n • k) x = n • evaluateCell k x := by
  unfold evaluateCell
  rw [map_zsmul, map_zsmul]
  rfl

lemma obstruction_class {E : Core} {d : ℤ} (he : EulerNumber E d)
    (k : CellH) (hk : EulerOb.Positive k) (δ : Delta)
    (x : H4) (hx : Function.Bijective (fun n : ℤ => n • x))
    (hp : evaluateCell k x = 1) (y : H4) :
    IsEulerClass E k δ y ↔ y = d • x := by
  constructor
  · intro hy
    let s := ContinuousMap.const Disk (1 : S3)
    obtain ⟨f,hf,ef⟩ := hy s rfl
    obtain ⟨g,hg,dg⟩ := he s rfl
    have eq : f = inFrame ⟨g,dg.1⟩ := by
      ext u : 1
      apply sphereFrame.injective
      change sphereFrame (f u) = sphereFrame (sphereFrame.symm (g _))
      rw [sphereFrame.apply_symm_apply]
      exact Subtype.ext ((hf u).trans (hg _).symm)
    have h := ef k
    rw [eq, framedDegree _ d dg] at h
    have hd := cycle_cancel k hk δ _ _ h
    obtain ⟨m,rfl⟩ := hx.2 y
    change d = evaluateCell k (m • x) at hd
    rw [map_zsmul,hp,zsmul_eq_mul,Int.cast_id,mul_one] at hd
    rw [hd]
  · rintro rfl s hs
    obtain ⟨g,hg,dg⟩ := he s hs
    refine ⟨inFrame ⟨g,dg.1⟩, ?_, ?_⟩
    · intro u
      change (sphereFrame (sphereFrame.symm (g (sphereFrame u)))).val = _
      rw [sphereFrame.apply_symm_apply]
      exact hg _
    intro t
    obtain ⟨n,rfl⟩ := hk.1.2 t
    rw [framedDegree _ d dg, cell_multiple, map_zsmul, hp]
    unfold outwardCycle
    rw [map_zsmul,map_zsmul]
    simp only [zsmul_eq_mul,Int.cast_id,mul_one,mul_smul,smul_comm d n]

theorem signedEuler : orientedFormula bundle := by
  obtain ⟨δ,hδ,_⟩ := DiskDegree.diskDegree 4
  refine ⟨positiveOf 4, ⟨δ,hδ⟩, ?_⟩
  intro k hk D _ x hx hp h j y
  exact obstruction_class (obstruction (presentsBundle h j)) k hk D x hx hp y

end Oriented


variable (μ : TOP05.ChernSpec.ZRing) {V W : VBundle ℝ S4}

def pOne (V : VBundle ℝ S4) : H4 :=
  pontryaginValue μ (complexificationExists V).some 1

lemma pOne_eq (A : Complexification V) : pOne μ V = pontryaginValue μ A 1 :=
  pontryaginIndependent _ A μ 1

lemma pOne_iso (e : V.Iso W) (r : V.rank = W.rank) : pOne μ V = pOne μ W := by
  let A := (complexificationExists V).some
  let f := productIso e e
  let D : Complexification W := {
    W := A.W
    rank := A.rank.trans r
    parts := {
      equiv := fun x => (A.parts.equiv x).trans (f.equiv x)
      continuous := f.continuous.comp A.parts.continuous
      continuous_inv := A.parts.continuous_inv.comp f.continuous_inv }
    action := by
      intro x c v
      simp only [LinearEquiv.trans_apply, A.action]
      change (e.equiv x (_ - _), e.equiv x (_ + _)) = _
      rw [map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
      rfl
    conj := A.conj
    coords := by
      intro x v
      simp only [LinearEquiv.trans_apply, A.coords]
      change (_, e.equiv x (-_)) = _
      rw [map_neg]
      rfl }
  rw [pOne_eq μ D]
  rfl

lemma cancelTwo (x : H4) (hx : Function.Bijective (fun n : ℤ => n • x))
    (u : H4) (h : (2 : ℤ) • u = 0) : u = 0 := by
  obtain ⟨n,rfl⟩ := hx.2 u
  change (2 : ℤ) • n • x = 0 at h
  rw [← mul_smul] at h
  have hn : 2*n = 0 := hx.1 (h.trans (zero_smul ℤ x).symm)
  simp [show n = 0 by omega]

lemma pOne_sum (x : H4) (hx : Function.Bijective (fun n : ℤ => n • x))
    (V W : VBundle ℝ S4) : pOne μ (V.sum W) = pOne μ V + pOne μ W := by
  let A := (complexificationExists V).some
  let D := (complexificationExists W).some
  let S := (complexificationExists (V.sum W)).some
  let Y := TopCat.of S4
  letI := (μ.ring Y).gradedRing
  have t := cancelTwo x hx _ (pontryaginProduct μ A D S 1).1
  unfold defect at t
  rw [sub_eq_zero] at t
  apply DirectSum.of_injective (4*1 : ℕ)
  rw [pOne_eq μ S, t, map_sum, Fin.sum_univ_two, map_add]
  change DirectSum.of (H ℤ Y) (0+4) ((μ.ring Y).product 0 4 (pontryaginValue μ A 0) (pOne μ W)) +
    DirectSum.of (H ℤ Y) (4+0) ((μ.ring Y).product 4 0 (pOne μ V) (pontryaginValue μ D 0)) = _
  rw [← (μ.ring Y).product_eq, ← (μ.ring Y).product_eq,
    ← DirectSum.of_mul_of, ← DirectSum.of_mul_of]
  change DirectSum.of (H ℤ Y) 0 (pontryaginValue μ A 0) * DirectSum.of (H ℤ Y) 4 (pOne μ W) +
    DirectSum.of (H ℤ Y) 4 (pOne μ V) * DirectSum.of (H ℤ Y) 0 (pontryaginValue μ D 0) = _
  rw [pontryaginZero μ A, pontryaginZero μ D]
  change 1 * _ + _ * 1 = _
  rw [one_mul, mul_one, add_comm]

abbrev Q (h j : ℤ) := vectorBundle h j
def idx (x : S4) : Bool := decide (x.val.2 < 0)
def readQ (h j : ℤ) (i : Bool) (x : S4) (v : ℍ) : ℍ :=
  (bundle h j).coordChange (idx x) i x v

lemma glueCont {Z : Type} [TopologicalSpace Z] (h j : ℤ) (b : Z → S4) (hb : Continuous b)
    (v : Z → ℍ) (hc : ∀ i, ContinuousOn (fun z => readQ h j i (b z) (v z)) (b ⁻¹' half i)) :
    Continuous (fun z => (⟨b z,v z⟩ : (Q h j).Total)) := by
  have hd (i : Bool) : IsClosed (b ⁻¹' half i) := by
    have c : Continuous (fun z => (b z).val.2) := by fun_prop
    cases i
    · exact isClosed_le continuous_const c
    · exact isClosed_le c continuous_const
  have hu : b ⁻¹' half false ∪ b ⁻¹' half true = Set.univ :=
    Set.eq_univ_of_forall fun z => le_total 0 (b z).val.2
  rw [← continuousOn_univ, ← hu, continuousOn_union_iff_of_isClosed (hd _) (hd _)]
  suffices ∀ i, ContinuousOn (fun z => (⟨b z,v z⟩ : (Q h j).Total)) (b ⁻¹' half i) from
    ⟨this false, this true⟩
  intro i
  let e := (bundle h j).localTriv i
  have hm (z) (hz : z ∈ b ⁻¹' half i) : b z ∈ e.baseSet := half_subset i hz
  have c := e.toOpenPartialHomeomorph.symm.continuousOn.comp
    (hb.continuousOn.prodMk (hc i)) (fun z hz => e.mem_target.mpr (hm z hz))
  apply c.congr
  intro z hz
  exact (e.toOpenPartialHomeomorph.left_inv (x := (⟨b z,v z⟩ : (Q h j).Total))
    (e.mem_source.mpr (hm z hz))).symm

lemma readCont (h j : ℤ) (i : Bool) :
    ContinuousOn (fun z : (Q h j).Total => readQ h j i z.1 z.2)
      ((Q h j).proj ⁻¹' half i) :=
  ((bundle h j).localTriv i).continuousOn.snd.mono fun _ hz => half_subset i hz

lemma halfCases {x : S4} {i : Bool} (hx : x ∈ half i) :
    idx x = i ∨ ∃ u : S3, x = rim u ∧ i = true := by
  cases i
  · exact Or.inl (decide_eq_false (not_lt.mpr hx))
  by_cases h : x.val.2 < 0
  · exact Or.inl (decide_eq_true h)
  have he := le_antisymm (show x.val.2 ≤ 0 from hx) (le_of_not_gt h)
  have hn := x.property
  rw [he] at hn
  refine Or.inr ⟨⟨x.val.1, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg x.val.1])⟩,
    Subtype.ext (Prod.ext rfl he),rfl⟩

lemma readSelf (h j : ℤ) {x : S4} {i : Bool} (hi : idx x = i) (v : ℍ) :
    readQ h j i x v = v := by
  subst i
  exact (bundle h j).coordChange_self _ _ ((bundle h j).mem_baseSet_at x) v

lemma readRim (h j : ℤ) (u : S3) (v : ℍ) :
    readQ h j true (rim u) v = action h j u.val v := by
  unfold readQ
  rw [show idx (rim u) = false by simp [idx,rim]]
  exact (presentsBundle h j).2.2.1 u v

lemma invUnit (u : S3) : u.val⁻¹ = star u.val := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self,
    mem_sphere_zero_iff_norm.mp u.property, one_mul, inv_one, one_smul]

def conjugateQ : ℍ ≃ₗ[ℝ] ℍ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' := by intro r v; simp

lemma starCont (h j a b : ℤ) (ha : a = -j) (hb : b = -h) :
    Continuous (fun z : (Q h j).Total => (⟨z.1,(star (show ℍ from z.2) : ℍ)⟩ : (Q a b).Total)) := by
  subst a b
  apply glueCont _ _ _ (bundle h j).continuous_proj
  intro i
  apply (readCont h j i).star.congr
  intro z hz
  obtain ⟨x,v⟩ := z
  change readQ (-j) (-h) i x (star (show ℍ from v)) = star (readQ h j i x v)
  rcases halfCases (x := x) (i := i) hz with hi | ⟨u,rfl,rfl⟩
  · rw [readSelf _ _ hi, readSelf _ _ hi]
  rw [readRim, readRim]
  simp [action, star_mul, ← invUnit, zpow_neg, mul_assoc]

lemma pOne_conj (h j : ℤ) : pOne μ (Q h j) = pOne μ (Q (-j) (-h)) := by
  apply pOne_iso μ _ (by rw [vectorBundle_rank, vectorBundle_rank])
  refine ⟨fun _ => conjugateQ, starCont h j _ _ rfl rfl, ?_⟩
  exact starCont (-j) (-h) h j (neg_neg h).symm (neg_neg j).symm


lemma readZero (x : S4) (i : Bool) (hx : x ∈ half i) (v : ℍ) :
    readQ 0 0 i x v = v := by
  rcases halfCases hx with hi | ⟨u,rfl,rfl⟩
  · exact readSelf _ _ hi v
  simp [readRim,action]

lemma zeroCont : Continuous (fun z : (Q 0 0).Total => (show ℍ from z.2)) := by
  let b := (Q 0 0).proj
  have c : Continuous (fun z => (b z).val.2) := (bundle 0 0).continuous_proj.subtype_val.snd
  have hu : b ⁻¹' half false ∪ b ⁻¹' half true = Set.univ :=
    Set.eq_univ_of_forall fun z => le_total 0 (b z).val.2
  have h (i) : ContinuousOn (fun z : (Q 0 0).Total => (show ℍ from z.2)) (b ⁻¹' half i) :=
    (readCont 0 0 i).congr fun z hz => (readZero z.1 i hz z.2).symm
  rw [← continuousOn_univ, ← hu]
  exact (continuousOn_union_iff_of_isClosed (s := b ⁻¹' half false) (t := b ⁻¹' half true)
    (isClosed_le continuous_const c) (isClosed_le c continuous_const)).mpr ⟨h _,h _⟩

lemma pOne_zero (x : H4) (hx : Function.Bijective (fun n : ℤ => n • x)) :
    pOne μ (Q 0 0) = 0 := by
  let n := (Q 0 0).rank
  let T := VBundle.trivial ℝ S4 n
  let e := (Q 0 0).standard
  let t := Bundle.Trivial.homeomorphProd S4 (Fin n → ℝ)
  have iso : (Q 0 0).Iso T := {
    equiv := fun _ => e.toLinearEquiv
    continuous := t.symm.continuous.comp ((bundle 0 0).continuous_proj.prodMk
      (e.continuous.comp zeroCont))
    continuous_inv := by
      apply glueCont _ _ _ t.continuous.fst
      intro i
      apply (e.symm.continuous.comp t.continuous.snd).continuousOn.congr
      intro z hz
      exact readZero z.1 i hz _ }
  rw [pOne_iso μ iso (by change n = Module.finrank ℝ (Fin n → ℝ); simp)]
  have s : pOne μ (T.sum T) = pOne μ T :=
    pontryaginStable μ (complexificationExists T).some n (complexificationExists (T.sum T)).some 1
  rw [pOne_sum μ x hx] at s
  exact add_left_cancel (s.trans (add_zero _).symm)

abbrev PairQ := ℍ × ℍ
/-- On the northern disk this is an invertible extension of the block
transition diag(u⁻¹,u). On the southern disk we use the identity. -/
def turn (q : ℍ) (t : ℝ) (v : PairQ) : PairQ :=
  (star q * v.1 + t • v.2, q * v.2 - t • v.1)

lemma undoTurn (q : ℍ) (t : ℝ) (h : ‖q‖ ^ 2 + t ^ 2 = 1) (v : PairQ) :
    turn (star q) (-t) (turn q t v) = v := by
  have m (w : ℍ) : (‖q‖ * ‖q‖) • w + (t*t) • w = w := by
    rw [← add_smul, ← sq, ← sq, h, one_smul]
  simp only [turn, star_star, mul_add, mul_sub, ← mul_assoc, Quaternion.self_mul_star,
    Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul, Quaternion.normSq_eq_norm_mul_self,
    mul_smul_comm, neg_smul, smul_sub, smul_add, smul_smul, neg_mul]
  apply Prod.ext
  · exact (by dsimp; apply Eq.trans _ (m v.1); abel)
  · exact (by dsimp; apply Eq.trans _ (m v.2); abel)

def turnEquiv (x : S4) : PairQ ≃ₗ[ℝ] PairQ where
  toFun := turn x.val.1 x.val.2
  invFun := turn (star x.val.1) (-x.val.2)
  left_inv := undoTurn _ _ x.property
  right_inv := by
    intro v
    simpa using undoTurn (star x.val.1) (-x.val.2) (by simpa using x.property) v
  map_add' := by intro v w; simp [turn, mul_add, smul_add]; constructor <;> abel
  map_smul' := by
    intro r v
    simp [turn, smul_add, smul_sub, smul_comm x.val.2 r]

abbrev twoQ (h j k : ℤ) := (Q h j).sum (Q k 0)
def gauge (e : S4 → PairQ ≃ₗ[ℝ] PairQ) (x : S4) :=
  if idx x then LinearEquiv.refl ℝ PairQ else e x

lemma gaugeCont (h j k a b c : ℤ) (e : S4 → PairQ ≃ₗ[ℝ] PairQ)
    (hc : Continuous (fun p : S4 × PairQ => e p.1 p.2))
    (he : ∀ u : S3, ∀ v : PairQ,
      (action a b u.val (e (rim u) v).1, action c 0 u.val (e (rim u) v).2) =
      (action h j u.val v.1, action k 0 u.val v.2)) :
    Continuous (fun z : (twoQ h j k).Total =>
      (⟨z.1,gauge e z.1 z.2⟩ : (twoQ a b c).Total)) := by
  let U := twoQ h j k
  have hp := FiberBundle.continuous_proj U.F U.E
  have hd := (FiberBundle.Prod.isInducing_diag (Q h j).F (Q h j).E (Q k 0).F (Q k 0).E).continuous
  have H (i : Bool) : ContinuousOn (fun z : U.Total =>
      (readQ a b i z.1 (gauge e z.1 z.2).1, readQ c 0 i z.1 (gauge e z.1 z.2).2))
      (U.proj ⁻¹' half i) := by
    have hr : ContinuousOn (fun z : U.Total =>
      (readQ h j i z.1 z.2.1,readQ k 0 i z.1 z.2.2)) (U.proj ⁻¹' half i) :=
      ((readCont h j i).comp hd.fst.continuousOn (fun _ hz => hz)).prodMk
        ((readCont k 0 i).comp hd.snd.continuousOn (fun _ hz => hz))
    cases i
    · apply (hc.comp_continuousOn (hp.continuousOn.prodMk hr)).congr
      intro z hz
      have hi : idx z.1 = false := decide_eq_false (not_lt.mpr hz)
      simp only [Function.comp_apply, gauge, hi, Bool.false_eq_true, ↓reduceIte, readSelf _ _ hi]
      rfl
    · apply hr.congr
      rintro ⟨x,v⟩ hx
      rcases halfCases (i := true) (x := x) hx with hi | ⟨u,rfl,_⟩
      · simp [gauge,hi,readSelf _ _ hi]
      · simp only [gauge,show idx (rim u) = false by simp [idx,rim], Bool.false_eq_true,
          ↓reduceIte,readRim]
        exact he u v
  apply (FiberBundle.Prod.isInducing_diag (Q a b).F (Q a b).E (Q c 0).F (Q c 0).E).continuous_iff.mpr
  exact (glueCont a b _ hp (fun z => (gauge e z.1 z.2).1) (fun i => (H i).fst)).prodMk
    (glueCont c 0 _ hp (fun z => (gauge e z.1 z.2).2) (fun i => (H i).snd))

lemma turnRim (h j : ℤ) (u : S3) (v : PairQ) :
    (action (h+1) j u.val (turnEquiv (rim u) v).1, action 0 0 u.val (turnEquiv (rim u) v).2) =
    (action h j u.val v.1, action 1 0 u.val v.2) := by
  have hu := ne_zero_of_mem_unit_sphere u
  simp [turnEquiv,turn,rim,action,zpow_add₀ hu,← invUnit,← mul_assoc, mul_inv_cancel_right₀ hu]

def stepIso (h j : ℤ) : (twoQ h j 1).Iso (twoQ (h+1) j 0) where
  equiv := gauge turnEquiv
  continuous := gaugeCont h j 1 (h+1) j 0 turnEquiv (by
    change Continuous (fun p : S4 × PairQ => turn p.1.val.1 p.1.val.2 p.2)
    unfold turn
    fun_prop) (turnRim h j)
  continuous_inv := by
    have c := gaugeCont (h+1) j 0 h j 1 (fun x => (turnEquiv x).symm) (by
      change Continuous (fun p : S4 × PairQ => turn (star p.1.val.1) (-p.1.val.2) p.2)
      unfold turn
      fun_prop) (by
        intro u v
        simpa only [LinearEquiv.apply_symm_apply] using
          (turnRim h j u ((turnEquiv (rim u)).symm v)).symm)
    apply c.congr
    intro z
    simp only [gauge]
    split <;> rfl

lemma pStep (x : H4) (hx : Function.Bijective (fun n : ℤ => n • x)) (h j : ℤ) :
    pOne μ (Q (h+1) j) = pOne μ (Q h j) + pOne μ (Q 1 0) := by
  have rank (a b c : ℤ) : (twoQ a b c).rank = 4 + 4 := by
    change Module.finrank ℝ (ℍ × ℍ) = _
    rw [Module.finrank_prod, Quaternion.finrank_eq_four]
  have eq := pOne_iso μ (stepIso h j) ((rank h j 1).trans (rank (h+1) j 0).symm)
  unfold twoQ at eq
  rw [pOne_sum μ x hx, pOne_sum μ x hx, pOne_zero μ x hx, add_zero] at eq
  exact eq.symm

lemma pLine (x : H4) (hx : Function.Bijective (fun n : ℤ => n • x)) (h j : ℤ) :
    pOne μ (Q h j) = pOne μ (Q 0 j) + h • pOne μ (Q 1 0) := by
  induction h using Int.induction_on with
  | zero => simp
  | succ n ih => rw [pStep μ x hx, ih, add_zsmul, one_zsmul, add_assoc]
  | pred n ih =>
    apply add_right_cancel (b := pOne μ (Q 1 0))
    rw [← pStep μ x hx, sub_add_cancel, ih, sub_zsmul, one_zsmul]
    abel

lemma pFormula (x : H4) (hx : Function.Bijective (fun n : ℤ => n • x)) (h j : ℤ) :
    pOne μ (Q h j) = (h-j) • pOne μ (Q 1 0) := by
  rw [pLine μ x hx, pOne_conj μ 0 j, neg_zero, pLine μ x hx (-j), pOne_zero μ x hx,
    zero_add, neg_zsmul, sub_zsmul, add_comm]

def Normalization : Prop :=
  ∀ (μ : TOP05.ChernSpec.ZRing) (x : H4), Function.Bijective (fun n : ℤ => n • x) →
    ∃ a : ℤ, (a = 2 ∨ a = -2) ∧ pOne μ (Q 1 0) = a • x

theorem ofNormalization (base : Normalization) : characteristicClassesSpec := by
  refine ⟨bundle, fun h j => ⟨presentsBundle h j, obstruction (presentsBundle h j)⟩, signedEuler, comparisonProof, ?_⟩
  intro μ x hx
  obtain ⟨a,ha,he⟩ := base μ x hx
  refine ⟨a,ha,?_⟩
  intro h j A
  change Complexification (Q h j) at A
  rw [← pOne_eq μ A, pFormula μ x hx, he, ← mul_smul, mul_comm (h-j) a]


abbrev base4 := TopCat.of S4

lemma doubling (V : VBundle ℂ S4) (x : H4)
    (hx : Function.Bijective (fun n : ℤ => n • x))
    (hc : (2 : ℤ) • chern μ V 1 = 0) :
    chern μ (V.sum V) 2 = (2 : ℤ) • chern μ V 2 := by
  letI := (μ.ring base4).gradedRing
  let R := totalC μ V
  have hz : homogeneous base4 0 R = 1 := by
    change DirectSum.of _ (2*0) (totalC μ V (2*0)) = _
    unfold totalC
    rw [total_component _ _ _ (by decide), (Characteristic.complex μ V).2.2.2.1]
    rfl
  have ho (n : ℕ) (hn : ¬ 2 ∣ n) : homogeneous base4 n R = 0 := by
    have hr : R n = 0 := by
      have unit : (1 : HStar ℤ base4) =
          DirectSum.of _ 0 (GradedMonoid.GOne.one : H ℤ base4 0) := rfl
      unfold R totalC total
      rw [unit, DFinsupp.add_apply, DFinsupp.finsetSum_apply,
        DirectSum.of_eq_of_ne _ _ _ (by omega),zero_add]
      apply Finset.sum_eq_zero
      intro j _
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    change DirectSum.of _ n (R n) = 0
    rw [hr,map_zero]
  have ht : (2 : ℤ) • homogeneous base4 2 R = 0 := by
    change (2 : ℤ) • DirectSum.of _ (2*1) (totalC μ V (2*1)) = 0
    unfold totalC
    rw [total_component _ _ _ (by decide),← map_zsmul,hc,map_zero]
  apply sub_eq_zero.mp
  apply cancelTwo x hx
  apply DirectSum.of_injective (β := H ℤ base4) 4
  rw [map_zsmul,map_sub,map_zsmul,map_zero]
  have hh (W : VBundle ℂ S4) : DirectSum.of (H ℤ base4) 4 (chern μ W 2) =
      homogeneous base4 4 (totalC μ W) := by
    change _ = DirectSum.of _ (2*2) (totalC μ W (2*2))
    unfold totalC
    rw [total_component _ _ _ (by decide)]
  have hw : totalC μ (V.sum V) = R * R := whitneyComplex μ V V
  rw [hh,hh,hw,homogeneous_mul]
  change (2 : ℤ) • ((∑ i ∈ Finset.range 5, homogeneous base4 i R * homogeneous base4 (4-i) R)
    - (2 : ℤ) • homogeneous base4 4 R) = 0
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num only [Nat.reduceSub, hz, ho 1 (by decide), ho 3 (by decide),
    zero_mul,one_mul,mul_one,zero_add,add_zero]
  rw [smul_sub,smul_add,smul_add,← smul_mul_assoc,ht,zero_mul,add_zero]
  simp [two_smul]

lemma ofHopf (V : VBundle ℂ S4) (A : Complexification (Q 1 0))
    (split : A.W = V.sum V)
    (anti : ∃ e : V.underlyingReal.Iso V.underlyingReal, ∀ x (c : ℂ) (v : V.E x),
      e.equiv x (c • v) = (fun u : V.E x => star c • u) (e.equiv x v))
    (gen : ∀ μ : TOP05.ChernSpec.ZRing, ∃ l : H4 →ₗ[ℤ] ℤ,
      l (chern μ V 2) = -1) : characteristicClassesSpec := by
  apply ofNormalization
  intro μ x hx
  have ht := comparisonConjugate μ V V anti 1
  rw [pow_one, neg_zsmul, one_zsmul] at ht
  have h2 : (2 : ℤ) • chern μ V 1 = 0 := by
    rw [show (2 : ℤ) = 1 + 1 by decide, add_zsmul, one_zsmul]
    exact eq_neg_iff_add_eq_zero.mp ht
  have hp : pOne μ (Q 1 0) = (-2 : ℤ) • chern μ V 2 := by
    rw [pOne_eq μ A]
    change (-1 : ℤ) • chern μ A.W 2 = _
    rw [split, doubling μ V x hx h2, ← mul_smul]
    norm_num
  obtain ⟨m,hm⟩ := hx.2 (chern μ V 2)
  obtain ⟨l,hl⟩ := gen μ
  change m • x = chern μ V 2 at hm
  rw [← hm, map_zsmul, zsmul_eq_mul, Int.cast_id] at hl
  have hnm : (-l x)*m = 1 := by rw [neg_mul,mul_comm,hl]; decide
  refine ⟨-2*m, ?_, ?_⟩
  · have hu : IsUnit m := isUnit_of_mul_isUnit_right (by rw [hnm]; exact isUnit_one : IsUnit ((-l x)*m))
    rcases Int.isUnit_iff.mp hu with h|h <;> omega
  · rw [hp,← hm,mul_smul]


namespace Hopf
open JointTopology.Bundles.Operations
abbrev C2 := ℂ × ℂ
def coord : C2 ≃ₗ[ℝ] ℍ where
  toFun z := ⟨z.1.re,z.1.im,z.2.re,-z.2.im⟩
  invFun q := (⟨q.re,q.imI⟩,⟨q.imJ,-q.imK⟩)
  left_inv := by intro z; simp
  right_inv := by intro q; simp
  map_add' := by intro v w; ext <;> simp [add_comm]
  map_smul' := by intro r v; ext <;> simp

def scalar (c : ℂ) : ℍ := ⟨c.re,c.im,0,0⟩
lemma coord_smul (c : ℂ) (v : C2) : coord (c • v) = coord v * scalar c := by
  ext <;> simp [coord,scalar] <;> ring

abbrev E := bundle 1 0
abbrev L (i k : Bool) (x : S4) := E.coordChange i k x
lemma left (i k : Bool) (x : S4) (v : ℍ) : L i k x v = L i k x 1 * v := by
  cases i <;> cases k
  · exact (one_mul v).symm
  · change _ * v * (_ : ℍ) ^ (0 : ℤ) = (_ * 1 * (_ : ℍ) ^ (0 : ℤ)) * v
    simp
  · change _ * v * (_ : ℍ) ^ (-(0 : ℤ)) = (_ * 1 * (_ : ℍ) ^ (-(0 : ℤ))) * v
    simp
  · exact (one_mul v).symm

def change (i k : Bool) (x : S4) : C2 →ₗ[ℂ] C2 where
  toFun v := coord.symm (L i k x (coord v))
  map_add' := by intros; simp
  map_smul' := by
    intro c v
    apply coord.injective
    simp only [RingHom.id_apply,coord_smul,LinearEquiv.apply_symm_apply]
    rw [left,left i k x (coord v), mul_assoc]

def core : VectorBundleCore ℂ S4 C2 Bool where
  baseSet := E.baseSet
  isOpen_baseSet := E.isOpen_baseSet
  indexAt := E.indexAt
  mem_baseSet_at := E.mem_baseSet_at
  coordChange i k x := (change i k x).toContinuousLinearMap
  coordChange_self i x hx v := by
    change coord.symm (L i i x (coord v)) = v
    rw [E.coordChange_self i x hx, LinearEquiv.symm_apply_apply]
  coordChange_comp i k l x hx v := by
    change coord.symm (L k l x (coord (coord.symm (L i k x (coord v))))) =
      coord.symm (L i l x (coord v))
    rw [LinearEquiv.apply_symm_apply,E.coordChange_comp i k l x hx]
  continuousOn_coordChange i k := by
    rw [continuousOn_clm_apply]
    intro v
    exact coord.symm.toContinuousLinearEquiv.continuous.comp_continuousOn
      ((continuousOn_clm_apply.mp (E.continuousOn_coordChange i k)) (coord v))

def hopfPlane : VBundle ℂ S4 where
  F := C2
  E := core.Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup C2)
  smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ C2)

abbrev T (i k : Bool) (x : S4) := core.coordChange i k x
lemma intertwine (i k : Bool) (x : S4) (v : C2) :
    coord (T i k x v) = L i k x (coord v) :=
  coord.apply_symm_apply _

def constantIso (U W : VBundle ℝ S4) (e : ∀ x, U.E x ≃ₗ[ℝ] W.E x)
    (f : U.F ≃ₗ[ℝ] W.F)
    (he : ∀ i x v, (tr W i ⟨x,e x v⟩).2 = f (tr U i ⟨x,v⟩).2) : U.Iso W where
  equiv := e
  continuous := viaCharts U W _ (fun _ => rfl) f f.toContinuousLinearEquiv.continuous
    (fun i p _ _ => he i p.1 p.2)
  continuous_inv := by
    apply viaCharts W U _ (fun _ => rfl) f.symm f.symm.toContinuousLinearEquiv.continuous
    rintro i ⟨x,v⟩ _ _
    apply f.injective
    rw [LinearEquiv.apply_symm_apply,← he,LinearEquiv.apply_symm_apply]

def underlying : hopfPlane.underlyingReal.Iso (Q 1 0) :=
  constantIso _ _ (fun _ => coord) coord fun i x v =>
    (intertwine (E.indexAt x) (E.indexAt i) x v).symm

def J : C2 ≃ₗ[ℝ] C2 where
  toFun z := (-star z.2,star z.1)
  invFun z := (star z.2,-star z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  map_add' := by intros; simp [add_comm]
  map_smul' := by intros; simp

def jQ : ℍ := ⟨0,0,1,0⟩
lemma mulJ (v : C2) : coord (J v) = coord v * jQ := by
  ext <;> simp [J,coord,jQ]

lemma commuteJ (i k : Bool) (x : S4) (v : C2) :
    T i k x (J v) = J (T i k x v) := by
  apply coord.injective
  rw [intertwine,mulJ,mulJ,intertwine,left,left i k x (coord v),mul_assoc]

def antiIso : hopfPlane.underlyingReal.Iso hopfPlane.underlyingReal :=
  constantIso _ _ (fun _ => J) J fun i x v =>
    commuteJ (E.indexAt x) (E.indexAt i) x v

lemma anti (x : S4) (c : ℂ) (v : hopfPlane.E x) :
    antiIso.equiv x (c • v) = (fun u : hopfPlane.E x => star c • u) (antiIso.equiv x v) := by
  change J (c • (show C2 from v)) = star c • J v
  simp [J]

def iQ : ℍ := ⟨0,1,0,0⟩
def mix : PairQ ≃ₗ[ℝ] PairQ where
  toFun z := (z.1 + z.2, (z.2-z.1) * iQ)
  invFun z := ((2:ℝ)⁻¹ • (z.1 + z.2*iQ), (2:ℝ)⁻¹ • (z.1 - z.2*iQ))
  left_inv := by intro z; ext <;> simp [iQ] <;> ring
  right_inv := by intro z; ext <;> simp [iQ] <;> ring
  map_add' := by intro v w; simp [add_mul,sub_mul]; constructor <;> abel
  map_smul' := by intro r v; simp [smul_add, ← smul_sub]

def phi : (C2 × C2) ≃ₗ[ℝ] PairQ := (coord.prodCongr (J.trans coord)).trans mix
lemma phi_apply (v w : C2) :
    phi (v,w) = (coord v + coord w * jQ, (coord w * jQ - coord v) * iQ) := by
  rw [← mulJ]
  rfl

def parts : (hopfPlane.sum hopfPlane).underlyingReal.Iso ((Q 1 0).sum (Q 1 0)) := by
  apply constantIso _ _ (fun _ => phi) phi
  rintro i x ⟨v,w⟩
  let a := E.indexAt x
  let b := E.indexAt i
  change (L a b x (phi (v,w)).1, L a b x (phi (v,w)).2) = phi (T a b x v,T a b x w)
  rw [phi_apply,phi_apply,intertwine,intertwine]
  rw [left a b x, left a b x ((coord w * jQ - coord v) * iQ), left a b x (coord v), left a b x (coord w)]
  simp only [mul_add,mul_sub,← mul_assoc]

lemma scalarLaw (c : ℂ) (v w : C2) :
    phi (c • v,c • w) = (c.re • (phi (v,w)).1 - c.im • (phi (v,w)).2,
      c.im • (phi (v,w)).1 + c.re • (phi (v,w)).2) := by
  rw [phi_apply,phi_apply,coord_smul,coord_smul]
  generalize coord v = a
  generalize coord w = b
  ext <;> simp [scalar,iQ,jQ] <;> ring

open private flip from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
def extension : Complexification (Q 1 0) where
  W := hopfPlane.sum hopfPlane
  rank := by
    change Module.finrank ℂ (C2 × C2) = (vectorBundle 1 0).rank
    simp [C2, Module.finrank_prod, vectorBundle_rank]
  parts := parts
  action x c v := scalarLaw c v.1 v.2
  conj := {
    equiv := fun x => ((parts.equiv x).trans ((flip (Q 1 0)).equiv x)).trans (parts.equiv x).symm
    continuous := parts.continuous_inv.comp ((flip (Q 1 0)).continuous.comp parts.continuous)
    continuous_inv := parts.continuous_inv.comp ((flip (Q 1 0)).continuous_inv.comp parts.continuous) }
  coords x v := (parts.equiv x).apply_symm_apply _

end Hopf
namespace Hopf
open JointTopology.Bundles.Operations
open JointTopology.Bundles hiding VBundle
open scoped Classical
variable {X : Type} [TopologicalSpace X]

def D (v w : ℍ) := ‖v‖^2 + ‖w‖^2
def proj (v w : ℍ) : ℍ × ℝ :=
  ((2 / D v w) • (w * star v), (‖v‖^2 - ‖w‖^2) / D v w)

lemma posD {v w : ℍ} (h : v ≠ 0 ∨ w ≠ 0) : 0 < D v w := by
  unfold D
  rcases h with h|h <;> positivity

lemma proj_mem (v w : ℍ) (h : v ≠ 0 ∨ w ≠ 0) :
    ‖(proj v w).1‖ ^ 2 + (proj v w).2 ^ 2 = 1 := by
  have hd := posD h
  simp only [proj,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < 2 / D v w by positivity),
    norm_mul,norm_star]
  field_simp
  unfold D
  ring

lemma proj_mul (v w a : ℍ) (h : a ≠ 0) : proj (v*a) (w*a) = proj v w := by
  have ha := norm_ne_zero_iff.mpr h
  have hd : D (v*a) (w*a) = D v w * ‖a‖^2 := by simp [D,norm_mul,mul_pow,add_mul]
  unfold proj
  rw [hd,star_mul,← mul_assoc, mul_assoc w a, Quaternion.self_mul_star,
    Quaternion.mul_coe_eq_smul, Quaternion.normSq_eq_norm_mul_self, ← sq, smul_mul_assoc,
    smul_smul, div_mul_eq_div_div,div_mul_cancel₀ _ (pow_ne_zero 2 ha),
    norm_mul,norm_mul,mul_pow,mul_pow,← sub_mul,mul_div_mul_right _ _ (pow_ne_zero 2 ha)]

lemma equator (v w : ℍ) (h : v ≠ 0 ∨ w ≠ 0) {u : S3} (he : proj v w = (u.val,0)) :
    u.val * v = w := by
  have hd := posD h
  have ht : (‖v‖^2 - ‖w‖^2) / D v w = 0 := congrArg Prod.snd he
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right hd.ne')
  have hu : (2 / D v w) • (w * star v) = u.val := congrArg Prod.fst he
  rw [← hu,smul_mul_assoc,mul_assoc,Quaternion.star_mul_self,Quaternion.mul_coe_eq_smul,
    Quaternion.normSq_eq_norm_mul_self,← sq, smul_smul,div_mul_eq_mul_div,
    show 2 * ‖v‖^2 = D v w by unfold D; rw [heq]; ring,div_self hd.ne',one_smul]
open Frames
/-- Two pairs of complex linear coordinates on a line with no common zero.
They define a quaternionic line, hence a map into the four-sphere. -/
structure Pencil (B : VBundle ℂ X) where
  rank : B.rank = 1
  a : ∀ x, B.E x →ₗ[ℂ] C2
  b : ∀ x, B.E x →ₗ[ℂ] C2
  ca : Continuous (fun z : B.Total => a z.1 z.2)
  cb : Continuous (fun z : B.Total => b z.1 z.2)
  nz : ∀ x v, v ≠ 0 → coord (a x v) ≠ 0 ∨ coord (b x v) ≠ 0

namespace Pencil
variable {B : VBundle ℂ X} (P : Pencil B)
lemma rankOne (r : B.rank = 1) (x : X) : Module.finrank ℂ (B.E x) = 1 :=
  (VectorBundle.finrank_eq ℂ B.F B.E x).trans r

def unitVec (_r : B.rank = 1) : Std ℂ B.rank := fun _ => 1

lemma unitNe (r : B.rank = 1) : unitVec r ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h ⟨0,by omega⟩ : (1:ℂ) = 0)

def pick (x : X) := (coordinates B (tr B x) x
  (FiberBundle.mem_baseSet_trivializationAt _ _ _)).symm (unitVec P.rank)

lemma pick_ne (x : X) : P.pick x ≠ 0 := by
  unfold pick
  exact (map_ne_zero_iff _ (LinearEquiv.injective _)).mpr (unitNe P.rank)

def base (x : X) : S4 := ⟨proj (coord (P.a x (P.pick x))) (coord (P.b x (P.pick x))),
  proj_mem _ _ (P.nz x _ (P.pick_ne x))⟩

lemma value (x : X) (v : B.E x) (h : v ≠ 0) :
    (P.base x).val = proj (coord (P.a x v)) (coord (P.b x v)) := by
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v h).mp (rankOne P.rank x) (P.pick x)
  have hn : scalar c ≠ 0 := by
    intro he
    have hz : c = 0 := Complex.ext (congrArg (fun q : ℍ => q.re) he) (congrArg (fun q : ℍ => q.imI) he)
    exact P.pick_ne x (hc.symm.trans (by rw [hz,zero_smul]))
  unfold base
  simp only [← hc,map_smul,coord_smul,proj_mul _ _ _ hn]

lemma baseCont : Continuous P.base := by
  apply FrameEquivalence.localCont
  intro x
  let e := tr B x
  refine ⟨e.baseSet,e.open_baseSet,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  let s := fun y : e.baseSet => (coordinates B e y.val y.property).symm (unitVec P.rank)
  have hs : Continuous (fun y : e.baseSet => (⟨y.val,s y⟩ : B.Total)) :=
    from_std B e continuous_subtype_val (fun y => y.property) continuous_const
  have hn (y) : s y ≠ 0 :=
    (map_ne_zero_iff _ (LinearEquiv.injective _)).mpr (unitNe P.rank)
  let v := fun y : e.baseSet => coord (P.a y.val (s y))
  let w := fun y : e.baseSet => coord (P.b y.val (s y))
  have cv : Continuous v := coord.toContinuousLinearEquiv.continuous.comp (P.ca.comp hs)
  have cw : Continuous w := coord.toContinuousLinearEquiv.continuous.comp (P.cb.comp hs)
  have cd : Continuous (fun y => D (v y) (w y)) := by unfold D; fun_prop
  have hd (y : e.baseSet) : D (v y) (w y) ≠ 0 := (posD (P.nz _ _ (hn y))).ne'
  have cp : Continuous (fun y => proj (v y) (w y)) :=
    ((continuous_const.div cd hd).smul (cw.mul cv.star)).prodMk
      (((cv.norm.pow 2).sub (cw.norm.pow 2)).div cd hd)
  exact continuous_induced_rng.mpr (cp.congr fun y => (P.value y.val _ (hn y)).symm)

def f : C(X,S4) := ⟨P.base,P.baseCont⟩
def line (x : X) : B.E x →ₗ[ℂ] C2 := if idx (P.base x) then P.b x else P.a x

lemma line_ne (x : X) (v : B.E x) (hv : v ≠ 0) : P.line x v ≠ 0 := by
  have e := congrArg Prod.snd (P.value x v hv)
  let a := coord (P.a x v)
  let b := coord (P.b x v)
  change (P.base x).val.2 = (‖a‖^2 - ‖b‖^2) / D a b at e
  have hd : 0 < D a b := posD (P.nz x v hv)
  unfold line idx
  simp only [decide_eq_true_eq,e]
  split
  · rename_i h
    intro hz
    have hb : b = 0 := by simp [b,hz]
    exact (not_lt.mpr (div_nonneg (by rw [hb]; simp) hd.le)) h
  · rename_i h
    intro hz
    have ha : a = 0 := by simp [a,hz]
    have hb : b ≠ 0 := (P.nz x v hv).resolve_left (not_not.mpr ha)
    exact h (div_neg_of_neg_of_pos (by rw [ha,norm_zero]; nlinarith [norm_pos_iff.mpr hb]) hd)

lemma line_read (i : Bool) (x : X) (v : B.E x) (h : P.base x ∈ half i) :
    readQ 1 0 i (P.base x) (coord (P.line x v)) = coord ((if i then P.b x else P.a x) v) := by
  rcases halfCases h with hi|⟨u,hu,rfl⟩
  · rw [readSelf _ _ hi,line,hi]
  by_cases hv : v = 0
  · simp [hv,readQ]
  have he := (P.value x v hv).symm.trans (congrArg Subtype.val hu)
  rw [line,hu,readRim]
  simp [idx,rim,action,equator _ _ (P.nz x v hv) (u := u) he]

lemma lineCont : Continuous (fun z : B.Total =>
    (⟨P.f z.1,P.line z.1 z.2⟩ : hopfPlane.Total)) := by
  have hb := P.baseCont.comp (FiberBundle.continuous_proj B.F B.E)
  have H : Continuous (fun z : B.Total =>
      (⟨P.base z.1,coord (P.line z.1 z.2)⟩ : (Q 1 0).Total)) := by
    apply glueCont _ _ _ hb
    intro i
    have c : Continuous (fun z : B.Total => coord ((if i then P.b z.1 else P.a z.1) z.2)) := by
      cases i
      · exact coord.toContinuousLinearEquiv.continuous.comp P.ca
      · exact coord.toContinuousLinearEquiv.continuous.comp P.cb
    exact c.continuousOn.congr fun z hz => P.line_read i z.1 z.2 hz
  apply (underlying.continuous_inv.comp H).congr
  intro z
  change (⟨P.base z.1,coord.symm (coord (P.line z.1 z.2))⟩ : hopfPlane.Total) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl
end Pencil
open JointTopology.OrientedTorus
open private combinationCont inverseFamily antiAdd antiDual antiMul antiZero antiCont from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_4

lemma rankFiber (B : VBundle ℝ X) (x : X) : Module.finrank ℝ (B.E x) = B.rank :=
  VectorBundle.finrank_eq ℝ B.F B.E x

def makeRealIso (B C : VBundle ℝ X) (hr : B.rank = C.rank)
    (l : ∀ x, B.E x →ₗ[ℝ] C.E x) (hn : ∀ x v, l x v = 0 → v = 0)
    (hc : Continuous (fun z : B.Total => (⟨z.1,l z.1 z.2⟩ : C.Total))) : B.Iso C := by
  let e (x : X) := LinearEquiv.ofInjectiveOfFinrankEq (l x)
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (hn x)))
    ((rankFiber B x).trans (hr.trans (rankFiber C x).symm))
  exact ⟨e,hc,inverseFamily B C (ContinuousMap.id X) (fun x => (e x).toContinuousLinearEquiv)
    hr hc C.proj (FiberBundle.continuous_proj C.F C.E) (fun z => z.2) continuous_id⟩

variable {B : VBundle ℂ X}
lemma dualRank (r : B.rank = 1) : B.dual.rank = 1 := by
  obtain ⟨_,l,_⟩ := complexLine
  exact (l B r).2.2.1.choose

def herm (g : B.Metric) (r : B.rank = 1) : B.underlyingReal.Iso B.dual.underlyingReal := by
  apply makeRealIso _ _ (by rw [Comparison.realRank,Comparison.realRank,dualRank r,r])
    (fun x => { toFun := antiDual B g x
                map_add' := antiAdd B g x
                map_smul' := by
                  intro c v
                  change antiDual B g x ((c : ℂ) • (show B.E x from v)) = (c : ℂ) • antiDual B g x v
                  rw [antiMul,show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c] })
    (antiZero B g)
  exact antiCont B g (LineClass.continuousHom B (VBundle.scalar ℂ X) B.proj
    (FiberBundle.continuous_proj B.F B.E))

lemma herm_inv (g : B.Metric) (r : B.rank = 1) (x : X) (c : ℂ) (v : B.dual.E x) :
    ((herm g r).equiv x).symm (c • v) =
      (fun u : B.E x => star c • u) (((herm g r).equiv x).symm v) := by
  apply ((herm g r).equiv x).injective
  rw [LinearEquiv.apply_symm_apply]
  change c • v = antiDual B g x (star c • (show B.E x from ((herm g r).equiv x).symm v))
  rw [antiMul,star_star]
  exact congrArg (fun w : B.dual.E x => c • w) (((herm g r).equiv x).apply_symm_apply v).symm

namespace Pencil
variable (P : Pencil B) (g : B.Metric)
abbrev pull := hopfPlane.pullback P.f
/-- The two summands map to a complex line and its image by right multiplication by j. -/
def join (x : X) : (B.sum B.dual).E x →ₗ[ℂ] P.pull.E x where
  toFun v := P.line x v.1 + J (P.line x (((herm g P.rank).equiv x).symm v.2))
  map_add' := by
    intro v w
    change P.line x (v.1+w.1) + J (P.line x (((herm g P.rank).equiv x).symm (v.2+w.2))) = _
    rw [map_add,map_add,map_add,map_add]
    exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro c v
    have hj (a : C2) : J (star c • a) = c • J a := by simp [J]
    change P.line x (c • v.1) + J (P.line x (((herm g P.rank).equiv x).symm (c • v.2))) =
      c • (P.line x v.1 + J (P.line x (((herm g P.rank).equiv x).symm v.2)))
    rw [herm_inv, map_smul, map_smul, hj, smul_add]

lemma join_kernel (x : X) (v : (B.sum B.dual).E x) (h : P.join g x v = 0) : v = 0 := by
  let w : B.E x := ((herm g P.rank).equiv x).symm v.2
  change P.line x v.1 + J (P.line x w) = (0 : C2) at h
  by_cases hw : w = 0
  · rw [hw,map_zero,map_zero,add_zero] at h
    apply Prod.ext
    · exact not_not.mp (fun hv => P.line_ne x v.1 hv h)
    · exact ((herm g P.rank).equiv x).symm.injective (hw.trans (map_zero _).symm)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp (rankOne P.rank x) v.1
  have hh := congrArg coord h
  rw [← hc,map_smul,map_add,map_zero,coord_smul,mulJ,← mul_add] at hh
  have hu := (mul_eq_zero.mp hh).resolve_left ((map_ne_zero_iff _ coord.injective).mpr (P.line_ne x w hw))
  have bad := congrArg (fun q : ℍ => q.imJ) hu
  simp [scalar,jQ] at bad

set_option maxHeartbeats 400000 in
lemma join_cont : Continuous (fun z : (B.sum B.dual).Total =>
    (⟨z.1,P.join g z.1 z.2⟩ : P.pull.Total)) := by
  have hd := (FiberBundle.Prod.isInducing_diag B.F B.E B.dual.F B.dual.E).continuous
  have hfst : Continuous (fun z : (B.sum B.dual).Total => (⟨z.1,z.2.1⟩ : B.Total)) := hd.fst
  have hsnd : Continuous (fun z : (B.sum B.dual).Total => (⟨z.1,z.2.2⟩ : B.dual.Total)) := hd.snd
  have hleft := P.lineCont.comp hfst
  have hright := antiIso.continuous.comp (P.lineCont.comp ((herm g P.rank).continuous_inv.comp hsnd))
  have hp := FiberBundle.continuous_proj (B.sum B.dual).F (B.sum B.dual).E
  apply into hopfPlane P.f hp
  have h1 : Continuous (fun z : (B.sum B.dual).Total => (⟨P.f z.1,P.line z.1 z.2.1⟩ : hopfPlane.Total)) := hleft
  have h2 : Continuous (fun z : (B.sum B.dual).Total => (⟨P.f z.1,J (P.line z.1 (((herm g P.rank).equiv z.1).symm z.2.2))⟩ : hopfPlane.Total)) := hright
  have hc := combinationCont hopfPlane (fun z : (B.sum B.dual).Total => P.f z.1)
    (P.f.continuous.comp hp) (fun z => P.line z.1 z.2.1)
    (fun z => J (P.line z.1 (((herm g P.rank).equiv z.1).symm z.2.2))) 1
    h1 h2
  simp only [one_smul] at hc
  exact hc

lemma rankJoin : (B.sum B.dual).rank = P.pull.rank := by
  change Module.finrank ℂ (B.F × B.dual.F) = Module.finrank ℂ (ℂ × ℂ)
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]
  exact congrArg₂ Nat.add P.rank (dualRank P.rank)

def splitIso : (B.sum B.dual).Iso P.pull := by
  let e := makeRealIso (B.sum B.dual).underlyingReal P.pull.underlyingReal
    (by rw [Comparison.realRank, Comparison.realRank,P.rankJoin])
    (fun x => { toFun := P.join g x
                map_add' := map_add (P.join g x)
                map_smul' := fun c v => map_smul (P.join g x) (c : ℂ) (show (B.sum B.dual).E x from v) })
    (P.join_kernel g) (P.join_cont g)
  exact ⟨fun x => { toAddEquiv := (e.equiv x).toAddEquiv,
                    map_smul' := map_smul (P.join g x) }, e.continuous,e.continuous_inv⟩
end Pencil

open ProjectiveFormula
variable (ν : TOP05.ChernSpec.ZRing)

lemma line_total (B : VBundle ℂ X) (h : B.rank = 1) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    totalC ν B = 1 + DirectSum.of _ 2 (chern ν B 1) := by
  letI := (ν.ring (TopCat.of X)).gradedRing
  unfold totalC total
  let j : Fin B.rank := ⟨0,by omega⟩
  rw [Finset.sum_eq_single j]
  · unfold liftCoeff chern
    rw [← (Characteristic.complex ν B).2.2.1 j,show B.rank - j.val = 1 by simp [j,h]]
  · intro i _ ne
    exact False.elim (ne (Fin.ext (by dsimp [j]; omega)))
  · simp

lemma split_c2 (P : Pencil B) (g : B.Metric) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    DirectSum.of _ 4 (hPullback ℤ (TopCat.ofHom P.f) 4 (chern ν hopfPlane 2)) =
      -(DirectSum.of (H ℤ (TopCat.of X)) 2 (chern ν B 1))^2 := by
  let Y := TopCat.of X
  letI := (ν.ring Y).gradedRing
  have hi : chern ν (B.sum B.dual) 2 = chern ν P.pull 2 :=
    ProjectiveIso.classes_eq (P.splitIso g) P.rankJoin ν (by decide : 0 < 2) complex_scalarSign
      (Characteristic.complex ν _) (Characteristic.complex ν _) 2
  have he : chern ν P.pull 2 = hPullback ℤ (TopCat.ofHom P.f) 4 (chern ν hopfPlane 2) :=
    (Characteristic.complex ν hopfPlane).2.2.2.2.2 P.f 2
  have hc : chern ν B.dual 1 = -chern ν B 1 := by
    obtain ⟨_,law,_⟩ := complexLine
    obtain ⟨r,e⟩ := (law B P.rank).2.2.1
    rw [(law _ r).2.1 ν,e,(law _ P.rank).2.1 ν]
  rw [← he,← hi]
  change DirectSum.of (H ℤ Y) (2*2) (classes ν (d := 2)
    (fun z => (z 0 : ℂ) + Complex.I * z 1) (B.sum B.dual) 2) = _
  rw [← total_component _ _ _ (by decide)]
  have hw : totalC ν (B.sum B.dual) = totalC ν B * totalC ν B.dual := whitneyComplex ν B B.dual
  rw [line_total ν B P.rank, line_total ν _ (dualRank P.rank),hc,map_neg] at hw
  let t := DirectSum.of (H ℤ Y) 2 (chern ν B 1)
  have ht : totalC ν (B.sum B.dual) = 1 + -(t*t) := by
    rw [hw,add_mul,one_mul,mul_add,mul_one,mul_neg]; unfold t; abel
  change homogeneous Y 4 (totalC ν (B.sum B.dual)) = -(t^2)
  have h1 : (1 : HStar ℤ Y) = DirectSum.of _ 0 (GradedMonoid.GOne.one : H ℤ Y 0) := rfl
  rw [ht,map_add,map_neg,h1,homogeneous_of,ite_eq_right (by decide),zero_add,sq]
  unfold t
  rw [DirectSum.of_mul_of,homogeneous_of,ite_eq_left rfl]

open ProjectiveProducts
abbrev CP := Bundles.Projective.Lines ℂ 3
abbrev Y3 := ProjectiveProducts.power (ProjectiveRingSpec.X ℂ 3) 1
abbrev π3 := ProjectiveProducts.proj (ProjectiveRingSpec.X ℂ 3) (0 : Fin 1)
abbrev incl3 := ProjectiveProducts.stage ℂ 3

lemma finite_support (p : CP) (v : p.space) (k : ℕ) (hk : 4 ≤ k) : v.val k = 0 := by
  obtain ⟨a,ha⟩ := p.represented
  obtain ⟨N,hN,hz,_⟩ := a.orth
  have hm : v.val ∈ LinearMap.range a.eval := (congrArg (fun U : Submodule ℂ (ℕ → ℂ) => v.val ∈ U) ha).mpr v.property
  obtain ⟨w,hw⟩ := hm
  rw [← hw]
  exact hz w k (le_trans (WithTop.coe_le_coe.mp hN) hk)

variable (U : VBundle ℂ (LineSpaces.Infinite ℂ))
abbrev L3 := (U.pullback incl3.hom).pullback π3.hom

def rep3 (u : LineEuler.InSpan U (fun p => p.space)) :
    LineEuler.InSpan (L3 U) (fun p => (p 0).space) where
  lin p := u.lin (incl3 (p 0))
  cont j := ((u.cont j).comp (Pullback.continuous_lift U.F U.E incl3.hom)).comp
    (Pullback.continuous_lift (U.pullback incl3.hom).F (U.pullback incl3.hom).E π3.hom)

def blocks (u : LineEuler.InSpan U (fun p => p.space)) (r : U.rank = 1) :
    Pencil (L3 U) where
  rank := r
  a x := {
    toFun := fun v => (((rep3 U u).lin x v).val 0,((rep3 U u).lin x v).val 1)
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }
  b x := {
    toFun := fun v => (((rep3 U u).lin x v).val 2,((rep3 U u).lin x v).val 3)
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }
  ca := ((rep3 U u).cont 0).prodMk ((rep3 U u).cont 1)
  cb := ((rep3 U u).cont 2).prodMk ((rep3 U u).cont 3)
  nz := by
    intro x v hv
    by_contra! h
    let w := (rep3 U u).lin x v
    have a : (w.val 0,w.val 1) = (0 : C2) := coord.injective (h.1.trans (map_zero _).symm)
    have b : (w.val 2,w.val 3) = (0 : C2) := coord.injective (h.2.trans (map_zero _).symm)
    apply hv
    apply ((rep3 U u).lin x).injective
    rw [map_zero]
    apply Subtype.ext
    funext k
    by_cases hk : 4 ≤ k
    · exact finite_support (x 0) w k hk
    interval_cases k
    · exact congrArg Prod.fst a
    · exact congrArg Prod.snd a
    · exact congrArg Prod.fst b
    · exact congrArg Prod.snd b

def exp2 : Exponents 1 2 4 (· ≤ 3) :=
  ⟨fun _ => 2, fun _ => (by decide : 2 ≤ (3:ℕ)), by simp⟩

lemma detects (T : Products (K := ℂ) ν (chern ν U 1)) :
    letI := (ν.ring Y3).gradedRing
    ∃ l : H ℤ Y3 4 →ₗ[ℤ] ℤ, ∀ a : H ℤ Y3 4,
      DirectSum.of _ 4 a = -(DirectSum.of (H ℤ Y3) 2 (chern ν (L3 U) 1))^2 → l a = -1 := by
  letI := (ν.ring Y3).gradedRing
  obtain ⟨b,hb⟩ := (T 1).2 3 |>.2.2 4
  refine ⟨(Finsupp.lapply exp2).comp b.repr.toLinearMap, ?_⟩
  intro a h
  have ht := hb exp2
  have he : chern ν (L3 U) 1 = hPullback ℤ π3 2
      (hPullback ℤ incl3 2 (chern ν U 1)) := by
    have e := (Characteristic.complex ν (U.pullback incl3.hom)).2.2.2.2.2 π3.hom 1
    rw [(Characteristic.complex ν U).2.2.2.2.2 incl3.hom 1] at e
    exact e
  have ha : a = -(b exp2) := by
    apply DirectSum.of_injective (β := H ℤ Y3) 4
    rw [h,he,map_neg,ht]
    simp [List.ofFn_succ,exp2,π3,incl3]
  rw [ha,map_neg]
  change -(b.repr (b exp2) exp2) = _
  simp

/-- Detect the second Chern class by pulling back to CP³. The pulled-back
plane is the tautological line plus its dual, so the degree-four coordinate is -1. -/
lemma primitive : ∃ l : H4 →ₗ[ℤ] ℤ, l (chern ν hopfPlane 2) = -1 := by
  obtain ⟨U,t,r,T⟩ := UniversalLinePowers.complex ν
  obtain ⟨u⟩ := LineEuler.spanRepresentation FrameEquivalence.frameEquivalence
    Grass.Charts.union_columns U t
  obtain ⟨_,_,_,m,_⟩ := t
  let g := pullMetric (U.pullback incl3.hom) π3.hom (pullMetric U incl3.hom m)
  let P := blocks U u r
  obtain ⟨l,hl⟩ := detects ν U T
  exact ⟨l.comp (hPullback ℤ (TopCat.ofHom P.f) 4),hl _ (split_c2 ν P g)⟩
end Hopf

theorem characteristicClasses : characteristicClassesSpec :=
  ofHopf Hopf.hopfPlane Hopf.extension rfl ⟨Hopf.antiIso, Hopf.anti⟩ Hopf.primitive

end IndexGeometry.TOP08.QuaternionClutch
