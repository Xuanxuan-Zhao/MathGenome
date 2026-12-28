import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiagonalProjection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGysinLeftAction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains P202Specs.SingularChains
  P202Specs.CompactOrientation P202Specs.LocalOrientation
namespace JointTopology.BDiagonal
open BundleOrientationSpec EmbeddingSpec ThomSpec LocalSystems BDiagonalSpec
open private absChain abs_boundary cycle_bd from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
open P202Specs.SpheresDisks
variable {X : TopCat.{0}} {n : ℕ}
private abbrev bd (X : TopCat.{0}) (n : ℕ) : Chains ℚ X (n+1) →ₗ[ℚ] Chains ℚ X n := P202Specs.SingularChains.boundary ℚ ℚ X n
private abbrev E (X : TopCat.{0}) (n : ℕ) := Compare.evaluate X (ModuleCat.of ℚ ℚ) n
private lemma evalD (a : Cochain (X := X) (constLine ℚ X) n) (c : Chains ℚ X (n+1)) :
    E X (n+1) (coboundary (constLine ℚ X) n a) c = E X n a (bd X n c) :=
  ((Compare.constants (ModuleCat.of ℚ ℚ) n).1 X).2.2.2 a c

private lemma evalEq (a b : Z (X := X) (constLine ℚ X) (n+1))
    (h : (Submodule.Quotient.mk a : Coh (X := X) (constLine ℚ X) _) = Submodule.Quotient.mk b)
    (c : Chains ℚ X (n+1)) (hc : bd X n c = 0) :
    E X _ a.val.val c = E X _ b.val.val c := by
  have hm := (Submodule.Quotient.eq _).mp h
  change a.val - b.val ∈ boundaries ℚ (absPair X) (constLine ℚ X) (n+1) at hm
  obtain ⟨u,hu⟩ := hm
  have he : coboundary (constLine ℚ X) n u.val = a.val.val - b.val.val := congrArg Subtype.val hu
  apply sub_eq_zero.mp
  rw [← LinearMap.sub_apply, ← map_sub, ← he,evalD,hc,map_zero]

private lemma factor {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (f : A →ₗ[ℚ] B) (g : A →ₗ[ℚ] ℚ) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ l : B →ₗ[ℚ] ℚ, ∀ x, l (f x) = g x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := (g.comp s).exists_extend
  refine ⟨l,fun x => ?_⟩
  have e : l (f x) = g (s (f.rangeRestrict x)) := LinearMap.congr_fun hl (f.rangeRestrict x)
  rw [e]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

private lemma detect (a : Z (X := X) (constLine ℚ X) (n+1))
    (h : ∀ c : Chains ℚ X (n+1), bd X n c = 0 → E X _ a.val.val c = 0) :
    (Submodule.Quotient.mk a : Coh (X := X) (constLine ℚ X) _) = 0 := by
  obtain ⟨l,hl⟩ := factor (bd X n) (E X _ a.val.val) h
  let b := (E X n).symm l
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change a.val ∈ boundaries ℚ (absPair X) (constLine ℚ X) (n+1)
  refine ⟨⟨b, fun s hs => False.elim (hs (Convexity.StdSimplex.single 0))⟩,Subtype.ext ?_⟩
  change coboundary (constLine ℚ X) n b = a.val.val
  apply (E X _).injective
  apply LinearMap.ext
  intro c
  rw [evalD,show E X n b = l from LinearEquiv.apply_symm_apply _ _]
  exact hl c

private lemma absClosed (c : Chains ℚ X (n+1)) (hc : bd X n c = 0) :
    (ordinaryComplex ℚ ℚ X).d (↑(n+1 : ℕ)) (↑(n+1 : ℕ)-1) (absChain ℚ c) = 0 := by
  rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega,abs_boundary]
  change absChain ℚ (X := X) (m := n) (bd X n c) = 0
  rw [hc]
  exact map_zero _

private lemma topDetect (z : Chains ℚ X (n+1)) (hz : bd X n z = 0)
    (hg : IsGenerator ℚ (classOf ℚ _ _ _ (absClosed z hz)))
    (a : Z (X := X) (constLine ℚ X) (n+1)) (ha : E X _ a.val.val z = 0) :
    (Submodule.Quotient.mk a : Coh (X := X) (constLine ℚ X) _) = 0 := by
  apply detect
  intro c hc
  let K := ordinaryComplex ℚ ℚ X
  let i : ℤ := ↑(n+1 : ℕ)
  let cy (b : Chains ℚ X (n+1)) (h : bd X n b = 0) : K.cycles i :=
    K.cyclesMk (absChain ℚ b) (i-1) ((ComplexShape.down ℤ).next_eq' (by simp [i])) (absClosed b h)
  have ic (b : Chains ℚ X (n+1)) (h : bd X n b = 0) :
      K.iCycles i (cy b h) = absChain ℚ b := K.i_cyclesMk _ _ _ _
  obtain ⟨r,hr⟩ := hg.2 (K.homologyπ i (cy c hc))
  have he : K.homologyπ i (cy c hc - r • cy z hz) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    exact hr.symm
  obtain ⟨v,hv⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℚ (K.sc i) _).mp he
  change K.d ((ComplexShape.down ℤ).prev i) i v = K.iCycles i (cy c hc - r • cy z hz) at hv
  rw [map_sub,map_smul,ic c hc,ic z hz] at hv
  change K.X ((ComplexShape.down ℤ).prev i) at v
  revert v
  rw [(ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (↑(n+1+1 : ℕ)) i by
    simp [i])]
  intro v hv
  let w := (ordinaryNonnegativeIso ℚ ℚ X (n+1+1)).hom v
  have hw : absChain ℚ (X := X) (m := n+1+1) w = v := by
    unfold absChain w
    rw [← ModuleCat.comp_apply,Iso.hom_inv_id]
    rfl
  have hb : bd X (n+1) w = c - r • z := by
    apply (ModuleCat.mono_iff_injective (ordinaryNonnegativeIso ℚ ℚ X (n+1)).inv).mp inferInstance
    rw [map_sub,map_smul]
    exact (abs_boundary ℚ (n+1) (X := X) w).symm.trans (by rw [hw]; exact hv)
  have h := evalD (X := X) a.val.val w
  have closed : coboundary (constLine ℚ X) (n+1) a.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
  rw [closed,map_zero,hb,map_sub,map_smul,ha,smul_zero,sub_zero] at h
  exact h.symm

open P202Specs.ShuffleModel P202Specs.AlexanderWhitney
private lemma uncast {m : ℕ} (h : n = m) (c : Chains ℚ X (n+1))
    (hc : bd X m (castChains ℚ (congrArg Nat.succ h) c) = 0) : bd X n c = 0 := by
  subst m
  exact hc

private lemma shuffleClosed (z : Chains ℚ X (n+1)) (hz : bd X n z = 0) :
    bd (productSpace X X) (n+1+n) (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z) = 0 := by
  apply uncast (show n+1+n = n+n+1 by omega)
  have h := P202.EilenbergZilber.boundary_shuffle_positive ℚ X X n n z z
  have hz' : P202Specs.SingularChains.boundary ℚ ℚ X n z = 0 := hz
  simp only [hz',TensorProduct.zero_tmul,TensorProduct.tmul_zero,map_zero,smul_zero,add_zero] at h
  exact h

variable {M : Type} [TopologicalSpace M] {d : ℕ}
open private act_id from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
private lemma fundamental [CompactSpace M] [ConnectedSpace M]
    (S : JointTopology.Manifold (n+1) .euclidean M)
    (q : P202Specs.LocalOrientation.Orientation ℚ (forgetSmooth S))
    (x : M) (z : Chains ℚ (TopCat.of M) (n+1)) (u : SupportedGroup ℚ M Set.univ (n+1))
    (hz : DiskSpec.Represents ℚ (supportedPair M Set.univ) z u)
    (hu : HasLocalValues ℚ q.val Set.univ u) :
    DiskSpec.Represents ℚ (localPair M x) z (q.val x) ∧
    ∃ h : bd (TopCat.of M) n z = 0, IsGenerator ℚ (classOf ℚ _ _ _ (absClosed z h)) := by
  constructor
  · have h := DiskProduct.represents_push ℚ (pointMap (Set.mem_univ x)) hz
    change DiskSpec.Represents ℚ _ _ (restrictPoint ℚ (Set.mem_univ x) _ u) at h
    rw [hu x (Set.mem_univ x)] at h
    exact (act_id ℚ z) ▸ h
  obtain ⟨h,rfl⟩ := hz
  obtain ⟨b,hb⟩ := cycle_bd ℚ (P := supportedPair M Set.univ) (a := z) h
  have bz : b = 0 := by
    ext s
    exact False.elim ((Top03Specs.LocalSingular.vertex s 0).property (Set.mem_univ _))
  rw [bz,map_zero] at hb
  refine ⟨hb.symm,JointTopology.Orientation.top ℚ _ M (forgetSmooth S) q _ ?_⟩
  have e := P202.MayerVietoris.classOf_map.{0,0}
    (projection (ordinaryFunctor ℚ ℚ) (supportedPair M Set.univ)) _ _ (absClosed z hb.symm) h
  exact e.symm ▸ hu

open GysinLeftAction
private abbrev scalar (X : TopCat.{0}) := Z (X := X) (constLine ℚ X)
private abbrev cl {A : System.{0,0} ℚ X} (a : Z A d) : Coh A d :=
  Submodule.Quotient.mk a
private abbrev mul {k l : ℕ} (h : k+l=d) (a : scalar X k) (b : scalar X l) : scalar X d :=
  act (P := absPair X) h a b

private lemma zeroCup {A : System.{0,0} ℚ X} (a : scalar X d)
    (h : cl (X := X) a = 0) (u : Z A 0) :
    cl (act (P := absPair X) rfl a u) = 0 := by
  have e := scalarCongr (P := absPair X) rfl a 0 h u
  have ez : act (P := absPair X) (d := d) rfl 0 u = 0 := by
    refine Subtype.ext (Subtype.ext ?_)
    funext s
    change (0 : ℚ) • _ = _
    exact zero_smul _ _
  rw [ez] at e
  exact e

private lemma projectionZero {Y : TopCat.{0}} (f : X ⟶ Y) (K : System.{0,0} ℚ X)
    (r : ℕ) (G : ∀ q, Coh K q →ₗ[ℚ] Coh (X := Y) (constLine ℚ Y) (q+r))
    (hf : formula f (constLine ℚ Y) K r G)
    (u : Z K 0) {m : ℕ} (hm : 0+r=m) (b : scalar Y m)
    (hb : HEq (G 0 (cl u)) (cl (X := Y) b))
    (a : scalar Y d) (ha : cl (X := X) (scalarPull f a) = 0) :
    cl (X := Y) (mul rfl a b) = 0 := by
  subst m
  obtain ⟨s,t,hs,ht,he⟩ := hf d 0 a u b (eq_of_heq hb)
  have es : s = act (P := absPair X) rfl (scalarPull f a) u :=
    Subtype.ext (Subtype.ext hs)
  have hzero : cl s = 0 := es ▸ zeroCup (scalarPull f a) ha u
  have ht0 : cl (X := Y) t = 0 := he.symm.trans (by change G _ (cl s) = 0; rw [hzero,map_zero])
  have transport (k : ℕ) (h : d+(0+r)=k) (v : scalar Y k)
      (hv : v.val.val = left (X := Y) (constLine ℚ Y) h a.val.val b.val.val)
      (hv0 : cl (X := Y) v = 0) : cl (X := Y) (mul rfl a b) = 0 := by
    subst k
    exact (congrArg (fun z : scalar Y _ => cl (X := Y) z)
      (show mul rfl a b = v from Subtype.ext (Subtype.ext hv.symm))).trans hv0
  exact transport _ (Nat.add_assoc d 0 r).symm t ht ht0

private lemma mulSub (a p : scalar X d) (b : scalar X n) (r : ℚ) :
    mul rfl (a - r • p) b = mul rfl a b - r • mul rfl p b := by
  refine Subtype.ext (Subtype.ext ?_)
  funext s
  let front := intervalInclusion 0 d (d+n) (by omega)
  let back := intervalInclusion d n (d+n) le_rfl
  let av : ℚ := CupCapSpec.readFace a.val.val front s
  let pv : ℚ := CupCapSpec.readFace p.val.val front s
  let bv : ℚ := CupCapSpec.readFace b.val.val back s
  change (av - r * pv) * bv = av * bv - r * (pv * bv)
  rw [sub_mul,mul_assoc]

private def forgetPoint (x : M) (p : cycles ℚ (localPair M x) (constLine ℚ M) d) :
    coc ℚ M d :=
  ⟨⟨p.val.val,fun _ h => False.elim (h (Convexity.StdSimplex.single 0))⟩,
    by
      have e := congrArg Subtype.val (LinearMap.mem_ker.mp p.property)
      exact LinearMap.mem_ker.mpr (Subtype.ext e)⟩

theorem projection : BDiagonalSpec.projectionType := by
  intro d M _ _ _ S o hd _ P _ _ _ N D O g t hp s q hr _ _ _ _ _ b hb x p hpz z u hz hu hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨hx,hc,hg⟩ := fundamental S q x z u hz hu
  obtain ⟨⟨G,⟨_,_,_,_,_,_,hf,_⟩,v,_,hv⟩,_⟩ := hb
  refine ⟨hn,?_⟩
  intro k l h a a'
  let X := TopCat.of M
  let Y := TopCat.of (M × M)
  let f : Y ⟶ X := TopCat.ofHom ContinuousMap.fst
  let j : Y ⟶ X := TopCat.ofHom ContinuousMap.snd
  let i : X ⟶ Y := TopCat.ofHom (diag M)
  let A := mul h (scalarPull f a) (scalarPull j a')
  let B := scalarPull f (forgetPoint x p)
  let r : ℚ := E X _ (mul h a a').val.val z
  let pp : Cochain (X := X) (constLine ℚ X) (n+1) := p.val.val
  have he : E X _ pp z = (1 : ℚ) := hpz z hx
  have ha : cl (X := X) (scalarPull i (A - r • B)) = 0 := by
    apply topDetect z hc hg
    change E X _ ((mul h a a').val.val - r • pp) z = 0
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,he]
    change r - r * 1 = 0
    rw [mul_one,sub_self]
  have h0 := projectionZero i _ _ G hf v ((Nat.zero_add _).trans hr) b hv (A - r • B) ha
  rw [mulSub] at h0
  have e := evalEq (X := Y) (mul rfl A b - r • mul rfl B b) 0 h0
    (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z) (shuffleClosed z hc)
  change E Y _ ((mul rfl A b).val.val - r • (mul rfl B b).val.val) (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z) =
    E Y _ 0 (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z) at e
  have norm : E Y _ (mul rfl B b).val.val (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z) = (1 : ℚ) := hn
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,norm,map_zero] at e
  change E Y _ (mul rfl A b).val.val (DiskSpec.cross ℚ (p := n+1) (q := n+1) z z) - r * 1 = 0 at e
  rw [mul_one] at e
  exact sub_eq_zero.mp e

end JointTopology.BDiagonal
