import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HReplacements
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreH
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular JointTopology.HPages
universe u v
namespace JointTopology.Homotopy.C4_4
open HSerreH HReplacements.Spec HFiberSystem.Spec HFiberWeak.Spec HFilteredNatural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable (A : FilteredChain.{u}) (n : ℤ)

private lemma lower (p : ℤ) (van : ∀ i : ℤ, p < i → Subsingleton (A.E 2 i n))
    (x : A.C n) (hx : A.d n (n-1) rfl x ∈ A.F (p-1) (n-1)) :
    ∃ w, x - A.d (n+1) n (by omega) w ∈ A.F p n := by
  suffices ∀ k : ℕ, x ∈ A.F (p+k) n → ∃ w, x - A.d (n+1) n (by omega) w ∈ A.F p n by
    apply this (A.hi-p).toNat
    rw [A.above _ (by omega)]
    exact AddSubgroup.mem_top _
  -- induction must allow the chain to change
  intro k
  induction k generalizing x with
  | zero =>
    intro h
    exact ⟨0,by simpa using h⟩
  | succ k ih =>
    intro h
    let i := p + (↑(k+1 : ℕ) : ℤ)
    have := van i (by dsimp [i]; omega)
    let z : A.Z 2 i n := ⟨x,h,A.mono (show p-1 ≤ i-2 by dsimp [i]; omega) _ hx⟩
    have hz : x ∈ A.denom 2 i n :=
      (QuotientAddGroup.eq_zero_iff z).mp (Subsingleton.elim (QuotientAddGroup.mk z : A.E 2 i n) 0)
    obtain ⟨y,hy,_,⟨w,_,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp hz
    subst x
    rw [map_add,A.dd,add_zero] at hx
    obtain ⟨v,hv⟩ := ih y hx (by rw [show p+(k:ℤ) = i-1 by dsimp [i]; omega]; exact hy.1)
    refine ⟨w+v,?_⟩
    rw [map_add,add_comm y,add_sub_add_left_eq_sub]; exact hv

private lemma fullAt (van : ∀ i : ℤ, n < i → Subsingleton (A.E 2 i n)) :
    ∀ y, y ∈ A.imageFiltration n n := by
  intro y
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
  have h := AddMonoidHom.mem_ker.mp z.property
  obtain ⟨w,hw⟩ := lower A n n van z.val (by rw [h]; exact AddSubgroup.zero_mem _)
  let c : A.cycles n := ⟨_,A.dd (n+1) n (n-1) (by omega) rfl w⟩
  refine ⟨z-c,hw,QuotientAddGroup.eq.mpr ⟨w,?_⟩⟩
  rw [neg_sub,sub_add_cancel]
  rfl

open private closedCycle toImage liftCycle from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_1

private lemma col (lo : A.lo = 0) :
    ∃ e : A.E 2 0 n →+ A.homology n, ∀ (x : A.Z 2 0 n) (z : A.cycles n),
      x.val = z.val → e (QuotientAddGroup.mk x) = QuotientAddGroup.mk z := by
  let f := (A.imageFiltration 0 n).subtype.comp (toImage A 2 0 n (by omega))
  refine ⟨QuotientAddGroup.lift _ f ?_,?_⟩
  · intro x hx
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change x.val ∈ A.denom 2 0 n at hx
    obtain ⟨a,ha,_,⟨w,_,rfl⟩,eq⟩ := AddSubgroup.mem_sup.mp hx
    have h := ha.1
    rw [A.below _ (by omega)] at h
    rw [show a = 0 from h,zero_add] at eq
    exact ⟨w,eq⟩
  · intro x z e
    exact congrArg (QuotientAddGroup.mk (s := A.boundaries n))
      (show (⟨x.val,closedCycle A 2 0 n (by omega) x⟩ : A.cycles n) = z from Subtype.ext e)

private lemma stepIso (r : ℤ) (hr : 2 ≤ r)
    (van : ∀ p m, p ≠ m → Subsingleton (A.E r p m)) :
    ∃ e : A.E (r+1) n n ≃+ A.E r n n, ∀ x : A.Z (r+1) n n,
      e (QuotientAddGroup.mk x) = QuotientAddGroup.mk (A.forgetStep r n n x) := by
  let d := A.differential r n n (n-r) (n-1) rfl rfl
  let i := A.differential r (n+r) (n+1) n n (by omega) (by omega)
  have := van (n-r) (n-1) (by omega)
  have := van (n+r) (n+1) (by omega)
  let q := QuotientAddGroup.mk' (i.range.comap d.ker.subtype)
  let f : A.E r n n →+ d.ker := (AddMonoidHom.id _).codRestrict _ fun _ =>
    AddMonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  have bij : Function.Bijective (q.comp f) := by
    constructor
    · intro x y h
      obtain ⟨w,hw⟩ := QuotientAddGroup.eq.mp (show q (f x) = q (f y) from h)
      change i w = -x + y at hw
      rw [Subsingleton.elim w 0,map_zero] at hw
      exact (neg_add_eq_zero.mp hw.symm)
    · intro x
      obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨w.val,rfl⟩
  obtain ⟨e,he⟩ := FilteredChain.page_step A r n n (by omega)
  let b := AddEquiv.ofBijective _ bij
  refine ⟨e.trans b.symm,fun x => ?_⟩
  obtain ⟨c,hc,h⟩ := he x
  apply b.symm_apply_eq.mpr
  refine h.symm.trans ?_
  change QuotientAddGroup.mk c = q (f _)
  exact congrArg q (Subtype.ext hc)

private lemma collapse (van : ∀ p m, p ≠ m → Subsingleton (A.E 2 p m))
    (r : ℤ) (hr : 2 ≤ r) :
    (∀ p m, p ≠ m → Subsingleton (A.E r p m)) ∧
    ∃ e : A.E r n n ≃+ A.E 2 n n, ∀ (x : A.Z r n n) (y : A.Z 2 n n),
      x.val = y.val → e (QuotientAddGroup.mk x) = QuotientAddGroup.mk y := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, r = 2+k := ⟨(r-2).toNat,by omega⟩
  subst r
  clear hr
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact ⟨van,AddEquiv.refl _,fun x y h => congrArg (QuotientAddGroup.mk (s := A.rel 2 n n)) (Subtype.ext h : x = y)⟩
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    obtain ⟨hv,e,he⟩ := ih
    constructor
    · intro p m h
      have := hv p m h
      obtain ⟨j,_⟩ := FilteredChain.page_step A (2+k) p m (by omega)
      refine ⟨fun x y => j.injective ?_⟩
      obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (j x)
      obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (j y)
      rw [← hx,← hy, Subsingleton.elim x y]
    · obtain ⟨b,hb⟩ := stepIso A n (2+k) (by omega) hv
      refine ⟨b.trans e,fun x y h => ?_⟩
      rw [AddEquiv.trans_apply,hb]
      exact he _ _ h

private lemma diag (van : ∀ p m, p ≠ m → Subsingleton (A.E 2 p m)) :
    ∃ e : A.E 2 n n ≃+ A.homology n, ∀ (x : A.Z 2 n n) (z : A.cycles n),
      x.val = z.val → e (QuotientAddGroup.mk x) = QuotientAddGroup.mk z := by
  let r := max 2 (A.hi-A.lo+2)
  obtain ⟨hv,b,hb⟩ := collapse A n van r (by unfold r; omega)
  have st := fun p => FilteredChain.stable_page A r p n (by unfold r; omega)
    (by unfold r; omega)
  have small : ∀ p : ℤ, p < n → ∀ y : A.imageFiltration p n, y.val = 0 := by
    intro p hp y
    suffices ∀ k : ℕ, p < A.lo+k → ∀ z : A.imageFiltration p n, z.val = 0 from
      this (p-A.lo+1).toNat (by omega) y
    clear y
    intro k
    induction k generalizing p with
    | zero =>
      intro h z
      obtain ⟨w,hw,eq⟩ := z.property
      change w.val ∈ A.F p n at hw
      rw [A.below _ (by omega)] at hw
      rw [← eq,show w = 0 from Subtype.ext hw,map_zero]
    | succ k ih =>
      intro _ z
      have := hv p n hp.ne
      have : Subsingleton (A.graded p n) := (st p).choose.symm.injective.subsingleton
      have hz : z.val ∈ A.imageFiltration (p-1) n :=
        (QuotientAddGroup.eq_zero_iff z).mp
          (Subsingleton.elim (QuotientAddGroup.mk z : A.graded p n) 0)
      exact ih (p-1) (by omega) (by omega) ⟨_,hz⟩
  let q := QuotientAddGroup.mk' ((A.imageFiltration (n-1) n).comap (A.imageFiltration n n).subtype)
  have bij : Function.Bijective q := by
    refine ⟨?_,QuotientAddGroup.mk_surjective⟩
    intro x y h
    apply Subtype.ext
    have hz : -x + y ∈ (A.imageFiltration (n-1) n).comap (A.imageFiltration n n).subtype := QuotientAddGroup.eq.mp (show (QuotientAddGroup.mk x : A.graded n n) = QuotientAddGroup.mk y from h)
    exact neg_add_eq_zero.mp (small (n-1) (by omega) ⟨-x.val + y.val,hz⟩)
  let c := AddEquiv.ofBijective q bij
  let d := AddEquiv.ofBijective (A.imageFiltration n n).subtype
    ⟨Subtype.val_injective,fun y => ⟨⟨y,fullAt A n (fun i h => van i n h.ne') y⟩,rfl⟩⟩
  obtain ⟨e,he⟩ := st n
  refine ⟨((b.symm.trans e).trans c.symm).trans d,fun x z hx => ?_⟩
  have hz : z.val ∈ A.F n n := hx ▸ x.property.1
  let w : A.Z r n n := ⟨_,liftCycle A r n n z hz⟩
  let y : A.imageFiltration n n := ⟨_,z,hz,rfl⟩
  simp only [AddEquiv.trans_apply,← hb w x hx.symm, AddEquiv.symm_apply_apply,he w z y rfl rfl]
  exact congrArg d (c.symm_apply_apply y)
end

variable (M : Type v) [AddCommGroup M] (X : Base.{u}) (h : Bounds M X)
  (a : Abut M X h)

private lemma enterStage (Y : TopCat.{u}) (i : Y ⟶ (HLayer.layer X.s 0).space) (n : ℤ) :
    let A := sequence M X h
    let C := (K M).obj Y
    ∃ f : C.homology n →+ A.E 2 0 n,
      ∀ c : C.cycles n, ∃ x : A.Z 2 0 n,
        x.val = ((K M).map (i ≫ _root_.«JointTopology».«Homotopy».«HSerreH».«inc» X 0)).f n (C.iCycles n c) ∧
        f (C.homologyπ n c) = QuotientAddGroup.mk x := by
  intro A C
  let g := (K M).map (i ≫ _root_.«JointTopology».«Homotopy».«HSerreH».«inc» X 0)
  have hf (m : ℤ) (y : C.X m) : g.f m y ∈ A.F 0 m := by
    change g.f m y ∈ fil M X 0 m
    rw [fil,ite_eq_right (by decide)]
    refine ⟨((K M).map i).f m y,?_⟩
    unfold g
    rw [Functor.map_comp]
    rfl
  let t := (g.f n).hom.toAddMonoidHom.comp (C.iCycles n).hom.toAddMonoidHom
  have ht (c : C.cycles n) : t c ∈ A.Z 2 0 n := by
    refine ⟨hf _ _,?_⟩
    change (Cx M X).d n (n-1) (g.f n (C.iCycles n c)) ∈ A.F (0-2) (n-1)
    rw [← ModuleCat.comp_apply,Hom.comm]
    change ((C.iCycles n ≫ C.d n (n-1) ≫ g.f (n-1)) c) ∈ A.F (0-2) (n-1)
    rw [← Category.assoc,iCycles_d,Limits.zero_comp]

    exact AddSubgroup.zero_mem _
  let q := (QuotientAddGroup.mk' (A.rel 2 0 n)).comp (t.codRestrict _ ht)
  let π := (C.homologyπ n).hom.toAddMonoidHom
  have hk : π.ker ≤ q.ker := by
    intro c hc
    obtain ⟨w,hw⟩ := (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
      (C.sc n) c).mp hc
    change C.d ((ComplexShape.down ℤ).prev n) n w = C.iCycles n c at hw
    obtain ⟨w,hw⟩ : ∃ w, C.d (n+1) n w = C.iCycles n c := by
      rw [← ChainComplex.prev ℤ n]
      exact ⟨w,hw⟩
    apply AddMonoidHom.mem_ker.mpr
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change g.f n (C.iCycles n c) ∈ A.denom 2 0 n
    apply AddSubgroup.mem_sup_right
    refine ⟨g.f (n+1) w,?_,?_⟩
    · refine ⟨A.mono (show (0:ℤ) ≤ 0+2-1 by decide) _ (hf _ _),?_⟩
      exact A.preserves 0 _ _ _ (hf _ _)
    · change (Cx M X).d _ _ (g.f _ w) = _
      rw [← ModuleCat.comp_apply,Hom.comm,ModuleCat.comp_apply,hw]
  have sur : Function.Surjective π := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (C.homologyπ n))
  let e := AddMonoidHom.liftOfSurjective (G₃ := A.E 2 0 n) π sur
  let f := e ⟨q,hk⟩
  refine ⟨f,fun c => ⟨⟨_,ht c⟩,rfl,?_⟩⟩
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply ⟨q,hk⟩)) c

open HReplacements (continuous_forgetK continuous_toK continuous_constantPath)
open private closedCycle from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_1
private lemma columnProof (T : Moves X.s) (ct : Correct X.s T)
    (valid : Valid M X h a) (b : X.B) (hb : b ∈ skeletonLT X.B 1) (n : ℕ) :
    Column M X h a T b n := by
  let Y := TopCat.of (hofib X.s b)
  let i : Y ⟶ (HLayer.layer X.s 0).space := TopCat.ofHom
    ⟨fun x => ⟨(HCG.forgetK x).val, by
      rw [show pathProj X.s (HCG.forgetK x).val = b from (HCG.forgetK x).property]
      exact hb⟩, (continuous_subtype_val.comp continuous_forgetK).subtype_mk (fun x => (show pathProj X.s (HCG.forgetK x).val = b from (HCG.forgetK x).property).symm ▸ hb)⟩
  let k : TopCat.of (Fiber X.s b) ⟶ X.E := TopCat.ofHom
    ⟨fun x => (HCG.forgetK x).val,continuous_subtype_val.comp continuous_forgetK⟩
  let j : C(Fiber X.s b,hofib X.s b) :=
    ⟨fun x => HCG.forgetK.symm ⟨constantPath X.s (k x),(HCG.forgetK x).property⟩,
      continuous_toK (((continuous_constantPath X.s).comp k.hom.continuous).subtype_mk (fun x => (HCG.forgetK x).property))⟩
  obtain ⟨short,hs,reads,_⟩ := valid.1
  let g := i ≫ _root_.«JointTopology».«Homotopy».«HSerreH».«inc» X 0
  let s := g ≫ short
  obtain ⟨f,hf⟩ := enterStage M X h Y i n
  obtain ⟨e,he⟩ := col (sequence M X h) n rfl
  let edge := (a n).toAddMonoidHom.comp e
  have comp (y : FH M X b n) : edge (f y) = homologyMap ((K M).map s) (n : ℤ) y := by
    let C := (K M).obj Y
    obtain ⟨c,rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ (n : ℤ))).mp inferInstance y
    obtain ⟨x,hx,hfx⟩ := hf c
    let z : (sequence M X h).cycles n := ⟨x.val,closedCycle _ 2 0 _ (by change (0:ℤ)-2 < 0; decide) x⟩
    obtain ⟨w,hw,ha⟩ := reads n z
    have eq : w = cyclesMap ((K M).map g) (n : ℤ) c := by
      apply (ModuleCat.mono_iff_injective ((Cx M X).iCycles (n : ℤ))).mp inferInstance
      rw [hw,← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply]
      exact hx
    rw [hfx]
    change a n (e _) = _
    rw [he x z rfl,ha,eq]
    unfold s
    rw [(K M).map_comp g short,homologyMap_comp,ModuleCat.comp_apply,
      ← ModuleCat.comp_apply (C.homologyπ _) (homologyMap _ _),homologyπ_naturality,ModuleCat.comp_apply]
  refine ⟨edge,i,j,k,f,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun x z hz => congrArg (a n) (he x z hz),hf,?_,?_⟩
  · intro y
    have eq : TopCat.ofHom j ≫ s = k := by
      ext x
      exact hs (g (j x))
    rw [comp,← ModuleCat.comp_apply,← homologyMap_comp,← Functor.map_comp,eq]
  · intro _
    refine ⟨QuotientAddGroup.lift _ (edge.comp f) ?_,fun _ => rfl⟩
    rw [relations,AddSubgroup.closure_le]
    rintro _ ⟨l,x,rfl⟩
    have eq : TopCat.ofHom (T l) ≫ s = s := by
      ext y
      change short (g (T l y)) = short (g y)
      rw [hs,hs,ct]
      rfl
    apply AddMonoidHom.mem_ker.mpr
    rw [map_sub,AddMonoidHom.comp_apply edge f,AddMonoidHom.comp_apply edge f,comp,comp,
      ← ModuleCat.comp_apply,← homologyMap_comp,← Functor.map_comp,eq,sub_self]

open P202Specs.SingularChains P202.SingularDegreeZero
open P202Specs.UniversalCoefficientsHomology
open CategoryTheory.Limits (IsZero)

private lemma zeroSimp {P Q : SSet.{u}} [P.IsConnected] [Q.IsConnected]
    (f : P ⟶ Q) (R : ModuleCat.{max u v} ℤ) :
    IsIso (homologyMap (SSet.chainComplexMap f R) 0) := by
  rw [← isIso_comp_right_iff _ (Q.homology₀ε R)]
  suffices homologyMap (SSet.chainComplexMap f R) 0 ≫ Q.homology₀ε R = P.homology₀ε R by
    rw [this]; infer_instance
  let C := P.chainComplex R
  let k := C.liftCycles (i := 0) (𝟙 _) 0 (by simp) (by simp)
  have hk : C.iCycles 0 ≫ k = 𝟙 _ := by
    apply (cancel_mono (C.iCycles 0)).mp
    simp [k,C]
  rw [← cancel_epi (C.homologyπ 0)]
  suffices k ≫ C.homologyπ 0 ≫ homologyMap (SSet.chainComplexMap f R) 0 ≫ Q.homology₀ε R =
      k ≫ C.homologyπ 0 ≫ P.homology₀ε R by
    simpa only [← Category.assoc,hk,Category.id_comp] using congrArg (C.iCycles 0 ≫ ·) this
  apply SSet.chainComplex_hom_ext
  intro x
  have eq : P.ιChainComplex x ≫ k =
      C.liftCycles (P.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono (C.iCycles 0)).mp
    simp [k,C]
  rw [← Category.assoc,← Category.assoc (P.ιChainComplex x) k,eq,
    homologyπ_naturality_assoc,liftCycles_comp_cyclesMap_assoc]
  simp [C]

private abbrev TC (P : TopCat.{u}) :=
  ((tensorFunctor ℤ M).mapHomologicalComplex (ComplexShape.down ℕ)).obj (complex ℤ ℤ P)

private def tensorComparison (P : TopCat.{u}) : TC M P ≅ complex ℤ M P :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (tensorEquiv ℤ M P n).toModuleIso) (by
      intro i j hij
      obtain rfl : j+1 = i := hij
      exact ModuleCat.hom_ext (LinearMap.ext (fun z =>
        (P202.SingularChains.tensorEquiv_boundary ℤ M P j z).symm)))

private lemma positive {P : TopCat.{u}} [Subsingleton P] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((H M n).obj P) := by
  let L := HomologicalComplex.homologyFunctor (ModuleCat.{max u v} ℤ) (ComplexShape.down ℕ) n
  apply (L.mapIso (tensorComparison M P)).isZero_iff.mpr
  apply (L.mapIso (libraryChainIso ℤ M P)).isZero_iff.mp
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n
    (coefficientModule.{0,v,u} ℤ M) P hn

private lemma onZero {P Q : TopCat.{u}} [PathConnectedSpace P] [PathConnectedSpace Q]
    (f : P ⟶ Q) : IsIso ((H M 0).map f) := by
  let R := coefficientModule.{0,v,u} ℤ M
  let L := HomologicalComplex.homologyFunctor (ModuleCat.{max u v} ℤ) (ComplexShape.down ℕ) 0
  let g := SSet.chainComplexMap (TopCat.toSSet.map f) R
  have h : IsIso (L.map g) := zeroSimp (TopCat.toSSet.map f) R
  have eq : g ≫ (libraryChainIso ℤ M Q).hom =
      (libraryChainIso ℤ M P).hom ≫ chainMap ℤ M f := by
    ext n : 1
    exact (coproductFinsuppNatIso ℤ M).hom.naturality ((TopCat.toSSet.map f).app _)
  have hi : IsIso (L.map (chainMap ℤ M f)) := by
    rw [← isIso_comp_left_iff (L.map (libraryChainIso ℤ M P).hom),← L.map_comp,← eq,L.map_comp]
    infer_instance
  let t := ((tensorFunctor ℤ M).mapHomologicalComplex _).map (chainMap ℤ ℤ f)
  have et : t ≫ (tensorComparison M Q).hom = (tensorComparison M P).hom ≫ chainMap ℤ M f := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext (P202.SingularChains.tensorEquiv_natural ℤ M f n))
  change IsIso (L.map t)
  rw [← isIso_comp_right_iff _ (L.map (tensorComparison M Q).hom),← L.map_comp,et,L.map_comp]
  infer_instance

private def identityBase (X : Base.{u}) : Base.{u} where
  E := X.B
  B := X.B
  s := ContinuousMap.id _
  serre := by
    intro m p f hf
    exact ⟨p,fun y => (hf y).symm,fun _ _ => rfl⟩
  dim := X.dim
  full := X.full

private lemma trivialFiber (b : (identityBase X).B) :
    Subsingleton (Fiber (identityBase X).s b) ∧ Nonempty (Fiber (identityBase X).s b) := by
  refine ⟨⟨fun x y => HCG.forgetK.injective (Subtype.ext ?_)⟩,⟨HCG.forgetK.symm ⟨b,rfl⟩⟩⟩
  exact (show (HCG.forgetK x).val = b from (HCG.forgetK x).property).trans
    (show (HCG.forgetK y).val = b from (HCG.forgetK y).property).symm

private lemma fiberZero (b : X.B) (pc : PathConnectedSpace (Fiber X.s b))
    (f : C(hofib X.s b,hofib (identityBase X).s b))
    (hf : ∀ y, f y = image X.s (identityBase X).s X.s (ContinuousMap.id _) (fun _ => rfl) y) :
    IsIso ((H M 0).map (TopCat.ofHom f)) := by
  let Y := identityBase X
  obtain ⟨j,hj,ij⟩ := HFiberSystem.comparison X.s X.serre b
  obtain ⟨k,hk,ik⟩ := HFiberSystem.comparison Y.s Y.serre b
  obtain ⟨F,G,he,_,sq,_⟩ := HFiberSystem.natural.{u,v} X.s Y.s X.s (ContinuousMap.id _) (fun _ => rfl)
  have e : f = F b := ContinuousMap.ext fun y => (hf y).trans (he b y).symm
  have eq : TopCat.ofHom j ≫ TopCat.ofHom f = TopCat.ofHom (G b) ≫ TopCat.ofHom k := by
    rw [e]
    exact congrArg TopCat.ofHom (sq b j k hj hk)
  obtain ⟨sub,ne⟩ := trivialFiber X b
  have : PathConnectedSpace (Fiber Y.s b) := by infer_instance
  have := (ij M 0).1
  have := (ik M 0).1
  have := onZero M (P := TopCat.of (Fiber X.s b)) (Q := TopCat.of (Fiber Y.s b)) (TopCat.ofHom (G b))
  rw [← isIso_comp_left_iff ((H M 0).map (TopCat.ofHom j)),← Functor.map_comp,eq,Functor.map_comp]
  infer_instance

set_option maxHeartbeats 180000
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
variable (r : Rules.{u,v})

private lemma covCancel {B : TopCat.{u}} {L N : System.{0,max u v} ℤ B}
    (α : L ⟶ pullback (𝟙 B) N) (β : N ⟶ pullback (𝟙 B) L)
    (h : ∀ x, α.app x ≫ β.app x = 𝟙 _) :
    cov r (𝟙 (emptyPair B)) (K := N) α ≫ cov r (𝟙 (emptyPair B)) (K := L) β = 𝟙 _ := by
  let P := emptyPair B
  let g := 𝟙 P
  have e : α ≫ Functor.whiskerLeft (FundamentalGroupoid.map g.map.hom) β ≫
      (compIso g.map g.map L).hom = (unitIso L).hom := by
    apply NatTrans.ext
    funext x
    change α.app x ≫ β.app x ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id,h]
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  refine ((((r P L n).2 (B := N) g).1 α).2 (E := L) g β c).trans ?_
  rw [e]
  exact (r P L n).1.2.2.2.2.1 c

private lemma inverseCoeff {B : TopCat.{u}} {L N : System.{0,max u v} ℤ B}
    (α : L ⟶ pullback (𝟙 B) N) (h : ∀ x, IsIso (α.app x)) :
    ∃ β : N ⟶ pullback (𝟙 B) L, (∀ x, α.app x ≫ β.app x = 𝟙 _) ∧
      (∀ x, β.app x ≫ α.app x = 𝟙 _) := by
  have ia : IsIso α := NatIso.isIso_of_isIso_app α
  let β := (unitIso N).hom ≫ inv α ≫ (unitIso L).hom
  have hb (x) : β.app x = (inv α).app x := by
    change 𝟙 _ ≫ (inv α).app x ≫ 𝟙 _ = _
    rw [Category.comp_id,Category.id_comp]
  refine ⟨β,fun x => ?_,fun x => ?_⟩
  · rw [hb]
    exact congrArg (fun t => t.app x) (IsIso.hom_inv_id α)
  · rw [hb]
    exact congrArg (fun t => t.app x) (IsIso.inv_hom_id α)

private lemma inverseH {C D : ChainComplex (ModuleCat.{u} ℤ) ℕ}
    (f : C ⟶ D) (g : D ⟶ C) (h : f ≫ g = 𝟙 C) (k : g ≫ f = 𝟙 D) (n : ℕ) :
    IsIso (homologyMap f n) := by
  refine ⟨⟨homologyMap g n,?_,?_⟩⟩
  · rw [← homologyMap_comp,h,homologyMap_id]
  · rw [← homologyMap_comp,k,homologyMap_id]

private lemma mappedIso {B : TopCat.{u}}
    (W : System.{0,max u v} ℤ B → ChainComplex (ModuleCat.{max u v} ℤ) ℕ)
    (F : ∀ L N : System.{0,max u v} ℤ B, (L ⟶ pullback (𝟙 B) N) → (W L ⟶ W N))
    (law : ∀ (L N : System.{0,max u v} ℤ B) (α : L ⟶ pullback (𝟙 B) N) (β : N ⟶ pullback (𝟙 B) L),
      (∀ x, α.app x ≫ β.app x = 𝟙 _) → F L N α ≫ F N L β = 𝟙 _)
    (L N : System.{0,max u v} ℤ B)
    (α : L ⟶ pullback (𝟙 B) N) (h : ∀ x, IsIso (α.app x)) (n : ℕ) :
    IsIso (homologyMap (F L N α) n) := by
  obtain ⟨β,hb,hc⟩ := inverseCoeff (B := B) (L := L) (N := N) α h
  exact inverseH (F L N α) (F N L β) (law L N α β hb) (law N L β α hc) n

private lemma zeroLocal {B : TopCat.{u}} (L : System.{0,max u v} ℤ B)
    (h : ∀ x, IsZero (L.obj x)) (n : ℕ) :
    Subsingleton ((chains r (emptyPair B) L).homology n) := by
  let C := chains r (emptyPair B) L
  have hs : ∀ s : Simplex B n, Subsingleton (LocalSystems.Fiber L s) :=
    fun s => ModuleCat.isZero_iff_subsingleton.mp (h _)
  have hz : Subsingleton (C.X n) := by
    change Subsingleton (RelativeChain (emptyPair B) L n)
    infer_instance
  have : Subsingleton (C.cycles n) :=
    ((ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance).subsingleton
  exact ((ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance).subsingleton

private lemma vanishId (hY : Bounds M (identityBase X))
    (aY : Abut M (identityBase X) hY)
    (valid : Valid M (identityBase X) hY aY)
    (T : Moves (identityBase X).s) (act : ∀ q, HA (identityBase X).s T M q)
    (j : Second M (identityBase X) r hY T act) :
    ∀ p m : ℤ, p ≠ m → Subsingleton ((sequence M (identityBase X) hY).E 2 p m) := by
  intro p m ne
  by_cases hp : p < 0 ∨ m < p
  · exact valid.2 _ _ _ (by decide) hp
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, p = k := ⟨p.toNat,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, m = (k : ℤ)+q := ⟨(m-k).toNat,by omega⟩
  have hz : ∀ x, IsZero ((system (act q)).obj x) := by
    rintro ⟨b⟩
    let Y := identityBase X
    obtain ⟨sub,_⟩ := trivialFiber X b
    obtain ⟨f,_,hf⟩ := HFiberSystem.comparison Y.s Y.serre b
    have := (hf M q).1
    apply (asIso ((H M q).map (TopCat.ofHom f))).isZero_iff.mp
    exact positive M (P := TopCat.of (Fiber Y.s b)) q (by omega)
  have := zeroLocal r (B := X.B) (system (act q)) hz k
  exact ⟨fun x y => (j k q).injective (@Subsingleton.elim _ this _ _)⟩

private lemma bottomProof
    (hs : ∀ Z : Base.{u}, Bounds M Z) (as : ∀ Z, Abut M Z (hs Z))
    (T : ∀ Z : Base.{u}, Moves Z.s) (act : ∀ (Z : Base.{u}) q, HA Z.s (T Z) M q)
    (j : ∀ Z, Second M Z r (hs Z) (T Z) (act Z))
    (valid : ∀ Z, Valid M Z (hs Z) (as Z) ∧ Correct Z.s (T Z))
    (nat : Natural r hs as T act j X (identityBase X) X.s (ContinuousMap.id _) (fun _ => rfl))
    (pc : ∀ b, PathConnectedSpace (Fiber X.s b)) (n : ℕ) :
    Bottom M X (hs X) (as X) n := by
  let Y := identityBase X
  let A := sequence M X (hs X)
  let B := sequence M Y (hs Y)
  refine ⟨fun y => fullAt A n (fun i l => (valid X).1.2 2 i n (by decide) (.inr l)) _,?_⟩
  obtain ⟨_,g,f,_,rep,_,abut,loc⟩ := nat
  obtain ⟨F,α,hF,hα,hj⟩ := loc 0
  have hi : ∀ x, IsIso (α.app x) := by
    rintro ⟨b⟩
    rw [hα]
    exact fiberZero M X b (pc b) (F b) (hF b)
  let N := system (act (identityBase X) 0)
  let c := cov r (𝟙 (emptyPair X.B)) (K := N) α
  have iso := mappedIso.{u,v} (B := X.B) (chains r (emptyPair X.B))
    (fun A D t => cov r (𝟙 (emptyPair X.B)) (L := A) (K := D) t)
    (fun A D => covCancel r (B := X.B) (L := A) (N := D)) (system (act X 0)) N α hi n
  have bij : Function.Bijective (f 2 n ((n : ℤ)+(↑(0:ℕ) : ℤ))) := by
    let e := (j X n 0).trans ((asIso (homologyMap c n)).toLinearEquiv.toAddEquiv.trans
      (j Y n 0).symm)
    have eq : ⇑(f 2 n ((n : ℤ)+(↑(0:ℕ) : ℤ))) = ⇑e := by
      funext z
      apply (j Y n 0).injective
      rw [hj]
      exact ((j Y n 0).apply_symm_apply _).symm
    rw [eq]
    exact e.bijective
  rw [Nat.cast_zero,add_zero] at bij
  obtain ⟨d,hd⟩ := diag B n (vanishId M X r (hs Y) (as Y) (valid Y).1 (T Y) (act Y) (j Y))
  refine ⟨((AddEquiv.ofBijective _ bij).trans d).trans (as Y n),?_⟩
  intro z x e
  obtain ⟨y,hy,ha⟩ := abut n z
  change as Y n (d (f 2 n n (QuotientAddGroup.mk x))) = _
  rw [rep,hd _ y,ha]
  · rfl
  change g.f _ x.val = y.val
  rw [hy,e]

theorem serreHomology_conditional (up : HSerreH.result.{u,v}) : result.{u,v} := by
  obtain ⟨bounded,r,all⟩ := up
  refine ⟨bounded,r,?_⟩
  intro M inst
  obtain ⟨hs,as,T,act,j,valid,nat⟩ := all M
  refine ⟨hs,as,T,act,j,?_,nat⟩
  intro X
  refine ⟨(valid X).1,(valid X).2,?_⟩
  intro pc n
  exact ⟨bottomProof M X r hs as T act j valid
    (nat X (identityBase X) X.s (ContinuousMap.id _) (fun _ => rfl)) pc n,
    fun b hb => columnProof M X (hs X) (as X) (T X) (valid X).2 (valid X).1 b hb n⟩

end JointTopology.Homotopy.C4_4

universe v8_closure_c33174f1e30bdeaf_u0 v8_closure_c33174f1e30bdeaf_u1
theorem _root_.«JointTopology».«Homotopy».«C4_4».«serreHomology» : _root_.«JointTopology».«Homotopy».«C4_4».«result».{v8_closure_c33174f1e30bdeaf_u0, v8_closure_c33174f1e30bdeaf_u1} :=
  @_root_.«JointTopology».«Homotopy».«C4_4».«serreHomology_conditional».{v8_closure_c33174f1e30bdeaf_u0, v8_closure_c33174f1e30bdeaf_u1} (@_root_.«JointTopology».«Homotopy».«HSerreH».«serreHomology».{v8_closure_c33174f1e30bdeaf_u0, v8_closure_c33174f1e30bdeaf_u1})
