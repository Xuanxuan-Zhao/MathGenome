import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThickCapIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualCells
import Mathlib.Algebra.DirectSum.Finsupp
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains

noncomputable section
namespace IndexGeometry.TOP08.ThickCap
open Classical LocalSpec DualCells ContinuousMap P202Specs.SingularChains
open P202.SingularChains
open CategoryTheory
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X] {n k m : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private abbrev coord (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X n ≃ₗ[ℤ] Cn (integers X) n := finsuppLEquivDirectSum ℤ ℤ (S X n)

private abbrev bdry (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X (n+1) →ₗ[ℤ] ZChain X n := boundary ℤ ℤ (TopCat.of X) n

private lemma coord_single (s : S X n) (a : ℤ) :
    coord X n (Finsupp.single s a) = incl (integers X) s a :=
  finsuppLEquivDirectSum_single ℤ ℤ (S X n) s a

private lemma coord_d (x : ZChain X (n+1)) :
    coord X n (bdry X n x) = d (integers X) n (coord X (n+1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single s a =>
    have h : bdry X n (Finsupp.single s a) = ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) a := boundary_single ℤ ℤ _ _ s a
    rw [coord_single, FlagComparison.d_incl, h, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,coord_single]
    rfl

private lemma empty_set (x : Cn (integers X) n) :
    onSet (integers X) ∅ x ↔ x = 0 := by
  constructor
  · intro h
    ext s
    exact h s (fun hs => hs (base n))
  · rintro rfl s _
    rfl

private lemma empty_support (x : ZChain X n) : supported ∅ x ↔ x = 0 := by
  constructor
  · intro h
    ext s
    exact by_contra fun hs => h s (Finsupp.mem_support_iff.mpr hs) (base n)
  · rintro rfl s hs
    simp at hs

private lemma cycle_coord (x : ZChain X n) :
    cycle (integers X) ∅ (coord X n x) ↔ relCycle ∅ x := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [cycle,relCycle,empty_set,empty_support,← coord_d,LinearEquiv.map_eq_zero_iff]
    rfl

private lemma bounds_coord (x : ZChain X n) :
    bounds (integers X) ∅ (coord X n x) ↔ x ∈ LinearMap.range (bdry X n) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := (coord X (n+1)).surjective y
    rw [empty_set,sub_eq_zero,← coord_d] at hy
    exact ⟨w,(coord X n).injective hy.symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨coord X (n+1) w,(empty_set _).mpr (sub_eq_zero.mpr (coord_d w))⟩

private lemma zero_iff (x : ZChain X n) :
    relZero ∅ x ↔ x ∈ LinearMap.range (bdry X n) := by
  unfold relZero
  simp only [empty_support,sub_eq_zero,LinearMap.mem_range]
  exact exists_congr fun w => eq_comm


private lemma absolute_cycle (x : PDSpec.cycles (X := TopCat.of X) ∅ n) :
    relCycle ∅ x.val := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [relCycle,empty_support]
    obtain ⟨E,hE⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨TopCat.of X,∅⟩ n
    have hx : Singular.π (TopCat.of X) ∅ n (bdry X n x.val) = 0 := x.property
    have h := hE (bdry X n x.val)
    have hzero : E (Singular.π (TopCat.of X) ∅ n (bdry X n x.val)) = 0 := by rw [hx,map_zero]
    have hh := h.symm.trans hzero
    ext s
    exact congrArg (fun c => c ⟨s,fun hs => hs (base n)⟩) hh

private abbrev pushZ (f : C(N,X)) (n : ℕ) : ZChain N n →ₗ[ℤ] ZChain X n :=
  ((chainMap ℤ ℤ (TopCat.ofHom f)).f n).hom

private lemma commZ (f : C(N,X)) (x : ZChain N (n+1)) :
    pushZ f n (bdry N n x) = bdry X n (pushZ f (n+1) x) :=
  congrArg (fun g => g x) (chainMap_boundary ℤ ℤ (TopCat.ofHom f) n).symm

private lemma push_cycle (f : C(N,X)) {x : ZChain N n} (h : relCycle ∅ x) :
    relCycle ∅ (pushZ f n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [relCycle,empty_support] at h ⊢
    change bdry X n _ = 0
    change bdry N n x = 0 at h
    rw [← commZ,h,map_zero]

private lemma push_bound (f : C(N,X)) {x : ZChain N n}
    (h : x ∈ LinearMap.range (bdry N n)) :
    pushZ f n x ∈ LinearMap.range (bdry X n) := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨_,(commZ f w).symm⟩

private lemma roundTrip (f : C(N,X)) (g : C(X,N))
    (h : (g.comp f).Homotopic (ContinuousMap.id N))
    {x : ZChain N n} (hx : relCycle ∅ x) :
    x - pushZ g n (pushZ f n x) ∈ LinearMap.range (bdry N n) := by
  obtain ⟨H⟩ := h
  let K := P202.PrismHomotopy.chainPrism ℤ ℤ
    (f := TopCat.ofHom f ≫ TopCat.ofHom g) (g := 𝟙 (TopCat.of N)) H
  have hK : Nonempty (_root_.Homotopy (𝟙 (complex ℤ ℤ (TopCat.of N)))
      (chainMap ℤ ℤ (TopCat.ofHom f) ≫ chainMap ℤ ℤ (TopCat.ofHom g))) := by
    rw [← chainMap_id,← chainMap_comp]
    exact ⟨K⟩
  obtain ⟨J⟩ := hK
  have he := J.comm n
  refine ⟨J.hom n (n+1) x,?_⟩
  apply eq_sub_iff_add_eq.mpr
  symm
  cases n with
  | zero =>
    rw [_root_.Homotopy.dNext_zero_chainComplex,zero_add,
      _root_.Homotopy.prevD_chainComplex] at he
    exact congrArg (fun a => a x) he
  | succ n =>
    rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex] at he
    rw [relCycle,empty_support] at hx
    have hh := congrArg (fun a => a x) he
    let A : ZChain N n →ₗ[ℤ] ZChain N (n+1) := (J.hom n (n+1)).hom
    change x = A (bdry N n x) +
      bdry N (n+1) (J.hom (n+1) (n+2) x) + pushZ g (n+1) (pushZ f (n+1) x) at hh
    change bdry N n x = 0 at hx
    rw [hx,map_zero,zero_add] at hh
    exact hh

private abbrev ordinaryCap (e : k+n=m) (a : Co (integers N) k) (z : ZChain N m) :=
  (coord N n).symm (cap (integers N) e a z)

private lemma push_single (f : C(N,X)) (s : S N n) (a : ℤ) :
    pushZ f n (Finsupp.single s a) = Finsupp.single (mapped f s) a := by
  exact chainMap_single ℤ ℤ (TopCat.ofHom f) n s a

private lemma image_eq (f : C(N,X)) (e : k+n=m) (a : Co (integers N) k)
    (z : ZChain N m) :
    integralImage f e a z = pushZ f n (ordinaryCap e a z) := by
  unfold integralImage ordinaryCap cap Finsupp.sum
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have ht : term (integers N) e a s =
      coord N n (Finsupp.single (back e s) (a (front e s))) :=
    (coord_single _ _).symm
  dsimp only
  rw [ht,map_zsmul,LinearEquiv.symm_apply_apply,map_zsmul,push_single,
    Finsupp.smul_single] <;> rfl

/-- Relative duality gives a preimage of the cycle transported by the
homotopy inverse. The two prism identities give existence and uniqueness. -/
theorem integralNormalization : normalization := by
  intro N X _ _ r B m n k e z x hd
  have hx := absolute_cycle x
  have dual := hd.1 k n e
  let y := pushZ r.invFun n x.val
  have hy : cycle (integers N) ∅ (coord N n y) :=
    (cycle_coord y).mpr (push_cycle r.invFun hx)
  have hc (a : Co (integers N) k) :
      coord N n (ordinaryCap e a z) = cap (integers N) e a z :=
    LinearEquiv.apply_symm_apply _ _
  constructor
  · obtain ⟨a,ha,h⟩ := dual.2 _ hy
    refine ⟨a,ha,?_⟩
    rw [image_eq,zero_iff]
    rw [← hc a,← map_sub,bounds_coord] at h
    have hp := push_bound r.toFun h
    rw [map_sub] at hp
    have hq := roundTrip r.invFun r.toFun r.right_inv hx
    have hs := (LinearMap.range (bdry X n)).neg_mem
      ((LinearMap.range (bdry X n)).add_mem hq hp)
    dsimp only [y] at hs
    rwa [sub_add_sub_cancel,neg_sub] at hs
  · have recover (a : Co (integers N) k) (ha : normalized r.toFun B e z x.val a) :
        ordinaryCap e a z - y ∈ LinearMap.range (bdry N n) := by
      have hz := (dual.1 a ha.1).1
      rw [← hc a,cycle_coord] at hz
      have h := ha.2
      rw [image_eq,zero_iff] at h
      have hp := push_bound r.invFun h
      rw [map_sub] at hp
      have hs := (LinearMap.range (bdry N n)).add_mem
        (roundTrip r.toFun r.invFun r.left_inv hz) hp
      rw [sub_add_sub_cancel] at hs
      exact hs
    intro a ha b hb
    apply (cap_classes_iff hd e hb.1 ha.1).mp
    rw [← hc b,← hc a,← map_sub,bounds_coord]
    have h := (LinearMap.range (bdry N n)).sub_mem (recover b hb) (recover a ha)
    rwa [sub_sub_sub_cancel_right] at h

end IndexGeometry.TOP08.ThickCap
