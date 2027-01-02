import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagCap
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.AlgebraCore.P103.Ch11.ArbitraryRankPIDSubmodules
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SmallChainHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars

noncomputable section
open IndexGeometry.TOP05.CollarSpec
open IndexGeometry.TOP05.Collars
open P202Specs.SingularChains Set
namespace IndexGeometry.TOP08.CapSquare
open Geometry DualCells CapSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

theorem full_face {M A : Space} (a : Face M A) (h : Function.Surjective a.incl) :
    Boundary A \ range (fun z => (a.incl z).val) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx,hn⟩
  obtain ⟨z,hz⟩ := h ⟨x,hx⟩
  exact hn ⟨z,congrArg Subtype.val hz⟩

theorem glue_cap (E : DiskBundle) (d : Attachment E) : Nonempty (Gluing d) := by
  let := E.compact
  let := d.compact
  obtain ⟨a⟩ := collars E.A
  obtain ⟨b⟩ := collars d.B
  obtain ⟨X,hX,j,k,dim,hj,hk,cover,seam,bd,_⟩ :=
    glue E.A d.B d.M d.homotopy.2.1 d.a d.b a b
  rw [full_face d.a d.fullA, full_face d.b d.fullB, image_empty, image_empty,
    union_empty] at bd
  have hb : X.model.boundary X = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x
    apply (X.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp
    exact interior_coord (A := X) (by rw [bd]; simp)
  exact ⟨⟨X,dim.trans E.dim,⟨hX,hb⟩,⟨j,hj.1.1.continuous⟩,
    ⟨k,hk.1.1.continuous⟩,hj,hk,cover,seam⟩⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem cap_pairing (c : ZChain X 8) (u v : C4 X ℤ) :
    pairing c u v = v (cap4 u c) := by
  unfold pairing cap4
  rw [map_finsuppSum]
  apply Finsupp.sum_congr
  intro s _
  rw [← mul_assoc, Int.cast_id]
  generalize c s * _ = m
  generalize back _ s = b
  simpa [← Finsupp.single_smul, smul_eq_mul] using
    (v.map_smul m (Finsupp.single b 1)).symm

theorem real_pairing (c : ZChain X 8) (u v : C4 X ℤ) :
    pairing c (realify u) (realify v) = ((pairing c u v : ℤ) : ℝ) := by
  simp [pairing, realify, Function.comp_apply, Finsupp.sum]

theorem real_closed {z : C4 X ℤ} (hz : closed z) : closed (realify z) := by
  intro w
  change (↑(z _) : ℝ) = 0
  rw [hz w,Int.cast_zero]

theorem square {i : C(Y,X)} {s : ZChain Y 4} {z : C4 X ℤ} {c : ZChain X 8}
    (hz : closed z) (h : pull i z s = 1)
    (hd : ∃ w : ZChain X 5, cap4 z c - push i s = boundary ℤ ℤ (TopCat.of X) 4 w) :
    pairing c z z = 1 := by
  obtain ⟨w,hw⟩ := hd
  rw [cap_pairing, sub_eq_iff_eq_add.mp hw, z.map_add, hz w, zero_add]
  exact h

variable {R : Type} [AddCommGroup R]
theorem pull_closed (f : C(X,Y)) {a : C4 Y R} (ha : closed a) :
    closed (pull f a) := by
  intro w
  let F := chainMap ℤ ℤ (TopCat.ofHom f)
  exact (congrArg a (congrArg (fun g => g w) (F.comm 5 4))).symm.trans (ha (F.f 5 w))

theorem pull_exact (f : C(X,Y)) {a : C4 Y R} (ha : exact4 a) :
    exact4 (pull f a) := by
  obtain ⟨v,hv⟩ := ha
  let F := chainMap ℤ ℤ (TopCat.ofHom f)
  refine ⟨v.comp (F.f 3).hom, fun w => ?_⟩
  change a (push f w) = v (_)
  rw [hv]
  exact congrArg v (congrArg (fun g => g w) (F.comm 4 3))

theorem fundamental_cycle {s : ZChain X 4} (hs : fundamental ∅ s) :
    boundary ℤ ℤ (TopCat.of X) 3 s = (0 : ZChain X 3) := by
  have h : supported ∅ (boundary ℤ ℤ (TopCat.of X) 3 s) := hs.1
  apply Finsupp.ext
  intro t
  by_contra hn
  exact h t (Finsupp.mem_support_iff.mpr hn) (base _)

theorem restrict_thom {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {z : C4 G.X ℤ} {u : C4 E.A ℤ} (h : exact4 (pull G.j z - u)) :
    exact4 (pull (G.j.comp E.zero) z - pull E.zero u) := by
  have e : pull (G.j.comp E.zero) z - pull E.zero u = pull E.zero (pull G.j z - u) := by
    apply LinearMap.ext
    intro w
    change z (push (G.j.comp E.zero) w) - _ = z (push G.j (push E.zero w)) - _
    apply congrArg (fun t => z t - u (push E.zero w))
    have eq := (chainFunctor ℤ ℤ).map_comp (TopCat.ofHom E.zero) (TopCat.ofHom G.j)
    exact congrArg (fun F => F.f 4 w) eq
  rw [e]
  exact pull_exact _ h

theorem eval_exact {s : ZChain X 4} (hs : fundamental ∅ s)
    {a : C4 X R} (ha : exact4 a) : a s = 0 := by
  obtain ⟨v,hv⟩ := ha
  rw [hv, fundamental_cycle hs, v.map_zero]

/-- A detector of the zero class by evaluation on the base suffices for
both coefficients. Only injectivity of restriction is needed here. -/
theorem generator {K : Type} [CommRing K] (i : C(Y,X)) (s : ZChain Y 4)
    (hs : fundamental ∅ s) (hi : Iso4 i K)
    (detect : ∀ b : C4 Y K, closed b → b s = 0 → exact4 b)
    (z : C4 X K) (hz : closed z) (one : pull i z s = 1)
    (a : C4 X K) (ha : closed a) : ∃! r : K, exact4 (a - r • z) := by
  have ev (r : K) : pull i (a - r • z) s = pull i a s - r := by
    change a (push i s) - r * pull i z s = a (push i s) - r
    rw [one,mul_one]
  have cl (r : K) : closed (a - r • z) := by
    intro w
    change a _ - r * z _ = 0
    rw [ha w,hz w,mul_zero,sub_self]
  refine ⟨pull i a s, (hi.1 _ (cl _)).mp (detect _ (pull_closed i (cl _)) ?_), ?_⟩
  · rw [ev,sub_self]
  · intro r hr
    have e := eval_exact hs (pull_exact i hr)
    rw [ev] at e
    exact (sub_eq_zero.mp e).symm
open P202Specs.AlexanderWhitney
open scoped TensorProduct
variable {p q : ℕ}
abbrev RealCo (X : Type) [TopologicalSpace X] (n : ℕ) := ZChain X n →ₗ[ℤ] ℝ

def product (a : RealCo X p) (b : RealCo X q) : RealCo X (p+q) :=
  Finsupp.linearCombination ℤ fun s =>
    a (Finsupp.single (interval s 0 p (by omega)) 1) *
    b (Finsupp.single (interval s p q (by omega)) 1)

theorem product_single (a : RealCo X p) (b : RealCo X q) (s : S X (p+q)) :
    product a b (Finsupp.single s 1) =
      a (Finsupp.single (interval s 0 p (by omega)) 1) *
      b (Finsupp.single (interval s p q (by omega)) 1) := by
  simp [product]

def tensorEval (a : RealCo X p) (b : RealCo X q) :
    Summand ℤ (TopCat.of X) (TopCat.of X) p q →ₗ[ℤ] ℝ :=
  (LinearMap.mul' ℤ ℝ).comp (TensorProduct.map a b)

lemma tensor_eval (a : RealCo X p) (b : RealCo X q) (x : ZChain X p) (y : ZChain X q) :
    tensorEval a b (x ⊗ₜ[ℤ] y) = a x * b y := rfl

abbrev bdMap (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X (n+1) →ₗ[ℤ] ZChain X n := boundary ℤ ℤ (TopCat.of X) n

theorem product_delta (a : RealCo X p) (b : RealCo X q) (s : S X (p+q+1)) :
    product a b (bdMap X (p+q) (Finsupp.single s 1)) =
    a (bdMap X p (Finsupp.single (interval s 0 (p+1) (by omega)) 1)) *
        b (Finsupp.single (interval s (p+1) q (by omega)) 1) +
      (-1 : ℤ)^p • (a (Finsupp.single (interval s 0 p (by omega)) 1) *
        b (bdMap X q (Finsupp.single (interval s p (q+1) (by omega)) 1))) := by
  unfold bdMap
  erw [P202.SingularChains.boundary_single]
  simp only [map_sum, map_zsmul, product_single]
  have h := congrArg (tensorEval a b)
    (P202.AlexanderWhitney.component_identity ℤ (TopCat.of X) (TopCat.of X) p q s s)
  simp only [map_add, map_sum, map_zsmul, tensor_eval] at h
  exact h.symm

theorem pairing_product (c : ZChain X 8) (a b : C4 X ℝ) :
    pairing c a b = product a b c := by
  simp only [pairing, product, Finsupp.linearCombination_apply, zsmul_eq_mul, front, back]

theorem cycle8 {c : ZChain X 8} (hc : fundamental ∅ c) : bdMap X 7 c = 0 := by
  have h : supported ∅ (bdMap X 7 c) := hc.1
  apply Finsupp.ext
  intro t
  by_contra hn
  exact h t (Finsupp.mem_support_iff.mpr hn) (base _)

theorem exact_left {c : ZChain X 8} (hc : fundamental ∅ c)
    {a b : C4 X ℝ} (ha : exact4 a) (hb : closed b) : pairing c a b = 0 := by
  obtain ⟨v,hv⟩ := ha
  have e : product a b = (product v b).comp (bdMap X 7) := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (ZChain X 8)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply]
    rw [product_single, product_delta v b s]
    have H : ∀ w, b (bdMap X 4 w) = 0 := hb
    simp only [hv,H,mul_zero,smul_zero,add_zero]
    rfl
  rw [pairing_product,e,LinearMap.comp_apply,cycle8 hc,map_zero]

theorem exact_right {c : ZChain X 8} (hc : fundamental ∅ c)
    {a b : C4 X ℝ} (ha : closed a) (hb : exact4 b) : pairing c a b = 0 := by
  obtain ⟨v,hv⟩ := hb
  have e : product a b = (product a v).comp (bdMap X 7) := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (ZChain X 8)).ext
    intro s
    simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply]
    rw [product_single, product_delta a v s]
    have H : ∀ w, a (bdMap X 4 w) = 0 := ha
    simp only [hv,H,zero_mul,zero_add,show (-1 : ℤ)^4 = 1 by decide,one_smul]
    rfl
  rw [pairing_product,e,LinearMap.comp_apply,cycle8 hc,map_zero]

theorem diagonal_form {c : ZChain X 8} (hc : fundamental ∅ c)
    {z : C4 X ℤ} (hz : closed z) (sq : pairing c z z = 1)
    (a b : C4 X ℝ) (_ha : closed a) (hb : closed b) (r t : ℝ)
    (hr : exact4 (a - r • realify z)) (ht : exact4 (b - t • realify z)) :
    pairing c a b = r * t := by
  have L : pairing c a b - r * pairing c (realify z) b = 0 := by
    rw [← exact_left hc hr hb]
    simp only [pairing,Finsupp.sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have R : pairing c (realify z) b - t * pairing c (realify z) (realify z) = 0 := by
    rw [← exact_right hc (real_closed hz) ht]
    simp only [pairing,Finsupp.sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [sub_eq_zero.mp L, sub_eq_zero.mp R, real_pairing, sq, Int.cast_one, mul_one]

theorem invariants_of_duality {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {s : ZChain Base 4} (hs : fundamental ∅ s)
    {u : C4 E.A ℤ} (he : pull E.zero u s = 1)
    (hj : Iso4 G.j ℤ) (hi : Iso4 (G.j.comp E.zero) ℤ)
    (hiR : Iso4 (G.j.comp E.zero) ℝ)
    (detectZ : ∀ b : C4 Base ℤ, closed b → b s = 0 → exact4 b)
    (detectR : ∀ b : C4 Base ℝ, closed b → b s = 0 → exact4 b)
    (c : ZChain G.X 8) (hc : fundamental ∅ c)
    (z : C4 G.X ℤ) (hz : closed z) (support : away (range (G.j.comp E.zero)) z)
    (ext : ∃ v : ZChain E.A 3 →ₗ[ℤ] ℤ,
      (∀ w, supported (range E.zero)ᶜ w → v w = 0) ∧
      ∀ w, (pull G.j z - u) w = v (boundary ℤ ℤ (TopCat.of E.A) 3 w))
    (dual : ∃ w : ZChain G.X 5, cap4 z c - push (G.j.comp E.zero) s =
      boundary ℤ ℤ (TopCat.of G.X) 4 w) : Invariants G u s := by
  have res := restrict_thom G (z := z) (u := u)
    (by obtain ⟨v,_,h⟩ := ext; exact ⟨v,h⟩)
  have one : pull (G.j.comp E.zero) z s = 1 := by
    have h := eval_exact hs res
    rw [LinearMap.sub_apply,he,sub_eq_zero] at h
    exact h
  have sq := square hz one dual
  have oneR : pull (G.j.comp E.zero) (realify z) s = 1 := by
    change (↑(pull (G.j.comp E.zero) z s) : ℝ) = 1
    rw [one,Int.cast_one]
  exact ⟨hj,hi,c,z,hc,hz,support,ext,res,dual,generator _ _ hs hi detectZ z hz one,
    sq,real_closed hz,generator _ _ hs hiR detectR _ (real_closed hz) oneR,
    diagonal_form hc hz sq⟩

section Radial
open scoped unitInterval Topology
variable (E : DiskBundle)
def shrink (a : Base) (p : I × E.A) :=
  E.param a (E.π p.2, p.1.val • E.coord a p.2)

lemma stays {v : V} (hv : v ∈ Metric.closedBall (0 : V) 1) (t : I) :
    t.val • v ∈ Metric.closedBall (0 : V) 1 := by
  simp only [Metric.mem_closedBall,dist_zero_right] at *
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans hv

lemma shrink_eq (a b : Base) (p : I × E.A) (ha : E.π p.2 ∈ E.U a)
    (hb : E.π p.2 ∈ E.U b) : shrink E a p = shrink E b p := by
  obtain ⟨g,hg⟩ := E.changes a b _ ⟨ha,hb⟩
  obtain ⟨hv,h⟩ := E.left b p.2 hb
  have hc := hg _ hv
  rw [h] at hc
  have ht := stays hv p.1
  obtain ⟨hp,_⟩ := E.right b _ hb _ ht
  have H := (E.left a _ (hp.symm ▸ ha : E.π (shrink E b p) ∈ E.U a)).2
  unfold shrink at *
  rw [hp,hg _ ht,map_smul,← hc] at H
  exact H

def radial : ContinuousMap.Homotopy (E.zero.comp E.π) (ContinuousMap.id E.A) where
  toFun p := shrink E (E.π p.2) p
  map_zero_left y := by simp [shrink,E.origin _ _ (E.covers _)]
  map_one_left y := by simp [shrink,(E.left _ y (E.covers _)).2]
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let a := E.π p.2
    have hU : ∀ᶠ q : I × E.A in 𝓝 p, E.π q.2 ∈ E.U a :=
      (E.π.continuous.comp continuous_snd).continuousAt.eventually
        ((E.opened a).eventually_mem (E.covers a))
    let D : Set (I × E.A) := {q | E.π q.2 ∈ E.U a}
    have hc : ContinuousOn (fun q : I × E.A => E.coord a q.2) D :=
      (E.read a).continuousOn.comp continuous_snd.continuousOn (fun _ h => h)
    have hf : ContinuousOn (fun q : I × E.A => (E.π q.2, q.1.val • E.coord a q.2)) D :=
      (E.π.continuous.comp continuous_snd).continuousOn.prodMk
        ((continuous_subtype_val.comp continuous_fst).continuousOn.smul hc)
    have ht0 : ContinuousOn (shrink E a) D :=
      (E.write a).continuousOn.comp hf (fun q hq => ⟨hq,stays (E.left a _ hq).1 q.1⟩)
    have ht : ContinuousAt (shrink E a) p := ht0.continuousAt hU
    exact ht.congr (hU.mono fun q hq => shrink_eq E a _ q hq (E.covers _))
end Radial
theorem homotopic_pull {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g)
    {a : C4 Y R} (ha : closed a) : exact4 (pull g a - pull f a) := by
  let P := P202.PrismHomotopy.chainPrism ℤ ℤ (f := TopCat.ofHom f) (g := TopCat.ofHom g) H
  have h := P.comm 4
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 5 4 from rfl)] at h
  refine ⟨a.comp (P.hom 3 4).hom,fun w => ?_⟩
  have e := congrArg (fun k => k w) h
  let K : ZChain X 3 →ₗ[ℤ] ZChain Y 4 := (P.hom 3 4).hom
  change push g w = K (bdMap X 3 w) + bdMap Y 4 (P.hom 4 5 w) + push f w at e
  change a (push g w) - a (push f w) = a (K (bdMap X 3 w))
  rw [e,a.map_add,a.map_add,show a (bdMap Y 4 (P.hom 4 5 w)) = 0 from ha _,add_zero,
    add_sub_cancel_right]

theorem pull_comp {T : Type} [TopologicalSpace T] (f : C(X,Y)) (g : C(Y,T)) (a : C4 T R) :
    pull (g.comp f) a = pull f (pull g a) := by
  apply LinearMap.ext
  intro w
  have e := (chainFunctor ℤ ℤ).map_comp (TopCat.ofHom f) (TopCat.ofHom g)
  exact congrArg a (congrArg (fun F => F.f 4 w) e)

theorem pull_id (a : C4 X R) : pull (ContinuousMap.id X) a = a := by
  apply LinearMap.ext
  intro w
  exact congrArg a (congrArg (fun F => F.f 4 w) ((chainFunctor ℤ ℤ).map_id (TopCat.of X)))

theorem disk_iso (E : DiskBundle) : Iso4 E.zero R := by
  constructor
  · intro a ha
    refine ⟨fun h => ?_, pull_exact E.zero⟩
    have t := homotopic_pull (radial E) ha
    rw [pull_id,pull_comp] at t
    obtain ⟨v,hv⟩ := t
    obtain ⟨w,hw⟩ := pull_exact E.π h
    refine ⟨v+w,fun x => ?_⟩
    rw [LinearMap.add_apply,← hv,← hw,LinearMap.sub_apply,sub_add_cancel]
  · intro b hb
    refine ⟨pull E.π b,pull_closed E.π hb,?_⟩
    have iden : E.π.comp E.zero = ContinuousMap.id Base := ContinuousMap.ext E.section_eq
    rw [← pull_comp,iden,pull_id,sub_self]
    exact ⟨0,fun _ => rfl⟩

theorem iso_comp {T : Type} [TopologicalSpace T] {f : C(X,Y)} {g : C(Y,T)}
    (hf : Iso4 f R) (hg : Iso4 g R) : Iso4 (g.comp f) R := by
  constructor
  · intro a ha
    rw [pull_comp,hf.1 _ (pull_closed g ha),hg.1 _ ha]
  · intro a ha
    obtain ⟨b,hb,hab⟩ := hf.2 a ha
    obtain ⟨c,hc,hbc⟩ := hg.2 b hb
    refine ⟨c,hc,?_⟩
    obtain ⟨v,hv⟩ := pull_exact f hbc
    obtain ⟨w,hw⟩ := hab
    rw [pull_comp]
    refine ⟨v+w,fun x => ?_⟩
    rw [LinearMap.add_apply,← hv,← hw]
    change pull f (pull g c) x - a x =
      (pull f (pull g c) x - pull f b x) + (pull f b x - a x)
    abel

section Extension
open P202Specs.SingularSubdivision P202Specs.SmallChainHomology
open P202.SmallChainHomology
variable (U : OpenCover (TopCat.of X) Bool)
abbrev sd (n m : ℕ) := iterateSubdivision ℤ (TopCat.of X) n m
abbrev prism (n m : ℕ) := iterateHomotopy ℤ (TopCat.of X) n m

lemma small_level {n : ℕ} (c : ZChain X n) : ∃ m, IsSmall U.sets (sd (X:=X) n m c) :=
  eventualSmall_of_generators ℤ (TopCat.of X) U n
    (fun s => P202.Topology.smallChainEventualSubdivision ℤ _ Bool U.sets U.isOpen U.covers n s) c

def adjust (a : C4 X R) (m : ℕ) : C4 X R :=
  a + (a.comp (bdMap X 4)).comp (prism (X:=X) 4 m)

lemma stable (a : C4 X R)
    (h : ∀ w : ZChain X 5, IsSmall U.sets w → a (bdMap X 4 w) = 0)
    (c : ZChain X 4) (m n : ℕ) (hm : IsSmall U.sets (sd (X:=X) 4 m c)) (hn : m ≤ n) :
    adjust a n c = adjust a m c := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    refine Eq.trans ?_ ih
    have hs := iterateSubdivision_small_of_le ℤ _ U 4 m k hk c hm
    have ht := (P202.SingularSubdivision.preserves_small ℤ _ U.sets 4 _ hs).2
    simp only [adjust,LinearMap.add_apply,LinearMap.comp_apply,prism,iterateHomotopy_succ,
      map_add,h _ ht,add_zero]

theorem extend_small (a : C4 X R)
    (h : ∀ w : ZChain X 5, IsSmall U.sets w → a (bdMap X 4 w) = 0) :
    ∃ z : C4 X R, closed z ∧ (∀ c, IsSmall U.sets c → z c = a c) ∧ ∀ c, ∃ n, z c = adjust a n c := by
  choose m hm using fun c : ZChain X 4 => small_level U c
  let f := fun c : ZChain X 4 => adjust a (m c) c
  have level (c : ZChain X 4) (n : ℕ) (hn : IsSmall U.sets (sd (X:=X) 4 n c)) :
      f c = adjust a n c := by
    rcases le_total (m c) n with l|l
    · exact (stable U a h c _ _ (hm c) l).symm
    · exact stable U a h c _ _ hn l
  let z : C4 X R := AddMonoidHom.toIntLinearMap
    { toFun := f
      map_zero' := by unfold f; rw [map_zero]
      map_add' := by
        intro x y
        let n := max (m x) (m y)
        have hx := iterateSubdivision_small_of_le ℤ _ U 4 _ n (le_max_left _ _) x (hm x)
        have hy := iterateSubdivision_small_of_le ℤ _ U 4 _ n (le_max_right _ _) y (hm y)
        have hs : IsSmall U.sets (sd (X:=X) 4 n (x+y)) := by
          rw [map_add]
          exact (smallModule ℤ U 4).add_mem hx hy
        rw [level _ n hs,level x n hx,level y n hy,map_add] }
  refine ⟨z,?_,?_,fun c => ⟨m c,rfl⟩⟩
  · intro w
    obtain ⟨n,hn⟩ := small_level U w
    have eq : bdMap X 4 (sd (X:=X) 5 n w) = sd (X:=X) 4 n (bdMap X 4 w) :=
      iterateSubdivision_boundary ℤ _ 4 n w
    have sm : IsSmall U.sets (sd (X:=X) 4 n (bdMap X 4 w)) := by
      rw [← eq]
      exact boundary_mem_smallModule ℤ U 4 _ hn
    change f (bdMap X 4 w) = 0
    rw [level _ n sm]
    have e := iterateHomotopy_identity ℤ (TopCat.of X) 4 n w
    change bdMap X 5 (prism (X:=X) 5 n w) + prism (X:=X) 4 n (bdMap X 4 w) =
      sd (X:=X) 5 n w - w at e
    have dd (t : ZChain X 6) : bdMap X 4 (bdMap X 5 t) = 0 :=
      congrArg (fun k => k t) ((complex ℤ ℤ (TopCat.of X)).d_comp_d 6 5 4)
    have d := congrArg (bdMap X 4) e
    rw [map_add,dd,zero_add,map_sub] at d
    change a (bdMap X 4 w) + a (bdMap X 4 (prism (X:=X) 4 n (bdMap X 4 w))) = 0
    rw [d,map_sub,h _ hn,zero_sub,add_neg_cancel]
  · intro c hc
    change f c = _
    rw [level c 0 hc]
    simp [adjust,prism]
end Extension
section ByZero
open scoped Simplicial
open Opposite Classical
variable (j : C(X,Y)) {n : ℕ}
abbrev post (s : S X n) : S Y n :=
  (TopCat.toSSet.map (TopCat.ofHom j)).app (op ⦋n⦌) s

lemma post_inj (hj : Function.Injective j) : Function.Injective (post j (n := n)) := by
  intro s t h
  apply (simplexEquiv _ _).injective
  ext x
  exact hj (congrArg (fun u => eval u x) h)

lemma lift_simplex (hj : Topology.IsEmbedding j) (s : S Y n)
    (h : inside (range j) s) : ∃ t, post j t = s := by
  choose f hf using h
  have e : j ∘ f = eval s := funext hf
  have hc : Continuous f := hj.isInducing.continuous_iff.mpr (e.symm ▸ (eval s).continuous)
  refine ⟨(simplexEquiv _ _).symm ⟨f,hc⟩,?_⟩
  apply (simplexEquiv _ _).injective
  unfold post
  rw [P202.SingularChains.simplexEquiv_postcomp,Equiv.apply_symm_apply]
  exact ContinuousMap.ext hf

def raw (u : C4 X ℤ) : C4 Y ℤ :=
  Finsupp.linearCombination ℤ fun s =>
    if h : ∃ t, post j t = s then u (Finsupp.single h.choose 1) else 0

lemma raw_pull (hj : Topology.IsEmbedding j) (u : C4 X ℤ) : pull j (raw j u) = u := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (ZChain X 4)).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne,pull,LinearMap.comp_apply,push]
  erw [P202.SingularChains.chainMap_single]
  have h : ∃ t, post j t = post j s := ⟨s,rfl⟩
  change raw j u (Finsupp.single (post j s) 1) = _
  simp [raw,post_inj j hj.injective h.choose_spec]

lemma vanish_on_basis {P : S Y n → Prop} (a : ZChain Y n →ₗ[ℤ] ℤ)
    (h : ∀ s, P s → a (Finsupp.single s 1) = 0) (w : ZChain Y n)
    (hw : ∀ s ∈ w.support, P s) : a w = 0 := by
  have e : w.sum (fun s m => Finsupp.single s m) = w := Finsupp.sum_single w
  conv_lhs => rw [← e,map_finsuppSum]
  apply Finset.sum_eq_zero
  intro s hs
  change a (Finsupp.single s (w s)) = 0
  rw [← Finsupp.smul_single_one s (w s),map_smul,h s (hw s hs),smul_zero]

lemma raw_away {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {u : C4 E.A ℤ} (hu : Thom E u) : away (range (G.j.comp E.zero)) (raw G.j u) := by
  apply vanish_on_basis (P := inside (range (G.j.comp E.zero))ᶜ)
  intro s hs
  simp only [raw,Finsupp.linearCombination_single,one_smul]
  split
  next h =>
    apply hu.2.1
    intro t ht x
    have e : t = h.choose := by simpa using ht
    subst t
    rintro ⟨y,hy⟩
    apply hs x
    refine ⟨y,?_⟩
    rw [← h.choose_spec]
    exact congrArg G.j hy
  · rfl
end ByZero
section CapCover
open P202Specs.SingularSubdivision P202Specs.SmallChainHomology
variable {E : DiskBundle} {d : Attachment E} (G : Gluing d)

lemma zero_interior (x : Base) : E.zero x ∉ Boundary E.A := by
  have hx := E.covers x
  have h := E.right x x hx 0 (by simp)
  rw [E.origin x x hx] at h
  rw [E.sphere x _ (by rw [h.1];exact hx),h.2,norm_zero]
  exact zero_ne_one

def capCover : OpenCover (TopCat.of G.X) Bool where
  sets
    | false => (range G.k)ᶜ
    | true => (range (G.j.comp E.zero))ᶜ
  isOpen := by
    let := d.compact
    rintro (_|_)
    · exact (isCompact_range G.k.continuous).isClosed.isOpen_compl
    · exact (isCompact_range (G.j.comp E.zero).continuous).isClosed.isOpen_compl
  covers := by
    intro y
    by_cases h : y ∈ range (G.j.comp E.zero)
    · obtain ⟨x,rfl⟩ := h
      refine ⟨false,?_⟩
      rintro ⟨b,hb⟩
      obtain ⟨t,ht,_⟩ := (G.seam _ _).mp hb.symm
      exact zero_interior x (ht ▸ (d.a.incl t).property)
    · exact ⟨true,h⟩

lemma boundary_inside {A : Set X} {s : S X 5} (h : inside A s) :
    supported A (bdMap X 4 (Finsupp.single s 1)) := by
  unfold bdMap
  erw [P202.SingularChains.boundary_single]
  intro t ht x
  by_contra hn
  apply Finsupp.mem_support_iff.mp ht
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have ne : face i s ≠ t := by
    rintro rfl
    exact hn (h (faceInclusion i x))
  simp [Finsupp.single_eq_of_ne ne.symm]

lemma raw_small {u : C4 E.A ℤ} (hu : Thom E u)
    (w : ZChain G.X 5) (hw : IsSmall (capCover G).sets w) :
    raw G.j u (bdMap G.X 4 w) = 0 := by
  refine vanish_on_basis (P := fun s => ∃ i, range (eval s) ⊆ (capCover G).sets i)
    ((raw G.j u).comp (bdMap G.X 4)) ?_ w hw
  rintro s ⟨i,hi⟩
  cases i
  · have hs : inside (range G.j) s := by
      intro x
      have h : eval s x ∈ range G.j ∪ range G.k := by rw [G.cover];trivial
      exact h.resolve_right (hi ⟨x,rfl⟩)
    obtain ⟨t,rfl⟩ := lift_simplex G.j G.left.2 s hs
    let F := chainMap ℤ ℤ (TopCat.ofHom G.j)
    have he : F.f 5 (Finsupp.single t 1) = Finsupp.single (post G.j t) 1 :=
      P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom G.j) 5 t 1
    have e : bdMap G.X 4 (F.f 5 (Finsupp.single t 1)) =
        push G.j (bdMap E.A 4 (Finsupp.single t 1)) :=
      congrArg (fun k => k (Finsupp.single t 1)) (F.comm 5 4)
    rw [he] at e
    rw [LinearMap.comp_apply,e]
    change pull G.j (raw G.j u) _ = 0
    rw [raw_pull G.j G.left.2]
    exact hu.1 _
  · exact raw_away G hu _ (boundary_inside fun x => hi ⟨x,rfl⟩)
end CapCover
open P202.SmallChainHomology P202.SingularSubdivision
lemma prism_natural (j : C(X,Y)) (w : ZChain X 4) (n : ℕ) :
    prism (X:=Y) 4 n (push j w) =
      (chainMap ℤ ℤ (TopCat.ofHom j)).f 5 (prism (X:=X) 4 n w) := by
  have hs (m : ℕ) : sd (X:=Y) 4 m (push j w) = push j (sd (X:=X) 4 m w) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold sd at *
      rw [iterateSubdivision_succ,iterateSubdivision_succ,ih]
      exact subdivision_natural ℤ (TopCat.ofHom j) 4 _
  let F : ZChain X 5 →ₗ[ℤ] ZChain Y 5 := ((chainMap ℤ ℤ (TopCat.ofHom j)).f 5).hom
  change _ = F _
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    unfold prism at *
    unfold sd at hs
    rw [iterateHomotopy_succ,iterateHomotopy_succ,F.map_add,ih,hs]
    exact congrArg (F (iterateHomotopy ℤ (TopCat.of X) 4 n w) + ·)
      (homotopy_natural ℤ (TopCat.ofHom j) 4 _)

theorem extend_thom {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {u : C4 E.A ℤ} (hu : Thom E u) :
    ∃ z : C4 G.X ℤ, closed z ∧ away (range (G.j.comp E.zero)) z ∧ pull G.j z = u := by
  obtain ⟨z,hz,small,adj⟩ := extend_small (capCover G) (raw G.j u) (raw_small G hu)
  refine ⟨z,hz,?_,?_⟩
  · intro w hw
    rw [small w (by
      intro s hs
      refine ⟨true,?_⟩
      rintro _ ⟨x,rfl⟩
      exact hw s hs x)]
    exact raw_away G hu _ hw
  · apply LinearMap.ext
    intro w
    obtain ⟨n,hn⟩ := adj (push G.j w)
    change z (push G.j w) = u w
    rw [hn]
    let v := prism (X:=E.A) 4 n w
    let F := chainMap ℤ ℤ (TopCat.ofHom G.j)
    have e : bdMap G.X 4 (F.f 5 v) = push G.j (bdMap E.A 4 v) :=
      congrArg (fun k => k v) (F.comm 5 4)
    simp only [adjust,LinearMap.add_apply,LinearMap.comp_apply,prism_natural]
    rw [e]
    change pull G.j (raw G.j u) w + pull G.j (raw G.j u) (bdMap E.A 4 v) = _
    rw [raw_pull G.j G.left.2, show u (bdMap E.A 4 v) = 0 from hu.1 v,add_zero]

/-- Only the vanishing of H₃ and generation of H₄ are needed.
Primitivity follows separately from evaluation of the Thom class. -/
def Middle (s : ZChain X 4) : Prop :=
  (∀ y : ZChain X 3, bdMap X 2 y = 0 → ∃ x, bdMap X 3 x = y) ∧
  ∀ x : ZChain X 4, bdMap X 3 x = 0 → ∃ m : ℤ, ∃ w, x - m • s = bdMap X 4 w

theorem detects {s : ZChain X 4} (h : Middle s)
    (a : C4 X R) (ha : closed a) (hs : a s = 0) : exact4 a := by
  have zero (x : ZChain X 4) (hx : bdMap X 3 x = 0) : a x = 0 := by
    obtain ⟨m,w,hw⟩ := h.2 x hx
    rw [sub_eq_iff_eq_add.mp hw,map_add,map_zsmul,hs,smul_zero,add_zero]
    exact ha w
  let d := bdMap X 2
  let b := bdMap X 3
  have : Module.Free ℤ d.range := P103.Ch11.ArbitraryRankPIDSubmodules.free_submodule ℤ _ _
  have : Module.Free ℤ b.range := P103.Ch11.ArbitraryRankPIDSubmodules.free_submodule ℤ _ _
  obtain ⟨r,hr⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨l,hl⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  let p := (LinearMap.id : ZChain X 3 →ₗ[ℤ] ZChain X 3) - r.comp d.rangeRestrict
  have hp (y : ZChain X 3) : p y ∈ LinearMap.range b := by
    apply h.1
    change d (y - r (d.rangeRestrict y)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hr (d.rangeRestrict y))).symm
  let t := l.comp (p.codRestrict (LinearMap.range b) hp)
  refine ⟨a.comp t,fun x => ?_⟩
  have dd : d (b x) = 0 :=
    congrArg (fun k => k x) ((complex ℤ ℤ (TopCat.of X)).d_comp_d 4 3 2)
  have e : b (t (b x)) = p (b x) :=
    congrArg Subtype.val (LinearMap.congr_fun hl ⟨_,hp (b x)⟩)
  have ep : p (b x) = b x := by
    change b x - r (d.rangeRestrict (b x)) = b x
    rw [show d.rangeRestrict (b x) = 0 from Subtype.ext dd,map_zero,sub_zero]
  have eq := zero (x - t (b x)) (by change b _ = 0; rw [map_sub,e,ep,sub_self])
  rw [map_sub,sub_eq_zero] at eq
  exact eq

theorem restriction {K : Type} [CommRing K] (i : C(X,Y)) {s : ZChain X 4}
    (hs : fundamental ∅ s) (baseH : Middle s) (capH : Middle (push i s))
    {z : C4 Y K} (hz : closed z) (one : pull i z s = 1) : Iso4 i K := by
  constructor
  · intro a ha
    exact ⟨fun h => detects capH a ha (eval_exact hs h),pull_exact i⟩
  · intro a ha
    let m := a s
    refine ⟨m • z,?_,detects baseH _ ?_ ?_⟩
    · intro w
      change m * z _ = 0
      rw [hz w,mul_zero]
    · intro w
      have h := pull_closed i hz w
      change m * pull i z _ - a _ = 0
      rw [h,ha w,mul_zero,sub_self]
    · change m * pull i z s - a s = 0
      rw [one,mul_one,show m = a s from rfl,sub_self]

lemma cancel_iso {T : Type} [TopologicalSpace T] {f : C(X,Y)} {g : C(Y,T)}
    (hf : Iso4 f R) (h : Iso4 (g.comp f) R) : Iso4 g R := by
  constructor
  · intro a ha
    have e := h.1 a ha
    rw [pull_comp,hf.1 _ (pull_closed g ha)] at e
    exact e
  · intro a ha
    obtain ⟨b,hb,hba⟩ := h.2 _ (pull_closed f ha)
    refine ⟨b,hb,(hf.1 _ ?_).mp ?_⟩
    · intro w
      rw [LinearMap.sub_apply,pull_closed g hb w,ha w,sub_self]
    · rw [pull_comp] at hba
      exact hba

theorem cap_of_middle {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {s : ZChain Base 4} (hs : fundamental ∅ s)
    {u : C4 E.A ℤ} (hu : Thom E u) (he : pull E.zero u s = 1)
    (baseH : Middle s) (capH : Middle (push (G.j.comp E.zero) s))
    (duality : ∀ z : C4 G.X ℤ, closed z → away (range (G.j.comp E.zero)) z →
      pull G.j z = u → ∃ c : ZChain G.X 8, fundamental ∅ c ∧
      ∃ w : ZChain G.X 5, cap4 z c - push (G.j.comp E.zero) s = bdMap G.X 4 w) :
    Invariants G u s := by
  obtain ⟨z,hz,awayZ,res⟩ := extend_thom G hu
  obtain ⟨c,hc,dual⟩ := duality z hz awayZ res
  have one : pull (G.j.comp E.zero) z s = 1 := by rw [pull_comp,res,he]
  have hi := restriction _ hs baseH capH hz one
  have hiR := restriction _ hs baseH capH (real_closed hz) (by
    change (↑(pull (G.j.comp E.zero) z s) : ℝ) = 1
    rw [one,Int.cast_one])
  refine invariants_of_duality G hs he (cancel_iso (disk_iso E) hi) hi hiR
    (detects baseH) (detects baseH) c hc z hz awayZ ?_ dual
  rw [res,sub_self]
  exact ⟨0,fun _ _ => rfl,fun _ => rfl⟩


lemma detects_boundary {s : ZChain X 4} (h : Middle s) {z : C4 X ℤ} (hz : closed z)
    (one : z s = 1) {x : ZChain X 4} (hx : bdMap X 3 x = 0) (ev : z x = 1) :
    ∃ w, x - s = bdMap X 4 w := by
  obtain ⟨m,w,hw⟩ := h.2 x hx
  have e := congrArg z hw
  rw [map_sub,map_zsmul,one,ev,show z (bdMap X 4 w) = 0 from hz w] at e
  have em : m = 1 := by simpa using (sub_eq_zero.mp e).symm
  rw [em,one_smul] at hw
  exact ⟨w,hw⟩

lemma fundamental_neg {c : ZChain X 8} (hc : fundamental ∅ c) : fundamental ∅ (-c) := by
  constructor
  · change supported ∅ (bdMap X 7 (-c))
    rw [map_neg,cycle8 hc,neg_zero]
    intro s hs
    simp at hs
  · intro x hx y hy
    obtain ⟨m,hm,uniq⟩ := hc.2 x hx y hy
    refine ⟨-m,by simpa using hm,?_⟩
    intro n hn
    have e := uniq (-n) (by simpa using hn)
    omega

lemma unit_square {s : ZChain X 4} {c : ZChain X 8} (hc : fundamental ∅ c)
    {z : C4 X ℤ} (hz : closed z) (one : z s = 1)
    (gen : ∀ a : C4 X ℤ, closed a → ∃! m : ℤ, exact4 (a - m • z))
    (onto : ∃ a : C4 X ℤ, closed a ∧ ∃ w, cap4 a c - s = bdMap X 4 w) :
    pairing c z z = 1 ∨ pairing c z z = -1 := by
  obtain ⟨a,ha,w,hw⟩ := onto
  have ev : pairing c a z = 1 := by
    rw [cap_pairing,sub_eq_iff_eq_add.mp hw,z.map_add,show z (bdMap X 4 w) = 0 from hz w,
      zero_add,one]
  obtain ⟨m,hm,_⟩ := gen a ha
  have he : exact4 (realify a - (m : ℝ) • realify z) := by
    obtain ⟨v,hv⟩ := hm
    refine ⟨(Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap.comp v,fun x => ?_⟩
    change (a x : ℝ) - (m : ℝ) * (z x : ℝ) = (v _ : ℝ)
    rw [← hv,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul]
  have e : pairing c (realify a) (realify z) -
      (m : ℝ) * pairing c (realify z) (realify z) = 0 := by
    rw [← exact_left hc he (real_closed hz)]
    simp only [pairing,Finsupp.sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [real_pairing,real_pairing,ev,sub_eq_zero] at e
  have eq : (1 : ℤ) = m * pairing c z z := by exact_mod_cast e
  exact Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right (show IsUnit (m * pairing c z z)
    from eq ▸ isUnit_one))

lemma cap_neg (z : C4 X ℤ) (c : ZChain X 8) : cap4 z (-c) = -cap4 z c := by
  simp [cap4,Finsupp.sum,Finset.sum_neg_distrib]

/-- The part of ordinary integral duality needed here, before choosing a sign. -/
def MiddleDuality (X : Type) [TopologicalSpace X] : Prop :=
  ∃ c : ZChain X 8, fundamental ∅ c ∧
    (∀ a : C4 X ℤ, closed a → bdMap X 3 (cap4 a c) = 0) ∧
    ∀ s : ZChain X 4, bdMap X 3 s = 0 →
      ∃ a : C4 X ℤ, closed a ∧ ∃ w, cap4 a c - s = bdMap X 4 w

theorem orient_cap {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {s : ZChain Base 4} (hs : fundamental ∅ s)
    {u : C4 E.A ℤ} (hu : Thom E u) (he : pull E.zero u s = 1)
    (baseH : Middle s) (capH : Middle (push (G.j.comp E.zero) s))
    (pd : MiddleDuality G.X) : Invariants G u s := by
  apply cap_of_middle G hs hu he baseH capH
  intro z hz _ res
  let i := G.j.comp E.zero
  have one : pull i z s = 1 := by unfold i; rw [pull_comp,res,he]
  have hi := restriction i hs baseH capH hz one
  have gen := generator i s hs hi (detects baseH) z hz one
  obtain ⟨c,hc,cyc,onto⟩ := pd
  have hcycle : bdMap G.X 3 (push i s) = 0 := by
    let F := chainMap ℤ ℤ (TopCat.ofHom i)
    have h : bdMap G.X 3 (push i s) = F.f 3 (bdMap Base 3 s) :=
      congrArg (fun k => k s) (F.comm 4 3)
    rw [h,show bdMap Base 3 s = 0 from fundamental_cycle hs]
    exact (F.f 3).hom.map_zero
  rcases unit_square hc hz (show z (push i s) = 1 from one) gen (onto _ hcycle) with h|h
  · rw [cap_pairing] at h
    exact ⟨c,hc,detects_boundary capH hz one (cyc z hz) h⟩
  · rw [cap_pairing] at h
    refine ⟨-c,fundamental_neg hc,detects_boundary capH hz one ?_ ?_⟩
    · rw [cap_neg,map_neg,cyc z hz,neg_zero]
    · rw [cap_neg,map_neg,h,neg_neg]


section Push
variable {n : ℕ}
abbrev mapC (f : C(X,Y)) (n : ℕ) : ZChain X n →ₗ[ℤ] ZChain Y n :=
  ((chainMap ℤ ℤ (TopCat.ofHom f)).f n).hom

lemma mapC_bd (f : C(X,Y)) (x : ZChain X (n+1)) :
    bdMap Y n (mapC f (n+1) x) = mapC f n (bdMap X n x) :=
  congrArg (fun k => k x) ((chainMap ℤ ℤ (TopCat.ofHom f)).comm (n+1) n)

def OntoCycles (f : C(X,Y)) (n : ℕ) : Prop :=
  ∀ y : ZChain Y (n+1), bdMap Y n y = 0 → ∃ x : ZChain X (n+1), bdMap X n x = 0 ∧
    ∃ w, y - mapC f (n+1) x = bdMap Y (n+1) w

lemma middle_push (f : C(X,Y)) {s : ZChain X 4} (hs : Middle s)
    (h3 : OntoCycles f 2) (h4 : OntoCycles f 3) : Middle (push f s) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,w,hw⟩ := h3 y hy
    obtain ⟨v,rfl⟩ := hs.1 x hx
    refine ⟨w + mapC f 4 v,?_⟩
    rw [map_add,mapC_bd,← hw,sub_add_cancel]
  · intro y hy
    obtain ⟨x,hx,w,hw⟩ := h4 y hy
    obtain ⟨m,v,hv⟩ := hs.2 x hx
    refine ⟨m,w + mapC f 5 v,?_⟩
    rw [map_add,mapC_bd,← hw,← hv,map_sub,map_zsmul]
    change y - m • mapC f 4 s = _
    abel

theorem disk_onto (E : DiskBundle) (n : ℕ) : OntoCycles E.zero n := by
  intro y hy
  let f := E.zero.comp E.π
  let P := P202.PrismHomotopy.chainPrism ℤ ℤ (f := TopCat.ofHom f)
    (g := TopCat.ofHom (ContinuousMap.id E.A)) (radial E)
  have h := P.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at h
  let k : ZChain E.A n →ₗ[ℤ] ZChain E.A (n+1) := (P.hom n (n+1)).hom
  let w : ZChain E.A (n+2) := P.hom (n+1) (n+2) y
  have e := congrArg (fun a => a y) h
  change mapC (ContinuousMap.id E.A) (n+1) y =
    k (bdMap E.A n y) + bdMap E.A (n+1) w + mapC f (n+1) y at e
  have l : mapC (ContinuousMap.id E.A) (n+1) y = y :=
    congrArg (fun F => F.f (n+1) y) ((chainFunctor ℤ ℤ).map_id (TopCat.of E.A))
  have r : mapC f (n+1) y = mapC E.zero (n+1) (mapC E.π (n+1) y) :=
    congrArg (fun F => F.f (n+1) y)
      ((chainFunctor ℤ ℤ).map_comp (TopCat.ofHom E.π) (TopCat.ofHom E.zero))
  rw [hy,map_zero,zero_add,l,r] at e
  exact ⟨mapC E.π (n+1) y,by rw [mapC_bd,hy,map_zero],w,sub_eq_iff_eq_add.mpr e⟩

theorem cap_reduction {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {s : ZChain Base 4} (hs : fundamental ∅ s)
    {u : C4 E.A ℤ} (hu : Thom E u) (he : pull E.zero u s = 1)
    (baseH : Middle s) (h3 : OntoCycles G.j 2) (h4 : OntoCycles G.j 3)
    (pd : MiddleDuality G.X) : Invariants G u s := by
  have diskH := middle_push E.zero baseH (disk_onto E 2) (disk_onto E 3)
  have capH := middle_push G.j diskH h3 h4
  have e : push (G.j.comp E.zero) s = push G.j (push E.zero s) :=
    congrArg (fun F => F.f 4 s)
      ((chainFunctor ℤ ℤ).map_comp (TopCat.ofHom E.zero) (TopCat.ofHom G.j))
  exact orient_cap G hs hu he baseH (e.symm ▸ capH) pd
end Push
section Sphere
open CategoryTheory P202Specs.UniversalCoefficientsCohomology
abbrev red (X : Type) [TopologicalSpace X] := reducedComplex ℤ ℤ (TopCat.of X)
def liftC (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X n ≃ₗ[ℤ] (red X).X (n : ℤ) :=
  (reducedNonnegativeIso ℤ ℤ (TopCat.of X) n).toLinearEquiv.symm

lemma liftC_bd (n : ℕ) (w : ZChain X (n+1)) :
    (red X).d ((n+1 : ℕ) : ℤ) (n : ℤ) (liftC X (n+1) w) = liftC X n (bdMap X n w) := by
  apply (liftC X n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (fun k => k w) (P202.SingularChains.reduced_boundary ℤ ℤ (TopCat.of X) n)

abbrev Cy (X : Type) [TopologicalSpace X] (n : ℕ) :=
  Algebraic.cycles (red X) ((n+1 : ℕ) : ℤ)

def liftedCycle (n : ℕ) (x : ZChain X (n+1)) (hx : bdMap X n x = 0) : Cy X n := by
  refine ⟨liftC X (n+1) x,?_⟩
  change (red X).d _ ((ComplexShape.down ℤ).next ((n+1 : ℕ) : ℤ)) _ = 0
  rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) (n : ℤ) by simp),liftC_bd,hx,map_zero]

lemma boundary_of_class_zero {K : Type} [CommRing K] (C : ChainComplex (ModuleCat K) ℤ)
    (n : ℤ) (x : Algebraic.cycles C n) (h : Algebraic.homologyClass C n x = 0) :
    x ∈ Algebraic.cycleBoundaries C n :=
  (Submodule.Quotient.mk_eq_zero _).mp h

lemma class_onto {K : Type} [CommRing K] (C : ChainComplex (ModuleCat K) ℤ) (n : ℤ) :
    Function.Surjective (Algebraic.homologyClass C n) :=
  (Algebraic.cycleBoundaries C n).mkQ_surjective

lemma lower_bound {n : ℕ} (x : Cy X n)
    (h : Algebraic.homologyClass (red X) _ x = 0) :
    ∃ w, bdMap X (n+1) w = (liftC X (n+1)).symm x.val := by
  have hx : x ∈ Algebraic.cycleBoundaries (red X) _ :=
    boundary_of_class_zero (red X) _ _ h
  change x.val ∈ LinearMap.range ((red X).d
    ((ComplexShape.down ℤ).prev ((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ)).hom at hx
  rw [(ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) by simp;omega)] at hx
  obtain ⟨w,hw⟩ := hx
  refine ⟨(liftC X (n+2)).symm w,?_⟩
  apply (liftC X (n+1)).injective
  rw [← liftC_bd,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hw

lemma sphere_fill {n k : ℕ} (hne : n+1 ≠ k)
    (x : ZChain (StandardSphere k) (n+1)) (hx : bdMap _ n x = 0) :
    ∃ w, bdMap _ (n+1) w = x := by
  have h := (P202.SpheresDisks.sphereHomology ℤ ℤ k (n+1)).2 hne
  have e := quotientHomologyEquiv ℤ (red (StandardSphere k)) ((n+1 : ℕ) : ℤ)
  have z : Algebraic.homologyClass _ _ (liftedCycle n x hx) = 0 := by
    apply e.symm.injective
    exact (ModuleCat.isZero_iff_subsingleton.mp h).elim _ _
  obtain ⟨w,hw⟩ := lower_bound _ z
  exact ⟨w,hw.trans ((liftC _ _).symm_apply_apply x)⟩

lemma sphere_cyclic :
    ∃ t : ZChain Base 4, ∀ x : ZChain Base 4, bdMap Base 3 x = 0 →
      ∃ m : ℤ, ∃ w, x - m • t = bdMap Base 4 w := by
  obtain ⟨e⟩ := (P202.SpheresDisks.sphereHomology ℤ ℤ 4 4).1 rfl
  let D := (quotientHomologyEquiv ℤ (red Base) 4).symm.trans e
  let q := Algebraic.homologyClass (red Base) 4
  obtain ⟨t,ht⟩ := class_onto (red Base) 4 (D.symm 1)
  have one : D (q t) = 1 := (congrArg D ht).trans (D.apply_symm_apply _)
  refine ⟨(liftC Base 4).symm t.val,fun x hx => ?_⟩
  let y := liftedCycle 3 x hx
  let m := D (q y)
  have eq : q (y - m • t) = 0 := by
    apply D.injective
    rw [map_sub,map_zsmul,map_sub,map_zsmul,one,map_zero]
    change m - m • (1 : ℤ) = 0
    simp
  obtain ⟨w,hw⟩ := lower_bound (X:=Base) (n:=3) (y - m • t) eq
  refine ⟨m,w,?_⟩
  rw [hw]
  change _ = (liftC Base 4).symm (liftC Base 4 x - m • t.val)
  rw [map_sub,map_zsmul,LinearEquiv.symm_apply_apply]

theorem sphere_middle {s : ZChain Base 4} (hs : fundamental ∅ s)
    {a : C4 Base ℤ} (ha : closed a) (he : a s = 1) : Middle s := by
  refine ⟨fun x hx => sphere_fill (n:=2) (k:=4) (by decide) x hx,?_⟩
  obtain ⟨t,ht⟩ := sphere_cyclic
  obtain ⟨m,v,hv⟩ := ht s (fundamental_cycle hs)
  have e := congrArg a hv
  rw [map_sub,map_zsmul,he,show a (bdMap Base 4 v) = 0 from ha v,sub_eq_zero,
    smul_eq_mul] at e
  intro x hx
  obtain ⟨k,w,hw⟩ := ht x hx
  refine ⟨k * a t,w - (k * a t) • v,?_⟩
  rw [map_sub,map_zsmul,← hw,← hv,smul_sub,← mul_smul,mul_assoc,mul_comm (a t) m,← e,
    mul_one]
  abel
end Sphere

lemma push_inj (j : C(X,Y)) (h : Function.Injective j) : Function.Injective (mapC j n) :=
  Finsupp.mapDomain_injective (post_inj j h)

lemma lift_chain (j : C(X,Y)) (hj : Topology.IsEmbedding j) (y : ZChain Y n)
    (hy : supported (range j) y) : ∃ x, mapC j n x = y := by
  change y ∈ LinearMap.range (mapC j n)
  rw [← Finsupp.sum_single y]
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨t,rfl⟩ := lift_simplex j hj s (hy s hs)
  exact ⟨Finsupp.single t (y (post j t)),Finsupp.mapDomain_single⟩

lemma homotopy_push {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g)
    (y : ZChain X (n+1)) (hy : bdMap X n y = 0) :
    ∃ w, mapC g (n+1) y - mapC f (n+1) y = bdMap Y (n+1) w := by
  let P := P202.PrismHomotopy.chainPrism ℤ ℤ (f := TopCat.ofHom f) (g := TopCat.ofHom g) H
  have h := P.comm (n+1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at h
  let k : ZChain X n →ₗ[ℤ] ZChain Y (n+1) := (P.hom n (n+1)).hom
  let w : ZChain Y (n+2) := P.hom (n+1) (n+2) y
  have e := congrArg (fun a => a y) h
  change mapC g (n+1) y = k (bdMap X n y) + bdMap Y (n+1) w + mapC f (n+1) y at e
  rw [hy,map_zero,zero_add] at e
  exact ⟨w,sub_eq_iff_eq_add.mpr e⟩

abbrev D8 := ↥(Metric.closedBall (0 : W) 1)
abbrev P8 := {x : D8 // x.val ≠ 0}
def inc8 : C(P8,D8) := ⟨Subtype.val,continuous_subtype_val⟩
def norm8 : C(P8,StandardSphere 7) where
  toFun x := ⟨‖x.val.val‖⁻¹ • x.val.val,by
    simpa [Metric.mem_sphere,norm_smul] using inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)⟩
  continuous_toFun := by
    have h : Continuous (fun x : P8 => x.val.val) := continuous_subtype_val.comp continuous_subtype_val
    exact ((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul h).subtype_mk _
def edge8 : C(StandardSphere 7,P8) where
  toFun x := ⟨⟨x.val, Metric.sphere_subset_closedBall x.property⟩,by
    have h : ‖x.val‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)⟩
  continuous_toFun := by fun_prop
open scoped unitInterval
def radial8 (p : I × P8) : P8 := by
  let t := p.1.val
  let v := p.2.val.val
  have ht : 0 ≤ t := p.1.property.1
  have hu : t ≤ 1 := p.1.property.2
  have hv : v ≠ 0 := p.2.property
  have hn : ‖v‖ ≤ 1 := by simpa only [v,Metric.mem_closedBall,dist_zero_right] using p.2.val.property
  let r := (1-t) * ‖v‖⁻¹ + t
  have hr : 0 < r := by
    have hp := inv_pos.mpr (norm_pos_iff.mpr hv)
    rcases ht.eq_or_lt with e|e
    · simp [r,← e,hp]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hp.le) e
  refine ⟨⟨r • v,?_⟩,smul_ne_zero hr.ne' hv⟩
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  unfold r
  rw [add_mul,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),mul_one]
  nlinarith

def retract8 : ContinuousMap.Homotopy (edge8.comp norm8) (ContinuousMap.id P8) where
  toFun := radial8
  continuous_toFun := by
    have hv : Continuous (fun p : I × P8 => p.2.val.val) := by fun_prop
    have ht : Continuous (fun p : I × P8 => p.1.val) := by fun_prop
    exact (((((continuous_const.sub ht).mul (hv.norm.inv₀ (fun p =>
      norm_ne_zero_iff.mpr p.2.property))).add ht).smul hv).subtype_mk _).subtype_mk _
  map_zero_left x := by ext; simp [radial8,edge8,norm8]
  map_one_left x := by ext; simp [radial8]

lemma mapC_comp {T : Type} [TopologicalSpace T] (f : C(X,Y)) (g : C(Y,T)) (w : ZChain X n) :
    mapC (g.comp f) n w = mapC g n (mapC f n w) :=
  congrArg (fun F => F.f n w) ((chainFunctor ℤ ℤ).map_comp (TopCat.ofHom f) (TopCat.ofHom g))

lemma puncture_fill (hn : n+1 ≠ 7) (y : ZChain P8 (n+1)) (hy : bdMap P8 n y = 0) :
    ∃ w, bdMap P8 (n+1) w = y := by
  obtain ⟨w,hw⟩ := homotopy_push retract8 y hy
  obtain ⟨v,hv⟩ := sphere_fill hn (mapC norm8 _ y) (by rw [mapC_bd,hy,map_zero])
  have e : mapC (ContinuousMap.id P8) (n+1) y = y :=
    congrArg (fun F => F.f _ y) ((chainFunctor ℤ ℤ).map_id (TopCat.of P8))
  rw [e,mapC_comp] at hw
  exact ⟨w + mapC edge8 _ v,by rw [map_add,mapC_bd,hv,← hw,sub_add_cancel]⟩

lemma supported_bd {A : Set X} {w : ZChain X (n+1)} (h : supported A w) :
    supported A (bdMap X n w) := by
  intro t ht
  obtain ⟨s,hs,e⟩ := FlagComparison.map_support (bdMap X n) w ht
  obtain ⟨i,rfl⟩ := FlagComparison.integralD_support s e
  exact fun x => h s hs (faceInclusion i x)


section Move
open P202.SmallChainHomology
open P202Specs.SmallChainHomology P202Specs.SingularSubdivision
variable [T2Space X] (b : C(D8,X))
abbrev center : D8 := ⟨0,by simp⟩
def hole := ({b center} : Set X)ᶜ
def diskCover (V : Set X) (ho : IsOpen V) (hc : b center ∈ V) :
    OpenCover (TopCat.of X) Bool where
  sets i := if i then V else hole b
  isOpen := by rintro (_|_); exact isClosed_singleton.isOpen_compl;exact ho
  covers x := by
    by_cases h : x = b center
    · subst x;exact ⟨true,hc⟩
    · exact ⟨false,h⟩

lemma small_split (V : Set X) (ho : IsOpen V) (hc : b center ∈ V) (hv : V ⊆ range b)
    {z : ZChain X n} (hz : IsSmall (diskCover b V ho hc).sets z) :
    ∃ a d, supported (hole b) a ∧ supported (range b) d ∧ z = a + d := by
  classical
  let a := z.filter (inside (hole b))
  refine ⟨a,z-a,?_,?_,by abel⟩
  · intro s hs
    by_contra h
    exact Finsupp.mem_support_iff.mp hs (by simp [a,h])
  · intro s hs x
    have hn := Finsupp.mem_support_iff.mp hs
    by_cases h : inside (hole b) s
    · exact (hn (by simp [a,h])).elim
    have hs' : s ∈ z.support := Finsupp.mem_support_iff.mpr (by simpa [a,h] using hn)
    obtain ⟨i,hi⟩ := hz _ hs'
    cases i
    · exact (h (fun t => hi ⟨t,rfl⟩)).elim
    · exact hv (hi ⟨x,rfl⟩)

omit [T2Space X] in
lemma puncture_boundary (hb : Topology.IsEmbedding b) (hn : n+1 ≠ 7)
    {y : ZChain X (n+1)} (hy : bdMap X n y = 0)
    (h1 : supported (hole b) y) (h2 : supported (range b) y) :
    ∃ w, supported (hole b) w ∧ supported (range b) w ∧ bdMap X (n+1) w = y := by
  classical
  let j := b.comp inc8
  have hj : Topology.IsEmbedding j := hb.comp Topology.IsEmbedding.subtypeVal
  have sy : supported (range j) y := by
    intro s hs x
    obtain ⟨v,hv⟩ := h2 s hs x
    have h : v.val ≠ 0 := by
      intro e
      apply h1 s hs x
      exact hv.symm.trans (congrArg b (Subtype.ext e))
    exact ⟨⟨v,h⟩,hv⟩
  obtain ⟨t,rfl⟩ := lift_chain j hj y sy
  have ht : bdMap P8 n t = 0 := by
    apply push_inj j hj.injective
    rw [← mapC_bd,hy,map_zero]
  obtain ⟨v,hv⟩ := puncture_fill hn t ht
  refine ⟨mapC j _ v,?_,?_,by rw [mapC_bd,hv]⟩
  · intro s hs x
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (show s ∈ (Finsupp.mapDomain (post j) v).support from hs))
    intro e
    exact (eval r x).property (congrArg Subtype.val (hb.injective
      (show b (eval r x).val = b center from e)))
  · intro s hs x
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
      (show s ∈ (Finsupp.mapDomain (post j) v).support from hs))
    exact ⟨(eval r x).val,rfl⟩
abbrev inclHole : C(↥(hole b),X) := ⟨Subtype.val,continuous_subtype_val⟩
theorem move_off (V : Set X) (ho : IsOpen V) (hc : b center ∈ V) (hv : V ⊆ range b)
    (hb : Topology.IsEmbedding b) (hn : n+1 ≠ 7) : OntoCycles (inclHole b) (n+1) := by
  intro y hy
  obtain ⟨m,hm⟩ := small_level (diskCover b V ho hc) y
  obtain ⟨a,d,ha,hd,eq⟩ := small_split b V ho hc hv hm
  have h := iterateHomotopy_identity ℤ (TopCat.of X) (n+1) m y
  change bdMap X (n+2) (prism (X:=X) (n+2) m y) +
    prism (X:=X) (n+1) m (bdMap X (n+1) y) = sd (X:=X) (n+2) m y - y at h
  rw [hy,map_zero,add_zero,eq] at h
  have hadd : bdMap X (n+1) a + bdMap X (n+1) d = 0 := by
    rw [← map_add,← eq]
    have e : bdMap X (n+1) (sd (X:=X) (n+2) m y) =
        sd (X:=X) (n+1) m (bdMap X (n+1) y) := iterateSubdivision_boundary ℤ _ _ _ _
    rw [e,hy,map_zero]
  have hy' : supported (hole b) (bdMap X (n+1) d) := by
    rw [eq_neg_of_add_eq_zero_right hadd,← zero_sub]
    exact FlagComparison.sup_sub FlagComparison.sup_zero (supported_bd ha)
  have hh : bdMap X n (bdMap X (n+1) d) = 0 :=
    congrArg (fun k => k d) ((complex ℤ ℤ (TopCat.of X)).d_comp_d (n+2) (n+1) n)
  obtain ⟨w,hw,hw',e⟩ := puncture_boundary b hb hn hh hy' (supported_bd hd)
  have : ContractibleSpace D8 := (convex_closedBall (0 : W) 1).contractibleSpace ⟨0,center.property⟩
  have : ContractibleSpace (range b) := hb.toHomeomorph.symm.contractibleSpace
  have : Nonempty (range b) := ⟨⟨_,center,rfl⟩⟩
  have cyc : FlagComparison.redCycle (d-w) := by
    change bdMap X (n+1) (d-w) = 0
    rw [map_sub,e,sub_self]
  obtain ⟨v,_,hv'⟩ := FlagComparison.fill_supported (FlagComparison.sup_sub hd hw') cyc
  change bdMap X (n+2) v = d-w at hv'
  have hs : supported (hole b) (a+w) := by
    rw [← sub_neg_eq_add]
    apply FlagComparison.sup_sub ha
    rw [← zero_sub]
    exact FlagComparison.sup_sub FlagComparison.sup_zero hw
  obtain ⟨x,hx⟩ := FlagComparison.include_lift hs
  change mapC (inclHole b) (n+2) x = a+w at hx
  refine ⟨x,?_,v - prism (X:=X) (n+2) m y,?_⟩
  · apply push_inj (inclHole b) Subtype.val_injective
    rw [← mapC_bd,hx,map_zero,map_add,e,hadd]
  · rw [hx,map_sub,h,hv']
    abel
end Move

section CapDisk
variable {E : DiskBundle} {d : Attachment E} (G : Gluing d)
def standardDisk (d : Attachment E) : d.B ≃ₜ D8 :=
  d.standard.2.1.toHomeomorph.trans (Homeomorph.setCongr d.standard.2.2.2)
def diskMap : C(D8,G.X) := G.k.comp ⟨(standardDisk d).symm,(standardDisk d).symm.continuous⟩

lemma disk_embed : Topology.IsEmbedding (diskMap G) :=
  G.right.2.comp (standardDisk d).symm.isEmbedding

lemma disk_range : range (diskMap G) = range G.k := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨standardDisk d v,congrArg G.k ((standardDisk d).symm_apply_apply v)⟩

lemma on_seam (v : D8) : diskMap G v ∈ range G.j ↔ ‖v.val‖ = 1 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,_,ht⟩ := (G.seam x ((standardDisk d).symm v)).mp hx
    have e : standardDisk d (d.b.incl t).val = v :=
      (congrArg (standardDisk d) ht).trans ((standardDisk d).apply_symm_apply v)
    rw [← e]
    change ‖d.chart _‖ = 1
    rw [d.attach]
    simp
  · intro h
    let y : StandardSphere 7 := ⟨v.val,by simpa only [Metric.mem_sphere,dist_zero_right] using h⟩
    let t := d.φ.symm y
    have e : standardDisk d (d.b.incl t).val = v :=
      Subtype.ext ((d.attach t).trans (congrArg Subtype.val (d.φ.apply_symm_apply y)))
    exact ⟨_,(G.seam _ _).mpr ⟨t,rfl,(standardDisk d).eq_symm_apply.mpr e⟩⟩

lemma hole_onto (hn : n+1 ≠ 7) : OntoCycles (inclHole (diskMap G)) (n+1) := by
  have := E.compact
  apply move_off _ (range G.j)ᶜ (isCompact_range G.j.continuous).isClosed.isOpen_compl
    _ _ (disk_embed G) hn
  · rw [mem_compl_iff,on_seam];simp
  · rw [disk_range]
    intro y hy
    have h : y ∈ range G.j ∪ range G.k := by rw [G.cover];trivial
    exact h.resolve_left hy
abbrev U8 := ↥(hole (diskMap G))
def j8 : C(P8,G.X) := (diskMap G).comp inc8

lemma j8_emb : Topology.IsEmbedding (j8 G) := (disk_embed G).comp Topology.IsEmbedding.subtypeVal

lemma in_j8 (x : U8 G) (h : x.val ∈ range G.k) : x.val ∈ range (j8 G) := by
  rw [← disk_range] at h
  obtain ⟨v,hv⟩ := h
  have hn : v.val ≠ 0 := fun h0 => x.property
    (show x.val = diskMap G center from hv.symm.trans (congrArg _ (Subtype.ext h0)))
  exact ⟨⟨v,hn⟩,hv⟩

lemma fixed8 (x : P8) (h : j8 G x ∈ range G.j) (t : I) :
    retract8 (t,x) = x := by
  have e := (on_seam G x.val).mp h
  apply Subtype.ext
  apply Subtype.ext
  change ((1-t.val) * ‖x.val.val‖⁻¹ + t.val) • x.val.val = x.val.val
  simp [e]

lemma push_to_disk : ∃ f : C(U8 G,G.X), (∀ x, f x ∈ range G.j) ∧
    ∃ H : ContinuousMap.Homotopy f (inclHole (diskMap G)), ∀ p, H p ∈ hole (diskMap G) := by
  classical
  have : Nonempty P8 := ⟨edge8 ⟨EuclideanSpace.single 0 1,by simp⟩⟩
  let r : U8 G → P8 := fun x => Function.invFun (j8 G) x.val
  have hr (x : U8 G) (hx : x.val ∈ range G.k) : j8 G (r x) = x.val :=
    Function.invFun_eq (in_j8 G x hx)
  let H := fun p : I × U8 G => if p.2.val ∈ range G.k then
    j8 G (retract8 (p.1,r p.2)) else p.2.val
  let proj : I × U8 G → G.X := fun p => p.2.val
  have hp : Continuous proj := continuous_subtype_val.comp continuous_snd
  have hcover : proj ⁻¹' range G.j ∪ proj ⁻¹' range G.k = univ := by
    rw [← preimage_union,G.cover,preimage_univ]
  have hcont : Continuous H := by
    have := E.compact
    have := d.compact
    rw [← continuousOn_univ,← hcover,continuousOn_union_iff_of_isClosed
      ((isCompact_range G.j.continuous).isClosed.preimage hp)
      ((isCompact_range G.k.continuous).isClosed.preimage hp)]
    constructor
    · apply hp.continuousOn.congr
      intro p h
      unfold H
      split
      next hk =>
        rw [fixed8 G _ (by rw [hr _ hk];exact h),hr _ hk]
      · rfl
    · have hc : ContinuousOn (fun p : I × U8 G => r p.2) (proj ⁻¹' range G.k) :=
        (j8_emb G).continuousOn_iff.mpr (hp.continuousOn.congr (fun p h => hr _ h))
      exact (j8 G).continuous.comp_continuousOn (retract8.continuous.comp_continuousOn
        (continuous_fst.continuousOn.prodMk hc)) |>.congr (fun p h => ite_eq_left h)
  let f : C(U8 G,G.X) := ⟨fun x => H (0,x),hcont.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨f,?_,⟨⟨H,hcont⟩,fun _ => rfl,?_⟩,?_⟩
  · intro x
    change H (0,x) ∈ _
    unfold H
    split
    · rw [show retract8 (0,r x) = edge8 (norm8 (r x)) from retract8.map_zero_left _]
      apply (on_seam G _).mpr
      change ‖(norm8 (r x)).val‖ = 1
      simp
    · have h : x.val ∈ range G.j ∪ range G.k := by rw [G.cover];trivial
      exact h.resolve_right (by assumption)
  · intro x
    change H (1,x) = x.val
    unfold H
    split
    next h => rw [show retract8 (1,r x) = r x from retract8.map_one_left _];exact hr x h
    · rfl

  · intro p
    change H p ∈ _
    unfold H
    split
    · intro e
      exact (retract8 (p.1,r p.2)).property
        (congrArg Subtype.val ((disk_embed G).injective
          (show diskMap G (retract8 (p.1,r p.2)).val = diskMap G center from e)))
    · exact p.2.property

lemma disk_inclusion_onto (hn : n+1 ≠ 7) : OntoCycles G.j (n+1) := by
  intro y hy
  obtain ⟨x,hx,v,hv⟩ := hole_onto G hn y hy
  obtain ⟨f,hf,H,_⟩ := push_to_disk G
  obtain ⟨w,hw⟩ := homotopy_push H x hx
  choose g hg using hf
  have e : G.j ∘ g = f := funext hg
  let a : C(U8 G,E.A) := ⟨g,G.left.2.isInducing.continuous_iff.mpr (e.symm ▸ f.continuous)⟩
  rw [show f = G.j.comp a from ContinuousMap.ext (fun t => (hg t).symm),mapC_comp] at hw
  exact ⟨mapC a _ x,by rw [mapC_bd,hx,map_zero],v+w,by rw [map_add,← hv,← hw];abel⟩
end CapDisk

theorem cap_middle {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {s : ZChain Base 4} (hs : fundamental ∅ s)
    {u : C4 E.A ℤ} (hu : Thom E u) (he : pull E.zero u s = 1) :
    Middle (push (G.j.comp E.zero) s) := by
  have baseH := sphere_middle hs (pull_closed _ hu.1) he
  have diskH := middle_push E.zero baseH (disk_onto E 2) (disk_onto E 3)
  have capH := middle_push G.j diskH (disk_inclusion_onto G (n:=1) (by decide))
    (disk_inclusion_onto G (n:=2) (by decide))
  have e : push (G.j.comp E.zero) s = push G.j (push E.zero s) :=
    congrArg (fun F => F.f 4 s)
      ((chainFunctor ℤ ℤ).map_comp (TopCat.ofHom E.zero) (TopCat.ofHom G.j))
  rw [e]
  exact capH

theorem restrictions {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    {s : ZChain Base 4} (hs : fundamental ∅ s)
    {u : C4 E.A ℤ} (hu : Thom E u) (he : pull E.zero u s = 1) :
    Iso4 G.j ℤ ∧ Iso4 (G.j.comp E.zero) ℤ ∧ Iso4 (G.j.comp E.zero) ℝ := by
  obtain ⟨z,hz,_,res⟩ := extend_thom G hu
  have h := sphere_middle hs (pull_closed _ hu.1) he
  have h' := cap_middle G hs hu he
  have one : pull (G.j.comp E.zero) z s = 1 := by rw [pull_comp,res,he]
  have hi := restriction _ hs h h' hz one
  refine ⟨cancel_iso (disk_iso E) hi,hi,restriction _ hs h h' (real_closed hz) ?_⟩
  change (↑(pull (G.j.comp E.zero) z s) : ℝ) = 1
  rw [one,Int.cast_one]

theorem of_middle_duality (pd : ∀ {E : DiskBundle} {d : Attachment E} (G : Gluing d),
    MiddleDuality G.X) : CapSpec.statement := by
  intro E d s hs u hu he
  obtain ⟨G⟩ := glue_cap E d
  exact ⟨G,orient_cap G hs hu he (sphere_middle hs (pull_closed _ hu.1) he)
    (cap_middle G hs hu he) (pd G)⟩
end IndexGeometry.TOP08.CapSquare
noncomputable section
open P202Specs.SingularChains Set
namespace IndexGeometry.TOP08.CapSquare
open Geometry DualCells CapSpec
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {X : Type} [TopologicalSpace X]

section Puncture
variable {E : DiskBundle} {d : Attachment E} (G : Gluing d)
lemma in_hole (x : E.A) : G.j x ∈ hole (diskMap G) := by
  intro h
  have hh := (on_seam G center).mp ⟨x,h⟩
  simp at hh
def innerMap : C(E.A,U8 G) := ⟨fun x => ⟨G.j x,in_hole G x⟩,G.j.continuous.subtype_mk _⟩

lemma hole_fill (x : ZChain (U8 G) 7) (hx : bdMap (U8 G) 6 x = 0) :
    ∃ w, bdMap (U8 G) 7 w = x := by
  obtain ⟨f,hf,H,hH⟩ := push_to_disk G
  choose g hg using hf
  have e : G.j ∘ g = f := funext hg
  let a : C(U8 G,E.A) := ⟨g,G.left.2.isInducing.continuous_iff.mpr (e.symm ▸ f.continuous)⟩
  let K : ContinuousMap.Homotopy ((innerMap G).comp a) (ContinuousMap.id (U8 G)) :=
    ⟨⟨fun p => ⟨H p,hH p⟩,H.continuous.subtype_mk _⟩,
      fun p => Subtype.ext ((H.map_zero_left p).trans (hg p).symm),
      fun p => Subtype.ext (H.map_one_left p)⟩
  obtain ⟨v,hv⟩ := homotopy_push K x hx
  have l : mapC (ContinuousMap.id (U8 G)) 7 x = x :=
    congrArg (fun F => F.f 7 x) ((chainFunctor ℤ ℤ).map_id (TopCat.of (U8 G)))
  rw [l,mapC_comp] at hv
  obtain ⟨y,hy,w,hw⟩ := disk_onto E 6 (mapC a 7 x) (by rw [mapC_bd,hx,map_zero])
  obtain ⟨t,ht⟩ := sphere_fill (n:=6) (k:=4) (by decide) y hy
  refine ⟨v + mapC (innerMap G) 8 (w + mapC E.zero 8 t),?_⟩
  rw [map_add,mapC_bd,map_add,mapC_bd,ht,← hw,sub_add_cancel,← hv,sub_add_cancel]
lemma cap_connected : PathConnectedSpace G.X := by
  have : PathConnectedSpace Base := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  have : PathConnectedSpace D8 := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : W) 1).isPathConnected ⟨_,center.property⟩)
  let v : D8 := (edge8 ⟨EuclideanSpace.single 0 1,by simp⟩).val
  obtain ⟨a,ha⟩ := (on_seam G v).mpr (by simp [v,edge8])
  have reach (x : G.X) : Joined (G.j a) x := by
    have h : x ∈ range G.j ∪ range G.k := by rw [G.cover];trivial
    rcases h with ⟨b,rfl⟩ | h
    · apply Joined.map _ G.j.continuous
      have l : Joined (E.zero (E.π a)) a := ⟨(radial E).evalAt a⟩
      have r : Joined (E.zero (E.π b)) b := ⟨(radial E).evalAt b⟩
      exact l.symm.trans (((PathConnectedSpace.joined _ _).map E.zero.continuous).trans r)
    · rw [← disk_range] at h
      obtain ⟨b,rfl⟩ := h
      rw [ha]
      exact (PathConnectedSpace.joined v b).map (diskMap G).continuous
  exact ⟨⟨G.j a⟩,fun x y => (reach x).symm.trans (reach y)⟩
end Puncture

open P202Specs.LocalOrientation P202.LocalOrientation P202Specs.RelativeSingularChains
open CategoryTheory
lemma orient_of_local [PreconnectedSpace X] (A : Manifold 8 X)
    (g : SupportedGroup ℤ X univ 8) (x : X)
    (hg : IsGenerator ℤ (restrictPoint ℤ (mem_univ x) 8 g)) : Nonempty (Orientation ℤ A) := by
  let o : LocalChoice ℤ 8 X := fun y => restrictPoint ℤ (mem_univ y) 8 g
  let S := {y : X | IsGenerator ℤ (o y)}
  have loc (y : X) : ∃ B : CoordinateBall A, y ∈ B.interior ∧
      ∃ w : SupportedGroup ℤ X B.closed 8, ∀ z (hz : z ∈ B.interior),
        (restrictPoint ℤ (B.interior_subset_closed hz) 8 w = o z) ∧
        (z ∈ S ↔ IsGenerator ℤ w) := by
    obtain ⟨B,hy,_⟩ := coordinateBall_basis A y isOpen_univ (mem_univ y)
    let w := (relativeHomologyFunctor ℤ ℤ 8).map (supportMap (subset_univ B.closed)) g
    refine ⟨B,hy,w,fun z hz => ?_⟩
    have h := restrictPoint_support (subset_univ B.closed) (B.interior_subset_closed hz) 8 g
    refine ⟨h,?_⟩
    let e := LinearEquiv.ofBijective _ ((ballRestriction ℤ 8 X A B).2 z hz)
    change IsGenerator ℤ (o z) ↔ _
    have eq : e w = o z := h
    rw [← eq]
    exact generator_map_iff ℤ e w
  have cl : IsClopen S := by
    unfold IsClopen
    rw [← isOpen_compl_iff]
    constructor
    · refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
      obtain ⟨B,h,w,hw⟩ := loc y
      exact ⟨B.interior,fun z hz h' => hy ((hw y h).2.mpr ((hw z hz).2.mp h')),ball_interior_open B,h⟩
    · refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
      obtain ⟨B,h,w,hw⟩ := loc y
      exact ⟨B.interior,fun z hz => (hw z hz).2.mpr ((hw y h).2.mp hy),ball_interior_open B,h⟩
  have all (y : X) : y ∈ S := by rw [cl.eq_univ ⟨x,hg⟩];trivial
  refine ⟨o,all,fun y => ?_⟩
  obtain ⟨B,h,w,hw⟩ := loc y
  exact ⟨B,h,w,(hw y h).2.mp (all y),fun z hz => (hw z hz).1⟩
open SmoothManifolds.ModelData
def topological (M : Space) (hc : ClosedSpace M) : Manifold M.dim M where
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := univ
  covers x := by
    let c := chartAt (IndexGeometry.TOP05.Collars.CSpace M) x
    have hi : M.model.IsInteriorPoint x :=
      (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr (by
        change x ∉ M.model.boundary M
        rw [hc.2];simp)
    have hr : range M.model = modelSet M.dim M.kind := by
      ext p
      constructor
      · rintro ⟨q,rfl⟩
        rw [M.inclusion];exact q.property
      · exact fun h => ⟨⟨p,h⟩,M.inclusion _⟩
    unfold ModelWithCorners.IsInteriorPoint at hi
    rw [hr,IndexGeometry.TOP05.Collars.ext_value] at hi
    let d := c.trans (FlagCap.ambientInterior _ (c x))
    let e : Euclidean M.dim ≃ₜ Coordinate M.dim := (Homeomorph.Set.univ _).symm
    exact ⟨d.trans e.toOpenPartialHomeomorph,trivial,⟨⟨mem_chart_source _ _,hi⟩,trivial⟩⟩

open P202.CapProducts HomologicalComplex
abbrev OC (X : Type) [TopologicalSpace X] := ordinaryComplex ℤ ℤ (TopCat.of X)
abbrev liftOrd (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X n ≃ₗ[ℤ] (OC X).X (n : ℤ) :=
  (ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) n).toLinearEquiv.symm
abbrev rel (A : Set X) := ordinary ℤ ℤ (FlagComparison.subPair A)
abbrev pr (A : Set X) := projection (ordinaryFunctor ℤ ℤ) (FlagComparison.subPair A)
def projC (A : Set X) (n : ℕ) : ZChain X n →ₗ[ℤ] (rel A).X (n : ℤ) :=
  ((pr A).f _).hom.comp (liftOrd X n).toLinearMap
lemma proj_surj (A : Set X) (n : ℕ) : Function.Surjective (projC A n) :=
  ((ModuleCat.epi_iff_surjective ((pr A).f (n : ℤ))).mp inferInstance).comp (liftOrd X n).surjective
lemma proj_zero (A : Set X) (n : ℕ) (z : ZChain X n) :
    projC A n z = 0 ↔ supported A z := by
  let e := (ordinaryDegreeIso ℤ ℤ (FlagComparison.subPair A) n).toLinearEquiv
  have h : e (projC A n z) = (FlagCap.projK A).f n z := by
    have eq := congrArg (fun k => k (liftOrd X n z))
      (P202.RelativeSingularChains.ordinary_degree ℤ ℤ (FlagComparison.subPair A) n)
    change e (projC A n z) = (FlagCap.projK A).f n ((liftOrd X n).symm (liftOrd X n z)) at eq
    rw [LinearEquiv.symm_apply_apply] at eq
    exact eq
  rw [← e.map_eq_zero_iff,h,FlagCap.proj_zero]

lemma lift_bd (n : ℕ) (z : ZChain X (n+1)) :
    (OC X).d ((n+1 : ℕ) : ℤ) (n : ℤ) (liftOrd X (n+1) z) = liftOrd X n (bdMap X n z) :=
  ordinary_boundary_inv ℤ _ n z

lemma proj_bd (A : Set X) (n : ℕ) (z : ZChain X (n+1)) :
    (rel A).d ((n+1 : ℕ) : ℤ) (n : ℤ) (projC A (n+1) z) = projC A n (bdMap X n z) := by
  have h := congrArg (fun k => k (liftOrd X (n+1) z)) ((pr A).comm ((n+1:ℕ):ℤ) (n:ℤ))
  change _ = (pr A).f _ ((OC X).d _ _ (liftOrd X (n+1) z)) at h
  rw [lift_bd] at h
  exact h

abbrev ZK (C : ChainComplex (ModuleCat ℤ) ℤ) := C.cycles 8
lemma dcycle (C : ChainComplex (ModuleCat ℤ) ℤ) (z : ZK C) :
    C.d 8 7 (C.iCycles 8 z) = 0 := congrArg (fun f => f z) (C.iCycles_d 8 7)

lemma proj_rep (A : Set X) (g : (rel A).homology 8) :
    ∃ (y : ZChain X 8) (z : ZK (rel A)), supported A (bdMap X 7 y) ∧
      (rel A).iCycles 8 z = projC A 8 y ∧ (rel A).homologyπ 8 z = g := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((rel A).homologyπ 8)).mp inferInstance g
  obtain ⟨y,hy⟩ := proj_surj A 8 ((rel A).iCycles 8 z)
  refine ⟨y,z,(proj_zero _ _ _).mp ?_,hy.symm,rfl⟩
  rw [← proj_bd,hy]
  exact dcycle _ _

lemma proj_bounds (A : Set X) (z : ZK (rel A)) (y : ZChain X 8)
    (he : (rel A).iCycles 8 z = projC A 8 y) :
    (rel A).homologyπ 8 z = 0 ↔ relZero A y := by
  rw [chain_class_zero_iff,he]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := proj_surj A 9 v
    refine ⟨w,(proj_zero A 8 _).mp ?_⟩
    change projC A 8 (y - bdMap X 8 w) = 0
    rw [map_sub,← proj_bd]
    exact sub_eq_zero.mpr hv.symm
  · rintro ⟨w,hw⟩
    have h := (proj_zero A 8 (y - bdMap X 8 w)).mpr hw
    rw [map_sub,← proj_bd] at h
    exact ⟨projC A 9 w,(sub_eq_zero.mp h).symm⟩

open P202Specs.CompactOrientation
abbrev loc8 (x : X) := ({x} : Set X)ᶜ
lemma local_image (x : X) (g : (OC X).homology 8) :
    restrictPoint ℤ (mem_univ x) 8 (absoluteToSupported ℤ X 8 g) =
      homologyMap (pr (loc8 x)) 8 g := by
  let F := ordinaryFunctor ℤ ℤ
  let f := pointMap (mem_univ x)
  have h : projection F (supportedPair X univ) ≫ relativeMap F f =
      pr (loc8 x) := by
    rw [projection_map]
    change F.map (𝟙 _) ≫ _ = _
    rw [F.map_id,Category.id_comp]
    rfl
  exact congrArg (fun k => k g) ((homologyMap_comp _ _ (8 : ℤ)).symm.trans
    (congrArg (fun k => homologyMap k 8) h))
lemma proj_cycle (A : Set X) (z : ZK (OC X)) (c : ZChain X 8)
    (hc : (OC X).iCycles 8 z = liftOrd X 8 c) :
    ∃ u : ZK (rel A), (rel A).iCycles 8 u = projC A 8 c ∧
      (rel A).homologyπ 8 u = homologyMap (pr A) 8 ((OC X).homologyπ 8 z) := by
  refine ⟨cyclesMap (pr A) 8 z,?_,?_⟩
  · have h := congrArg (fun k => k z) (cyclesMap_i (pr A) 8)
    change _ = (pr A).f _ ((OC X).iCycles 8 z) at h
    rw [hc] at h
    exact h
  · exact congrArg (fun k => k z) (homologyπ_naturality (pr A) 8).symm

lemma cap_orientation {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    (A : Manifold 8 G.X) : Nonempty (Orientation ℤ A) := by
  let x := diskMap G center
  have : PathConnectedSpace G.X := cap_connected G
  obtain ⟨e⟩ := (localHomology ℤ 8 G.X A x 8).1 rfl
  obtain ⟨g,hg⟩ := exists_generator ℤ e
  obtain ⟨y,z,hy,hz,hg'⟩ := proj_rep (loc8 x) g
  obtain ⟨t,ht⟩ := FlagComparison.include_lift hy
  let j := inclHole (diskMap G)
  change mapC j 7 t = bdMap G.X 7 y at ht
  have ht' : bdMap (U8 G) 6 t = 0 := by
    apply push_inj j Subtype.val_injective
    rw [← mapC_bd,ht,map_zero]
    exact congrArg (fun k => k y) ((complex ℤ ℤ (TopCat.of G.X)).d_comp_d 8 7 6)
  obtain ⟨w,hw⟩ := hole_fill G t ht'
  let c := y - mapC j 8 w
  have hc : bdMap G.X 7 c = 0 := by
    unfold c
    rw [map_sub,mapC_bd,hw,ht,sub_self]
  have hp : projC (loc8 x) 8 c = projC (loc8 x) 8 y := by
    unfold c
    have h : projC (loc8 x) 8 (mapC j 8 w) = 0 := (proj_zero _ _ _).mpr (FlagComparison.include_supported (loc8 x) w)
    rw [map_sub,h,sub_zero]
  have hd : (OC G.X).d 8 (8-1) (liftOrd G.X 8 c) = 0 := by
    exact (lift_bd 7 c).trans (by rw [hc,map_zero])
  let a := chainCycle (OC G.X) 8 (liftOrd G.X 8 c) hd
  obtain ⟨u,hu,hm⟩ := proj_cycle (loc8 x) a c (chainCycle_i _ _ _ _)
  have eq : u = z := by
    apply (ModuleCat.mono_iff_injective ((rel (loc8 x)).iCycles 8)).mp inferInstance
    exact hu.trans (hp.trans hz.symm)
  apply orient_of_local A (absoluteToSupported ℤ G.X 8 ((OC G.X).homologyπ 8 a)) x
  rw [local_image,← hm,eq,hg']
  exact hg

lemma fundamental_of_gen (z : ZK (OC X)) (c : ZChain X 8)
    (hc : (OC X).iCycles 8 z = liftOrd X 8 c)
    (hg : ∀ x : X, IsGenerator ℤ (homologyMap (pr (loc8 x)) 8 ((OC X).homologyπ 8 z))) :
    fundamental ∅ c := by
  constructor
  · have h := dcycle _ z
    rw [hc] at h
    have h := (lift_bd 7 c).symm.trans h
    have e := (liftOrd X 7).map_eq_zero_iff.mp h
    change supported ∅ (bdMap X 7 c)
    rw [e]
    exact FlagComparison.sup_zero
  · intro x _ y hy
    let B := loc8 x
    obtain ⟨u,hu,hm⟩ := proj_cycle B z c hc
    have gen : IsGenerator ℤ ((rel B).homologyπ 8 u) := hm.symm ▸ hg x
    have hd : (rel B).d 8 (8-1) (projC B 8 y) = 0 := by
      exact (proj_bd B 7 y).trans ((proj_zero B 7 _).mpr hy)
    let v := chainCycle (rel B) 8 (projC B 8 y) hd
    have hv : (rel B).iCycles 8 v = projC B 8 y := chainCycle_i _ _ _ _
    have equiv (m : ℤ) : relZero B (y - m • c) ↔
        m • (rel B).homologyπ 8 u = (rel B).homologyπ 8 v := by
      have hh : (rel B).iCycles 8 (v - m • u) = projC B 8 (y - m • c) := by
        rw [map_sub,map_zsmul,hv,hu,map_sub,map_zsmul]
      rw [← proj_bounds B _ _ hh,map_sub,map_zsmul,sub_eq_zero,eq_comm]
    have gen : Function.Bijective (fun m : ℤ => m • (rel B).homologyπ 8 u) := by
      unfold IsGenerator at gen
      convert gen using 1
      funext m
      exact (int_smul_eq_zsmul ((rel B).homology 8).isModule m _).symm
    obtain ⟨m,h⟩ := gen.2 ((rel B).homologyπ 8 v)
    exact ⟨m,(equiv m).mpr h,fun n hn => gen.1 (((equiv n).mp hn).trans h.symm)⟩

lemma cap_agree (c : ZChain X 8) (z : C4 X ℤ) :
    cap4 z c = capAt ℤ (TopCat.of X) 4 8 4 rfl z c := by
  conv_rhs => rw [← Finsupp.sum_single c,map_finsuppSum]
  unfold cap4
  apply Finsupp.sum_congr
  intro s hs
  simp [capAt_single,front,back]

lemma cap_closed {c : ZChain X 8} (hc : fundamental ∅ c) (z : C4 X ℤ) (hz : closed z) :
    bdMap X 3 (cap4 z c) = 0 := by
  have he : P202Specs.CupProduct.delta ℤ (TopCat.of X) 4 z = 0 := LinearMap.ext hz
  rw [cap_agree]
  refine (cap_boundary ℤ (TopCat.of X) 4 7 3 rfl z c).trans ?_
  have ce : boundary ℤ ℤ (TopCat.of X) 7 c = 0 := cycle8 hc
  rw [ce,he,map_zero,map_zero,LinearMap.zero_apply,sub_zero,smul_zero]

lemma cap_lift (z : C4 X ℤ) (c : ZChain X 8) :
    P202.CapProducts.cap ℤ (TopCat.of X) 4 8 z (liftOrd X 8 c) =
      liftOrd X 4 (cap4 z c) := by
  have h := cap_nonnegative ℤ (TopCat.of X) 4 8 4 rfl z (liftOrd X 8 c)
  change _ = liftOrd X 4 (capAt ℤ (TopCat.of X) 4 8 4 rfl z
    ((liftOrd X 8).symm (liftOrd X 8 c))) at h
  rw [LinearEquiv.symm_apply_apply,← cap_agree] at h
  exact h

lemma cap_homologous (z : C4 X ℤ) (c : ZChain X 8) (y : ZChain X 4)
    (w v : (OC X).cycles 4)
    (hw : (OC X).iCycles 4 w = liftOrd X 4 (cap4 z c))
    (hv : (OC X).iCycles 4 v = liftOrd X 4 y)
    (he : (OC X).homologyπ 4 w = (OC X).homologyπ 4 v) :
    ∃ t, cap4 z c - y = bdMap X 4 t := by
  have e : (OC X).homologyπ 4 (w-v) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨t,ht⟩ := (chain_class_zero_iff (OC X) 4 _).mp e
  obtain ⟨r,hr⟩ := (liftOrd X 5).surjective t
  rw [← hr,map_sub,hw,hv] at ht
  refine ⟨r,(liftOrd X 4).injective ?_⟩
  rw [map_sub]
  exact ht.symm.trans (lift_bd 4 r)

open P202Specs.PoincareDuality P202Specs.CohomologyPairs P202Specs.CupProduct
set_option maxHeartbeats 1400000 in
lemma middle_duality [CompactSpace X] (A : Manifold 8 X) (o : Orientation ℤ A) :
    MiddleDuality X := by
  let D := P202.CompactSupport.dualityData.{0,0} ℤ
  obtain ⟨h,μ,hμ,hcap⟩ :=
    P202.PoincareDuality.compactIdentification ℤ D 8 X A o isCompact_univ
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective ((OC X).homologyπ 8)).mp inferInstance μ
  obtain ⟨c,hc⟩ := (liftOrd X 8).surjective ((OC X).iCycles 8 z)
  have hf : fundamental ∅ c := by
    apply fundamental_of_gen z c hc.symm
    intro x
    rw [hz,← local_image,hμ x (mem_univ x)]
    exact o.property.1 x
  refine ⟨c,hf,cap_closed hf,?_⟩
  intro y hy
  have hdy : (OC X).d 4 (4-1) (liftOrd X 4 y) = 0 :=
    (lift_bd 3 y).trans (by rw [hy,map_zero])
  let v := chainCycle (OC X) 4 (liftOrd X 4 y) hdy
  obtain ⟨b,hb⟩ := (P202.PoincareDuality.duality ℤ D 8 X A o 4).2 ((OC X).homologyπ 4 v)
  let F := LinearEquiv.ofBijective (forgetSupport ℤ X 4) (h 4)
  let C := ordinaryCochains ℤ ℤ (TopCat.of X)
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 4)).mp inferInstance (F b)
  let α := cocycleValue ℤ (TopCat.of X) 4 a
  have hα : closed α := fun t => LinearMap.congr_fun
    (P202.CupProduct.cocycleValue_delta ℤ (TopCat.of X) 4 a) t
  obtain ⟨w,hw,he⟩ := hcap 4 a z hz
  have hclass : (OC X).homologyπ 4 w = (OC X).homologyπ 4 v := by
    change D.D 8 X A o 4 (F.symm (C.homologyπ 4 a)) = (OC X).homologyπ 4 w at he
    rw [ha,F.symm_apply_apply] at he
    exact he.symm.trans hb
  refine ⟨α,hα,cap_homologous α c y w v ?_ (chainCycle_i _ _ _ _) hclass⟩
  change (OC X).iCycles 4 w = P202.CapProducts.cap ℤ (TopCat.of X) 4 8 α
    ((OC X).iCycles 8 z) at hw
  rw [← hc,cap_lift] at hw
  exact hw

theorem capSquare : CapSpec.statement := by
  apply of_middle_duality
  intro E d G
  have : CompactSpace G.X := G.compact.1
  let A : Manifold 8 G.X := G.dim ▸ topological G.X G.compact
  obtain ⟨o⟩ := cap_orientation G A
  exact middle_duality A o

end IndexGeometry.TOP08.CapSquare
