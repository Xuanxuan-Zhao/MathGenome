import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_11
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameDetection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

noncomputable section
namespace JointTopology.Bundles.FrameObstruction.Detection
open P202.Cellular P202Specs.CupProduct P202.CupProduct P202Specs.CohomologyPairs
open Loop Loop.Obstruction FrameNatural Characteristic ProjectiveFormula
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

abbrev ev (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  Compare.evaluate (TopCat.of X) (ModuleCat.of (ZMod 2) (ZMod 2)) n

lemma commute (v : FrameNatural.Co (F X) n) :
    delta (ZMod 2) (TopCat.of X) n (ev X n v) = ev X (n+1) (δ (F X) n v) := by
  apply LinearMap.ext
  intro c
  have he := (((Compare.constants (ModuleCat.of (ZMod 2) (ZMod 2)) n).1
    (TopCat.of X)).2.2.2 v c).symm
  refine he.trans ?_
  suffices eq : LocalSystems.coboundary (LocalSystems.constant (TopCat.of X)
      (ModuleCat.of (ZMod 2) (ZMod 2))) n v = δ (F X) n v by
    exact congrArg (fun b => ev X (n+1) b c) eq
  funext s
  change _ = LocalSystems.coboundary (F X) n v s
  rw [Compare.coboundary_eval, Compare.coboundary_eval]
  rfl

lemma realize (b : Z (F X) n) :
    ∃ v : H (ZMod 2) (TopCat.of X) n, Rep v (fun t => b.val t) := by
  have h : delta (ZMod 2) (TopCat.of X) n (ev X n b.val) = 0 := by
    rw [commute, AddMonoidHom.mem_ker.mp b.property]
    exact map_zero _
  refine ⟨_,cycleOfCochain (ZMod 2) (TopCat.of X) n _ h,rfl,fun s => ?_⟩
  rw [cocycleValue_cycleOfCochain]
  exact ((Compare.constants (ModuleCat.of (ZMod 2) (ZMod 2)) n).1 (TopCat.of X)).2.1 _ s

lemma equal_rep {a b : FrameNatural.Co (F X) (n+1)} {v w : H (ZMod 2) (TopCat.of X) (n+1)}
    (ha : Rep v (fun t => a t)) (hb : Rep w (fun t => b t)) (h : Same (F X) a b) :
    v = w := by
  obtain ⟨A,rfl,hA⟩ := ha
  obtain ⟨B,rfl,hB⟩ := hb
  obtain ⟨c,hc⟩ := h
  apply sub_eq_zero.mp
  rw [← map_sub, homologyπ_eq_zero_iff_positive]
  refine ⟨ev X n c,?_⟩
  rw [commute,hc]
  apply (ev X (n+1)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext t
  have he := ((Compare.constants (ModuleCat.of (ZMod 2) (ZMod 2)) (n+1)).1
    (TopCat.of X)).2.1 ((ev X (n+1)).symm (cocycleValue _ _ _ (A-B))) t
  change ev X (n+1) ((ev X (n+1)).symm _) _ = _ at he
  rw [LinearEquiv.apply_symm_apply,cocycleValue_sub,LinearMap.sub_apply,hA,hB] at he
  rw [cocycleValue_sub]
  exact he


open P202Specs.SingularChains Bundles.Operations

/-- All positive-dimensional mod-two cohomology of a point vanishes.
In odd degree use the cocycle identity on the next simplex. -/
lemma onPoint (n : ℕ) (hn : 0 < n)
    (a : H (ZMod 2) (TopCat.of PUnit.{u+1}) n) : a = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let B := TopCat.of PUnit.{u+1}
    obtain ⟨z,rfl⟩ := classMap_surjective (ZMod 2) B (n+1) a
    let p (k : ℕ) : Simplex B k := (simplexEquiv B _).symm (ContinuousMap.const _ PUnit.unit)
    have eq (k : ℕ) (s : Simplex B k) : s = p k := by
      apply (simplexEquiv B _).injective
      exact ContinuousMap.ext fun _ => Subsingleton.elim _ _
    let r := cocycleValue (ZMod 2) B (n+1) z (Finsupp.single (p (n+1)) 1)
    let b : P202Specs.CupProduct.Cochain (ZMod 2) B n :=
      Finsupp.llift (ZMod 2) (ZMod 2) (ZMod 2) _ (fun _ => r)
    apply (homologyπ_eq_zero_iff_positive (ZMod 2) B n _).mpr
    refine ⟨b,?_⟩
    apply (Finsupp.basisSingleOne : Module.Basis _ (ZMod 2) (Chains (ZMod 2) B (n+1))).ext
    intro s
    rw [eq (n+1) s]
    change b (P202Specs.SingularChains.boundary (ZMod 2) (ZMod 2) B n
      (Finsupp.single (p (n+1)) 1)) = r
    have hb (t) : b (Finsupp.single t 1) = r := by
      simp [b,Finsupp.llift_apply,Finsupp.lift_apply]
    rw [P202.SingularChains.boundary_single]
    simp only [map_sum,map_zsmul,hb,← Finset.sum_smul,Fin.sum_neg_one_pow]
    split
    · rename_i h
      have even : Even (n+2) := h
      have next := LinearMap.congr_fun (cocycleValue_delta (ZMod 2) B (n+1) z)
        (Finsupp.single (p (n+2)) 1)
      change cocycleValue (ZMod 2) B (n+1) z
        (P202Specs.SingularChains.boundary (ZMod 2) (ZMod 2) B (n+1)
          (Finsupp.single (p (n+2)) 1)) = 0 at next
      have hc (t) : cocycleValue (ZMod 2) B (n+1) z (Finsupp.single t 1) = r := by
        rw [eq (n+1) t]
      rw [P202.SingularChains.boundary_single] at next
      simp only [map_sum,map_zsmul,hc,← Finset.sum_smul,Fin.sum_neg_one_pow,
        Nat.even_add_one,not_true,even,ite_false,one_zsmul] at next
      rw [next,smul_zero]
    · exact one_zsmul r

abbrev constantBundle (X : Type u) [TopologicalSpace X] (j : ℕ) :=
  (VBundle.trivial ℝ PUnit.{u+1} j).pullback (ContinuousMap.const X PUnit.unit)

def comparisonIso (X : Type u) [TopologicalSpace X] (j : ℕ) :
    (constantBundle X j).Iso (VBundle.trivial ℝ X j) where
  equiv := fun _ => LinearEquiv.refl ℝ (Fin j → ℝ)
  continuous := by
    let f := ContinuousMap.const X (PUnit.unit : PUnit.{u+1})
    let W := VBundle.trivial ℝ PUnit.{u+1} j
    let h := Bundle.Trivial.homeomorphProd X (Fin j → ℝ)
    exact h.symm.continuous.comp ((base_cont W f).prodMk
      (((Bundle.Trivial.homeomorphProd _ _).continuous.comp (lift_cont W f)).snd))
  continuous_inv := by
    let f := ContinuousMap.const X (PUnit.unit : PUnit.{u+1})
    let h := Bundle.Trivial.homeomorphProd X (Fin j → ℝ)
    exact into (VBundle.trivial ℝ PUnit.{u+1} j) f h.continuous.fst
      ((Bundle.Trivial.homeomorphProd PUnit.{u+1} (Fin j → ℝ)).symm.continuous.comp
        (continuous_const.prodMk h.continuous.snd))

lemma sw_iso {V W : VBundle ℝ X} (e : V.Iso W) (hr : V.rank = W.rank)
    (μ : NaturalCohomologyRing.{0,u} (ZMod 2)) (n : ℕ) : sw μ V n = sw μ W n :=
  ProjectiveIso.classes_eq e hr μ one_pos real_scalarSign
    (Characteristic.real μ V) (Characteristic.real μ W) n

open scoped DirectSum
lemma trivialTotal (X : Type u) [TopologicalSpace X] (j : ℕ)
    (μ : NaturalCohomologyRing.{0,u} (ZMod 2)) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    total μ (d := 1) (fun z => z 0) (VBundle.trivial ℝ X j) = 1 := by
  let _ := (μ.ring (TopCat.of X)).gradedRing
  let W := VBundle.trivial ℝ PUnit.{u+1} j
  let f := ContinuousMap.const X (PUnit.unit : PUnit.{u+1})
  have law := Characteristic.real μ (VBundle.trivial ℝ X j)
  unfold total
  rw [Finset.sum_eq_zero,add_zero]
  intro i _
  unfold liftCoeff
  rw [← law.2.2.1 i]
  have nat := (Characteristic.real μ W).2.2.2.2.2 f ((VBundle.trivial ℝ X j).rank-i.val)
  have hz := onPoint _ (show 0 < 1*((VBundle.trivial ℝ X j).rank-i.val) by omega)
    (sw μ W ((VBundle.trivial ℝ X j).rank-i.val))
  have he := sw_iso (comparisonIso X j) rfl μ ((VBundle.trivial ℝ X j).rank-i.val)
  unfold sw at hz he
  rw [← he,nat,hz,map_zero,map_zero]

lemma sw_stable (W : VBundle ℝ X) (j : ℕ)
    (μ : NaturalCohomologyRing.{0,u} (ZMod 2)) (k : ℕ) :
    sw μ (W.sum (VBundle.trivial ℝ X j)) k = sw μ W k := by
  let _ := (μ.ring (TopCat.of X)).gradedRing
  have h := whitneyReal μ W (VBundle.trivial ℝ X j)
  unfold Whitney at h
  rw [trivialTotal, mul_one] at h
  unfold sw
  rw [← total_component _ _ _ one_pos, ← total_component _ _ _ one_pos,h]

/-- Handle the degree cast in the projective formula before applying naturality. -/
def component (μ : NaturalCohomologyRing.{0,u} (ZMod 2)) (V : VBundle ℝ X) (k : ℕ) :
    H (ZMod 2) (TopCat.of X) k := Nat.one_mul k ▸ sw μ V k

lemma sw_pull (V : VBundle ℝ X) (f : C(Y,X)) (k : ℕ)
    (μ : NaturalCohomologyRing.{0,u} (ZMod 2)) :
    component μ (V.pullback f) k = hPullback (ZMod 2) (TopCat.ofHom f) k (component μ V k) := by
  have h : sw μ (V.pullback f) k =
      hPullback (ZMod 2) (TopCat.ofHom f) (1*k) (sw μ V k) :=
    (Characteristic.real μ V).2.2.2.2.2 f k
  unfold component
  rw [h]
  generalize sw μ V k = c
  exact (show ∀ (r : ℕ) (e : r = k) (x : H (ZMod 2) (TopCat.of X) r),
    (e ▸ hPullback (ZMod 2) (TopCat.ofHom f) r x) =
      hPullback (ZMod 2) (TopCat.ofHom f) k (e ▸ x) from by
        rintro _ rfl x
        rfl) (1*k) (Nat.one_mul k) c

def Reduction : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (j n : ℕ), V.rank = j + (n+2) →
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y) (f : C(Y,X))
      (W : VBundle ℝ Y), W.rank = n+2 ∧
      let U := W.sum (VBundle.trivial ℝ Y j)
      U.rank = V.rank ∧ Nonempty (U.Iso (V.pullback f)) ∧
      Function.Injective (hPullback (ZMod 2) (TopCat.ofHom f) (n+2))

theorem detect_of_reduction (p : Reduction.{u}) : detectExpected.{u} := by
  intro X _ _ V j n hr b μ
  obtain ⟨Y,t,c,f,W,hw,hU,iso,inj⟩ := p V j n hr
  refine ⟨Y,t,c,f,W,hw,hU,iso,?_⟩
  intro a h ha
  obtain ⟨v,hv⟩ := realize b
  have eq : component μ W (n+2) = hPullback (ZMod 2) (TopCat.ofHom f) (n+2) v :=
    equal_rep ha (rep_pullback (TopCat.ofHom f) hv) h
  have he := (sw_stable W j μ (n+2)).symm.trans (sw_iso iso.some hU μ (n+2))
  have comp : component μ W (n+2) = component μ (V.pullback f) (n+2) := by
    unfold component
    rw [he]
  have cp := inj ((eq.symm.trans comp).trans (sw_pull V f _ μ))
  change Rep (component μ V (n+2)) (fun t => b.val t)
  rw [← cp]
  exact hv

open Top03Specs.LocalSingular
open JointTopology.Homotopy
open P202Specs.Topology

lemma absolute_zero [CWStructure X] (z : Z (F X) (n+2))
    (h : ∀ t : Simplex (TopCat.of X) (n+2),
        (∀ y, simplexEquiv (TopCat.of X) (n+2) t y ∈ skeletonLT X (n+3)) → z.val t = 0) :
    Same (F X) z.val 0 := by
  cases n with
  | zero =>
    have hz : Represents (0 : Difference.Cells (F X) 2) (QuotientAddGroup.mk z) := by
      refine ⟨z,rfl,fun a ha => h a (fun t =>
        P202.Topology.HomotopyExtension.skeletonLT_mono (show 2 ≤ 3 by decide) (ha t)),?_⟩
      intro c s _
      unfold evaluate
      rw [h]
      · rfl
      intro y
      rw [Equiv.apply_symm_apply]
      exact (diskToSkeleton X CWStructure.boundary_lands 2 c
        (simplexEquiv _ _ s y)).property
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff z).mp
      ((Components.all_cases DiskGenerator.geometry (F X)).2 _ hz)
    exact ⟨a,by rw [sub_zero]; exact ha⟩
  | succ r =>
    obtain ⟨P,_,q,hq,hb,hi,_⟩ := HCubeSphere.oriented (r+1)
    obtain ⟨frame⟩ := HDiffDisk.frames (r+2)
    let Q : HObChange.Spec.Orientation (r+2) := ⟨frame,q,P OnePoint.infty,hq,hb,hi⟩
    refine detect_all (coneComparisonForFrames r) Q z ?_ ?_
    · exact fun t ht => h t (fun y =>
        P202.Topology.HomotopyExtension.skeletonLT_mono (Nat.le_succ _) (ht y))
    intro c
    unfold FrameNatural.read
    apply Finset.sum_eq_zero
    intro s _
    dsimp only
    rw [h]
    · exact smul_zero _
    intro y
    rw [Equiv.apply_symm_apply]
    exact (diskToSkeleton X CWStructure.boundary_lands _ c _).property

lemma cycle_for (v : H (ZMod 2) (TopCat.of X) n) :
    ∃ b : Z (F X) n, Rep v (fun t => b.val t) := by
  obtain ⟨z,rfl⟩ := classMap_surjective (ZMod 2) (TopCat.of X) n v
  let b : FrameNatural.Co (F X) n := (ev X n).symm (cocycleValue _ _ _ z)
  have hb : δ (F X) n b = 0 := by
    apply (ev X (n+1)).injective
    rw [← commute, map_zero]
    unfold b
    rw [LinearEquiv.apply_symm_apply]
    exact cocycleValue_delta _ _ _ _
  refine ⟨⟨b,hb⟩,z,rfl,fun t => ?_⟩
  have e := ((Compare.constants (ModuleCat.of (ZMod 2) (ZMod 2)) n).1 (TopCat.of X)).2.1 b t
  change ev X n ((ev X n).symm _) _ = _ at e
  rw [LinearEquiv.apply_symm_apply] at e
  exact e

lemma exact_rep {a : FrameNatural.Co (F X) (n+1)} (ha : Rep (0 : H (ZMod 2) (TopCat.of X) (n+1))
    (fun t => a t)) : ∃ v : FrameNatural.Co (F X) n, δ (F X) n v = a := by
  obtain ⟨z,hz,he⟩ := ha
  obtain ⟨d,hd⟩ := (homologyπ_eq_zero_iff_positive (ZMod 2) (TopCat.of X) n _).mp hz
  refine ⟨(ev X n).symm d,?_⟩
  apply (ev X (n+1)).injective
  rw [← commute,LinearEquiv.apply_symm_apply,hd]
  apply (Finsupp.basisSingleOne :
    Module.Basis _ (ZMod 2) (Chains (ZMod 2) (TopCat.of X) (n+1))).ext
  intro t
  exact (he t).trans (((Compare.constants (ModuleCat.of (ZMod 2) (ZMod 2)) (n+1)).1
    (TopCat.of X)).2.1 a t).symm

/-- The concrete cochains extend from the skeleton by assigning zero
to simplices not contained in it. -/
abbrev incl (S : Set X) : C(↥S,X) := ⟨Subtype.val,continuous_subtype_val⟩

lemma extend (S : Set X) (a : FrameNatural.Co (F ↥S) n) :
    ∃ b : FrameNatural.Co (F X) n, ∀ t : Simplex (TopCat.of ↥S) (n+1),
      δ (F X) n b (postcompose (TopCat.ofHom (incl S)) t) = δ (F ↥S) n a t := by
  classical
  let f := TopCat.ofHom (incl S)
  let e : Simplex (TopCat.of ↥S) n → Simplex (TopCat.of X) n := postcompose f
  have hi : Function.Injective e := by
    intro s t h
    apply (simplexEquiv _ _).injective
    ext x : 1
    apply Subtype.ext
    exact congrArg (fun v => simplexEquiv (TopCat.of X) n v x) h
  let b : FrameNatural.Co (F X) n := Function.extend e (fun s => (a s : ZMod 2)) (fun _ => 0)
  let l : F ↥S ⟶ LocalSystems.pullback f (F X) := 𝟙 _
  have eq : LocalSystems.pull f (K := F X) l n b = a := by
    funext s
    exact hi.extend_apply (fun t => (a t : ZMod 2)) (fun _ => 0) s
  have hd := ((Compare.maps (K := F X) (L := F ↥S) f n).2 l).1.2 b
  have ee := hd.symm.trans (congrArg (LocalSystems.coboundary (F ↥S) n) eq)
  exact ⟨b,fun s => congrFun ee s⟩

lemma restricted_zero [CWStructure X] (b : Z (F X) (n+2))
    (a : FrameNatural.Co (F ↥(skeletonLT X (n+3))) (n+1))
    (h : ∀ s, δ (F ↥(skeletonLT X (n+3))) (n+1) a s =
      b.val (postcompose (TopCat.ofHom (incl (skeletonLT X (n+3)))) s)) :
    Same (F X) b.val 0 := by
  let S := skeletonLT X (n+3)
  obtain ⟨p,hp⟩ := extend S a
  have hz : δ (F X) (n+2) (b.val - δ (F X) (n+1) p) = 0 := by
    rw [map_sub, AddMonoidHom.mem_ker.mp b.property]
    exact sub_eq_zero.mpr ((Compare.absolute (F X) (n+1)).1.2.2.2 p).symm
  let z : Z (F X) (n+2) := ⟨_,hz⟩
  have van : ∀ t : Simplex (TopCat.of X) (n+2),
      (∀ y, simplexEquiv (TopCat.of X) (n+2) t y ∈ S) → z.val t = 0 := by
    intro t ht
    let v := (simplexEquiv (TopCat.of ↥S) (n+2)).symm
      ⟨fun y => ⟨simplexEquiv _ _ t y,ht y⟩, (simplexEquiv _ _ t).continuous.subtype_mk _⟩
    have he : postcompose (TopCat.ofHom (incl S)) v = t := by
      apply (simplexEquiv _ _).injective
      ext y : 1
      change ((simplexEquiv (TopCat.of ↥S) _ v y).val) = _
      unfold v
      rw [Equiv.apply_symm_apply]
      rfl
    change b.val t - δ (F X) (n+1) p t = 0
    exact sub_eq_zero.mpr (by rw [← he,hp,h])
  obtain ⟨q,hq⟩ := absolute_zero z van
  refine ⟨q+p,?_⟩
  rw [map_add,hq,sub_zero,sub_zero]
  exact sub_add_cancel _ _

theorem skeleton_injective (X : Type u) [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    Function.Injective (hPullback (ZMod 2) (TopCat.ofHom (incl (skeletonLT X (n+3)))) (n+2)) := by
  let S := skeletonLT X (n+3)
  let f := TopCat.ofHom (incl S)
  intro x y hxy
  obtain ⟨b,hb⟩ := cycle_for (x-y)
  have hy : hPullback (ZMod 2) f (n+2) (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have hr := rep_pullback f hb
  rw [hy] at hr
  obtain ⟨a,ha⟩ := exact_rep (a := fun t => b.val (postcompose f t)) hr
  have h := restricted_zero b a (congrFun ha)
  have h0 : Rep (0 : H (ZMod 2) (TopCat.of X) (n+2)) (fun _ => 0) := by
    refine ⟨0,map_zero _,fun t => ?_⟩
    change cocycleValueLinear (ZMod 2) _ _ 0 _ = _
    rw [map_zero]; rfl
  exact sub_eq_zero.mp (equal_rep (b := 0) hb h0 h)

end JointTopology.Bundles.FrameObstruction.Detection
end

noncomputable section
open Module Bundle Set Filter Topology
open scoped Bundle
namespace JointTopology.Bundles.FrameObstruction.Detection
open JointTopology.FlagSplitting Frames FlagTower
open private mapSpace LocalBasis localBasis core residual emb emb_inj emb_cont from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_11
open private orthFacts from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFlagTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {V : VBundle ℝ X} (m : V.Metric) {j d : ℕ} {f : C(Y,X)}
  (v : ∀ y, Fin j → V.E (f y))
  (hv : ∀ i, Continuous fun y => (⟨f y,v y i⟩ : V.Total))
  (ho : ∀ y i k, m.inner _ (v y i) (v y k) = if i=k then 1 else 0)

def combine (y : Y) : Std ℝ j →ₗ[ℝ] V.E (f y) where
  toFun a := ∑ i, a i • v y i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum, mul_smul]

def coeff (y : Y) : V.E (f y) →ₗ[ℝ] Std ℝ j where
  toFun w i := m.inner _ (v y i) w
  map_add' _ _ := funext fun _ => m.add _ _ _ _
  map_smul' _ _ := funext fun _ => m.smul _ _ _ _

include ho in
lemma coeff_comb (y : Y) (w : Std ℝ j) : coeff m v y (combine v y w) = w := by
  change coeff m v y (∑ i, w i • v y i) = w
  rw [map_sum]
  ext i
  simp [Finset.sum_apply,coeff,ho]

include ho hv in
lemma reg_comb : Regular (V:=V) f (fun y => LinearMap.range (combine v y)) := by
  intro e he
  let C (z : Patch f e) := coordinates V e (f z.val) z.property
  let A (z : Patch f e) := (C z).toLinearMap.comp (combine v z.val)
  have hi (z : Patch f e) : Function.Injective (A z) :=
    (C z).injective.comp (Function.LeftInverse.injective (coeff_comb m v ho z.val))
  have ca (a : Patch f e → Std ℝ j) (h : Continuous a) : Continuous fun z => A z (a z) := by
    have t (i : Fin j) : Continuous fun z : Patch f e => C z (v z.val i) :=
      to_std V e (x:=fun z : Patch f e => f z.val) (fun z => z.property) (v:=fun z => v z.val i) ((hv i).comp continuous_subtype_val)
    have k := continuous_finsetSum Finset.univ (fun i _ => ((continuous_apply i).comp h).smul (t i))
    simp only [A,LinearMap.comp_apply,combine,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
      LinearEquiv.coe_coe]
    exact k
  have k := mapSpace (fun _ : Patch f e => (⊤ : Submodule ℝ (Std ℝ j))) continuous_const A hi ca
  simpa only [Submodule.map_top,A,LinearMap.range_comp,C] using k

abbrev remaining (y : Y) := perp m (f y) (combine v y).range

include ho in
lemma remaining_dim (hr : V.rank = j+d) (y : Y) :
    finrank ℝ (remaining m v y) = d := by
  have h := (orthFacts m _ (combine v y).range).2.1
  rw [LinearMap.finrank_range_of_inj (Function.LeftInverse.injective (coeff_comb m v ho y)),
    hr] at h
  have ht : finrank ℝ (Std ℝ j) = j := by simp [Std]
  rw [ht] at h
  exact Nat.add_left_cancel h

include hv ho in
lemma residual_bases (hr : V.rank = j+d) (y : Y) : Nonempty (LocalBasis (remaining m v) d y) := by
  have H := fromRegular m f.continuous (reg_comb m v hv ho)
  have K := goodDiff m H (goodTop m f) (fun _ => le_top)
  simp only [top_inf_eq] at K
  have hd := remaining_dim m v ho hr
  exact localBasis _ f.continuous (toRegular m f.continuous K
    (fun a b => (hd a).trans (hd b).symm)) hd y

lemma pair {U W : VBundle ℝ Y} {q : Z → Y} {a : ∀ z, U.E (q z)} {b : ∀ z, W.E (q z)}
    (ca : Continuous fun z => (⟨q z,a z⟩ : U.Total))
    (cb : Continuous fun z => (⟨q z,b z⟩ : W.Total)) :
    Continuous fun z => (⟨q z,(a z,b z)⟩ : (U.sum W).Total) :=
  continuous_induced_rng.mpr (ca.prodMk cb)

lemma unpair {U W : VBundle ℝ Y} :
    Continuous (fun z : (U.sum W).Total => (⟨z.1,z.2.1⟩ : U.Total)) ∧
    Continuous (fun z : (U.sum W).Total => (⟨z.1,z.2.2⟩ : W.Total)) := by
  have k : Continuous (fun z : (U.sum W).Total =>
    ((⟨z.1,z.2.1⟩ : U.Total),(⟨z.1,z.2.2⟩ : W.Total))) := continuous_induced_dom
  exact ⟨k.fst,k.snd⟩

lemma into_coords {q : Z → X} (cq : Continuous q) (a : ∀ z, V.E (q z))
    (h : ∀ e : Chart V, ∀ [MemTrivializationAtlas e],
       Continuous fun z : Patch q e => coordinates V e _ z.property (a z.val)) :
    Continuous fun z => (⟨q z, a z⟩ : V.Total) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let e := trivializationAt V.F V.E (q z)
  have o := e.open_baseSet.preimage cq
  have hz : q z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,hz⟩)
    (g := fun z => (⟨q z,a z⟩ : V.Total))).mp
  have k := from_std V e (x := fun t : Patch q e => q t.val)
    (cq.comp continuous_subtype_val) (fun t => t.property) (h e)
  simp only [LinearEquiv.symm_apply_apply] at k
  exact k.continuousAt

include hv in
lemma add_comb {q : Z → Y} (cq : Continuous q) (a : ∀ z, V.E (f (q z)))
    (ca : Continuous fun z => (⟨f (q z), a z⟩ : V.Total)) (w : Z → Std ℝ j)
    (cw : Continuous w) (s : ℝ) :
    Continuous fun z => (⟨f (q z), a z + s • combine v (q z) (w z)⟩ : V.Total) := by
  apply into_coords (V:=V) (f.continuous.comp cq)
  intro e he
  let U := Patch (f ∘ q) e
  let C (z : U) := coordinates V e (f (q z.val)) z.property
  have cu := to_std V e (x:=fun z : U => f (q z.val)) (fun z => z.property)
    (v:=fun z => a z.val) (ca.comp continuous_subtype_val)
  have cv (i : Fin j) : Continuous fun z : U => C z (v (q z.val) i) :=
    to_std V e (x:=fun z : U => f (q z.val)) (fun z => z.property)
      (v:=fun z => v (q z.val) i) (((hv i).comp cq).comp continuous_subtype_val)
  have k := continuous_finsetSum Finset.univ (fun i _ =>
    (((continuous_apply i).comp cw).comp continuous_subtype_val).smul (cv i))
  simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,map_sum]
  exact cu.add ((continuous_const (y:=s)).smul k)

include hv in
lemma coeff_cont {q : Z → Y} (cq : Continuous q) (a : ∀ z, V.E (f (q z)))
    (ca : Continuous fun z => (⟨f (q z), a z⟩ : V.Total)) :
    Continuous fun z => coeff m v (q z) (a z) := by
  refine continuous_pi fun i => ?_
  exact m.continuous.comp (pair (U:=V) (W:=V) (q:=fun z => f (q z)) (a:=fun z => v (q z) i)
    (b:=a) ((hv i).comp cq) ca)

lemma coeff_zero (y : Y) {u : V.E (f y)} (h : u ∈ remaining m v y) :
    coeff m v y u = 0 := by
  ext i
  apply h
  refine ⟨Pi.single i 1, ?_⟩
  simp [combine,Pi.single_apply]

include ho in
lemma tail_mem (y : Y) (w : V.E (f y)) :
    w - combine v y (coeff m v y w) ∈ remaining m v y := by
  obtain ⟨⟨a,ha⟩,hb⟩ := parts m (combine v y).range w
  have hz := coeff_zero m v y hb
  rw [map_sub,←ha,coeff_comb m v ho,sub_eq_zero] at hz
  rw [hz,ha]
  exact hb

variable (b : ∀ y, LocalBasis (remaining m v) d y)

def splitEquiv (ho : ∀ y i k, m.inner _ (v y i) (v y k) = if i=k then 1 else 0) (y : Y) :
    ((residual b).sum (VBundle.trivial ℝ Y j)).E y ≃ₗ[ℝ] (V.pullback f).E y where
  toFun a := emb b y a.1 + combine v y a.2
  map_add' a c := by
    change emb b y (a.1+c.1) + combine v y (a.2+c.2) = _
    rw [map_add,map_add,add_add_add_comm]
  map_smul' r a := by
    change emb b y (r • a.1) + combine v y (r • a.2) = _
    rw [map_smul,map_smul,← smul_add]
    rfl
  invFun w := (((LocalBasis.b (b y)) y).symm ⟨_,tail_mem m v ho y w⟩,coeff m v y w)
  left_inv a := by
    have hz := coeff_zero m v y (((LocalBasis.b (b y)) y a.1).property)
    have h : coeff m v y (emb b y a.1 + combine v y a.2) = a.2 := by
      rw [map_add,coeff_comb m v ho]
      change coeff m v y (((LocalBasis.b (b y)) y a.1).val) + _ = _
      rw [hz,zero_add]
    refine Prod.ext ?_ h
    apply ((LocalBasis.b (b y)) y).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change emb b y a.1 + combine v y a.2 - combine v y _ = _
    rw [h,add_sub_cancel_right]
    rfl
  right_inv w := by
    change (((LocalBasis.b (b y)) y) (((LocalBasis.b (b y)) y).symm _)).val + _ = _
    rw [LinearEquiv.apply_symm_apply]
    exact sub_add_cancel _ _

lemma lift_residual {q : Z → Y} (cq : Continuous q) (a : ∀ z, remaining m v (q z))
    (ca : Continuous fun z => (⟨f (q z),(a z).val⟩ : V.Total)) :
    Continuous fun z => (⟨q z,((LocalBasis.b (b (q z))) (q z)).symm (a z)⟩ : (residual b).Total) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := q z
  let e := (core b).localTriv i
  let U := q ⁻¹' (LocalBasis.U (b i))
  have o := (LocalBasis.op (b i)).preimage cq
  have hz : z ∈ U := (LocalBasis.mem (b i))
  let G (t : Z) : (residual b).Total := ⟨q t,((LocalBasis.b (b (q t))) (q t)).symm (a t)⟩
  apply (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,hz⟩) (g:=G)).mp
  let p : U → Y := fun t => q t.val
  have cp : Continuous p := cq.comp continuous_subtype_val
  have hp : ∀ t : U, p t ∈ (LocalBasis.U (b i)) := fun t => t.property
  have ck := ((LocalBasis.cont (b i)) p cp hp (fun t => ((LocalBasis.b (b i)) (p t)).symm (a t.val))).mpr
    (by simp only [LinearEquiv.apply_symm_apply]; exact ca.comp continuous_subtype_val)
  have c : Continuous fun t : U => e (G t.val) := by
    have h (t : U) : e (G t.val) = (p t, ((LocalBasis.b (b i)) (p t)).symm (a t.val)) := by
      change (p t, ((LocalBasis.b (b i)) (p t)).symm (((LocalBasis.b (b (p t))) (p t))
        (((LocalBasis.b (b (p t))) (p t)).symm (a t.val)))) = _
      rw [LinearEquiv.apply_symm_apply]
    simp_rw [h]
    exact cp.prodMk ck
  have ht (t : U) : G t.val ∈ e.source := e.mem_source.mpr (hp t)
  have ha := e.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous c (fun t => e.map_source (ht t))
  exact (ha.congr (g := fun t : U => G t.val) (fun t => e.left_inv (ht t))).continuousAt

lemma emb_global {q : Z → Y} (cq : Continuous q) (a : ∀ z, (residual b).E (q z))
    (ca : Continuous fun z => (⟨q z,a z⟩ : (residual b).Total)) :
    Continuous fun z => (⟨f (q z),emb b (q z) (a z)⟩ : V.Total) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := q z
  let U := q ⁻¹' (LocalBasis.U (b i))
  have o := (LocalBasis.op (b i)).preimage cq
  have hz : z ∈ U := (LocalBasis.mem (b i))
  apply (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,hz⟩)
    (g := fun t => (⟨f (q t), emb b (q t) (a t)⟩ : V.Total))).mp
  exact (emb_cont b i (fun t : U => q t.val) (cq.comp continuous_subtype_val)
    (fun t => t.property) (fun t => a t.val) (ca.comp continuous_subtype_val)).continuousAt

include hv ho in
lemma split_iso :
    Nonempty (((residual b).sum (VBundle.trivial ℝ Y j)).Iso (V.pullback f)) := by
  let L := VBundle.trivial ℝ Y j
  let U := (residual b).sum L
  let T := Bundle.Trivial.homeomorphProd Y (Std ℝ j)
  refine ⟨⟨splitEquiv m v b ho,?_,?_⟩⟩
  · have h := unpair (U:=residual b) (W:=L)
    have cq : Continuous U.proj := (T.continuous.comp h.2).fst
    apply Operations.into V f cq
    have ca := emb_global m v b cq (fun t => t.2.1) h.1
    have c := add_comb v hv cq _ ca (fun t => t.2.2) (T.continuous.comp h.2).snd 1
    simp only [one_smul] at c
    exact c
  · let q := (V.pullback f).proj
    have cq := Operations.base_cont V f
    let w (z : (V.pullback f).Total) : V.E (f (q z)) := z.2
    have ca := Operations.lift_cont V f
    have cc := coeff_cont m v hv cq w ca
    have h := add_comb v hv cq w ca (fun z => coeff m v (q z) (w z)) cc (-1)
    simp only [neg_one_smul,← sub_eq_add_neg] at h
    have r := lift_residual m v b cq (fun z => ⟨_,tail_mem m v ho (q z) (w z)⟩) h
    exact pair (U:=residual b) (W:=L) (q:=q) (a:=fun z =>
      ((LocalBasis.b (b (q z))) (q z)).symm ⟨_,tail_mem m v ho (q z) (w z)⟩)
      (b:=fun z => coeff m v (q z) (w z)) r (T.symm.continuous.comp (cq.prodMk cc))

open P202.Cellular

lemma lower [CWStructure X] (V : VBundle ℝ X) (m : V.Metric) (j n : ℕ)
    (hr : V.rank = j+(n+2)) :
    ∃ v : ∀ y : skeletonLT X (n+3), Fin j → V.E y.val,
      (∀ i, Continuous fun y => (⟨y.val,v y i⟩ : V.Total)) ∧
      ∀ y i k, m.inner _ (v y i) (v y k) = if i=k then 1 else 0 := by
  cases j with
  | zero => exact ⟨fun _ => Fin.elim0,fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ j =>
    obtain ⟨s⟩ := FrameNatural.lowerFrames V m (j:=j) (n:=n)
      Stages.FirstGroup.stiefel (by omega)
    exact ⟨fun y => (s.val y).val, fun i => (continuous_apply i).comp s.cont.snd,
      fun y => (s.val y).property⟩


include hv ho in
lemma split_exists (hr : V.rank = j + d) :
    ∃ W : VBundle ℝ Y, W.rank = d ∧
      let U := W.sum (VBundle.trivial ℝ Y j)
      U.rank = V.rank ∧ Nonempty (U.Iso (V.pullback f)) := by
  let b := fun y : Y => (residual_bases m v hv ho hr y).some
  refine ⟨residual b,?_,?_,split_iso m v hv ho b⟩
  · change finrank ℝ (Std ℝ d) = d
    simp [Std]
  · change finrank ℝ (Std ℝ d × Std ℝ j) = V.rank
    rw [Module.finrank_prod,hr]
    simp [Std,Nat.add_comm]

theorem geometric : Reduction.{u} := by
  intro X t c V j n hr
  let S := skeletonLT X (n+3)
  let f := incl S
  have hc : CWStructure ↥S := P202.Topology.skeletalCWStructure (X:=X) (n+3)
  obtain ⟨⟨m⟩,_⟩ := EulerOb.skeleton V (by omega)
  obtain ⟨v,hv,ho⟩ := lower V m j n hr
  obtain ⟨W,hw,hu,hiso⟩ := split_exists (V:=V) (f:=f) m v hv ho hr
  exact ⟨↥S,inferInstance,hc,f,W,hw,hu,hiso,skeleton_injective X n⟩

theorem detect : detectExpected.{u} := detect_of_reduction geometric

end JointTopology.Bundles.FrameObstruction.Detection
end
