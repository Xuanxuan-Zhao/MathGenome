import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEulerComplexDual
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEulerComplexTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEulerComplexCross
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_1
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEuler
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4

/-!
# Top characteristic classes and Euler classes

The two comparisons in TOP06, Theorem 2.15 (paper.tex 11373–11396).
A CW approximation, a full flag projection and a second CW approximation
give a splitting into metrizable lines with injective pullback. The
constant coefficient of the projective relation is the ordered product
of their first classes.

For the Euler calculation, first take the twisted product and then apply
the coefficient maps to singular cocycles. Modulo two both generators
give the same value. Over the integers the ordered cross product of
positive complex frames is positive for the realification of the sum.
In rank zero both classes are represented by the unit.
-/

set_option linter.style.haveILetI false

noncomputable section
open CategoryTheory P202Specs.CupProduct
open scoped DirectSum
namespace JointTopology.Characteristic.TopEuler
open ProjectiveFormula EulerSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
universe w
variable {X : Type w} [TopologicalSpace X] {K R : Type} [RCLike K] [CommRing R]
  {d : ℕ} (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K)
  (V : VBundle K X)

theorem realRank (W : VBundle ℂ X) : W.underlyingReal.rank = 2 * W.rank := by
  change Module.finrank ℝ W.F = 2 * Module.finrank ℂ W.F
  rw [← Module.finrank_mul_finrank ℝ ℂ W.F, Complex.finrank_real_complex]

theorem zeroClass (U : VBundle ℝ X) (hu : U.rank = 0) (hv : V.rank = 0) :
    ZeroTop U hu (by simp [hv]) (classes μ std V V.rank) := by
  refine ⟨(JointTopology.Euler.zero U hu R).1, ?_⟩
  letI := (μ.ring (TopCat.of X)).gradedRing
  obtain ⟨a,ha,ea⟩ := (μ.ring (TopCat.of X)).unit_represents
  refine ⟨a,?_,?_⟩
  · have cancel {m : ℕ} (h : m = 0) (z : H R (TopCat.of X) 0) :
        (h ▸ (h.symm ▸ z : H R (TopCat.of X) m) : H R (TopCat.of X) 0) = z := by
      subst m
      rfl
    unfold classes
    rw [dite_eq_left hv,cancel]
    exact ea.symm
  · intro s
    rw [ha,oneCochain,P202.SingularChains.augmentationLinear_single]

theorem constantRelation {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (h : 0 < n) :
    Polynomial.constantCoeff (relation n a) = a ⟨0,h⟩ := by
  change (relation n a).coeff 0 = _
  rw [relation,Polynomial.coeff_add,Polynomial.coeff_X_pow,ite_eq_right (by omega),
    zero_add,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem (⟨0,h⟩ : Fin n) (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [show 0 ≠ j.val from fun e => hj (Fin.ext e.symm)]

theorem splitTop (h : 0 < V.rank) (L : Fin V.rank → VBundle K X) (hs : SplitFormula V L μ std) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    DirectSum.of (H R (TopCat.of X)) (d*V.rank) (classes μ std V V.rank) =
      ((List.finRange V.rank).map fun j =>
        DirectSum.of (H R (TopCat.of X)) (d*1) (classes μ std (L j) 1)).prod := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  rw [show classes μ std V V.rank = coeff μ std V ⟨0,h⟩ from
    atExponent μ std V ⟨0,h⟩]
  have e := congrArg Polynomial.constantCoeff hs
  rw [constantRelation _ h,map_list_prod,List.map_map] at e
  simpa [Function.comp_def,liftCoeff,Polynomial.constantCoeff] using e

variable {Y : Type w} [TopologicalSpace Y]

/-- Detection for an arbitrary ordinary class. Only the ordered product on
the splitting space needs to be computed, with no commutation of factors. -/
theorem detectProduct (f : C(Y,X)) (hi : FlagSplitting.Injects R f)
    (hr : 0 < V.rank) (L : Fin V.rank → VBundle K Y)
    (hs : SplitFormula (V.pullback f) L μ std)
    (hp : classes μ std (V.pullback f) (V.pullback f).rank =
      hPullback R (TopCat.ofHom f) _ (classes μ std V V.rank))
    (e : H R (TopCat.of X) (d*V.rank))
    (he : letI := (μ.ring (TopCat.of Y)).gradedRing
          DirectSum.of (H R (TopCat.of Y)) (d*V.rank)
            (hPullback R (TopCat.ofHom f) _ e) =
          ((List.finRange V.rank).map fun j =>
            DirectSum.of (H R (TopCat.of Y)) (d*1) (classes μ std (L j) 1)).prod) :
    e = classes μ std V V.rank := by
  apply hi (d*V.rank)
  rw [← hp]
  apply DirectSum.of_injective (β := H R (TopCat.of Y)) (d*V.rank)
  exact he.trans (splitTop μ std (V.pullback f) hr L hs).symm

attribute [-instance] AddCommGroup.toIntModule in
/-- Reduce the positive-rank comparison to computing the Euler image
on a splitting space. U is V itself or its underlying real bundle. -/
theorem descend (U : VBundle ℝ X) (h : U.rank = d * V.rank) (hu : 0 < U.rank)
    (O : BOrientationSpec.Orientation U)
    (φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ R))
    (e : H R (TopCat.of X) (d * V.rank)) (he : ReadsTop U h hu O φ e)
    (f : C(Y,X)) (hi : FlagSplitting.Injects R f)
    (hl : Laws μ std V)
    (L : Fin V.rank → VBundle K Y) (hs : SplitFormula (V.pullback f) L μ std)
    (prod : letI := (μ.ring (TopCat.of Y)).gradedRing
            DirectSum.of (H R (TopCat.of Y)) (d*V.rank)
              (hPullback R (TopCat.ofHom f) _ e) =
            ((List.finRange V.rank).map fun j =>
              DirectSum.of (H R (TopCat.of Y)) (d*1) (classes μ std (L j) 1)).prod) :
    ReadsTop U h hu O φ (classes μ std V V.rank) := by
  have hr : 0 < V.rank := Nat.pos_of_ne_zero (by
    intro hv
    rw [hv,mul_zero] at h
    omega)
  have eq := detectProduct μ std V f hi hr L hs (hl.2.2.2.2.2 f V.rank) e prod
  exact eq ▸ he

section Orientations
open BOrientationSpec BundleOrientationSpec LinearSignSpec LocalSystems Bundle
open private interleave from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEulerComplexTransport

variable (W : VBundle ℂ X) (h : W.underlyingReal.rank = 2 * W.rank)

theorem frameSign (x : X) (b c : Frame W.underlyingReal x)
    (hb : ComplexFrame W h x b) (hc : ComplexFrame W h x c) :
    sign (b.trans c.symm) = 1 := by
  obtain ⟨v,hv⟩ := hb
  obtain ⟨u,hu⟩ := hc
  let f := u.equiv v (Equiv.refl _)
  have eq (z) : f (c z) = b z := by
    rw [hu,hv,map_sum]
    simp [f,Module.Basis.equiv_apply]
  letI : Module ℝ (W.E x) := W.underlyingReal.moduleE x
  letI : IsScalarTower ℝ ℂ (W.E x) := ⟨fun r s v => by
    change ((r : ℂ) * s) • v = (r : ℂ) • s • v
    rw [mul_smul]⟩
  have he : (b.trans c.symm).toLinearEquiv.toLinearMap =
      c.toLinearEquiv.symm.toLinearMap.comp
        ((f.toLinearMap.restrictScalars ℝ).comp c.toLinearEquiv.toLinearMap) := by
    apply LinearMap.ext
    intro z
    exact congrArg c.symm (eq z).symm
  apply ite_eq_left
  apply lt_of_le_of_ne _ (Ne.symm (LinearEquiv.det (b.trans c.symm).toLinearEquiv).ne_zero)
  rw [LinearEquiv.coe_det,he]
  refine le_of_le_of_eq ?_ (LinearMap.det_conj (f.toLinearMap.restrictScalars ℝ) c.toLinearEquiv.symm).symm
  rw [LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq]
  exact Complex.normSq_nonneg _

def orderedModel : DiskSpec.E W.underlyingReal.rank ≃L[ℝ] W.underlyingReal.F :=
  (interleave h).trans (W.standard.symm.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

def chartAtBase (x : X) : Chart W.underlyingReal :=
  ⟨trivializationAt W.underlyingReal.F W.underlyingReal.E x, inferInstance⟩

def orderedFrame (x y : X) (hy : y ∈ (chartAtBase W x).val.baseSet) :
    Frame W.underlyingReal y :=
  letI := (chartAtBase W x).property
  (orderedModel W h).trans ((chartAtBase W x).val.continuousLinearEquivAt ℝ y hy).symm

theorem orderedPositive (x y : X) (hy : y ∈ (chartAtBase W x).val.baseSet) :
    ComplexFrame W h y (orderedFrame W h x y hy) := by
  let e := ((trivializationAt W.F W.E x).continuousLinearEquivAt ℂ y hy).symm
  let b := Module.finBasis ℂ W.F
  refine ⟨b.map e.toLinearEquiv, fun z => ?_⟩
  change e (b.equivFun.symm (interleave h z)) = _
  rw [Module.Basis.equivFun_symm_apply,map_sum]
  simp only [map_smul,Module.Basis.map_apply]
  rfl

theorem complexMap (O : Orientation W.underlyingReal) :
    ∃ φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ ℤ),
      ∀ x b, ComplexFrame W h x b → ∀ a, Oriented ℤ b 1 a →
        φ.app ⟨x⟩ (O.fiber x a) = (1 : ℤ) := by
  let t x := orderedFrame W h x x (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  let a x := BOrientation.gen _ (t x)
  have agree (x) (b : Frame W.underlyingReal x) (hb : ComplexFrame W h x b)
      (z) (hz : Oriented ℤ b 1 z) : z = a x := by
    have eq := BOrientation.transition _ x b (t x) z (a x) hz (BOrientation.oriented _ _)
    rw [frameSign W h x b (t x) hb (orderedPositive W h x x _),one_smul] at eq
    exact eq
  have loc : LocalChoice W.underlyingReal a := by
    intro x
    let j := chartAtBase W x
    let l := (orderedModel W h).trans (model W.underlyingReal).symm
    obtain ⟨s,hs⟩ : ∃ s : ℤˣ, s.val = sign l := by
      unfold sign
      split
      · exact ⟨1,rfl⟩
      · exact ⟨-1,rfl⟩
    refine ⟨j,_,j.val.open_baseSet,FiberBundle.mem_baseSet_trivializationAt _ _ _,
      Set.Subset.rfl,s,?_⟩
    intro y hy
    letI := j.property
    let c := frame W.underlyingReal j y hy
    let b := orderedFrame W h x y hy
    have e : b.trans c.symm = l := by
      apply ContinuousLinearEquiv.ext
      funext z
      exact congrArg (model W.underlyingReal).symm
        ((j.val.continuousLinearEquivAt ℝ y hy).apply_symm_apply (orderedModel W h z))
    refine ⟨_,BOrientation.oriented _ c,?_⟩
    rw [← agree y b (orderedPositive W h x y hy) _ (BOrientation.oriented _ b),hs,← e]
    exact BOrientation.transition _ y b c _ _ (BOrientation.oriented _ b) (BOrientation.oriented _ c)
  obtain ⟨_,i,hi⟩ := BundleOrientation.orientation _ O a loc
  refine ⟨i.inv,fun x b hb z hz => ?_⟩
  rw [agree x b hb z hz,← hi]
  exact ConcreteCategory.congr_hom (i.hom_inv_id_app ⟨x⟩) (1 : ℤ)

theorem realMap (V : VBundle ℝ X) (O : Orientation V) :
    ∃ φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2)),
      ∀ x a, P202Specs.LocalOrientation.IsGenerator ℤ a →
        φ.app ⟨x⟩ (O.fiber x a) = (1 : ZMod 2) := by
  obtain ⟨e,he⟩ := BundleOrientation.modTwo V O
  let r (x) : O.system.obj x →+ ZMod 2 :=
    (e.hom.app x).hom.toAddMonoidHom.comp (EulerSpec.scalarMap (ZMod 2) _)
  refine ⟨{app := fun x => ModuleCat.ofHom (BundleOrientation.asLinear (r x))
           naturality := ?_},he⟩
  intro x y p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.naturality p))
    (EulerSpec.scalarMap (ZMod 2) _ a)
end Orientations
end JointTopology.Characteristic.TopEuler
end

noncomputable section
namespace JointTopology.Characteristic.TopEuler.FlagLines
open Bundle Module Bundles Bundles.Frames Bundles.FlagTower
open scoped Bundle Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe w
variable {K : Type} [RCLike K] {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {V : VBundle K X} (m : V.Metric)

variable (D : ∀ x, Line K (V.E x))

structure Generators where
  U : X → Set X
  v : X → ∀ x, V.E x
  mem : ∀ i, i ∈ U i
  op : ∀ i, IsOpen (U i)
  line : ∀ i x, v i x ∈ (D x).val
  nz : ∀ i x, v i x ≠ 0
  cont : ∀ i, ContinuousOn (fun x => (⟨x,v i x⟩ : V.Total)) (U i)

theorem generators (hd : Projection.Subbundle V (fun x => (D x).val)) :
    Nonempty (Generators D) := by
  classical
  choose U n s op mem cs hs using hd
  have hn (i : X) : n i = 1 := by
    have e := finrank_span_eq_card (hs i i (mem i)).1
    rw [(hs i i (mem i)).2,Fintype.card_fin,(D i).property] at e
    exact e.symm
  let j (i) : Fin (n i) := ⟨0,by rw [hn]; decide⟩
  let v (i x : X) := if x ∈ U i then s i (j i) x else s x (j x) x
  have good (i x : X) (hx : x ∈ U i) :
      s i (j i) x ∈ (D x).val ∧ s i (j i) x ≠ 0 := by
    refine ⟨?_,(hs i x hx).1.ne_zero (j i)⟩
    have es := (hs i x hx).2
    dsimp only at es
    rw [← es]
    exact Submodule.subset_span (Set.mem_range_self (j i))
  have hv (i x) : v i x ∈ (D x).val ∧ v i x ≠ 0 := by
    unfold v
    split
    · exact good i x ‹_›
    · exact good x x (mem x)
  refine ⟨⟨U,v,mem,op,fun i x => (hv i x).1,fun i x => (hv i x).2,?_⟩⟩
  intro i
  exact (cs i (j i)).congr fun x hx => by simp [v,hx]

variable {D} (g : Generators D)

def coefficient (i x : X) : V.E x →ₗ[K] K where
  toFun z := m.inner x (g.v i x) z / m.inner x (g.v i x) (g.v i x)
  map_add' u v := by rw [m.add,add_div]
  map_smul' r v := by rw [m.smul,mul_div_assoc]; rfl

lemma denominator (i x : X) : m.inner x (g.v i x) (g.v i x) ≠ 0 := by
  intro eq
  have e := m.pos x _ (g.nz i x)
  rw [eq,map_zero] at e
  exact lt_irrefl _ e

lemma normalized (i x : X) : coefficient m g i x (g.v i x) = 1 :=
  div_self (denominator m g i x)

lemma spans (i x : X) {z : V.E x} (hz : z ∈ (D x).val) :
    ∃ c : K, c • g.v i x = z := by
  let u : (D x).val := ⟨g.v i x,g.line i x⟩
  have hu : u ≠ 0 := fun h => g.nz i x (congrArg Subtype.val h)
  obtain ⟨c,h⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp (D x).property ⟨z,hz⟩
  exact ⟨c,congrArg Subtype.val h⟩

lemma transition (i j x : X) (z : V.E x) :
    coefficient m g j x (g.v i x) * coefficient m g i x z = coefficient m g j x z := by
  obtain ⟨c,h⟩ := spans g i x (g.line j x)
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact g.nz j x h.symm
  have factor (v : V.E x) :
      m.inner x (g.v j x) v = star c * m.inner x (g.v i x) v := by
    rw [← h,← m.symm x v,m.smul,star_mul,m.symm,mul_comm]
  simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk]
  rw [factor (g.v i x),factor z]
  field_simp [denominator m g i x,denominator m g j x]

lemma continuousCoeff {Z : Type*} [TopologicalSpace Z] (b : Z → X)
    (v : ∀ z, V.E (b z)) (i : X) (z : Z) (hi : b z ∈ g.U i)
    (hb : ContinuousAt b z) (hv : ContinuousAt (fun t => (⟨b t,v t⟩ : V.Total)) z) :
    ContinuousAt (fun t => coefficient m g i (b t) (v t)) z := by
  have h := ((g.cont i).continuousAt ((g.op i).mem_nhds hi)).comp hb
  have pair (u : ∀ t, V.E (b t)) (hu : ContinuousAt (fun t => (⟨b t,u t⟩ : V.Total)) z) :
      ContinuousAt (fun t => m.inner (b t) (g.v i (b t)) (u t)) z := by
    apply m.continuous.continuousAt.comp (f := fun t => (⟨b t,g.v i (b t),u t⟩ : (V.sum V).Total))
    exact (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuousAt_iff.mpr (h.prodMk_nhds hu)
  exact (pair v hv).div (pair (fun t => g.v i (b t)) h) (denominator m g i _)

def lineCore : VectorBundleCore K X K X where
  baseSet := g.U
  isOpen_baseSet := g.op
  indexAt := id
  mem_baseSet_at := g.mem
  coordChange i j x := ContinuousLinearMap.mul K K (coefficient m g j x (g.v i x))
  coordChange_self i x _ z := by
    change coefficient m g i x (g.v i x) * z = z
    rw [normalized,one_mul]
  coordChange_comp i j k x _ z := by
    change coefficient m g k x (g.v j x) * (coefficient m g j x (g.v i x) * z) =
      coefficient m g k x (g.v i x) * z
    rw [← mul_assoc,transition]
  continuousOn_coordChange i j := by
    intro x hx
    exact ((ContinuousLinearMap.mul K K).continuous.continuousAt.comp
      (continuousCoeff m g id (g.v i) j x hx.2 continuousAt_id
        ((g.cont i).continuousAt ((g.op i).mem_nhds hx.1)))).continuousWithinAt

def lineBundle : VBundle K X where
  F := K
  E := (lineCore m g).Fiber
  addE := fun _ => inferInstanceAs (IsTopologicalAddGroup K)
  smulE := fun _ => inferInstanceAs (ContinuousSMul K K)

lemma projectContinuous :
    Continuous (fun z : V.Total =>
      (⟨z.1,coefficient m g z.1 z.1 z.2⟩ : (lineBundle m g).Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hp := (FiberBundle.continuous_proj V.F V.E).continuousAt (x := z)
  refine (FiberBundle.continuousAt_totalSpace (lineBundle m g).F _).mpr ⟨hp,?_⟩
  change ContinuousAt (fun t : V.Total => coefficient m g z.1 t.1 (g.v t.1 t.1) *
    coefficient m g t.1 t.1 t.2) z
  simp_rw [transition]
  exact continuousCoeff m g (fun t => t.1) (fun t => t.2) z.1 z (g.mem _) hp continuousAt_id

variable (L : ∀ x, Fin V.rank → Line K (V.E x))
  (G : ∀ j, Generators (V := V) (fun x => L x j))

def components (x : X) : V.E x →ₗ[K] (∀ j, (lineBundle m (G j)).E x) :=
  LinearMap.pi (fun j => coefficient m (G j) x x)

theorem componentEquiv (full : ∀ x, initial (L x) V.rank = ⊤) (x : X) :
    Function.Bijective (components m L G x) := by
  have inj : Function.Injective (components m L G x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    let f : V.E x →ₗ[K] K := {
      toFun := m.inner x z
      map_add' := m.add x z
      map_smul' := m.smul x z }
    have h : initial (L x) V.rank ≤ LinearMap.ker f := by
      refine iSup_le fun j => iSup_le fun _ => ?_
      intro v hv
      obtain ⟨c,rfl⟩ := spans (G j) x x hv
      have hj : coefficient m (G j) x x z = 0 := congrFun hz j
      have e : m.inner x ((G j).v x x) z = 0 :=
        (div_eq_zero_iff.mp hj).resolve_right (denominator m (G j) x x)
      apply LinearMap.mem_ker.mpr
      change m.inner x z _ = 0
      rw [m.smul,← m.symm x _ z,e,star_zero,mul_zero]
    rw [full] at h
    have he : m.inner x z z = 0 := LinearMap.mem_ker.mp (h (Submodule.mem_top))
    by_contra hn
    have hp := m.pos x z hn
    rw [he,map_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  change finrank K (V.E x) = finrank K (Fin V.rank → K)
  rw [finrank_pi,Fintype.card_fin]
  exact (VectorBundle.continuousLinearEquivAt K V.F V.E x).toLinearEquiv.finrank_eq

def splitting (full : ∀ x, initial (L x) V.rank = ⊤) :
    LineSplitting V (fun j => lineBundle m (G j)) where
  rank _ := finrank_self K
  coord x := LinearEquiv.ofBijective _ (componentEquiv m L G full x)
  continuous j := projectContinuous m (G j)

/-- The internal line subbundles of the flag theorem give external line
bundles and a continuous coordinate isomorphism as required by TOP06-2.13. -/
theorem ofInternal {p : C(Y,X)} (hs : FlagSplitting.Split m p) :
    ∃ M : Fin V.rank → VBundle K Y, Nonempty (LineSplitting (V.pullback p) M) := by
  obtain ⟨A,sub,_,full⟩ := hs
  let T (j : Fin V.rank) : Generators (V := V.pullback p) (fun y => A y j) :=
    Classical.choice (generators _ (sub j))
  exact ⟨_,⟨splitting (Operations.pullMetric V p m) A T full⟩⟩

include m in
theorem onFlag {R : Type} [CommRing R] (hs : FlagSplitting.Single.{0,w} K R) :
    ∃ p : C(Flag V,X), FlagSplitting.Injects R p ∧
      ∃ M : Fin V.rank → VBundle K (Flag V), Nonempty (LineSplitting (V.pullback p) M) := by
  obtain ⟨p,_,hi,h⟩ := hs X V m
  exact ⟨p,hi,ofInternal m h⟩

open P202.Cellular JointTopology.Homotopy
open private JointTopology.Bundles.Comparison.degreeBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_9
open private JointTopology.FlagSplitting.compose from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_11

variable {Z : Type w} [TopologicalSpace Z] {R : Type} [CommRing R]

lemma resolution (R : Type) [CommRing R] (B : Type w) [TopologicalSpace B] :
    ∃ (A : Type w) (_ : TopologicalSpace A) (_ : CWStructure A) (p : C(A,B)),
      FlagSplitting.Injects R p := by
  obtain ⟨hc,hw⟩ := HCGMaps.weak B
  obtain ⟨_,_,_,_,_,_,A,t,s,_,p,_,_,_,hp⟩ := C2_2.absolute (HCG.K B) 1 (.inl rfl)
  let f : C(HCG.K B,B) := ⟨_,hc⟩
  have e := Comparison.weakChains (f.comp p) ((HWeakLaws.twoOfThree p f).1 hp hw)
  exact ⟨A,t,s,f.comp p,fun n => (JointTopology.Bundles.Comparison.degreeBij _ e R n).1⟩

lemma metric [CWStructure X] (W : VBundle K X) : Nonempty W.Metric := by
  letI := CWParacompact.base X
  exact exists_bundleMetric W ⟨X,fun x => (Operations.tr W x).baseSet,
    paracompactNumerable _ (fun x => (Operations.tr W x).open_baseSet)
      (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
    fun x => ⟨Operations.tr W x,inferInstance,rfl⟩⟩

def combine (p : C(Y,X)) (q : C(Z,Y)) (M : Fin V.rank → VBundle K Z)
    (s : LineSplitting ((V.pullback p).pullback q) M) :
    LineSplitting (V.pullback (p.comp q)) M where
  rank := s.rank
  coord := s.coord
  continuous i := by
    let u : (V.pullback (p.comp q)).Total → ((V.pullback p).pullback q).Total :=
      fun z => ⟨z.1,z.2⟩
    have hu : Continuous u := by
      apply Operations.into _ q (Operations.base_cont V (p.comp q))
      exact Operations.into V p (q.continuous.comp (Operations.base_cont V (p.comp q)))
        (Operations.lift_cont V (p.comp q))
    exact (s.continuous i).comp hu

def restrictLines (p : C(Y,X)) (M : Fin V.rank → VBundle K X)
    (s : LineSplitting V M) :
    LineSplitting (V.pullback p) (fun i => (M i).pullback p) where
  rank := s.rank
  coord y := s.coord (p y)
  continuous i := Operations.into (M i) p (Operations.base_cont V p)
    ((s.continuous i).comp (Operations.lift_cont V p))

/-- Resolve before taking flags to obtain a metric, then resolve again
so that every line in the resulting sum also admits a metric. -/
theorem resolve (W : VBundle K X) (hs : FlagSplitting.Single.{0,w} K R) :
    ∃ (A : Type w) (_ : TopologicalSpace A) (_ : CWStructure A)
      (p : C(A,X)), FlagSplitting.Injects R p ∧
      ∃ M : Fin W.rank → VBundle K A, Nonempty (LineSplitting (W.pullback p) M) := by
  obtain ⟨B,t,s,p,hp⟩ := resolution R X
  obtain ⟨d⟩ := metric (W.pullback p)
  obtain ⟨q,hq,M,⟨e⟩⟩ := onFlag d hs
  obtain ⟨A,u,v,r,hr⟩ := resolution R (Flag (W.pullback p))
  exact ⟨A,u,v,(p.comp q).comp r,JointTopology.FlagSplitting.compose (JointTopology.FlagSplitting.compose hp hq) hr,
    _,⟨combine (p.comp q) r _ (restrictLines r M (combine p q M e))⟩⟩

end JointTopology.Characteristic.TopEuler.FlagLines
end

noncomputable section
namespace JointTopology.Characteristic.TopEuler.Pairing
open CategoryTheory LocalSystems ProjectiveFormula P202Specs.CupProduct
open P202Specs.AlexanderWhitney
open P202Specs.SingularChains (Simplex face)
open P202.CupProduct
open Top03Specs.LocalSingular (vertex simplexArrow)
open scoped Simplicial TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [-instance] AddCommGroup.toIntModule
universe w
variable {R : Type} [CommRing R] {T : TopCat.{w}} {A B : System.{0,0,w} ℤ T}
  (φ : A ⟶ constant T (ModuleCat.of ℤ R)) (ψ : B ⟶ constant T (ModuleCat.of ℤ R))
  {p q n : ℕ}

def evaluate (a : LocalSystems.Cochain A n) (s : Simplex T n) : R :=
  φ.app ⟨vertex s 0⟩ (a s)

lemma evalFace (a : LocalSystems.Cochain A p) (i : ⦋p⦌ ⟶ ⦋n⦌) (s : Simplex T n) :
    φ.app ⟨vertex s 0⟩ (CupCapSpec.readFace a i s) =
      evaluate φ a (Top03Specs.LocalSingular.precompose i.op s) := by
  have e (z : Fiber A s) :
      φ.app _ (CupCapSpec.along A i s z) = φ.app ⟨vertex s 0⟩ z :=
    ConcreteCategory.congr_hom (φ.naturality (simplexArrow i.op s)) z
  rw [← e,CupCapSpec.readFace,LinearEquiv.apply_symm_apply]
  rfl

def pairMap : tensor A B ⟶ constant T (ModuleCat.of ℤ R) where
  app x := ModuleCat.ofHom ((LinearMap.mul' ℤ R).comp
    (TensorProduct.map (φ.app x).hom (ψ.app x).hom))
  naturality := by
    intro x y g
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    exact congrArg₂ (fun a b : R => a * b) (ConcreteCategory.congr_hom (φ.naturality g) a)
      (ConcreteCategory.congr_hom (ψ.naturality g) b)

theorem productRep (μ : NaturalCohomologyRing.{0,w} R)
    {a : LocalSystems.Cochain A p} {b : LocalSystems.Cochain B q}
    {x : H R T p} {y : H R T q} (hx : Rep x (evaluate φ a)) (hy : Rep y (evaluate ψ b)) :
    Rep ((μ.ring T).product p q x y) (evaluate (pairMap φ ψ) (CupCapSpec.cup rfl a b)) := by
  obtain ⟨u,rfl,hu⟩ := hx
  obtain ⟨v,rfl,hv⟩ := hy
  obtain ⟨c,hc,eq⟩ := (μ.ring T).represents p q u v
  refine ⟨c,eq.symm,fun s => ?_⟩
  rw [hc,cup_single,one_mul,hu,hv]
  exact congrArg₂ (· * ·) (evalFace φ a (intervalInclusion 0 p _ (by omega)) s).symm
    (evalFace ψ b (intervalInclusion p q _ (by omega)) s).symm

theorem exactEq {a b : LocalSystems.Cochain A n} {x y : H R T n}
    (hn : 0 < n) (hx : Rep x (evaluate φ a)) (hy : Rep y (evaluate φ b))
    (he : CupCapSpec.exactIn A ∅ ∅ n (a-b)) : x = y := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨c,_,hc⟩ := he
    obtain ⟨u,rfl,hu⟩ := hx
    obtain ⟨v,rfl,hv⟩ := hy
    rw [← sub_eq_zero,← map_sub,homologyπ_eq_zero_iff_positive]
    let f : P202Specs.CupProduct.Cochain R T k := Finsupp.llift R R R _ (evaluate φ c)
    have ef (s : Simplex T k) : f (Finsupp.single s 1) = evaluate φ c s := by
      simp [f,Finsupp.llift_apply,Finsupp.lift_apply]
    refine ⟨f,?_⟩
    apply (Finsupp.basisSingleOne : Module.Basis _ R (P202Specs.SingularChains.Chains R T (k+1))).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,cocycleValue_sub,LinearMap.sub_apply,hu,hv]
    have d : evaluate φ a s - evaluate φ b s = evaluate φ (coboundary A k c) s := by
      rw [hc]
      exact (map_sub (φ.app ⟨vertex s 0⟩).hom _ _).symm
    rw [d]
    change f (P202Specs.SingularChains.boundary R R T k _) = φ.app _ (coboundary A k c s)
    rw [P202.SingularChains.boundary_single,Compare.coboundary_eval,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,map_zsmul,ef]
    exact congrArg (fun a : R => (-1 : ℤ)^i.val • a)
      (evalFace φ c (SimplexCategory.δ i) s).symm

theorem cupExact (μ : NaturalCohomologyRing.{0,w} R)
    {a : LocalSystems.Cochain A p} {b : LocalSystems.Cochain B q}
    {c : LocalSystems.Cochain (tensor A B) n}
    {x : H R T p} {y : H R T q} {z : H R T n}
    (hn : 0 < n) (e : p+q = n) (hx : Rep x (evaluate φ a)) (hy : Rep y (evaluate ψ b))
    (hz : Rep z (evaluate (pairMap φ ψ) c))
    (he : CupCapSpec.exactIn (tensor A B) ∅ ∅ n (CupCapSpec.cup e a b - c)) :
    letI := (μ.ring T).gradedRing
    DirectSum.of (H R T) n z = DirectSum.of (H R T) p x * DirectSum.of (H R T) q y := by
  subst n
  letI := (μ.ring T).gradedRing
  rw [DirectSum.of_mul_of,(μ.ring T).product_eq,exactEq _ hn (productRep φ ψ μ hx hy) hz he]

open EulerSpec BundleOrientationSpec ThomSpec ThomSumSpec BOrientationSpec
variable {X : Type w} [TopologicalSpace X]
    (V W : VBundle ℝ X) (O : Orientation V) (D : Orientation W) (S : Orientation (V.sum W))

def collapseLine : line V O ℤ ≅ O.system :=
  Functor.isoWhiskerLeft O.system collapse ≪≫ Functor.rightUnitor _

lemma collapseImage (x : FundamentalGroupoid X) (z : O.system.obj x) :
    (collapseLine V O).hom.app x (scalarMap ℤ _ z) = z := by
  rw [EulerLaws.scalarInv]
  exact Iso.inv_hom_id_apply (collapse.app _) z

lemma inverseImage (x : FundamentalGroupoid X) (z : O.system.obj x) :
    (collapseLine V O).inv.app x z = scalarMap ℤ _ z := by
  rw [EulerLaws.scalarInv]
  rfl

lemma extendedRep (φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (h : 0 < V.rank) {v : H R (TopCat.of X) V.rank} (hv : ReadsTop V rfl h O φ v)
    (a : cycles ℤ (base X) (line V O ℤ) V.rank)
    (ha : Submodule.Quotient.mk a = euler V O ℤ h) :
    Rep v (evaluate ((collapseLine V O).hom ≫ φ) a.val.val) := by
  obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective _ (integralEuler V O h)
  obtain ⟨c,hc,ec⟩ := (JointTopology.Euler.images V O ℤ h).1 b hb
  obtain ⟨u,hu⟩ := isImage_exists ((collapseLine V O).hom ≫ φ) (euler V O ℤ h) rfl h
  have eq : evaluate ((collapseLine V O).hom ≫ φ) c.val.val = evaluate φ b.val.val := by
    funext s
    change φ.app _ ((collapseLine V O).hom.app _ (c.val.val s)) = _
    rw [ec]
    exact congrArg (fun t => φ.app ⟨vertex s 0⟩ t) (collapseImage V O _ _)
  have hrep : Rep u (evaluate ((collapseLine V O).hom ≫ φ) c.val.val) := hu c hc
  rw [eq] at hrep
  have e : u = v := rep_unique hrep (hv b hb)
  exact e ▸ hu a ha

variable (φ₁ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))
    (φ₂ : D.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R))

def sumMap (j : line (V.sum W) S ℤ ≅ Lines V W O D) :
    S.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ R) :=
  (collapseLine _ S).inv ≫ j.hom ≫ pairMap ((collapseLine V O).hom ≫ φ₁)
    ((collapseLine W D).hom ≫ φ₂)

theorem sumMap_apply (j : line (V.sum W) S ℤ ≅ Lines V W O D)
    (x : X) (a : BOrientationSpec.H V x) (b : BOrientationSpec.H W x)
    (z : BOrientationSpec.H (V.sum W) x)
    (hz : j.hom.app ⟨x⟩ (image _ S ℤ x z) = image V O ℤ x a ⊗ₜ[ℤ] image W D ℤ x b) :
    (sumMap V W O D S φ₁ φ₂ j).app ⟨x⟩ (S.fiber x z) =
      (fun r s : R => r*s) (φ₁.app ⟨x⟩ (O.fiber x a)) (φ₂.app ⟨x⟩ (D.fiber x b)) := by
  let t := pairMap ((collapseLine V O).hom ≫ φ₁) ((collapseLine W D).hom ≫ φ₂)
  change t.app ⟨x⟩ (j.hom.app ⟨x⟩ ((collapseLine _ S).inv.app ⟨x⟩ (S.fiber x z))) = _
  rw [inverseImage]
  refine (congrArg (fun y => t.app ⟨x⟩ y) hz).trans ?_
  exact congrArg₂ (fun r s : R => r*s)
    (congrArg (fun y => φ₁.app ⟨x⟩ y) (collapseImage V O ⟨x⟩ (O.fiber x a)))
    (congrArg (fun y => φ₂.app ⟨x⟩ y) (collapseImage W D ⟨x⟩ (D.fiber x b)))

theorem identityChange (d : CupCapSpec.Change (X := TopCat.of X) (Lines V W O D)
      (Lines V W O D))
    (hd : ∀ x a b, d.app x (a ⊗ₜ[ℤ] b) =
      (EulerLawsSpec.reduceLine V O ℤ).app x a ⊗ₜ[ℤ] (EulerLawsSpec.reduceLine W D ℤ).app x b)
    (x) (z : (Lines V W O D).obj x) : d.app x z = z := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,ha,hb]
  | tmul a b =>
    rw [hd]
    exact congrArg₂ (fun a b => a ⊗ₜ[ℤ] b) (EulerLaws.scalarCollapse _ a)
      (EulerLaws.scalarCollapse _ b)

/-- Multiply two ordinary Euler images, retaining the normalization of the
output map on ordered cross products. The integral tensor is contracted only
after using the twisted Euler formula. -/
theorem binary (μ : NaturalCohomologyRing.{0,w} R) (h : 0 < V.rank) (k : 0 < W.rank)
    (l : 0 < (V.sum W).rank) {x : H R (TopCat.of X) V.rank} {y : H R (TopCat.of X) W.rank}
    (hx : ReadsTop V rfl h O φ₁ x) (hy : ReadsTop W rfl k D φ₂ y) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    ∃ (i : S.system ≅ Raw V W O D) (j : line (V.sum W) S ℤ ≅ Lines V W O D)
      (z : H R (TopCat.of X) (V.sum W).rank),
      Ordered V W O D S i j ∧
      ReadsTop _ rfl l S (sumMap V W O D S φ₁ φ₂ j) z ∧
      DirectSum.of (H R (TopCat.of X)) _ z =
        DirectSum.of (H R (TopCat.of X)) _ x * DirectSum.of (H R (TopCat.of X)) _ y := by
  obtain ⟨i,j,d,order,hd,a,b,c,_,ha,hb,hc,_,_,he⟩ :=
    EulerLaws.sum V W O D S h k l ℤ
  let θ := sumMap V W O D S φ₁ φ₂ j
  obtain ⟨z,hz⟩ := isImage_exists θ (integralEuler _ S l) rfl l
  refine ⟨i,j,z,order,hz,?_⟩
  let t := pairMap ((collapseLine V O).hom ≫ φ₁) ((collapseLine W D).hom ≫ φ₂)
  let u : LocalSystems.Cochain (X := TopCat.of X) (Lines V W O D) (V.sum W).rank :=
    CupCapSpec.coMap d (fun s => j.hom.app ⟨vertex s 0⟩ (c.val.val s))
  have eq : evaluate ((collapseLine _ S).hom ≫ θ) c.val.val = evaluate t u := by
    funext s
    change t.app _ (j.hom.app _ ((collapseLine _ S).inv.app _
      ((collapseLine _ S).hom.app _ (c.val.val s)))) =
      t.app _ (d.app _ (j.hom.app _ (c.val.val s)))
    rw [identityChange V W O D d hd]
    exact congrArg (fun r => t.app _ (j.hom.app _ r))
      (Iso.hom_inv_id_apply ((collapseLine _ S).app _) _)
  have rep := extendedRep _ S θ l hz c hc
  rw [eq] at rep
  exact cupExact _ _ μ l (rankEq V W) (extendedRep V O φ₁ h hx a ha)
    (extendedRep W D φ₂ k hy b hb) rep he

open P202Specs.LocalOrientation (IsGenerator)
open private JointTopology.DiskProduct.represents_unique from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

def ModTwo (φ : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2))) : Prop :=
  ∀ x a, IsGenerator ℤ a → φ.app ⟨x⟩ (O.fiber x a) = (1 : ZMod 2)

lemma crossGenerator (x : X) (b : Frame V x) (c : Frame W x)
    (z : BOrientationSpec.H (V.sum W) x)
    (hz : DiskSpec.Represents ℤ (P202Specs.LocalOrientation.localPair ((V.sum W).E x) 0)
      (DiskSpec.cross ℤ (ThomSum.chainIn b) (ThomSum.chainIn c))
      (crossValue V W x z)) : IsGenerator ℤ z := by
  have rep := ThomSum.assemble_rep V W x (ThomSum.frameFundamental b c).choose_spec.1
  have eq := JointTopology.DiskProduct.represents_unique ℤ hz rep rfl
  rw [← ThomSum.grade_eq,← ThomSum.grade_eq] at eq
  rw [(ThomSum.grade V W x).injective eq]
  exact BundleOrientation.send_gen _ (ThomSum.frameFundamental b c).choose_spec.2

theorem modTwoSum
    {f : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2))}
    {g : D.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2))}
    (hf : ModTwo V O f) (hg : ModTwo W D g)
    {i : S.system ≅ Raw V W O D} {j : line (V.sum W) S ℤ ≅ Lines V W O D}
    (ord : Ordered V W O D S i j) :
    ModTwo _ S (sumMap V W O D S f g j) := by
  intro x a ha
  let b := ThomSum.preferred V x
  let c := ThomSum.preferred W x
  obtain ⟨z,hz,_,ej⟩ := ord x _ _ _ _ (ThomSum.frameRep V x b) (ThomSum.frameRep W x c)
  have hzgen := crossGenerator V W x b c z hz
  have value : (sumMap V W O D S f g j).app ⟨x⟩ (S.fiber x z) = (1 : ZMod 2) := by
    refine (sumMap_apply V W O D S f g j x _ _ z ej).trans ?_
    exact (congrArg₂ (fun a b : ZMod 2 => a*b)
      (hf x _ (((BOrientation.fiber V x).1 b).choose_spec.1.2))
      (hg x _ (((BOrientation.fiber W x).1 c).choose_spec.1.2))).trans (one_mul _)
  rcases BundleOrientation.either_sign hzgen ha with eq|eq
  · rw [eq,value]
  · rw [eq,map_neg]
    exact (map_neg ((sumMap V W O D S f g j).app ⟨x⟩).hom _).trans
      ((congrArg (fun r : ZMod 2 => -r) value).trans (by decide))

theorem modTwo_ext
    {f g : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2))}
    (hf : ModTwo V O f) (hg : ModTwo V O g) : f = g := by
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  let b := ThomSum.preferred V x.as
  have h := ((BOrientation.fiber V x.as).1 b).choose_spec.1.2
  exact BundleOrientation.ext_gen (BundleOrientation.send_gen (O.fiber x.as) h)
    ((hf _ _ h).trans (hg _ _ h).symm)

variable {Y : Type w} [TopologicalSpace Y]

theorem modTwoTransport (U : VBundle ℝ Y) (P : Orientation U)
    {f : O.system ⟶ constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2))}
    {g : P.system ⟶ constant (TopCat.of Y) (ModuleCat.of ℤ (ZMod 2))}
    (hf : ModTwo V O f) (hg : ModTwo U P g)
    (q : C(X,Y)) (a : ∀ x, V.E x ≃L[ℝ] U.E (q x))
    (ca : Continuous (fun z : V.Total => (⟨q z.1,a z.1 z.2⟩ : U.Total)))
    (h : 0 < V.rank) (k : 0 < U.rank) (e : V.rank = n) (e' : U.rank = n)
    {v : H (ZMod 2) (TopCat.of Y) n} (hv : ReadsTop U e' k P g v) :
    ReadsTop V e h O f (hPullback (ZMod 2) (TopCat.ofHom q) n v) := by
  obtain ⟨η,_,he,_⟩ := EulerLaws.natural V O U P q a ca (e.trans e'.symm) h ℤ
  refine image_pullback f g q η ?_ h e e' he hv
  intro x z
  let b := ThomSum.preferred U (q x)
  have hb := ((BOrientation.fiber U (q x)).1 b).choose_spec.1.2
  have hz := BundleOrientation.send_gen (P.fiber (q x)) hb
  let t := (η.symm.app ⟨x⟩).toLinearEquiv.trans (O.fiber x).symm
  have H := hf x _ (BundleOrientation.send_gen t hz)
  unfold t at H
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] at H
  have E := BundleOrientation.ext_gen hz
    (f := (f.app ⟨x⟩).hom.comp (η.inv.app ⟨x⟩).hom)
    (g := (g.app ⟨q x⟩).hom) (H.trans (hg _ _ hb).symm)
  exact DFunLike.congr_fun E z
end JointTopology.Characteristic.TopEuler.Pairing
end

noncomputable section
namespace JointTopology.Characteristic.TopEuler
open ProjectiveFormula Bundles.Frames CategoryTheory P202Specs.CupProduct
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
universe w
variable {X : Type w} [TopologicalSpace X] {K R : Type} [RCLike K] [CommRing R]
  {d : ℕ} (μ : NaturalCohomologyRing.{0,w} R) (std : DiskSpec.E d → K) (V : VBundle K X)

open private JointTopology.FlagSplitting.fromBasis from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_11

theorem onLine (h : V.rank = 1) (hf : Formula V R std) (hl : Laws μ std V) :
    ∃ u : H R (P V) d, Euler V std u ∧
      FlagSplitting.Injects R (project V).hom ∧
      hPullback R (project V) d (firstClass μ std V) = -u := by
  obtain ⟨u,hu,hb,he,_⟩ := formulaForClasses hf hl
  have hp : 0 < V.rank := by omega
  exact ⟨u,hu,JointTopology.FlagSplitting.fromBasis (project V) μ d u V.rank hp hb.1,
    eq_neg_of_add_eq_zero_right (firstRoot h hl he)⟩

namespace RealLine
variable (U : VBundle ℝ X) (m : U.Metric)
  (D : DualData U (ZMod 2) (d := 1) (fun z => z 0))

def dual (p : Projective U) : U.E p.base →ₗ[ℝ] D.W.E p where
  toFun z := (D.identify p).symm {
    toFun := fun w => m.inner p.base z w.val
    map_add' := fun a b => m.add _ _ _ _
    map_smul' := fun r w => m.smul _ _ _ _ }
  map_add' a b := by
    apply (D.identify p).injective
    rw [map_add,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    ext z
    change m.inner _ (a+b) _ = m.inner _ a _ + m.inner _ b _
    rw [← m.symm,m.add,star_add,m.symm,m.symm]
  map_smul' c a := by
    apply (D.identify p).injective
    rw [D.scalar,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    ext z
    change m.inner _ (c • a) z.val = c * m.inner _ a z.val
    rw [← m.symm,m.smul,star_mul,star_trivial,mul_comm,star_trivial,← m.symm]
    simp

lemma applyDual (p : Projective U) (z : U.E p.base) (v : p.line.val) :
    D.identify p (dual U m D p z) v = m.inner p.base z v.val := by
  simp only [dual,LinearMap.coe_mk,AddHom.coe_mk,AddEquiv.apply_symm_apply]

def riesz (h : U.rank = 1) (p : Projective U) : U.E p.base ≃L[ℝ] D.W.E p := by
  refine (LinearEquiv.ofInjectiveOfFinrankEq (dual U m D p) ?_ ?_).toContinuousLinearEquiv
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hr : Module.finrank ℝ (U.E p.base) = 1 :=
      (VectorBundle.continuousLinearEquivAt ℝ U.F U.E _).toLinearEquiv.finrank_eq.trans h
    have ht := Submodule.eq_top_of_finrank_eq (p.line.property.trans hr.symm)
    let v : p.line.val := ⟨z,by rw [ht]; trivial⟩
    have e := applyDual U m D p z v
    rw [hz,map_zero,LinearMap.zero_apply] at e
    by_contra hn
    have pos := m.pos p.base z hn
    change 0 = m.inner p.base z z at e
    rw [← e,map_zero] at pos
    exact lt_irrefl _ pos
  · exact ((VectorBundle.continuousLinearEquivAt ℝ U.F U.E _).toLinearEquiv.finrank_eq.trans
      h).trans ((VectorBundle.continuousLinearEquivAt ℝ D.W.F D.W.E _).toLinearEquiv.finrank_eq.trans D.rank).symm

lemma rieszContinuous (h : U.rank = 1) :
    Continuous (fun z : (U.pullback (project U).hom).Total =>
      (⟨z.1,riesz U m D h z.1 z.2⟩ : D.W.Total)) := by
  let f := (U.pullback (project U).hom).proj
  have cf := Bundles.Operations.base_cont U (project U).hom
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨S,v,op,mem,nz,cv⟩ := taut_section U (f z)
  let t := f ⁻¹' S
  have ot : IsOpen t := op.preimage cf
  have c : ContinuousOn (fun x => (⟨f x,v (f x)⟩ : Tautological U)) t :=
    cv.comp cf.continuousOn fun _ hx => hx
  apply ContinuousOn.continuousAt _ (ot.mem_nhds mem)
  refine lift_by_evaluation U D cf (fun x => v (f x)) (fun x => nz _) _ ot c ?_
  change ContinuousOn (fun x => D.identify (f x) (dual U m D (f x) x.2) (v (f x))) t
  simp_rw [applyDual]
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact inner_cont U m ((Bundles.Operations.lift_cont U (project U).hom).comp continuous_subtype_val)
    (ProjectiveDualExistence.underlying_cont.comp (continuousOn_iff_continuous_domRestrict.mp c))

open Pairing BOrientationSpec
attribute [-instance] AddCommGroup.toIntModule
theorem dualModTwo : ModTwo D.W D.O D.φ := by
  intro p a ha
  obtain ⟨b,_,_,_,h⟩ := D.normalized p
  have v := h _ (BOrientation.oriented D.W b)
  rcases BundleOrientation.either_sign (((BOrientation.fiber D.W p).1 b).choose_spec.1.2) ha with e|e
  · exact e.symm ▸ v
  · rw [e,map_neg]
    exact (map_neg (D.φ.app ⟨p⟩).hom _).trans
      ((congrArg (fun r : ZMod 2 => -r) v).trans (by decide))

theorem sameImage {A : VBundle ℝ X} (O : Orientation A)
    (f : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ R))
    (e : A.rank = d) (h : 0 < A.rank) {x y : P202Specs.CupProduct.H R (TopCat.of X) d}
    (hx : ReadsTop A e h O f x) (hy : ReadsTop A e h O f y) : x = y := by
  subst d
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (EulerSpec.integralEuler A O h)
  exact rep_unique (hx a ha) (hy a ha)

lemma idPull {T : Type w} [TopologicalSpace T] {n : ℕ} (v : P202Specs.CupProduct.H R (TopCat.of T) n) :
    hPullback R (TopCat.ofHom (ContinuousMap.id T)) n v = v := by
  change hPullback R (𝟙 (TopCat.of T)) n v = v
  simp [hPullback]

include m in
theorem normalizedLine (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    (h : U.rank = 1) (hp : 0 < U.rank) (O : Orientation U)
    {f : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2))}
    (hf : ModTwo U O f) : ReadsTop U h hp O f (sw ν U 1) := by
  obtain ⟨u,eu,inj,eq⟩ := onLine ν (d := 1) (fun z => z 0) U h (ProjectiveFormula.real X U) (Characteristic.real ν U)
  obtain ⟨D⟩ := eu.1
  let A := U.pullback (project U).hom
  obtain ⟨P⟩ := BOrientation.assembly A
  obtain ⟨g,hg⟩ := realMap A P
  obtain ⟨v,hv⟩ := isImage_exists f (EulerSpec.integralEuler U O hp) h hp
  have e1 := modTwoTransport A P U O hg hf (project U).hom
    (fun _ => ContinuousLinearEquiv.refl ℝ _) (Bundles.Operations.lift_cont U _) hp hp h h hv
  have e2 := modTwoTransport A P D.W D.O hg (dualModTwo U D) (ContinuousMap.id _)
    (riesz U m D h) (rieszContinuous U m D h) hp D.pos h D.rank (v := u) (eu.2 D)
  rw [idPull] at e2
  have ev := sameImage P g h hp e1 e2
  have eu' : -u = u := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    have t := congrArg (fun c : ZMod 2 => c • u) h2
    rw [two_smul,zero_smul] at t
    exact neg_eq_of_add_eq_zero_right t
  have e : v = sw ν U 1 := inj 1 (ev.trans (eu'.symm.trans eq.symm))
  exact e ▸ (show ReadsTop U h hp O f v from hv)

end RealLine
end JointTopology.Characteristic.TopEuler
namespace JointTopology.Characteristic.TopEuler
open ProjectiveFormula CategoryTheory P202Specs.CupProduct
open scoped DirectSum
universe w
variable {X : Type w} [TopologicalSpace X] {K : Type} [RCLike K] {n : ℕ}

/-- Assemble an ordered family into one binary sum, with continuity
tested on simultaneous sections over a varying base point. -/
structure Pack (M : Fin n → VBundle K X) (U : VBundle K X) where
  atPoint : ∀ x, (∀ i, (M i).E x) ≃ₗ[K] U.E x
  continuous : ∀ {Z : Type w} [TopologicalSpace Z] (b : Z → X)
    (v : ∀ z, ∀ i, (M i).E (b z)),
    (∀ i, Continuous fun z => (⟨b z,v z i⟩ : (M i).Total)) →
    Continuous fun z => (⟨b z,atPoint (b z) (v z)⟩ : U.Total)

def onePack (M : Fin 1 → VBundle K X) : Pack M (M 0) where
  atPoint x := LinearEquiv.ofBijective (LinearMap.proj 0) (by
    constructor
    · intro u v h
      funext i
      fin_cases i
      exact h
    · intro z
      exact ⟨Pi.single 0 z,by simp⟩)
  continuous _ _ h := h 0

def consPack (M : Fin (n+1) → VBundle K X) {U : VBundle K X}
    (a : Pack (fun i : Fin n => M i.succ) U) : Pack M ((M 0).sum U) where
  atPoint x :=
    let e : (∀ i, (M i).E x) ≃ₗ[K] ((M 0).E x × (∀ i : Fin n, (M i.succ).E x)) :=
      { (Fin.consEquiv (fun i => (M i).E x)).symm with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    e.trans ((LinearEquiv.refl _ _).prodCongr (a.atPoint x))
  continuous b v h :=
    (FiberBundle.Prod.isInducing_diag (M 0).F (M 0).E U.F U.E).continuous_iff.mpr
      ((h 0).prodMk (a.continuous b (fun z i => v z i.succ) (fun i => h i.succ)))

open Pairing RealLine
attribute [-instance] AddCommGroup.toIntModule
variable {R : Type} [CommRing R]
theorem recast {A : VBundle ℝ X} {O : BOrientationSpec.Orientation A}
    {f : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ R)}
    {e : A.rank = n} {h : 0 < A.rank} {x : H R (TopCat.of X) n}
    (hx : ReadsTop A e h O f x) :
    ∃ y : H R (TopCat.of X) A.rank, ReadsTop A rfl h O f y ∧
      DirectSum.of (H R (TopCat.of X)) _ y = DirectSum.of _ n x := by
  subst n
  exact ⟨x,hx,rfl⟩

variable (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
def firstReal (M : VBundle ℝ X) : HStar (ZMod 2) (TopCat.of X) :=
  DirectSum.of _ (1*1) (sw ν M 1)

theorem lineImage [P202.Cellular.CWStructure X] (M : VBundle ℝ X) (r : M.rank = 1) :
    ∃ (O : BOrientationSpec.Orientation M)
      (φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2)))
      (z : H (ZMod 2) (TopCat.of X) M.rank),
    ModTwo M O φ ∧ ReadsTop M rfl (by omega) O φ z ∧
      DirectSum.of (H (ZMod 2) (TopCat.of X)) _ z = firstReal ν M := by
  obtain ⟨O⟩ := BOrientation.assembly M
  obtain ⟨φ,hφ⟩ := realMap M O
  obtain ⟨m⟩ := FlagLines.metric M
  obtain ⟨z,hz,eq⟩ := recast (normalizedLine M m ν r (by omega) O hφ)
  exact ⟨O,φ,z,hφ,hz,eq⟩

theorem packedReal [P202.Cellular.CWStructure X] (M : Fin (n+1) → VBundle ℝ X)
    (hM : ∀ j, (M j).rank = 1) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    ∃ (U : VBundle ℝ X) (_ : Pack M U) (O : BOrientationSpec.Orientation U)
      (φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2)))
      (z : H (ZMod 2) (TopCat.of X) U.rank) (h : 0 < U.rank),
      U.rank = n+1 ∧ ModTwo U O φ ∧ ReadsTop U rfl h O φ z ∧
      DirectSum.of (H (ZMod 2) (TopCat.of X)) _ z =
        ((List.finRange (n+1)).map fun i => firstReal ν (M i)).prod := by
  letI := (ν.ring (TopCat.of X)).gradedRing
  induction n with
  | zero =>
    obtain ⟨O,φ,z,hφ,hz,eq⟩ := lineImage ν (M 0) (hM 0)
    refine ⟨_,onePack M,O,φ,z,by rw [hM]; decide,hM 0,hφ,hz,?_⟩
    simpa [List.finRange_succ] using eq
  | succ n ih =>
    obtain ⟨U,a,D,g,y,k,rk,hg,hy,ey⟩ := ih (fun i => M i.succ) (fun i => hM _)
    obtain ⟨O,f,x,hf,hx,ex⟩ := lineImage ν (M 0) (hM 0)
    obtain ⟨S⟩ := BOrientation.assembly ((M 0).sum U)
    have l : 0 < ((M 0).sum U).rank := by rw [← ThomSumSpec.rankEq]; omega
    obtain ⟨i,j,z,ord,hz,eq⟩ := binary _ _ O D S f g ν _ k l hx hy
    refine ⟨_,consPack M a,S,_,z,l,by rw [← ThomSumSpec.rankEq,hM,rk]; omega,modTwoSum _ _ _ _ _ hf hg ord,hz,?_⟩
    rw [eq,ex,ey,List.finRange_succ (n := n+1),List.map_cons,List.prod_cons,List.map_map]
    rfl

theorem packedRealPos (hn : 0 < n) [P202.Cellular.CWStructure X] (M : Fin n → VBundle ℝ X)
    (hM : ∀ j, (M j).rank = 1) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    ∃ (U : VBundle ℝ X) (_ : Pack M U) (O : BOrientationSpec.Orientation U)
      (φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2)))
      (z : H (ZMod 2) (TopCat.of X) U.rank) (h : 0 < U.rank),
      U.rank = n ∧ ModTwo U O φ ∧ ReadsTop U rfl h O φ z ∧
      DirectSum.of (H (ZMod 2) (TopCat.of X)) _ z =
        ((List.finRange n).map fun i => firstReal ν (M i)).prod := by
  cases n with
  | zero => omega
  | succ _ => exact packedReal ν M hM

theorem realSplitProduct [P202.Cellular.CWStructure X] (A : VBundle ℝ X)
    (M : Fin A.rank → VBundle ℝ X) (s : LineSplitting A M) (h : 0 < A.rank)
    (O : BOrientationSpec.Orientation A)
    {f : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2))}
    (hf : ModTwo A O f)
    {e : H (ZMod 2) (TopCat.of X) (1*A.rank)}
    (he : ReadsTop A (Nat.one_mul _).symm h O f e) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    DirectSum.of (H (ZMod 2) (TopCat.of X)) _ e =
      ((List.finRange A.rank).map fun i => firstReal ν (M i)).prod := by
  obtain ⟨U,a,D,g,z,k,rk,hg,hz,eq⟩ := packedRealPos ν h M s.rank
  let c (x : X) := ((s.coord x).trans (a.atPoint x)).toContinuousLinearEquiv
  have hc : Continuous fun z : A.Total => (⟨z.1,c z.1 z.2⟩ : U.Total) :=
    a.continuous (fun z : A.Total => z.1) (fun z : A.Total => s.coord z.1 z.2) s.continuous
  have rank : A.rank = U.rank := rk.symm
  have hv := modTwoTransport A O U D hf hg (ContinuousMap.id X) c hc h k rank rfl hz
  rw [idPull] at hv
  obtain ⟨e',he',ee⟩ := recast he
  obtain ⟨z',hz',ez⟩ := recast hv
  rw [← ee,sameImage O f rfl h he' hz',ez,eq]

end JointTopology.Characteristic.TopEuler

end

noncomputable section
namespace JointTopology.Characteristic
open CategoryTheory P202Specs.CupProduct ProjectiveFormula
open scoped DirectSum
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
universe w
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

namespace TopEuler
open Pairing

lemma readsExists {R : Type} [CommRing R] {n : ℕ} (U : VBundle ℝ X)
    (h : U.rank = n) (hr : 0 < U.rank) (O : BOrientationSpec.Orientation U)
    (φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ R)) :
    ∃ e : H R (TopCat.of X) n, ReadsTop U h hr O φ e :=
  isImage_exists φ (EulerSpec.integralEuler U O hr) h hr

section Real
variable (ν : NaturalCohomologyRing.{0,w} (ZMod 2)) (V : VBundle ℝ X)
  (h : 0 < V.rank) (O : BOrientationSpec.Orientation V)
  (φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ (ZMod 2)))

/-- Compute the pullback of the reduction on a CW splitting space. -/
lemma realPullbackProduct (hφ : ModTwo V O φ)
    (e : H (ZMod 2) (TopCat.of X) (1*V.rank))
    (he : ReadsTop V (Nat.one_mul V.rank).symm h O φ e)
    [P202.Cellular.CWStructure Y] (p : C(Y,X)) (M : Fin V.rank → VBundle ℝ Y)
    (s : LineSplitting (V.pullback p) M) :
    letI := (ν.ring (TopCat.of Y)).gradedRing
    DirectSum.of (H (ZMod 2) (TopCat.of Y)) (1*V.rank)
        (hPullback (ZMod 2) (TopCat.ofHom p) (1*V.rank) e) =
      ((List.finRange V.rank).map fun i => firstReal ν (M i)).prod := by
  let A := V.pullback p
  obtain ⟨P⟩ := BOrientation.assembly A
  obtain ⟨g,hg⟩ := realMap A P
  have k : ReadsTop A (Nat.one_mul A.rank).symm h P g
      (hPullback (ZMod 2) (TopCat.ofHom p) (1*V.rank) e) :=
    modTwoTransport A P V O (f := g) (g := φ) hg hφ p
      (fun y => ContinuousLinearEquiv.refl ℝ (V.E (p y))) (Bundles.Operations.lift_cont V p)
      h h (Nat.one_mul A.rank).symm (Nat.one_mul V.rank).symm (v := e) he
  exact realSplitProduct ν A M s h P hg k

lemma realPositive (hφ : ModTwo V O φ) :
    ReadsTop V (Nat.one_mul V.rank).symm h O φ (sw ν V V.rank) := by
  obtain ⟨e,he⟩ := readsExists V (Nat.one_mul V.rank).symm h O φ
  obtain ⟨Y,t,c,p,hp,M,⟨s⟩⟩ := FlagLines.resolve (R := ZMod 2) V FlagSplitting.real.1
  have hs := splitReal ν (V.pullback p) M s
  have prod := realPullbackProduct ν V h O φ hφ e he p M s
  exact descend ν (d := 1) (fun z => z 0) V V (Nat.one_mul V.rank).symm h O φ e he
    p hp (Characteristic.real ν V) M hs prod

end Real
end TopEuler

open TopEuler

/-- The top Stiefel–Whitney class is the canonical mod-two reduction,
including for a nonorientable bundle. -/
theorem topReal : topRealType.{w} := by
  intro ν B _ V
  refine ⟨fun h => zeroClass ν (d := 1) (fun z => z 0) V V h h,?_⟩
  intro h O
  obtain ⟨φ,hφ⟩ := realMap V O
  exact ⟨φ,hφ,realPositive ν V h O φ hφ⟩

end JointTopology.Characteristic
end

noncomputable section
namespace JointTopology.Characteristic
open CategoryTheory P202Specs.CupProduct ProjectiveFormula
open scoped DirectSum
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
universe w
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

namespace TopEuler
open Pairing RealLine
open BOrientationSpec (Orientation)
open P202Specs.LocalOrientation (IsGenerator)

namespace Integral
/-- A choice of representative in ordinary cohomology, with its comparison
to the integral Euler class and its normalization on every complex frame. -/
structure Image (V : VBundle ℂ X) where
  pos : 0 < V.underlyingReal.rank
  O : Orientation V.underlyingReal
  φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ ℤ)
  normalized : ∀ x b, ComplexFrame V (realRank V) x b → ∀ z, LinearSignSpec.Oriented ℤ b 1 z →
    φ.app ⟨x⟩ (O.fiber x z) = (1 : ℤ)
  val : H ℤ (TopCat.of X) V.underlyingReal.rank
  reads : ReadsTop V.underlyingReal rfl pos O φ val

variable {V W : VBundle ℂ X}

def Image.total (a : Image V) : HStar ℤ (TopCat.of X) :=
  DirectSum.of _ V.underlyingReal.rank a.val

lemma Image.rankPos (a : Image V) : 0 < V.rank := by
  have hp := a.pos
  rw [realRank] at hp
  omega

lemma hasImage (V : VBundle ℂ X) (h : 0 < V.rank) : Nonempty (Image V) := by
  have hp : 0 < V.underlyingReal.rank := by rw [realRank]; omega
  obtain ⟨O⟩ := BOrientation.assembly V.underlyingReal
  obtain ⟨φ,hφ⟩ := complexMap V (realRank V) O
  obtain ⟨z,hz⟩ := readsExists V.underlyingReal rfl hp O φ
  exact ⟨⟨hp,O,φ,hφ,z,hz⟩⟩

/-- Two ordinary images over the same base agree if a bundle equivalence
identifies generators on which both coefficient maps take the value one. -/
lemma compareOverId (A B : VBundle ℝ X) (P : Orientation A) (Q : Orientation B)
    (f : P.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ ℤ))
    (g : Q.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ ℤ))
    (e : ∀ x, A.E x ≃L[ℝ] B.E x) (r : A.rank = B.rank)
    (hc : Continuous (fun p : A.Total => (⟨p.1,e p.1 p.2⟩ : B.Total)))
    {h : 0 < A.rank} {k : 0 < B.rank}
    {u : H ℤ (TopCat.of X) A.rank} {v : H ℤ (TopCat.of X) B.rank}
    (hu : ReadsTop A rfl h P f u) (hv : ReadsTop B rfl k Q g v)
    (gen : ∀ x, ∃ z : BOrientationSpec.H A x, IsGenerator ℤ z ∧
      f.app ⟨x⟩ (P.fiber x z) = (1 : ℤ) ∧
      g.app ⟨x⟩ (Q.fiber x (ThomClassSpec.homologyMap A B (ContinuousMap.id X) e r x z)) = (1 : ℤ)) :
    DirectSum.of (H ℤ (TopCat.of X)) A.rank u = DirectSum.of _ B.rank v := by
  have hp : ReadsTop A r h P f (hPullback ℤ (TopCat.ofHom (ContinuousMap.id X)) B.rank v) := by
    refine image_of_bundle_map A P B Q f g (ContinuousMap.id X) e hc h k r rfl ?_ (v := v) hv
    intro x a
    obtain ⟨z,hz,hf,hg⟩ := gen x
    let F := ThomClass.forward A B (ContinuousMap.id X) e r x
    rw [← ThomClass.forward_eq] at hg ⊢
    exact DFunLike.congr_fun (BundleOrientation.ext_gen hz
      (f := (f.app ⟨x⟩).hom.comp (P.fiber x).toLinearMap)
      (g := (g.app ⟨x⟩).hom.comp (F.trans (Q.fiber x)).toLinearMap)
      (hf.trans hg.symm)) a
  rw [idPull] at hp
  obtain ⟨z,hz,ez⟩ := recast hp
  rw [sameImage P f rfl h hu hz,ez]

variable (ν : NaturalCohomologyRing.{0,w} ℤ)

/-- The orientation in a complex direct sum is the ordered product
orientation. Compare the twisted sum with the realification of the sum
on the shuffle of the two positive frame chains. -/
theorem multiply (a : Image V) (b : Image W) (c : Image (V.sum W)) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    c.total = a.total * b.total := by
  let A := V.underlyingReal
  let B := W.underlyingReal
  let S := A.sum B
  let C := (V.sum W).underlyingReal
  obtain ⟨e,r,_,hc,cross⟩ := complexCross V W a.rankPos b.rankPos
  obtain ⟨P⟩ := BOrientation.assembly S
  have l : 0 < S.rank := lt_of_lt_of_eq c.pos r.symm
  obtain ⟨i,j,z,ord,hz,eq⟩ := binary A B a.O b.O P a.φ b.φ ν a.pos b.pos l a.reads b.reads
  refine Eq.trans (Eq.symm ?_) eq
  refine compareOverId S C P c.O (sumMap A B a.O b.O P a.φ b.φ j) c.φ e r hc hz c.reads ?_
  intro x
  let v := orderedFrame V (realRank V) x x (BOrientation.mem A x)
  let w := orderedFrame W (realRank W) x x (BOrientation.mem B x)
  have pv : ComplexFrame V (realRank V) x v := orderedPositive V (realRank V) x x _
  have pw : ComplexFrame W (realRank W) x w := orderedPositive W (realRank W) x x _
  obtain ⟨y,hy,_,ey⟩ := ord x _ _ _ _ (ThomSum.frameRep A x v) (ThomSum.frameRep B x w)
  obtain ⟨d,pd,hd⟩ := cross (realRank V) (realRank W) (realRank (V.sum W)) x v w pv pw
    DiskProduct.radial y hy
  refine ⟨y,crossGenerator A B x v w y hy,?_,c.normalized x d pd _ hd⟩
  refine (sumMap_apply A B a.O b.O P a.φ b.φ j x _ _ y ey).trans ?_
  exact (congrArg₂ (fun t u : ℤ => t*u)
    (a.normalized x v pv _ (BOrientation.oriented A v))
    (b.normalized x w pw _ (BOrientation.oriented B w))).trans (one_mul _)

lemma Image.lift_eq (a : Image V) {n : ℕ} {r : V.underlyingReal.rank = n}
    {v : H ℤ (TopCat.of X) n} (hv : ReadsTop V.underlyingReal r a.pos a.O a.φ v) :
    a.total = DirectSum.of (H ℤ (TopCat.of X)) n v := by
  obtain ⟨z,hz,ez⟩ := recast hv
  unfold Image.total
  rw [sameImage a.O a.φ rfl a.pos a.reads hz,ez]

def first (M : VBundle ℂ X) : HStar ℤ (TopCat.of X) :=
  DirectSum.of _ (2*1) (chern ν M 1)

/-- The Hermitian identification with the dual reverses orientation on
a line. Its minus sign agrees with the sign in the monic relation. -/
theorem onComplexLine [P202.Cellular.CWStructure X] (a : Image V) (h : V.rank = 1) :
    a.total = first ν V := by
  obtain ⟨m⟩ := FlagLines.metric V
  have r : V.underlyingReal.rank = 2 := by rw [realRank,h]
  obtain ⟨v,hv⟩ := readsExists V.underlyingReal r a.pos a.O a.φ
  obtain ⟨u,hu,inj,eq⟩ := onLine ν (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1)
    V h (ProjectiveFormula.complex X V) (Characteristic.complex ν V)
  have hc := MetricDual.eulerPullback V h m (realRank V) r a.pos a.O a.φ a.normalized
    v hv u hu (project V) (fun _ => rfl)
  have ev : v = chern ν V 1 := inj 2 (hc.trans eq.symm)
  exact (a.lift_eq hv).trans (congrArg (DirectSum.of (H ℤ (TopCat.of X)) 2) ev)

variable {n : ℕ}

lemma sumRank (V W : VBundle ℂ X) : (V.sum W).rank = V.rank + W.rank :=
  Module.finrank_prod

theorem packedSucc [P202.Cellular.CWStructure X] (M : Fin (n+1) → VBundle ℂ X)
    (hM : ∀ j, (M j).rank = 1) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    ∃ (U : VBundle ℂ X) (_ : Pack M U) (a : Image U),
      U.rank = n+1 ∧ a.total =
        ((List.finRange (n+1)).map fun i => first ν (M i)).prod := by
  letI := (ν.ring (TopCat.of X)).gradedRing
  induction n with
  | zero =>
    obtain ⟨a⟩ := hasImage (M 0) (by rw [hM]; decide)
    refine ⟨_,onePack M,a,hM 0,?_⟩
    simpa [List.finRange_succ] using onComplexLine ν a (hM 0)
  | succ n ih =>
    obtain ⟨U,s,b,hU,eb⟩ := ih (fun i => M i.succ) (fun i => hM _)
    obtain ⟨a⟩ := hasImage (M 0) (by rw [hM]; decide)
    have hr : ((M 0).sum U).rank = n+1+1 := by rw [sumRank,hM,hU]; omega
    obtain ⟨c⟩ := hasImage ((M 0).sum U) (by omega)
    refine ⟨_,consPack M s,c,hr,?_⟩
    rw [multiply ν a b c,onComplexLine ν a (hM 0),eb,
      List.finRange_succ (n := n+1),List.map_cons,List.prod_cons,List.map_map]
    rfl

lemma packed [P202.Cellular.CWStructure X] (hn : 0 < n) (M : Fin n → VBundle ℂ X)
    (hM : ∀ j, (M j).rank = 1) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    ∃ (U : VBundle ℂ X) (_ : Pack M U) (a : Image U),
      U.rank = n ∧ a.total = ((List.finRange n).map fun i => first ν (M i)).prod := by
  cases n with
  | zero => omega
  | succ _ => exact packedSucc ν M hM

/-- The continuous coordinates in a splitting transport the normalized
Euler class from the ordered sum to the original bundle. -/
theorem splitProduct [P202.Cellular.CWStructure X] (a : Image V)
    (M : Fin V.rank → VBundle ℂ X) (s : LineSplitting V M) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    a.total = ((List.finRange V.rank).map fun i => first ν (M i)).prod := by
  obtain ⟨U,t,b,r,prod⟩ := packed ν a.rankPos M s.rank
  let c (x : X) := (s.coord x).trans (t.atPoint x)
  have hc : Continuous (fun z : V.Total => (⟨z.1,c z.1 z.2⟩ : U.Total)) :=
    t.continuous (fun z : V.Total => z.1) (fun z : V.Total => s.coord z.1 z.2) s.continuous
  have hr : V.underlyingReal.rank = U.underlyingReal.rank := by rw [realRank,realRank,r]
  have hv := ComplexTransport.transport V U (realRank V) (realRank U) a.O b.O a.φ b.φ
    a.normalized b.normalized (ContinuousMap.id X) c hc a.pos b.pos hr rfl b.val b.reads
  rw [idPull] at hv
  exact (a.lift_eq hv).trans prod

variable (V : VBundle ℂ X) (h : 0 < V.underlyingReal.rank)
    (O : Orientation V.underlyingReal)
    (φ : O.system ⟶ LocalSystems.constant (TopCat.of X) (ModuleCat.of ℤ ℤ))
    (hφ : ∀ x b, ComplexFrame V (realRank V) x b → ∀ z, LinearSignSpec.Oriented ℤ b 1 z →
      φ.app ⟨x⟩ (O.fiber x z) = (1 : ℤ))

include hφ in
lemma pullbackProduct (e : H ℤ (TopCat.of X) (2*V.rank))
    (he : ReadsTop V.underlyingReal (realRank V) h O φ e)
    [P202.Cellular.CWStructure Y] (p : C(Y,X)) (M : Fin V.rank → VBundle ℂ Y)
    (s : LineSplitting (V.pullback p) M) :
    letI := (ν.ring (TopCat.of Y)).gradedRing
    DirectSum.of (H ℤ (TopCat.of Y)) (2*V.rank)
        (hPullback ℤ (TopCat.ofHom p) (2*V.rank) e) =
      ((List.finRange V.rank).map fun i => first ν (M i)).prod := by
  let A := V.pullback p
  have hr : 0 < V.rank := by have := realRank V; omega
  obtain ⟨a⟩ := hasImage A hr
  have hv := ComplexTransport.transport A V (realRank A) (realRank V) a.O O a.φ φ
    a.normalized hφ p (fun y => LinearEquiv.refl ℂ (V.E (p y))) (Bundles.Operations.lift_cont V p)
    a.pos h (realRank A) (realRank V) e he
  exact (a.lift_eq hv).symm.trans (splitProduct ν a M s)

include hφ in
lemma positive : ReadsTop V.underlyingReal (realRank V) h O φ (chern ν V V.rank) := by
  obtain ⟨e,he⟩ := readsExists V.underlyingReal (realRank V) h O φ
  obtain ⟨Y,t,c,p,hp,M,⟨s⟩⟩ := FlagLines.resolve V (FlagSplitting.complex ℤ).1
  have hs := splitComplex ν (V.pullback p) M s
  have prod := pullbackProduct ν V h O φ hφ e he p M s
  exact descend ν (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1)
    V V.underlyingReal (realRank V) h O φ e he p hp (Characteristic.complex ν V) M hs prod

end Integral
end TopEuler

open TopEuler

/-- The top Chern class is the integral Euler class for the complex
orientation, with the canonical unit in rank zero. -/
theorem topComplex : topComplexType.{w} := by
  intro ν B _ W
  refine ⟨realRank W,?_,?_⟩
  · intro k
    exact zeroClass ν (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1)
      W W.underlyingReal (by rw [realRank,k]) k
  · intro h O
    obtain ⟨φ,hφ⟩ := complexMap W (realRank W) O
    exact ⟨φ,hφ,Integral.positive ν W h O φ hφ⟩

end JointTopology.Characteristic
end
