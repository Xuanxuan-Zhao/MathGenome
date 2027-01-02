import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Thom
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedThomCycles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

noncomputable section
open IndexGeometry.TOP05 P202Specs.SingularChains P202Specs.CupProduct
open scoped Classical Topology
namespace IndexGeometry.TOP08.FixedThomCycles
open NormalSpec FixedCollapseSpec PDSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : TopCat.{0}}

theorem empty_base [IsEmpty X] (A : Oriented X) (j k : ℕ) :
    ∃ a, ThomCocycle A j k a :=
  ⟨0, map_zero _, fun _ _ => rfl, fun x => isEmptyElim x⟩

def extend {n : ℕ} (f : Simplex X n → ℤ) : Cochain ℤ X n :=
  Finsupp.llift ℤ ℤ ℤ _ f

lemma extend_single {n : ℕ} (f : Simplex X n → ℤ) (s : Simplex X n) :
    extend f (Finsupp.single s 1) = f s :=
  congrFun ((Finsupp.llift ℤ ℤ ℤ _).symm_apply_apply f) s

lemma closed_extend {n : ℕ} (f : Simplex X n → ℤ)
    (h : ∀ s : Simplex X (n+1), ∑ i : Fin (n+2), (-1 : ℤ)^i.val * f (face i s) = 0) :
    delta ℤ X n (extend f) = 0 := by
  apply (Finsupp.llift ℤ ℤ ℤ _).symm.injective
  funext s
  change extend f (boundary ℤ ℤ X n (Finsupp.single s 1)) = 0
  rw [P202.SingularChains.boundary_single, map_sum]
  simpa only [map_smul, extend_single, smul_eq_mul] using h s

private def flag {Y : Type} [TopologicalSpace Y] {D : JointTopology.VBundle ℝ Y}
    (o : PlaneBundle.FrameOrientation D) (y : Y) : Bool :=
  o.sign y ⟨y,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩

private lemma flag_continuous {Y : Type} [TopologicalSpace Y] {D : JointTopology.VBundle ℝ Y}
    (o : PlaneBundle.FrameOrientation D) (h : D.rank = 0) : Continuous (flag o) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have c : ContinuousOn (flag o) (PlaneBundle.chart D y).baseSet := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (o.sign y).continuous.congr
    intro z
    apply (o.compatible y z.val z.val z.property
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)).mpr
    rw [LinearMap.det_eq_one_of_finrank_eq_zero h]
    exact zero_lt_one
  exact c.continuousAt ((PlaneBundle.chart D y).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ _))

private def token (A : Oriented X) (x : X) : Bool :=
  flag (A.orientation _) ⟨x,rfl⟩

private lemma token_continuous (A : Oriented X) (h : ∀ x, A.bundle.rank x = 0) :
    Continuous (token A) := by
  let l : X → Level A.bundle.rank 0 := fun x => ⟨x,h x⟩
  apply ((flag_continuous (A.orientation 0) (A.bundle.dimension 0)).comp
    (show Continuous l from continuous_id.subtype_mk _)).congr
  intro x
  suffices ∀ n (e : A.bundle.rank x = n), flag (A.orientation n) ⟨x,e⟩ = token A x from
    this 0 (h x)
  rintro _ rfl
  rfl

private def pointValue (g : X → Bool) (s : Simplex X 0) : ℤ :=
  if g (simplexEquiv X 0 s (Convexity.StdSimplex.single 0)) then 1 else -1

private lemma point_closed (g : X → Bool) (hg : Continuous g) :
    delta ℤ X 0 (extend (pointValue g)) = 0 := by
  apply closed_extend
  intro s
  have hc := (IsLocallyConstant.iff_continuous _).mpr
    (hg.comp (simplexEquiv X 1 s).continuous)
  have eq : pointValue g (face 0 s) = pointValue g (face 1 s) := by
    unfold pointValue
    rw [P202.SingularChains.simplexEquiv_face, P202.SingularChains.simplexEquiv_face]
    simp only [ContinuousMap.comp_apply]
    have he : ∀ a b, g (simplexEquiv X 1 s a) = g (simplexEquiv X 1 s b) := hc.apply_eq_of_preconnectedSpace
    exact congrArg (fun b : Bool => if b then (1 : ℤ) else -1) (he _ _)
  simp [Fin.sum_univ_two, eq]

theorem rank_zero (A : Oriented X) (j : ℕ) (h : ∀ x, A.bundle.rank x + j = 0) :
    ∃ a, ThomCocycle A j 0 a := by
  have hr (x : X) : A.bundle.rank x = 0 := Nat.eq_zero_of_add_eq_zero_right (h x)
  have hd (x : X) : (A.bundle.part (A.bundle.rank x)).rank + j = 0 := by
    rw [A.bundle.dimension, h]
  let D := stabilized A j
  let g : TotalCat A j → Bool := token A ∘ D.proj
  refine ⟨extend (pointValue g), point_closed g
    ((token_continuous A hr).comp (Transport.proj_cont D)), ?_, ?_⟩
  · intro s hs
    let z := simplexEquiv _ _ s (Convexity.StdSimplex.single 0)
    let x := D.proj z
    let b := (blockFrame A j x).reindex (finSumFinEquiv.trans (finCongr (hd x)))
    have hz : D.vector z = 0 := by
      apply b.repr.injective
      ext i
      exact Fin.elim0 i
    exact False.elim (hs (Convexity.StdSimplex.single 0)
      ⟨x, (congrArg (D.point x) hz.symm).trans (Transport.point_vector D z)⟩)
  · intro x
    let c := ContinuousMap.const (Convexity.StdSimplex ℝ (Fin 1))
      (D.point x 0 : TotalCat A j)
    refine ⟨hd x, (simplexEquiv _ _).symm c, ?_, ?_⟩
    · intro t
      simp only [Equiv.apply_symm_apply, Fintype.sum_empty]
      rfl
    · rw [extend_single]
      unfold pointValue
      rw [Equiv.apply_symm_apply]
      change (↑(if token A x then 1 else -1 : ℤ) : ℝ) =
        (if token A x then (1 : ℝ) else -1)
      split <;> norm_num

open CategoryTheory
open Top03Specs.LocalSingular (postcompose)
open JointTopology JointTopology.BundleOrientationSpec

lemma constant_closed (P : P202Specs.RelativeSingularChains.Pair.{0}) (k : ℕ)
    (u : ThomSpec.cycles ℤ P (constLine ℤ P.space) k)
    (f : X ⟶ P.space) :
    delta ℤ X k (extend (fun s => u.val.val (postcompose f s))) = 0 := by
  apply closed_extend
  intro s
  have e : LocalSystems.coboundary (constLine ℤ P.space) k u.val.val (postcompose f s) = 0 :=
    congrFun (congrArg Subtype.val (show LocalSystems.relativeCoboundary P
      (constLine ℤ P.space) k u.val = 0 from u.property)) (postcompose f s)
  unfold LocalSystems.coboundary at e
  rw [LinearMap.pi_apply, LinearMap.sum_apply] at e
  exact e

lemma stabilized_rank (A : Oriented X) (j : ℕ) (x : X) :
    (stabilized A j).rank x = A.bundle.rank x + j := by
  let D := stabilized A j
  let y : Level D.rank (D.rank x) := ⟨x,rfl⟩
  let V := D.part (D.rank x)
  have e : Module.finrank ℝ (D.Fiber x) = D.rank x :=
    (VectorBundle.continuousLinearEquivAt ℝ V.F V.E y).toLinearEquiv.finrank_eq.trans
      (D.dimension _)
  refine e.symm.trans ((Module.finrank_eq_card_basis (blockFrame A j x)).trans ?_)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact congrArg (· + j) (A.bundle.dimension _)

variable (A : Oriented X) (j k : ℕ)

theorem levelRank (x : X) (hr : ∀ y, A.bundle.rank y + j = k) :
    (stabilized A j).rank x = k := (stabilized_rank A j x).trans (hr x)

def ordered (x : X) (hr : ∀ y, A.bundle.rank y + j = k) :
    Module.Basis (Fin k) ℝ ((stabilized A j).Fiber x) :=
  (blockFrame A j x).reindex (finSumFinEquiv.trans (finCongr
    (show (A.bundle.part (A.bundle.rank x)).rank + j = k by
      rw [A.bundle.dimension, hr])))

section
open JointTopology.BOrientationSpec JointTopology.ThomSpec JointTopology.ThomClassSpec
open JointTopology.ThomClass JointTopology.BundleOrientation
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open private integralLine change from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Thom
set_option maxHeartbeats 450000
variable {Y : Type} [TopologicalSpace Y] (V : VBundle ℝ Y)

/-- Evaluation data in the unlifted fiber coordinates. -/
def FiberValue (x : Y) (s : Simplex (localPair (V.E x) 0).space V.rank)
    (v : H V x) : Prop :=
  ∃ z : kerAt (localPair (V.E x) 0) V.rank,
    coords _ V.rank z.val = Submodule.Quotient.mk (Finsupp.single s 1) ∧
    cycleValue (ordinary ℤ ℤ (localPair (V.E x) 0)) V.rank z = v

private lemma test_eval (O : BOrientationSpec.Orientation V) (e : Lift V)
    (he : ∀ x, LiftCompatible V x (e x)) (a : ThomSumSpec.Z V O)
    (ha : ThomSumSpec.Thom V O a) (g : ∀ x, H V x) :
    ∀ x s (r : ℤ), FiberValue V x s (r • g x) →
      a.val.val (postcompose (fiberIn V x).map (raiseSimplex V x V.rank s)) =
        image V O ℤ x (r • g x) := by
  rintro x s r ⟨z,hz,hv⟩
  obtain ⟨w,hw,hwv⟩ := he x z (Finsupp.single s 1) hz
  rw [Finsupp.mapDomain_single] at hw
  have ew := (coords (fiberPair V x) V.rank).injective
    (hw.trans (coords_project _ _ _).symm)
  have test := (fiberTest_iff V O e x a.val).mp
    ((normalized_iff V O e a).mp (ha e he) x) w
  rw [ew, functional_single, ← hwv, LinearEquiv.symm_apply_apply, hv] at test
  exact test


private lemma convert_cycle (O : BOrientationSpec.Orientation V)
    (a : ThomSumSpec.Z V O) (i : constLine ℤ Y ≅ line V O ℤ) :
    ∃ u : ThomSpec.cycles ℤ (punctured V) (constLine ℤ V.Total) V.rank,
      ∀ s, u.val.val s = i.inv.app ⟨(Top03Specs.LocalSingular.vertex s 0).1⟩ (a.val.val s) := by
  let l : coeff V O ≅ constLine ℤ V.Total :=
    Functor.isoWhiskerLeft (FundamentalGroupoid.map (ThomSpec.projection V).hom) i.symm
  exact ⟨ThomIso.onCycles (𝟙 (punctured V)) (change (punctured V) l) _ a,fun _ => rfl⟩

private lemma read_signed (O : BOrientationSpec.Orientation V)
    (i : constLine ℤ Y ≅ line V O ℤ) (x : Y) (g : H V x)
    (hi : i.hom.app ⟨x⟩ (1 : ℤ) = image V O ℤ x g) (r : ℤ) :
    i.inv.app ⟨x⟩ (image V O ℤ x (r • g)) = r := by
  rw [image_smul, ← hi, map_zsmul]
  exact (congrArg (fun z : ℤ => r • z) (Iso.hom_inv_id_apply (i.app ⟨x⟩) (1 : ℤ))).trans (mul_one r)

theorem cycle_of_choice (hp : 0 < V.rank) (g : ∀ x, H V x) (hg : LocalChoice V g) :
    ∃ u : ThomSpec.cycles ℤ (punctured V) (constLine ℤ V.Total) V.rank,
      ∀ x s (r : ℤ), FiberValue V x s (r • g x) →
        u.val.val (postcompose (fiberIn V x).map (raiseSimplex V x V.rank s)) = r := by
  obtain ⟨⟨O⟩,ho⟩ := OrdinaryThom.positiveRank V hp
  obtain ⟨e,a,he,ha,_⟩ := ho O
  obtain ⟨t,ht⟩ := (BundleOrientation.orientation V O g hg).2
  let i := integralLine V O t
  obtain ⟨u,hu⟩ := convert_cycle V O a i
  refine ⟨u,?_⟩
  intro x s r hv
  have hi : i.hom.app ⟨x⟩ (1 : ℤ) = image V O ℤ x (g x) :=
    congrArg (EulerSpec.scalarMap ℤ _) (ht x)
  exact (hu _).trans ((congrArg (fun v => i.inv.app ⟨x⟩ v)
    (test_eval V O e he a ha g x s r hv)).trans (read_signed V O i x _ hi r))

lemma fiberValue_of_represents (x : Y) (s : Simplex (localPair (V.E x) 0).space V.rank)
    (a : H V x)
    (ha : DiskSpec.Represents ℤ (localPair (V.E x) 0) (Finsupp.single s 1) a) :
    FiberValue V x s a := by
  obtain ⟨ha,rfl⟩ := ha
  let P := localPair (V.E x) 0
  let K := ordinary ℤ ℤ P
  let i : ℤ := V.rank
  let v := DiskSpec.rel ℤ P (Finsupp.single s 1)
  let c := K.cyclesMk v (i-1) ((ComplexShape.down ℤ).next_eq' (by simp [i])) ha
  let z := (K.sc i).moduleCatCyclesIso.hom c
  have hc : abstractCycle K i z = c := (K.sc i).moduleCatCyclesIso.hom_inv_id_apply c
  refine ⟨z,?_,?_⟩
  · rw [← abstract_val, hc]
    exact (congrArg (coords P V.rank) (show K.iCycles i c = v from K.i_cyclesMk _ _ _ _)).trans (coords_project _ _ _)
  · rw [← abstract_class, hc]
    rfl

def SignedChoice (k : ℕ) (e : V.rank = k) (b : ∀ y, Module.Basis (Fin k) ℝ (V.E y)) (r : Y → ℤ) :=
  ∃ g : ∀ x, H V x, LocalChoice V g ∧ ∀ x,
    ∃ s : Simplex (localPair (V.E x) 0).space V.rank,
      (∀ t, simplexEquiv _ _ s t = ∑ i, center V.rank t i •
        (b x) (Fin.cast e i)) ∧
      DiskSpec.Represents ℤ (localPair (V.E x) 0) (Finsupp.single s 1) (r x • g x)

theorem level_normalized (k : ℕ) (e : V.rank = k) (hp : 0 < k)
    (b : ∀ y, Module.Basis (Fin k) ℝ (V.E y)) (r : Y → ℤ)
    (hc : SignedChoice V k e b r) :
    ∃ u : ThomSpec.cycles ℤ (punctured V) (constLine ℤ V.Total) k, ∀ x,
      ∃ s : Simplex (TopCat.of V.Total) k,
        (∀ t, simplexEquiv _ _ s t = ⟨x, ∑ i, center k t i • b x i⟩) ∧
        u.val.val s = r x := by
  subst k
  obtain ⟨g,hg,hv⟩ := hc
  obtain ⟨u,hu⟩ := cycle_of_choice V hp g hg
  refine ⟨u, fun x => ?_⟩
  obtain ⟨s,hs,hr⟩ := hv x
  refine ⟨_, ?_, hu x s _ (fiberValue_of_represents V x s _ hr)⟩
  intro t
  exact congrArg (fun v : V.E x => (⟨x,v⟩ : V.Total)) (hs t)

end

def signInt (x : X) : ℤ := if token A x then 1 else -1

lemma signInt_cast (x : X) : (signInt A x : ℝ) = chartSign A x := by
  change (↑(if token A x then 1 else -1 : ℤ) : ℝ) =
    (if token A x then (1 : ℝ) else -1)
  split <;> norm_num

end IndexGeometry.TOP08.FixedThomCycles
end
noncomputable section
open CategoryTheory HomologicalComplex JointTopology JointTopology.DiskSpec
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open scoped Classical
namespace IndexGeometry.TOP08.FixedThomCycles
open FixedCollapseSpec
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000
open private normalizeMap norm_retract stretchHomotopy from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

variable {n : ℕ}
private abbrev Δ (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))
private def mid (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
private lemma mid_pos (n : ℕ) : 0 < mid n := by unfold mid; positivity

private def vec (t : Δ n) : E n := WithLp.toLp 2 (center n t)
private lemma vec_cont (n : ℕ) : Continuous (vec (n := n)) := by
  have h := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_pi fun i => ((continuous_apply i.succ).comp h).sub continuous_const)

private def expand (v : E n) : Fin (n+1) → ℝ := Fin.cons (-∑ i, v i) v

private lemma weight_eq (t : Δ n) (i : Fin (n+1)) :
    t.weights i = mid n + expand (vec t) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have ht : ∑ i, t.weights i = 1 := by
      rw [← Finsupp.sum_fintype t.weights (fun _ r => r) (by simp)]
      exact t.total
    rw [Fin.sum_univ_succ] at ht
    have e : ∑ j, vec t j = (∑ j : Fin n, t.weights j.succ) - (n : ℝ) * mid n := by
      change ∑ j : Fin n, (t.weights j.succ - mid n) = _
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [expand, Fin.cons_zero, e]
    have hh : ((n : ℝ)+1) * mid n = 1 := by unfold mid; field_simp
    linarith
  · rw [expand, Fin.cons_succ]
    exact (add_sub_cancel _ _).symm

private lemma vec_ne (t : (simplexPair n).sub) : vec t.val ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := t.property
  rw [weight_eq, h] at hi
  have e : expand (0 : E n) i = 0 := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [expand]
  rw [e,add_zero] at hi
  exact (mid_pos n).ne' hi

def central (n : ℕ) : simplexPair n ⟶ punctured n where
  map := TopCat.ofHom ⟨vec,vec_cont n⟩
  mapsTo := fun t ht => vec_ne ⟨t,ht⟩

private lemma ray_le (t u : (simplexPair n).sub) (r : ℝ) (hr : 0 < r)
    (e : vec t.val = r • vec u.val) : r ≤ 1 := by
  obtain ⟨i,hi⟩ := u.property
  have he : expand (vec t.val) i = r * expand (vec u.val) i := by
    rw [e]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [expand, Finset.mul_sum]
  have ht := t.val.nonneg i
  change 0 ≤ t.val.weights i at ht
  rw [weight_eq, he] at ht
  rw [weight_eq] at hi
  exact le_of_mul_le_mul_right (by nlinarith) (mid_pos n)

private lemma ray_exists (v : E n) (hv : v ≠ 0) :
    ∃ t : (simplexPair n).sub, ∃ r : ℝ, 0 < r ∧ vec t.val = r • v := by
  let u := expand v
  have hu : ∑ i, u i = 0 := by simp [Fin.sum_univ_succ,u,expand]
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  have hn : u i < 0 := by
    by_contra! hp
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => hp.trans (hi j hj))).mp hu
    apply hv
    ext j
    simpa [u,expand] using hh j.succ (Finset.mem_univ _)
  let r := mid n / (-u i)
  have hr : 0 < r := div_pos (mid_pos _) (neg_pos.mpr hn)
  have he : mid n + r * u i = 0 := by
    unfold r
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hn.ne,add_neg_cancel]
  let t : Δ n := {
    weights := Finsupp.equivFunOnFinite.symm (fun j => mid n + r * u j)
    nonneg := by
      intro j
      change 0 ≤ mid n + r * u j
      linarith [mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) hr.le]
    total := by
      rw [Finsupp.sum_fintype _ (fun _ x => x) (by simp)]
      change ∑ j, (mid n + r * u j) = 1
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hu,mul_zero,add_zero,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      unfold mid
      field_simp }
  refine ⟨⟨t,i,he⟩,r,hr,?_⟩
  ext j
  change mid n + r * u j.succ - mid n = r * v j
  simp [u,expand]


private lemma angular_bij (n : ℕ) :
    Function.Bijective ((central n).restrict ≫ normalizeMap n) := by
  constructor
  · intro t u h
    have e : ‖vec t.val‖⁻¹ • vec t.val = ‖vec u.val‖⁻¹ • vec u.val :=
      congrArg (fun z : (diskPair n).sub => z.val.val) h
    have aux (a b : (simplexPair n).sub)
        (hab : ‖vec a.val‖⁻¹ • vec a.val = ‖vec b.val‖⁻¹ • vec b.val) :
        ‖vec a.val‖ ≤ ‖vec b.val‖ := by
      have ha := norm_pos_iff.mpr (vec_ne a)
      have hb := norm_pos_iff.mpr (vec_ne b)
      apply (div_le_one hb).mp
      apply ray_le a b _ (div_pos ha hb)
      rw [div_eq_mul_inv,mul_smul,←hab,smul_inv_smul₀ ha.ne']
    rw [le_antisymm (aux t u e) (aux u t e.symm)] at e
    have et := congrArg (fun z : E n => ‖vec u.val‖ • z) e
    simp only [smul_inv_smul₀ (norm_ne_zero_iff.mpr (vec_ne u))] at et
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext i
    rw [weight_eq,weight_eq,et]
  · intro y
    have h : ‖y.val.val‖ = 1 := y.property
    obtain ⟨t,r,hr,he⟩ := ray_exists y.val.val (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))
    refine ⟨t,Subtype.ext (Subtype.ext ?_)⟩
    change ‖vec t.val‖⁻¹ • vec t.val = y.val.val
    rw [he,norm_smul,Real.norm_of_nonneg hr.le,h,mul_one,inv_smul_smul₀ hr.ne']

private lemma angular_iso (n : ℕ) : IsIso ((central n).restrict ≫ normalizeMap n) := by
  have hc : IsClosed (simplexPair n).subspace := by
    change IsClosed {t : Δ n | ∃ i, t.weights i = 0}
    rw [Set.ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro i
    exact isClosed_eq ((continuous_apply i).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous) continuous_const
  have : CompactSpace (simplexPair n).space := inferInstanceAs (CompactSpace (Δ n))
  have : T2Space (diskPair n).sub := inferInstanceAs (T2Space {x : P202.Cellular.Disk n // ‖x.val‖ = 1})
  let : CompactSpace (simplexPair n).sub := isCompact_iff_compactSpace.mp hc.isCompact
  let f := (central n).restrict ≫ normalizeMap n
  let e := Equiv.ofBijective f (angular_bij n)
  let a := Continuous.homeoOfEquivCompactToT2 (f := e) f.hom.continuous
  exact (TopCat.isoOfHomeo (X := (simplexPair n).sub) (Y := (diskPair n).sub) a).isIso_hom

/-- Radial projection is a homeomorphism on the boundary. Both ambient spaces are contractible. -/
theorem central_quasi (n : ℕ) :
    QuasiIso (relativeMap (ordinaryFunctor ℤ ℤ) (central n)) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply P202.LocalOrientation.relative_isIso_of_homology_isIso ℤ ℤ (central n)
  · intro k
    have h : TopCat.Homotopy ((intoLocal n).restrict ≫ normalizeMap n) (𝟙 _) := by
      rw [norm_retract]
      exact ContinuousMap.Homotopy.refl _
    let F := homologyFunctor ℤ ℤ k
    have : IsIso (F.map (normalizeMap n)) :=
      (P202.PrismHomotopy.homologyIso ℤ ℤ _ _ (stretchHomotopy n) h k).1
    have := angular_iso n
    have : IsIso (F.map (central n).restrict ≫ F.map (normalizeMap n)) := by
      rw [← F.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (F.map (normalizeMap n))
  · intro k
    let := P202.SpheresDisks.simplex_contractible n
    obtain ⟨t,⟨H⟩⟩ := id_nullhomotopic (simplex n)
    let g : (punctured n).space ⟶ simplex n := TopCat.ofHom (ContinuousMap.const _ t)
    have cv : Continuous (fun z : unitInterval × E n => (1 - (z.1 : ℝ)) • vec t + (z.1 : ℝ) • z.2) := by
      have hc : Continuous (fun z : unitInterval × E n => (z.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub hc).smul continuous_const).add (hc.smul continuous_snd)
    have G : TopCat.Homotopy (g ≫ (central n).map) (𝟙 _) := {
      toFun := fun z : unitInterval × E n => (1 - (z.1 : ℝ)) • vec t + (z.1 : ℝ) • z.2
      continuous_toFun := cv
      map_zero_left := by intro x; change _ = vec t; simp
      map_one_left := by intro x; change _ = x; simp }
    exact (P202.PrismHomotopy.homologyIso ℤ ℤ (central n).map g H.symm G k).1

open P202Specs.LocalOrientation LinearSignSpec
def standardSimplex (n : ℕ) := Top03Specs.LocalSingular.postcompose (central n).map (affineSimplex n)

theorem central_fundamental (n : ℕ) :
    Fundamental ℤ (punctured n) (Finsupp.single (standardSimplex n) 1) := by
  obtain ⟨hz,e,he⟩ := P202.SpheresDisks.simplexGenerator ℤ ℤ n
  have h : Fundamental ℤ (simplexPair n) (affineChain ℤ n 1) := by
    refine ⟨classOf ℤ _ _ _ (hz 1), ⟨hz 1,rfl⟩, ?_⟩
    unfold IsGenerator
    apply (Function.Bijective.of_comp_iff' e.bijective _).mp
    simp only [Function.comp_def, map_smul, he, smul_eq_mul, mul_one]
    exact Function.bijective_id
  have eq : DiskSpec.push ℤ (central n) (affineChain ℤ n 1) =
      Finsupp.single (standardSimplex n) 1 :=
    P202.SingularChains.chainMap_single ℤ ℤ (central n).map n (affineSimplex n) 1
  rw [← eq]
  exact DiskProduct.fundamental_push ℤ _ (central_quasi n) h

open BOrientationSpec
variable {Y : Type} [TopologicalSpace Y] (V : VBundle ℝ Y)

def linearFrame (x : Y) (b : Module.Basis (Fin V.rank) ℝ (V.E x)) : Frame V x :=
  (EuclideanSpace.equiv (Fin V.rank) ℝ).trans b.equivFun.symm.toContinuousLinearEquiv

/-- The difference from the cubical orientation convention is a single unit for the whole rank. -/
theorem affine_sign :
    ∃ ε : ℤˣ, ∀ (x : Y) (b : Module.Basis (Fin V.rank) ℝ (V.E x)),
      ∃ s : Simplex (localPair (V.E x) 0).space V.rank,
        (∀ t, simplexEquiv _ _ s t = ∑ i, center V.rank t i • b i) ∧
        Represents ℤ (localPair (V.E x) 0) (Finsupp.single s 1)
          (ε.val • BOrientation.gen V (linearFrame V x b)) := by
  let I := ContinuousLinearEquiv.refl ℝ (E V.rank)
  obtain ⟨c,⟨ho,hg⟩,_⟩ := DLinearSign.generators ℤ V.rank _ I 1
  obtain ⟨d,hd,hg'⟩ := central_fundamental V.rank
  obtain ⟨ε,hε⟩ : ∃ ε : ℤˣ, d = ε.val • c := by
    rcases BundleOrientation.either_sign hg hg' with e|e
    · exact ⟨1,by simpa using e⟩
    · exact ⟨-1,by simpa using e⟩
  refine ⟨ε,fun x b => ?_⟩
  let L := linearFrame V x b
  let s := Top03Specs.LocalSingular.postcompose (induced L).map (standardSimplex V.rank)
  refine ⟨s,fun t => b.equivFun_symm_apply (center V.rank t),?_⟩
  have h := DiskProduct.represents_push ℤ (induced L) hd
  have e : DiskSpec.push ℤ (induced L) (Finsupp.single (standardSimplex V.rank) 1) =
      Finsupp.single s 1 :=
    P202.SingularChains.chainMap_single ℤ ℤ (induced L).map V.rank (standardSimplex V.rank) 1
  have a := DLinearSign.action ℤ _ _ _ I L L 1 1 c (BOrientation.gen V L) ho (BOrientation.oriented V L)
  have hi : ((I.trans L).trans L.symm) = I := by
    apply ContinuousLinearEquiv.ext
    funext v
    exact L.symm_apply_apply _
  have si : LinearSignSpec.sign I = 1 := by
    apply ite_eq_left
    rw [LinearEquiv.coe_det]
    change 0 < LinearMap.det (LinearMap.id : E V.rank →ₗ[ℝ] E V.rank)
    rw [LinearMap.det_id]; exact zero_lt_one
  rw [hi,si,Units.val_one,one_mul,one_mul,one_smul] at a
  rw [e,hε,map_zsmul,a] at h
  exact h

open IndexGeometry.TOP05
open JointTopology.BundleOrientationSpec
def unitSign (b : Bool) : ℤˣ := if b then 1 else -1

def selectedSign (o : PlaneBundle.FrameOrientation V) (y : Y) :=
  unitSign (o.sign y ⟨y,BOrientation.mem V y⟩)

def selectedBasis (b : Module.Basis (Fin V.rank) ℝ V.F) (y : Y) :=
  b.map (VectorBundle.continuousLinearEquivAt ℝ V.F V.E y).symm.toLinearEquiv

private lemma chart_transition (o : PlaneBundle.FrameOrientation V) (a y : Y)
    (hy : y ∈ (PlaneBundle.chart V a).baseSet) :
    let i := BOrientation.center V y
    let j := BOrientation.center V a
    LinearSignSpec.sign ((frame V i y (BOrientation.mem V y)).trans
      (frame V j y hy).symm) =
      (selectedSign V o y).val * (unitSign (o.sign a ⟨y,hy⟩)).val := by
  intro i j
  rw [← BOrientation.matrix_eq V i j ⟨BOrientation.mem V y, hy⟩]
  have eq : LinearEquiv.det (BOrientation.matrix V i j y).toLinearEquiv =
      LinearEquiv.det ((PlaneBundle.chart V y).coordChangeL ℝ (PlaneBundle.chart V a) y).toLinearEquiv :=
    LinearEquiv.det_conj _ (model V).symm.toLinearEquiv
  unfold LinearSignSpec.sign
  simp only [eq, LinearEquiv.coe_det,
    ← o.compatible y a y (BOrientation.mem V y) hy,selectedSign,unitSign]
  cases o.sign y ⟨y,BOrientation.mem V y⟩ <;> cases o.sign a ⟨y,hy⟩ <;> decide

def compareBasis (b : Module.Basis (Fin V.rank) ℝ V.F) :=
  ((EuclideanSpace.equiv (Fin V.rank) ℝ).trans b.equivFun.symm.toContinuousLinearEquiv).trans
    (model V).symm

private lemma selected_transition (b : Module.Basis (Fin V.rank) ℝ V.F) (y : Y) :
    (linearFrame V y (selectedBasis V b y)).trans
      (frame V (BOrientation.center V y) y (BOrientation.mem V y)).symm = compareBasis V b := by
  apply ContinuousLinearEquiv.ext
  funext v
  let q := VectorBundle.continuousLinearEquivAt ℝ V.F V.E y
  change (model V).symm (q (q.symm (b.equivFun.symm v))) = (model V).symm (b.equivFun.symm v)
  rw [q.apply_symm_apply]

private lemma gen_transition (o : PlaneBundle.FrameOrientation V)
    (b : Module.Basis (Fin V.rank) ℝ V.F) (a y : Y)
    (hy : y ∈ (PlaneBundle.chart V a).baseSet) :
    BOrientation.gen V (linearFrame V y (selectedBasis V b y)) =
    LinearSignSpec.sign (compareBasis V b) •
      (((selectedSign V o y).val * (unitSign (o.sign a ⟨y,hy⟩)).val) •
        BOrientation.gen V (frame V (BOrientation.center V a) y hy)) := by
  let d := frame V (BOrientation.center V y) y (BOrientation.mem V y)
  let f := frame V (BOrientation.center V a) y hy
  let l := linearFrame V y (selectedBasis V b y)
  have e := BOrientation.transition V y l d _ _ (BOrientation.oriented V l) (BOrientation.oriented V d)
  have h := BOrientation.transition V y d f _ _ (BOrientation.oriented V d) (BOrientation.oriented V f)
  rw [selected_transition] at e
  rw [chart_transition V o a y hy] at h
  rw [e,h]

/-- Combine the universal unit with the sign of the selected chart. -/
theorem choice_of_orientation (o : PlaneBundle.FrameOrientation V)
    (b : Module.Basis (Fin V.rank) ℝ V.F) :
    SignedChoice V V.rank rfl (selectedBasis V b) (fun y => (selectedSign V o y).val) := by
  obtain ⟨ε,hε⟩ := affine_sign V
  let g := fun y => (selectedSign V o y).val • (ε.val •
    BOrientation.gen V (linearFrame V y (selectedBasis V b y)))
  refine ⟨g,?_,?_⟩
  · intro a
    let i := BOrientation.center V a
    let z := o.sign a ⟨a,BOrientation.mem V a⟩
    let S := (o.sign a) ⁻¹' {z}
    let U := Subtype.val '' S
    have hU : IsOpen U := (PlaneBundle.chart V a).open_baseSet.isOpenMap_subtype_val _
      ((isOpen_discrete _).preimage (o.sign a).continuous)
    have hi : U ⊆ i.val.baseSet := by rintro _ ⟨y,_,rfl⟩; exact y.property
    obtain ⟨δ,hδ⟩ : ∃ δ : ℤˣ, LinearSignSpec.sign (compareBasis V b) = δ.val := by
      unfold LinearSignSpec.sign
      split
      · exact ⟨1,rfl⟩
      · exact ⟨-1,rfl⟩
    refine ⟨i,U,hU,⟨⟨a,BOrientation.mem V a⟩,rfl,rfl⟩,hi,ε * δ * unitSign z,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨_, BOrientation.oriented V (frame V i y.val y.property), ?_⟩
    change o.sign a y = z at hy
    unfold g
    rw [gen_transition V o b a y.val y.property, hδ]
    simp only [Subtype.coe_eta,hy,smul_smul,Units.val_mul]
    congr 1
    rw [show ∀ u v w t : ℤ, u * (v * (w * (u * t))) = u * u * (v * w * t) by
      intros; ring,Int.units_coe_mul_self,one_mul]
  · intro x
    obtain ⟨s,hs,he⟩ := hε x (selectedBasis V b x)
    refine ⟨s,hs,?_⟩
    unfold g
    rw [← mul_smul,Int.units_coe_mul_self,one_smul]
    exact he
end IndexGeometry.TOP08.FixedThomCycles
end
noncomputable section
namespace IndexGeometry.TOP08.FixedThomCycles
open IndexGeometry.TOP05 JointTopology PlaneBundle NormalSpec
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
section
variable {B Z Y : Type} [TopologicalSpace B] [TopologicalSpace Z] [TopologicalSpace Y]
    (D : VBundle ℝ B) (j : ℕ) (f : C(Y,B)) (g : C(Y,Z))
abbrev pairD := (D.pullback f).sum ((VBundle.trivial ℝ Z j).pullback g)

lemma in_chart (a x : Y) (hx : x ∈ (chart (pairD D j f g) a).baseSet) :
    f x ∈ (chart D (f a)).baseSet := hx.1

lemma chart_apply (a x : Y) (hx : x ∈ (chart (pairD D j f g) a).baseSet)
    (v : D.E (f x) × (Fin j → ℝ)) :
    (chart (pairD D j f g) a).continuousLinearEquivAt ℝ x hx v =
      ((chart D (f a)).continuousLinearEquivAt ℝ (f x) (in_chart D j f g a x hx) v.1,v.2) := rfl

lemma chart_symm (a x : Y) (hx : x ∈ (chart (pairD D j f g) a).baseSet)
    (v : D.F × (Fin j → ℝ)) :
    ((chart (pairD D j f g) a).continuousLinearEquivAt ℝ x hx).symm v =
      (((chart D (f a)).continuousLinearEquivAt ℝ (f x) (in_chart D j f g a x hx)).symm v.1,v.2) := by
  apply ((chart (pairD D j f g) a).continuousLinearEquivAt ℝ x hx).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, chart_apply, ContinuousLinearEquiv.apply_symm_apply]

lemma pair_det (a b x : Y) (ha : x ∈ (chart (pairD D j f g) a).baseSet)
    (hb : x ∈ (chart (pairD D j f g) b).baseSet) :
    LinearMap.det (((chart (pairD D j f g) a).coordChangeL ℝ
      (chart (pairD D j f g) b) x).toLinearEquiv.toLinearMap) =
    LinearMap.det (((chart D (f a)).coordChangeL ℝ (chart D (f b)) (f x)).toLinearEquiv.toLinearMap) := by
  let l := ((chart D (f a)).coordChangeL ℝ (chart D (f b)) (f x)).toLinearEquiv.toLinearMap
  have eq : ((chart (pairD D j f g) a).coordChangeL ℝ (chart (pairD D j f g) b) x).toLinearEquiv.toLinearMap =
      l.prodMap (LinearMap.id : (Fin j → ℝ) →ₗ[ℝ] (Fin j → ℝ)) := by
    apply LinearMap.ext
    intro v
    unfold l
    rw [← Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨ha,hb⟩,
      ← Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
        ⟨in_chart D j f g a x ha,in_chart D j f g b x hb⟩]
    change (chart (pairD D j f g) b).continuousLinearEquivAt ℝ x hb
      (((chart (pairD D j f g) a).continuousLinearEquivAt ℝ x ha).symm v) = _
    rw [chart_symm,chart_apply]
    rfl
  rw [eq]
  exact (LinearMap.det_prodMap l (LinearMap.id : (Fin j → ℝ) →ₗ[ℝ] (Fin j → ℝ))).trans (by rw [LinearMap.det_id,mul_one])

def pairOrientation (o : FrameOrientation D) : FrameOrientation (pairD D j f g) where
  sign a := (o.sign (f a)).comp
    ⟨fun x => ⟨f x.val,in_chart D j f g a x.val x.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  compatible a b x ha hb := by
    rw [pair_det D j f g a b x ha hb]
    exact o.compatible _ _ _ _ _

lemma product_frame (x : Y) (i : Fin D.rank ⊕ Fin j) :
    (VectorBundle.continuousLinearEquivAt ℝ (pairD D j f g).F (pairD D j f g).E x).symm
      (((Module.finBasis ℝ D.F).prod (Pi.basisFun ℝ (Fin j))) i) =
    (((Module.finBasis ℝ D.F).map
      (VectorBundle.continuousLinearEquivAt ℝ D.F D.E (f x)).symm.toLinearEquiv).prod
        (Pi.basisFun ℝ (Fin j))) i := by
  have he := chart_symm D j f g x x (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    (((Module.finBasis ℝ D.F).prod (Pi.basisFun ℝ (Fin j))) i)
  refine he.trans ?_
  apply Prod.ext
  · cases i <;> simp only [Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inr_fst,
      Module.Basis.map_apply,map_zero]; rfl
  · cases i <;> simp only [Module.Basis.prod_apply_inl_snd,Module.Basis.prod_apply_inr_snd]
end
end IndexGeometry.TOP08.FixedThomCycles
end
noncomputable section
namespace IndexGeometry.TOP08.FixedThomCycles
open IndexGeometry.TOP05 JointTopology PlaneBundle PlaneBundle.Assembly
open private pack pack_cont from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseTransverse
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
section
variable {X J : Type} [TopologicalSpace X] [TopologicalSpace J] [DiscreteTopology J]
  (f : C(X,J)) (D : ∀ i, VBundle ℝ (Level f i)) (i : J)

/-- Recover the unassembled product coordinates at the occupied index. -/
def unpackAt (y : Level f i) :
    (assemble f D).Fiber y.val ≃ₗ[ℝ] (D i).E y := by
  rcases y with ⟨x,e⟩
  subst i
  exact (fiberEquiv f D x).symm.toLinearEquiv

def unpack (h : ∀ x, f x = i) (p : (assemble f D).Total) : (D i).Total :=
  let A := assemble f D
  let y : Level f i := ⟨A.proj p,h _⟩
  ⟨y,unpackAt f D i y (A.vector p)⟩

lemma pack_point (y : Level f i) (v : (assemble f D).Fiber y.val) :
    (⟨(D i).rank, pack f D i y (unpackAt f D i y v)⟩ : (assemble f D).Total) =
      (assemble f D).point y.val v := by
  rcases y with ⟨x,e⟩
  subst i
  exact congrArg ((assemble f D).point x) ((fiberEquiv f D x).apply_symm_apply v)

lemma unpack_cont (h : ∀ x, f x = i) : Continuous (unpack f D i h) := by
  let A := assemble f D
  let y := fun p : A.Total => (⟨A.proj p,h _⟩ : Level f i)
  have hy : Continuous y := (Transport.proj_cont A).subtype_mk _
  apply (pack_cont f D i y hy (fun p => unpackAt f D i (y p) (A.vector p))).mp
  apply (Topology.IsEmbedding.sigmaMk («σ» := fun n => (A.part n).Total)
    (i := (D i).rank)).isInducing.continuous_iff.mpr
  exact continuous_id.congr fun p => ((pack_point f D i (y p) (A.vector p)).trans
    (Transport.point_vector A p)).symm

lemma unpack_nonzero (h : ∀ x, f x = i) (z : (assemble f D).Total)
    (hz : z ∉ Set.range (fun x => (assemble f D).point x 0)) :
    (unpack f D i h z).2 ≠ 0 := by
  let A := assemble f D
  let y : Level f i := ⟨A.proj z,h _⟩
  intro he
  have hv : A.vector z = 0 :=
    (unpackAt f D i y).injective (he.trans (map_zero _).symm)
  exact hz ⟨_, (congrArg (A.point (A.proj z)) hv.symm).trans (Transport.point_vector A z)⟩

def repack (p : (D i).Total) : (assemble f D).Total :=
  ⟨(D i).rank,pack f D i p.1 p.2⟩

lemma repack_point (y : Level f i) (v : (D i).E y) :
    repack f D i ⟨y,v⟩ = (assemble f D).point y.val ((unpackAt f D i y).symm v) := by
  obtain ⟨x,h⟩ := y
  subst i
  rfl

lemma repack_cont : Continuous (repack f D i) := by
  refine continuous_sigmaMk.comp ((pack_cont f D i (D i).proj
    (FiberBundle.continuous_proj (D i).F (D i).E) (fun z => z.2)).mpr ?_)
  exact continuous_id

lemma unpack_repack (h : ∀ x, f x = i) (z : (D i).Total) :
    unpack f D i h (repack f D i z) = z := by
  obtain ⟨⟨x,e⟩,v⟩ := z
  subst i
  exact congrArg (fun w => (⟨⟨x,rfl⟩,w⟩ : (D (f x)).Total))
    ((fiberEquiv f D x).symm_apply_apply v)
end
open IndexGeometry.TOP05 JointTopology PlaneBundle PlaneBundle.Assembly NormalSpec FixedCollapseSpec
open P202Specs.SingularChains BundleOrientationSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000

theorem ordered_cycle {Y : Type} [TopologicalSpace Y] (V : VBundle ℝ Y)
    (o : FrameOrientation V) (k : ℕ) (hk : V.rank = k) (hp : 0 < k)
    (b : Module.Basis (Fin k) ℝ V.F) :
    ∃ u : ThomSpec.cycles ℤ (ThomSpec.punctured V) (constLine ℤ V.Total) k, ∀ x,
      ∃ s : Simplex (TopCat.of V.Total) k,
        (∀ t, simplexEquiv _ _ s t = ⟨x, ∑ i, center k t i •
          (VectorBundle.continuousLinearEquivAt ℝ V.F V.E x).symm (b i)⟩) ∧
        u.val.val s = (selectedSign V o x).val := by
  subst k
  exact level_normalized V V.rank rfl hp _ _ (choice_of_orientation V o b)

variable {X : TopCat.{0}} (A : Oriented X) (j : ℕ)
abbrev tr := PlaneBundle.trivial ℝ X j
abbrev indices := A.bundle.rank.prodMk (tr (X := X) j).rank
abbrev joint (i : ℕ × ℕ) :=
  (A.bundle.jointLeft (tr j) i).sum (A.bundle.jointRight (tr j) i)

def fstLevel (i : ℕ × ℕ) : C(Level (indices A j) i, Level A.bundle.rank i.1) :=
  ⟨fun y => ⟨y.val,congrArg Prod.fst y.property⟩,continuous_subtype_val.subtype_mk _⟩
def sndLevel (i : ℕ × ℕ) : C(Level (indices A j) i, Level (tr (X := X) j).rank i.2) :=
  ⟨fun y => ⟨y.val,congrArg Prod.snd y.property⟩,continuous_subtype_val.subtype_mk _⟩

def jointOrientation (i : ℕ × ℕ) : FrameOrientation (joint A j i) :=
  pairOrientation (A.bundle.part i.1) i.2 (fstLevel A j i) (sndLevel A j i) (A.orientation i.1)

lemma joint_rank (i : ℕ × ℕ) :
    (joint A j i).rank = (A.bundle.part i.1).rank + i.2 := by
  change Module.finrank ℝ ((A.bundle.part i.1).F × (Fin i.2 → ℝ)) = _
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
  rfl

def jointBasis (i : ℕ × ℕ) (k : ℕ) (e : (joint A j i).rank = k) :
    Module.Basis (Fin k) ℝ (joint A j i).F :=
  ((Module.finBasis ℝ (A.bundle.part i.1).F).prod (Pi.basisFun ℝ (Fin i.2))).reindex
    (finSumFinEquiv.trans (finCongr ((joint_rank A j i).symm.trans e)))

lemma joint_sign (i : ℕ × ℕ) (x : Level (indices A j) i) :
    (selectedSign (joint A j i) (jointOrientation A j i) x).val = signInt A x.val := by
  obtain ⟨x,h⟩ := x
  subst i
  change (unitSign (token A x)).val = _
  unfold unitSign signInt
  split <;> rfl

lemma joint_frame (x : X) (k : ℕ) (hr : ∀ y, A.bundle.rank y + j = k)
    (e : (joint A j (indices A j x)).rank = k) (l : Fin k) :
    let V := joint A j (indices A j x)
    let v := (VectorBundle.continuousLinearEquivAt ℝ V.F V.E ⟨x,rfl⟩).symm
      (jointBasis A j _ k e l)
    fiberEquiv (indices A j) (joint A j) x v = ordered A j k x hr l := by
  let i := indices A j x
  let c := finSumFinEquiv.trans (finCongr ((joint_rank A j i).symm.trans e))
  let b := (Module.finBasis ℝ (A.bundle.part i.1).F).prod (Pi.basisFun ℝ (Fin i.2))
  let V := joint A j i
  let L := (VectorBundle.continuousLinearEquivAt ℝ V.F V.E ⟨x,rfl⟩).symm
  refine (congrArg (fun z => fiberEquiv (indices A j) (joint A j) x (L z)) (b.reindex_apply c l)).trans ?_
  refine Eq.trans ?_ ((blockFrame A j x).reindex_apply c l).symm
  exact congrArg (fiberEquiv (indices A j) (joint A j) x)
    (product_frame (A.bundle.part i.1) i.2 (fstLevel A j i) (sndLevel A j i) ⟨x,rfl⟩ (c.symm l))

lemma repack_frame (i : ℕ × ℕ) (y : Level (indices A j) i) (k : ℕ)
    (hr : ∀ z, A.bundle.rank z + j = k)
    (e : (joint A j i).rank = k) (l : Fin k) :
    let V := joint A j i
    let v := (VectorBundle.continuousLinearEquivAt ℝ V.F V.E y).symm (jointBasis A j i k e l)
    (unpackAt (indices A j) (joint A j) i y).symm v = ordered A j k y.val hr l := by
  obtain ⟨x,h⟩ := y
  subst i
  exact joint_frame A j x k hr e l

open CategoryTheory P202.Cellular P202Specs.Topology
open Top03Specs.LocalSingular (postcompose)

theorem positive (k : ℕ) (hp : 0 < k) (hr : ∀ y, A.bundle.rank y + j = k)
    (i : ℕ × ℕ) (hi : ∀ y, indices A j y = i) (he : (joint A j i).rank = k) :
    ∃ a, ThomCocycle A j k a := by
  let D := joint A j i
  let down : TotalCat A j ⟶ (ThomSpec.punctured D).space :=
    TopCat.ofHom ⟨_,unpack_cont (indices A j) (joint A j) i hi⟩
  let up : (ThomSpec.punctured D).space ⟶ TotalCat A j :=
    TopCat.ofHom ⟨_,repack_cont (indices A j) (joint A j) i⟩
  obtain ⟨u,hu⟩ := ordered_cycle D (jointOrientation A j i) k he hp (jointBasis A j i k he)
  refine ⟨_,constant_closed _ k u down,?_,?_⟩
  · intro s hs
    rw [extend_single]
    exact u.val.property _ (fun t => unpack_nonzero (indices A j) (joint A j) i hi _ (hs t))
  · intro x
    let y : Level (indices A j) i := ⟨x,hi x⟩
    obtain ⟨s,hs,hv⟩ := hu y
    have eq : postcompose down (postcompose up s) = s := by
      apply (simplexEquiv _ _).injective
      apply ContinuousMap.ext
      intro t
      exact unpack_repack (indices A j) (joint A j) i hi _
    refine ⟨by rw [A.bundle.dimension,hr],postcompose up s,?_,?_⟩
    · intro t
      change repack (indices A j) (joint A j) i (simplexEquiv _ _ s t) =
        (stabilized A j).point y.val (∑ l, center k t l • ordered A j k y.val hr l)
      rw [hs,repack_point]
      apply congrArg ((stabilized A j).point y.val)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_smul]
      exact congrArg (center k t l • ·) (repack_frame A j i y k hr he l)
    · rw [extend_single,eq]
      exact (congrArg (Int.cast : ℤ → ℝ) (hv.trans (joint_sign A j i y))).trans (signInt_cast A x)

theorem exists_cocycle {X : TopCat.{0}} [CWStructure X] (_fin : Finite (Σ k, Cell X k))
    (A : Oriented X) (j k : ℕ) (hr : ∀ x, A.bundle.rank x + j = k) :
    ∃ a, ThomCocycle A j k a := by
  cases isEmpty_or_nonempty X with
  | inl h => exact empty_base A j k
  | inr h =>
    obtain ⟨x⟩ := h
    rcases Nat.eq_zero_or_pos k with rfl|hp
    · exact rank_zero A j hr
    · apply positive A j k hp hr (indices A j x)
      · intro y
        exact Prod.ext (Nat.add_right_cancel ((hr y).trans (hr x).symm)) rfl
      · exact levelRank A j k x hr

end IndexGeometry.TOP08.FixedThomCycles
end
