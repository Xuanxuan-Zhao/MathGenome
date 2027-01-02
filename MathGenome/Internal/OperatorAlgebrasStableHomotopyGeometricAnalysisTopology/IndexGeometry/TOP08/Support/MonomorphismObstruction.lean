import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonoAdaptedCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonoFundamentalCycle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonoDiskTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonomorphismObstruction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_3

noncomputable section
namespace IndexGeometry.TOP08.Mono
open JointTopology.Bundles.Stages FirstGroup JointTopology.Homotopy
open P202.Cellular P202Specs.Topology HObCo.Spec HCellularCover HCover.Spec
open C1_5.Spec HCG.Spec C3_10.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem degrees : MonoSpec.degrees := by
  intro N j r h x
  obtain ⟨coord,onto,_⟩ := (FirstGroup.stiefel N j (r+1) h).2.2.1 x
  refine ⟨coord,?_⟩
  intro d z
  obtain ⟨w,rfl⟩ := onto z
  refine ⟨(d w).toAdd,?_⟩
  rw [← map_zpow]
  apply congrArg (inclusion (r+1) x)
  apply d.injective
  rw [map_zpow,d.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  simp

open MonoSpec (Reduction Injections)
open InnerProductSpace
open scoped RealInnerProductSpace unitInterval

private def blend {N n : ℕ} (v : Fin n → Ambient ℝ N) (t : I) (i : Fin n) :=
  (1 - (t : ℝ)) • v i + (t : ℝ) • gramSchmidtNormed ℝ v i

private lemma blend_independent {N n : ℕ} {v : Fin n → Ambient ℝ N}
    (hv : LinearIndependent ℝ v) (t : I) : LinearIndependent ℝ (blend v t) := by
  let b := gramSchmidt ℝ v
  have diag (i) : 0 < ⟪b i,blend v t i⟫ := by
    have hb : 0 < ‖b i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i hv)
    have h : ⟪b i,v i⟫ = ‖b i‖^2 := by
      rw [gramSchmidt_def'' ℝ v i,inner_add_right,inner_sum]
      have hz (k) (hk : k ∈ Finset.Iio i) : ⟪b i,gramSchmidt ℝ v k⟫ = 0 :=
        gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hk).ne'
      rw [Finset.sum_eq_zero (fun k hk => by rw [inner_smul_right,hz k hk,mul_zero]),add_zero]
      exact real_inner_self_eq_norm_sq _
    change 0 < ⟪b i,(1 - (t:ℝ)) • v i + (t:ℝ) • ((‖b i‖⁻¹ : ℝ) • b i)⟫
    rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,h,
      real_inner_self_eq_norm_sq]
    rcases lt_or_eq_of_le t.property.2 with ht|ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) (by positivity))
        (mul_nonneg t.property.1 (by positivity))
    · rw [ht,sub_self,zero_mul,zero_add,one_mul]; positivity
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have hz := congrArg (inner ℝ (b i)) hg
    rw [inner_sum,inner_zero_right,Finset.sum_eq_single i] at hz
    · rw [inner_smul_right] at hz
      exact (mul_eq_zero.mp hz).resolve_right (diag i).ne'
    · intro k _ ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · have h₁ : ⟪b i,v k⟫ = 0 := gramSchmidt_inv_triangular ℝ v lt
        have h₂ : ⟪b i,gramSchmidt ℝ v k⟫ = 0 := gramSchmidt_orthogonal ℝ v ne.symm
        simp [blend,gramSchmidtNormed,inner_smul_right,inner_add_right,h₁,h₂]
      · rw [ih k gt,zero_smul,inner_zero_right]
    · simp

set_option synthInstance.maxHeartbeats 90000 in
theorem gram : MonoSpec.gram := by
  intro N j
  let X := Injections N j
  have li (x : X) : LinearIndependent ℝ x.val :=
    linearIndependent_iff_injective_fintypeLinearCombination.mpr x.property
  have cv (i) : Continuous fun x : X => x.val i :=
    (continuous_apply i).comp continuous_subtype_val
  have cn (i) : Continuous fun x : X => gramSchmidt ℝ x.val i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      simp_rw [show ∀ x : X, gramSchmidt ℝ x.val i = _ from
        fun x => eq_sub_of_add_eq (gramSchmidt_def'' ℝ x.val i).symm]
      apply (cv i).sub
      apply continuous_finsetSum
      intro k hk
      have c := ih k (Finset.mem_Iio.mp hk)
      exact ((c.inner (𝕜 := ℝ) (cv i)).div (c.norm.pow 2)
        (fun x => pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero k (li x))))).smul c
  have cg (i) : Continuous fun x : X => gramSchmidtNormed ℝ x.val i :=
    ((cn i).norm.inv₀ (fun x => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (li x)))).smul (cn i)
  let R : C(X,Frames N j) :=
    ⟨fun x => ⟨_,gramSchmidtNormed_orthonormal (li x)⟩,(continuous_pi cg).subtype_mk _⟩
  let J : C(Frames N j,X) :=
    ⟨fun x => ⟨x.val,x.property.linearIndependent.fintypeLinearCombination_injective⟩,
      continuous_subtype_val.subtype_mk _⟩
  have fix (x : Frames N j) (i) : gramSchmidtNormed ℝ x.val i = x.val i := by
    rw [gramSchmidtNormed,gramSchmidt_of_orthogonal ℝ x.property.2,x.property.norm_eq_one]
    simp
  have ret : Function.LeftInverse R J := fun x => Subtype.ext (funext (fix x))
  let H : (ContinuousMap.id X).Homotopy (J.comp R) :=
    { toFun := fun z => ⟨blend z.2.val z.1,
        (blend_independent (li z.2) z.1).fintypeLinearCombination_injective⟩
      continuous_toFun := (continuous_pi fun i =>
        ((continuous_const.sub continuous_fst.subtype_val).smul ((cv i).comp continuous_snd)).add
        (continuous_fst.subtype_val.smul ((cg i).comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (funext fun i => by
        change blend x.val 0 i = x.val i
        simp [blend])
      map_one_left := fun x => Subtype.ext (funext fun i => by
        change blend x.val 1 i = gramSchmidtNormed ℝ x.val i
        simp [blend]) }
  refine ⟨⟨R,J,ret,H⟩,fun _ => rfl,fun _ => rfl,?_,fun _ _ _ => rfl⟩
  intro t x
  apply Subtype.ext
  funext i
  change blend x.val t i = x.val i
  rw [blend,fix,← add_smul,sub_add_cancel,one_smul]

private def pullReduction {Y D : Type} [TopologicalSpace Y] [TopologicalSpace D]
    {N j : ℕ} (e : Y ≃ₜ D) (R : Reduction D N j) : Reduction Y N j where
  read := R.read.comp ⟨e,e.continuous⟩
  includeFrame := (⟨e.symm,e.symm.continuous⟩ : C(D,Y)).comp R.includeFrame
  retract x := (congrArg R.read (e.apply_symm_apply _)).trans (R.retract x)
  deform :=
    { toFun := fun z => e.symm (R.deform (z.1,e z.2))
      continuous_toFun := e.symm.continuous.comp (R.deform.continuous.comp
        (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
      map_zero_left := fun x => (congrArg e.symm (R.deform.apply_zero _)).trans
        (e.symm_apply_apply x)
      map_one_left := fun _ => congrArg e.symm (R.deform.apply_one _) }

private def readEquiv {Y : Type} [TopologicalSpace Y] {N j : ℕ}
    (m : ℕ) (R : Reduction Y N j) (a : Y) :
    HigherPi (m+1) Y a ≃* GroupAt m (R.read a) :=
  MulEquiv.ofBijective (higherInduced m (⟨R.read,rfl⟩ : PointedMap _ _ a (R.read a)))
    ((P202.Topology.weakHomotopyEquivalence_of_deformation
      R.read R.includeFrame R.retract R.deform).2 m a)

private lemma connectedReduction {Y : Type} [TopologicalSpace Y] {N j : ℕ}
    (R : Reduction Y N j) [PathConnectedSpace (Frames N j)] : PathConnectedSpace Y := by
  refine ⟨Nonempty.map R.includeFrame inferInstance,fun x y => ?_⟩
  have h (a : Y) : Joined a (R.includeFrame (R.read a)) := ⟨R.deform.evalAt a⟩
  exact (h x).trans (((PathConnectedSpace.joined (R.read x) (R.read y)).map
    R.includeFrame.continuous).trans (h y).symm)

theorem cellular : MonoSpec.cellular := by
  intro N j r h X E B _ _ _ _ _ _ _ f p hp model dim A b
  have hc : ∀ y, ConnectedThrough (HTransport.Spec.Fiber p y) (r+2) := by
    intro y
    obtain ⟨u⟩ := model y
    have c := (FirstGroup.stiefel N j (r+1) h).1
    let pc := c.2.1 (by omega)
    refine ⟨connectedReduction u,fun m hm a => ?_⟩
    let T := readEquiv m u a
    exact ⟨fun x y => T.injective ((c.2.2 m hm _).elim _ _)⟩
  obtain ⟨⟨L⟩,⟨a⟩,⟨Q⟩,⟨e⟩,P⟩ := C3_10.primary f p hp r hc
  obtain ⟨⟨cw,⟨R⟩⟩,D⟩ := P L a A b
  obtain ⟨W,hW⟩ := D R
  have result := hW Q e
  refine ⟨L,a,cw,R,W,Q,e,result,?_⟩
  intro s₀ s z hs hz
  obtain ⟨α,read,crit⟩ := result.2.2.2.2 s₀
  rw [← C3_10.classZero W (r+2) (read s z hs hz),crit]
  have all (x : X) : x ∈ stage A (r+4) := by
    have hx : x ∈ ⋃ m, ⋃ c : Cell X m, openCell X m c := by rw [CWStructure.cover]; trivial
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hm
    exact Or.inr (Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr
      ⟨Nat.lt_succ_of_le (dim m ⟨c⟩),Set.mem_iUnion.mpr ⟨c,hc⟩⟩⟩)
  constructor
  · rintro ⟨g,hg,edge⟩
    refine ⟨⟨⟨fun x => g x.val,g.continuous.comp continuous_subtype_val⟩,
      fun x => hg x.val⟩,fun x y eq => (edge x).symm.trans (congrArg g eq)⟩
  · rintro ⟨t,ht⟩
    exact ⟨⟨fun x => t.map ⟨x,all x⟩,t.map.continuous.comp (continuous_id.subtype_mk all)⟩,
      fun x => t.over _,fun x => (ht x ⟨x.val,all _⟩ rfl).symm⟩

open scoped unitInterval Topology
open NormedSpace
theorem transverse : MonoSpec.transverse := by
  intro n g L cg hg dg
  let f := g ∘ L.symm
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ _) 0 := by
    have e : HasFDerivAt g L.toContinuousLinearMap (L.symm 0) := by simpa using dg
    have h := e.comp (0 : Ambient ℝ n) L.symm.toContinuousLinearMap.hasFDerivAt
    have eq : L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ _ := by ext x; simp
    rw [eq] at h
    exact h
  have hf : f 0 = 0 := by simp [f,hg]
  have near := (hasFDerivAt_iff_isLittleO_nhds_zero.mp df).bound
    (show (0:ℝ) < 1/2 by norm_num)
  have reg : ∀ᶠ x in 𝓝 (0 : Ambient ℝ n), ContinuousAt f x := by
    have tend : Filter.Tendsto L.symm (𝓝 (0 : Ambient ℝ n)) (𝓝 0) := by
      simpa using L.symm.continuous.tendsto (0 : Ambient ℝ n)
    exact (tend.eventually cg).mono fun x hx => hx.comp L.symm.continuous.continuousAt
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp (near.and reg)
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ hδρ
  let v (x : ↥(Sphere n)) := ρ • x.val
  have nv (x) : ‖v x‖ = ρ := by
    rw [show v x = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,
      mem_sphere_zero_iff_norm.mp x.property,mul_one]
  have err (x) : ‖f (v x) - v x‖ ≤ 1/2 * ρ := by
    have h := small (show v x ∈ Metric.ball 0 δ by rwa [Metric.mem_ball,dist_zero_right,nv])
    simpa [hf,nv] using h.1
  let H (z : I × ↥(Sphere n)) := v z.2 + (z.1 : ℝ) • (f (v z.2) - v z.2)
  have cv : Continuous v := (continuous_const (y := ρ)).smul continuous_subtype_val
  have cf : Continuous (f ∘ v) := continuous_iff_continuousAt.mpr fun x =>
    (show ContinuousAt f (v x) from (small (show v x ∈ Metric.ball 0 δ by
      rwa [Metric.mem_ball,dist_zero_right,nv])).2).comp cv.continuousAt
  have ch : Continuous H := (cv.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).smul
     ((cf.comp continuous_snd).sub (cv.comp continuous_snd)))
  have ne (z) : H z ≠ 0 := by
    intro hz
    have h := congrArg norm (eq_neg_of_add_eq_zero_left hz)
    rw [nv,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1] at h
    have bound := mul_le_of_le_one_left (norm_nonneg (f (v z.2) - v z.2)) z.1.property.2
    linarith [err z.2]
  let F : C(I × ↥(Sphere n), ↥(Sphere n)) :=
    ⟨fun z => ⟨normalize (H z),mem_sphere_zero_iff_norm.mpr (norm_normalize (ne z))⟩,
      ((ch.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (ne z))).smul ch).subtype_mk _⟩
  refine ⟨⟨fun x => F (1,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => ?_,⟨{ toFun := F
                   continuous_toFun := F.continuous
                   map_zero_left := fun x => ?_
                   map_one_left := fun _ => rfl }⟩⟩
  · change normalize (H (1,x)) = normalize (f (v x))
    simp [H]
  · apply Subtype.ext
    change normalize (H (0,x)) = x.val
    simp [H,v,normalize_smul_of_pos hρ,
      normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)]

open C1_8.Spec
open private inducedEquiv from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_3

theorem meridians : MonoSpec.meridians := by
  intro N j r h
  obtain ⟨l,hl,_,paths,_⟩ := (FirstGroup.stiefel N j (r+1) h).2.2.2
  refine ⟨l,hl,?_⟩
  intro x e q hq g L cg hg dg
  obtain ⟨δ,hδ,small⟩ := transverse _ g L cg hg dg
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ lt
  obtain ⟨u,hu,⟨H⟩⟩ := small ρ hρ lt
  let p := e (pt drop x)
  let k : C(↥(Sphere (r+3)),Frames N j) :=
    ⟨fun w => (e.symm w).val,continuous_subtype_val.comp e.symm.continuous⟩
  have kp : k p = x := congrArg Subtype.val (e.symm_apply_apply (pt drop x))
  let y := k (u p)
  let a : CubeMap (r+2) y := ⟨k.comp (u.comp q.val),fun z hz =>
    congrArg (fun w => k (u w)) (q.property z hz)⟩
  refine ⟨y,a,fun z => ⟨e.symm (u (q.val z)),rfl,?_⟩,?_⟩
  · rw [e.apply_symm_apply]; exact hu _
  let b : CubeMap (r+2) x := ⟨k.comp q.val,fun z hz =>
    (congrArg k (q.property z hz)).trans kp⟩
  obtain ⟨_,d,hd,_⟩ := (C2_6.degree r p).2 q hq
  let D : DegreeCoord (r+1) x :=
    (inducedEquiv (r+1) e (x := pt drop x) rfl).trans d.toMultiplicativeRight
  let w : CubeMap (r+2) (pt drop x) :=
    ⟨(⟨e.symm,e.symm.continuous⟩ : C(_, _)).comp q.val,
      fun z hz => (congrArg e.symm (q.property z hz)).trans (e.symm_apply_apply _)⟩
  have one : D (cubeClass w) = Multiplicative.ofAdd 1 := by
    let f : PointedMap _ _ (pt drop x) p := ⟨⟨e,e.continuous⟩,rfl⟩
    change Multiplicative.ofAdd (d (Additive.ofMul (cubeClass (cubeMap f w)))) = _
    rw [show cubeMap f w = q from Subtype.ext
      (ContinuousMap.ext fun z => e.apply_symm_apply _),hd]
  have gen : Generator (r+1) x (cubeClass b) :=
    ⟨D,by rw [← one,D.symm_apply_apply]; rfl⟩
  let path : Path x y :=
    ⟨⟨fun t => k (H (t,p)), k.continuous.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const))⟩,
      (congrArg k (H.apply_zero p)).trans kp,congrArg k (H.apply_one p)⟩
  obtain ⟨T,abs,move,par⟩ := paths x y path
  have eq : T (cubeClass b) = cubeClass a := by
    apply abs
    exact { toFun := fun z => k (H (z.1,q.val z.2))
            continuous_toFun := k.continuous.comp (H.continuous.comp
              (continuous_fst.prodMk (q.val.continuous.comp continuous_snd)))
            map_zero_left := fun z => congrArg k (H.apply_zero _)
            map_one_left := fun z => congrArg k (H.apply_one _)
            boundary := fun t z hz => congrArg (fun w => k (H (t,w))) (q.property z hz) }
  rw [← eq,par]
  refine ⟨move _ gen,?_⟩
  change (l x (inclusion (r+1) x (cubeClass w))).toAdd = _
  rw [hl x D,one]
  simp

theorem evaluation : MonoSpec.evaluation := by
  intro X E B _ _ _ _ f p r A b _ R L a W e χ ι _ c g i chain D cycle
  let read : W.dual.X (r+3) →+ ZMod 2 :=
    { toFun := fun z => χ ((W.h (r+3) z).val chain)
      map_zero' := by rw [map_zero]; exact map_zero χ
      map_add' := fun x y => by rw [map_add]; exact map_add χ _ _ }
  let ev : W.dual.X (r+3) →ₗ[ℤ] ZMod 2 :=
    { toFun := read
      map_add' := map_add read
      map_smul' := fun n z => (congrArg read (int_smul_eq_zsmul (W.dual.X (r+3)).isModule n z)).trans (map_zsmul read n z) }
  have kills : D ≤ LinearMap.ker ev := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨w,hw⟩ := cycle
    change χ ((W.h (r+3) (W.dual.d (r+2) (r+3) y)).val chain) = 0
    rw [W.dh,hw,map_add,map_add,← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide,zero_mul]
  refine ⟨D.liftQ ev kills,fun _ => rfl,?_⟩
  intro Q s o z _ hz
  change χ ((W.h (r+3) z).val chain) = _
  unfold chain
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun t _ => congrArg χ (hz (c t) (g t))

theorem singleCell : MonoSpec.singleCell := by
  intro X E B _ _ _ _ _ f p r A b _ R L a W e d c uniq empty Q s o z ho hz
  have cmp : HCellularCover.Expected.comparison.{0} := HCellularCover.comparison
  constructor
  · rintro ⟨y,rfl⟩
    have hy : y = 0 := C3_10.extDual W cmp d (fun t _ => isEmptyElim t)
    rw [← hz c 1,hy,map_zero,map_zero]
    rfl
  · intro zero
    refine ⟨0,?_⟩
    rw [map_zero]
    symm
    apply C3_10.extDual W cmp e
    intro t g
    rw [uniq t,map_zero]
    refine (hz c g).trans ?_
    have he := ho.1 c (C3_10.sheet R c 1) (C3_10.sheet R c g) g
      (fun z => by simpa using C3_10.translated R c g 1 z)
    change o c (C3_10.sheet R c 1) = 0 at zero
    rw [zero,map_zero] at he
    exact he

open P202.Topology.CellularApproximation.Cylinder P202.Topology.HomotopyExtension
private lemma prismShape {X : Type} [TopologicalSpace X] [CWStructure X]
    {m : ℕ} (A : Subcomplex X) (h : MonoSpec.Shape A m) :
    ∃ (_ : CWStructure (I × X)) (B : Subcomplex (I × X)),
      B.carrier = cylinderRelativeSet A ∧ MonoSpec.Shape B (m+1) := by
  let : CWStructure (I × X) := cylinderCWStructure X
  obtain ⟨B,hB⟩ := cylinderCW_relativeSubcomplex X A
  obtain ⟨dim,⟨c,uniq⟩,empty⟩ := h
  have rel (n : ℕ) (d : Cell X n) :
      CylinderCell.prism n d ∈ B.cells (n+1) ↔ d ∈ A.cells n := by
    let w : OpenDisk n := ⟨0,Metric.mem_ball_self zero_lt_one⟩
    let x := interiorMap X n d w
    have hx : x ∈ openCell X n d := Set.mem_range_self _
    obtain ⟨t,ht,ht'⟩ := exists_between (show (0:I) < 1 from zero_lt_one)
    have hz : (t,x) ∈ openCell (I × X) (n+1) (CylinderCell.prism n d) := by
      rw [openCell_prism]
      exact ⟨⟨ht,ht'⟩,hx⟩
    constructor
    · intro hd
      have hz' := B.contains_closures _ _ hd (subset_closure hz)
      change (t,x) ∈ B.carrier at hz'
      rw [hB] at hz'
      exact selected_of_openCell_mem A d hx ((hz'.resolve_left ht.ne').resolve_left ht'.ne)
    · intro hd
      apply selected_of_openCell_mem B _ hz
      rw [hB]
      exact Or.inr (Or.inr (A.contains_closures _ _ hd (subset_closure hx)))
  have decode (n : ℕ) (d : RelCell B (n+1)) :
      ∃ a : RelCell A n, d.val = CylinderCell.prism n a.val := by
    obtain ⟨u,hu⟩ := d
    change CylinderCell X (n+1) at u
    cases u with
    | horizontal _ b v =>
      exfalso
      apply hu
      let w : OpenDisk (n+1) := ⟨0,Metric.mem_ball_self zero_lt_one⟩
      apply selected_of_openCell_mem B _ (Set.mem_range_self (f := interiorMap _ _ _) w)
      rw [hB]
      cases b
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | prism _ v => exact ⟨⟨v,fun h => hu ((rel n v).mpr h)⟩,rfl⟩
  refine ⟨inferInstance,B,hB,?_,⟨⟨CylinderCell.prism _ c.val,
    fun hc => c.property ((rel _ _).mp hc)⟩,?_⟩,⟨?_⟩⟩
  · rintro n ⟨u⟩
    change CylinderCell X n at u
    cases u with
    | horizontal n _ v => exact (dim n ⟨v⟩).trans (Nat.le_succ _)
    | prism n v => exact Nat.succ_le_succ (dim n ⟨v⟩)
  · intro t
    obtain ⟨a,ha⟩ := decode _ t
    rw [uniq a] at ha
    exact Subtype.ext ha
  · intro t
    obtain ⟨a,_⟩ := decode _ t
    exact isEmptyElim a

theorem cylinders : MonoSpec.cylinders := by
  intro k hk
  obtain ⟨p,⟨cw,v,e,_,_,low,_⟩,_⟩ := HSphereConn.sphere k (by omega)
  let A : Subcomplex ↥(Sphere (k+1)) := ⟨fun _ => ∅,by intros n c hc; cases hc⟩
  have h : MonoSpec.Shape A (k-1) := by
    refine ⟨?_,?_,?_⟩
    · rintro n ⟨c⟩
      by_contra! big
      exact (low n (by omega) (by omega)).false c
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact ⟨⟨e (),by simp [A]⟩,fun t => Subtype.ext
        (e.symm.injective (Subsingleton.elim _ _))⟩
    · exact ⟨fun t => (low _ (by omega) (by omega)).false t.val⟩
  obtain ⟨cw₁,B,hB,sB⟩ := prismShape A h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at sB
  obtain ⟨cw₂,C,hC,sC⟩ := prismShape B sB
  refine ⟨cw₁,B,cw₂,C,?_,sB,hC,sC⟩
  rw [hB]
  ext x
  simp [cylinderRelativeSet,A,Subcomplex.carrier]

theorem criterion : MonoSpec.criterion := by
  intro N j r h X E B _ _ _ _ _ _ _ f p hp model A shape s₀
  obtain ⟨dim,⟨c,uniq⟩,empty⟩ := shape
  obtain ⟨b⟩ := (inferInstance : Nonempty X)
  obtain ⟨L,a,cw,R,W,Q,e,result,crit⟩ := cellular N j r h f p hp model dim A b
  obtain ⟨s,hs⟩ := result.1 s₀
  obtain ⟨z,o,ho,hz⟩ := result.2.1 s
  obtain ⟨d,_⟩ := result.2.2.2.1
  obtain ⟨u⟩ := model (f b)
  let T := readEquiv (r+1) u (a b)
  let l := C3_10.sheet R c 1
  refine ⟨u.read (a b),T (o c l).toMul,⟨b,a b,L,Q,s,o,c,l,u,rfl,hs,ho,rfl⟩,?_⟩
  rw [crit s₀ s z hs ⟨o,ho,hz⟩,singleCell W e d c uniq empty Q s o z ho hz,
    map_eq_one_iff T T.injective]
  rfl

open MonoSpec (Movie Ends)
theorem comparison : MonoSpec.comparison := by
  intro r k E B _ _ _ _ f p hp model u v hu hv agree
  obtain ⟨_,_,cw,A,ha,_,hb,shape⟩ := cylinders k (by dsimp [k]; omega)
  rw [ha] at hb
  change A.carrier = {w | w.1 = 0 ∨ w.1 = 1 ∨ Ends w.2} at hb
  obtain ⟨_,_,conn⟩ := HSphereConn.sphere k (by dsimp [k]; omega)
  let pc := conn.2.1 (by dsimp [k]; omega)
  let mid : I := ⟨1/2,by constructor <;> norm_num⟩
  have lo : (0:I) < mid := by change (0:ℝ) < 1/2; norm_num
  have hi : mid < (1:I) := by change (1:ℝ)/2 < 1; norm_num
  let w : A.carrier → Movie k := fun a => a.val.2
  let t : A.carrier → I := fun a => a.val.1
  have cw' : Continuous w := continuous_subtype_val.snd
  have ct : Continuous t := continuous_subtype_val.fst
  have eq (a : A.carrier) (h : t a = mid) : u (w a) = v (w a) := by
    have ha : t a = 0 ∨ t a = 1 ∨ Ends (w a) := (Set.ext_iff.mp hb a.val).mp a.property
    exact agree _ ((ha.resolve_left (ne_of_gt (lo.trans_eq h.symm))).resolve_left (h.trans_lt hi).ne)
  let s : LiftOn (f.comp ContinuousMap.snd) p A.carrier :=
    ⟨⟨fun a => if t a ≤ mid then u (w a) else v (w a),
      (u.continuous.comp cw').if_le (v.continuous.comp cw') ct continuous_const eq⟩,
      fun a => by
        change p (if t a ≤ mid then u (w a) else v (w a)) = f (w a)
        split
        · exact hu _
        · exact hv _⟩
  have dim : 2*k+1 = (r+1)+(r+1+3) := by dsimp [k]; omega
  obtain ⟨x,z,val,crit⟩ := criterion _ _ (r+1) dim _ p hp model A shape s
  obtain ⟨coord,gen⟩ := degrees _ _ (r+1) dim x
  refine ⟨cw,A,s,x,z,hb,shape,fun _ => rfl,val,coord,fun d => gen d z,?_⟩
  rw [← crit]
  constructor
  · rintro ⟨H,h₀,h₁,hproj,fix⟩
    refine ⟨H,hproj,?_⟩
    rintro ⟨⟨i,y⟩,hy⟩
    change H (i,y) = if i ≤ mid then u y else v y
    rw [hb] at hy
    change i = 0 ∨ i = 1 ∨ Ends y at hy
    rcases hy with h|h|h
    · change i = 0 at h
      rw [h,ite_eq_left lo.le,h₀]
    · change i = 1 at h
      rw [h,ite_eq_right hi.not_ge,h₁]
    · rw [fix y h,agree y h,ite_self]
  · rintro ⟨H,hproj,edge⟩
    have edge' (i : I) (y : Movie k) (h : i = 0 ∨ i = 1 ∨ Ends y) :
        H (i,y) = if i ≤ mid then u y else v y :=
      edge ⟨(i,y),by rw [hb]; exact h⟩
    refine ⟨H,fun y => (edge' 0 y (.inl rfl)).trans (ite_eq_left lo.le),
      fun y => (edge' 1 y (.inr (.inl rfl))).trans (ite_eq_right hi.not_ge),hproj,?_⟩
    intro y hy i
    rw [edge' i y (.inr (.inr hy)),agree y hy,ite_self]

theorem endSections : MonoSpec.endSections := by
  intro r k E B _ _ _ _ f p hp model s₀
  obtain ⟨cw,A,_,_,ha,shape,_⟩ := cylinders k (by dsimp [k]; omega)
  obtain ⟨_,_,conn⟩ := HSphereConn.sphere k (by dsimp [k]; omega)
  let pc := conn.2.1 (by dsimp [k]; omega)
  change A.carrier = {t | Ends t} at ha
  let i : C(↥(A.carrier),{t : Movie k // Ends t}) :=
    ⟨fun t => ⟨t.val,(Set.ext_iff.mp ha t.val).mp t.property⟩,continuous_subtype_val.subtype_mk _⟩
  let s : LiftOn f p A.carrier := ⟨s₀.map.comp i,fun t => s₀.over (i t)⟩
  have dim : 2*k = r+1+(r+3) := by dsimp [k]; omega
  obtain ⟨x,z,value,crit⟩ := criterion _ _ r dim f p hp model A shape s
  refine ⟨cw,A,s,x,z,ha,shape,fun t w eq => congrArg s₀.map (Subtype.ext eq),value,?_⟩
  rw [← crit]
  constructor
  · rintro ⟨g,hg,edge⟩
    exact ⟨g,hg,fun t => edge (i t)⟩
  · rintro ⟨g,hg,edge⟩
    exact ⟨g,hg,fun t => edge ⟨t.val,(Set.ext_iff.mp ha t.val).mpr t.property⟩⟩

open JointTopology JointTopology.Bundles HCG
open private fiberChart from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport
theorem bundle : MonoSpec.bundle := by
  intro N j E B _ _ _ _ _ _ D _ _ P red p
  obtain ⟨red⟩ := red
  choose c _ hc using P.covers
  have num : NumerableBundle P := by
    refine ⟨B,fun y => (c y).baseSet,paracompactNumerable _
      (fun y => (c y).isOpen_baseSet) (fun y => ⟨y,hc y⟩),?_⟩
    exact fun y => ⟨P.index y,c y,rfl,fun _ _ => Subsingleton.elim _ _⟩
  constructor
  · intro Y _ _ H s hs
    let F : C(Y × I,B) := ⟨_,H.continuous.comp (HCGMaps.product Y I)⟩
    obtain ⟨l,hl,eq,_⟩ := (Covering.ordinary.{0,0} P num).2.1 Y F s hs
    exact ⟨⟨_,l.continuous.comp HCGMaps.forgetContinuous⟩,hl,fun y t => eq (y,t)⟩
  · intro y
    let e : {a : E // p a = y} ≃ₜ D := fiberChart (c y) y (hc y)
    refine ⟨pullReduction (D := D) ?_ red⟩
    exact { toFun := fun a => e (forgetK a)
            invFun := fun a => forgetK.symm (e.symm a)
            left_inv := fun a => forgetK.injective (e.symm_apply_apply _)
            right_inv := fun a => e.apply_symm_apply _
            continuous_toFun := e.continuous.comp HCGMaps.forgetContinuous
            continuous_invFun := HCGMaps.liftContinuous e.symm.continuous }

section Order
open scoped RealInnerProductSpace OnePoint
open Submodule
-- On the boundary collapse model for the sphere, reflection across
-- the pole line reverses all coordinates of the presenting cube.
open private interiorIso inside collapse inside_range collapse_inside collapse_boundary collapse_surj
  collapse_fiber collapse_continuous from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1

private def revAll {n : ℕ} (t : UnitCube n) : UnitCube n := fun i => unitInterval.symm (t i)

private lemma revClass {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    (odd : Odd (n+1)) (a b : CubeMap (n+1) x)
    (eq : ∀ t, b.val t = a.val (revAll t)) : cubeClass b = (cubeClass a)⁻¹ := by
  have aux (s : Finset (Fin (n+1))) :
      ∃ c : CubeMap (n+1) x,
        (∀ t, c.val t = a.val (fun j => if j ∈ s then unitInterval.symm (t j) else t j)) ∧
        cubeClass c = if Even s.card then cubeClass a else (cubeClass a)⁻¹ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨a,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,cl⟩ := ih
      refine ⟨GenLoop.symmAt i c,?_,?_⟩
      · intro t
        change c.val (fun j => if j = i then unitInterval.symm (t i) else t j) = _
        rw [hc]
        apply congrArg a.val
        funext j
        by_cases h : j = i
        · subst j; simp [hi]
        · simp [h]
      · rw [(P202.Topology.higherGroupConvention n X x).2.2,cl,Finset.card_insert_of_notMem hi]
        by_cases hs : Even s.card <;> simp [Nat.even_add_one,hs]
  obtain ⟨c,hc,cl⟩ := aux Finset.univ
  have he : b = c := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rw [eq,hc]
    simp only [Finset.mem_univ,ite_true]; rfl
  rw [he,cl,Finset.card_univ,Fintype.card_fin,ite_eq_right (Nat.not_even_iff_odd.mpr odd)]

private lemma revInside {n : ℕ} (z : Fin n → ℝ) :
    revAll (inside n z) = inside n (-z) := by
  funext i
  apply Subtype.ext
  simp only [revAll,inside,Pi.map,Function.comp_apply,unitInterval.symm,interiorIso,OrderIso.trans_apply,Pi.neg_apply]
  simp [orderIsoIooNegOneOne,abs_neg]
  ring

open Module
private lemma stereo {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {n : ℕ} (hw : finrank ℝ W = n+1)
    (p : Metric.sphere (0 : W) 1) :
    ∃ e : OnePoint (Fin n → ℝ) ≃ₜ Metric.sphere (0 : W) 1,
      e ∞ = p ∧ ∀ t : UnitCube n, (e (collapse n (revAll t))).val =
        (ℝ ∙ p.val).reflection (e (collapse n t)).val := by
  have hp : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  let : Fact (finrank ℝ W = n+1) := ⟨hw⟩
  have dim : finrank ℝ (Fin n → ℝ) = finrank ℝ (ℝ ∙ p.val)ᗮ := by
    rw [finrank_orthogonal_span_singleton (n := n) (ne_zero_of_mem_unit_sphere p)]
    simp
  obtain ⟨L⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  let e := L.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hp)
  have north : e ∞ = p := rfl
  have fixed : (ℝ ∙ p.val).reflection p.val = p.val :=
    reflection_mem_subspace_eq_self (mem_span_singleton_self _)
  refine ⟨e,north,fun t => ?_⟩
  by_cases ht : t ∈ CubeBoundary n
  · have hr : revAll t ∈ CubeBoundary n := by
      obtain ⟨i,hi⟩ := ht
      exact ⟨i,by rcases hi with h|h <;> simp [revAll,h]⟩
    rw [(collapse_boundary _).mpr ht,(collapse_boundary _).mpr hr,north,fixed]
  obtain ⟨z,rfl⟩ := (inside_range n t).mpr ht
  rw [revInside,collapse_inside,collapse_inside]
  change (stereoInvFun hp (L (-z))).val = (ℝ ∙ p.val).reflection (stereoInvFun hp (L z)).val
  have neg : (ℝ ∙ p.val).reflection (L z : W) = -(L z : W) := by
    rw [reflection_singleton_apply,mem_orthogonal_singleton_iff_inner_right.mp (L z).property]
    simp
  rw [map_neg,stereoInvFun_apply,stereoInvFun_apply,norm_neg,map_smul,map_add,map_smul,
    map_smul,neg,fixed]
  simp

private lemma columnChart {N j r : ℕ} (dim : N = j+(r+3)) (x : Frames N j) :
    ∃ e : OnePoint (Fin (r+2) → ℝ) ≃ₜ ↥(F drop x), e ∞ = pt drop x ∧
      ∀ t, last (e (collapse (r+2) (revAll t))).val =
        (ℝ ∙ last x).reflection (last (e (collapse (r+2) t)).val) := by
  obtain ⟨W,hW,⟨T⟩⟩ := Columns.perpendicularCoordinates (drop x)
  have hw : finrank ℝ W = r+2+1 := by
    rw [T.toLinearEquiv.finrank_eq,finrank_euclideanSpace_fin]
    omega
  have mem (v : Ambient ℝ N) : v ∈ W ↔ ∀ i, ⟪(drop x).val i,v⟫ = 0 := by
    change v ∈ (W : Set _) ↔ _
    rw [hW]; rfl
  let f : UnitComplement (drop x) ≃ₜ Metric.sphere (0 : W) 1 := {
    toFun := fun v => ⟨⟨v.val,(mem _).mpr v.property.2⟩,mem_sphere_zero_iff_norm.mpr v.property.1⟩
    invFun := fun a => ⟨a.val.val,mem_sphere_zero_iff_norm.mp a.property,(mem _).mp a.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let g : ↥(F drop x) ≃ₜ Metric.sphere (0 : W) 1 := (fiberHomeo (drop x)).trans f
  let p := g (pt drop x)
  obtain ⟨e,he,rev⟩ := stereo hw p
  refine ⟨e.trans g.symm, (congrArg g.symm he).trans (g.symm_apply_apply _),fun t => ?_⟩
  have eval (z : OnePoint (Fin (r+2) → ℝ)) : last ((e.trans g.symm) z).val = (e z).val.val :=
    last_join (drop x) (f.symm (e z))
  rw [eval,eval]
  change (e (collapse (r+2) (revAll t))).val.val =
    (ℝ ∙ p.val.val).reflection (e (collapse (r+2) t)).val.val
  rw [rev,reflection_singleton_apply,reflection_singleton_apply]
  rfl
open private reflH refl_cont from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange

variable {N j r : ℕ}
private def axis (u v : Ambient ℝ N) (t : I) :=
  (1 - (t : ℝ)) • u + (t : ℝ) • v

private lemma axis_ne {u v : Ambient ℝ N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫ = 0) (t : I) : axis u v t ≠ 0 := by
  intro e
  have a := congrArg (inner ℝ u) e
  simp [axis,inner_add_right,inner_smul_right,h,hu] at a
  have ht : (t:ℝ) = 1 := by linarith
  simp [axis,ht] at e
  simp [e] at hv

private lemma doubleReflection {n : ℕ} {x : Frames N (j+1)} (a b : CubeMap n x)
    (fixed : ∀ z, drop (a.val z) = drop x)
    (fixed' : ∀ z, drop (b.val z) = drop x)
    (rev : ∀ z, last (b.val z) = (ℝ ∙ last x).reflection (last (a.val z))) :
    cubeClass a = cubeClass b := by
  let u := last (drop x)
  let w := last x
  let v (z : UnitCube n) := last (a.val z)
  have hu : ‖u‖ = 1 := (last_mem _).1
  have hw : ‖w‖ = 1 := (last_mem _).1
  have hv (z) : ‖v z‖ = 1 := (last_mem _).1
  have h (z) (i) : ⟪(drop x).val i,v z⟫ = 0 := by
    rw [← fixed z]; exact (last_mem _).2 _
  let U (p : I × UnitCube n) := axis u (v p.2) p.1
  let W (p : I × UnitCube n) := axis u w p.1
  let R (p : I × UnitCube n) := (reflH (U p)).trans (reflH (W p))
  have cv : Continuous v := last_cont.comp a.val.continuous
  have cu : Continuous U :=
    (continuous_const.sub continuous_fst.subtype_val).smul continuous_const |>.add
      (continuous_fst.subtype_val.smul (cv.comp continuous_snd))
  have cw : Continuous W :=
    (continuous_const.sub continuous_fst.subtype_val).smul continuous_const |>.add
      (continuous_fst.subtype_val.smul continuous_const)
  let H (p : I × UnitCube n) := FirstGroup.rotate (R p) (a.val p.2)
  have ch : Continuous H := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro p
    have ca := (continuous_apply i).comp (continuous_subtype_val.comp
      (a.val.continuous.comp (continuous_snd (X := I))))
    have hU : U p ≠ 0 := axis_ne hu (hv p.2) (h p.2 (Fin.last j)) p.1
    have hW : W p ≠ 0 := axis_ne hu hw ((last_mem x).2 (Fin.last j)) p.1
    have c₁ := refl_cont (x := p) (u := U) (w := fun z => (a.val z.2).val i) cu.continuousAt ca.continuousAt hU
    exact refl_cont (x := p) (u := W) (w := fun z => reflH (U z) ((a.val z.2).val i)) cw.continuousAt c₁ hW
  have same (p : I × UnitCube n) (e : U p = W p) : H p = a.val p.2 := by
    apply Subtype.ext
    funext i
    change reflH (W p) (reflH (U p) ((a.val p.2).val i)) = _
    rw [e]
    exact reflection_reflection _ _
  apply (P202.Topology.higherClassEquality _ _ _ _ _).mpr
  refine ⟨{ toFun := H
            continuous_toFun := ch
            map_zero_left := fun z => same _ (by simp [U,W,axis])
            map_one_left := fun z => ?_
            prop' := fun t z hz => same (t,z) (congrArg (fun y => axis u (last y) t) (a.property z hz)) }⟩
  have form (i) : (H (1,z)).val i = reflH w (reflH (v z) ((a.val z).val i)) := by
    change reflH (W (1,z)) (reflH (U (1,z)) ((a.val z).val i)) = _
    simp [W,U,axis]
  apply extV
  · rw [fixed']
    apply Subtype.ext
    funext i
    change (H (1,z)).val i.castSucc = _
    rw [form,show (a.val z).val i.castSucc = (drop x).val i from
      congrArg (fun y => y.val i) (fixed z)]
    rw [show reflH (v z) ((drop x).val i) = (drop x).val i from
      reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr (h z i))]
    exact reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr
      ((last_mem x).2 i))
  · rw [rev]
    unfold last
    rw [form]
    change reflH w (reflH (v z) (v z)) = (ℝ ∙ w).reflection (v z)
    unfold reflH
    rw [reflection_orthogonalComplement_singleton_eq_neg,map_neg,reflection_orthogonal_apply,neg_neg]

private lemma columnInverse {N j r : ℕ} (h : N = (j+1)+(r+3)) (odd : Odd (r+2))
    (x : Frames N (j+1)) :
    ∃ d : DegreeCoord (r+1) x, let g := inclusion (r+1) x (d.symm (Multiplicative.ofAdd 1))
                               g = g⁻¹ := by
  obtain ⟨e,north,rev⟩ := columnChart h x
  let a : CubeMap (r+2) (pt drop x) :=
    ⟨⟨fun t => e (collapse _ t),e.continuous.comp (collapse_continuous _)⟩,
      fun t ht => (congrArg e ((collapse_boundary t).mpr ht)).trans north⟩
  let b : CubeMap (r+2) x := cubeMap (C1_4.Spec.incl (pt drop x)) a
  have cr : Continuous (revAll (n := r+2)) :=
    continuous_pi fun i => unitInterval.continuous_symm.comp (continuous_apply i)
  let c : CubeMap (r+2) x :=
    ⟨⟨fun t => b.val (revAll t),b.val.continuous.comp cr⟩,fun t ht => b.property _ (by
      obtain ⟨i,hi⟩ := ht
      exact ⟨i,by rcases hi with h|h <;> simp [revAll,h]⟩)⟩
  have inv : cubeClass b = (cubeClass b)⁻¹ :=
    (doubleReflection b c (fun z => (a.val z).property)
      (fun z => (a.val (revAll z)).property) rev).trans (revClass odd b c (fun _ => rfl))
  obtain ⟨i,_,⟨j'⟩⟩ := (FirstGroup.stiefel N (j+1) (r+1) h).2.1.2 (drop x)
  let u : ↥(F drop x) ≃ₜ ↥(Sphere (r+3)) := i.trans j'
  let p := u (pt drop x)
  let f : PointedMap _ _ (pt drop x) p := ⟨⟨u,u.continuous⟩,rfl⟩
  let q := cubeMap f a
  have pres : C2_6.Spec.presentation q := by
    refine ⟨.of_surjective_continuous (u.surjective.comp (e.surjective.comp (collapse_surj _)))
      q.val.continuous,?_,?_⟩
    · intro t
      change u (e (collapse _ t)) = u (pt drop x) ↔ _
      rw [u.injective.eq_iff,← north,e.injective.eq_iff,collapse_boundary]
    · intro t s eq
      exact (collapse_fiber t s (e.injective (u.injective eq))).imp_right fun he =>
        congrArg u ((congrArg e he).trans north)
  obtain ⟨_,d,hd,_⟩ := (C2_6.degree r p).2 q pres
  let D : DegreeCoord (r+1) x :=
    (inducedEquiv (r+1) u (x := pt drop x) rfl).trans d.toMultiplicativeRight
  have one : D (cubeClass a) = Multiplicative.ofAdd 1 := congrArg Multiplicative.ofAdd hd
  refine ⟨D,?_⟩
  rw [← one,D.symm_apply_apply]
  exact inv

theorem orderTwo : MonoSpec.orderTwo := by
  intro N j r h hj odd x
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨D,inv⟩ := columnInverse h odd x
    obtain ⟨_,_,gen,⟨l,hl,_⟩⟩ := FirstGroup.stiefel N (j+1) (r+1) h
    let g := inclusion (r+1) x (D.symm (Multiplicative.ofAdd 1))
    have sq : g ^ (2 : ℤ) = 1 := by
      change g = g⁻¹ at inv
      rw [show (2:ℤ) = ((2:ℕ):ℤ) by rfl,zpow_natCast,pow_two]
      exact mul_eq_one_iff_eq_inv.mpr inv
    have lg : (l x g).toAdd = 1 := by
      unfold g
      rw [hl x D,D.apply_symm_apply]
      simp
    have inj : Function.Injective (l x) := by
      apply (injective_iff_map_eq_one _).mpr
      intro z hz
      obtain ⟨a,rfl⟩ := (gen x).2.1 z
      have even : (2:ℤ) ∣ (D a).toAdd := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
        rw [← hl x D,hz]
        rfl
      obtain ⟨m,hm⟩ := even
      have repr : a = D.symm (Multiplicative.ofAdd 1) ^ (D a).toAdd := by
        apply D.injective
        rw [map_zpow,D.apply_symm_apply]
        apply Multiplicative.toAdd.injective
        simp
      rw [hm] at repr
      rw [repr,map_zpow,zpow_mul,sq,one_zpow]
    have onto : Function.Surjective (l x) := by
      intro z
      have cases' : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases cases' z.toAdd with he|he
      · exact ⟨1,by rw [map_one]; exact Multiplicative.toAdd.injective he.symm⟩
      · exact ⟨g,Multiplicative.toAdd.injective (lg.trans he.symm)⟩
    exact ⟨MulEquiv.ofBijective (l x) ⟨inj,onto⟩,hl x⟩

private lemma uniqueParity {G : Type} [AddGroup G] (a b : G ≃+ ZMod 2) (x : G) :
    a x = b x := by
  have val : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  by_cases hx : x = 0
  · simp [hx]
  exact ((val _).resolve_left (show a x ≠ 0 from fun h => hx (a.injective
    (h.trans (map_zero a).symm)))).trans ((val _).resolve_left
      (show b x ≠ 0 from fun h => hx (b.injective (h.trans (map_zero b).symm)))).symm

theorem parityCoordinates : MonoSpec.parityCoordinates := by
  intro N j r h hj odd X E B _ _ _ f p model
  choose l formula using orderTwo N j r h hj odd
  let coord (x : X) (a : HTransport.Spec.Fiber p (f x))
      (e : Reduction (HTransport.Spec.Fiber p (f x)) N j) : M r a ≃+ ZMod 2 :=
    MulEquiv.toAdditiveLeft ((readEquiv (r+1) e a).trans (l (e.read a)))
  let χ := fun x a => coord x a (Classical.choice (model (f x)))
  refine ⟨χ,fun L x y γ a b z => uniqueParity ((L.T γ a b).trans (χ y b)) (χ x a) z,?_⟩
  intro x a e d z v he
  rw [uniqueParity (χ x a) (coord x a e) z]
  change (l (e.read a) (higherInduced (r+1)
    (⟨e.read,rfl⟩ : PointedMap _ _ a (e.read a)) z.toMul)).toAdd = _
  rw [he,formula _ d]

end Order
open InnerProductSpace
private lemma columnNonzero {N j r : ℕ} (h : N = j+(r+3))
    (k : C(↥(Sphere (r+3)),Frames N j))
    (fix : ∀ z t, drop (k z) = drop (k t))
    (inj : Function.Injective k)
    (onto : ∀ y, ∀ t, drop y = drop (k t) → ∃ z, k z = y)
    (p : ↥(Sphere (r+3))) (q : CubeMap (r+2) p) (hq : C2_6.Spec.presentation q) :
    cubeClass (cubeMap (⟨k,rfl⟩ : PointedMap _ _ p (k p)) q) ≠ 1 := by
  let x := k p
  let m : C(↥(Sphere (r+3)),↥(F drop x)) :=
    ⟨fun z => ⟨k z,fix z p⟩,k.continuous.subtype_mk _⟩
  have im : Function.Injective m := fun u v he => inj (congrArg Subtype.val he)
  have sm : Function.Surjective m := by
    intro y
    obtain ⟨z,hz⟩ := onto y.val p y.property
    exact ⟨z,Subtype.ext hz⟩
  let a := cubeMap (⟨m,rfl⟩ : PointedMap _ _ p (pt drop x)) q
  obtain ⟨_,bun,gen,_⟩ := FirstGroup.stiefel N j (r+1) h
  obtain ⟨i,_,⟨f⟩⟩ := bun.2 (drop x)
  let e : ↥(F drop x) ≃ₜ ↥(Sphere (r+3)) := i.trans f
  let u := cubeMap (⟨⟨e,e.continuous⟩,rfl⟩ :
    PointedMap _ _ (pt drop x) (e (pt drop x))) a
  have pres : C2_6.Spec.presentation u := by
    refine ⟨.of_surjective_continuous (e.surjective.comp (sm.comp hq.1.surjective))
      u.val.continuous,?_,?_⟩
    · intro t
      change e (m (q.val t)) = e (m p) ↔ _
      rw [e.injective.eq_iff,im.eq_iff,hq.2.1]
    · intro t s eq
      exact (hq.2.2 t s (im (e.injective eq))).imp_right (congrArg (fun w => e (m w)))
  obtain ⟨_,d,hd,_⟩ := (C2_6.degree r _).2 u pres
  let D : DegreeCoord (r+1) x :=
    (inducedEquiv (r+1) e (x := pt drop x) rfl).trans d.toMultiplicativeRight
  intro hz
  have bad := (gen x).2.2.1 D (cubeClass a) hz
  change Even (d (Additive.ofMul (cubeClass u))) at bad
  rw [hd] at bad
  exact Int.not_even_one bad

set_option synthInstance.maxHeartbeats 90000 in
private lemma moveColumn {N j r : ℕ} (h : N = j+(r+3))
    (P : C(↥(Disk (r+3)),V ℝ N j))
    (Q : ↥(Disk (r+3)) → Ambient ℝ (r+3) →ₗᵢ[ℝ] Ambient ℝ N)
    (cq : Continuous (fun z : ↥(Disk (r+3)) × Ambient ℝ (r+3) => Q z.1 z.2))
    (rangeQ : ∀ t v, v ∈ Set.range (Q t) ↔ ∀ i, inner ℝ ((P t).val i) v = 0)
    (u : C(↥(Sphere (r+3)),↥(Sphere (r+3)))) (H : (ContinuousMap.id _).Homotopy u)
    (a : C(↥(Sphere (r+3)),Frames N j))
    (pre : ∀ z, drop (a z) = P (boundaryInclusion _ z))
    (col : ∀ z, last (a z) = Q (boundaryInclusion _ z) (u z).val)
    (p : ↥(Sphere (r+3))) (q : CubeMap (r+2) p) (hq : C2_6.Spec.presentation q) :
    cubeClass (cubeMap (⟨a,rfl⟩ : PointedMap _ _ p (a p)) q) ≠ 1 := by
  let S := ↥(Sphere (r+3))
  let D := ↥(Disk (r+3))
  let v (w : D) (z : S) : UnitComplement (P w) :=
    ⟨Q w z.val,(Q w).norm_map _ |>.trans (mem_sphere_zero_iff_norm.mp z.property),
      (rangeQ w _).mp ⟨_,rfl⟩⟩
  let J : C(D × S,Frames N j) :=
    ⟨fun z => JointTopology.Bundles.Stages.join (P z.1) (v z.1 z.2),
      join_cont (a := fun z : D × S => P z.1) (v := fun z => v z.1 z.2)
        (P.continuous.comp continuous_fst) (cq.comp (continuous_fst.prodMk continuous_snd.subtype_val))⟩
  let o : D := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let k : C(S,Frames N j) :=
    ⟨fun z => J (o,z),J.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have base (z) : drop (k z) = P o := drop_join _ _
  have endcol (z) : last (k z) = Q o z.val := last_join _ (v o z)
  have inj : Function.Injective k := fun z t eq => Subtype.ext ((Q o).injective
    ((endcol z).symm.trans ((congrArg last eq).trans (endcol t))))
  have onto (y : Frames N j) t (hy : drop y = drop (k t)) : ∃ z, k z = y := by
    rw [base] at hy
    obtain ⟨w,hw⟩ := (rangeQ o (last y)).mpr (by rw [← hy]; exact (last_mem y).2)
    let z : S := ⟨w,mem_sphere_zero_iff_norm.mpr
      (((Q o).norm_map w).symm.trans ((congrArg norm hw).trans (last_mem y).1))⟩
    exact ⟨z,extV ((base z).trans hy.symm) ((endcol z).trans hw)⟩
  let radial (z : I × S) : D :=
    ⟨(z.1 : ℝ) • z.2.val,by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1,
        mem_sphere_zero_iff_norm.mp z.2.property,mul_one]
      exact z.1.property.2⟩
  have cr : Continuous radial :=
    (continuous_fst.subtype_val.smul continuous_snd.subtype_val).subtype_mk _
  let G : k.Homotopy a :=
    { toFun := fun z => J (radial z,H z)
      continuous_toFun := J.continuous.comp (cr.prodMk H.continuous)
      map_zero_left := fun z => by
        rw [H.apply_zero,show radial (0,z) = o from Subtype.ext (zero_smul ℝ _)]
        rfl
      map_one_left := fun z => by
        rw [H.apply_one,show radial (1,z) = boundaryInclusion _ z from Subtype.ext (one_smul ℝ _)]
        exact extV ((drop_join _ _).trans (pre z).symm)
          ((last_join _ (v _ (u z))).trans (col z).symm) }
  obtain ⟨T,_,eq⟩ := P202.Topology.higherUnbasedHomotopy (r+1) _ _ k a G p
  have nz := columnNonzero h k (fun z t => (base z).trans (base t).symm) inj onto p q hq
  intro he
  apply nz
  apply T.injective
  rw [map_one]
  exact (DFunLike.congr_fun eq (cubeClass q)).trans he

theorem rankDrop : MonoSpec.rankDrop := by
  intro N j r h hj odd g L cg hg dg
  obtain ⟨δ,hδ,small⟩ := transverse _ g L cg hg dg
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ lt b P Q cq rangeQ pre col p q hq
  obtain ⟨u,hu,⟨H⟩⟩ := small ρ hρ lt
  obtain ⟨R,read,_⟩ := gram N j
  let a := R.read.comp b
  have prefixEq (z) : drop (a z) = P (boundaryInclusion _ z) := by
    apply Subtype.ext
    funext i
    change (R.read (b z)).val i.castSucc = _
    rw [read,pre]
  have lastEq (z) : last (a z) = Q (boundaryInclusion _ z) (u z).val := by
    change (R.read (b z)).val (Fin.last j) = _
    rw [read,gramSchmidtNormed,col,hu,NormedSpace.normalize,map_smul,
      LinearIsometry.norm_map]
    rw [map_smul (Q _)]
    rfl
  have nz := moveColumn h P Q cq rangeQ u H a prefixEq lastEq p q hq
  obtain ⟨l,_⟩ := orderTwo N j r h hj odd (a p)
  let T := readEquiv (r+1) R (b p)
  refine ⟨⟨MulEquiv.toAdditiveLeft (T.trans l)⟩,?_⟩
  intro χ
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  apply (two _).resolve_left
  intro bad
  have e := χ.injective (bad.trans (map_zero χ).symm)
  exact nz ((congrArg T (congrArg Additive.toMul e)).trans (map_one T))
open JointTopology.CellQuotients JointTopology.Incidence HObChange.Spec
open P202.Topology.DiskBoundaryFilling

theorem linkingSum : MonoSpec.linkingSum := by
  intro N j r h hj odd X E B _ _ _ _ _ _ _ f p hp model dim A b
  obtain ⟨L,a,cw,R,W,Q,e,res,crit⟩ := cellular N j r h f p hp model dim A b
  obtain ⟨χ,inv,_⟩ := parityCoordinates N j r h hj odd f p model
  refine ⟨L,a,cw,R,W,Q,e,χ,res,?_⟩
  intro s₀ s hs d x k hk i v D
  let o : Values A b (a b) r (r+3) := fun c _ => (χ b (a b)).symm (v c)
  have ho : IsObstruction L Q s o := by
    constructor
    · intro c l l' g _
      apply (L.T (pathClass g) (a b) (a b)).injective
      rw [AddEquiv.apply_symm_apply]
      exact (χ b (a b)).injective (inv L (pathClass g) (a b) (a b) (o c l))
    · intro c
      refine ⟨k c,_,i c,hk c,rfl,?_⟩
      intro l g _
      apply (χ (x c) (k c Q.pole)).injective
      rw [inv]
      exact (χ b (a b)).apply_symm_apply _
  obtain ⟨z,hz,_⟩ := C3_10.encode W HCellularCover.comparison e o ho.1
  have real : Realizes W Q e s z := ⟨o,ho,hz⟩
  refine ⟨z,real,?_,?_,?_⟩
  · rw [crit s₀ s z hs real,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rfl
  · intro c hc
    let q : CubeSpherePresentation (r+1) :=
      ⟨Q.q,Q.pole,Q.quotient.surjective,fun z => (Q.boundary z).mpr,
        fun z t eq => (Q.injective z t eq).imp_right fun hz =>
          ⟨(Q.boundary z).mp hz,(Q.boundary t).mp (eq.symm.trans hz)⟩⟩
    have eq : cubeClass (i c) = 1 := (HObCo.bounds_iff q (k c)).mp hc
    unfold v
    rw [eq]
    exact map_zero _
  · intro ι _ c g chain cycle
    obtain ⟨ev,he,read⟩ := evaluation W e (χ b (a b)).toAddMonoidHom ι c g cycle
    refine ⟨ev,he,(read Q s o z ho hz).trans ?_⟩
    exact Finset.sum_congr rfl fun t _ => (χ b (a b)).apply_symm_apply _
set_option synthInstance.maxHeartbeats 90000 in
theorem shrinkLink : MonoSpec.shrinkLink := by
  intro E B Y _ _ _ m p a s U u hu cu edge ρ hρ h1 k hk
  let D : C(↥(Disk m) × I,↥(Disk m)) :=
    ⟨fun z => ⟨(1-(z.2 : ℝ)) • z.1.val,by
        rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr z.2.property.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ z.2.property.1)).trans
          (by simpa only [dist_zero_right] using Metric.mem_closedBall.mp z.1.property)⟩,by fun_prop⟩
  let w (z : ↥(Sphere m) × I) := (1-(z.2 : ℝ)*(1-ρ)) • z.1.val
  have cw : Continuous (u ∘ w) := by
    refine cu.comp_continuous (by unfold w; fun_prop) ?_
    intro z
    have ht := z.2.property
    have ha := mul_le_of_le_one_left (sub_nonneg.mpr h1) ht.2
    have hb := mul_nonneg ht.1 (sub_nonneg.mpr h1)
    change 0 < ‖w z‖ ∧ ‖w z‖ ≤ 1
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),
      mem_sphere_zero_iff_norm.mp z.1.property,mul_one]
    constructor <;> linarith
  let b : C(↥(Sphere m),Disk m) :=
    ⟨boundaryInclusion _,continuous_subtype_val.subtype_mk _⟩
  let H : C(↥(Sphere m) × I,E) :=
    ⟨fun z => U (D (b z.1,z.2),u (w z)),
      U.continuous.comp ((D.continuous.comp
        ((b.continuous.comp continuous_fst).prodMk continuous_snd)).prodMk cw)⟩
  have h0 (z) : D (z,0) = z := by apply Subtype.ext; simp [D]
  have he (z) : D (z,1) = HObCo.Spec.center _ := by apply Subtype.ext; simp [D,HObCo.Spec.center]
  refine ⟨D,H,h0,he,?_,?_,fun z t => hu _ _⟩
  · intro z
    change U (D (b z,0),u (w (z,0))) = _
    rw [h0,show w (z,0) = z.val by simp [w]]
    exact edge z
  · intro z
    change U (D (b z,1),u (w (z,1))) = _
    rw [he,show w (z,1) = ρ • z.val by simp [w],hk]

theorem puncture : MonoSpec.puncture := by
  intro N j r h hj odd g L cg hg dg
  obtain ⟨δ,hδ,small⟩ := rankDrop N j r h hj odd g L cg hg dg
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ lt h1 b P Q cq rangeQ pre col E B _ _ p a s U e u hover he cu edge link k
  constructor
  · refine shrinkLink _ p a s U u hover cu edge ρ hρ h1 k ?_
    intro z
    exact (he (b z)).trans (congrArg (fun y => U (HObCo.Spec.center _,y)) (link z))
  intro O χ i
  let q : CubeMap (r+2) O.pole := ⟨O.q,fun z hz => (O.boundary z).mpr hz⟩
  have hq : C2_6.Spec.presentation q := ⟨O.quotient,O.boundary,O.injective⟩
  have one := (small ρ hρ lt b P Q cq rangeQ pre col O.pole q hq).2
  let T := inducedEquiv (r+1) e (x := b O.pole) (y := k O.pole) rfl
  exact one (T.toAdditive.trans χ)
set_option synthInstance.maxHeartbeats 95000
section Jet
open Module Submodule
variable {N j n : ℕ}

private lemma splitColumns (h : N = j+n) (u : Fin j → Ambient ℝ N)
    (L : Ambient ℝ n →ₗ[ℝ] Ambient ℝ N) (li : LinearIndependent ℝ u)
    (tr : ∀ z, L z ∈ span ℝ (Set.range u) → z = 0) :
    ∃ e : ((Fin j → ℝ) × Ambient ℝ n) ≃ₗ[ℝ] Ambient ℝ N,
      (∀ i, e (Pi.single i 1,0) = u i) ∧ ∀ z, e (0,z) = L z := by
  let F := Fintype.linearCombination ℝ u
  let T := F.coprod L
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨x,z⟩ hz
    change F x + L z = 0 at hz
    have h0 : z = 0 := by
      apply tr
      rw [← Fintype.range_linearCombination]
      exact ⟨-x,(map_neg F x).trans (eq_neg_of_add_eq_zero_right hz).symm⟩
    subst z
    rw [map_zero,add_zero] at hz
    exact Prod.ext (li.fintypeLinearCombination_injective (hz.trans (map_zero F).symm)) rfl
  have dim : finrank ℝ ((Fin j → ℝ) × Ambient ℝ n) = finrank ℝ (Ambient ℝ N) := by
    rw [finrank_prod,finrank_pi,Fintype.card_fin,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,h]
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq T inj dim,?_,?_⟩
  · intro i
    change F (Pi.single i 1) + L 0 = _
    simp [F,Fintype.linearCombination_apply,Pi.single_apply]
  · intro z
    change F 0 + L z = _
    rw [map_zero,zero_add]

private def changeAmbient (j : ℕ) (e : Ambient ℝ N ≃ₗ[ℝ] Ambient ℝ N) :
    Injections N j ≃ₜ Injections N j :=
  let act (f : Ambient ℝ N ≃ₗ[ℝ] Ambient ℝ N) (x : Injections N j) : Injections N j :=
    ⟨f ∘ x.val,((linearIndependent_iff_injective_fintypeLinearCombination.mpr x.property).map'
      f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)).fintypeLinearCombination_injective⟩
  { toFun := act e
    invFun := act e.symm
    left_inv := fun _ => Subtype.ext (funext fun _ => e.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (funext fun _ => e.apply_symm_apply _)
    continuous_toFun := (continuous_pi fun i => e.continuous_of_finiteDimensional.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := (continuous_pi fun i => e.symm.continuous_of_finiteDimensional.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _ }

private lemma jetModel {r : ℕ} (h : N = j+(r+3)) (u : Fin j → Ambient ℝ N)
    (L : Ambient ℝ (r+3) →ₗ[ℝ] Ambient ℝ N) (li : LinearIndependent ℝ u)
    (tr : ∀ z, L z ∈ span ℝ (Set.range u) → z = 0) :
    ∃ m : C(↥(Sphere (r+3)),Injections N j),
      (∀ z, (m z).val = Fin.snoc u (L z.val)) ∧
      ∀ (p : ↥(Sphere (r+3))) (q : CubeMap (r+2) p), C2_6.Spec.presentation q →
        cubeClass (cubeMap (⟨m,rfl⟩ : PointedMap _ _ p (m p)) q) ≠ 1 := by
  obtain ⟨x⟩ := (FirstGroup.stiefel N j (r+1) h).1.1
  let a := drop x
  obtain ⟨W,hw,⟨T⟩⟩ := Columns.perpendicularCoordinates a
  have dim : finrank ℝ W = r+3 := by
    rw [T.toLinearEquiv.finrank_eq,finrank_euclideanSpace_fin]
    omega
  let B := ((stdOrthonormalBasis ℝ W).reindex (finCongr dim)).repr.symm
  let Q := W.subtypeₗᵢ.comp B.toLinearIsometry
  have mem (v : Ambient ℝ N) : v ∈ W ↔ ∀ i, ⟪a.val i,v⟫ = 0 := by
    change v ∈ (W : Set _) ↔ _
    rw [hw]; rfl
  have tq (z) (hz : Q z ∈ span ℝ (Set.range a.val)) : z = 0 := by
    have ort : ∀ y ∈ span ℝ (Set.range a.val), ⟪y,Q z⟫ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨i,rfl⟩ := hy; exact (mem _).mp (B z).property i
      | zero => simp
      | add _ _ _ _ hx hy => simp [inner_add_left,hx,hy]
      | smul _ _ _ hx => simp [inner_smul_left,hx]
    exact Q.injective ((inner_self_eq_zero.mp (ort _ hz)).trans (map_zero Q).symm)
  obtain ⟨A,ha,qa⟩ := splitColumns h a.val Q.toLinearMap a.property.linearIndependent tq
  obtain ⟨D,hd,qd⟩ := splitColumns h u L li tr
  let e := A.symm.trans D
  have he (i) : e (a.val i) = u i := by
    change D (A.symm _) = _
    rw [← ha,A.symm_apply_apply,hd]
  have eq (z) : e (Q z) = L z := by
    change D (A.symm (Q.toLinearMap z)) = _
    rw [← qa,A.symm_apply_apply,qd]
  let v (z : ↥(Sphere (r+3))) : UnitComplement a :=
    ⟨Q z.val,(Q.norm_map _).trans (mem_sphere_zero_iff_norm.mp z.property),
      (mem _).mp (B z.val).property⟩
  let k : C(↥(Sphere (r+3)),Frames N j) :=
    ⟨fun z => JointTopology.Bundles.Stages.join a (v z),
      join_cont (a := fun _ => a) (v := v) continuous_const (Q.continuous.comp continuous_subtype_val)⟩
  have base (z) : drop (k z) = a := drop_join _ _
  have col (z) : last (k z) = Q z.val := last_join _ _
  have inj : Function.Injective k := fun z t eq => Subtype.ext (Q.injective
    ((col z).symm.trans ((congrArg last eq).trans (col t))))
  have onto (y : Frames N j) t (hy : drop y = drop (k t)) : ∃ z, k z = y := by
    rw [base] at hy
    let w : W := ⟨last y,(mem _).mpr (by rw [← hy]; exact (last_mem y).2)⟩
    let z : ↥(Sphere (r+3)) := ⟨B.symm w,mem_sphere_zero_iff_norm.mpr
      ((B.symm.norm_map w).trans (last_mem y).1)⟩
    exact ⟨z,extV ((base z).trans hy.symm)
      ((col z).trans (congrArg Subtype.val (B.apply_symm_apply w)))⟩
  obtain ⟨R,_,inc,_⟩ := gram N j
  let E := changeAmbient j e
  let m : C(↥(Sphere (r+3)),Injections N j) :=
    ⟨fun z => E (R.includeFrame (k z)),E.continuous.comp (R.includeFrame.continuous.comp k.continuous)⟩
  refine ⟨m,?_,?_⟩
  · intro z
    change e ∘ (R.includeFrame (k z)).val = _
    rw [inc]
    funext i
    cases i using Fin.lastCases with
    | last => rw [Function.comp_apply,Fin.snoc_last]; exact (congrArg e (col z)).trans (eq _)
    | cast i => rw [Function.comp_apply,Fin.snoc_castSucc]; exact (congrArg (fun w : V ℝ N j => e (w.val i)) (base z)).trans (he i)
  intro p q hq bad
  let F : C(Injections N j,Frames N j) :=
    ⟨fun y => R.read (E.symm y),R.read.continuous.comp E.symm.continuous⟩
  have ret (z) : F (m z) = k z :=
    (congrArg R.read (E.symm_apply_apply _)).trans (R.retract _)
  let f : PointedMap _ _ (m p) (k p) := ⟨F,ret p⟩
  have H := congrArg (higherInduced (r+1) f) bad
  rw [map_one] at H
  apply columnNonzero h k (fun z t => (base z).trans (base t).symm) inj onto p q hq
  refine Eq.trans ?_ H
  exact congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun t => (ret (q.val t)).symm))

private lemma nearby (m : C(↥(Sphere n), Injections N j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : C(↥(Sphere n), Fin (j+1) → Ambient ℝ N),
    (∀ z, ‖w z - (m z).val‖ < ε) →
    ∃ b : C(↥(Sphere n),Injections N j), (∀ z, (b z).val = w z) ∧ m.Homotopic b := by
  let Y := Fin (j+1) → Ambient ℝ N
  let S := ↥(Sphere n)
  let U := {v : Y | LinearIndependent ℝ v}
  have op : IsOpen U := isOpen_setOfPred_linearIndependent
  let F (t : Y × S) := (m t.2).val + t.1
  have cf : Continuous F := (m.continuous.comp continuous_snd).subtype_val.add continuous_fst
  obtain ⟨A,B,o,_,ha,hb,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Y))) (isCompact_univ (X := S))
    (op.preimage cf) (by
      rintro ⟨y,z⟩ ⟨hy,_⟩
      change y = 0 at hy
      subst y
      change LinearIndependent ℝ ((m z).val + 0)
      rw [add_zero]
      exact linearIndependent_iff_injective_fintypeLinearCombination.mpr (m z).property)
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (ha (Set.mem_singleton _)))
  refine ⟨ε,hε,?_⟩
  intro w hw
  let G (t : I × S) := (m t.2).val + (t.1 : ℝ) • (w t.2 - (m t.2).val)
  have li (t : I × S) : LinearIndependent ℝ (G t) := by
    apply h (a := ((t.1 : ℝ) • (w t.2 - (m t.2).val),t.2))
    refine ⟨sub ?_,hb (Set.mem_univ _)⟩
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.1.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.1.property.2) (hw _)
  let H : C(I × S,Injections N j) :=
    ⟨fun t => ⟨G t,(li t).fintypeLinearCombination_injective⟩,by
      apply Continuous.subtype_mk
      exact (m.continuous.comp continuous_snd).subtype_val.add (continuous_fst.subtype_val.smul
        ((w.continuous.comp continuous_snd).sub (m.continuous.comp continuous_snd).subtype_val))⟩
  refine ⟨⟨fun z => H (1,z),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_,
    ⟨⟨H,?_,fun _ => rfl⟩⟩⟩
  · intro z
    change G (1,z) = _
    simp [G]
  · intro z
    apply Subtype.ext
    change G (0,z) = _
    simp [G]

private lemma rescale (b : C(↥(Sphere n),Injections N j)) (c : Fin (j+1) → ℝ)
    (hc : ∀ i, 0 < c i) :
    ∃ a : C(↥(Sphere n),Injections N j),
      (∀ z i, (a z).val i = c i • (b z).val i) ∧ b.Homotopic a := by
  let f (t : I) (i : Fin (j+1)) := (1 - (t:ℝ)) + t.val * c i
  have pos (t i) : 0 < f t i := by
    unfold f
    rcases lt_or_eq_of_le t.property.2 with lt|eq
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr lt) (mul_nonneg t.property.1 (hc i).le)
    · rw [eq,sub_self,zero_add,one_mul]; exact hc i
  let G (t : I × ↥(Sphere n)) := fun i => f t.1 i • (b t.2).val i
  have li (t) : LinearIndependent ℝ (G t) :=
    (linearIndependent_iff_injective_fintypeLinearCombination.mpr (b t.2).property).units_smul
      (fun i => Units.mk0 (f t.1 i) (pos t.1 i).ne')
  let H : C(I × ↥(Sphere n),Injections N j) :=
    ⟨fun t => ⟨G t,(li t).fintypeLinearCombination_injective⟩,by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact ((continuous_const.sub continuous_fst.subtype_val).add
        (continuous_fst.subtype_val.mul continuous_const)).smul
        ((continuous_apply i).comp (b.continuous.comp continuous_snd).subtype_val)⟩
  refine ⟨⟨fun z => H (1,z),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_,
    ⟨⟨H,?_,fun _ => rfl⟩⟩⟩
  · intro z i
    change G (1,z) i = _
    simp [G,f]
  · intro z
    apply Subtype.ext
    funext i
    change G (0,z) i = _
    simp [G,f]

theorem jetLink : MonoSpec.jetLink := by
  intro N j r h hj odd A L ca li hz df tr
  obtain ⟨m,hm,nz⟩ := jetModel h _ L.toLinearMap li tr
  obtain ⟨ε,hε,near⟩ := nearby m
  have bound := (hasFDerivAt_iff_isLittleO_nhds_zero.mp df).bound (half_pos hε)
  have close : ∀ᶠ x in 𝓝 0, ‖A x - A 0‖ < ε := by
    have c := ca.self_of_nhds
    exact (c.eventually (Metric.ball_mem_nhds _ hε)).mono fun x hx => by
      simpa only [Metric.mem_ball,dist_eq_norm] using hx
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp (ca.and (close.and bound))
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ lt
  let S := ↥(Sphere (r+3))
  let v (z : S) := ρ • z.val
  have nv (z) : ‖v z‖ = ρ := by
    rw [show v z = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,
      mem_sphere_zero_iff_norm.mp z.property,mul_one]
  have ok (z) := small (show v z ∈ Metric.ball 0 δ by rwa [Metric.mem_ball,dist_zero_right,nv])
  have cv : Continuous v := (continuous_const (y := ρ)).smul continuous_subtype_val
  have cA : Continuous (A ∘ v) := continuous_iff_continuousAt.mpr fun z =>
    (ok z).1.comp cv.continuousAt
  let c (i : Fin (j+1)) : ℝ := if i = Fin.last j then ρ else 1
  have pos (i) : 0 < c i := by unfold c; split <;> positivity
  let w : C(S,Fin (j+1) → Ambient ℝ N) := ⟨fun z i => (c i)⁻¹ • A (v z) i,
    continuous_pi fun i => (continuous_const (y := (c i)⁻¹)).smul ((continuous_apply i).comp cA)⟩
  have approx (z) : ‖w z - (m z).val‖ < ε := by
    rw [hm,pi_norm_lt_iff hε]
    intro i
    change ‖(c i)⁻¹ • A (v z) i - (Fin.snoc (Fin.init (A 0)) (L z.val) :
      Fin (j+1) → Ambient ℝ N) i‖ < ε
    cases i using Fin.lastCases with
    | cast i =>
      rw [Fin.snoc_castSucc,show c i.castSucc = 1 from ite_eq_right (Fin.castSucc_ne_last i),
        inv_one,one_smul]
      exact (pi_norm_lt_iff hε).mp (ok z).2.1 i.castSucc
    | last =>
      have err : ‖A (v z) (Fin.last j) - ρ • L z.val‖ ≤ ε/2 * ρ := by
        have he := (ok z).2.2
        rw [nv] at he
        simpa [hz,v] using he
      rw [Fin.snoc_last,show c (Fin.last j) = ρ from ite_eq_left rfl,
        show ρ⁻¹ • A (v z) (Fin.last j) - L z.val =
          ρ⁻¹ • (A (v z) (Fin.last j) - ρ • L z.val) by
            rw [smul_sub,inv_smul_smul₀ hρ.ne'],
        norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_lt_iff₀ hρ]
      nlinarith
  obtain ⟨y,hy,hom⟩ := near w approx
  obtain ⟨b,hb,hby⟩ := rescale y c pos
  refine ⟨b,?_,?_⟩
  · intro z
    funext i
    rw [hb,hy]
    exact smul_inv_smul₀ (pos i).ne' _
  intro p q hq
  obtain ⟨H⟩ := hom.trans hby
  obtain ⟨T,_,eq⟩ := P202.Topology.higherUnbasedHomotopy (r+1) _ _ m b H p
  obtain ⟨R,_⟩ := gram N j
  obtain ⟨l,_⟩ := orderTwo N j r h hj odd (R.read (b p))
  refine ⟨⟨MulEquiv.toAdditiveLeft ((readEquiv (r+1) R (b p)).trans l)⟩,?_⟩
  intro χ
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  apply (two _).resolve_left
  intro bad
  have e := χ.injective (bad.trans (map_zero χ).symm)
  apply nz p q hq
  apply T.injective
  rw [map_one]
  exact (DFunLike.congr_fun eq (cubeClass q)).trans (congrArg Additive.toMul e)

end Jet
section Normal
open Module Submodule Filter
open MonoSpec (Injections Source Operators imageSpace NormalOnto RankTransverse columns)
variable {N j n : ℕ}

private lemma prefixBasis (a : Operators N j) (rank : finrank ℝ (imageSpace a) = j) :
    ∃ u : Fin j → Source j, LinearIndependent ℝ (a ∘ u) ∧
      span ℝ (Set.range (a ∘ u)) = imageSpace a := by
  let b := finBasisOfFinrankEq ℝ (imageSpace a) rank
  choose u hu using fun i => (b i).property
  have li : LinearIndependent ℝ (a ∘ u) := by
    have e : a ∘ u = (imageSpace a).subtype ∘ b := funext hu
    rw [e]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (imageSpace a).subtype_injective)
  refine ⟨u,li,Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  · rw [finrank_span_eq_card li,Fintype.card_fin,rank]

private lemma tangentImage {a C : Operators N j} (rank : finrank ℝ (imageSpace a) = j)
    {γ : ℝ → Operators N j} (zero : γ 0 = a) (der : HasDerivAt γ C 0)
    (sing : ∀ᶠ t in 𝓝 0, ¬ Function.Injective (γ t))
    (w : Source j) (hw : a w = 0) : C w ∈ imageSpace a := by
  obtain ⟨u,li,sp⟩ := prefixBasis a rank
  by_contra bad
  have ind : LinearIndependent ℝ (Fin.snoc (a ∘ u) (C w) : Fin (j+1) → Ambient ℝ N) :=
    linearIndependent_finSnoc.mpr ⟨li,by rwa [sp]⟩
  let v (t : ℝ) : Fin (j+1) → Ambient ℝ N := Fin.snoc (γ t ∘ u) (t⁻¹ • γ t w)
  have lim : Tendsto v (𝓝[≠] 0) (𝓝 (Fin.snoc (a ∘ u) (C w))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases i using Fin.lastCases with
    | cast i =>
      simp only [v,Fin.snoc_castSucc,Function.comp_apply]
      have h := (der.continuousAt.clm_apply (continuousAt_const (y := u i))).tendsto
      rw [zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    | last =>
      have h := (der.clm_apply (hasDerivAt_const (x := (0:ℝ)) w)).tendsto_slope_zero
      simpa only [v,Fin.snoc_last,zero_add,zero,hw,sub_zero,map_zero,add_zero] using h
  obtain ⟨t,ht,hn⟩ := ((lim.eventually ind.eventually).and
    (sing.filter_mono nhdsWithin_le_nhds)).exists
  have sub : span ℝ (Set.range (v t)) ≤ imageSpace (γ t) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i using Fin.lastCases with
    | cast i => exact ⟨u i,by simp [v]⟩
    | last => exact ⟨t⁻¹ • w,by simp [v]⟩
  have h₁ := Submodule.finrank_mono sub
  rw [finrank_span_eq_card ht,Fintype.card_fin] at h₁
  have h₂ := (γ t).toLinearMap.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h₂
  change j + 1 ≤ finrank ℝ (LinearMap.range (γ t).toLinearMap) at h₁
  exact hn (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)))

theorem normalCriterion : MonoSpec.normalCriterion := by
  intro N j n a D rank tr w hw ha y
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hw)
  let C := ℓ.smulRight (‖w‖⁻¹ • y)
  have eq : C w = y := by
    change ℓ w • ‖w‖⁻¹ • y = y
    rw [hℓ]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) _
  obtain ⟨v,γ,h₀,hγ,h⟩ := tr C
  exact ⟨v,by rw [← eq]; exact tangentImage rank h₀ hγ h w ha⟩

private lemma adaptBasis {a : Operators N j} {D : Ambient ℝ n →L[ℝ] Operators N j}
    (dim : N = j+n) (rank : finrank ℝ (imageSpace a) = j) (tr : NormalOnto a D) :
    ∃ b : Fin (j+1) → Source j, LinearIndependent ℝ b ∧
      LinearIndependent ℝ (Fin.init (a ∘ b)) ∧ a (b (Fin.last j)) = 0 ∧
      ∀ v, D v (b (Fin.last j)) ∈ span ℝ (Set.range (Fin.init (a ∘ b))) → v = 0 := by
  obtain ⟨u,li,sp⟩ := prefixBasis a rank
  have ne : LinearMap.ker a.toLinearMap ≠ ⊥ := by
    intro h
    have c := a.toLinearMap.finrank_range_add_finrank_ker
    rw [h,finrank_bot,finrank_pi,Fintype.card_fin] at c
    unfold imageSpace at rank
    omega
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  change a w = 0 at hw
  have hu : w ∉ span ℝ (Set.range u) := by
    rw [← Fintype.range_linearCombination]
    rintro ⟨c,rfl⟩
    have hc : Fintype.linearCombination ℝ (a ∘ u) c = 0 := by
      simpa [Fintype.linearCombination_apply,map_sum] using hw
    have h0 := li.fintypeLinearCombination_injective (hc.trans (map_zero _).symm)
    exact hn (by rw [h0,map_zero])
  let b : Fin (j+1) → Source j := Fin.snoc u w
  have last : b (Fin.last j) = w := Fin.snoc_last ..
  have init : Fin.init (a ∘ b) = a ∘ u := funext fun i => congrArg a (Fin.snoc_castSucc ..)
  refine ⟨b,linearIndependent_finSnoc.mpr ⟨li.of_comp a.toLinearMap,hu⟩,
    init.symm ▸ li,by rw [last,hw],?_⟩
  let T := (Fintype.linearCombination ℝ (a ∘ u)).coprod (D.flip w).toLinearMap
  have onto : Function.Surjective T := by
    intro y
    obtain ⟨v,hv⟩ := tr w hn hw y
    rw [← sp,← Fintype.range_linearCombination] at hv
    obtain ⟨c,hc⟩ := hv
    exact ⟨(c,v),show Fintype.linearCombination ℝ (a ∘ u) c + D v w = y from
      by rw [hc,sub_add_cancel]⟩
  have dims : finrank ℝ ((Fin j → ℝ) × Ambient ℝ n) = finrank ℝ (Ambient ℝ N) := by
    rw [finrank_prod,finrank_pi,Fintype.card_fin,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,dim]
  have inj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto
  intro v hv
  rw [last,init,← Fintype.range_linearCombination] at hv
  obtain ⟨c,hc⟩ := hv
  have eq : T (0,v) = T (c,0) := by
    change Fintype.linearCombination ℝ (a ∘ u) 0 + D v w =
      Fintype.linearCombination ℝ (a ∘ u) c + D 0 w
    rw [hc,map_zero,map_zero,zero_apply,zero_add,add_zero]
  exact congrArg Prod.snd (inj eq)

private def onBasis (b : Fin (j+1) → Source j) (li : LinearIndependent ℝ b) :
    C(Injections N j,Injections N j) :=
  ⟨fun y => ⟨_,(li.map' (Fintype.linearCombination ℝ y.val)
    (LinearMap.ker_eq_bot.mpr y.property)).fintypeLinearCombination_injective⟩,by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      simp only [Function.comp_apply,Fintype.linearCombination_apply]
      exact continuous_finsetSum _ (fun l _ => (continuous_const (y := b i l)).smul
        ((continuous_apply l).comp (continuous_subtype_val (p := fun v : Fin (j+1) → Ambient ℝ N => Function.Injective (Fintype.linearCombination ℝ v)))))⟩

private lemma onBasis_apply (b : Fin (j+1) → Source j) (li : LinearIndependent ℝ b)
    {y : Injections N j} {a : Operators N j} (h : y.val = columns a) :
    (onBasis b li y).val = a ∘ b := by
  funext i
  change Fintype.linearCombination ℝ y.val (b i) = a (b i)
  rw [h,Fintype.linearCombination_apply]
  unfold columns
  rw [← show a (∑ k, b i k • (Pi.single k (1:ℝ) : Source j)) =
    ∑ k, b i k • a (Pi.single k 1) by rw [map_sum]; simp]
  apply congrArg a
  ext l
  simp [Finset.sum_apply,Pi.single_apply]

theorem transverseLink : MonoSpec.transverseLink := by
  intro N j r dim hj odd A h
  obtain ⟨ca,da,rank,tr⟩ := h
  obtain ⟨b,li,pre,last,inj⟩ := adaptBasis dim rank tr
  let B := fun x => A x ∘ b
  let w := b (Fin.last j)
  let L := (fderiv ℝ A 0).flip w
  have cb : ∀ᶠ x in 𝓝 0, ContinuousAt B x :=
    ca.mono fun x hx => continuousAt_pi.mpr fun i =>
      hx.clm_apply (continuousAt_const (y := b i))
  have der : HasFDerivAt (fun x => B x (Fin.last j)) L 0 :=
    (ContinuousLinearMap.apply ℝ (Ambient ℝ N) w).hasFDerivAt.comp 0 da.hasFDerivAt
  obtain ⟨δ,hδ,small⟩ := jetLink N j r dim hj odd B L cb pre last der inj
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ lt y hy p q hq
  obtain ⟨z,hz,bits⟩ := small ρ hρ lt
  obtain ⟨⟨χ⟩,one⟩ := bits p q hq
  have eq (t) : onBasis b li (y t) = z t :=
    Subtype.ext ((onBasis_apply b li (hy t)).trans (hz t).symm)
  let f : PointedMap _ _ (y p) (z p) := ⟨onBasis b li,eq p⟩
  intro bad
  have hz0 := congrArg (higherInduced (r+1) f) bad
  rw [map_one] at hz0
  have h0 : cubeClass (cubeMap (⟨z,rfl⟩ : PointedMap _ _ p (z p)) q) = 1 :=
    (congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun t => (eq (q.val t)).symm))).trans hz0
  specialize one χ
  rw [h0] at one
  exact zero_ne_one ((map_zero χ).symm.trans one)

end Normal

open MonoCells (Adapted SmoothCenter Eucl Holes Relative)
open MonoCells.CycleSpec
open MonoSpec (Injections Operators RankTransverse columns DropAt SmallLink Parities bit Fills LinkFormula)
section Geometric
variable {X B E F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {N j n r : ℕ} {f : C(X,B)} {p : C(E,B)} {P : Set X}

private lemma diskNear {a : C(Disk n,X)} {R : X → Prop}
    (h : ∀ᶠ y in 𝓝 (a (HObCo.Spec.center n)), R y) :
    ∀ᶠ v in 𝓝 (0 : Eucl n), ∀ hv : v ∈ Disk n, R (a ⟨v,hv⟩) := by
  obtain ⟨δ,hδ,good⟩ := Metric.mem_nhds_iff.mp
    ((a.continuous.tendsto (HObCo.Spec.center n)).eventually h)
  filter_upwards [Metric.ball_mem_nhds (0 : Eucl n) hδ] with v hv hv'
  exact good (a := ⟨v,hv'⟩) hv

/-- Change from a smooth characteristic disk to the parameter chart of a jet.
The ambient projection has a local C¹ inverse on the chart image. -/
private lemma changeParameters (embed : X → F) (a : C(Disk n,X))
    (g : Eucl n → F) (hg : ContDiffAt ℝ ⊤ g 0) (ig : Function.Injective (fderiv ℝ g 0))
    (ag : ∀ᶠ v in 𝓝 0, ∀ hv : v ∈ Disk n, g v = embed (a ⟨v,hv⟩))
    (d : OpenPartialHomeomorph X (Eucl n))
    (hd : a (HObCo.Spec.center n) ∈ d.source) (h₀ : d (a (HObCo.Spec.center n)) = 0)
    (cs : ContDiffAt ℝ 1 (embed ∘ d.symm) 0)
    (is : Function.Injective (fderiv ℝ (embed ∘ d.symm) 0)) :
    ∃ T : Eucl n → Eucl n, T 0 = 0 ∧ ContDiffAt ℝ 1 T 0 ∧
      Function.Surjective (fderiv ℝ T 0) ∧
      ∀ᶠ v in 𝓝 0, ∀ hv : v ∈ Disk n, T v = d (a ⟨v,hv⟩) := by
  let s := embed ∘ d.symm
  obtain ⟨L,hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional is
  let q := fun v => L (s v - s 0)
  have cq : ContDiffAt ℝ 1 q 0 := L.contDiff.contDiffAt.comp 0 (cs.sub contDiffAt_const)
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ (Eucl n)).toContinuousLinearMap 0 := by
    have h := L.hasFDerivAt.comp 0 ((cs.differentiableAt one_ne_zero).hasFDerivAt.sub_const (s 0))
    have eq : L.comp (fderiv ℝ s 0) = (ContinuousLinearEquiv.refl ℝ (Eucl n)).toContinuousLinearMap :=
      ContinuousLinearMap.ext hL
    exact eq ▸ h
  let e := cq.toOpenPartialHomeomorph q dq one_ne_zero
  have proj (v) : e v = L (s v - s 0) := rfl
  have he : 0 ∈ e.source := cq.mem_toOpenPartialHomeomorph_source dq _
  have ez : e 0 = 0 := by rw [proj,sub_self,map_zero]
  have ce : ContDiffAt ℝ 1 e.symm 0 := by
    have h : ContDiffAt ℝ 1 e.symm (e 0) := cq.to_localInverse dq one_ne_zero
    rwa [ez] at h
  have z : d.symm 0 = a (HObCo.Spec.center _) := by rw [← h₀,d.left_inv hd]
  have g0 : g 0 = s 0 := (ag.self_of_nhds (Metric.mem_closedBall_self zero_le_one)).trans
    (congrArg embed z.symm)
  let l := fun v => L (g v - s 0)
  have cl : ContDiffAt ℝ 1 l 0 :=
    L.contDiff.contDiffAt.comp 0 ((hg.of_le le_top).sub contDiffAt_const)
  have zl : l 0 = 0 := by simp [l,g0]
  let T := (⇑e.symm) ∘ l
  have zt : T 0 = 0 := by rw [show T 0 = e.symm (l 0) from rfl,zl,← ez,e.left_inv he,ez]
  have ct : ContDiffAt ℝ 1 T 0 := (show ContDiffAt ℝ 1 e.symm (l 0) by rwa [zl]).comp 0 cl
  have near := diskNear (a := a) ((d.eventually_left_inverse hd).and
    ((d.continuousAt hd).tendsto.eventually
      (e.eventually_left_inverse (show d (a (HObCo.Spec.center n)) ∈ e.source by rwa [h₀]))))
  have eq : ∀ᶠ v in 𝓝 0, ∀ hv : v ∈ Disk n, T v = d (a ⟨v,hv⟩) := by
    filter_upwards [near,ag] with v hv ha h
    refine Eq.trans (congrArg e.symm ?_) (hv h).2
    rw [proj,show s (d (a ⟨v,h⟩)) = embed (a ⟨v,h⟩) from congrArg embed (hv h).1,← ha h]
  have agree : g =ᶠ[𝓝 0] s ∘ T := by
    filter_upwards [near,eq,ag,Metric.closedBall_mem_nhds (0 : Eucl n) one_pos]
      with v hv ht ha hm
    rw [Function.comp_apply,ht hm,ha hm]
    exact congrArg embed (hv hm).1.symm
  refine ⟨T,zt,ct,LinearMap.surjective_of_injective (f := (fderiv ℝ T 0).toLinearMap) ?_,eq⟩
  have ds : DifferentiableAt ℝ s (T 0) := by rw [zt]; exact cs.differentiableAt (by simp)
  rw [agree.fderiv_eq,fderiv_comp 0 ds (ct.differentiableAt (by simp))] at ig
  exact fun v w h => ig (congrArg (fderiv ℝ s (T 0)) h)

private lemma rank_comp {A : Eucl n → Operators N j} (ha : RankTransverse A)
    {T : Eucl n → Eucl n} (zt : T 0 = 0) (ct : ContDiffAt ℝ 1 T 0)
    (onto : Function.Surjective (fderiv ℝ T 0)) : RankTransverse (A ∘ T) := by
  have dt := ct.differentiableAt (by simp)
  have da : DifferentiableAt ℝ A (T 0) := by rw [zt]; exact ha.2.1
  have lim := ct.continuousAt.tendsto
  rw [zt] at lim
  refine ⟨?_,da.comp 0 dt,?_,?_⟩
  · filter_upwards [lim.eventually ha.1,ct.eventually (by simp)] with v hv ht
    exact hv.comp ht.continuousAt
  · rw [Function.comp_apply,zt]
    exact ha.2.2.1
  · rw [fderiv_comp _ da dt,Function.comp_apply,zt]
    intro w hw hz y
    obtain ⟨v,hv⟩ := ha.2.2.2 w hw hz y
    obtain ⟨u,rfl⟩ := onto v
    exact ⟨u,hv⟩


theorem smallIndex : MonoSpec.smallIndex := by
  intro N j r dim hj odd X B E F _ _ _ _ _ _ _ f p P embed u A i sm a x c dropAt
  obtain ⟨d,A',hd,h₀,cs,is,tr,coords⟩ := dropAt
  obtain ⟨g,hg,ig,ag⟩ := sm
  obtain ⟨T,zt,ct,onto,eq⟩ := changeParameters embed a g hg ig ag d hd h₀ cs is
  obtain ⟨ε,hε,small⟩ := transverseLink N j r dim hj odd _ (rank_comp tr zt ct onto)
  obtain ⟨δ,hδ,near⟩ := Metric.mem_nhds_iff.mp (eq.and (diskNear (a := a) coords))
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro ρ hρ lt k hk Q χ
  obtain ⟨e,_,b,_,he,hb⟩ := hk
  have link (z) : (b z).val = columns ((A' ∘ T) (ρ • z.val)) := by
    obtain ⟨t,ht,hc,htz,h⟩ := hb z
    have ball : t.val ∈ Metric.ball (0 : Eucl (r+3)) δ := by
      rw [Metric.mem_ball,dist_zero_right,htz,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,
        mem_sphere_zero_iff_norm.mp z.property,mul_one]
      exact (lt_min_iff.mp lt).2
    rw [h,Function.comp_apply,← htz,(near ball).1 t.property]
    exact (near ball).2 t.property ht hc
  let q : CubeMap (r+2) Q.pole := ⟨Q.q,fun z hz => (Q.boundary z).mpr hz⟩
  have nz := small ρ hρ (lt_min_iff.mp lt).1 b link _ q ⟨Q.quotient,Q.boundary,Q.injective⟩
  let J := inducedEquiv (r+1) e (x := b Q.pole) (y := k Q.pole) (he _).symm
  let i' : CubeMap (r+2) (k Q.pole) :=
    ⟨k.comp Q.q,fun z hz => congrArg k ((Q.boundary z).mpr hz)⟩
  have same : J (cubeClass (cubeMap (⟨b,rfl⟩ : PointedMap _ _ Q.pole (b Q.pole)) q)) =
      cubeClass i' := congrArg cubeClass (Subtype.ext (ContinuousMap.ext fun t => (he (Q.q t)).symm))
  have cases' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  apply (cases' _).resolve_left
  intro zero
  apply nz
  apply J.injective
  rw [map_one,same]
  exact congrArg Additive.toMul ((χ x (k Q.pole)).injective
    (show χ x (k Q.pole) (Additive.ofMul (cubeClass i')) = χ x (k Q.pole) 0 from
      zero.trans (map_zero _).symm))

end Geometric
open MonoSpec (FundamentalLift coboundaries ObstructionAt OnPair)
open JointTopology.CellQuotients JointTopology.Incidence

theorem injectionBundle : MonoSpec.injectionBundle := by
  intro N j B E _ _ _ _ _ V p
  have ge : HCG.Spec.Generated E := by
    apply compactlyGeneratedSpace_of_isOpen
    intro S probe
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨c,_,hc⟩ := V.covers (V.proj y)
    let m : (c.baseSet × Injections N j) → E := fun z => (c.trivialization.symm z).val
    have cm : Continuous m := continuous_subtype_val.comp c.trivialization.symm.continuous
    have op : IsOpen (m ⁻¹' S) := CompactlyGeneratedSpace.isOpen' (fun K _ _ _ f hf =>
      probe K (m ∘ f) (cm.comp hf))
    have om : IsOpenMap m :=
      (c.isOpen_baseSet.preimage V.continuous_proj).isOpenMap_subtype_val.comp
        c.trivialization.symm.isOpenMap
    refine ⟨m '' (m ⁻¹' S),Set.image_preimage_subset _ _,om _ op,?_⟩
    have eq : m (c.trivialization ⟨y,hc⟩) = y :=
      congrArg Subtype.val (c.trivialization.symm_apply_apply _)
    exact ⟨_,show m (c.trivialization ⟨y,hc⟩) ∈ S by rwa [eq],eq⟩
  obtain ⟨R,_⟩ := gram N j
  exact ⟨ge,bundle N j V ⟨R⟩⟩

section Primary
variable {X E B : Type} [TopologicalSpace X] [CWStructure X]
  [TopologicalSpace E] [TopologicalSpace B] {k r : ℕ}
  {f : C(X,B)} {p : C(E,B)} {A : Subcomplex X} {b : X} [CWStructure (Total b)]
  {R : Lifted A b} {L : System f p r} {a : Points f p}
  (W : C3_7.Model R (coeff L a))

lemma liftFundamental (h : Adapted k A) (hf : Fundamental h) (R : Lifted A b)
    (e : Ori.{0} (k+1)) : FundamentalLift h R e := by
  obtain ⟨o,u,hu,localGen⟩ := hf
  obtain ⟨π,⟨gen,eq⟩,_⟩ := MonoCells.reduceTop h R e o
  exact ⟨o,u,π,gen,eq.trans hu.symm,localGen⟩

lemma evaluateFundamental (hk : 3 ≤ r+2) (h : Adapted (r+2) A) (e : Ori.{0} (r+3))
    (χ : Parities r f p) :
    ∃ ev : (W.dual.X (r+3) ⧸ coboundaries W) →ₗ[ℤ] ZMod 2,
      (∀ z, ev ((coboundaries W).mkQ z) = χ b (a b) ((W.h (r+3) z).val (liftedSum h R e))) ∧
      Function.Injective ev := by
  let := topFinite h
  have even := MonoCells.evenBoundary hk h R e
  obtain ⟨ev,he,_⟩ := evaluation W e (χ b (a b)).toAddMonoidHom (Relative A (r+3)) id
    (fun _ => 1) even
  refine ⟨ev,he,(injective_iff_map_eq_zero ev).mpr ?_⟩
  intro t ht
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (coboundaries W) t
  exact (MonoCells.detection hk h e W (χ b (a b)) z).mpr ((he z).symm.trans ht)

lemma fixedClass [ConnectedSpace X] {Q : HObChange.Spec.Orientation (r+2)} {e : Ori.{0} (r+3)}
    (res : Result W Q e) (s₀ : LiftOn f p A.carrier)
    {s t : LiftOn f p (HObCo.Spec.stage A (r+3))}
    {z z' : W.dual.X (r+3)} (hs : Extends s₀ s) (ht : Extends s₀ t)
    (hz : Realizes W Q e s z) (hz' : Realizes W Q e t z') :
    (coboundaries W).mkQ z = (coboundaries W).mkQ z' := by
  obtain ⟨α,read,_⟩ := res.2.2.2.2 s₀
  obtain ⟨v,hv,hα⟩ := read s z hs hz
  obtain ⟨v',hv',hα'⟩ := read t z' ht hz'
  have sub : ClassOf W (r+3) (z - z') 0 := by
    refine ⟨v-v',by rw [map_sub,hv,hv'],?_⟩
    rw [map_zero,map_sub,← hα,← hα',sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact (C3_10.classZero W (r+2) sub).mp rfl

lemma ontoFundamental (h : Adapted (r+2) A) (e : Ori.{0} (r+3))
    (χ : Parities r f p) (ev : (W.dual.X (r+3) ⧸ coboundaries W) →ₗ[ℤ] ZMod 2)
    (he : ∀ z, ev ((coboundaries W).mkQ z) =
      χ b (a b) ((W.h (r+3) z).val (liftedSum h R e))) : Function.Surjective ev := by
  classical
  have := h.connected
  let := topFinite h
  have cover : b ∈ ⋃ n, ⋃ i : Cell X n, openCell X n i := by rw [CWStructure.cover]; trivial
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp cover
  obtain ⟨i,_⟩ := Set.mem_iUnion.mp hm
  obtain ⟨c,_⟩ := h.pure m i
  intro t
  let o : Values A b (a b) r (r+3) := fun d _ =>
    (χ b (a b)).symm (if d = c then t else 0)
  have ho : Equivariant L o := by
    intro d l l' g _
    apply (L.T (pathClass g) (a b) (a b)).injective
    rw [AddEquiv.apply_symm_apply]
    apply (χ b (a b)).injective
    exact uniqueParity ((L.T (pathClass g) (a b) (a b)).trans (χ b (a b))) (χ b (a b)) (o d l)
  obtain ⟨z,hz,_⟩ := C3_10.encode W HCellularCover.comparison e o ho
  refine ⟨(coboundaries W).mkQ z,?_⟩
  rw [he,liftedSum,map_sum,map_sum]
  calc
    _ = ∑ d : Relative A (r+3), if d = c then t else (0 : ZMod 2) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      exact (congrArg (χ b (a b)) (hz d 1)).trans ((χ b (a b)).apply_symm_apply _)
    _ = _ := by simp
end Primary

section Punctures
variable {X E B F : Type} [TopologicalSpace X] [CWStructure X]
  [TopologicalSpace E] [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {N j r m : ℕ} {f : C(X,B)} {p : C(E,B)}
  {A : Subcomplex X} {P : Set X}

private lemma splitCells (mark : P ↪ Relative A m)
    (centres : ∀ x, characteristic X m (mark x).val (HObCo.Spec.center _) = x.val)
    (regular : ∀ c : Relative A m, Function.Injective (characteristic X m c.val))
    (marks : ∀ n (d : Cell X n) (x : P), x.val ∈ openCell X n d →
      (⟨n,d⟩ : Σ l, Cell X l) = ⟨m,(mark x).val⟩)
    (disj : Disjoint P A.carrier) (u : LiftOn f p Pᶜ) :
    ∃ s : LiftOn f p (HObCo.Spec.stage A m), Extends s u ∧
    (∀ x : P, let d := characteristic X m (mark x).val
      ∃ v : C(MonoDisk.Punct m,E), (∀ z, ∃ h, v z = u.map ⟨d z.val,h⟩) ∧
        (∀ z, p (v z) = f (d z.val)) ∧ ∀ z, v (MonoDisk.outer z) = attaching s (mark x).val z) ∧
    (∀ c : Relative A m, c ∉ Set.range mark →
      let d := characteristic X m c.val
      ∃ y : HTransport.Spec.Fiber p (f (d (HObCo.Spec.center _))),
        Transported (f.comp d) (attaching s c.val) (ContinuousMap.const _ y)) := by
  have low : HObCo.Spec.stage A m ⊆ Pᶜ := by
    intro y hy hp
    rcases hy with h|h
    · exact Set.disjoint_left.mp disj hp h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨lt,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp h
    exact lt.ne (congrArg Sigma.fst (marks n d ⟨y,hp⟩ hd))
  have meet (c : Relative A m) (z : Disk m) (hz : characteristic X m c.val z ∈ P) :
      ∃ x, mark x = c ∧ z = HObCo.Spec.center _ := by
    let x : P := ⟨_,hz⟩
    have hz' : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    rcases hz'.lt_or_eq with lt|eq
    · have op : x.val ∈ openCell X m c.val := ⟨⟨z.val,mem_ball_zero_iff.mpr lt⟩,rfl⟩
      have e : mark x = c :=
        Subtype.ext (eq_of_heq (Sigma.mk.inj (marks m c.val x op)).2).symm
      refine ⟨x,e,regular c ?_⟩
      exact (centres x).symm.trans (congrArg (fun t : Relative A m =>
        characteristic X m t.val (HObCo.Spec.center _)) e)
    · let w : Sphere m := ⟨z.val,mem_sphere_zero_iff_norm.mpr eq⟩
      exact False.elim (low (Or.inr (attachingMap m c.val w).property) hz)
  obtain ⟨s,hs,h⟩ := MonoDisk.restrictCellsProof f p A m P u low
  refine ⟨s,hs,?_,?_⟩
  · intro x
    exact (h (mark x).val).1 fun z hz => z.property (meet (mark x) z.val hz).choose_spec.2
  intro c hc d
  obtain ⟨v,_,hv,edge⟩ := (h c.val).2 (fun z hz => hc
    ⟨_,(meet c z hz).choose_spec.1⟩)
  obtain ⟨y,_,hy⟩ := MonoDisk.filledProof m p (f.comp d) _ v hv edge
  exact ⟨y,hy⟩

private lemma diskLinks (dim : N = j+(r+3)) (hj : 0 < j) (odd : Odd (r+2))
    (embed : X → F) (u : LiftOn f p Pᶜ)
    (s : LiftOn f p (HObCo.Spec.stage A (r+3)))
    (i : Relative A (r+3)) (sm : SmoothCenter (r+2) A embed i)
    (c : LocalChart p (Injections N j)) :
    let d := characteristic X (r+3) i.val
    let x := d (HObCo.Spec.center _)
    f x ∈ c.baseSet →
    (∃ v : C(MonoDisk.Punct (r+3),E), (∀ z, ∃ h, v z = u.map ⟨d z.val,h⟩) ∧
        (∀ z, p (v z) = f (d z.val)) ∧ ∀ z, v (MonoDisk.outer z) = attaching s i.val z) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∃ k : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f x)),
        SmallLink u d c ρ k ∧ Transported (f.comp d) (attaching s i.val) k ∧
        (DropAt (r+3) embed u x c → ∀ Q (χ : Parities r f p), bit Q χ x k = 1) := by
  intro d x hc hv
  obtain ⟨v,uv,hover,edge⟩ := hv
  obtain ⟨e,he,δ,hδ,links⟩ := MonoDisk.linkProof (Injections N j) (r+3) p (f.comp d)
    (attaching s i.val) v hover edge c hc
  have idx : ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      ∀ k, SmallLink u d c ρ k → DropAt (r+3) embed u x c →
      ∀ Q (χ : Parities r f p), bit Q χ x k = 1 := by
    by_cases ht : DropAt (r+3) embed u x c
    · obtain ⟨ε,hε,small⟩ := smallIndex N j r dim hj odd embed u i sm c ht
      exact ⟨ε,hε,fun ρ hp lt k h _ => small ρ hp lt k h⟩
    · exact ⟨1,one_pos,fun _ _ _ _ _ h => False.elim (ht h)⟩
  obtain ⟨ε,hε,idx⟩ := idx
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro ρ hp lt
  obtain ⟨l,b,k,hl,hb,hk,htr⟩ := links ρ hp (lt_min_iff.mp lt).1
  have h : SmallLink u d c ρ k := by
    refine ⟨e,hc,b,he,hk,?_⟩
    intro z
    obtain ⟨hz,eq⟩ := uv (l z)
    obtain ⟨hz',eq'⟩ := hb z
    refine ⟨(l z).val,hz,by rw [← eq]; exact hz',hl z,eq'.trans ?_⟩
    exact congrArg (fun t => (c.trivialization t).2) (Subtype.ext eq)
  exact ⟨k,h,htr,idx ρ hp (lt_min_iff.mp lt).2 k h⟩

private lemma linkFormula [Fintype P] (dim : N = j+(r+3)) (hj : 0 < j) (odd : Odd (r+2))
    (embed : X → F) (h : Adapted (r+2) A)
    (mark : P ↪ Relative A (r+3))
    (centres : ∀ x, characteristic X (r+3) (mark x).val (HObCo.Spec.center _) = x.val)
    (smooth : ∀ x, SmoothCenter (r+2) A embed (mark x))
    (marks : ∀ n (d : Cell X n) (x : P), x.val ∈ openCell X n d →
      (⟨n,d⟩ : Σ l, Cell X l) = ⟨r+3,(mark x).val⟩)
    (disj : Disjoint P A.carrier) {U : Set X} (edge : A.carrier = U)
    (s₀ : LiftOn f p U) (u : LiftOn f p Pᶜ) (hu : Extends s₀ u)
    (Q : HObChange.Spec.Orientation (r+2)) (χ : Parities r f p) (value : ZMod 2) :
    letI := topFinite h
    let d := fun i : Relative A (r+3) => characteristic X (r+3) i.val
    let y := fun i => d i (HObCo.Spec.center _)
    (∀ s : LiftOn f p (HObCo.Spec.stage A (r+3)), Extends s₀ s →
      ∀ k : ∀ i, C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (y i))),
      (∀ i, Transported (f.comp (d i)) (attaching s i.val) (k i)) →
      (∀ i, (∃ l : C(Disk (r+3),HTransport.Spec.Fiber p (f (y i))),
        ∀ t, l (boundaryInclusion _ t) = k i t) → bit Q χ (y i) (k i) = 0) ∧
      value = ∑ i, bit Q χ (y i) (k i)) →
    ∃ s : LiftOn f p (HObCo.Spec.stage A (r+3)),
      Extends s₀ s ∧ Extends s u ∧ LinkFormula N j embed mark s u Q χ value := by
  let := topFinite h
  intro d y total
  obtain ⟨s,hs,v,filled⟩ := splitCells mark centres
    (fun i => (h.regular _ i.val).injective) marks disj u
  have he : Extends s₀ s := by
    intro a b eq
    have ha : a.val ∈ A.carrier := edge.symm ▸ a.property
    let z : ↥(Pᶜ) := ⟨a.val,fun hz => Set.disjoint_left.mp disj hz ha⟩
    exact (hu a z rfl).trans (hs b z eq.symm).symm
  refine ⟨s,he,hs,?_⟩
  intro c hc
  have cx (x : P) : f (y (mark x)) ∈ (c x).baseSet := by
    rw [show y (mark x) = x.val from centres x]
    exact hc x
  choose δ hd small using fun x => diskLinks dim hj odd embed u s (mark x) (smooth x)
    (c x) (cx x) (v x)
  refine ⟨δ,hd,?_⟩
  intro ρ hρ
  have cell (i : Relative A (r+3)) :
      ∃ k : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (y i))),
        Transported (f.comp (d i)) (attaching s i.val) k ∧
        (∀ x, mark x = i → SmallLink u (d i) (c x) (ρ x) k ∧
          (DropAt (r+3) embed u x.val (c x) → bit Q χ (y i) k = 1)) ∧
        (i ∉ Set.range mark → ∃ l : C(Disk (r+3),HTransport.Spec.Fiber p (f (y i))),
          ∀ t, l (boundaryInclusion _ t) = k t) := by
    by_cases hi : i ∈ Set.range mark
    · obtain ⟨x,rfl⟩ := hi
      obtain ⟨k,hk,tr,one⟩ := small x (ρ x) (hρ x).1 (hρ x).2
      refine ⟨k,tr,?_,fun hn => False.elim (hn ⟨x,rfl⟩)⟩
      intro w eq
      obtain rfl := mark.injective eq
      exact ⟨hk,fun ht => one (by rw [centres]; exact ht) Q χ⟩
    · obtain ⟨a,ha⟩ := filled i hi
      exact ⟨ContinuousMap.const _ a,ha,fun x eq => False.elim (hi ⟨x,eq⟩),
        fun _ => ⟨ContinuousMap.const _ a,fun _ => rfl⟩⟩
  choose k tr good empty using cell
  obtain ⟨zero,eq⟩ := total s he k tr
  refine ⟨fun x => k (mark x),fun x =>
    ⟨(good _ x rfl).1,tr _,(good _ x rfl).2⟩,eq.trans ?_⟩
  exact (Fintype.sum_of_injective mark mark.injective _ _
    (fun i hi => zero i (empty i hi)) (fun _ => rfl)).symm

end Punctures
private lemma parityOfDrops {X E B F : Type} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace E] [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N j r : ℕ} {f : C(X,B)} {p : C(E,B)} {A : Subcomplex X} {P : Set X} [Fintype P]
    {embed : X → F} {mark : P ↪ Relative A (r+3)}
    {s : LiftOn f p (HObCo.Spec.stage A (r+3))} {u : LiftOn f p Pᶜ}
    {Q : HObChange.Spec.Orientation (r+2)} {χ : Parities r f p} {value : ZMod 2}
    (formula : LinkFormula N j embed mark s u Q χ value)
    (drops : ∀ x : P, ∃ c : LocalChart p (Injections N j),
      f x.val ∈ c.baseSet ∧ DropAt (r+3) embed u x.val c) :
    value = (Fintype.card P : ZMod 2) := by
  choose c hc tr using drops
  obtain ⟨δ,hδ,small⟩ := formula c hc
  obtain ⟨k,hk,sum⟩ := small (fun x => δ x/2)
    (fun x => ⟨half_pos (hδ x),half_lt_self (hδ x)⟩)
  refine sum.trans ((Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2))
    (fun x _ => (hk x).2.2 (tr x))).trans ?_)
  simp

lemma onPair {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {N j r : ℕ} (dim : N = j+(r+3)) (hj : 0 < j) (hk : 3 ≤ r+2)
    (odd : Odd (r+2)) {embed : X → F} {U : Set X}
    (cells : MonoCells.Present (r+2) embed U)
    (fund : ∀ [CWStructure X] (A : Subcomplex X), A.carrier = U →
      ∀ h : Adapted (r+2) A, Fundamental h) : OnPair N j r embed U := by
  intro P fin disj
  let := fin.fintype
  obtain ⟨cw,A,edge,h,mark,centres,sm,marks⟩ := cells P fin disj
  have hf := fund A edge h
  subst U
  refine ⟨cw,A,h,mark,rfl,centres,sm,?_⟩
  intro B E _ _ _ _ _ V f p b
  have := h.connected
  obtain ⟨ge,hp,red⟩ := injectionBundle N j V
  obtain ⟨L,a,cw',R,W,Q,e,χ,res,sum⟩ := linkingSum N j r dim hj odd f p hp red h.dimension A b
  obtain ⟨ev,he,inj⟩ := evaluateFundamental W hk h e χ
  refine ⟨L,a,cw',R,W,Q,e,χ,ev,res,liftFundamental h hf R e,?_,he,⟨inj,ontoFundamental W h e χ ev he⟩,?_⟩
  · intro x y γ t w z
    exact uniqueParity ((L.T γ t w).trans (χ y w)) (χ x t) z
  intro s₀
  obtain ⟨s,hs⟩ := res.1 s₀
  obtain ⟨_,o,ho,_⟩ := res.2.1 s
  have choice (i : Relative A (r+3)) :
      let d := characteristic X (r+3) i.val
      ∃ k : C(↥(Sphere (r+3)),HTransport.Spec.Fiber p (f (d (HObCo.Spec.center _)))),
        Transported (f.comp d) (attaching s i.val) k := by
    obtain ⟨k,_,_,tr,_⟩ := ho.2 i
    exact ⟨k,tr⟩
  choose k tr using choice
  obtain ⟨z,hz,crit,_⟩ := sum s₀ s hs k tr
  let ω := (coboundaries W).mkQ z
  have eq (t z') (ht : Extends s₀ t) (hz' : Realizes W Q e t z') :
      (coboundaries W).mkQ z' = ω := fixedClass W res s₀ ht hs hz' hz
  have test : Fills s₀ ↔ ev ω = 0 := crit.trans (map_eq_zero_iff ev inj).symm
  refine ⟨ω,⟨s,hs⟩,eq,crit,test,?_⟩
  intro u hu
  have result := linkFormula dim hj odd embed h mark centres sm marks disj rfl
    s₀ u hu Q χ (ev ω)
  have total :
      ∃ t : LiftOn f p (HObCo.Spec.stage A (r+3)),
        Extends s₀ t ∧ Extends t u ∧ LinkFormula N j embed mark t u Q χ (ev ω) := by
    apply result
    intro t ht k' tr'
    obtain ⟨z',hz',_,zero,formula⟩ := sum s₀ t ht k' tr'
    let := topFinite h
    obtain ⟨ev',he',value⟩ := formula (Relative A (r+3)) id (fun _ => 1)
      (MonoCells.evenBoundary hk h R e)
    refine ⟨zero,?_⟩
    rw [← eq t z' ht hz',he]
    exact (he' z').symm.trans value
  refine ⟨total,?_⟩
  intro drops
  obtain ⟨t,_,_,links⟩ := total
  have value := parityOfDrops links drops
  refine ⟨value,test.trans ?_⟩
  rw [value,ZMod.natCast_eq_zero_iff,even_iff_two_dvd]

open MonoSpec (Movie Ends)
theorem cylinderObstruction : MonoSpec.cylinderObstruction := by
  intro r k hk odd
  exact onPair (by dsimp [k]; omega) (by omega) hk odd
    (MonoCells.cylindersExist k hk odd) (MonoCells.fundamentalClass k hk).1

theorem sphereObstruction : MonoSpec.sphereObstruction := by
  intro r k hk odd m
  obtain ⟨H,e,he,cells⟩ := MonoCells.puncturedSphereModel k hk odd m
  exact ⟨H,e,he,onPair (by dsimp [k]; omega) (by omega) hk odd cells
    ((MonoCells.fundamentalClass k hk).2 H)⟩

section HomBundle
open Bundle
open MonoSpec (Injections Source Operators columns MonoTotal projection HomTotal localOperator Movie)
variable {B : Type} [TopologicalSpace B] {N j : ℕ}

private def colEquiv (N j : ℕ) : Operators N j ≃ₗ[ℝ] (Fin (j+1) → Ambient ℝ N) where
  toFun := columns
  invFun v := (Fintype.linearCombination ℝ v).toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv a := by
    apply ContinuousLinearMap.ext
    intro x
    change Fintype.linearCombination ℝ (columns a) x = a x
    rw [Fintype.linearCombination_apply]
    unfold columns
    rw [← show a (∑ k, x k • (Pi.single k (1:ℝ) : Source j)) =
        ∑ k, x k • a (Pi.single k 1) by rw [map_sum]; simp]
    apply congrArg a
    ext l
    simp [Finset.sum_apply,Pi.single_apply]
  right_inv v := by
    funext i
    change Fintype.linearCombination ℝ v (Pi.single i 1) = v i
    simp [Fintype.linearCombination_apply,Pi.single_apply]

private lemma injectiveCoordinates {X Y Z T : Type} {a : X → Y} {b : Z → T}
    (ha : Function.Bijective a) (hb : Function.Injective b) (f : Y → Z) :
    Function.Injective f ↔ Function.Injective (fun x => b (f (a x))) :=
  ⟨fun h => hb.comp (h.comp ha.1),fun h =>
    (Function.Injective.of_comp (f := b) (g := f ∘ a) h).of_comp_right ha.2⟩

private def restrictHomeo {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Y → B} {U : Set B} (P : Y → Prop) (Q : Z → Prop)
    (g : (p ⁻¹' U) ≃ₜ U × Z) (h : ∀ x, P x.val ↔ Q (g x).2) :
    ((fun z : Subtype P => p z.val) ⁻¹' U) ≃ₜ U × Subtype Q :=
  let f : ((fun z : Subtype P => p z.val) ⁻¹' U) ≃ₜ {x : p ⁻¹' U // P x.val} :=
    { toFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.subtype_val).subtype_mk _).subtype_mk _ }
  let l : {x : U × Z // Q x.2} ≃ₜ U × Subtype Q :=
    { toFun := fun x => (x.val.1,⟨x.val.2,x.property⟩)
      invFun := fun x => ⟨(x.1,x.2.val),x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk continuous_snd.subtype_val).subtype_mk _ }
  (f.trans (g.subtype (p := fun x => P x.val) (q := fun x => Q x.2) h)).trans l

private lemma vectorChart (D W : JointTopology.VBundle ℝ B)
    (u : D.F ≃L[ℝ] Source j) (v : W.F ≃L[ℝ] Ambient ℝ N) (x : B) :
    ∃ c : LocalChart (projection D W) (Injections N j), x ∈ c.baseSet ∧
      ∀ q, (c.trivialization q).2.val = columns (localOperator D W u v x q.val.val) := by
  let e := trivializationAt (D.F →L[ℝ] W.F) (fun y => D.E y →L[ℝ] W.E y) x
  let U := e.baseSet
  let p := (TotalSpace.proj : HomTotal D W → B)
  let I₀ := u.arrowCongr v
  let L := I₀.trans (colEquiv N j).toContinuousLinearEquiv
  let g : (p ⁻¹' U) ≃ₜ U × (Fin (j+1) → Ambient ℝ N) :=
    (e.preimageHomeomorph (Set.Subset.refl U)).trans ((Homeomorph.refl U).prodCongr L.toHomeomorph)
  have first (z) : (g z).1.val = p z.val :=
    e.proj_toFun z.val (e.mem_source.mpr z.property)
  have ind (z : p ⁻¹' U) :
      Function.Injective z.val.2 ↔ Function.Injective (Fintype.linearCombination ℝ (g z).2) := by
    have eq : (Fintype.linearCombination ℝ (g z).2).toContinuousLinearMap =
        localOperator D W u v x z.val :=
      (colEquiv N j).left_inv _
    change Function.Injective z.val.2 ↔
      Function.Injective (Fintype.linearCombination ℝ (g z).2).toContinuousLinearMap
    rw [eq]
    have hm : z.val.1 ∈ (trivializationAt D.F D.E x).baseSet ∩
        (trivializationAt W.F W.E x).baseSet := z.property
    unfold localOperator
    rw [ContinuousLinearMap.inCoordinates_eq hm.1 hm.2]
    let e₁ := (trivializationAt D.F D.E x).continuousLinearEquivAt ℝ z.val.1 hm.1
    let e₂ := (trivializationAt W.F W.E x).continuousLinearEquivAt ℝ z.val.1 hm.2
    exact injectiveCoordinates (e₁.symm.bijective.comp u.symm.bijective)
      (v.injective.comp e₂.injective) z.val.2
  let f := restrictHomeo (fun z : HomTotal D W => Function.Injective z.2)
    (fun w => Function.Injective (Fintype.linearCombination ℝ w)) g ind
  exact ⟨⟨U,e.open_baseSet,f,fun q => first ⟨q.val.val,q.property⟩⟩,
    FiberBundle.mem_baseSet_trivializationAt _ _ x,fun q => rfl⟩

theorem monomorphisms : MonoSpec.monomorphisms := by
  intro B _ D W N j hd hw
  let u : D.F ≃L[ℝ] Source j := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_pi,Fintype.card_fin]; exact hd)
  let v : W.F ≃L[ℝ] Ambient ℝ N := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin]; exact hw)
  choose c hc eq using vectorChart D W u v
  let V : OrdinaryBundle (Injections N j) B (MonoTotal D W) :=
    { proj := projection D W
      continuous_proj := (projection D W).continuous
      index := fun _ => PUnit.unit
      charts := fun _ => Set.range c
      constant_index := fun _ _ _ _ _ => Subsingleton.elim _ _
      covers := fun x => ⟨c x,⟨x,rfl⟩,hc x⟩ }
  exact ⟨V,u,v,rfl,fun x => ⟨c x,hc x,eq x⟩⟩

theorem movieComparison : MonoSpec.movieComparison := by
  intro r k D W hd hw p u v hu hv agree
  obtain ⟨V,_,_,eq,_⟩ := monomorphisms D W (2*k+1) (r+1) hd hw
  obtain ⟨ge,hp,red⟩ := injectionBundle (2*k+1) (r+1) V
  rw [eq] at hp red
  exact comparison r (ContinuousMap.id (Movie k)) p hp red u v hu hv agree

end HomBundle

open MonoSpec (CountCriterion)

lemma countCriterion {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FirstCountableTopology X] [ParacompactSpace X] [T2Space X] {N j r : ℕ}
    {embed : X → F} {U : Set X} (obs : OnPair N j r embed U) :
    CountCriterion N j (r+3) embed U := by
  intro D W hd hw P fin disj p s₀ u hu drops
  let := fin.fintype
  obtain ⟨cw,A,h,mark,_,_,_,bundleClass⟩ := obs P fin disj
  obtain ⟨b⟩ := h.connected.toNonempty
  obtain ⟨V,_,_,eq,_⟩ := monomorphisms D W N j hd hw
  have atBase := bundleClass V (ContinuousMap.id X)
  rw [eq] at atBase
  obtain ⟨L,a,cw',R,M,Q,e,χ,ev,_,_,_,_,_,ob⟩ := atBase b
  obtain ⟨ω,_,_,_,_,link⟩ := ob s₀
  have result := ((link u hu).2 drops).2
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  exact result

theorem transverseParity : MonoSpec.transverseParity := by
  intro r k hk odd
  refine ⟨countCriterion (cylinderObstruction r hk odd),?_⟩
  intro m
  obtain ⟨H,e,he,obs⟩ := sphereObstruction r hk odd m
  exact ⟨H,e,he,countCriterion obs⟩
end IndexGeometry.TOP08.Mono
