import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FirstFrameGroup
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_3
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.FirstFrameGroup
open JointTopology.Bundles.Stages JointTopology.Bundles.Stages.FirstGroup
open JointTopology.Homotopy P202Specs.Topology P202.Topology
open scoped unitInterval OnePoint InnerProductSpace
open Module Submodule
open private interiorIso inside collapse collapse_continuous collapse_surj collapse_boundary
  collapse_fiber collapse_inside inside_range from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_1
open private inducedEquiv from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_3
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
variable {N j n : ℕ}

private lemma reverse_inside (a : Fin n → ℝ) :
    (fun i => σ (inside n a i)) = inside n (-a) := by
  funext i
  apply Subtype.ext
  dsimp [inside, Pi.map, interiorIso, unitInterval.symm]
  unfold orderIsoIooNegOneOne
  change 1 - (a i / (1 + |a i|) + 1) / 2 = (-a i / (1 + |-a i|) + 1) / 2
  rw [abs_neg]
  ring


private lemma reverseCube {X : Type} [TopologicalSpace X] {x : X}
    (q : CubeMap (n+1) x) (ho : Odd (n+1)) :
    ∃ r : CubeMap (n+1) x, cubeClass r = (cubeClass q)⁻¹ ∧
      ∀ t, r.val t = q.val (fun i => σ (t i)) := by
  suffices ∀ s : Finset (Fin (n+1)), ∃ r : CubeMap (n+1) x,
      cubeClass r = cubeClass q ^ ((-1 : ℤ) ^ s.card) ∧
      ∀ t, r.val t = q.val (fun i => if i ∈ s then σ (t i) else t i) by
    simpa [ho.neg_one_pow] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨q, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,he⟩ := ih
    refine ⟨GenLoop.symmAt i r, ?_, fun t => ?_⟩
    · rw [(higherGroupConvention n X x).2.2, hr, Finset.card_insert_of_notMem hi,
        pow_succ, mul_neg_one, zpow_neg]
    · change r.val (fun j => if j = i then σ (t i) else t j) = _
      rw [he]
      congr 1
      funext j
      by_cases h : j = i
      · subst j; simp [hi]
      · simp [h]

open C1_8.Spec C1_4.Spec
private abbrev Fib (x : Frames N j) := ↥(F drop x)

private lemma cyclic (x : Frames N j) (hn : N = j + (n+2)) (hp : 0 < n)
    (q : CubeMap (n+1) (pt drop x))
    (hs : Function.Surjective q.val)
    (hb : ∀ t, q.val t = pt drop x ↔ t ∈ CubeBoundary (n+1))
    (hf : ∀ s t, q.val s = q.val t → s = t ∨ q.val s = pt drop x) :
    ∃ d : DegreeCoord n x, (d (cubeClass q)).toAdd = 1 := by
  obtain _|n := n
  · omega
  obtain ⟨e,_,⟨f⟩⟩ := (stiefel N j (n+1) hn).2.1.2 (drop x)
  let u := e.trans f
  let p := u (pt drop x)
  let g : PointedMap _ _ (pt drop x) p := ⟨⟨u,u.continuous⟩,rfl⟩
  have pres : C2_6.Spec.presentation (cubeMap g q) := by
    refine ⟨.of_surjective_continuous (u.surjective.comp hs) (cubeMap g q).val.continuous,
      fun t => u.injective.eq_iff.trans (hb t), fun s t h => ?_⟩
    exact (hf s t (u.injective h)).imp_right (congrArg u)
  obtain ⟨_,d,hd,_⟩ := (C2_6.degree n p).2 _ pres
  exact ⟨(inducedEquiv (n+1) u (x := pt drop x) rfl).trans d.toMultiplicativeRight,hd⟩

private def R (v : Ambient ℝ N) := (ℝ ∙ v).reflection

private lemma R_self (v : Ambient ℝ N) : R v v = v :=
  (ℝ ∙ v).reflection_mem_subspace_eq_self (mem_span_singleton_self v)

private lemma R_orth (v w : Ambient ℝ N) (h : inner ℝ v w = 0) : R v w = -w :=
  (ℝ ∙ v).reflection_mem_subspace_orthogonalComplement_eq_neg
    (mem_orthogonal_singleton_iff_inner_right.mpr h)

private lemma R_twice (v w : Ambient ℝ N) : R v (R v w) = w :=
  (ℝ ∙ v).reflection_reflection w

private lemma columnChart (x : Frames N j) (hn : N = j + (n+2)) :
    ∃ u : OnePoint (Fin (n+1) → ℝ) ≃ₜ Fib x, u ∞ = pt drop x ∧
      ∀ a : Fin (n+1) → ℝ, last (u ↑(-a)).val =
        R (last x) (last (u ↑a).val) := by
  let b := drop x
  let W := (span ℝ (Set.range b.val))ᗮ
  have hw (y : Ambient ℝ N) : y ∈ W ↔ ∀ i, inner ℝ (b.val i) y = 0 := by
    constructor
    · exact fun h i => inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self i)) h
    intro h z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_left,hx,hy]
    | smul r x _ hx => simp [inner_smul_left,hx]
  let v : W := ⟨last x,(hw _).mpr (last_mem x).2⟩
  have hv : ‖v‖ = 1 := (last_mem x).1
  let e : Metric.sphere (0 : W) 1 ≃ₜ UnitComplement b :=
    { toFun := fun w => ⟨w.val.val, mem_sphere_zero_iff_norm.mp w.property,
                        (hw _).mp w.val.property⟩
      invFun := fun w => ⟨⟨w.val,(hw _).mpr w.property.2⟩,mem_sphere_zero_iff_norm.mpr w.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : Fact (finrank ℝ W = (n+1)+1) := by
    have h := (span ℝ (Set.range b.val)).finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card b.property.linearIndependent,Fintype.card_fin,finrank_euclideanSpace_fin] at h
    constructor; unfold W; omega
  have hdim : finrank ℝ (Fin (n+1) → ℝ) = finrank ℝ (ℝ ∙ v)ᗮ := by
    rw [finrank_orthogonal_span_singleton (n := n+1) (show v ≠ 0 by intro h; simp [h] at hv)]
    simp
  let L := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hdim).some
  let U := L.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv)
  refine ⟨(U.trans e).trans (fiberHomeo b).symm, ?_, fun a => ?_⟩
  · apply (fiberHomeo b).injective
    exact (fiberHomeo b).apply_symm_apply (e (U ∞))
  · have col (z : Fin (n+1) → ℝ) :
        last (((U.trans e).trans (fiberHomeo b).symm) ↑z).val =
          (‖L z‖ ^ 2 + 4 : ℝ)⁻¹ • ((4 : ℝ) • (L z).val.val + (‖L z‖ ^ 2 - 4) • last x) :=
      last_join b (e (U ↑z))
    erw [col (-a),col a,map_neg,norm_neg,map_smul,map_add,map_smul,map_smul,
      R_self (last x)]
    have h : inner ℝ v (L a).val = 0 := mem_orthogonal_singleton_iff_inner_right.mp (L a).property
    rw [R_orth (last x) (L a).val.val h]
    rfl

private def axis (i : Fin j) (t : I) (x : Frames N j) :=
  (1-t.val) • (drop x).val i + t.val • last x

private lemma axis_ne (i : Fin j) (t : I) (x : Frames N j) : axis i t x ≠ 0 := by
  intro h
  have a := congrArg (inner ℝ ((drop x).val i)) h
  simp [axis, inner_add_right, real_inner_smul_right, 
    (drop x).property.norm_eq_one,(last_mem x).2] at a
  have b := congrArg (inner ℝ (last x)) h
  simp [axis, inner_add_right, real_inner_smul_right, 
    (last_mem x).1,inner_eq_zero_symm.mpr ((last_mem x).2 i)] at b
  simp [b] at a

private lemma reflect_cont {X : Type} [TopologicalSpace X] {u w : X → Ambient ℝ N}
    (hu : Continuous u) (hw : Continuous w) (h : ∀ z, u z ≠ 0) :
    Continuous fun z => R (u z) (w z) := by
  unfold R
  simp only [reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq]
  exact (continuous_const.smul (((hu.inner hw).div (hu.norm.pow 2)
    (fun z => pow_ne_zero _ (norm_ne_zero_iff.mpr (h z)))).smul hu)).sub hw

private def motion (i : Fin j) (x : Frames N j) (t : I) (y : Frames N j) :=
  rotate ((R (axis i t y)).trans (R (axis i t x))) y

private lemma motion_cont (i : Fin j) (x : Frames N j) :
    Continuous (fun z : I × Frames N j => motion i x z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro l
  have c : Continuous (fun z : I × Frames N j => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have a (l : Fin (j+1)) : Continuous (fun z : I × Frames N j => z.2.val l) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  have c₁ : Continuous (fun z : I × Frames N j => axis i z.1 x) :=
    ((continuous_const.sub c).smul continuous_const).add (c.smul continuous_const)
  have c₂ : Continuous (fun z : I × Frames N j => axis i z.1 z.2) :=
    ((continuous_const.sub c).smul (a i.castSucc)).add (c.smul (a (Fin.last j)))
  have h := reflect_cont c₂ (a l) (fun z => axis_ne i z.1 z.2)
  change Continuous (fun z : I × Frames N j => R (axis i z.1 x) (R (axis i z.1 z.2) (z.2.val l)))
  exact reflect_cont c₁ h (fun z => axis_ne i z.1 x)

private lemma motion_fixed (i : Fin j) (x : Frames N j) (t : I) :
    motion i x t x = x :=
  Subtype.ext (funext fun k => R_twice (axis i t x) (x.val k))

private lemma motion_start (i : Fin j) (x y : Frames N j) (h : drop y = drop x) :
    motion i x 0 y = y := by
  have e : axis i 0 y = axis i 0 x := by simp [axis,h]
  unfold motion
  rw [e]
  exact Subtype.ext (funext fun k => R_twice (axis i 0 x) (y.val k))

private lemma motion_end (i : Fin j) (x y z : Frames N j) (h : drop y = drop x)
    (k : drop z = drop x) (l : last z = R (last x) (last y)) :
    motion i x 1 y = z := by
  have e (w : Frames N j) : axis i 1 w = last w := by simp [axis]
  unfold motion
  rw [e,e]
  apply extV
  · rw [k]
    apply Subtype.ext
    funext a
    change R (last x) (R (last y) ((drop y).val a)) = _
    have o (w : Frames N j) : R (last w) ((drop w).val a) = -(drop w).val a :=
      R_orth _ _ (inner_eq_zero_symm.mpr ((last_mem w).2 a))
    rw [o,h,map_neg,o,neg_neg]
  · change R (last x) (R (last y) (last y)) = _
    rw [R_self (last y),l]

private lemma equal_image (x : Frames N j) (i : Fin j)
    (q r : CubeMap (n+1) (pt drop x))
    (hr : ∀ t, last (r.val t).val = R (last x) (last (q.val t).val)) :
    inclusion n x (cubeClass q) = inclusion n x (cubeClass r) := by
  apply (higherClassEquality _ _ x (cubeMap (incl (pt drop x)) q)
    (cubeMap (incl (pt drop x)) r)).mpr
  have cq : Continuous (fun t : UnitCube (n+1) => (q.val t).val) :=
    continuous_subtype_val.comp q.val.continuous
  have cp : Continuous (fun z : I × UnitCube (n+1) => (z.1,(q.val z.2).val)) :=
    continuous_fst.prodMk (cq.comp continuous_snd)
  have cm := (motion_cont i x).comp cp
  refine ⟨{ toFun := fun z => motion i x z.1 (q.val z.2).val
            continuous_toFun := cm
            map_zero_left := fun t => motion_start i x _ (q.val t).property
            map_one_left := fun t => ?_
            prop' := fun t z hz => ?_ }⟩
  · change motion i x 1 (q.val t).val = (r.val t).val
    exact motion_end i x _ _ (q.val t).property (r.val t).property (hr t)
  · change motion i x t (q.val z).val = (q.val z).val
    rw [show q.val z = pt drop x from q.property z hz]
    exact motion_fixed i x _

private lemma relation (x : Frames N j) (hn : N = j + (n+2)) (hj : 0 < j)
    (hp : 0 < n) (ho : Odd (n+1)) :
    ∃ (d : DegreeCoord n x) (a : FiberGroup n x), (d a).toAdd = 1 ∧
      inclusion n x a = (inclusion n x a)⁻¹ := by
  obtain ⟨u,hu,neg⟩ := columnChart x hn
  have hb (t : UnitCube (n+1)) : u (collapse _ t) = pt drop x ↔ t ∈ CubeBoundary _ := by
    rw [← hu,u.injective.eq_iff,collapse_boundary]
  let q : CubeMap (n+1) (pt drop x) :=
    ⟨⟨fun t => u (collapse _ t),u.continuous.comp (collapse_continuous _)⟩,
      fun t h => (hb t).mpr h⟩
  obtain ⟨d,hd⟩ := cyclic x hn hp q (u.surjective.comp (collapse_surj n)) hb
    (fun s t h => (collapse_fiber s t (u.injective h)).imp_right
      (fun k => (congrArg u k).trans hu))
  obtain ⟨r,hr,he⟩ := reverseCube q ho
  refine ⟨d,cubeClass q,hd,?_⟩
  rw [← map_inv,← hr]
  apply equal_image x ⟨0,hj⟩ q r
  intro t
  by_cases h : t ∈ CubeBoundary (n+1)
  · rw [show q.val t = pt drop x from (hb t).mpr h,
        show r.val t = pt drop x from r.property t h]
    exact (R_self (last x)).symm
  obtain ⟨a,rfl⟩ := (inside_range _ t).mpr h
  rw [he,reverse_inside]
  change last (u (collapse _ (inside _ (-a)))).val =
    R (last x) (last (u (collapse _ (inside _ a))).val)
  rw [collapse_inside,collapse_inside,neg]
 
theorem compute : statement := by
  intro N j n hn hj hp ho x
  obtain ⟨d,a,ha,hi⟩ := relation x hn hj (by omega) ho
  obtain ⟨_,_,h,ℓ,hℓ,_⟩ := stiefel N j n hn
  have sur := (h x).2.1
  have inj : Function.Injective (ℓ x) := by
    apply (injective_iff_map_eq_one _).mpr
    intro y hy
    obtain ⟨b,rfl⟩ := sur y
    have hz : ((d b).toAdd : ZMod 2) = 0 := (hℓ x d b).symm.trans (congrArg Multiplicative.toAdd hy)
    have dv : (2 : ℤ) ∣ (d b).toAdd := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    obtain ⟨m,hm⟩ := dv
    have e : b = a ^ (2 * m) := by
      apply d.injective
      apply Multiplicative.toAdd.injective
      simp [map_zpow,ha,hm]
    have sq : inclusion n x a ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = ↑(2 : ℕ) by rfl, zpow_natCast, pow_two]
      exact mul_eq_one_iff_eq_inv.mpr hi
    rw [e,map_zpow,zpow_mul,sq,one_zpow]
  have onto : Function.Surjective (ℓ x) := by
    intro y
    obtain ⟨m,hm⟩ := ZMod.intCast_surjective y.toAdd
    refine ⟨inclusion n x (d.symm (Multiplicative.ofAdd m)), Multiplicative.toAdd.injective ?_⟩
    rw [hℓ,d.apply_symm_apply]
    exact hm
  exact ⟨⟨d⟩,MulEquiv.ofBijective (ℓ x) ⟨inj,onto⟩,hℓ x⟩

end IndexGeometry.TOP08.FirstFrameGroup
