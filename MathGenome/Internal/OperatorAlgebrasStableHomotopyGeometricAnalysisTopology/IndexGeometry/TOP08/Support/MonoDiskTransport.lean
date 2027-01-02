import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoDiskTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCGMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.MonoDisk
open JointTopology.Homotopy JointTopology.Bundles HObCo.Spec P202.Cellular P202Specs.Topology
open HCG
open scoped unitInterval Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem restrictCellsProof : restrictCells := by
  intro X E B _ _ _ _ f p A m P u hs
  let s : LiftOn f p (stage A m) :=
    ⟨⟨fun x => u.map ⟨x.val,hs x.property⟩,
      u.map.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,fun _ => u.over _⟩
  refine ⟨s,fun x y h => congrArg u.map (Subtype.ext h),?_⟩
  intro c d
  constructor
  · intro h
    exact ⟨⟨fun x => u.map ⟨d x.val,h x⟩,u.map.continuous.comp
      ((d.continuous.comp continuous_subtype_val).subtype_mk _)⟩,
      fun x => ⟨h x,rfl⟩,fun _ => u.over _,fun _ => rfl⟩
  · intro h
    exact ⟨⟨fun x => u.map ⟨d x,h x⟩,u.map.continuous.comp
      (d.continuous.subtype_mk _)⟩,
      fun x => ⟨h x,rfl⟩,fun _ => u.over _,fun _ => rfl⟩

variable {m : ℕ}
private def shrink (m : ℕ) : C(↥(Disk m) × I,↥(Disk m)) :=
  ⟨fun z => ⟨(1-(z.2 : ℝ)) • z.1.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr z.2.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ z.2.property.1)).trans
      (by simpa only [dist_zero_right] using Metric.mem_closedBall.mp z.1.property)⟩,by fun_prop⟩

private lemma start (z : ↥(Disk m)) : shrink m (z,0) = z := by
  apply Subtype.ext
  simp [shrink]

private lemma finish (z : ↥(Disk m)) : shrink m (z,1) = center m := by
  apply Subtype.ext
  simp [shrink,center]

private def ray (m : ℕ) : C(↥(Sphere m) × I,↥(Disk m)) :=
  ⟨fun z => shrink m (boundaryInclusion m z.1,z.2),
    (shrink m).continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)⟩

theorem filledProof : filled := by
  intro E B _ _ m p a s u hu edge
  refine ⟨forgetK.symm ⟨u (center m),hu _⟩,rfl,shrink m,u.comp (ray m),start,finish,?_,?_,
    fun z t => hu _⟩
  · intro z
    change u (shrink m (_,0)) = _
    rw [start,edge]
  · intro z
    exact congrArg u (finish _)

open private fiberChart from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport

private lemma radialNorm (z : ↥(Sphere m)) {r : ℝ} (h : 0 ≤ r) :
    ‖r • z.val‖ = r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h,
    mem_sphere_zero_iff_norm.mp z.property,mul_one]

private def atRadius (z : ↥(Sphere m)) (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 1) : ↥(Disk m) :=
  ⟨r • z.val, by rw [Metric.mem_closedBall,dist_zero_right,radialNorm z h]; exact h'⟩

private def positiveRadius (z : ↥(Sphere m)) (r : ℝ) (h : 0 < r) (h' : r ≤ 1) : Punct m :=
  ⟨atRadius z r h.le h',by
    intro eq
    have hz : r • z.val = 0 := congrArg Subtype.val eq
    have hr := radialNorm z h.le
    rw [hz,norm_zero] at hr
    exact h.ne hr⟩

private theorem generalLink (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z]
    [HCG.Spec.Generated Z] (j : Y ≃ Z) (cj : Continuous j.symm)
    (lift : ∀ {T : Type} [TopologicalSpace T] [HCG.Spec.Generated T]
      {g : T → Y}, Continuous g → Continuous (j ∘ g)) : LinkStatement Y Z j := by
  intro E B _ _ m p a s u hu edge c hc
  let o := center m
  let w := fiberChart c (a o) hc
  let e : Z ≃ₜ HTransport.Spec.Fiber p (a o) :=
    { toFun := fun z => forgetK.symm (w.symm (j.symm z))
      invFun := fun x => j (w (forgetK x))
      left_inv := by intro z; simp
      right_inv := by intro x; simp
      continuous_toFun := HCGMaps.liftContinuous (w.symm.continuous.comp cj)
      continuous_invFun := lift (w.continuous.comp HCGMaps.forgetContinuous) }
  have he (y : Y) : HTransport.Spec.val (e (j y)) =
      (c.trivialization.symm (⟨a o,hc⟩,y)).val := by
    change (w.symm (j.symm (j y))).val = _
    rw [j.symm_apply_apply]
    rfl
  obtain ⟨ε,hε,small⟩ := Metric.mem_nhds_iff.mp
    ((c.isOpen_baseSet.preimage a.continuous).mem_nhds
      (show o ∈ a ⁻¹' c.baseSet from hc))
  refine ⟨e,he,min ε 1,lt_min hε zero_lt_one,?_⟩
  intro r hr lt
  obtain ⟨re,r1⟩ := lt_min_iff.mp lt
  have inside (x : ↥(Disk m)) (hx : ‖x.val‖ ≤ r) : a x ∈ c.baseSet := by
    apply small
    rw [Metric.mem_ball,Subtype.dist_eq,show o.val = 0 from rfl,dist_zero_right]
    exact hx.trans_lt re
  let l : C(↥(Sphere m),Punct m) :=
    ⟨fun z => positiveRadius z r hr r1.le,by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact (continuous_const (y := r)).smul continuous_subtype_val⟩
  have hl (z) : ‖(l z).val.val‖ = r := radialNorm z hr.le
  have hlc (z) : p (u (l z)) ∈ c.baseSet := by
    rw [hu]
    exact inside _ (hl z).le
  let v : C(↥(Sphere m),↥(p ⁻¹' c.baseSet)) :=
    ⟨fun z => ⟨u (l z),hlc z⟩,(u.continuous.comp l.continuous).subtype_mk _⟩
  let b : C(↥(Sphere m),Y) :=
    ⟨fun z => (c.trivialization (v z)).2,(c.trivialization.continuous.comp v.continuous).snd⟩
  let k : C(↥(Sphere m),HTransport.Spec.Fiber p (a o)) :=
    ⟨fun z => e (j (b z)),e.continuous.comp (lift b.continuous)⟩
  refine ⟨l,b,k,fun _ => rfl,fun z => ⟨hlc z,rfl⟩,fun _ => rfl,?_⟩
  let T := ↥(Sphere m) × I
  let R (x : T) := 1 - (x.2 : ℝ)
  have cR : Continuous R := continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  have R0 (x : T) : 0 ≤ R x := sub_nonneg.mpr x.2.property.2
  have R1 (x : T) : R x ≤ 1 := sub_le_self _ x.2.property.1
  let out : C(T,Punct m) :=
    ⟨fun x => positiveRadius x.1 (max r (R x)) (hr.trans_le (le_max_left _ _))
      (max_le r1.le (R1 x)),by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact (continuous_const.max cR).smul (continuous_subtype_val.comp continuous_fst)⟩
  let inn : C(T,↥(Disk m)) :=
    ⟨fun x => atRadius x.1 (min r (R x)) (le_min hr.le (R0 x))
      ((min_le_left _ _).trans r1.le),by
        apply Continuous.subtype_mk
        exact (continuous_const.min cR).smul (continuous_subtype_val.comp continuous_fst)⟩
  have hi (x) : a (inn x) ∈ c.baseSet := by
    apply inside
    exact (radialNorm x.1 (le_min hr.le (R0 x))).le.trans (min_le_left _ _)
  let pair : C(T,↥(c.baseSet) × Y) :=
    ⟨fun x => (⟨a (inn x),hi x⟩,b x.1),
      ((a.continuous.comp inn.continuous).subtype_mk _).prodMk
        (b.continuous.comp continuous_fst)⟩
  let inner : C(T,E) :=
    ⟨fun x => (c.trivialization.symm (pair x)).val,
      continuous_subtype_val.comp (c.trivialization.symm.continuous.comp pair.continuous)⟩
  have innerOver (x) : p (inner x) = a (inn x) := by
    have h := (c.over_base (c.trivialization.symm (pair x))).symm
    rw [c.trivialization.apply_symm_apply] at h
    exact h
  -- Both formulas have continuous extensions to the entire cylinder.
  -- At the seam the chart inverse recovers the section on the link.
  have seam (x : T) (hx : R x = r) : inner x = u (out x) := by
    have eo : out x = l x.1 := by
      apply Subtype.ext
      apply Subtype.ext
      change max r (R x) • x.1.val = r • x.1.val
      rw [hx,max_self]
    have ei : inn x = (l x.1).val := by
      apply Subtype.ext
      change min r (R x) • x.1.val = r • x.1.val
      rw [hx,min_self]
    have ep : pair x = c.trivialization (v x.1) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change a (inn x) = _
      rw [ei,c.over_base]
      exact (hu _).symm
    change (c.trivialization.symm (pair x)).val = _
    rw [ep,c.trivialization.symm_apply_apply,eo]
    rfl
  let H : C(T,E) :=
    ⟨fun x => if R x ≤ r then inner x else u (out x),
      continuous_if_le cR continuous_const inner.continuous.continuousOn
        (u.continuous.comp out.continuous).continuousOn seam⟩
  refine ⟨shrink m,H,start,finish,?_,?_,?_⟩
  · intro z
    have hz : R (z,0) = 1 := by simp [R]
    change (if R (z,0) ≤ r then inner (z,0) else u (out (z,0))) = _
    rw [ite_eq_right (by rw [hz]; exact not_le.mpr r1)]
    refine (congrArg u ?_).trans (edge z)
    apply Subtype.ext
    apply Subtype.ext
    change max r (R (z,0)) • z.val = z.val
    rw [hz,max_eq_right r1.le,one_smul]
  · intro z
    have hz : R (z,1) = 0 := by simp [R]
    change (if R (z,1) ≤ r then inner (z,1) else u (out (z,1))) =
      HTransport.Spec.val (e (j (b z)))
    rw [ite_eq_left (by rw [hz]; exact hr.le),he]
    have eq : pair (z,1) = (⟨a o,hc⟩,b z) := by
      refine Prod.ext (Subtype.ext (congrArg a ?_)) rfl
      apply Subtype.ext
      change min r (R (z,1)) • z.val = 0
      rw [hz,min_eq_right hr.le,zero_smul]
    exact congrArg (fun q => (c.trivialization.symm q).val) eq
  · intro z t
    change p (if R (z,t) ≤ r then inner (z,t) else u (out (z,t))) = _
    split
    next h =>
      rw [innerOver]
      apply congrArg a
      apply Subtype.ext
      change min r (R (z,t)) • z.val = R (z,t) • z.val
      rw [min_eq_right h]
    next h =>
      rw [hu]
      apply congrArg a
      apply Subtype.ext
      change max r (R (z,t)) • z.val = R (z,t) • z.val
      rw [max_eq_right (le_of_not_ge h)]

theorem linkProof : link := by
  intro Y _ _
  exact generalLink Y Y (Equiv.refl Y) continuous_id (fun h => h)

theorem linkKProof : linkK := by
  intro Y _
  exact generalLink Y (K Y) forgetK.symm HCGMaps.forgetContinuous
    (fun h => HCGMaps.liftContinuous h)

end IndexGeometry.TOP08.MonoDisk
