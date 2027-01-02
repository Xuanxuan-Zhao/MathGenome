import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.MayerVietoris
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_6
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Equiv.Opposite
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.QuaternionEuler
noncomputable section
open scoped Quaternion ContDiff
open Set TopologicalSpace
namespace IndexGeometry.TOP08.QuaternionClutch
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {E : Core} {h j : ℤ}

open Classical
variable (H : Presents E h j)
include H in
private theorem normChange (i k : Bool) (x : S4)
    (hx : x ∈ E.baseSet i ∩ E.baseSet k) (v : ℍ) :
    ‖E.coordChange i k x v‖ = ‖v‖ :=
  ((H.2.2.2 i k).2 x (by rwa [← H.1])).1 v

private def readUnit (i : Bool) (p : UnitTotal E) : S4 × S3 :=
  (p.val.1, if hi : p.val.1 ∈ E.baseSet i then
    ⟨(E.localTriv i p.val).2, mem_sphere_zero_iff_norm.mpr
      ((normChange H _ _ _ ⟨E.mem_baseSet_at _, hi⟩ p.val.2).trans p.property)⟩
    else 1)

private def putUnit (i : Bool) (q : S4 × S3) : UnitTotal E :=
  if hi : q.1 ∈ E.baseSet i then
    ⟨(E.localTriv i).toOpenPartialHomeomorph.symm (q.1,q.2.val),
      (normChange H _ _ _ ⟨hi,E.mem_baseSet_at _⟩ q.2.val).trans
        (mem_sphere_zero_iff_norm.mp q.2.property)⟩
  else ⟨⟨q.1,q.2.val⟩, mem_sphere_zero_iff_norm.mp q.2.property⟩

private theorem read_eq (i : Bool) (p : UnitTotal E) (hp : p.val.1 ∈ E.baseSet i) :
    ((readUnit H i p).1, (readUnit H i p).2.val) = E.localTriv i p.val := by
  unfold readUnit
  rw [dite_eq_left hp]
  rfl

private theorem put_eq (i : Bool) (q : S4 × S3) (hq : q.1 ∈ E.baseSet i) :
    (putUnit H i q).val = (E.localTriv i).toOpenPartialHomeomorph.symm (q.1,q.2.val) := by
  unfold putUnit
  rw [dite_eq_left hq]

def unitChart (i : Bool) : OpenPartialHomeomorph (UnitTotal E) (S4 × S3) where
  source := {p | p.val.1 ∈ E.baseSet i}
  target := {q | q.1 ∈ E.baseSet i}
  toFun := readUnit H i
  invFun := putUnit H i
  map_source' _ hp := hp
  map_target' q hq := by
    change (putUnit H i q).val.1 ∈ E.baseSet i
    rw [put_eq H i q hq]
    exact hq
  left_inv' p hp := by
    apply Subtype.ext
    rw [put_eq H i (readUnit H i p) hp, read_eq H i p hp]
    exact (E.localTriv i).toOpenPartialHomeomorph.left_inv ((E.mem_localTriv_source i _).mpr hp)
  right_inv' q hq := by
    have hm : (putUnit H i q).val.1 ∈ E.baseSet i := by
      rw [put_eq H i q hq]
      exact hq
    have eq := read_eq H i _ hm
    rw [put_eq H i q hq] at eq
    have he := eq.trans ((E.localTriv i).toOpenPartialHomeomorph.right_inv
      (show (q.1,q.2.val) ∈ (E.localTriv i).target from (E.mem_localTriv_target i _).mpr (by rw [← E.baseSet_at]; exact hq)))
    exact Prod.ext (congrArg (@Prod.fst S4 ℍ) he) (Subtype.ext (congrArg (@Prod.snd S4 ℍ) he))
  open_source := (E.isOpen_baseSet i).preimage (E.continuous_proj.comp continuous_subtype_val)
  open_target := (E.isOpen_baseSet i).preimage continuous_fst
  continuousOn_toFun := (Topology.IsInducing.id.prodMap .subtypeVal).continuousOn_iff.mpr
    (((E.localTriv i).continuousOn_toFun.comp continuous_subtype_val.continuousOn
      (fun _ hx => (E.mem_localTriv_source i _).mpr hx)).congr (fun p hp => read_eq H i p hp))
  continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    (((E.localTriv i).continuousOn_invFun.comp
      (continuous_id.prodMap continuous_subtype_val).continuousOn
      (fun _ hx => (E.mem_localTriv_target i _).mpr (by rw [← E.baseSet_at]; exact hx))).congr (fun q hq => put_eq H i q hq))

include H in
theorem closedSphereBundle : ClosedSphereBundle E := by
  let c := unitChart H
  have cover (p : UnitTotal E) : ∃ i, p ∈ (c i).source :=
    ⟨_, E.mem_baseSet_at p.val.1⟩
  refine ⟨?_, ?_, ?_, H.2.1, c, cover, ?_, ?_⟩
  · let f (i : Bool) (q : Disk × S3) := (c i).symm ((diskChart i q.1).val, q.2)
    have cont (i : Bool) : Continuous (f i) := by
      apply (c i).continuousOn_symm.comp_continuous
      · exact (continuous_subtype_val.comp ((diskChart i).continuous.comp continuous_fst)).prodMk continuous_snd
      · intro q
        change (diskChart i q.1).val ∈ E.baseSet i
        rw [H.1]
        exact half_subset i (diskChart i q.1).property
    have all : ⋃ i, range (f i) = univ := by
      apply eq_univ_of_forall
      intro p
      obtain ⟨i,hi⟩ : ∃ i, p.val.1 ∈ half i := by
        rcases le_total 0 p.val.1.val.2 with hpos|hneg
        · exact ⟨false,hpos⟩
        · exact ⟨true,hneg⟩
      have hp : p ∈ (c i).source := by
        change p.val.1 ∈ E.baseSet i
        rw [H.1]
        exact half_subset i hi
      refine mem_iUnion.mpr ⟨i, ((diskChart i).symm ⟨p.val.1, hi⟩, (c i p).2), ?_⟩
      unfold f
      dsimp only
      rw [Homeomorph.apply_symm_apply]
      exact (c i).left_inv hp
    exact isCompact_univ_iff.mp (all ▸ isCompact_iUnion (fun i => isCompact_range (cont i)))
  · apply t2Space_iff_disjoint_nhds.mpr
    intro p q hpq
    by_cases he : p.val.1 = q.val.1
    · obtain ⟨i,hi⟩ := cover p
      have hq : q ∈ (c i).source := by
        change q.val.1 ∈ E.baseSet i
        rw [← he]
        exact hi
      exact ((c i).continuousAt hi).tendsto.disjoint
        (disjoint_nhds_nhds.mpr (fun e => hpq ((c i).injOn hi hq e)))
        ((c i).continuousAt hq)
    · have hc : Continuous (fun p : UnitTotal E => p.val.1) :=
        E.continuous_proj.comp continuous_subtype_val
      exact (hc.tendsto p).disjoint (disjoint_nhds_nhds.mpr he) (hc.tendsto q)
  · let : ∀ i, SecondCountableTopology ↥(c i).source :=
      fun i => (c i).toHomeomorphSourceTarget.secondCountableTopology
    exact secondCountableTopology_of_countable_cover (U := fun i => (c i).source)
      (fun i => (c i).open_source) (eq_univ_of_forall fun p => mem_iUnion.mpr (cover p))
  · intro i
    rw [← H.1]
    exact ⟨rfl,rfl,read_eq H i⟩
  · intro i k
    by_cases hik : i = k
    · subst k
      exact ⟨Prod.snd, fun _ _ => ⟨contDiffAt_snd,rfl,rfl⟩⟩
    obtain ⟨F,hF,he⟩ := (H.2.2.2 i k).1
    refine ⟨F, fun p hp => ?_⟩
    have hx : p.val.1 ∈ patch i ∩ patch k := by rw [← H.1]; exact hp
    have hn : p.val.1.val.1 ≠ 0 := by
      cases i <;> cases k <;> simp [patch] at hx hik <;> grind
    refine ⟨hF _ hn,rfl,?_⟩
    change (readUnit H k p).2.val = F (p.val.1.val.1, (readUnit H i p).2.val)
    have val (a : Bool) (ha : p.val.1 ∈ E.baseSet a) :
        (readUnit H a p).2.val = E.coordChange (E.indexAt p.val.1) a p.val.1 p.val.2 :=
      congrArg (@Prod.snd S4 ℍ) (read_eq H a p ha)
    rw [← he _ hx, val i hp.1, val k hp.2]
    exact (E.coordChange_comp _ i k _ ⟨⟨E.mem_baseSet_at _, hp.1⟩,hp.2⟩ p.val.2).symm

/-- The equator, in the first frame. -/
def equatorialPoint (u v : S3) : UnitTotal E :=
  (unitChart H false).symm (rim u,v)

theorem equatorialCoordinates (u v : S3) :
    unitChart H false (equatorialPoint H u v) = (rim u,v) ∧
    unitChart H true (equatorialPoint H u v) = (rim u,u ^ h * v * u ^ j) := by
  have hm (i : Bool) : rim u ∈ E.baseSet i := by
    rw [H.1]
    exact Or.inl (ne_zero_of_mem_unit_sphere u)
  have hp : (equatorialPoint H u v).val =
      (E.localTriv false).toOpenPartialHomeomorph.symm (rim u,v.val) :=
    put_eq H false _ (hm false)
  refine ⟨(unitChart H false).right_inv (hm false), ?_⟩
  have ht : (equatorialPoint H u v).val.1 ∈ E.baseSet true := by
    rw [hp]
    exact hm true
  have e := read_eq H true _ ht
  rw [hp, E.localTriv_symm_fst, E.localTriv_apply] at e
  have hv := congrArg (@Prod.snd S4 ℍ) e
  dsimp only at hv
  rw [E.coordChange_comp false _ true _ ⟨⟨hm _, E.mem_baseSet_at _⟩,hm _⟩, H.2.2.1] at hv
  exact Prod.ext (congrArg (@Prod.fst S4 ℍ) e) (Subtype.ext hv)

open private times cls_times from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.QuaternionEuler

/-- On π₃ of the overlap, the two fibre projections have rows (0,1)
and (h+j,1), with multiplicative notation for homotopy classes. -/
theorem equatorialClasses (a b : Cube3) :
    ∃ d : Cube3, (∀ t, (unitChart H false (equatorialPoint H (a t) (b t))).2 = b t ∧
      (unitChart H true (equatorialPoint H (a t) (b t))).2 = d t) ∧
      cls d = cls a ^ (h+j) * cls b := by
  obtain ⟨c,hc,ec⟩ := (powerDegree h).2.2 a
  obtain ⟨d,hd,ed⟩ := (powerDegree j).2.2 a
  refine ⟨times (times c b) d, fun t => ?_, ?_⟩
  · obtain ⟨ef,et⟩ := equatorialCoordinates H (a t) (b t)
    rw [ef,et]
    refine ⟨rfl,?_⟩
    change a t ^ h * b t * a t ^ j = c t * b t * d t
    rw [hc,hd]
  rw [cls_times, cls_times, ec, ed, zpow_add, mul_right_comm]

theorem equatorialMatrix (r : ℤ) :
    Function.Bijective (fun p : ℤ × ℤ => (p.2, r * p.1 + p.2)) ↔ |r| = 1 := by
  constructor
  · intro hb
    obtain ⟨⟨x,y⟩,hxy⟩ := hb.2 (0,1)
    simp at hxy
    have hr : r * x = 1 := by omega
    have hd : |r| ∣ 1 := ⟨|x|, by rw [← abs_mul, hr, abs_one]⟩
    have hle := Int.le_of_dvd (by decide : (0:ℤ) < 1) hd
    have hn : r ≠ 0 := by intro he; simp [he] at hr
    have := abs_pos.mpr hn
    omega
  · intro hr
    rw [abs_eq_max_neg] at hr
    have hsq : r * r = 1 := by
      rcases (show r = 1 ∨ r = -1 by omega) with e|e <;> simp [e]
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun q => (r * (q.2 - q.1),q.1), ?_, ?_⟩
    · intro p
      simp [← mul_assoc, hsq]
    · intro p
      simp [← mul_assoc, hsq]

/-- Express the two coordinate classes in any common integral generator.
The second summand may subsequently be negated for the MV sign convention. -/
theorem integralCoordinates
    (e : HomotopyGroup (Fin 3) S3 1 ≃* Multiplicative ℤ) (a b : Cube3) :
    ∃ d : Cube3, (∀ t, (unitChart H false (equatorialPoint H (a t) (b t))).2 = b t ∧
      (unitChart H true (equatorialPoint H (a t) (b t))).2 = d t) ∧
      (e (cls d)).toAdd = (h+j) * (e (cls a)).toAdd + (e (cls b)).toAdd := by
  obtain ⟨d,hd,ed⟩ := equatorialClasses H a b
  refine ⟨d,hd,?_⟩
  rw [ed, map_mul, map_zpow]
  simp

open P202Specs.Topology

def standardThree : S3 ≃ₜ Geometry.StandardSphere 3 := by
  let e : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((stdOrthonormalBasis ℝ ℍ).reindex (finCongr Quaternion.finrank_eq_four)).repr
  exact {
    toFun := fun x => ⟨e x.val, mem_sphere_zero_iff_norm.mpr
      ((e.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
    invFun := fun y => ⟨e.symm y.val, mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp y.property))⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

private def transportThree {Y : Type} [TopologicalSpace Y] (e : S3 ≃ₜ Y) :
    HomotopyGroup (Fin 3) S3 1 ≃* HomotopyGroup (Fin 3) Y (e 1) := by
  let f : PointedMap S3 Y 1 (e 1) := ⟨⟨e,e.continuous⟩,rfl⟩
  let g : PointedMap Y S3 (e 1) 1 := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply _⟩
  refine { toFun := rawHigherMap 2 f, invFun := rawHigherMap 2 g,
           map_mul' := map_mul _, left_inv := ?_, right_inv := ?_ }
  · intro a
    refine Quotient.inductionOn a fun u => ?_
    exact congrArg (Quotient.mk _) (show cubeMap g (cubeMap f u) = u from
      GenLoop.ext _ _ fun _ => e.symm_apply_apply _)
  · intro a
    refine Quotient.inductionOn a fun u => ?_
    exact congrArg (Quotient.mk _) (show cubeMap f (cubeMap g u) = u from
      GenLoop.ext _ _ fun _ => e.apply_symm_apply _)

theorem threeDegree :
    Nonempty (HomotopyGroup (Fin 3) S3 1 ≃* Multiplicative ℤ) := by
  obtain ⟨⟨q,hq⟩,D⟩ := JointTopology.Homotopy.C2_6.degree 1 (standardThree 1)
  obtain ⟨_,d,_⟩ := D q hq
  exact ⟨((transportThree standardThree).trans MulOpposite.opMulEquiv).trans
    d.toMultiplicativeRight⟩

abbrev PiThree := HomotopyGroup (Fin 3) S3 1

def overlapMap (h j : ℤ) (p : PiThree × PiThree) : PiThree × PiThree :=
  (p.2, p.1 ^ (h+j) * p.2)

theorem overlapMap_eq (a b : Cube3) :
    ∃ d : Cube3, (∀ t, (unitChart H false (equatorialPoint H (a t) (b t))).2 = b t ∧
      (unitChart H true (equatorialPoint H (a t) (b t))).2 = d t) ∧
      overlapMap h j (cls a,cls b) = (cls b,cls d) := by
  obtain ⟨d,hd,ed⟩ := equatorialClasses H a b
  exact ⟨d,hd,Prod.ext rfl ed.symm⟩

theorem overlapMap_bijective (h j : ℤ) :
    Function.Bijective (overlapMap h j) ↔ |h+j| = 1 := by
  obtain ⟨e⟩ := threeDegree
  let f : PiThree ≃ ℤ := e.toEquiv.trans Multiplicative.toAdd
  let g := Equiv.prodCongr f f
  let m := fun p : ℤ × ℤ => (p.2, (h+j) * p.1 + p.2)
  have he : g ∘ overlapMap h j = m ∘ g := by
    funext p
    change ((e p.2).toAdd, (e (p.1 ^ (h+j) * p.2)).toAdd) =
      ((e p.2).toAdd, (h+j) * (e p.1).toAdd + (e p.2).toAdd)
    rw [map_mul, map_zpow]
    simp
  rw [← equatorialMatrix]
  change Function.Bijective (overlapMap h j) ↔ Function.Bijective m
  constructor
  · intro hb
    have hc := g.bijective.comp hb
    rw [he] at hc
    simpa [Function.comp_def] using hc.comp g.symm.bijective
  · intro hb
    have hc := hb.comp g.bijective
    rw [← he] at hc
    simpa [Function.comp_def] using g.symm.bijective.comp hc


private def signAt (i : Bool) : ℝ := if i then -1 else 1

private lemma signSq (i : Bool) : signAt i ^ 2 = 1 := by
  cases i <;> norm_num [signAt]

private lemma patch_iff (i : Bool) (x : S4) :
    x ∈ patch i ↔ 0 < 1 + signAt i * x.val.2 := by
  have h := x.property
  have ht : -1 ≤ x.val.2 ∧ x.val.2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg ‖x.val.1‖]
  by_cases hx : x.val.1 = 0
  · rw [hx, norm_zero] at h
    cases i <;> simp [patch,signAt,hx] <;> constructor <;> intro <;> nlinarith
  · have hp := sq_pos_of_pos (norm_pos_iff.mpr hx)
    cases i <;> simp [patch,signAt,hx] <;> nlinarith

def stereo (i : Bool) (x : ↥(patch i)) : ℍ :=
  (1 + signAt i * x.val.val.2)⁻¹ • x.val.val.1

def fromStereo (i : Bool) (y : ℍ) : ↥(patch i) := by
  let a := ‖y‖ ^ 2
  have ha : 0 < 1 + a := by unfold a; positivity
  let x : S4 := ⟨((2 / (1+a)) • y, signAt i * ((1-a)/(1+a))), by
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, signSq, one_mul]
    change (2 / (1+a)) ^ 2 * a + ((1-a)/(1+a)) ^ 2 = 1
    field_simp
    ring⟩
  refine ⟨x,(patch_iff i x).mpr ?_⟩
  change 0 < 1 + signAt i * (signAt i * ((1-a)/(1+a)))
  rw [← mul_assoc, ← sq, signSq, one_mul]
  field_simp
  linarith

def patchHomeo (i : Bool) : ↥(patch i) ≃ₜ ℍ where
  toFun := stereo i
  invFun := fromStereo i
  left_inv x := by
    have hp := (patch_iff i x.val).mp x.property
    let t := x.val.val.2
    let s := signAt i
    have hs : s^2 = 1 := signSq i
    have ht : ‖x.val.val.1‖ ^ 2 + t^2 = 1 := x.val.property
    have hd : 0 < 1 + s*t := hp
    have hnorm : ‖stereo i x‖ ^ 2 = (1 - s*t)/(1+s*t) := by
      simp only [stereo, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      change ((1+s*t)⁻¹)^2 * _ = _
      field_simp
      nlinarith [congrArg (· * t^2) hs]
    have ha : 1 + ‖stereo i x‖ ^ 2 = 2/(1+s*t) := by rw [hnorm]; field_simp; ring
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (2 / (1+‖stereo i x‖ ^ 2)) • ((1+s*t)⁻¹ • x.val.val.1) = x.val.val.1
      rw [ha, smul_smul, show 2 / (2/(1+s*t)) * (1+s*t)⁻¹ = 1 by field_simp, one_smul]
    · change s * ((1 - ‖stereo i x‖ ^ 2)/(1+‖stereo i x‖ ^ 2)) = t
      rw [ha, hnorm]
      field_simp
      linear_combination 2*t*hs
  right_inv y := by
    let a := ‖y‖ ^ 2
    have ha : 0 < 1+a := by unfold a; positivity
    change (1+signAt i * (signAt i * ((1-a)/(1+a))))⁻¹ • ((2/(1+a)) • y) = y
    rw [← mul_assoc, ← sq, signSq, one_mul, smul_smul,
      show 1+(1-a)/(1+a) = 2/(1+a) by field_simp; ring,
      inv_mul_cancel₀ (by positivity), one_smul]
  continuous_toFun := by
    unfold stereo
    have a : Continuous (fun x : ↥(patch i) => 1 + signAt i * x.val.val.2) := by fun_prop
    exact (a.inv₀ (fun x => ((patch_iff i x.val).mp x.property).ne')).smul (continuous_subtype_val.comp continuous_subtype_val).fst
  continuous_invFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun y : ℍ => ((2 / (1+‖y‖^2)) • y,
      signAt i * ((1-‖y‖^2)/(1+‖y‖^2))))
    fun_prop (disch := intro x; positivity)

/-- Restrict the given frame to any subspace of its domain. -/
def frameOver (i : Bool) (A : Set S4) (ha : A ⊆ patch i) :
    {p : UnitTotal E // p.val.1 ∈ A} ≃ₜ (↥A × S3) := by
  let c := unitChart H i
  have mem (x : S4) (hx : x ∈ A) : x ∈ E.baseSet i := by
    rw [H.1]
    exact ha hx
  have back (q : ↥A × S3) : (c.symm (q.1.val,q.2)).val.1 ∈ A := by
    change (putUnit H i (q.1.val,q.2)).val.1 ∈ A
    rw [put_eq H i _ (mem _ q.1.property)]
    exact q.1.property
  refine {
    toFun := fun p => (⟨p.val.val.1,p.property⟩,(c p.val).2)
    invFun := fun q => ⟨c.symm (q.1.val,q.2),back q⟩
    left_inv := fun p => Subtype.ext (c.left_inv (show p.val ∈ c.source from mem _ p.property))
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro q
    have e := c.right_inv (show (q.1.val,q.2) ∈ c.target from mem _ q.1.property)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd S4 S3) e)
  · refine Continuous.prodMk ((E.continuous_proj.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _) ?_
    exact (c.continuousOn.comp_continuous continuous_subtype_val
      (fun p => mem _ p.property)).snd
  · exact (c.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => mem _ q.1.property)).subtype_mk _

def piece (E : Core) (i : Bool) : Set (UnitTotal E) := {p | p.val.1 ∈ patch i}

def pieceHomeo (i : Bool) : ↥(piece E i) ≃ₜ (ℍ × S3) :=
  (frameOver H i (patch i) (Subset.refl _)).trans
    ((patchHomeo i).prodCongr (Homeomorph.refl _))

open scoped unitInterval
private def dropHorizontal : ContinuousMap.HomotopyEquiv (ℍ × S3) S3 where
  toFun := ⟨Prod.snd, continuous_snd⟩
  invFun := ⟨fun v => (0,v), by fun_prop⟩
  left_inv := ⟨{
    toFun := fun p => (p.1.val • p.2.1,p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro p; exact Prod.ext (zero_smul _ _) rfl
    map_one_left := by intro p; exact Prod.ext (one_smul _ _) rfl }⟩
  right_inv := .refl _

def pieceEquiv (i : Bool) : ContinuousMap.HomotopyEquiv ↥(piece E i) S3 :=
  (pieceHomeo H i).toHomotopyEquiv.trans dropHorizontal

abbrev Band := ↥(patch false ∩ patch true)
abbrev Radius := ↥(Ioi (0 : ℝ))

private lemma band_mem (x : S4) :
    x ∈ patch false ∩ patch true ↔ x.val.1 ≠ 0 := by
  simp [patch]
  grind

def bandStereo : Band ≃ₜ ↥({0}ᶜ : Set ℍ) := by
  let c := patchHomeo false
  have hn (x : ↥(patch false)) : c x ≠ 0 ↔ x.val ∈ patch false ∩ patch true := by
    rw [band_mem]
    have hpos := (patch_iff false x.val).mp x.property
    change (1 + signAt false * x.val.val.2)⁻¹ • x.val.val.1 ≠ 0 ↔ _
    simp [hpos.ne']
  refine {
    toFun := fun x => ⟨c ⟨x.val,x.property.1⟩, (hn _).mpr x.property⟩
    invFun := fun y => ⟨(c.symm y.val).val, (hn _).mp (by
      rw [Homeomorph.apply_symm_apply]; exact y.property)⟩
    left_inv := fun x => Subtype.ext (congrArg (fun p : ↥(patch false) => p.val) (c.symm_apply_apply
      (⟨x.val,x.property.1⟩ : ↥(patch false))))
    right_inv := fun y => Subtype.ext (c.apply_symm_apply y.val)
    continuous_toFun := (c.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp
      (c.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }

def overlapHomeo :
    ↥(piece E false ∩ piece E true) ≃ₜ ((S3 × Radius) × S3) :=
  (frameOver H false (patch false ∩ patch true) inter_subset_left).trans
    ((bandStereo.trans (homeomorphUnitSphereProd ℍ)).prodCongr (Homeomorph.refl _))

def centerRadius : Radius := ⟨1,by exact (zero_lt_one : (0:ℝ) < 1)⟩

private def dropRadius : ContinuousMap.HomotopyEquiv ((S3 × Radius) × S3) (S3 × S3) where
  toFun := ⟨fun p => (p.1.1,p.2), by fun_prop⟩
  invFun := ⟨fun p => ((p.1,centerRadius),p.2), by fun_prop⟩
  left_inv := by
    let r (t : I) (a : Radius) : Radius :=
      ⟨1-t.val+t.val*a.val, by
        have ha : 0 < a.val := a.property
        rw [mem_Ioi]
        rcases t.property.1.eq_or_lt with e|e
        · rw [← e]; norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos e ha)⟩
    refine ⟨{
      toFun := fun p => ((p.2.1.1,r p.1 p.2.1.2),p.2.2)
      continuous_toFun := by unfold r; fun_prop
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      exact Prod.ext (Prod.ext rfl (Subtype.ext (show 1-(0:I).val+(0:I).val*x.1.2.val = 1 by simp))) rfl
    · intro x
      exact Prod.ext (Prod.ext rfl (Subtype.ext (show 1-(1:I).val+(1:I).val*x.1.2.val = x.1.2.val by simp))) rfl
  right_inv := .refl _

def overlapEquiv :
    ContinuousMap.HomotopyEquiv ↥(piece E false ∩ piece E true) (S3 × S3) :=
  (overlapHomeo H).toHomotopyEquiv.trans dropRadius

include H in
theorem pieceOpen (i : Bool) : IsOpen (piece E i) := by
  unfold piece
  rw [← H.1]
  exact (unitChart H i).open_source

include H in
theorem pieceCover : piece E false ∪ piece E true = univ := by
  apply eq_univ_of_forall
  intro p
  have hm := E.mem_baseSet_at p.val.1
  rw [H.1] at hm
  cases he : E.indexAt p.val.1
  · exact Or.inl (he ▸ hm : p.val.1 ∈ patch false)
  · exact Or.inr (he ▸ hm : p.val.1 ∈ patch true)

theorem simplyConnectedThree : SimplyConnectedSpace S3 := by
  have : SimplyConnectedSpace (Geometry.StandardSphere 3) :=
    (P202.Topology.spheresSimplyConnected 3 (by decide)).2
  exact standardThree.toHomotopyEquiv.simplyConnectedSpace

include H in
theorem simplyConnectedTotal : SimplyConnectedSpace (UnitTotal E) := by
  let U := piece E false
  let V := piece E true
  have : SimplyConnectedSpace S3 := simplyConnectedThree
  have hu : SimplyConnectedSpace ↥U := (pieceEquiv H false).simplyConnectedSpace
  have hv : SimplyConnectedSpace ↥V := (pieceEquiv H true).simplyConnectedSpace
  have pu : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have pv : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have pr : PathConnectedSpace Radius :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioi (0:ℝ)).isPathConnected ⟨1,by simp⟩)
  have pw : IsPathConnected (U ∩ V) :=
    isPathConnected_iff_pathConnectedSpace.mpr (overlapHomeo H).symm.pathConnectedSpace
  have pc : PathConnectedSpace (UnitTotal E) :=
    pathConnectedSpace_iff_univ.mpr ((pieceCover H) ▸ pu.union pv pw.nonempty)
  obtain ⟨x,hx⟩ := pw.nonempty
  obtain ⟨_,uniq⟩ := P202.Topology.vanKampen _ U V (pieceOpen H false)
    (pieceOpen H true) (pieceCover H) pu pv pw x hx
  let A := Pi1 (UnitTotal E) x
  have e : MonoidHom.id A = (1 : A →* A) := by
    apply (uniq A 1 1 (by ext; rfl)).unique
    · constructor
      · ext a
        rw [Subsingleton.elim a 1,map_one,map_one]
      · ext a
        rw [Subsingleton.elim a 1,map_one,map_one]
    · constructor <;> ext <;> rfl
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨pc, fun y a => ?_⟩
  have hloop : loopClass a = 1 := by
    let b := changeBasepoint (PathConnectedSpace.somePath x y)
    apply b.injective
    rw [map_one]
    exact DFunLike.congr_fun e (b (loopClass a))
  rw [← Path.Homotopic.Quotient.eq]
  exact congrArg pathClass hloop

theorem overlapInverse (u v : S3) :
    ((overlapEquiv H).invFun (u,v)).val = equatorialPoint H u v := by
  let y := (homeomorphUnitSphereProd ℍ).symm (u,centerRadius)
  have he : (bandStereo.symm y).val = rim u := by
    have hr : rim u ∈ patch false := Or.inl (ne_zero_of_mem_unit_sphere u)
    have hst : (patchHomeo false) ⟨rim u,hr⟩ = y.val := by
      change (1 + signAt false * 0)⁻¹ • u.val = (1:ℝ) • u.val
      simp
    change ((patchHomeo false).symm y.val).val = rim u
    rw [← hst,Homeomorph.symm_apply_apply]
  change (unitChart H false).symm ((bandStereo.symm y).val,v) = _
  rw [he]
  rfl

def toPiece (E : Core) (i : Bool) :
    C(↥(piece E false ∩ piece E true), ↥(piece E i)) :=
  ⟨fun p => ⟨p.val,by cases i; exact p.property.1; exact p.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The two inclusion maps of the intersection, transported along the equivalences. -/
def inclusionModel (i : Bool) : C(S3 × S3,S3) :=
  (pieceEquiv H i).toFun.comp ((toPiece E i).comp (overlapEquiv H).invFun)

theorem inclusionModel_formula (u v : S3) :
    inclusionModel H false (u,v) = v ∧
    inclusionModel H true (u,v) = u ^ h * v * u ^ j := by
  change (unitChart H false ((overlapEquiv H).invFun (u,v)).val).2 = _ ∧
    (unitChart H true ((overlapEquiv H).invFun (u,v)).val).2 = _
  rw [overlapInverse, (equatorialCoordinates H u v).1, (equatorialCoordinates H u v).2]
  exact ⟨rfl,rfl⟩

open JointTopology.Homotopy
open P202.Topology

private def fstPoint (x y : S3) : PointedMap (S3 × S3) S3 (x,y) x :=
  ⟨⟨Prod.fst,continuous_fst⟩,rfl⟩

private def sndPoint (x y : S3) : PointedMap (S3 × S3) S3 (x,y) y :=
  ⟨⟨Prod.snd,continuous_snd⟩,rfl⟩

def piPair (n : ℕ) (x y : S3) (a : HigherPi (n+1) (S3 × S3) (x,y)) :=
  (higherInduced n (fstPoint x y) a, higherInduced n (sndPoint x y) a)

theorem piPair_bijective (n : ℕ) (x y : S3) : Function.Bijective (piPair n x y) := by
  constructor
  · intro a b hab
    obtain ⟨a,rfl⟩ := cubeClass_surjective a
    obtain ⟨b,rfl⟩ := cubeClass_surjective b
    obtain ⟨u⟩ := (higherClassEquality (n+1) S3 x (cubeMap (fstPoint x y) a)
      (cubeMap (fstPoint x y) b)).mp (congrArg Prod.fst hab)
    obtain ⟨v⟩ := (higherClassEquality (n+1) S3 y (cubeMap (sndPoint x y) a)
      (cubeMap (sndPoint x y) b)).mp (congrArg Prod.snd hab)
    apply (higherClassEquality _ _ _ _ _).mpr
    exact ⟨{
      toFun := fun z => (u z,v z)
      continuous_toFun := u.continuous.prodMk v.continuous
      map_zero_left := fun z => Prod.ext (u.map_zero_left z) (v.map_zero_left z)
      map_one_left := fun z => Prod.ext (u.map_one_left z) (v.map_one_left z)
      prop' := fun t z hz => Prod.ext (u.prop' t z hz) (v.prop' t z hz) }⟩
  · rintro ⟨a,b⟩
    obtain ⟨a,rfl⟩ := cubeClass_surjective a
    obtain ⟨b,rfl⟩ := cubeClass_surjective b
    let c : CubeMap (n+1) (x,y) := ⟨⟨fun t => (a t,b t),
      a.val.continuous.prodMk b.val.continuous⟩,
      fun t ht => Prod.ext (GenLoop.boundary a t ht) (GenLoop.boundary b t ht)⟩
    exact ⟨cubeClass c,rfl⟩

theorem lowerPiThree (n : ℕ) (hn : n+1 ≤ 2) (x : S3) :
    Subsingleton (HigherPi (n+1) S3 x) := by
  obtain ⟨_,_,hc⟩ := HSphereConn.sphere 3 (by decide)
  let e := standardThree
  let f : PointedMap S3 (Geometry.StandardSphere 3) x (e x) := ⟨⟨e,e.continuous⟩,rfl⟩
  let g : PointedMap (Geometry.StandardSphere 3) S3 (e x) x :=
    ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply _⟩
  have sub : Subsingleton (HigherPi (n+1) (Geometry.StandardSphere 3) (e x)) :=
    hc.2.2 n (by omega) _
  have left : Function.LeftInverse (higherInduced n g) (higherInduced n f) := by
    intro a
    obtain ⟨a,rfl⟩ := cubeClass_surjective a
    exact congrArg cubeClass (show cubeMap g (cubeMap f a) = a from
      GenLoop.ext _ _ fun _ => e.symm_apply_apply _)
  exact ⟨fun a b => left.injective (sub.elim _ _)⟩

private theorem square_bijective {A B C D : Type} {f : A → B} {g : C → D}
    {l : A → C} {r : B → D} (hl : Function.Bijective l) (hr : Function.Bijective r)
    (h : ∀ a, r (f a) = g (l a)) :
    Function.Bijective g ↔ Function.Bijective f := by
  rw [← Function.Bijective.of_comp_iff g hl, ← Function.Bijective.of_comp_iff' hr f,
    show r ∘ f = g ∘ l from funext h]

def inclusionPoint (i : Bool) : PointedMap (S3 × S3) S3 (1,1) 1 :=
  ⟨inclusionModel H i, by
    cases i
    · exact (inclusionModel_formula H 1 1).1
    · simpa using (inclusionModel_formula H 1 1).2⟩

def inducedPair (a : HigherPi 3 (S3 × S3) (1,1)) :=
  (higherInduced 2 (inclusionPoint H false) a,higherInduced 2 (inclusionPoint H true) a)

theorem inducedPair_bijective : Function.Bijective (inducedPair H) ↔ |h+j| = 1 := by
  let e := Equiv.prodCongr (MulOpposite.opEquiv (α := PiThree)).symm
    (MulOpposite.opEquiv (α := PiThree)).symm
  rw [← overlapMap_bijective]
  symm
  apply square_bijective (e.bijective.comp (piPair_bijective 2 1 1)) e.bijective
  intro a
  obtain ⟨a,rfl⟩ := cubeClass_surjective a
  let b := cubeMap (fstPoint 1 1) a
  let c := cubeMap (sndPoint 1 1) a
  obtain ⟨d,hd,he⟩ := overlapMap_eq H b c
  change (cls (cubeMap (inclusionPoint H false) a),cls (cubeMap (inclusionPoint H true) a)) =
    overlapMap h j (cls b,cls c)
  rw [he]
  exact Prod.ext (congrArg cls (GenLoop.ext _ _ fun t =>
    (inclusionModel_formula H (a t).1 (a t).2).1))
    (congrArg cls (GenLoop.ext _ _ fun t => by
      change inclusionModel H true (a t) = d t
      rw [← (hd t).2,(equatorialCoordinates H (b t) (c t)).2]
      exact (inclusionModel_formula H (a t).1 (a t).2).2))

abbrev HZ (n : ℕ) := HDiskClass.Spec.H.{0} n
abbrev HomZ (n : ℕ) (X : Type) [TopologicalSpace X] := (HZ n).obj (TopCat.of X)

def inducedHomology (x : HomZ 3 (S3 × S3)) :=
  ((HZ 3).map (TopCat.ofHom (inclusionModel H false)) x,
    (HZ 3).map (TopCat.ofHom (inclusionModel H true)) x)

theorem inducedHomology_bijective : Function.Bijective (inducedHomology H) ↔ |h+j| = 1 := by
  obtain ⟨_,_,f,_,_,_,_,_,_,_,_,ha,hn⟩ := C2_8.hurewicz.{0}
  have : SimplyConnectedSpace S3 := simplyConnectedThree
  have hb := (ha 1 S3 1 (fun _ => PathConnectedSpace.joined _ _) lowerPiThree).1
  have hp := (ha 1 (S3 × S3) (1,1) (fun _ => PathConnectedSpace.joined _ _) (by
    rintro n hle ⟨x,y⟩
    have hx := lowerPiThree n hle x
    have hy := lowerPiThree n hle y
    exact ⟨fun a b => (piPair_bijective n x y).1 (Subsingleton.elim _ _)⟩)).1
  rw [← inducedPair_bijective H]
  apply square_bijective hp (hb.prodMap hb)
  intro a
  exact Prod.ext (hn 1 _ _ _ _ (inclusionPoint H false) a)
    (hn 1 _ _ _ _ (inclusionPoint H true) a)

open CategoryTheory CategoryTheory.Limits
open P202Specs.MayerVietoris

def coverMV : CoverPair.{0,0} :=
  CoverPair.ofSets ⟨TopCat.of (UnitTotal E),∅⟩ (piece E false) (piece E true)
    (pieceOpen H false) (pieceOpen H true) (pieceCover H)

abbrev ordinaryMV := theoryFunctor.{0,0} ℤ .ordinary

private theorem heqHomology {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    IsIso ((HZ n).map (TopCat.ofHom e.toFun)) := by
  exact (P202.PrismHomotopy.equivalence ℤ ℤ (TopCat.ofHom e.toFun)
    (TopCat.ofHom e.invFun) e.left_inv.some e.right_inv.some n).1

private theorem signedPair_bijective (A B : ModuleCat ℤ) :
    Function.Bijective (fun z : ↥(A ⊞ B) =>
      ((biprod.fst : A ⊞ B ⟶ A) z, -(biprod.snd : A ⊞ B ⟶ B) z)) := by
  let t := ModuleCat.biprodIsoProd A B
  let e : ↥(A ⊞ B) ≃ (A × B) := t.toLinearEquiv.toEquiv
  have h : (fun z : ↥(A ⊞ B) =>
      ((biprod.fst : A ⊞ B ⟶ A) z, -(biprod.snd : A ⊞ B ⟶ B) z)) =
      (fun p : A × B => (p.1,-p.2)) ∘ e := by
    funext z
    obtain ⟨p,rfl⟩ := e.symm.surjective z
    rw [Function.comp_apply,Equiv.apply_symm_apply]
    change ((t.inv ≫ biprod.fst) p,-(t.inv ≫ biprod.snd) p) = _
    rw [ModuleCat.biprodIsoProd_inv_comp_fst,ModuleCat.biprodIsoProd_inv_comp_snd]
    rfl
  rw [h]
  exact (show Function.Involutive (fun p : A × B => (p.1,-p.2)) by
    intro p; simp).bijective.comp e.bijective

def actualPair (E : Core) (x : HomZ 3 ↥(piece E false ∩ piece E true)) :=
  ((HZ 3).map (TopCat.ofHom (toPiece E false)) x,
   (HZ 3).map (TopCat.ofHom (toPiece E true)) x)

include H in
theorem actualPair_bijective : Function.Bijective (actualPair E) ↔ |h+j| = 1 := by
  have hm (i : Bool) := (ConcreteCategory.isIso_iff_bijective _).mp
    (heqHomology (pieceEquiv H i) 3)
  have hk := (ConcreteCategory.isIso_iff_bijective _).mp
    (heqHomology (overlapEquiv H).symm 3)
  rw [← inducedHomology_bijective H, ← Function.Bijective.of_comp_iff (actualPair E) hk,
    ← Function.Bijective.of_comp_iff' ((hm false).prodMap (hm true)) (actualPair E ∘ _)]
  have hf (i : Bool) : TopCat.ofHom (inclusionModel H i) =
      TopCat.ofHom (overlapEquiv H).symm.toFun ≫ TopCat.ofHom (toPiece E i) ≫
      TopCat.ofHom (pieceEquiv H i).toFun := rfl
  unfold inducedHomology
  rw [hf, hf, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  rfl

theorem mv_first_iff : IsIso (first ordinaryMV (coverMV H) 3) ↔ |h+j| = 1 := by
  rw [ConcreteCategory.isIso_iff_bijective, ← actualPair_bijective H]
  let A := HomZ 3 ↥(piece E false)
  let B := HomZ 3 ↥(piece E true)
  rw [← Function.Bijective.of_comp_iff' (signedPair_bijective A B)
    (first ordinaryMV (coverMV H) 3)]
  apply iff_of_eq
  apply congrArg Function.Bijective
  funext z
  let f := first ordinaryMV (coverMV H) 3
  change ((f ≫ biprod.fst) z,-(f ≫ biprod.snd) z) = _
  unfold f first
  rw [biprod.lift_fst,biprod.lift_snd]
  exact Prod.ext rfl (neg_neg ((actualPair E z).2))

theorem sphere_seven_low (n : ℕ) (hn : n+2 < 7) :
    IsZero (HomZ (n+2) (Geometry.StandardSphere 7)) := by
  obtain ⟨p,_,hc⟩ := HSphereConn.sphere 7 (by decide)
  obtain ⟨_,_,f,_,_,_,_,_,_,_,_,ha,_⟩ := C2_8.hurewicz.{0}
  have := hc.2.1 (by decide)
  have hf := (ha n (Geometry.StandardSphere 7) p (fun _ => PathConnectedSpace.joined _ _)
    (fun r hr => hc.2.2 r (by omega))).1
  have := hc.2.2 (n+1) hn p
  exact ModuleCat.isZero_iff_subsingleton.mpr hf.2.subsingleton

include H in
theorem necessary (e : ContinuousMap.HomotopyEquiv (UnitTotal E) (Geometry.StandardSphere 7)) :
    |h+j| = 1 := by
  have hz (n : ℕ) (hn : n+2 < 7) : IsZero (HomZ (n+2) (UnitTotal E)) := by
    have := heqHomology e (n+2)
    exact (asIso ((HZ (n+2)).map (TopCat.ofHom e.toFun))).isZero_iff.mpr
      (sphere_seven_low n hn)
  obtain ⟨δ,he,_⟩ := (P202.MayerVietoris.mayerVietoris.{0,0,0} ℤ .ordinary).1
  let s := he.1 (coverMV H) 3
  have : Mono (first ordinaryMV (coverMV H) 3) :=
    ((s.sc 2).exact_iff_mono ((hz 2 (by decide)).eq_zero_of_src _)).mp (s.exact 2)
  have : Epi (first ordinaryMV (coverMV H) 3) :=
    ((s.sc 3).exact_iff_epi ((hz 1 (by decide)).eq_zero_of_tgt _)).mp (s.exact 3)
  exact (mv_first_iff H).mp (isIso_of_mono_of_epi _)

section Collapse
open Topology
variable {X Y Z B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace B]

private theorem descendCompact [CompactSpace X] [T2Space Y] (p : C(X,Y))
    (hp : Function.Surjective p) (f : C(X,Z)) (hf : Function.FactorsThrough f p) :
    ∃ g : C(Y,Z), ∀ x, g (p x) = f x := by
  have hq : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous hp
  exact ⟨hq.lift f hf,fun x => congrArg (fun k : C(X,Z) => k x) (hq.lift_comp f hf)⟩

private theorem mergeCompact [CompactSpace X] [CompactSpace B] [T2Space Y]
    (p : C(X,Y)) (q : C(B,Y)) (cover : ∀ y, (∃ x, p x = y) ∨ (∃ b, q b = y))
    (f : C(X,Z)) (g : C(B,Z)) (hf : Function.FactorsThrough f p)
    (hg : Function.FactorsThrough g q) (he : ∀ x b, p x = q b → f x = g b) :
    ∃ k : C(Y,Z), (∀ x, k (p x) = f x) ∧ (∀ b, k (q b) = g b) := by
  let a : C(X ⊕ B,Y) := ⟨Sum.elim p q,continuous_sum_dom.mpr ⟨p.continuous,q.continuous⟩⟩
  let d : C(X ⊕ B,Z) := ⟨Sum.elim f g,continuous_sum_dom.mpr ⟨f.continuous,g.continuous⟩⟩
  have ha : Function.Surjective a := by
    intro y
    rcases cover y with ⟨x,rfl⟩|⟨b,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr b,rfl⟩
  have hd : Function.FactorsThrough d a := by
    rintro (x|b) (y|c) h
    · exact hf h
    · exact he _ _ h
    · exact (he _ _ h.symm).symm
    · exact hg h
  obtain ⟨k,hk⟩ := descendCompact a ha d hd
  exact ⟨k,fun x => hk (.inl x),fun b => hk (.inr b)⟩

abbrev Ball7 := ↥(P202.Cellular.Disk 7)
abbrev OnRim (x : Ball7) := x.val ∈ P202.Cellular.Sphere 7

private theorem ballCollapse :
    ∃ (s : Geometry.StandardSphere 7) (q : C(Ball7,Geometry.StandardSphere 7)),
      Function.Surjective q ∧ (∀ x, q x = s ↔ OnRim x) ∧
      ∀ x y, q x = q y → x = y ∨ q x = s := by
  obtain ⟨p,_,_⟩ := HSphereConn.sphere 7 (by decide)
  obtain ⟨⟨q,hq,hb,hi⟩,_⟩ := C2_6.degree 5 p
  obtain ⟨d,hd⟩ := HCubeSphere.disk 7
  refine ⟨p,q.val.comp ⟨d.symm,d.symm.continuous⟩,hq.surjective.comp d.symm.surjective,
    fun x => (hb _).trans ?_,fun x y h => (hi (d.symm x) (d.symm y) h).imp_left (fun e => d.symm.injective e)⟩
  simpa [OnRim] using (hd (d.symm x)).symm

private theorem cellEquivalence [CompactSpace X] [T2Space X] (A : Set X)
    [CompactSpace A] (c : C(Ball7,X)) (cover : ∀ x, x ∈ A ∨ ∃ z, c z = x)
    (rimC : ∀ z, c z ∈ A ↔ OnRim z)
    (inj : ∀ z w, c z = c w → z = w ∨ c z ∈ A)
    (K : C(↥A × I,X)) (x₀ : X) (k0 : ∀ a, K (a,0) = a.val)
    (k1 : ∀ a, K (a,1) = x₀) (km : ∀ a t, K (a,t) ∈ A) :
    Nonempty (ContinuousMap.HomotopyEquiv X (Geometry.StandardSphere 7)) := by
  obtain ⟨s,q,sur,rimQ,iq⟩ := ballCollapse
  let inc : C(↥A,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have cv (x : X) : (∃ a, inc a = x) ∨ ∃ z, c z = x :=
    (cover x).imp_left fun h => ⟨⟨x,h⟩,rfl⟩
  have fq : Function.FactorsThrough q c := by
    intro z w e
    rcases inj z w e with rfl|h
    · rfl
    · exact ((rimQ z).mpr ((rimC z).mp h)).trans
        ((rimQ w).mpr ((rimC w).mp (e ▸ h))).symm
  obtain ⟨p,pa,pq⟩ := mergeCompact inc c cv (ContinuousMap.const _ s) q
    (by intro a b h; rfl) fq (fun a z e => ((rimQ z).mpr ((rimC z).mp (by rw [← e]; exact a.property))).symm)
  have ps (x : X) : p x = s ↔ x ∈ A := by
    rcases cv x with ⟨a,rfl⟩|⟨z,rfl⟩
    · exact iff_of_true (pa a) a.property
    · rw [pq,rimQ,rimC]
  let face : C(↥(P202.Cellular.Sphere 7),↥A) :=
    ⟨fun z => ⟨c (P202.Cellular.boundaryInclusion 7 z),(rimC _).mpr z.property⟩,
      (c.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let b : C(↥(P202.Cellular.Sphere 7) × I,X) :=
    ⟨fun z => K (face z.1,z.2),by fun_prop⟩
  obtain ⟨F,F0,Fb⟩ := HomotopyExtension.diskHomotopyExtension 7 c b (fun z => k0 (face z))
  have side (z : Ball7) (h : c z ∈ A) (t : I) : F (z,t) = K (⟨c z,h⟩,t) :=
    Fb ⟨z.val,(rimC z).mp h⟩ t
  let iA : C(↥A × I,X × I) := ⟨Prod.map inc id,inc.continuous.prodMap continuous_id⟩
  let iD : C(Ball7 × I,X × I) := ⟨Prod.map c id,c.continuous.prodMap continuous_id⟩
  have cv' (x : X × I) : (∃ a, iA a = x) ∨ ∃ z, iD z = x := by
    rcases cv x.1 with ⟨a,ha⟩|⟨z,hz⟩
    · exact Or.inl ⟨(a,x.2),Prod.ext ha rfl⟩
    · exact Or.inr ⟨(z,x.2),Prod.ext hz rfl⟩
  have hK : Function.FactorsThrough K iA := by
    intro a b e
    exact congrArg K (Prod.ext (Subtype.ext (congrArg (@Prod.fst X I) e))
      (congrArg (@Prod.snd X I) e))
  have hF : Function.FactorsThrough F iD := by
    rintro ⟨z,t⟩ ⟨w,u⟩ e
    have eq : c z = c w := congrArg (@Prod.fst X I) e
    have et : t = u := congrArg (@Prod.snd X I) e
    subst u
    rcases inj z w eq with rfl|h
    · rfl
    rw [side z h,side w (eq ▸ h)]
    exact congrArg K (Prod.ext (Subtype.ext eq) rfl)
  have agree (a : ↥A × I) (z : Ball7 × I) (e : iA a = iD z) : K a = F z := by
    have eq : a.1.val = c z.1 := congrArg (@Prod.fst X I) e
    obtain ⟨w,u⟩ := z
    dsimp only at eq ⊢
    rw [side w (eq ▸ a.1.property)]
    exact congrArg K (Prod.ext (Subtype.ext eq) (congrArg (@Prod.snd X I) e))
  obtain ⟨G,Ga,Gd⟩ := mergeCompact iA iD cv' K F hK hF agree
  have G0 (x : X) : G (x,0) = x := by
    rcases cv x with ⟨a,rfl⟩|⟨z,rfl⟩
    · exact (Ga (a,0)).trans (k0 a)
    · exact (Gd (z,0)).trans (F0 z)
  have fiber (x y : X) (e : p x = p y) : x = y ∨ (x ∈ A ∧ y ∈ A) := by
    by_cases h : x ∈ A
    · exact Or.inr ⟨h,(ps y).mp (e.symm.trans ((ps x).mpr h))⟩
    have hy : y ∉ A := fun k => h ((ps x).mp (e.trans ((ps y).mpr k)))
    obtain ⟨z,rfl⟩ := (cover x).resolve_left h
    obtain ⟨w,rfl⟩ := (cover y).resolve_left hy
    rw [pq,pq] at e
    exact Or.inl (congrArg c ((iq z w e).resolve_right (fun hz =>
      h ((rimC z).mpr ((rimQ z).mp hz)))))
  have surp : Function.Surjective p := fun y => by
    obtain ⟨z,rfl⟩ := sur y
    exact ⟨c z,pq z⟩
  let endG : C(X,X) := ⟨fun x => G (x,1),by fun_prop⟩
  have fac : Function.FactorsThrough endG p := by
    intro x y e
    rcases fiber x y e with rfl|⟨hx,hy⟩
    · rfl
    · exact ((Ga (⟨x,hx⟩,1)).trans (k1 _)).trans ((Ga (⟨y,hy⟩,1)).trans (k1 _)).symm
  obtain ⟨g,hg⟩ := descendCompact p surp endG fac
  let proj : C(X × I,Geometry.StandardSphere 7 × I) :=
    ⟨Prod.map p id,p.continuous.prodMap continuous_id⟩
  have fac' : Function.FactorsThrough (p.comp G) proj := by
    rintro ⟨x,t⟩ ⟨y,u⟩ e
    have et : t = u := congrArg (@Prod.snd _ I) e
    subst u
    rcases fiber x y (congrArg Prod.fst e) with rfl|⟨hx,hy⟩
    · rfl
    have aux (a : ↥A) : p (G (a.val,t)) = s :=
      (ps _).mpr ((Ga (a,t)).symm ▸ km a t)
    exact (aux ⟨x,hx⟩).trans (aux ⟨y,hy⟩).symm
  obtain ⟨L,hL⟩ := descendCompact proj (surp.prodMap Function.surjective_id) (p.comp G) fac'
  refine ⟨⟨p,g,ContinuousMap.Homotopic.symm ⟨?_⟩,ContinuousMap.Homotopic.symm ⟨?_⟩⟩⟩
  · exact { toFun := fun x => G x.swap
            continuous_toFun := G.continuous.comp continuous_swap
            map_zero_left := G0
            map_one_left := fun x => (hg x).symm }
  · refine { toFun := fun x => L x.swap
             continuous_toFun := L.continuous.comp continuous_swap
             map_zero_left := ?_
             map_one_left := ?_ }
    · intro y
      obtain ⟨x,rfl⟩ := surp y
      exact (hL (x,0)).trans (congrArg p (G0 x))
    · intro y
      obtain ⟨x,rfl⟩ := surp y
      exact (hL (x,1)).trans (congrArg p (hg x).symm)
end Collapse

def hemi (i : Bool) : C(Disk × S3,UnitTotal E) where
  toFun q := (unitChart H i).symm ((diskChart i q.1).val,q.2)
  continuous_toFun := by
    apply (unitChart H i).continuousOn_symm.comp_continuous
    · exact (continuous_subtype_val.comp ((diskChart i).continuous.comp continuous_fst)).prodMk continuous_snd
    · intro q
      change (diskChart i q.1).val ∈ E.baseSet i
      rw [H.1]
      exact half_subset i (diskChart i q.1).property

theorem hemi_read (i : Bool) (q : Disk × S3) :
    unitChart H i (hemi H i q) = ((diskChart i q.1).val,q.2) := by
  apply (unitChart H i).right_inv
  change (diskChart i q.1).val ∈ E.baseSet i
  rw [H.1]
  exact half_subset i (diskChart i q.1).property

theorem hemi_inj (i : Bool) : Function.Injective (hemi H i) := by
  intro x y e
  have k := congrArg (unitChart H i) e
  rw [hemi_read,hemi_read] at k
  exact Prod.ext ((diskChart i).injective (Subtype.ext (congrArg Prod.fst k)))
    (congrArg (@Prod.snd S4 S3) k)

theorem hemi_base (i : Bool) (q : Disk × S3) :
    (hemi H i q).val.1 = (diskChart i q.1).val :=
  congrArg (@Prod.fst S4 S3) (hemi_read H i q)

theorem hemi_range (i : Bool) (p : UnitTotal E) :
    p ∈ range (hemi H i) ↔ p.val.1 ∈ half i := by
  constructor
  · rintro ⟨q,rfl⟩
    rw [hemi_base]
    exact (diskChart i q.1).property
  intro hp
  have hs : p ∈ (unitChart H i).source := by
    change p.val.1 ∈ E.baseSet i
    rw [H.1]
    exact half_subset i hp
  refine ⟨((diskChart i).symm ⟨p.val.1,hp⟩,(unitChart H i p).2),?_⟩
  change (unitChart H i).symm ((diskChart i ((diskChart i).symm ⟨p.val.1,hp⟩)).val,_) = _
  rw [Homeomorph.apply_symm_apply]
  exact (unitChart H i).left_inv hs

theorem crosses (x : Disk) (v : S3) :
    hemi H false (x,v) ∈ range (hemi H true) ↔ ‖x.val‖ = 1 := by
  rw [hemi_range,hemi_base]
  constructor
  · intro ht
    have hn := (diskChart false x).property
    have eq := (diskChart false x).val.property
    have hz : (diskChart false x).val.val.2 = 0 :=
      le_antisymm ht hn
    rw [hz] at eq
    change ‖x.val‖ ^ 2 + (0:ℝ)^2 = 1 at eq
    nlinarith [norm_nonneg x.val]
  · intro hx
    let u : S3 := ⟨x.val,mem_sphere_zero_iff_norm.mpr hx⟩
    change (diskChart false (edge u)).val ∈ half true
    rw [diskChart_edge]
    exact (le_refl (0:ℝ))

def sectionDisk : C(Disk,UnitTotal E) :=
  ⟨fun x => hemi H false (x,1),by fun_prop⟩

theorem seam (u : S3) :
    sectionDisk H (edge u) = hemi H true (edge u,u^(h+j)) := by
  have hm : (rim u,u^(h+j)) ∈ (unitChart H true).target := by
    change rim u ∈ E.baseSet true
    rw [H.1]
    exact Or.inl (ne_zero_of_mem_unit_sphere u)
  have hq : equatorialPoint H u 1 ∈ (unitChart H true).source := by
    change (equatorialPoint H u 1).val.1 ∈ E.baseSet true
    have hb : (equatorialPoint H u 1).val.1 = rim u :=
      congrArg (@Prod.fst S4 S3) (equatorialCoordinates H u 1).1
    rw [hb]
    exact hm
  change (unitChart H false).symm ((diskChart false (edge u)).val,1) =
    (unitChart H true).symm ((diskChart true (edge u)).val,u^(h+j))
  rw [diskChart_edge,diskChart_edge]
  apply (unitChart H true).injOn hq ((unitChart H true).map_target hm)
  rw [(unitChart H true).right_inv hm]
  simpa [zpow_add] using (equatorialCoordinates H u 1).2

def coreSet : Set (UnitTotal E) := range (sectionDisk H) ∪ range (hemi H true)

theorem inCore (z : Disk × S3) :
    hemi H false z ∈ coreSet H ↔ ‖z.1.val‖ = 1 ∨ z.2 = 1 := by
  rcases z with ⟨x,v⟩
  change hemi H false (x,v) ∈ range (sectionDisk H) ∪ range (hemi H true) ↔
    ‖x.val‖ = 1 ∨ v = 1
  rw [mem_union,crosses,or_comm]
  refine or_congr_right ⟨?_,?_⟩
  · rintro ⟨y,hy⟩
    have eq : (y,(1:S3)) = (x,v) := hemi_inj H false hy
    exact (congrArg Prod.snd eq).symm
  · rintro rfl
    exact ⟨x,rfl⟩

private theorem splitBoundary (a : UnitCube 4) (b : UnitCube 3) :
    Fin.append a b ∈ CubeBoundary 7 ↔ a ∈ CubeBoundary 4 ∨ b ∈ CubeBoundary 3 := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := 4) (n := 3)).surjective i
    cases i with
    | inl i => exact Or.inl ⟨i,by simpa [finSumFinEquiv] using hi⟩
    | inr i => exact Or.inr ⟨i,by simpa [finSumFinEquiv] using hi⟩
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨Fin.castAdd 3 i,by simpa using hi⟩
    · exact ⟨Fin.natAdd 4 i,by simpa using hi⟩

private theorem cubeQuaternion :
    ∃ e : UnitCube 4 ≃ₜ Disk, ∀ x, ‖(e x).val‖ = 1 ↔ x ∈ CubeBoundary 4 := by
  let l : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((stdOrthonormalBasis ℝ ℍ).reindex (finCongr Quaternion.finrank_eq_four)).repr
  let e : ↥(P202.Cellular.Disk 4) ≃ₜ Disk := {
    toFun := fun x => ⟨l.symm x.val, mem_closedBall_zero_iff.mpr
      ((l.symm.norm_map _).trans_le (mem_closedBall_zero_iff.mp x.property))⟩
    invFun := fun x => ⟨l x.val, mem_closedBall_zero_iff.mpr
      ((l.norm_map _).trans_le (mem_closedBall_zero_iff.mp x.property))⟩
    left_inv := fun x => Subtype.ext (l.apply_symm_apply _)
    right_inv := fun x => Subtype.ext (l.symm_apply_apply _)
    continuous_toFun := (l.symm.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (l.continuous.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨d,hd⟩ := HCubeSphere.disk 4
  refine ⟨d.trans e,fun x => ?_⟩
  change ‖l.symm (d x).val‖ = 1 ↔ _
  rw [l.symm.norm_map,← hd]
  exact mem_sphere_zero_iff_norm.symm

/-- A single seven-cell fills the complement of the southern piece and northern section. -/
private theorem attachingBall :
    ∃ c : C(Ball7,UnitTotal E), (∀ x, x ∈ coreSet H ∨ ∃ z, c z = x) ∧
      (∀ z, c z ∈ coreSet H ↔ OnRim z) ∧
      ∀ z w, c z = c w → z = w ∨ c z ∈ coreSet H := by
  obtain ⟨d,hd⟩ := HCubeSphere.disk 7
  obtain ⟨e,he⟩ := cubeQuaternion
  obtain ⟨⟨q,hq,hb,hi⟩,_⟩ := C2_6.degree 1 (standardThree 1)
  let g : C(UnitCube 3,S3) := ⟨fun x => standardThree.symm (q x),
    standardThree.symm.continuous.comp q.val.continuous⟩
  have gb (z) : g z = 1 ↔ z ∈ CubeBoundary 3 := by
    change standardThree.symm (q z) = 1 ↔ _
    rw [Homeomorph.symm_apply_eq]
    exact hb z
  let L : UnitCube 4 × UnitCube 3 ≃ₜ Ball7 := (Fin.appendHomeomorph 4 3).trans d
  let c : C(Ball7,UnitTotal E) :=
    ⟨fun z => hemi H false (e (L.symm z).1,g (L.symm z).2),by fun_prop⟩
  refine ⟨c,?_,?_,?_⟩
  · intro x
    by_cases h : x.val.1 ∈ half true
    · exact Or.inl (Or.inr ((hemi_range H true x).mpr h))
    have hx : x.val.1 ∈ half false := le_of_not_ge (show ¬ x.val.1.val.2 ≤ 0 from h)
    obtain ⟨⟨y,v⟩,rfl⟩ := (hemi_range H false x).mpr hx
    obtain ⟨b,hv⟩ := hq.surjective (standardThree v)
    refine Or.inr ⟨L (e.symm y,b),?_⟩
    change hemi H false (e (L.symm (L _)).1,g (L.symm (L _)).2) = _
    rw [L.symm_apply_apply]
    dsimp only
    rw [e.apply_symm_apply,show g b = v by
      change standardThree.symm (q.val b) = v
      rw [hv,standardThree.symm_apply_apply]]
  · intro z
    obtain ⟨⟨a,b⟩,rfl⟩ := L.surjective z
    change hemi H false (e (L.symm (L _)).1,g (L.symm (L _)).2) ∈ coreSet H ↔
      (d (Fin.append a b)).val ∈ P202.Cellular.Sphere 7
    rw [L.symm_apply_apply,inCore,hd,splitBoundary]
    exact or_congr (he a) (gb b)
  · intro z w eq
    have eq' := hemi_inj H false eq
    have h1 : (L.symm z).1 = (L.symm w).1 := e.injective (congrArg (@Prod.fst Disk S3) eq')
    have h2 : q.val (L.symm z).2 = q.val (L.symm w).2 :=
      standardThree.symm.injective (congrArg (@Prod.snd Disk S3) eq')
    rcases hi _ _ h2 with hv|hv
    · exact Or.inl (L.symm.injective (Prod.ext h1 hv))
    · exact Or.inr ((inCore H (e (L.symm z).1,g (L.symm z).2)).mpr
        (Or.inr ((gb _).mpr ((hb _).mp hv))))

private def lerpDisk (x y : Disk) (t : I) : Disk :=
  ⟨(1-t.val) • x.val + t.val • y.val,
    convex_closedBall (0:ℍ) 1 x.property y.property (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel _ _)⟩

@[simp] private theorem lerpDisk_zero (x y : Disk) : lerpDisk x y 0 = x := by
  apply Subtype.ext
  simp [lerpDisk]

@[simp] private theorem lerpDisk_one (x y : Disk) : lerpDisk x y 1 = y := by
  apply Subtype.ext
  simp [lerpDisk]

@[simp] private theorem lerpDisk_same (x : Disk) (t : I) : lerpDisk x x t = x := by
  apply Subtype.ext
  simp [lerpDisk,← add_smul]

private def early (t : I) : I :=
  ⟨min (2*t.val) 1,le_min (mul_nonneg (by norm_num) t.property.1) zero_le_one,min_le_right _ _⟩

private def late (t : I) : I :=
  ⟨max (2*t.val-1) 0,le_max_right _ _,max_le (by linarith [t.property.2]) zero_le_one⟩

private theorem earlyEnd (t : I) (e : 2*t.val = 1) : early t = 1 := by
  apply Subtype.ext
  simp [early,e]

private theorem lateStart (t : I) (e : 2*t.val ≤ 1) : late t = 0 := by
  apply Subtype.ext
  simp [late,max_eq_right (sub_nonpos.mpr e)]

private def northTrack : C(Disk × I,UnitTotal E) :=
  ⟨fun z => sectionDisk H (lerpDisk z.1 (edge 1) (late z.2)), by
    unfold lerpDisk late; fun_prop⟩

private def endEdge (r : ℤ) (v : S3) := edge (v ^ r)

private lemma powerTwice {r : ℤ} (hr : |r| = 1) (u : S3) : (u ^ r) ^ r = u := by
  rw [abs_eq_max_neg] at hr
  rcases (show r = 1 ∨ r = -1 by omega) with e|e <;> simp [e]

private theorem edgeSeam (hr : |h+j| = 1) (v : S3) :
    hemi H true (endEdge (h+j) v,v) = sectionDisk H (endEdge (h+j) v) := by
  unfold endEdge
  rw [seam,powerTwice hr]

private def southTrack (hr : |h+j| = 1) : C((Disk × S3) × I,UnitTotal E) where
  toFun z := if 2*z.2.val ≤ 1 then
      hemi H true (lerpDisk z.1.1 (endEdge (h+j) z.1.2) (early z.2),z.1.2)
    else northTrack H (endEdge (h+j) z.1.2,z.2)
  continuous_toFun := by
    have hcont : Continuous (endEdge (h+j)) := by
      have he : Continuous edge := continuous_subtype_val.subtype_mk _
      unfold endEdge
      fun_prop
    apply Continuous.if_le
    · have lt : Continuous (fun p : (Disk × Disk) × I => lerpDisk p.1.1 p.1.2 p.2) := by
        unfold lerpDisk; fun_prop
      have et : Continuous early := by unfold early; fun_prop
      exact (hemi H true).continuous.comp
        ((lt.comp ((continuous_fst.fst.prodMk (hcont.comp continuous_fst.snd)).prodMk
          (et.comp continuous_snd))).prodMk continuous_fst.snd)
    · fun_prop
    · fun_prop
    · fun_prop
    intro z e
    rw [earlyEnd _ e,lerpDisk_one,edgeSeam H hr]
    change _ = sectionDisk H (lerpDisk _ _ (late z.2))
    rw [lateStart _ e.le,lerpDisk_zero]

private theorem tracksAgree (hr : |h+j| = 1) (x : Disk) (y : Disk × S3)
    (e : sectionDisk H x = hemi H true y) (t : I) :
    northTrack H (x,t) = southTrack H hr (y,t) := by
  have hx := (crosses H x 1).mp ⟨y,e.symm⟩
  let u : S3 := ⟨x.val,mem_sphere_zero_iff_norm.mpr hx⟩
  have ey : y = (edge u,u^(h+j)) := hemi_inj H true (e.symm.trans (seam H u))
  subst y
  have he : endEdge (h+j) (u^(h+j)) = x := by
    unfold endEdge
    rw [powerTwice hr]
    rfl
  change northTrack H (x,t) = if 2*t.val ≤ 1 then
    hemi H true (lerpDisk x (endEdge (h+j) (u^(h+j))) (early t),u^(h+j))
    else northTrack H (endEdge (h+j) (u^(h+j)),t)
  rw [he,lerpDisk_same]
  split
  · rename_i ht
    change sectionDisk H (lerpDisk x (edge 1) (late t)) = _
    rw [lateStart t ht,lerpDisk_zero]
    exact seam H u
  · rfl

include H in
/-- The section and the southern piece contract together. The fibre coordinate
on the seam determines the unique boundary point to which the southern disk
first contracts. The second half then contracts the entire section. -/
theorem sufficient (hr : |h+j| = 1) :
    Nonempty (ContinuousMap.HomotopyEquiv (UnitTotal E) (Geometry.StandardSphere 7)) := by
  have hc := closedSphereBundle H
  have : CompactSpace (UnitTotal E) := hc.1
  have : T2Space (UnitTotal E) := hc.2.1
  have : CompactSpace ↥(coreSet H) := isCompact_iff_compactSpace.mp
    ((isCompact_range (sectionDisk H).continuous).union (isCompact_range (hemi H true).continuous))
  let N : C(Disk,↥(coreSet H)) := ⟨fun x => ⟨sectionDisk H x,Or.inl (mem_range_self _)⟩,
    (sectionDisk H).continuous.subtype_mk _⟩
  let S : C(Disk × S3,↥(coreSet H)) := ⟨fun y => ⟨hemi H true y,Or.inr (mem_range_self _)⟩,
    (hemi H true).continuous.subtype_mk _⟩
  have cv (a : ↥(coreSet H)) : (∃ x, N x = a) ∨ ∃ y, S y = a := by
    rcases a.property with ⟨x,hx⟩|⟨y,hy⟩
    · exact Or.inl ⟨x,Subtype.ext hx⟩
    · exact Or.inr ⟨y,Subtype.ext hy⟩
  have nfac : Function.FactorsThrough (northTrack H).curry N := by
    intro a b e
    have eq : (a,(1:S3)) = (b,1) := hemi_inj H false (congrArg Subtype.val e)
    exact congrArg (northTrack H).curry (congrArg Prod.fst eq)
  have sfac : Function.FactorsThrough (southTrack H hr).curry S := by
    intro a b e
    exact congrArg (southTrack H hr).curry (hemi_inj H true (congrArg Subtype.val e))
  obtain ⟨k,kn,ks⟩ := mergeCompact N S cv (northTrack H).curry (southTrack H hr).curry
    nfac sfac (fun x y e => ContinuousMap.ext (tracksAgree H hr x y (congrArg Subtype.val e)))
  obtain ⟨c,cover,rimC,inj⟩ := attachingBall H
  apply cellEquivalence (coreSet H) c cover rimC inj k.uncurry (sectionDisk H (edge 1))
  · intro a
    change k a 0 = _
    have h0 : early 0 = 0 := by apply Subtype.ext; norm_num [early]
    rcases cv a with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [kn,ContinuousMap.curry_apply]
      change sectionDisk H (lerpDisk x _ (late 0)) = sectionDisk H x
      rw [lateStart _ (by norm_num),lerpDisk_zero]
    · rw [ks,ContinuousMap.curry_apply]
      simp [southTrack,h0,S]
  · intro a
    change k a 1 = _
    have h1 : late 1 = 1 := by apply Subtype.ext; norm_num [late]
    rcases cv a with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [kn,ContinuousMap.curry_apply]
      simp [northTrack,h1]
    · rw [ks,ContinuousMap.curry_apply]
      norm_num [southTrack,northTrack,h1]
  · intro a t
    change k a t ∈ _
    rcases cv a with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [kn,ContinuousMap.curry_apply]
      exact Or.inl ⟨lerpDisk x (edge 1) (late t),rfl⟩
    · rw [ks,ContinuousMap.curry_apply]
      by_cases ht : 2*t.val ≤ 1
      · simp only [southTrack,ContinuousMap.coe_mk,ite_eq_left ht]
        exact Or.inr (mem_range_self _)
      · simp only [southTrack,ContinuousMap.coe_mk,ite_eq_right ht]
        exact Or.inl ⟨lerpDisk (endEdge (h+j) y.2) (edge 1) (late t),rfl⟩

/-- TOP-08, Proposition 5.8. -/
theorem bundleHomotopySphere : bundleHomotopySphereSpec := by
  intro h j
  refine ⟨⟨bundle h j,presentsBundle h j⟩,fun E H => ⟨closedSphereBundle H,?_,sufficient H⟩⟩
  rintro ⟨e⟩
  exact necessary H e

end IndexGeometry.TOP08.QuaternionClutch
