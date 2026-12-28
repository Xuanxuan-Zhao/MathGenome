import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameDetection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameSplitLoop
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameSplitHigher
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointTopology.Bundles.FrameObstruction.SplitGeometry
open P202.Cellular P202Specs.CupProduct EulerCell FrameNatural
open Detection Loop.Ortho
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {X : Type u} [TopologicalSpace X] (W : VBundle ℝ X) (m : W.Metric) (j : ℕ)
abbrev U := W.sum (VBundle.trivial ℝ X j)
def splitMetric : (U W j).Metric where
  inner x v w := m.inner x v.1 w.1 + dot v.2 w.2
  symm x v w := by
    have h := m.symm x v.1 w.1
    simp only [star_trivial] at h ⊢
    rw [h]
    simp [dot,mul_comm]
  add x a b c := by
    change m.inner x a.1 (b.1+c.1) + dot a.2 (b.2+c.2) = _
    have plus (u v w : Fin j → ℝ) : dot u (v+w) = dot u v + dot u w := by
      simp [dot,mul_add,Finset.sum_add_distrib]
    rw [m.add,plus a.2 b.2 c.2,add_add_add_comm]
  smul x a r b := by
    change m.inner x a.1 (r • b.1) + dot a.2 (r • b.2) = _
    simp only [m.smul,dot,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  pos x a ha := by
    rw [RCLike.re_to_real]
    by_cases h : a.1=0
    · have e : ∃ i : Fin j, a.2 i ≠ 0 := by
        by_contra! hz
        exact ha (Prod.ext h (funext hz))
      obtain ⟨i,hi⟩ := e
      have z : m.inner x a.1 a.1 = 0 := by simpa [h] using m.smul x a.1 0 a.1
      rw [z,zero_add]
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg (a.2 i))
        ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
    · exact add_pos_of_pos_of_nonneg (m.pos x _ h)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  continuous := by
    let T := Bundle.Trivial.homeomorphProd X (Fin j → ℝ)
    let h := unpair (U:=U W j) (W:=U W j)
    let g := unpair (U:=W) (W:=VBundle.trivial ℝ X j)
    have c := m.continuous.comp (pair (U:=W) (W:=W) (q:=((U W j).sum (U W j)).proj)
      (a:=fun z => z.2.1.1) (b:=fun z => z.2.2.1) (g.1.comp h.1) (g.1.comp h.2))
    exact c.add (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp (T.continuous.comp (g.2.comp h.1)).snd).mul
      ((continuous_apply i).comp (T.continuous.comp (g.2.comp h.2)).snd)))

def last (x : X) (a : W.E x) (ha : m.inner x a a = 1) : D (U W j) (splitMetric W m j) j x := by
  let b (i : Fin j) : (U W j).E x := (0,Pi.single i 1)
  refine ⟨Fin.snoc b ((a,(0 : Fin j → ℝ)) : (U W j).E x),?_⟩
  intro i k
  have hz (w : W.E x) : m.inner x w 0 = 0 := by simpa using m.smul x w 0 w
  have zl (w : W.E x) : m.inner x 0 w = 0 := by rw [←m.symm,hz,star_zero]
  cases i using Fin.lastCases <;> cases k using Fin.lastCases <;>
    simp [splitMetric,b,ha,hz,zl,dot,Pi.single_apply,eq_comm]

lemma last_cont {Z : Type u} [TopologicalSpace Z] (f : Z → X) (cf : Continuous f)
    (a : ∀ z, W.E (f z)) (ha : ∀ z, m.inner _ (a z) (a z) = 1)
    (ca : Continuous fun z => (⟨f z,a z⟩ : W.Total)) :
    Continuous fun z => inc (U W j) (splitMetric W m j) j (f z) (last W m j _ (a z) (ha z)) := by
  let T := Bundle.Trivial.homeomorphProd X (Fin j → ℝ)
  apply cf.prodMk
  refine continuous_pi fun i => ?_
  change Continuous fun z => (⟨f z, (last W m j _ (a z) (ha z)).val i⟩ : (U W j).Total)
  cases i using Fin.lastCases with
  | last =>
    simp only [last,Fin.snoc_last]
    exact pair (U:=W) (W:=VBundle.trivial ℝ X j) (a:=a) (b:=fun _ => 0) ca
      (T.symm.continuous.comp (cf.prodMk (continuous_const (y:=(0 : Fin j → ℝ)))))
  | cast i =>
    simp only [last,Fin.snoc_castSucc]
    have z : Continuous fun z => (⟨f z,(0 : W.E (f z))⟩ : W.Total) := by
      apply into_coords (V:=W) cf
      intro e he
      simp only [map_zero]
      exact continuous_const
    exact pair (U:=W) (W:=VBundle.trivial ℝ X j) (q:=f)
      (a:=fun _ => 0) (b:=fun _ => Pi.single i 1) z
      (T.symm.continuous.comp (cf.prodMk (continuous_const (y:=(Pi.single i 1 : Fin j → ℝ)))))

def fixedSection [CWStructure X] {d : ℕ} (hr : W.rank = d+1) (a : Partial W) (ha : UnitOn W m a) :
    Loop.Section (inc (U W j) (splitMetric W m j) j) d := by
  let y : skeletonLT X (d+1) → skeletonLT X W.rank := fun z => ⟨z.val, by rw [hr]; exact z.property⟩
  have cy : Continuous y := continuous_subtype_val.subtype_mk _
  exact ⟨fun z => last W m j _ (a (y z)) (ha.2 (y z)),
    last_cont W m j _ continuous_subtype_val (fun z => a (y z)) (fun z => ha.2 (y z)) (ha.1.comp cy)⟩

section Trivialize
variable {n : ℕ} {f : C(Disk n,X)} (e : EulerCell.Coordinates W f)
def flatten (r : ℕ) : DiskSpec.E r ≃L[ℝ] R r := EuclideanSpace.equiv (Fin r) ℝ
def columns (z : Disk n) := (flatten W.rank).symm.trans (e.frame z)

lemma write_cols {Z : Type} [TopologicalSpace Z] (q : Z → Disk n) (cq : Continuous q)
    (a : Z → R W.rank) (ca : Continuous a) :
    Continuous fun z => (⟨f (q z),columns W e (q z) (a z)⟩ : W.Total) :=
  e.forward.comp (cq.prodMk ((flatten W.rank).symm.continuous.comp ca))

lemma inner_cont {Z : Type} [TopologicalSpace Z] {p : Z → X}
    {a b : ∀ z, W.E (p z)}
    (ca : Continuous fun z => (⟨p z,a z⟩ : W.Total))
    (cb : Continuous fun z => (⟨p z,b z⟩ : W.Total)) :
    Continuous fun z => m.inner _ (a z) (b z) := by
  have h : Continuous fun z => (⟨p z,(a z,b z)⟩ : (W.sum W).Total) :=
    continuous_induced_rng.mpr (ca.prodMk cb)
  exact m.continuous.comp h

def innerForm : Form (Disk n) W.rank where
  b z a := {
    toFun w := m.inner (f z) (columns W e z a) (columns W e z w)
    map_add' _ _ := by rw [map_add,m.add]
    map_smul' _ _ := by rw [map_smul,m.smul];rfl }
  sym z a b := by simpa using m.symm (f z) (columns W e z a) (columns W e z b)
  pos z a h := m.pos _ _ ((map_ne_zero_iff _ (columns W e z).injective).mpr h)
  cont q a b cq ca cb := inner_cont W m (p:=fun z => f (q z))
    (a:=fun z => columns W e (q z) (a z)) (b:=fun z => columns W e (q z) (b z))
    (write_cols W e q cq a ca) (write_cols W e q cq b cb)

abbrev A := basis (innerForm W m e)
def orthoMap (z : Disk n) : W.E (f z) ≃L[ℝ] R W.rank :=
  (columns W e z).symm.trans (LinearEquiv.ofBijective _ ((A W m e).bij z)).toContinuousLinearEquiv

lemma isometry (z : Disk n) (a b : W.E (f z)) :
    m.inner _ a b = dot (orthoMap W m e z a) (orthoMap W m e z b) := by
  have h := (A W m e).isometry z ((columns W e z).symm a) ((columns W e z).symm b)
  change m.inner _ (columns W e z ((columns W e z).symm a))
    (columns W e z ((columns W e z).symm b)) = _ at h
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

lemma ortho_write {Z : Type} [TopologicalSpace Z] (q : Z → Disk n) (cq : Continuous q)
    (a : Z → R W.rank) (ca : Continuous a) :
    Continuous fun z => (⟨f (q z),(orthoMap W m e (q z)).symm (a z)⟩ : W.Total) := by
  change Continuous fun z => (⟨f (q z), columns W e (q z)
    (((A W m e).e (q z)).symm (a z))⟩ : W.Total)
  apply write_cols W e q cq
  simp only [Basis.inverse,Basis.expand]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ca).smul
    (((A W m e).cont i).comp cq)

lemma ortho_read {Z : Type} [TopologicalSpace Z] (q : Z → Disk n) (cq : Continuous q)
    (a : ∀ z, W.E (f (q z))) (ca : Continuous fun z => (⟨f (q z), a z⟩ : W.Total)) :
    Continuous fun z => orthoMap W m e (q z) (a z) := by
  apply continuous_pi
  intro i
  have h := inner_cont W m (p:=fun z => f (q z))
    (a:=fun z => columns W e (q z) ((A W m e).v i (q z))) (b:=a)
    (write_cols W e q cq _ (((A W m e).cont i).comp cq)) ca
  refine h.congr fun z => ?_
  change _ = m.inner _ _ (columns W e (q z) ((columns W e (q z)).symm (a z)))
  rw [ContinuousLinearEquiv.apply_symm_apply]


def orthoDisk : EulerCell.Coordinates W f where
  frame z := (flatten W.rank).trans (orthoMap W m e z).symm
  forward := ortho_write W m e _ continuous_fst _ ((flatten W.rank).continuous.comp continuous_snd)
  backward a h := (flatten W.rank).symm.continuous.comp (ortho_read W m e id continuous_id a h)

abbrev D' (x : X) := D (U W j) (splitMetric W m j) j x
abbrev I' := inc (U W j) (splitMetric W m j) j
def shiftW (z y : Disk n) : W.E (f z) ≃L[ℝ] W.E (f y) :=
  (orthoMap W m e z).trans (orthoMap W m e y).symm

def shiftD (z y : Disk n) : D' W m j (f z) ≃ₜ D' W m j (f y) := by
  let A : (U W j).E (f z) ≃ₜ (U W j).E (f y) :=
    (shiftW W m e z y).toHomeomorph.prodCongr (Homeomorph.refl (Fin j → ℝ))
  refine (Homeomorph.piCongrRight (fun _ : Fin (j+1) => A)).subtype ?_
  intro a
  apply forall_congr'
  intro i
  apply forall_congr'
  intro k
  change (m.inner (f z) (a i).1 (a k).1 + _ = _) ↔
    (m.inner (f y) (shiftW W m e z y (a i).1) (shiftW W m e z y (a k).1) +
       dot (a i).2 (a k).2 = _)
  simp only [isometry W m e,shiftW,ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply]

lemma coord_inc {Z : Type} [TopologicalSpace Z] {p : Z → X} (a : ∀ z, D' W m j (p z))
    (h : Continuous fun z => I' W m j _ (a z)) (i : Fin (j+1)) :
    Continuous (fun z => (⟨p z,((a z).val i).1⟩ : W.Total)) ∧
    Continuous (fun z => ((a z).val i).2 : Z → Fin j → ℝ) := by
  let T := Bundle.Trivial.homeomorphProd X (Fin j → ℝ)
  have k := (continuous_apply i).comp h.snd
  let r := unpair (U:=W) (W:=VBundle.trivial ℝ X j)
  exact ⟨r.1.comp k,(T.continuous.comp (r.2.comp k)).snd⟩

def frameChart : Loop.Chart (I' W m j) f where
  e z := shiftD W m j e z (Loop.center n)
  normalized a := by
    apply Subtype.ext
    funext i
    refine Prod.ext ?_ rfl
    exact (orthoMap W m e _).symm_apply_apply _
  forward z v h := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have h' := coord_inc W m j (p:=fun t => f (z t)) v h i
    exact (((orthoMap W m e (Loop.center n)).symm.continuous.comp
      (ortho_read W m e z z.continuous (fun t => ((v t).val i).1) h'.1)).prodMk h'.2)
  backward z v := by
    have cp := f.continuous.comp z.continuous
    apply cp.prodMk
    refine continuous_pi fun i => ?_
    let T := Bundle.Trivial.homeomorphProd X (Fin j → ℝ)
    have cv := (continuous_apply i).comp (continuous_subtype_val.comp v.continuous)
    have a := ortho_write W m e z z.continuous _
      ((orthoMap W m e (Loop.center n)).continuous.comp cv.fst)
    exact continuous_induced_rng.mpr (a.prodMk (T.symm.continuous.comp (cp.prodMk cv.snd)))
end Trivialize

theorem sections [CWStructure X] (d : ℕ) (hr : W.rank = d+1) (hd : 1 ≤ d) :
    ∃ g : W.Metric, ∃ a : Partial W, ∃ ha : UnitOn W g a,
      ∃ s : Loop.Section (I' W g j) d, s = fixedSection W g j hr a ha ∧
        ∀ i (f : C(Disk i,X)), Nonempty (Loop.Chart (I' W g j) f) := by
  obtain ⟨⟨g⟩,_,h⟩ := EulerOb.skeleton W (by omega)
  obtain ⟨a,ha⟩ := h g
  refine ⟨g,a,ha,_,rfl,?_⟩
  intro i f
  obtain ⟨e,_⟩ := EulerCell.coords_exist W f
  exact ⟨frameChart W g j e⟩

open EulerOb
section Boundary
variable {n : ℕ} {f : C(Disk n,X)} (e : EulerCell.Coordinates W f)

lemma last_cont_fiber (x : X) : Continuous fun a : Loop.UnitFiber W m x =>
    last W m j x a.val a.property := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact continuous_subtype_val.prodMk continuous_const
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact continuous_const

def sphereFrame (x : X) (c : BOrientationSpec.Frame W x) : C(S W.rank,D' W m j x) :=
  ⟨_,(last_cont_fiber W m j x).comp (radialFrame W m c).symm.continuous⟩

lemma consistent (z y : Disk n) (a : W.E (f z)) (ha : m.inner _ a a = 1) :
    shiftD W m j e z y (last W m j _ a ha) =
      sphereFrame W m j _ ((orthoDisk W m e).frame y)
        (radialFrame W m ((orthoDisk W m e).frame z) ⟨a,ha⟩) := by
  let w := shiftW W m e z y a
  have hw : m.inner _ w w = 1 := by
    rw [isometry W m e]
    simp only [w,shiftW,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact (isometry W m e z a a).symm.trans ha
  have he : ((orthoDisk W m e).frame y).symm w = ((orthoDisk W m e).frame z).symm a := by
    change (flatten W.rank).symm (orthoMap W m e y ((orthoMap W m e y).symm _)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have h : (radialFrame W m ((orthoDisk W m e).frame y)).symm
      (radialFrame W m ((orthoDisk W m e).frame z) ⟨a,ha⟩) = ⟨w,hw⟩ := by
    apply (radialFrame W m ((orthoDisk W m e).frame y)).injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (congrArg (fun t => ‖t‖⁻¹ • t) he.symm)
  change _ = (fun u : Loop.UnitFiber W m (f y) => last W m j _ u.val u.property)
    ((radialFrame W m ((orthoDisk W m e).frame y)).symm _)
  rw [h]
  apply Subtype.ext
  funext i
  change (shiftW W m e z y ((last W m j _ a ha).val i).1,((last W m j _ a ha).val i).2) =
    (last W m j _ w hw).val i
  cases i using Fin.lastCases <;> simp [last,w]

open DiskDegree
variable [CWStructure X]

lemma boundary_eq {a : Partial W} (ha : UnitOn W m a) {b : ∀ x, W.E x}
    (hb : Extends W a b) (c : Cell X W.rank)
    (E : EulerCell.Coordinates W (chi W c)) (s : SectionMap W.rank)
    (hs : ∀ x, s.map x = ((orthoDisk W m E).frame x).symm (b (chi W c x)))
    (z : S W.rank) :
    (frameChart W m j E).e (boundaryInclusion _ z)
      (last W m j _ (a (attachingMap _ c z)) (ha.2 (attachingMap _ c z))) =
    sphereFrame W m j _ ((orthoDisk W m E).frame (Loop.center _)) (EulerOb.boundary s z) := by
  rw [boundarySection W ha hb c (orthoDisk W m E) s hs z]
  exact consistent W m j E _ _ _ _
end Boundary

section LastFiber
open Stages.FirstGroup Stages
variable (x : X)
abbrev model := Frames (U W j).rank j
theorem ReadFrame : ∃ H : D' W m j x ≃ₜ model W j, ∀ a b,
    drop (H a) = drop (H b) ↔ ∀ i : Fin j, a.val i.castSucc = b.val i.castSucc := by
  let u := atPoint (U W j) (splitMetric W m j) x
  let c := u.e x u.mem
  let b := c.trans (PiLp.homeomorph 2 (fun _ : Fin (U W j).rank => ℝ)).symm
  refine ⟨(Homeomorph.piCongrRight (fun _ : Fin (j+1) => b)).subtype ?_,?_⟩
  · intro v
    change (∀ i k, (splitMetric W m j).inner x (v i) (v k) = if i=k then 1 else 0) ↔
      Orthonormal ℝ (fun i => b (v i))
    rw [orthonormal_iff_ite]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro k
    rw [u.metric x u.mem,EuclideanSpace.inner_eq_star_dotProduct]
    have h : dot (c (v i)) (c (v k)) = (b (v k)).ofLp ⬝ᵥ star (b (v i)).ofLp := by
      apply Finset.sum_congr rfl
      intro l _
      change c (v i) l * c (v k) l = c (v k) l * star (c (v i) l)
      simp [mul_comm]
    rw [h]
  · intro a d
    rw [Subtype.ext_iff,funext_iff]
    exact forall_congr' fun i => b.injective.eq_iff

lemma last_injective : Function.Injective (fun a : Loop.UnitFiber W m x =>
    last W m j x a.val a.property) := by
  intro a d h
  have v := congrArg (fun y : D' W m j x => (y.val (Fin.last j)).1) h
  apply Subtype.ext
  simpa only [last,Fin.snoc_last] using v

lemma complete (a : D' W m j x)
    (h : ∀ i : Fin j, a.val i.castSucc = (0,Pi.single i 1)) :
    ∃ b : Loop.UnitFiber W m x, last W m j x b.val b.property = a := by
  let l := Fin.last j
  have hz (w : W.E x) : m.inner x 0 w = 0 := by
    rw [←m.symm]
    have z : m.inner x w 0 = 0 := by simpa using m.smul x w 0 w
    rw [z,star_zero]
  have t : (a.val l).2 = (0 : Fin j → ℝ) := by
    funext i
    have z := a.property i.castSucc (Fin.last j)
    rw [h] at z
    simpa [splitMetric,hz,dot,Pi.single_apply] using z
  have ht := a.property l l
  change m.inner x _ _ + dot (a.val l).2 (a.val l).2 = _ at ht
  rw [t] at ht
  simp [dot] at ht
  refine ⟨⟨(a.val l).1,ht⟩,?_⟩
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases with
  | last => simpa only [last,Fin.snoc_last] using
      (show ((a.val l).1,(0 : Fin j → ℝ)) = a.val l from Prod.ext rfl t.symm)
  | cast i => simpa only [last,Fin.snoc_castSucc] using (h i).symm


open Homotopy.C1_8.Spec

lemma recognize (c : BOrientationSpec.Frame W x) (z : S W.rank) :
    ∃ (H : model W j ≃ₜ D' W m j x) (a : model W j)
      (L : S W.rank ≃ₜ ↥(Homotopy.C1_8.Spec.F drop a)),
      L z = pt drop a ∧ ∀ v, H (L v).val = sphereFrame W m j x c v := by
  obtain ⟨r,hr⟩ := ReadFrame W m j x
  let k := sphereFrame W m j x c
  let a := r (k z)
  have t (v : S W.rank) (i : Fin j) : (k v).val i.castSucc = (0,Pi.single i 1) := by
    simp [k,sphereFrame,last]
  let F' := Homotopy.C1_8.Spec.F drop a
  let g (v : S W.rank) : F' :=
    ⟨r (k v),(hr _ _).mpr (fun i => (t v i).trans (t z i).symm)⟩
  have hg : Continuous g := (r.continuous.comp k.continuous).subtype_mk _
  have h : Function.Bijective g := by
    constructor
    · intro v w h
      have he := r.injective (congrArg Subtype.val h)
      exact (radialFrame W m c).symm.injective (last_injective W m j x he)
    · rintro ⟨b,hb⟩
      have he : drop (r (r.symm b)) = drop (r (k z)) := (congrArg drop (r.apply_symm_apply b)).trans hb
      obtain ⟨u,hu⟩ := complete W m j x (r.symm b) (fun i => ((hr _ _).mp he i).trans (t z i))
      refine ⟨radialFrame W m c u, Subtype.ext ?_⟩
      change r ((fun p : Loop.UnitFiber W m x => last W m j _ p.val p.property)
        ((radialFrame W m c).symm (radialFrame W m c u))) = b
      rw [Homeomorph.symm_apply_apply]
      exact (congrArg r hu).trans (r.apply_symm_apply b)
  let : CompactSpace (S W.rank) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let u := Equiv.ofBijective g h
  let L := Continuous.homeoOfEquivCompactToT2 (f:=u) hg
  exact ⟨r.symm,a,L,rfl,fun v => r.symm_apply_apply _⟩
end LastFiber

open P202Specs.Topology CategoryTheory Stages.FirstGroup
open Homotopy.C1_8.Spec (pt)
open Stages (drop)
def transport {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
    (n : ℕ) (h : B ≃ₜ C) {p : B} {q : C} (hp : h p = q) :
    HigherPi (n+1) B p ≃* HigherPi (n+1) C q := by
  let f : PointedMap B C p q := ⟨⟨h,h.continuous⟩,hp⟩
  let g : PointedMap C B q p := ⟨⟨h.symm,h.symm.continuous⟩,h.symm_apply_eq.mpr hp.symm⟩
  refine MulEquiv.ofBijective (higherInduced n f) (Function.bijective_iff_has_inverse.mpr
    ⟨higherInduced n g,?_,?_⟩)
  · intro z
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective z
    exact congrArg cubeClass (show cubeMap g (cubeMap f b) = b from
      Subtype.ext (ContinuousMap.ext fun _ => h.symm_apply_apply _))
  · intro z
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective z
    exact congrArg cubeClass (show cubeMap f (cubeMap g b) = b from
      Subtype.ext (ContinuousMap.ext fun _ => h.apply_symm_apply _))

lemma read_degree {n : ℕ} {x : X} (c : BOrientationSpec.Frame W x)
    {M : LocalSystems.integral.{0,u} X}
    {e : ∀ y (a : D' W m j y), HigherPi (n+1) _ a ≃* Multiplicative (Loop.Coeff M y)}
    {l : M ⟶ FrameNatural.F X} (hl : Normal (U W j) (splitMetric W m j) j n M e l)
    (z : S W.rank) (d : HigherPi (n+1) _ z ≃* Multiplicative ℤ)
    {b : D' W m j x} (hb : sphereFrame W m j x c z = b)
    (v : HigherPi (n+1) _ z) :
    l.app ⟨x⟩ (e x b (higherInduced n
      (⟨sphereFrame W m j x c,hb⟩ : PointedMap _ _ z b) v)).toAdd = ((d v).toAdd : ZMod 2) := by
  obtain ⟨H,a,L,hL,hH⟩ := recognize W m j x c z
  have ha : H a = b := by simpa only [hL,pt] using (hH z).trans hb
  cases ha
  let t := transport n L hL
  let δ : DegreeCoord n a := t.symm.trans d
  let r := (d v).toAdd
  let g := t v
  have he : g = (δ.symm (Multiplicative.ofAdd (1 : ℤ))) ^ r := by
    rw [← map_zpow,← ofAdd_zsmul,smul_eq_mul,mul_one]
    apply δ.injective
    rw [MulEquiv.apply_symm_apply]
    exact congrArg d (t.symm_apply_apply _)
  have hu := hl x H a _ ⟨δ,rfl⟩
  let P : PointedMap _ _ a (H a) := ⟨⟨H,H.continuous⟩,rfl⟩
  have k : higherInduced n (⟨sphereFrame W m j x c,hb⟩ : PointedMap _ _ z (H a)) v =
      higherInduced n P (inclusion n a g) := by
    unfold g
    obtain ⟨w,rfl⟩ := P202.Topology.cubeClass_surjective v
    exact congrArg cubeClass (show cubeMap (⟨sphereFrame W m j x c,hb⟩ : PointedMap _ _ z (H a)) w = cubeMap P (cubeMap (Homotopy.C1_4.Spec.incl
      (pt drop a)) (cubeMap (⟨⟨L,L.continuous⟩,hL⟩ : PointedMap _ _ z (pt drop a)) w)) from
      Subtype.ext (ContinuousMap.ext fun i => (hH (w i)).symm))
  rw [k,he,map_zpow,map_zpow,map_zpow,toAdd_zpow,map_zsmul]
  change r • _ = _
  rw [show l.app ⟨x⟩ (e x (H a) (higherInduced n P _)).toAdd = (1 : ZMod 2) from hu]
  simp [r]

open JointTopology.Homotopy
lemma coord_higher (n r : ℕ) (h : n = r+3)
    (f : C(S n,S n)) (p : S n) (q : CubeMap (r+2) p)
    (hq : Topology.IsQuotientMap q.val) (hb : ∀ t, q.val t = p ↔ t ∈ CubeBoundary (r+2))
    (hi : ∀ t u, q.val t = q.val u → t = u ∨ q.val t = p)
    {d : ℤ} (hd : Degree f d) :
    ∃ u : HigherPi (r+2) _ (f p) ≃* Multiplicative ℤ,
      (u (cubeClass (cubeMap (⟨f,rfl⟩ : PointedMap _ _ p (f p)) q))).toAdd = d := by
  subst n
  obtain ⟨D,hD⟩ := (EulerOb.higher r p).2 q ⟨hq,hb,hi⟩ (f p)
  refine ⟨D.toMultiplicative,?_⟩
  exact Degree.unique (by omega) (hD (⟨f,rfl⟩ : PointedMap _ _ p (f p))) hd

lemma read_higher {r : ℕ} (hr : W.rank = r+3) {x : X} (c : BOrientationSpec.Frame W x)
    {M : LocalSystems.integral.{0,u} X}
    {e : ∀ y (a : D' W m j y), HigherPi (r+2) _ a ≃* Multiplicative (Loop.Coeff M y)}
    {l : M ⟶ FrameNatural.F X} (hl : Normal (U W j) (splitMetric W m j) j (r+1) M e l)
    (f : C(S W.rank,S W.rank)) (p : S W.rank) (q : CubeMap (r+2) p)
    (hq : Topology.IsQuotientMap q.val) (hb : ∀ t, q.val t = p ↔ t ∈ CubeBoundary (r+2))
    (hi : ∀ t u, q.val t = q.val u → t = u ∨ q.val t = p)
    {d : ℤ} (hd : Degree f d) :
    let k := (sphereFrame W m j x c).comp f
    l.app ⟨x⟩ (e x (k p) (cubeClass (cubeMap
      (⟨k,rfl⟩ : PointedMap _ _ p (k p)) q))).toAdd = (d : ZMod 2) := by
  obtain ⟨D,hD⟩ := coord_higher _ _ hr f p q hq hb hi hd
  rw [←hD]
  exact read_degree W m j c hl _ D rfl
    (cubeClass (cubeMap (⟨f,rfl⟩ : PointedMap _ _ p (f p)) q))

open BasicFundamentalGroups CoveringExamples
lemma pi_one_map {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (p : Y) (q : Z)
    (k : C(Y,Z)) (h : k p = q) (a : Path p p) (b : Path q q)
    (e : ∀ t, k (a t) = b t) :
    higherPiOneEquiv q (higherInduced 0 (⟨k,h⟩ : PointedMap _ _ p q)
      ((higherPiOneEquiv p).symm (loopClass a))) = loopClass b := by
  subst q
  have eq : b = a.map k.continuous := Path.ext (funext fun t => (e t).symm)
  rw [eq]
  have t (z : HigherPi 1 _ p) : (higherPiOneEquiv (k p) (higherInduced 0
      (⟨k,rfl⟩ : PointedMap _ _ p (k p)) z)).unop =
      FundamentalGroup.map k p (higherPiOneEquiv p z).unop := by
    obtain ⟨w,rfl⟩ := P202.Topology.cubeClass_surjective z
    rfl
  apply MulOpposite.unop_injective
  rw [t,MulEquiv.apply_symm_apply]
  rfl

lemma coord_loop (n : ℕ) (h : n = 2)
    (f : C(S n,S n)) {d : ℤ} (hd : Degree f d) :
    ∀ k : C(S 2,S n), (∀ z, k z = f (h.symm ▸ z)) →
    ∃ u : HigherPi 1 _ (k (Loop.positive 0)) ≃* Multiplicative ℤ,
      (u ((higherPiOneEquiv _).symm (loopClass (Loop.around k)))).toAdd = d := by
  subst n
  intro k hk
  have eq : k = f := ContinuousMap.ext hk
  subst k
  obtain ⟨e,w,_,_,hw⟩ := EulerOb.circle
  let z := f (Loop.positive 0)
  let J := e.trans (Homeomorph.divRight (e z))
  have hj : J z = 1 := by change e z / e z = 1; simp
  let b := (transport 0 J hj).trans ((higherPiOneEquiv 1).trans w)
  refine ⟨b,?_⟩
  refine Eq.trans ?_ (Degree.unique (by decide) (hw f) hd)
  let v := (higherPiOneEquiv _).symm (loopClass (Loop.around f))
  have t : higherPiOneEquiv 1 (transport 0 J hj v) =
      loopClass (BCircle.Spec.normalize (Loop.around (⟨e ∘ f,e.continuous.comp f.continuous⟩))) := by
    exact pi_one_map z 1 ⟨J,J.continuous⟩ hj (Loop.around f) _ (fun _ => rfl)
  exact congrArg (fun h => (w h).toAdd) t

lemma read_loop (hr : W.rank = 2) {x : X} (c : BOrientationSpec.Frame W x)
    {M : Loop.Coefficients (I' W m j)}
    {l : M.L ⟶ FrameNatural.F X}
    (hl : Normal (U W j) (splitMetric W m j) j 0 M.L (loopEquiv M) l)
    (f : C(S W.rank,S W.rank)) {d : ℤ} (hd : Degree f d)
    (k : C(S 2,S W.rank)) (hk : ∀ z, k z = f (hr.symm ▸ z)) :
    let a := (sphereFrame W m j x c).comp k
    l.app ⟨x⟩ (M.identify x _ (Loop.cls (Loop.around a))).toAdd = (d : ZMod 2) := by
  obtain ⟨D,hD⟩ := coord_loop _ hr f hd k hk
  let a := (sphereFrame W m j x c).comp k
  let z := k (Loop.positive 0)
  have h := read_degree W m j c hl z D rfl
    ((higherPiOneEquiv z).symm (loopClass (Loop.around k)))
  rw [hD] at h
  have eq := pi_one_map z _ (sphereFrame W m j x c) rfl (Loop.around k)
    (Loop.around a) (fun _ => rfl)
  change l.app ⟨x⟩ (M.identify x _ (higherPiOneEquiv _ (higherInduced 0
    (⟨sphereFrame W m j x c,rfl⟩ : PointedMap _ _ z _) _)).unop).toAdd = _ at h
  rw [eq] at h
  exact h

end JointTopology.Bundles.FrameObstruction.SplitGeometry
end
