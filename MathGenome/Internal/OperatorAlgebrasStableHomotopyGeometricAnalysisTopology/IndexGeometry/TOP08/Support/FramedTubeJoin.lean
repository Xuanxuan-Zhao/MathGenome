import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedTubeData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedTubeJoin
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar

noncomputable section
namespace IndexGeometry.TOP08.FramedBinary
open FramedSumSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {n q k : ℕ}
open Set Filter
def shift (d s : ℝ) := (s+d)/(1+d*s)

theorem den_pos {d s : ℝ} (hd : |d| < 1) (hs : |s| ≤ 1) : 0 < 1+d*s := by
  have h : |d*s| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans_lt hd
  linarith [(abs_lt.mp h).1]

theorem shift_lt {d s t : ℝ} (hd : |d| < 1) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    shift d s < shift d t ↔ s < t := by
  rw [shift,shift,div_lt_div_iff₀ (den_pos hd hs) (den_pos hd ht)]
  have h : 0 < 1-d^2 := by nlinarith [sq_abs d,abs_nonneg d]
  have eq : (t+d)*(1+d*s) - (s+d)*(1+d*t) = (t-s)*(1-d^2) := by ring
  rw [← sub_pos,eq,mul_pos_iff_of_pos_right h,sub_pos]

theorem shift_end {d : ℝ} (hd : |d| < 1) :
    shift d (-1) = -1 ∧ shift d 1 = 1 := by
  obtain ⟨l,r⟩ := abs_lt.mp hd
  constructor <;> unfold shift <;> apply (div_eq_iff (by linarith)).mpr <;> ring

def stretch (d : ℝ) (v : E (k+1)) : E (k+1) :=
  fun i => if i = 0 then shift d (v 0) else Real.sqrt (1-d^2) * v i / (1+d*v 0)

theorem stretch_unit {d : ℝ} (hd : |d| < 1) (v : E (k+1))
    (hv : ∑ i, (v i)^2 = 1) (hs : |v 0| ≤ 1) :
    ∑ i, (stretch d v i)^2 = 1 := by
  let A := Finset.univ.erase (0 : Fin (k+1))
  have pos := den_pos hd hs
  have hd' : 0 ≤ 1-d^2 := by nlinarith [sq_abs d,abs_nonneg d]
  have hA : ∑ i ∈ A, (v i)^2 = 1 - (v 0)^2 := by
    rw [← hv,← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k+1)))]
    exact (add_sub_cancel_left _ _).symm
  have tail : ∑ i ∈ A, (stretch d v i)^2 =
      ((1-d^2)/(1+d*v 0)^2) * (1-(v 0)^2) := by
    rw [← hA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have ne : i ≠ 0 := (Finset.mem_erase.mp hi).1
    rw [stretch,ite_eq_right ne,div_pow,mul_pow,Real.sq_sqrt hd']
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k+1))),tail]
  simp only [stretch,ite_true,shift]
  rw [div_pow,div_mul_eq_mul_div,← add_div,div_eq_iff (pow_ne_zero 2 pos.ne')]
  ring

theorem stretch_inv {d : ℝ} (hd : |d| < 1) (v : E (k+1)) (hs : |v 0| ≤ 1) :
    stretch (-d) (stretch d v) = v := by
  have pos := den_pos hd hs
  have h : 0 < 1-d^2 := by nlinarith [sq_abs d,abs_nonneg d]
  have den : 1+ -d * shift d (v 0) = (1-d^2)/(1+d*v 0) := by
    unfold shift
    field_simp
    ring
  funext i
  by_cases hi : i = 0
  · subst i
    change (shift d (v 0) + -d)/(1 + -d * shift d (v 0)) = v 0
    rw [den,shift]
    rw [div_eq_iff (div_ne_zero h.ne' pos.ne'),← mul_div_assoc]
    apply mul_right_cancel₀ pos.ne'
    rw [add_mul,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne']
    ring
  simp only [stretch,ite_eq_right hi,ite_true,neg_sq,den]
  rw [← mul_div_assoc,← mul_assoc,← sq,Real.sq_sqrt h.le]
  field_simp

theorem stretch_smooth {d : ℝ} (hd : |d| < 1) (S : FramedSumSpec.Sphere P) :
    ContMDiff P.model 𝓘(ℝ,E (P.dim+1)) ∞ (stretch d ∘ S.radial) := by
  intro x
  have pos := den_pos hd (abs_le.mpr (latitude_bounds S x))
  have sm : ContDiffAt ℝ ∞ (stretch (k:=P.dim) d) (S.radial x) := by
    rw [contDiffAt_pi]
    intro i
    have ct (j : Fin (P.dim+1)) : ContDiffAt ℝ ∞ (fun v : E (P.dim+1) => v j) (S.radial x) :=
      (contDiff_apply ℝ (fun _ : Fin (P.dim+1) => ℝ) j).contDiffAt
    unfold stretch
    by_cases hi : i = 0
    · simp only [ite_eq_left hi,shift]
      exact ((ct 0).add contDiffAt_const).div
        (contDiffAt_const.add (contDiffAt_const.mul (ct 0))) pos.ne'
    simp only [ite_eq_right hi]
    exact (contDiffAt_const.mul (ct i)).div
      (contDiffAt_const.add (contDiffAt_const.mul (ct 0))) pos.ne'
  exact sm.contMDiffAt.comp x (S.smooth x)

theorem stretch_map {d : ℝ} (hd : |d| < 1) (S : FramedSumSpec.Sphere P) :
    ∃ r : C(P,P), GEO12.Smooth P P r ∧ ∀ x, S.radial (r x) = stretch d (S.radial x) := by
  have mem (x) : stretch d (S.radial x) ∈ range S.radial := by
    have h : S.radial x ∈ range S.radial := Set.mem_range_self _
    rw [S.onto] at h ⊢
    exact stretch_unit hd _ h (abs_le.mpr (latitude_bounds S x))
  choose r hr using mem
  have e : S.radial ∘ r = stretch d ∘ S.radial := funext hr
  have sm := stretch_smooth hd S
  have cr : Continuous r := S.emb.continuous_iff.mpr (e.symm ▸ sm.continuous)
  refine ⟨⟨r,cr⟩,smooth_of_radial S _ ?_,hr⟩
  rwa [ContinuousMap.coe_mk,e]


open FramedBinarySpec

theorem latitude_stretch (S : FramedSumSpec.Sphere P) {d : ℝ} (hd : |d| < 1) :
    ∃ L : P ≃ P, Latitude S L (shift d) ∧
      ∀ x, S.radial (L x) = stretch d (S.radial x) := by
  have hn : |-d| < 1 := by rwa [abs_neg]
  obtain ⟨a,sa,ha⟩ := stretch_map hd S
  obtain ⟨b,sb,hb⟩ := stretch_map hn S
  have ba : Function.LeftInverse b a := by
    intro x
    apply S.emb.injective
    rw [hb,ha,stretch_inv hd _ (abs_le.mpr (latitude_bounds S x))]
  have ab : Function.LeftInverse a b := by
    intro x
    apply S.emb.injective
    rw [ha,hb]
    simpa only [neg_neg] using stretch_inv hn _ (abs_le.mpr (latitude_bounds S x))
  let L : P ≃ P := ⟨a,b,ba,ab⟩
  refine ⟨L,⟨sa,sb,?_,?_,(shift_end hd).1,(shift_end hd).2,?_⟩,ha⟩
  · exact (continuousOn_id.add continuousOn_const).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun _ hx => (den_pos hd (abs_le.mpr hx)).ne')
  · intro x hx y hy xy
    exact (shift_lt hd (abs_le.mpr hx) (abs_le.mpr hy)).mpr xy
  · intro x
    change S.radial (a x) 0 = _
    rw [ha]
    simp [stretch]

theorem separate (S : FramedSumSpec.Sphere P) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ (d : ℝ) (L T : P ≃ P), u < d ∧ d < 1 ∧
      Latitude S L (shift (-d)) ∧ Latitude S T (shift d) ∧
      shift (-d) u < shift d (-u) ∧
      (∀ x, S.radial (L x) = stretch (-d) (S.radial x)) ∧
      (∀ x, S.radial (T x) = stretch d (S.radial x)) := by
  obtain ⟨d,ud,dd⟩ := exists_between hu'
  have hd : |d| < 1 := by rwa [abs_of_pos (hu.trans ud)]
  have hn : |-d| < 1 := by rwa [abs_neg]
  have ha : |u| ≤ 1 := by rw [abs_of_pos hu]; exact hu'.le
  obtain ⟨L,hL,eL⟩ := latitude_stretch S hn
  obtain ⟨T,hT,eT⟩ := latitude_stretch S hd
  refine ⟨d,L,T,ud,dd,hL,hT,lt_trans (b := (0:ℝ)) ?_ ?_,eL,eT⟩
  · exact div_neg_of_neg_of_pos (by linarith) (den_pos hn ha)
  · exact div_pos (by linarith) (den_pos hd (by rwa [abs_neg] : |-u| ≤ 1))

private theorem cap_bound {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (f : Y → ℝ) (hf : Continuous f) (hb : ∀ y, f y ≤ 1)
    {x : Y} (hx : ∀ y, f y = 1 → y = x) {U : Set Y} (hU : U ∈ 𝓝 x) :
    ∃ a : ℝ, a < 1 ∧ ∀ y, a < f y → y ∈ U := by
  by_cases h : (interior U)ᶜ.Nonempty
  · obtain ⟨z,hz,hm⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMaxOn h hf.continuousOn
    refine ⟨f z,lt_of_le_of_ne (hb z) (fun e => hz ((hx z e).symm ▸ mem_interior_iff_mem_nhds.mpr hU)),?_⟩
    intro y hy
    by_contra hn
    exact hy.not_ge (hm (show y ∈ (interior U)ᶜ from fun t => hn (interior_subset t)))
  · exact ⟨0,zero_lt_one,fun y _ => by
      by_contra hn
      exact h ⟨y,fun t => hn (interior_subset t)⟩⟩

theorem choose_caps {x y : P} (hx : ∀ z, S.radial z 0 = 1 → z = x)
    (hy : ∀ z, S.radial z 0 = -1 → z = y)
    {U V : Set P} (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y) {c : ℝ} (hc : c < 1) :
    ∃ u : ℝ, c < u ∧ u < 1 ∧ (∀ z, u ≤ S.radial z 0 → z ∈ U) ∧
      (∀ z, S.radial z 0 ≤ -u → z ∈ V) := by
  have : CompactSpace P := S.closed.1
  have ct := (continuous_apply (0 : Fin (P.dim+1))).comp S.smooth.continuous
  obtain ⟨a,ha,ha'⟩ := cap_bound _ ct (fun z => (latitude_bounds S z).2) hx hu
  obtain ⟨b,hb,hb'⟩ := cap_bound (fun z => -S.radial z 0) ct.neg
    (fun z => neg_le.mp (by simpa using (latitude_bounds S z).1))
    (fun z h => hy z (by linarith)) hv
  obtain ⟨u,lo,hi⟩ := exists_between (max_lt (max_lt hc ha) hb)
  obtain ⟨⟨cu,au⟩,bu⟩ := (and_congr_left' max_lt_iff).mp (max_lt_iff.mp lo)
  exact ⟨u,cu,hi,fun z hz => ha' z (au.trans_le hz),fun z hz => hb' z (by linarith)⟩


variable {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h} {c : ℝ}
def Hit (z : C(P,Total b)) (o : ι → Sheet S R b h) (x : P) : Prop :=
  (∃ y, x ≠ y ∧ baseMap z x = baseMap z y) ∨
  (∃ i y, baseMap z x = baseMap (o i).lift y)

theorem strict_coverage (hc : Clear l r o c) (z : C(P,Total b)) (L T : P → P)
    (cover : ∀ x, Hit z o x →
      (∃ a, L a = x ∧ z x = l.lift a) ∨ (∃ a, T a = x ∧ z x = r.lift a)) :
    ∀ x, Hit z o x → x ∈ L '' {a | |S.radial a 0| < c} ∪ T '' {a | |S.radial a 0| < c} := by
  let p := family l r o
  let j : Option (Option ι) → P → P := fun i => if i = none then L else T
  have pick (x) (hx : Hit z o x) : ∃ (i : Option (Option ι)) (a : P),
      (i = none ∨ i = some none) ∧ j i a = x ∧ z x = (p i).lift a := by
    rcases cover x hx with ⟨a,ha,e⟩ | ⟨a,ha,e⟩
    · exact ⟨none,a,.inl rfl,by simpa [j] using ha,e⟩
    · exact ⟨some none,a,.inr rfl,by simpa [j] using ha,e⟩
  intro x hx
  obtain ⟨i,a,hi,ha,e⟩ := pick x hx
  have small : |S.radial a 0| < c := by
    by_contra! big
    have u := hc.unique hi big
    rcases hx with ⟨y,ne,eq⟩ | ⟨k,y,eq⟩
    · obtain ⟨t,b',_,hb,eb⟩ := pick y (.inl ⟨x,ne.symm,eq.symm⟩)
      have same : (t,b') = (i,a) := u t b' (by
        change down ((p t).lift b') = down ((p i).lift a)
        rw [← e,← eb]; exact eq.symm)
      exact ne (ha.symm.trans ((congrArg (fun w : Option (Option ι) × P => j w.1 w.2)
        same.symm).trans hb))
    · have same := u (some (some k)) y (by
        change down ((o k).lift y) = down ((p i).lift a)
        rw [← e]; exact eq.symm)
      rcases hi with rfl | rfl <;> simp at same
  rcases hi with rfl | rfl
  · exact .inl ⟨a,small,by simpa [j] using ha⟩
  · exact .inr ⟨a,small,by simpa [j] using ha⟩


open FramedArcSpec
private theorem bound (y : Disk k) : ‖y.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using y.property

private theorem cubeCoord (y : Disk k) (i : Fin (k+1)) : -1 ≤ y.val i ∧ y.val i ≤ 1 := by
  have e := (norm_le_pi_norm y.val i).trans (bound y)
  rwa [Real.norm_eq_abs,abs_le] at e

private def first (k : ℕ) (u : C(Time × ℝ, ℝ))
    (hu : ∀ t x, -1 ≤ x → x ≤ 1 → -1 ≤ u (t,x) ∧ u (t,x) ≤ 1) :
    C(Time × Disk k, Disk k) where
  toFun p := ⟨fun i => if i = 0 then u (p.1,p.2.val i) else p.2.val i, by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs,abs_le]
    have hi := cubeCoord p.2 i
    split
    · exact hu _ _ hi.1 hi.2
    · exact hi⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have ci : Continuous (fun p : Time × Disk k => p.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      exact u.continuous.comp (continuous_fst.prodMk ci)
    · simp only [ite_eq_right hi]
      exact ci

def half (k : ℕ) (s : ℝ) (hs : s = -1 ∨ s = 1) : C(Disk k, Disk k) :=
  let F := first k ⟨fun p => (p.2+s)/2,by fun_prop⟩ (by
    intro t x l r
    change -1 ≤ (x+s)/2 ∧ (x+s)/2 ≤ 1
    rcases hs with rfl | rfl <;> constructor <;> linarith)
  ⟨fun y => F (0,y),by fun_prop⟩


theorem half_apply (s : ℝ) (hs : s = -1 ∨ s = 1) (y : Disk k) (i : Fin (k+1)) :
    (half k s hs y).val i = if i = 0 then (y.val i + s)/2 else y.val i := rfl

theorem half_emb (s : ℝ) (hs : s = -1 ∨ s = 1) :
    Topology.IsClosedEmbedding (half k s hs) := by
  apply (half k s hs).continuous.isClosedEmbedding
  intro x y eq
  apply Subtype.ext
  funext i
  have h := congrArg (fun z : Disk k => z.val i) eq
  simp only [half_apply] at h
  split at h
  · linarith
  · exact h

abbrev leftHalf (k : ℕ) := half k (-1) (.inl rfl)
abbrev rightHalf (k : ℕ) := half k 1 (.inr rfl)

theorem half_cover (y : Disk k) :
    y ∈ range (leftHalf k) ∪ range (rightHalf k) := by
  have inv (s : ℝ) (hs : s = -1 ∨ s = 1) (a : -1 ≤ 2*y.val 0 - s)
      (b : 2*y.val 0 - s ≤ 1) : y ∈ range (half k s hs) := by
    let z : Disk k := ⟨fun i => if i = 0 then 2*y.val i - s else y.val i,by
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs,abs_le]
      split
      · subst i; exact ⟨a,b⟩
      · exact cubeCoord y i⟩
    refine ⟨z,Subtype.ext ?_⟩
    funext i
    rw [half_apply]
    dsimp [z]
    split <;> ring
  have bd := cubeCoord y 0
  rcases le_total (y.val 0) 0 with l|r
  · exact .inl (inv _ (.inl rfl) (by linarith) (by linarith))
  · exact .inr (inv _ (.inr rfl) (by linarith) (by linarith))

/-- Descend data without choosing a topology on the dependent family of comparisons. -/
theorem glue_halves {Z : Type} (a b : Disk k → Z)
    (seam : ∀ x y, leftHalf k x = rightHalf k y → a x = b y) :
    ∃ F : Disk k → Z, (∀ x, F (leftHalf k x) = a x) ∧ ∀ y, F (rightHalf k y) = b y := by
  have one (z : Disk k) : ∃ v : Z, (∀ x, leftHalf k x = z → v = a x) ∧
      ∀ y, rightHalf k y = z → v = b y := by
    rcases half_cover z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨a x,fun t e => congrArg a ((half_emb _ _).injective e.symm),
        fun t e => seam x t e.symm⟩
    · exact ⟨b y,fun t e => (seam t y e).symm,
        fun t e => congrArg b ((half_emb _ _).injective e.symm)⟩
  choose F hF using one
  exact ⟨F,fun x => (hF _).1 x rfl,fun y => (hF _).2 y rfl⟩

theorem half_test {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(Y,Disk k)) (f : Y → Z)
    (test : ∀ (s : ℝ) (hs : s = -1 ∨ s = 1) (U : Set Y) (q : C(U,Disk k)),
      (∀ u : U, p u = half k s hs (q u)) → Continuous fun u : U => f u.val) :
    Continuous f := by
  let D := fun (s : ℝ) (hs : s = -1 ∨ s = 1) => p ⁻¹' range (half k s hs)
  have cl (s hs) : IsClosed (D s hs) := (half_emb _ _).isClosed_range.preimage p.continuous
  have ct (s hs) : ContinuousOn f (D s hs) := by
    have mem (u : D s hs) : p u ∈ range (half k s hs) := u.property
    choose q hq using mem
    have cq : Continuous q := (half_emb s hs).isEmbedding.continuous_iff.mpr
      ((p.continuous.comp continuous_subtype_val).congr fun u => (hq u).symm)
    exact continuousOn_iff_continuous_domRestrict.mpr (test s hs _ ⟨q,cq⟩ fun u => (hq u).symm)
  apply continuousOn_univ.mp
  exact ((ct _ (.inl rfl)).union_of_isClosed (ct _ (.inr rfl)) (cl _ _) (cl _ _)).mono
    fun y _ => half_cover (p y)

open FramedCollar

def GoodDisk {j : ℕ} (a : Disk k → Data R k j) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (p : C(Y,Disk k)), Good (a ∘ p)

theorem good_glue {j : ℕ} (F a d : Disk k → Data R k j)
    (ha : ∀ x, F (leftHalf k x) = a x) (hd : ∀ x, F (rightHalf k x) = d x)
    (ca : GoodDisk a) (cd : GoodDisk d) : GoodDisk F := by
  intro Y _ p v cv l r z
  apply half_test p
  intro s hs U q eq
  have aux : Good (fun u : U => F (p u)) := by
    rcases hs with rfl|rfl
    · rw [show (fun u : U => F (p u)) = a ∘ q from funext fun u => (congrArg F (eq u)).trans (ha _)]
      exact ca U q
    · rw [show (fun u : U => F (p u)) = d ∘ q from funext fun u => (congrArg F (eq u)).trans (hd _)]
      exact cd U q
  exact aux (fun u => v u.val) (cv.comp continuous_subtype_val)
    ⟨_,l.continuous.comp continuous_subtype_val⟩
    ⟨_,r.continuous.comp continuous_subtype_val⟩ ⟨_,z.continuous.comp continuous_subtype_val⟩


/-- Comparison on one half, with the original whole-sphere radial convention
on the outer part of its boundary. The internal face need not be immersed. -/
structure HalfData (a : Core S R b) (f : C(P,Total b))
    (N : Fin P.dim → P → E R.M.dim) (j : ℕ) (d : C(Disk P.dim,Disk P.dim)) where
  part : Core S R b
  rel : Related part a
  lift : ∀ x y, d (S.rim x) = S.rim y → part.lift x = f y
  comp : Disk P.dim → Data R P.dim j
  base : ∀ y, (comp y).1 = part.fill y
  good : GoodDisk comp
  edge : ∀ w x, d w = S.rim x → (comp w).1 = R.f (baseMap f x) ∧ Match S f N x (comp w)

theorem join_halves {a d : Core S R b} {f : C(P,Total b)}
    {N : Fin P.dim → P → E R.M.dim} {j : ℕ}
    (A : HalfData a f N j (leftHalf P.dim)) (B : HalfData d f N j (rightHalf P.dim))
    (seam : ∀ x y, leftHalf P.dim x = rightHalf P.dim y → A.comp x = B.comp y)
    (eq : ∀ x y, leftHalf P.dim (S.rim x) = rightHalf P.dim (S.rim y) →
      A.part.lift x = B.part.lift y) :
    ∃ e : Core S R b, e.lift = f ∧ Join a d e ∧ Extends e N := by
  obtain ⟨F,ha,hb⟩ := glue_halves A.comp B.comp seam
  have baseA (x) : (F (leftHalf P.dim x)).1 = A.part.fill x := by rw [ha,A.base]
  have baseB (x) : (F (rightHalf P.dim x)).1 = B.part.fill x := by rw [hb,B.base]
  have ct : Continuous fun x => (F x).1 := by
    apply half_test (ContinuousMap.id (Disk P.dim))
    intro s hs U q hq
    change ∀ u : U, u.val = half P.dim s hs (q u) at hq
    rcases hs with rfl|rfl
    · exact (A.part.fill.continuous.comp q.continuous).congr
        fun u => (baseA (q u)).symm.trans (congrArg (fun x => (F x).1) (hq u).symm)
    · exact (B.part.fill.continuous.comp q.continuous).congr
        fun u => (baseB (q u)).symm.trans (congrArg (fun x => (F x).1) (hq u).symm)
  have boundary (x) : (F (S.rim x)).1 = R.f (baseMap f x) ∧ Match S f N x (F (S.rim x)) := by
    rcases half_cover (S.rim x) with ⟨w,hw⟩ | ⟨w,hw⟩
    · rw [← hw,ha]; exact A.edge w x hw
    · rw [← hw,hb]; exact B.edge w x hw
  let e : Core S R b := ⟨f,⟨_,ct⟩,fun x => (boundary x).1⟩
  have refl : Related e e := ⟨.refl _,.refl _,fun _ => e.edge⟩
  refine ⟨e,rfl,⟨e,A.part,B.part,leftHalf _,rightHalf _,refl,
    ⟨fun _ _ => rfl,fun y => (baseA y).symm,A.lift⟩,
    ⟨fun _ _ => rfl,fun y => (baseB y).symm,B.lift⟩,eq,A.rel,B.rel⟩,?_⟩
  exact ⟨j,fun y => (F y).2,good_glue F A.comp B.comp ha hb A.good B.good,
    fun x => (boundary x).2⟩


def ExtensionAt (a : Sheet S R b h) (j : ℕ) : Prop :=
  ∃ F : Disk P.dim → Data R P.dim j, GoodDisk F ∧
    (∀ y, (F y).1 = a.fill y) ∧ ∀ x, Match S a.lift a.N x (F (S.rim x))

theorem extension_at (a : Sheet S R b h) : ∃ j, ExtensionAt a j := by
  obtain ⟨j,T,ct,e⟩ := a.extension
  exact ⟨j,fun y => ⟨a.fill y,T y⟩,ct,fun _ => rfl,e⟩

/-- A moving stable comparison on a half's boundary. No derivative condition
is imposed during the homotopy or on the interior of the new flat face. -/
structure BoundaryMotion (a : Sheet S R b h) (j : ℕ) where
  H : C(Time × P,Total b)
  start : ∀ x, H (0,x) = a.lift x
  D : Time × P → Data R P.dim j
  base : ∀ p, (D p).1 = R.f (down (H p))
  good : ∀ (Y : Type) [TopologicalSpace Y] (p : C(Y,Time × P)), Good (D ∘ p)
  initial : ∀ x, Match S a.lift a.N x (D (0,x))

theorem extend_motion [ConnectedSpace R.M] {a : Sheet S R b h} {j : ℕ}
    (ha : ExtensionAt a j) (B : BoundaryMotion a j) :
    ∃ (e : Core S R b) (F : Disk P.dim → Data R P.dim j),
      Related e a.toCore ∧ (∀ x, e.lift x = B.H (1,x)) ∧
      GoodDisk F ∧ (∀ y, (F y).1 = e.fill y) ∧ ∀ x, F (S.rim x) = B.D (1,x) := by
  obtain ⟨U,cU,bU,mU⟩ := ha
  let : TopologicalSpace (Data R P.dim j) := TopologicalSpace.induced Sigma.fst inferInstance
  let bot : C(Disk P.dim,Data R P.dim j) :=
    ⟨U,continuous_induced_rng.mpr (a.fill.continuous.congr fun y => (bU y).symm)⟩
  let side : C(Time × P,Data R P.dim j) :=
    ⟨B.D,continuous_induced_rng.mpr
      ((R.f.continuous.comp ((down_cont b).comp B.H.continuous)).congr fun p => (B.base p).symm)⟩
  have agree (x) : bot (S.rim x) = side (0,x) := by
    apply match_unique a x _ _ ((bU _).trans (a.edge x)) _ (mU x) (B.initial x)
    exact (B.base _).trans (by rw [B.start])
  obtain ⟨F,hb,hs⟩ := extend_disk S bot side agree
  obtain ⟨ρ,hρ⟩ := retract_wall P.dim
  let K : C(Time × Disk P.dim,X) :=
    ⟨fun p => (F (ρ p)).1,continuous_induced_rng.mp (F.continuous.comp ρ.continuous)⟩
  have bottom (y : Disk P.dim) : K (0,y) = a.fill y := by
    let w : Wall P.dim := ⟨(0,y),Or.inl rfl⟩
    change (F (ρ w.val)).1 = _
    rw [hρ,hb w rfl]
    exact bU y
  have edge (t : Time) (x : P) : F (ρ (t,S.rim x)) = B.D (t,x) := by
    have hx : S.rim x ∈ Set.range S.rim := Set.mem_range_self x
    rw [S.boundary] at hx
    let w : Wall P.dim := ⟨(t,S.rim x),Or.inr hx⟩
    change F (ρ w.val) = _
    rw [hρ,hs w x rfl]
    rfl
  have he (t : Time) (x : P) : K (t,S.rim x) = R.f (down (B.H (t,x))) :=
    (congrArg Sigma.fst (edge t x)).trans (B.base _)
  let e : Core S R b := ⟨⟨fun x => B.H (1,x), by fun_prop⟩,
    ⟨fun y => K (1,y), by fun_prop⟩,he 1⟩
  let H : a.lift.Homotopy e.lift := ⟨B.H,B.start,fun _ => rfl⟩
  let J : a.fill.Homotopy e.fill := ⟨K,bottom,fun _ => rfl⟩
  refine ⟨e,fun y => F (ρ (1,y)),⟨H.symm,J.symm,fun t x => he (unitInterval.symm t) x⟩,
    fun _ => rfl,?_,fun _ => rfl,edge 1⟩
  intro Y _ p
  exact good_wall S F bot side hb hs cU B.good (Y := Y)
    ⟨fun y => ρ (1,p y),by fun_prop⟩


section Stabilize
variable {i j n : ℕ}

private def splitInput {W : Type} [AddCommGroup W] [Module ℝ W]
    (L : E n ≃ₗ[ℝ] E i × E j) :
    (E (k+1) × E k × W × E n) ≃ₗ[ℝ] ((E (k+1) × E k × W × E i) × E j) where
  toFun p := ((p.1,p.2.1,p.2.2.1,(L p.2.2.2).1),(L p.2.2.2).2)
  invFun p := (p.1.1,p.1.2.1,p.1.2.2.1,L.symm (p.1.2.2.2,p.2))
  left_inv p := by simp
  right_inv p := by simp
  map_add' x y := by simp
  map_smul' t x := by simp

private def splitOutput (L : E n ≃ₗ[ℝ] E i × E j) :
    (E k × ℝ × E n) ≃ₗ[ℝ] ((E k × ℝ × E i) × E j) where
  toFun p := ((p.1,p.2.1,(L p.2.2).1),(L p.2.2).2)
  invFun p := (p.1.1,p.1.2.1,L.symm (p.1.2.2,p.2))
  left_inv p := by simp
  right_inv p := by simp
  map_add' x y := by simp
  map_smul' t x := by simp

def enlarge (L : E n ≃ₗ[ℝ] E i × E j) (p : Data R k i) : Data R k n :=
  ⟨p.1,(splitInput L).trans ((p.2.prodCongr (LinearEquiv.refl ℝ _)).trans
    (splitOutput L).symm)⟩

theorem ExtensionAt.mono {a : Sheet S R b h} (ha : ExtensionAt a i) (hin : i ≤ n) :
    ExtensionAt a n := by
  obtain ⟨F,ct,hb,hm⟩ := ha
  let L : E n ≃ₗ[ℝ] E i × E (n-i) := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod,E]; omega)
  refine ⟨enlarge L ∘ F,?_,hb,?_⟩
  · intro Y _ p v cv l r z
    have c := L.continuous_of_finiteDimensional.comp z.continuous
    have cc := ct Y p v cv l r ⟨_,c.fst⟩
    exact (splitOutput (k:=R.b.ambient) L).symm.continuous_of_finiteDimensional.comp
      (cc.prodMk c.snd)
  · intro x w t r v z u hu
    change (splitOutput L).symm
      ((F (S.rim x)).2 (polar S x (w,t),r,u,(L z).1),(L z).2) = _
    rw [hm x w t r v _ u hu]
    simp [splitOutput]

theorem common_rank (l r : Sheet S R b h) : ∃ n, ExtensionAt l n ∧ ExtensionAt r n := by
  obtain ⟨i,hi⟩ := extension_at l
  obtain ⟨j,hj⟩ := extension_at r
  exact ⟨max i j,hi.mono (le_max_left _ _),hj.mono (le_max_right _ _)⟩

end Stabilize


theorem half_rim (S : FramedSumSpec.Sphere P) {s : ℝ} {hs : s = -1 ∨ s = 1}
    {y : Disk P.dim} {x : P} (he : half P.dim s hs y = S.rim x) :
    ∃ t, S.rim t = y := by
  change y ∈ range S.rim
  rw [S.boundary]
  change ‖y.val‖ = 1
  have hx : S.rim x ∈ range S.rim := mem_range_self _
  rw [S.boundary] at hx
  change ‖(S.rim x).val‖ = 1 at hx
  rw [← he] at hx
  refine le_antisymm (bound _) (le_of_not_gt fun hlt => ?_)
  apply (ne_of_lt ((pi_norm_lt_iff zero_lt_one).mpr ?_)) hx
  intro i
  have small := (pi_norm_lt_iff zero_lt_one).mp hlt i
  rw [half_apply]
  split
  · rw [Real.norm_eq_abs,abs_lt] at small ⊢
    rcases hs with rfl|rfl <;> constructor <;> linarith
  · exact small

theorem seam_rim (S : FramedSumSpec.Sphere P) {x y : Disk P.dim}
    (e : leftHalf P.dim x = rightHalf P.dim y) :
    (∃ u, S.rim u = x) ∧ (∃ v, S.rim v = y) := by
  have z := congrArg (fun p : Disk P.dim => p.val 0) e
  change (x.val 0 + -1)/2 = (y.val 0 + 1)/2 at z
  have hx : x.val 0 = 1 := by linarith [cubeCoord x 0,cubeCoord y 0]
  have hy : y.val 0 = -1 := by linarith [cubeCoord x 0,cubeCoord y 0]
  change x ∈ range S.rim ∧ y ∈ range S.rim
  rw [S.boundary]
  exact ⟨le_antisymm (bound x) (by simpa [hx] using norm_le_pi_norm x.val 0),
    le_antisymm (bound y) (by simpa [hy] using norm_le_pi_norm y.val 0)⟩

def Outer {a : Sheet S R b h} {j : ℕ} (B : BoundaryMotion a j)
    (d : C(Disk P.dim,Disk P.dim)) (f : C(P,Total b)) (N : Fin P.dim → P → E R.M.dim) :=
  ∀ x y, d (S.rim x) = S.rim y → B.H (1,x) = f y ∧ Match S f N y (B.D (1,x))

theorem make_half [ConnectedSpace R.M] {a : Sheet S R b h} {j : ℕ}
    (ha : ExtensionAt a j) (B : BoundaryMotion a j)
    {s : ℝ} {hs : s = -1 ∨ s = 1} {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (ho : Outer B (half P.dim s hs) f N) :
    ∃ A : HalfData a.toCore f N j (half P.dim s hs),
      (∀ x, A.part.lift x = B.H (1,x)) ∧ ∀ x, A.comp (S.rim x) = B.D (1,x) := by
  obtain ⟨e,F,rel,hl,ct,hb,edge⟩ := extend_motion ha B
  refine ⟨⟨e,rel,fun x y eq => (hl x).trans (ho x y eq).1,F,hb,ct,?_⟩,hl,edge⟩
  intro w y eq
  obtain ⟨x,rfl⟩ := half_rim S eq
  rw [edge, B.base,(ho x y eq).1]
  exact ⟨rfl,(ho x y eq).2⟩

theorem join_motions [ConnectedSpace R.M] {j : ℕ} (hl : ExtensionAt l j) (hr : ExtensionAt r j)
    (A : BoundaryMotion l j) (B : BoundaryMotion r j)
    {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (ha : Outer A (leftHalf P.dim) f N) (hb : Outer B (rightHalf P.dim) f N)
    (seam : ∀ x y, leftHalf P.dim (S.rim x) = rightHalf P.dim (S.rim y) →
      A.H (1,x) = B.H (1,y) ∧ A.D (1,x) = B.D (1,y)) :
    ∃ e : Core S R b, e.lift = f ∧ Join l.toCore r.toCore e ∧ Extends e N := by
  obtain ⟨U,lu,cu⟩ := make_half hl A ha
  obtain ⟨V,lv,cv⟩ := make_half hr B hb
  apply join_halves U V
  · intro x y eq
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := seam_rim S eq
    rw [cu,cv]
    exact (seam u v eq).2
  · intro x y eq
    rw [lu,lv]
    exact (seam x y eq).1


section Hits

def SimpleFamily (p : ι → Sheet S R b h) : Prop :=
  ∀ i k j x y z, baseMap (p i).lift x = baseMap (p k).lift y →
    baseMap (p i).lift x = baseMap (p j).lift z →
    (i,x) = (k,y) ∨ (i,x) = (j,z) ∨ (k,y) = (j,z)

def TransverseFamily (p : ι → Sheet S R b h) : Prop :=
  Pairwise fun i k => ∀ x y, baseMap (p i).lift x = baseMap (p k).lift y →
    (block h (derivative (p i).lift x) (derivative (p k).lift y)).det ≠ 0

def SelfHit (f : C(P, Total b)) (x : P) :=
  ∃ y, x ≠ y ∧ baseMap f x = baseMap f y

def ComesFrom (p : ι → Sheet S R b h) (f : C(P,Total b)) (J : ι → P → P) : Prop :=
  ∀ x, SelfHit f x → ∃ i a, J i a = x ∧ ContMDiffAt P.model P.model ∞ (J i) a ∧
    ∀ᶠ t in 𝓝 a, (p i).lift t = f (J i t)

theorem simple_of_comesFrom {p : ι → Sheet S R b h} {f : C(P,Total b)}
    {J : ι → P → P} (hs : SimpleFamily p) (hc : ComesFrom p f J) :
    ∀ x y z, baseMap f x = baseMap f y → baseMap f x = baseMap f z →
      x = y ∨ x = z ∨ y = z := by
  intro x y z e d
  by_cases xy : x = y
  · exact .inl xy
  by_cases xz : x = z
  · exact .inr (.inl xz)
  obtain ⟨i,a,rfl,_,ha⟩ := hc x ⟨y,xy,e⟩
  obtain ⟨j,b',rfl,_,hb⟩ := hc y ⟨_,Ne.symm xy,e.symm⟩
  obtain ⟨k,c',rfl,_,hc'⟩ := hc z ⟨_,Ne.symm xz,d.symm⟩
  have old := hs i j k a b' c' (by
    unfold baseMap; rw [ha.self_of_nhds,hb.self_of_nhds]; exact e) (by
    unfold baseMap; rw [ha.self_of_nhds,hc'.self_of_nhds]; exact d)
  let u := fun t : ι × P => J t.1 t.2
  exact old.imp (congrArg u) (Or.imp (congrArg u) (congrArg u))

theorem transfer_branch {p : Sheet S R b h} {f : C(P,Total b)} {L : P → P} {a : P}
    (hf : Immersion P R.M (baseMap f)) (hl : ContMDiffAt P.model P.model ∞ L a)
    (e : ∀ᶠ t in 𝓝 a, p.lift t = f (L t)) :
    ∃ D : E P.dim →L[ℝ] E P.dim, derivative p.lift a = (derivative f (L a)).comp D := by
  have eq : baseMap p.lift =ᶠ[𝓝 a] baseMap f ∘ L := e.mono fun _ h => congrArg down h
  exact ⟨mfderiv P.model P.model L a,eq.mfderiv_eq.trans
    (mfderiv_comp a ((hf.1 _).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp)))⟩

theorem comesFrom_of_strict {f : C(P,Total b)} {L T : P ≃ P} {u v : ℝ}
    (cu : c < u) (vc : v < -c)
    (sl : ContMDiff P.model P.model ∞ L) (st : ContMDiff P.model P.model ∞ T)
    (el : ∀ x, S.radial x 0 ≤ u → f (L x) = l.lift x)
    (er : ∀ x, v ≤ S.radial x 0 → f (T x) = r.lift x)
    (cover : ∀ x, Hit f o x →
      x ∈ L '' {a | |S.radial a 0| < c} ∪ T '' {a | |S.radial a 0| < c}) :
    ∃ J, ComesFrom (family l r o) f J := by
  let J : Option (Option ι) → P → P
    | none => L
    | some _ => T
  have ct := (continuous_apply (0 : Fin (P.dim+1))).comp S.smooth.continuous
  refine ⟨J,?_⟩
  intro x hx
  rcases cover x (.inl hx) with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
  · refine ⟨none,a,rfl,sl a,?_⟩
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds ((abs_lt.mp ha).2.trans cu))]
      with t ht
    exact (el t (le_of_lt ht)).symm
  · refine ⟨some none,a,rfl,st a,?_⟩
    filter_upwards [ct.continuousAt.eventually (lt_mem_nhds (vc.trans (abs_lt.mp ha).1))]
      with t ht
    exact (er t (le_of_lt ht)).symm

end Hits


theorem transverse_of_comesFrom {p : ι → Sheet S R b h} {f : C(P,Total b)}
    {J : ι → P → P} (ht : TransverseFamily p) (hc : ComesFrom p f J)
    (hf : Immersion P R.M (baseMap f)) :
    ∀ x y, x ≠ y → baseMap f x = baseMap f y →
      (block h (derivative f x) (derivative f y)).det ≠ 0 := by
  intro x y ne eq
  obtain ⟨i,a,rfl,si,ei⟩ := hc x ⟨y,ne,eq⟩
  obtain ⟨j,d,rfl,sj,ej⟩ := hc y ⟨_,Ne.symm ne,eq.symm⟩
  have old : baseMap (p i).lift a = baseMap (p j).lift d := by
    unfold baseMap
    rw [ei.self_of_nhds,ej.self_of_nhds]
    exact eq
  have det : (block h (derivative (p i).lift a) (derivative (p j).lift d)).det ≠ 0 := by
    by_cases ij : i = j
    · subst j
      exact (p i).transverse a d (fun e => ne (congrArg (J i) e)) old
    · exact ht ij a d old
  obtain ⟨D,hD⟩ := transfer_branch (p := p i) hf si ei
  obtain ⟨T,hT⟩ := transfer_branch (p := p j) hf sj ej
  have change := Intersections.block_change h _ _ _ _ D T (ContinuousLinearMap.id ℝ _) hD hT
  have one : (IntersectionFundamental.mat (ContinuousLinearMap.id ℝ (E R.M.dim))).det = 1 := by
    change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E R.M.dim))).det = 1
    rw [LinearMap.toMatrix'_id,Matrix.det_one]
  intro zero
  rw [one,one_mul,zero,zero_mul] at change
  exact det change

/-- Data still to construct in the tube. Only hits on retained pieces are allowed.
No extension over a disk or self-transversality of the result is a field here. -/
structure Neck (l r : Sheet S R b h) (o : ι → Sheet S R b h)
    (u v : ℝ) (L T : P ≃ P) (j : ℕ) where
  f : C(P,Total b)
  N : Fin P.dim → P → E R.M.dim
  inside : range f ⊆ interiorLift b
  immersed : Immersion P R.M (baseMap f)
  framed : Framing f N
  oriented : ∀ x, chartSign S.u x * chartSign R.o (baseMap f x) *
    sign (block h (derivative f x)
      (LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
        ∑ k, (N k x i) • LinearMap.proj k))).det = 1
  left : ∀ x, S.radial x 0 ≤ u → f (L x) = l.lift x ∧ ∀ i, N i (L x) = l.N i x
  right : ∀ x, v ≤ S.radial x 0 → f (T x) = r.lift x ∧ ∀ i, N i (T x) = r.N i x
  cover : ∀ x, Hit f o x →
    x ∈ L '' {a | S.radial a 0 ≤ u} ∪ T '' {a | v ≤ S.radial a 0}
  A : BoundaryMotion l j
  B : BoundaryMotion r j
  outerL : Outer A (leftHalf P.dim) f N
  outerR : Outer B (rightHalf P.dim) f N
  seam : ∀ x y, leftHalf P.dim (S.rim x) = rightHalf P.dim (S.rim y) →
    A.H (1,x) = B.H (1,y) ∧ A.D (1,x) = B.D (1,y)

theorem Neck.finish [ConnectedSpace R.M] {u v : ℝ} {L T : P ≃ P} {j : ℕ}
    (D : Neck l r o u v L T j)
    (hs : SimpleFamily (family l r o)) (ht : TransverseFamily (family l r o))
    (hc : Clear l r o c) (cu : c < u) (vc : v < -c)
    (sl : ContMDiff P.model P.model ∞ L) (st : ContMDiff P.model P.model ∞ T)
    (hl : ExtensionAt l j) (hr : ExtensionAt r j) :
    ∃ z : Sheet S R b h, Join l.toCore r.toCore z.toCore ∧
      (∀ x, S.radial x 0 ≤ u → z.lift (L x) = l.lift x ∧ ∀ i, z.N i (L x) = l.N i x) ∧
      (∀ x, v ≤ S.radial x 0 → z.lift (T x) = r.lift x ∧ ∀ i, z.N i (T x) = r.N i x) ∧
      ∀ x, Hit z.lift o x →
        x ∈ L '' {a | |S.radial a 0| < c} ∪ T '' {a | |S.radial a 0| < c} := by
  have small := strict_coverage hc D.f L T (by
    intro x hx
    rcases D.cover x hx with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact .inl ⟨a,rfl,(D.left a ha).1⟩
    · exact .inr ⟨a,rfl,(D.right a ha).1⟩)
  obtain ⟨J,hJ⟩ := comesFrom_of_strict (l:=l) (r:=r) cu vc sl st
    (fun x h => (D.left x h).1) (fun x h => (D.right x h).1) small
  obtain ⟨e,he,hjoin,hext⟩ := join_motions hl hr D.A D.B D.outerL D.outerR D.seam
  have tr := transverse_of_comesFrom ht hJ D.immersed
  have sim := simple_of_comesFrom hs hJ
  let z : Sheet S R b h := ⟨e,by rw [he]; exact D.inside,by rw [he]; exact D.immersed,
    D.N,by rw [he]; exact D.framed,by rw [he]; exact D.oriented,
    hext,by rw [he]; exact tr,by rw [he]; exact sim⟩
  refine ⟨z,hjoin,?_,?_,?_⟩
  · change ∀ x, S.radial x 0 ≤ u → e.lift (L x) = l.lift x ∧ ∀ i, D.N i (L x) = l.N i x
    rw [he]; exact D.left
  · change ∀ x, v ≤ S.radial x 0 → e.lift (T x) = r.lift x ∧ ∀ i, D.N i (T x) = r.N i x
    rw [he]; exact D.right
  · rw [show z.lift = D.f from he]
    exact small

namespace Meridian.NeckModel

private theorem glue_deriv {x : ℝ} (hx : 0 < x) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt expNegInvGlue d x := by
  have h := ((hasDerivAt_id' x).inv hx.ne').neg.exp
  refine ⟨_,by simp; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hx)), h.congr_of_eventuallyEq ?_⟩
  filter_upwards [lt_mem_nhds hx] with t ht
  simp [expNegInvGlue,ht.not_ge]

theorem transition_deriv {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    0 < deriv Real.smoothTransition x := by
  obtain ⟨a,ha,da⟩ := glue_deriv hx
  obtain ⟨b,hb,db⟩ := glue_deriv (sub_pos.mpr hy)
  have de := db.comp x ((hasDerivAt_id' x).const_sub 1)
  have d := da.div (da.add de) (Real.smoothTransition.pos_denom x).ne'
  unfold Real.smoothTransition
  rw [show (fun x => expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x))) =
    expNegInvGlue / (expNegInvGlue + expNegInvGlue ∘ fun t => 1 - t) by rfl, d.deriv]
  apply div_pos _ (sq_pos_of_pos (Real.smoothTransition.pos_denom _))
  simp only [Pi.add_apply, Function.comp_apply]
  nlinarith [mul_pos ha (expNegInvGlue.pos_of_pos (sub_pos.mpr hy)),
    mul_pos hb (expNegInvGlue.pos_of_pos hx)]

/-- Axial parameter is constant near the two cuts at ±1/2. -/
def axis (t : ℝ) := Real.smoothTransition (2*t+1/2)

theorem axis_smooth : ContDiff ℝ ∞ axis :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 2*t+1/2))

theorem axis_left {t : ℝ} (ht : t ≤ -1/4) : axis t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem axis_right {t : ℝ} (ht : 1/4 ≤ t) : axis t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem axis_deriv {t : ℝ} (ha : -1/4 < t) (hb : t < 1/4) : 0 < deriv axis t := by
  have hd := (Real.smoothTransition.contDiff (n:=1)).differentiable (by simp) (2*t+1/2)
  have e := hd.hasDerivAt.comp t (((hasDerivAt_id' t).const_mul 2).add_const (1/2))
  change 0 < deriv (Real.smoothTransition ∘ (fun s : ℝ => 2*s+1/2)) t
  rw [e.deriv]
  exact mul_pos (transition_deriv (by linarith) (by linarith)) (by norm_num)

theorem axis_strict : StrictMonoOn axis (Icc (-1/4) (1/4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) axis_smooth.continuous.continuousOn
  rw [interior_Icc]
  exact fun _ ht => axis_deriv ht.1 ht.2


def weight (t : ℝ) := Real.smoothTransition (4*t+1/2)

def radiusSq (d t : ℝ) :=
  (1-weight t)*(1-((t+d)/(1+d*t))^2) + weight t*(1-((t-d)/(1-d*t))^2)

theorem radiusSq_left {t : ℝ} (ht : t < -1/8) (d : ℝ) :
    radiusSq d t = 1-((t+d)/(1+d*t))^2 := by
  have e : weight t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [radiusSq,e]

theorem radiusSq_right {t : ℝ} (ht : 1/8 < t) (d : ℝ) :
    radiusSq d t = 1-((t-d)/(1-d*t))^2 := by
  have e : weight t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [radiusSq,e]

theorem bounds {t d : ℝ} (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    0 < 1+d*t ∧ 0 < 1-d*t ∧ 0 < (t+d)/(1+d*t) ∧ (t+d)/(1+d*t) < 1 ∧
    -1 < (t-d)/(1-d*t) ∧ (t-d)/(1-d*t) < 0 := by
  obtain ⟨a,b⟩ := abs_le.mp ht
  have l : 0 < 1+d*t := by nlinarith
  have r : 0 < 1-d*t := by nlinarith
  refine ⟨l,r,div_pos (by linarith) l,?_,?_,div_neg_of_neg_of_pos (by linarith) r⟩
  · rw [div_lt_iff₀ l]; nlinarith
  · rw [lt_div_iff₀ r]; nlinarith

theorem radius_pos {t d : ℝ} (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    0 < radiusSq d t := by
  obtain ⟨_,_,a,b,c,e⟩ := bounds ht hd he
  have l : 0 < 1-((t+d)/(1+d*t))^2 := by nlinarith
  have r : 0 < 1-((t-d)/(1-d*t))^2 := by nlinarith
  have lo : 0 ≤ weight t := Real.smoothTransition.nonneg _
  have hi : weight t ≤ 1 := Real.smoothTransition.le_one _
  unfold radiusSq
  rcases lo.eq_or_lt with h|h
  · simpa [← h] using l
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hi) l.le) (mul_pos h r)

theorem radius_smooth {t d : ℝ} (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    ContDiffAt ℝ ∞ (radiusSq d) t := by
  obtain ⟨l,r,_⟩ := bounds ht hd he
  have cw : ContDiff ℝ ∞ weight :=
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 4*t+1/2))
  unfold radiusSq
  fun_prop (disch := first | exact l.ne' | exact r.ne')

theorem regular {t d : ℝ} (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    0 < deriv axis t ∨ deriv (radiusSq d) t ≠ 0 := by
  obtain ⟨l,r,a,b,c,e⟩ := bounds ht hd he
  have h : 0 < 1-d^2 := by nlinarith
  rcases le_or_gt t (-1/4) with hL|hL
  · right
    have eq : radiusSq d =ᶠ[𝓝 t] fun x => 1-((x+d)/(1+d*x))^2 := by
      filter_upwards [gt_mem_nhds (show t < -1/8 by linarith)] with x hx
      exact radiusSq_left hx d
    have D := ((hasDerivAt_id' t).add_const d).div
      (((hasDerivAt_id' t).const_mul d).const_add 1) l.ne'
    rw [eq.deriv_eq.trans ((D.pow 2).const_sub 1).deriv]
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) a.ne')
      (div_ne_zero (by nlinarith) (pow_ne_zero 2 l.ne')))
  rcases lt_or_ge t (1/4) with hR|hR
  · exact .inl (axis_deriv hL hR)
  right
  have eq : radiusSq d =ᶠ[𝓝 t] fun x => 1-((x-d)/(1-d*x))^2 := by
    filter_upwards [lt_mem_nhds (show 1/8 < t by linarith)] with x hx
    exact radiusSq_right hx d
  have D := ((hasDerivAt_id' t).sub_const d).div
    (((hasDerivAt_id' t).const_mul d).const_sub 1) r.ne'
  rw [eq.deriv_eq.trans ((D.pow 2).const_sub 1).deriv]
  simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) e.ne)
    (div_ne_zero (by nlinarith) (pow_ne_zero 2 r.ne')))

theorem injective {d : ℝ} (hd : 1/2 < d) (he : d < 1) :
    InjOn (fun t => (axis t,radiusSq d t)) (Icc (-1/2) (1/2)) := by
  have pd : |d| < 1 := by rw [abs_of_pos (by linarith)]; exact he
  have norm {t : ℝ} (ht : t ∈ Icc (-1/2 : ℝ) (1/2)) : |t| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  have small {t : ℝ} (ht : t ∈ Icc (-1/2 : ℝ) (1/2)) : |t| ≤ 1 :=
    (norm ht).trans (by norm_num)
  have ordered {s t : ℝ} (hs : s ∈ Icc (-1/2 : ℝ) (1/2))
      (ht : t ∈ Icc (-1/2 : ℝ) (1/2)) (lt : s < t) (a : axis s = axis t)
      (r : radiusSq d s = radiusSq d t) : False := by
    obtain ⟨_,_,ps,_,_,ns⟩ := bounds (norm hs) hd he
    obtain ⟨_,_,pt,_,_,nt⟩ := bounds (norm ht) hd he
    by_cases l : s ≤ -1/4
    · have z : Real.smoothTransition (2*t+1/2) = 0 := a.symm.trans (axis_left l)
      have tz := Real.smoothTransition.zero_iff_nonpos.mp z
      rw [radiusSq_left (by linarith),radiusSq_left (by linarith)] at r
      have strict := (shift_lt pd (small hs) (small ht)).mpr lt
      unfold shift at strict
      nlinarith
    by_cases b : 1/4 ≤ t
    · have z : Real.smoothTransition (2*s+1/2) = 1 := a.trans (axis_right b)
      have sz := Real.smoothTransition.eq_one_iff_one_le.mp z
      rw [radiusSq_right (by linarith),radiusSq_right (by linarith)] at r
      have strict := (shift_lt (show |-d| < 1 by rwa [abs_neg]) (small hs) (small ht)).mpr lt
      simp only [shift,neg_mul,← sub_eq_add_neg] at strict
      nlinarith
    exact (axis_strict ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ lt).ne a
  intro s hs t ht eq
  obtain ⟨a,r⟩ := Prod.mk.inj eq
  exact le_antisymm (le_of_not_gt fun h => ordered ht hs h a.symm r.symm)
    (le_of_not_gt fun h => ordered hs ht h a r)

theorem fixed_cuts (S : FramedSumSpec.Sphere P) {u : ℝ} (hu : 0 < u) (he : u < 1) :
    ∃ (d : ℝ) (L T : P ≃ P), 1/2 < d ∧ d < 1 ∧
      Latitude S L (shift (-d)) ∧ Latitude S T (shift d) ∧
      shift (-d) u = -1/2 ∧ shift d (-u) = 1/2 ∧
      (∀ x, S.radial (L x) = stretch (-d) (S.radial x)) ∧
      (∀ x, S.radial (T x) = stretch d (S.radial x)) := by
  let d := (2*u+1)/(2+u)
  have pos : 0 < 2+u := by linarith
  have lo : 1/2 < d := (lt_div_iff₀ pos).mpr (by linarith)
  have hi : d < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have hd : |d| < 1 := by rw [abs_of_pos (by linarith)]; exact hi
  have hn : |-d| < 1 := by rwa [abs_neg]
  have au : |u| ≤ 1 := by rw [abs_of_pos hu]; exact he.le
  obtain ⟨L,hL,eL⟩ := latitude_stretch S hn
  obtain ⟨T,hT,eT⟩ := latitude_stretch S hd
  refine ⟨d,L,T,lo,hi,hL,hT,?_,?_,eL,eT⟩
  · apply (div_eq_iff (den_pos hn au).ne').mpr
    unfold d
    field_simp
    ring
  · apply (div_eq_iff (den_pos hd (show |-u| ≤ 1 by rwa [abs_neg])).ne').mpr
    unfold d
    field_simp
    ring


/-- The squared radius tends to zero uniformly on the full joining belt. -/
theorem radius_bound {t d : ℝ} (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    radiusSq d t ≤ 4*(1-d^2) := by
  have sq (s : ℝ) (hs : |s| ≤ 1/2) : 1-((s+d)/(1+d*s))^2 ≤ 4*(1-d^2) := by
    have den : 1/2 ≤ 1+d*s := by nlinarith [(abs_le.mp hs).1]
    have pos : 0 < 1+d*s := by linarith
    rw [div_pow,sub_div' (pow_ne_zero 2 pos.ne'),div_le_iff₀ (sq_pos_of_pos pos)]
    have e : 1*(1+d*s)^2-(s+d)^2 = (1-d^2)*(1-s^2) := by ring
    rw [e,mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have a := sq t ht
  have b := sq (-t) (by rwa [abs_neg])
  rw [show -t+d = -(t-d) by ring,neg_div,neg_sq, mul_neg,← sub_eq_add_neg] at b
  have lo : 0 ≤ weight t := Real.smoothTransition.nonneg _
  have hi : weight t ≤ 1 := Real.smoothTransition.le_one _
  unfold radiusSq
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left b lo]

theorem choose_thin (S : FramedSumSpec.Sphere P) {x y : P}
    (hx : ∀ z, S.radial z 0 = 1 → z = x) (hy : ∀ z, S.radial z 0 = -1 → z = y)
    {U V : Set P} (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 y) {c ε : ℝ}
    (hc : 0 < c) (hc' : c < 1) (hε : 0 < ε) :
    ∃ (u d : ℝ) (L T : P ≃ P), c < u ∧ u < 1 ∧ 1/2 < d ∧ d < 1 ∧
      (∀ z, u ≤ S.radial z 0 → z ∈ U) ∧ (∀ z, S.radial z 0 ≤ -u → z ∈ V) ∧
      Latitude S L (shift (-d)) ∧ Latitude S T (shift d) ∧
      shift (-d) u = -1/2 ∧ shift d (-u) = 1/2 ∧
      (∀ x, S.radial (L x) = stretch (-d) (S.radial x)) ∧
      (∀ x, S.radial (T x) = stretch d (S.radial x)) ∧
      ∀ t : ℝ, |t| ≤ 1/2 → Real.sqrt (radiusSq d t) < ε := by
  obtain ⟨u,lo,hi,cu,cv⟩ := choose_caps hx hy hu hv
    (max_lt hc' (show 1-ε^2/8 < 1 by nlinarith))
  obtain ⟨cl,el⟩ := max_lt_iff.mp lo
  obtain ⟨d,L,T,hd,he,hL,hT,a,b,eL,eT⟩ := fixed_cuts S (hc.trans cl) hi
  refine ⟨u,d,L,T,cl,hi,hd,he,cu,cv,hL,hT,a,b,eL,eT,?_⟩
  intro t ht
  have du : u < d := by
    have den : 0 < 1+ -d*u := by nlinarith
    have e := (div_eq_iff den.ne').mp a
    nlinarith
  apply (Real.sqrt_lt (radius_pos ht hd he).le hε.le).mpr
  nlinarith [radius_bound ht hd he,sq_nonneg (1-d)]

end Meridian.NeckModel

namespace Meridian.NeckModel

variable {d t : ℝ}

def scale (d t : ℝ) := Real.sqrt (radiusSq d t / (1-t^2))
def radialSpeed (d t : ℝ) := (1-t^2)*deriv (scale d) t - t*scale d t
def speed (d t : ℝ) := Real.sqrt (radialSpeed d t ^ 2 + deriv axis t ^ 2)
def axialNormal (d t : ℝ) := -radialSpeed d t / speed d t
def lateralNormal (d t : ℝ) := deriv axis t / speed d t

theorem gap_pos (ht : |t| ≤ 1/2) : 0 < 1-t^2 := by
  nlinarith [sq_abs t,abs_nonneg t]

theorem scale_pos (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    0 < scale d t :=
  Real.sqrt_pos.2 (div_pos (radius_pos ht hd he) (gap_pos ht))

theorem scale_smooth (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    ContDiffAt ℝ ∞ (scale d) t :=
  ((radius_smooth ht hd he).div (by fun_prop : ContDiffAt ℝ ∞ (fun x : ℝ => 1-x^2) t)
    (gap_pos ht).ne').sqrt (div_pos (radius_pos ht hd he) (gap_pos ht)).ne'

theorem scale_sq (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    scale d t ^ 2 * (1-t^2) = radiusSq d t := by
  rw [scale,Real.sq_sqrt (div_pos (radius_pos ht hd he) (gap_pos ht)).le,
    div_mul_cancel₀ _ (gap_pos ht).ne']

theorem radius_deriv (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    deriv (radiusSq d) t = 2*scale d t * radialSpeed d t := by
  have eq : radiusSq d =ᶠ[𝓝 t] fun x => scale d x ^ 2 * (1-x^2) := by
    filter_upwards [(radius_smooth ht hd he).continuousAt.eventually (lt_mem_nhds
      (radius_pos ht hd he)),(show Continuous (fun s : ℝ => 1-s^2) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (gap_pos ht))] with s hs hp
    rw [scale,Real.sq_sqrt (div_pos hs hp).le,div_mul_cancel₀ _ hp.ne']
  have D := ((scale_smooth ht hd he).differentiableAt (by simp)).hasDerivAt
  rw [eq.deriv_eq.trans (((D.pow 2).mul (((hasDerivAt_id' t).pow 2).const_sub 1)).deriv)]
  simp only [Pi.pow_apply, radialSpeed]
  ring

theorem speed_pos (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    0 < speed d t := by
  apply Real.sqrt_pos.mpr
  rcases regular ht hd he with ha|hr
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ha)
  rw [radius_deriv ht hd he] at hr
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (right_ne_zero_of_mul hr)) (sq_nonneg _)

theorem normal_smooth (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    ContDiffAt ℝ ∞ (axialNormal d) t ∧ ContDiffAt ℝ ∞ (lateralNormal d) t := by
  have s := scale_smooth ht hd he
  have ds : ContDiffAt ℝ ∞ (deriv (scale d)) t := s.derivWithin (by simp)
  have da : ContDiffAt ℝ ∞ (deriv axis) t := axis_smooth.contDiffAt.derivWithin (by simp)
  have c : ContDiffAt ℝ ∞ (radialSpeed d) t := by unfold radialSpeed; fun_prop
  have sp := speed_pos ht hd he
  have hv : ContDiffAt ℝ ∞ (speed d) t :=
    ((c.pow 2).add (da.pow 2)).sqrt (Real.sqrt_pos.mp sp).ne'
  exact ⟨c.neg.div hv sp.ne',da.div hv sp.ne'⟩

theorem normal_det (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    0 < deriv axis t * (lateralNormal d t * (1-t^2)) - axialNormal d t * radialSpeed d t := by
  have sp := speed_pos ht hd he
  unfold lateralNormal axialNormal
  field_simp
  rcases regular ht hd he with ha|hr
  · nlinarith [mul_pos (sq_pos_of_pos ha) (gap_pos ht),sq_nonneg (radialSpeed d t)]
  rw [radius_deriv ht hd he] at hr
  nlinarith [sq_pos_of_ne_zero (right_ne_zero_of_mul hr),
    mul_nonneg (sq_nonneg (deriv axis t)) (gap_pos ht).le]

theorem stretch_scale {a : ℝ} (ht : |t| ≤ 1/2) (ha : |a| < 1)
    (eq : radiusSq d t = 1 - shift a t ^ 2) :
    scale d t = Real.sqrt (1-a^2)/(1+a*t) := by
  have pos := den_pos ha (ht.trans (by norm_num))
  have pa : 0 < 1-a^2 := by nlinarith [sq_abs a,abs_nonneg a]
  have gap := gap_pos ht
  have e : radiusSq d t / (1-t^2) = (Real.sqrt (1-a^2)/(1+a*t))^2 := by
    rw [eq,div_pow,Real.sq_sqrt pa.le,shift,div_pow,sub_div' (pow_ne_zero 2 pos.ne')]
    field_simp
    ring
  rw [scale,e,Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) pos.le)]

private theorem radius_sign (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1)
    {a : ℝ} (ha : |a| < 1) (eq : radiusSq d =ᶠ[𝓝 t] fun x => 1-shift a x ^ 2) :
    ∃ p : ℝ, 0 < p ∧ radialSpeed d t = -shift a t * p := by
  have pos := den_pos ha (ht.trans (by norm_num))
  have pa : 0 < 1-a^2 := by nlinarith [sq_abs a,abs_nonneg a]
  have D := ((hasDerivAt_id' t).add_const a).div
    (((hasDerivAt_id' t).const_mul a).const_add 1) pos.ne'
  have e := eq.deriv_eq.trans ((D.pow 2).const_sub 1).deriv
  rw [radius_deriv ht hd he] at e
  simp only [Pi.div_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul] at e
  have sp := scale_pos ht hd he
  refine ⟨((1-a^2)/(1+a*t)^2)/scale d t,by positivity,?_⟩
  rw [← mul_div_assoc,eq_div_iff sp.ne',shift]
  rw [show 1-a^2 = (1+a*t)-(t+a)*a by ring]
  linarith

theorem collar_left (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) (hl : t < -1/4) :
    axis t = 0 ∧ scale d t = Real.sqrt (1-d^2)/(1+d*t) ∧
    axialNormal d t = 1 ∧ lateralNormal d t = 0 := by
  have ha : |d| < 1 := by rw [abs_of_pos (by linarith)]; exact he
  have eq : radiusSq d =ᶠ[𝓝 t] fun x => 1-shift d x ^ 2 := by
    filter_upwards [gt_mem_nhds (show t < -1/8 by linarith)] with x hx
    exact radiusSq_left hx d
  have ea : axis =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hl] with x hx using axis_left hx.le
  have da : deriv axis t = 0 := by rw [ea.deriv_eq,deriv_const']
  obtain ⟨p,hp,ep⟩ := radius_sign ht hd he ha eq
  have neg : radialSpeed d t < 0 := ep.trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (bounds ht hd he).2.2.1) hp)
  refine ⟨ea.self_of_nhds,stretch_scale ht ha eq.self_of_nhds,?_⟩
  simp [axialNormal,lateralNormal,speed,da,Real.sqrt_sq_eq_abs,abs_of_neg neg,neg.ne]

theorem collar_right (ht : |t| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) (hr : 1/4 < t) :
    axis t = 1 ∧ scale d t = Real.sqrt (1-d^2)/(1-d*t) ∧
    axialNormal d t = -1 ∧ lateralNormal d t = 0 := by
  have ha : |-d| < 1 := by rw [abs_neg,abs_of_pos (by linarith)]; exact he
  have eq : radiusSq d =ᶠ[𝓝 t] fun x => 1-shift (-d) x ^ 2 := by
    filter_upwards [lt_mem_nhds (show 1/8 < t by linarith)] with x hx
    simpa only [shift,neg_mul,← sub_eq_add_neg] using radiusSq_right hx d
  have ea : axis =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hr] with x hx using axis_right hx.le
  have da : deriv axis t = 0 := by rw [ea.deriv_eq,deriv_const']
  obtain ⟨p,hp,ep⟩ := radius_sign ht hd he ha eq
  have hn : shift (-d) t < 0 := by
    simpa only [shift,neg_mul,← sub_eq_add_neg] using (bounds ht hd he).2.2.2.2.2
  have pos : 0 < radialSpeed d t := ep.symm ▸ mul_pos (neg_pos.mpr hn) hp
  refine ⟨ea.self_of_nhds,?_,?_⟩
  · simpa only [neg_sq,neg_mul,← sub_eq_add_neg] using stretch_scale ht ha eq.self_of_nhds
  simp [axialNormal,lateralNormal,speed,da,Real.sqrt_sq_eq_abs,abs_of_pos pos,pos.ne']

def model (d : ℝ) (x : E (k+1)) : TubePoint k :=
  (axis (x 0),scale d (x 0) • tail k x,0)

def normal (d : ℝ) (x : E (k+1)) (p : ℝ × E (k-1)) : TubePoint k :=
  (axialNormal d (x 0) * p.1,(lateralNormal d (x 0)*p.1) • tail k x,p.2)

theorem model_smooth {x : E (k+1)} (ht : |x 0| ≤ 1/2) (hd : 1/2 < d) (he : d < 1) :
    ContDiffAt ℝ ∞ (model d) x := by
  have cf := (contDiff_apply ℝ (fun _ : Fin (k+1) => ℝ) 0 (n:=∞)).contDiffAt (x:=x)
  exact (axis_smooth.contDiffAt.comp x cf).prodMk
    (((scale_smooth ht hd he).comp x cf |>.smul (tail k).contDiff.contDiffAt).prodMk contDiffAt_const)

theorem normal_smoothAt {x : E (k+1)} (ht : |x 0| ≤ 1/2) (hd : 1/2 < d) (he : d < 1)
    (p : ℝ × E (k-1)) :
    ContDiffAt ℝ ∞ (fun y => normal d y p) x := by
  have cf := (contDiff_apply ℝ (fun _ : Fin (k+1) => ℝ) 0 (n:=∞)).contDiffAt (x:=x)
  obtain ⟨u,v⟩ := normal_smooth ht hd he
  unfold normal
  have p1 : ContDiffAt ℝ ∞ (fun _ : E (k+1) => p.1) x := contDiffAt_const
  have p2 : ContDiffAt ℝ ∞ (fun _ : E (k+1) => p.2) x := contDiffAt_const
  exact ((u.comp x cf).mul p1).prodMk
    ((((v.comp x cf).mul p1).smul (tail k).contDiff.contDiffAt).prodMk p2)

theorem model_deriv {x : E (k+1)} (ht : |x 0| ≤ 1/2) (hd : 1/2 < d) (he : d < 1)
    (w : E (k+1)) :
    fderiv ℝ (model d) x w =
      (deriv axis (x 0) * w 0,
       scale d (x 0) • tail k w + (deriv (scale d) (x 0) * w 0) • tail k x,0) := by
  let L : E (k+1) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have da := ((axis_smooth.differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt x
    L.hasFDerivAt)
  have ds := (((scale_smooth ht hd he).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt x
    L.hasFDerivAt)
  have D := da.prodMk ((ds.smul (tail k).hasFDerivAt).prodMk
    (hasFDerivAt_const (𝕜:=ℝ) (0 : E (k-1)) x))
  have e := D.fderiv
  unfold model
  rw [show fderiv ℝ (fun x : E (k+1) => (axis (x 0),scale d (x 0) • tail k x,(0 : E (k-1)))) x =
    _ from e]
  simp [L,mul_comm,add_comm]

theorem model_sq {x : E (k+1)} (hx : ∑ i, x i ^ 2 = 1) (ht : |x 0| ≤ 1/2)
    (hd : 1/2 < d) (he : d < 1) :
    ∑ i, ((model d x).2.1 i)^2 = radiusSq d (x 0) := by
  simp only [model,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,tail_sq hx]
  exact scale_sq ht hd he

theorem model_inj {x y : E (k+1)} (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1)
    (tx : |x 0| ≤ 1/2) (ty : |y 0| ≤ 1/2) (hd : 1/2 < d) (he : d < 1)
    (eq : model d x = model d y) : x = y := by
  have r : radiusSq d (x 0) = radiusSq d (y 0) := by
    rw [← model_sq hx tx hd he,← model_sq hy ty hd he,eq]
  have e : x 0 = y 0 := injective hd he (by simpa only [mem_Icc,neg_div] using abs_le.mp tx : x 0 ∈ Icc (-1/2) (1/2))
    (by simpa only [mem_Icc,neg_div] using abs_le.mp ty : y 0 ∈ Icc (-1/2) (1/2)) (Prod.ext (show axis (x 0) = axis (y 0) from congrArg Prod.fst eq) r)
  have et : scale d (x 0) • tail k x = scale d (y 0) • tail k y := congrArg (fun u => u.2.1) eq
  rw [e] at et
  have tt := smul_right_injective _ (scale_pos ty hd he).ne' et
  funext i
  exact Fin.cases e (fun j => congrFun tt j) i

private theorem solve_pair {a b c e u v : ℝ} (h : 0 < a*e-b*c)
    (hx : a*u+b*v = 0) (hy : c*u+e*v = 0) : u = 0 ∧ v = 0 := by
  constructor <;> apply (mul_eq_zero.mp (show (a*e-b*c)*_ = 0 from ?_)).resolve_left h.ne'
  · linear_combination e*hx-b*hy
  · linear_combination a*hy-c*hx

theorem model_kernel {x w : E (k+1)} (hx : ∑ i, x i ^ 2 = 1) (ht : |x 0| ≤ 1/2)
    (hd : 1/2 < d) (he : d < 1) (hw : ∑ i, x i * w i = 0) (p : ℝ × E (k-1))
    (eq : fderiv ℝ (model d) x w + normal d x p = 0) : w = 0 ∧ p = 0 := by
  rw [model_deriv ht hd he] at eq
  have a : deriv axis (x 0) * w 0 + axialNormal d (x 0) * p.1 = 0 := congrArg Prod.fst eq
  have b : scale d (x 0) • tail k w + (deriv (scale d) (x 0) * w 0) • tail k x +
      (lateralNormal d (x 0) * p.1) • tail k x = 0 := congrArg (fun u : TubePoint k => u.2.1) eq
  have c : (0 : E (k-1)) + p.2 = 0 := congrArg (fun u : TubePoint k => u.2.2) eq
  rw [Fin.sum_univ_succ] at hw
  have pw : ∑ i, tail k x i * tail k w i = -(x 0*w 0) := by
    simp only [tail_apply]
    linarith
  let dot := fun v : E k => ∑ i, tail k x i * v i
  have sm (u : ℝ) (v : E k) : dot (u • v) = u * dot v := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have add (v z : E k) : dot (v+z) = dot v + dot z := by
    simp [dot,mul_add,Finset.sum_add_distrib]
  have ex : dot (tail k x) = 1-(x 0)^2 := by
    simpa only [dot,← pow_two] using tail_sq hx
  have ey : dot (tail k w) = -(x 0*w 0) := pw
  have db := congrArg dot b
  rw [add,add,sm,sm,sm,ex,ey,show dot 0 = 0 by simp [dot]] at db
  have de : radialSpeed d (x 0) * w 0 + lateralNormal d (x 0) * (1-x 0^2)*p.1 = 0 := by
    unfold radialSpeed
    linear_combination db
  obtain ⟨u,v⟩ := solve_pair (normal_det ht hd he) a de
  simp only [u,v,mul_zero,zero_smul,add_zero] at b
  have z : tail k w = 0 := (smul_eq_zero.mp b).resolve_left (scale_pos ht hd he).ne'
  refine ⟨?_,Prod.ext v (by simpa using c)⟩
  funext i
  exact Fin.cases u (fun j => congrFun z j) i


def normalMap (d : ℝ) (x : E (k+1)) : (ℝ × E (k-1)) →ₗ[ℝ] TubePoint k where
  toFun := normal d x
  map_add' a b := by simp [normal,mul_add,add_smul]
  map_smul' a b := by simp [normal,mul_smul,mul_left_comm]

def columns {m : ℕ} (d : ℝ) (x : E (k+1)) (J : E k ≃ₗ[ℝ] ℝ × E (k-1))
    (B : TubePoint k →L[ℝ] E m) : E k →ₗ[ℝ] E m :=
  B.toLinearMap.comp ((normalMap d x).comp J.toLinearMap)

theorem sum_columns {m : ℕ} (V : E k →ₗ[ℝ] E m) (p : E k) :
    ∑ i, p i • V (Pi.single i (1 : ℝ)) = V p := by
  simp only [← map_smul,← map_sum]
  congr 1
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem chart_frame {m : ℕ} (h : k+k=m)
    {x : E (k+1)} (hx : ∑ i, x i ^ 2 = 1) (ht : |x 0| ≤ 1/2)
    (hd : 1/2 < d) (he : d < 1)
    (D : E k →L[ℝ] E (k+1)) (hi : Function.Injective D)
    (perp : ∀ w, ∑ i, x i * D w i = 0) (J : E k ≃ₗ[ℝ] ℝ × E (k-1))
    (B : TubePoint k →L[ℝ] E m) (hb : Function.Injective B) :
    Function.Bijective (fun z : E k × E k =>
      B (fderiv ℝ (model d) x (D z.1)) + ∑ i, z.2 i • columns d x J B (Pi.single i (1:ℝ))) := by
  simp only [sum_columns]
  let U := (B.comp ((fderiv ℝ (model d) x).comp D)).toLinearMap.coprod (columns d x J B)
  change Function.Bijective U
  have inj : Function.Injective U := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro z hz
    change B (fderiv ℝ (model d) x (D z.1)) + B (normal d x (J z.2)) = 0 at hz
    rw [← map_add,← map_zero B] at hz
    obtain ⟨a,b⟩ := model_kernel hx ht hd he (perp z.1) (J z.2) (hb hz)
    exact show z = 0 from Prod.ext (hi (a.trans (map_zero D).symm))
      (J.injective (b.trans (map_zero J).symm))
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := U) (by simp [Module.finrank_prod,E,h])).mp inj⟩

end Meridian.NeckModel
theorem tangent_perp (S : FramedSumSpec.Sphere P) (x : P) (w : Tangent P x) :
    ∑ i, S.radial x i * NormalSpec.derivative P S.radial x w i = 0 := by
  let a := extChartAt P.model x
  let F := S.radial ∘ a.symm
  have hi : P.model.IsInteriorPoint x := by
    apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ P.model.boundary P
    simp [S.closed.2]
  have nh := range_mem_nhds_isInteriorPoint hi
  have cf : ContDiffAt ℝ ∞ F (a x) :=
    ((S.smooth _).comp _ ((contMDiffWithinAt_extChartAt_symm_range_self x).contMDiffAt nh)).contDiffAt
  have eq := ((S.smooth x).mdifferentiableAt (by simp)).mfderiv_abuse
  rw [fderivWithin_of_mem_nhds nh] at eq
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp] at eq
  have e : F (a x) = S.radial x := by
    unfold F
    rw [Function.comp_apply,a.left_inv (mem_extChartAt_source x)]
  let L (i : Fin (P.dim+1)) := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (P.dim+1) => ℝ) i
  have d (i) := ((L i).hasFDerivAt.comp (a x) (cf.differentiableAt (by simp)).hasFDerivAt).pow 2
  have ds := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => d i)
  have unit : (fun z => ∑ i, ((L i ∘ F) z)^2) = fun _ => (1:ℝ) := by
    funext z
    have h : F z ∈ Set.range S.radial := Set.mem_range_self _
    rw [S.onto] at h
    exact h
  rw [unit] at ds
  have hz := ds.unique (hasFDerivAt_const (1:ℝ) (a x))
  have hz' := DFunLike.congr_fun hz (show E P.dim from w)
  simp only [sum_apply, smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,Function.comp_apply,e,L,ContinuousLinearMap.proj_apply,
    zero_apply, Nat.reduceSub,pow_one,two_smul,add_mul,
    Finset.sum_add_distrib] at hz'
  change ∑ i, S.radial x i * mfderiv P.model 𝓘(ℝ,E (P.dim+1)) S.radial x w i = 0
  rw [eq]
  change ∑ i, S.radial x i * fderiv ℝ F (a x) (show E P.dim from w) i = 0
  linarith


section LocalFrame
variable {M : Space}

structure FramedAt (P M : Space) (f : P → M) (N : Fin P.dim → P → E M.dim) (x : P) : Prop where
  smooth : ContMDiffAt P.model M.model ∞ f x
  columns : ∀ i, ContMDiffAt P.model (M.model.prod 𝓘(ℝ,E M.dim)) ∞
    (fun y => (⟨f y,N i y⟩ : TangentBundle M.model M)) x
  basis : Function.Bijective (fun z : E P.dim × E P.dim =>
    @id (E M.dim) (mfderiv P.model M.model f x z.1) + ∑ i, z.2 i • N i x)

theorem FramedAt.congr {f g : P → M} {N V : Fin P.dim → P → E M.dim} {x : P}
    (hf : FramedAt P M f N x) (eq : ∀ᶠ y in 𝓝 x, g y = f y ∧ ∀ i, V i y = N i y) :
    FramedAt P M g V x := by
  have e : g =ᶠ[𝓝 x] f := eq.mono fun _ h => h.1
  refine ⟨hf.smooth.congr_of_eventuallyEq e,fun i => (hf.columns i).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [eq] with y hy
    rw [hy.1,hy.2]
  · simp only [e.mfderiv_eq,eq.self_of_nhds.2]
    exact hf.basis

theorem FramedAt.injective {f : P → M} {N : Fin P.dim → P → E M.dim} {x : P}
    (hf : FramedAt P M f N x) : Function.Injective (mfderiv P.model M.model f x) := by
  intro v w eq
  have same : (v,(0 : E P.dim)) = (w,0) := hf.basis.1 (by dsimp only; rw [eq])
  exact congrArg Prod.fst same

theorem FramedAt.pull (a : Sheet S R b h) (e : P ≃ P)
    (se : ContMDiff P.model P.model ∞ e) (si : ContMDiff P.model P.model ∞ e.symm) (x : P) :
    FramedAt P R.M (baseMap a.lift ∘ e) (fun i => a.N i ∘ e) x := by
  refine ⟨(a.immersed.1.comp se) x,fun i => ((a.framed.1 i).comp se) x,?_⟩
  let D : E P.dim →L[ℝ] E P.dim := mfderiv P.model P.model e x
  have inj : Function.Injective D := by
    have inv := mfderiv_comp x ((si (e x)).mdifferentiableAt (by simp))
      ((se x).mdifferentiableAt (by simp))
    rw [show (e.symm : P → P) ∘ e = id from funext e.symm_apply_apply,mfderiv_id] at inv
    intro u v ev
    have iu := DFunLike.congr_fun inv u
    have iv := DFunLike.congr_fun inv v
    exact iu.trans ((congrArg (mfderiv P.model P.model e.symm (e x)) ev).trans iv.symm)
  have bij : Function.Bijective D :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp inj⟩
  rw [mfderiv_comp x ((a.immersed.1 _).mdifferentiableAt (by simp))
    ((se x).mdifferentiableAt (by simp))]
  exact (a.framed.2 (e x)).comp (Function.Bijective.prodMap bij
    (Function.bijective_id (α := E P.dim)))

theorem eval_velocity {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → M}
    {p v : P → V} {x : P} (hg : ContMDiffAt 𝓘(ℝ,V) M.model ∞ g (p x))
    (hp : ContMDiffAt P.model 𝓘(ℝ,V) ∞ p x) (hv : ContMDiffAt P.model 𝓘(ℝ,V) ∞ v x) :
    ContMDiffAt P.model (M.model.prod 𝓘(ℝ,E M.dim)) ∞
      (fun y => (⟨g (p y),mfderiv 𝓘(ℝ,V) M.model g (p y) (v y)⟩ : TangentBundle M.model M)) x := by
  let u := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V)).symm
  have c : ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,V)) (𝓘(ℝ,V).prod 𝓘(ℝ,V)) ∞
      (fun z : V × V => u z) := by
    refine contMDiff_iff.2 ⟨u.continuous,fun a b => ?_⟩
    apply contDiffOn_id.congr
    simp [u,mfld_simps,Bundle.TotalSpace.toProd,PartialEquiv.prod]
    intro a b
    rfl
  exact (hg.contMDiffAt_tangentMap (X := u (p x,v x)) (m:=∞) (by simp)).comp x
    ((c _).comp x (hp.prodMk hv))

end LocalFrame

namespace Meridian.NeckModel
variable {M : Space} {d : ℝ}

def tubeNormal (S : FramedSumSpec.Sphere P) (d : ℝ)
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) (g : TubePoint P.dim → M)
    (i : Fin P.dim) (x : P) : E M.dim :=
  columns d (S.radial x) J (mfderiv 𝓘(ℝ,TubePoint P.dim) M.model g (model d (S.radial x)))
    (Pi.single i 1)

theorem frame_at (S : FramedSumSpec.Sphere P) (dim : P.dim+P.dim=M.dim)
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) (g : TubePoint P.dim → M)
    {x : P} (ht : |S.radial x 0| ≤ 1/2) (hd : 1/2 < d) (he : d < 1)
    (sm : ContMDiffAt 𝓘(ℝ,TubePoint P.dim) M.model ∞ g (model d (S.radial x)))
    (inj : Function.Injective (mfderiv 𝓘(ℝ,TubePoint P.dim) M.model g (model d (S.radial x)))) :
    FramedAt P M (g ∘ model d ∘ S.radial) (tubeNormal S d J g) x := by
  have s := (model_smooth ht hd he).contMDiffAt
  have p := s.comp x (S.smooth x)
  refine ⟨sm.comp x p,?_,?_⟩
  · intro i
    exact eval_velocity (p:=model d ∘ S.radial)
      (v:=(fun y => normal d y (J (Pi.single i 1))) ∘ S.radial) sm p
      ((normal_smoothAt ht hd he _).contMDiffAt.comp x (S.smooth x))
  · have unit : S.radial x ∈ range S.radial := mem_range_self x
    rw [S.onto] at unit
    rw [mfderiv_comp x (sm.mdifferentiableAt (by simp)) (p.mdifferentiableAt (by simp)),
      mfderiv_comp x (s.mdifferentiableAt (by simp)) ((S.smooth x).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact chart_frame dim unit ht hd he _ (S.regular x) (tangent_perp S x) J _ inj

end Meridian.NeckModel

open Meridian.NeckModel

namespace Meridian
open FramedBinarySpec
variable {d u ε : ℝ} {L T : P ≃ P}

structure Cuts (S : FramedSumSpec.Sphere P) (ε u d : ℝ) (L T : P ≃ P) : Prop where
  lo : 1/2 < d
  hi : d < 1
  left : Latitude S L (shift (-d))
  right : Latitude S T (shift d)
  cutL : shift (-d) u = -1/2
  cutR : shift d (-u) = 1/2
  radL : ∀ x, S.radial (L x) = stretch (-d) (S.radial x)
  radR : ∀ x, S.radial (T x) = stretch d (S.radial x)
  thin : ∀ t : ℝ, |t| ≤ 1/2 → Real.sqrt (radiusSq d t) < ε
  pos : 0 < u
  lt : u < 1

theorem choose_cuts (S : FramedSumSpec.Sphere P) {c : ℝ} (hc : 0 < c)
    (hc' : c < 1) (hε : 0 < ε) :
    ∃ (u d : ℝ) (L T : P ≃ P), c < u ∧ Cuts S ε u d L T := by
  obtain ⟨x,_,ux⟩ := pole S 1 (by norm_num)
  obtain ⟨y,_,uy⟩ := pole S (-1) (by norm_num)
  obtain ⟨u,d,L,T,a,b,h,i,_,_,r,s,t,v,l,m,n⟩ := choose_thin S ux uy univ_mem univ_mem hc hc' hε
  exact ⟨u,d,L,T,a,h,i,r,s,t,v,l,m,n,hc.trans a,b⟩

namespace Cuts
variable (C : Cuts S ε u d L T)
include C

theorem invL (x : P) : S.radial (L.symm x) = stretch d (S.radial x) := by
  have h := C.radL (L.symm x)
  rw [L.apply_symm_apply] at h
  rw [h]
  simpa only [neg_neg] using (stretch_inv (show |-d| < 1 by
    rw [abs_neg,abs_of_pos (by linarith [C.lo])]; exact C.hi) _ (abs_le.mpr (latitude_bounds S (L.symm x)))).symm

theorem invR (x : P) : S.radial (T.symm x) = stretch (-d) (S.radial x) := by
  have h := C.radR (T.symm x)
  rw [T.apply_symm_apply] at h
  rw [h,stretch_inv (show |d| < 1 by rw [abs_of_pos (by linarith [C.lo])]; exact C.hi)
    _ (abs_le.mpr (latitude_bounds S (T.symm x)))]

theorem left_iff (x : P) : S.radial (L x) 0 ≤ -1/2 ↔ S.radial x 0 ≤ u := by
  rw [C.left.2.2.2.2.2.2,C.cutL.symm,← not_lt,← not_lt (a:=u)]
  exact not_congr (shift_lt (by rw [abs_neg,abs_of_pos (by linarith [C.lo])]; exact C.hi)
    (by rw [abs_of_pos C.pos]; exact C.lt.le) (abs_le.mpr (latitude_bounds S x)))

theorem right_iff (x : P) : 1/2 ≤ S.radial (T x) 0 ↔ -u ≤ S.radial x 0 := by
  rw [C.right.2.2.2.2.2.2,C.cutR.symm,← not_lt,← not_lt (b:=-u)]
  exact not_congr (shift_lt (by rw [abs_of_pos (by linarith [C.lo])]; exact C.hi)
    (abs_le.mpr (latitude_bounds S x)) (by rw [abs_neg,abs_of_pos C.pos]; exact C.lt.le))

theorem endL {x : P} (ht : |S.radial x 0| ≤ 1/2) (hl : S.radial x 0 ≤ -1/4) :
    model d (S.radial x) = atEnd 0 (S.radial (L.symm x)) ∧ 0 < S.radial (L.symm x) 0 := by
  have eq := stretch_scale ht (show |d| < 1 by rw [abs_of_pos (by linarith [C.lo])]; exact C.hi)
    (show radiusSq d (S.radial x 0) = 1-shift d (S.radial x 0)^2 from
      radiusSq_left (by linarith) d)
  rw [C.invL]
  constructor
  · refine Prod.ext (axis_left hl) (Prod.ext ?_ rfl)
    funext i
    simp [model,atEnd,tail_apply,stretch,eq,div_mul_eq_mul_div]
  · exact (bounds ht C.lo C.hi).2.2.1

theorem endR {x : P} (ht : |S.radial x 0| ≤ 1/2) (hr : 1/4 ≤ S.radial x 0) :
    model d (S.radial x) = atEnd 1 (S.radial (T.symm x)) ∧ S.radial (T.symm x) 0 < 0 := by
  have eq := stretch_scale ht (show |-d| < 1 by rw [abs_neg,abs_of_pos (by linarith [C.lo])]; exact C.hi)
    (show radiusSq d (S.radial x 0) = 1-shift (-d) (S.radial x 0)^2 by
      simpa only [shift,neg_mul,← sub_eq_add_neg] using
        radiusSq_right (show 1/8 < S.radial x 0 by linarith) d)
  rw [C.invR]
  constructor
  · refine Prod.ext (axis_right hr) (Prod.ext ?_ rfl)
    funext i
    simp [model,atEnd,tail_apply,stretch,eq,div_mul_eq_mul_div]
  · change shift (-d) (S.radial x 0) < 0
    simpa only [shift,neg_mul,← sub_eq_add_neg] using (bounds ht C.lo C.hi).2.2.2.2.2

theorem mem {x : P} (ht : |S.radial x 0| ≤ 1/2) :
    model d (S.radial x) ∈ Cylinder P.dim ε := by
  have h := C.thin _ ht
  have pos := (Real.sqrt_nonneg _).trans_lt h
  refine ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,by simpa [model]⟩
  rw [pi_norm_lt_iff pos]
  intro i
  rw [Real.norm_eq_abs]
  apply lt_of_le_of_lt _ h
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [← model_sq (unit S x) ht C.lo C.hi]
  exact Finset.single_le_sum (f:=fun j => ((model d (S.radial x)).2.1 j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Cuts
end Meridian

namespace Meridian
open Cuts
variable {d u ε : ℝ} {L T : P ≃ P} {ι : Type}
  {l r : Sheet S R b h} {o : ι → Sheet S R b h}

namespace Tube
variable (B : Tube l r o ε) (C : Cuts S ε u d L T)

abbrev Values (P : Space) (R : NormalMapSpec.Representative m A) (b : R.M) :=
  Total b × (Fin P.dim → E R.M.dim)

def original (a : Sheet S R b h) (x : P) : Values P R b := (a.lift x,fun i => a.N i x)

def band (B : Tube l r o ε) (d : ℝ) (x : P) : Values P R b :=
  (B.G (model d (S.radial x)),fun i => tubeNormal S d B.J (down ∘ B.G) i x)

def splice (B : Tube l r o ε) (d : ℝ) (L T : P ≃ P) (x : P) : Values P R b :=
  if S.radial x 0 ≤ -1/2 then original l (L.symm x)
  else if 1/2 ≤ S.radial x 0 then original r (T.symm x)
  else B.band d x

theorem splice_left {x : P} (hl : S.radial x 0 ≤ -1/2) :
    B.splice d L T x = original l (L.symm x) := ite_eq_left hl

theorem splice_right {x : P} (hr : 1/2 ≤ S.radial x 0) :
    B.splice d L T x = original r (T.symm x) := by
  rw [splice,ite_eq_right (by linarith),ite_eq_left hr]

theorem splice_mid {x : P} (hl : -1/2 < S.radial x 0) (hr : S.radial x 0 < 1/2) :
    B.splice d L T x = B.band d x := by rw [splice,ite_eq_right hl.not_ge,ite_eq_right hr.not_ge]

include C

theorem collarL {x : P} (ht : |S.radial x 0| ≤ 1/2) (hl : S.radial x 0 < -1/4) :
    B.band d x = original l (L.symm x) := by
  obtain ⟨e,sg⟩ := C.endL ht hl.le
  obtain ⟨le,ln⟩ := B.left (L.symm x) (by simpa using sg) (e ▸ C.mem ht)
  obtain ⟨_,_,a,b'⟩ := collar_left ht C.lo C.hi hl
  refine Prod.ext ((congrArg B.G e).trans le) ?_
  funext i
  change pushColumn (R:=R) B.G (model d (S.radial x))
    (normal d (S.radial x) (B.J (Pi.single i 1))) = _
  rw [e,show normal d (S.radial x) (B.J (Pi.single i 1)) =
    firstColumn 1 (B.J (Pi.single i 1)) by simp [normal,a,b',firstColumn]]
  exact ln i

theorem collarR {x : P} (ht : |S.radial x 0| ≤ 1/2) (hr : 1/4 < S.radial x 0) :
    B.band d x = original r (T.symm x) := by
  obtain ⟨e,sg⟩ := C.endR ht hr.le
  obtain ⟨le,ln⟩ := B.right (T.symm x) (by simpa using sg) (e ▸ C.mem ht)
  obtain ⟨_,_,a,b'⟩ := collar_right ht C.lo C.hi hr
  refine Prod.ext ((congrArg B.G e).trans le) ?_
  funext i
  change pushColumn (R:=R) B.G (model d (S.radial x))
    (normal d (S.radial x) (B.J (Pi.single i 1))) = _
  rw [e,show normal d (S.radial x) (B.J (Pi.single i 1)) =
    firstColumn (-1) (B.J (Pi.single i 1)) by simp [normal,a,b',firstColumn]]
  exact ln i

theorem local_splice (x : P) :
    (B.splice d L T =ᶠ[𝓝 x] original l ∘ L.symm) ∨
    (B.splice d L T =ᶠ[𝓝 x] original r ∘ T.symm) ∨
    (|S.radial x 0| ≤ 1/2 ∧ B.splice d L T =ᶠ[𝓝 x] B.band d) := by
  have ct : ContinuousAt (fun x => S.radial x 0) x :=
    ((continuous_apply _).comp S.smooth.continuous).continuousAt
  by_cases hl : S.radial x 0 ≤ -1/2
  · left
    filter_upwards [ct.eventually (gt_mem_nhds (show S.radial x 0 < -1/4 by linarith))]
      with y (h : S.radial y 0 < -1/4)
    by_cases a : S.radial y 0 ≤ -1/2
    · exact B.splice_left a
    exact (B.splice_mid (not_le.mp a) (by linarith)).trans
      (B.collarL C (abs_le.mpr ⟨by linarith,by linarith⟩) h)
  by_cases hr : 1/2 ≤ S.radial x 0
  · right; left
    filter_upwards [ct.eventually (lt_mem_nhds (show 1/4 < S.radial x 0 by linarith))]
      with y (h : 1/4 < S.radial y 0)
    by_cases a : 1/2 ≤ S.radial y 0
    · exact B.splice_right a
    exact (B.splice_mid (by linarith) (not_le.mp a)).trans
      (B.collarR C (abs_le.mpr ⟨by linarith,by linarith⟩) h)
  refine .inr (.inr ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩)
  filter_upwards [ct.eventually (lt_mem_nhds (not_le.mp hl)),
    ct.eventually (gt_mem_nhds (not_le.mp hr))] with y a b'
  exact B.splice_mid a b'

def source (B : Tube l r o ε) (C : Cuts S ε u d L T) : C(P,Total b) where
  toFun x := (B.splice d L T x).1
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases B.local_splice C x with e|e|⟨ht,e⟩
    · exact (l.lift.continuous.comp C.left.2.1.continuous).continuousAt.congr
        (e.symm.fun_comp Prod.fst)
    · exact (r.lift.continuous.comp C.right.2.1.continuous).continuousAt.congr
        (e.symm.fun_comp Prod.fst)
    · exact ((B.cont _ (C.mem ht)).comp (f:=model d ∘ S.radial)
        ((model_smooth ht C.lo C.hi).continuousAt.comp S.smooth.continuous.continuousAt)).congr
        (e.symm.fun_comp Prod.fst)

def normals (B : Tube l r o ε) (d : ℝ) (L T : P ≃ P) (i : Fin P.dim) (x : P) :=
  (B.splice d L T x).2 i

theorem source_inside : range (B.source C) ⊆ interiorLift b := by
  rintro _ ⟨x,rfl⟩
  change (B.splice d L T x).1 ∈ _
  rcases B.local_splice C x with e|e|⟨ht,e⟩ <;> rw [e.self_of_nhds]
  · exact l.inside ⟨_,rfl⟩
  · exact r.inside ⟨_,rfl⟩
  · exact B.inside _ (C.mem ht)

theorem local_frame (x : P) :
    FramedAt P R.M (baseMap (B.source C)) (B.normals d L T) x := by
  rcases B.local_splice C x with e|e|⟨ht,e⟩
  · apply (FramedAt.pull l L.symm C.left.2.1 C.left.1 x).congr
    filter_upwards [e] with y hy
    exact ⟨congrArg (fun p : Values P R b => down p.1) hy,fun i => congrArg (fun p => p.2 i) hy⟩
  · apply (FramedAt.pull r T.symm C.right.2.1 C.right.1 x).congr
    filter_upwards [e] with y hy
    exact ⟨congrArg (fun p : Values P R b => down p.1) hy,fun i => congrArg (fun p => p.2 i) hy⟩
  · apply (frame_at S h B.J (down ∘ B.G) ht C.lo C.hi
      (B.smooth _ (C.mem ht)) (B.regular _ (C.mem ht))).congr
    filter_upwards [e] with y hy
    exact ⟨congrArg (fun p : Values P R b => down p.1) hy,fun i => congrArg (fun p => p.2 i) hy⟩

theorem immersed : Immersion P R.M (baseMap (B.source C)) :=
  ⟨fun x => (B.local_frame C x).smooth,fun x => (B.local_frame C x).injective⟩

theorem framed : Framing (B.source C) (B.normals d L T) :=
  ⟨fun i x => (B.local_frame C x).columns i,fun x => (B.local_frame C x).basis⟩

theorem retainedL (x : P) (hx : S.radial x 0 ≤ u) :
    B.source C (L x) = l.lift x ∧ ∀ i, B.normals d L T i (L x) = l.N i x := by
  have a := B.splice_left (d:=d) (L:=L) (T:=T) ((C.left_iff x).mpr hx)
  rw [L.symm_apply_apply] at a
  exact ⟨congrArg Prod.fst a,fun i => congrArg (fun p => p.2 i) a⟩

theorem retainedR (x : P) (hx : -u ≤ S.radial x 0) :
    B.source C (T x) = r.lift x ∧ ∀ i, B.normals d L T i (T x) = r.N i x := by
  have a := B.splice_right (d:=d) (L:=L) (T:=T) ((C.right_iff x).mpr hx)
  rw [T.symm_apply_apply] at a
  exact ⟨congrArg Prod.fst a,fun i => congrArg (fun p => p.2 i) a⟩

theorem clean {x : P} (hl : -1/2 < S.radial x 0) (hr : S.radial x 0 < 1/2) :
    ¬ Hit (B.source C) o x := by
  have ht : |S.radial x 0| ≤ 1/2 := abs_le.mpr ⟨by linarith,hr.le⟩
  have ex : B.source C x = B.G (model d (S.radial x)) :=
    congrArg Prod.fst (B.splice_mid hl hr)
  rintro (⟨y,ne,eq⟩|⟨i,y,eq⟩) <;> unfold baseMap at eq <;> rw [ex] at eq
  · by_cases a : S.radial y 0 ≤ -1/2
    · have ey : B.source C y = l.lift (L.symm y) := congrArg Prod.fst (B.splice_left a)
      rw [ey] at eq
      obtain ⟨e,p⟩ := B.hitL _ (C.mem ht) _ eq
      have zero : Real.smoothTransition (2*S.radial x 0+1/2) = 0 := congrArg Prod.fst e
      have z := Real.smoothTransition.zero_iff_nonpos.mp zero
      obtain ⟨w,q⟩ := C.endL ht (by linarith)
      exact ne (L.symm.injective (tail_unique S (congrArg (fun v : TubePoint P.dim => v.2.1)
        (w.symm.trans e)) (mul_nonneg q.le p.le)))
    by_cases a' : 1/2 ≤ S.radial y 0
    · have ey : B.source C y = r.lift (T.symm y) := congrArg Prod.fst (B.splice_right a')
      rw [ey] at eq
      obtain ⟨e,p⟩ := B.hitR _ (C.mem ht) _ eq
      have one : Real.smoothTransition (2*S.radial x 0+1/2) = 1 := congrArg Prod.fst e
      have z := Real.smoothTransition.eq_one_iff_one_le.mp one
      obtain ⟨w,q⟩ := C.endR ht (by linarith)
      exact ne (T.symm.injective (tail_unique S (congrArg (fun v : TubePoint P.dim => v.2.1)
        (w.symm.trans e)) (mul_nonneg_of_nonpos_of_nonpos q.le p.le)))
    have ey : B.source C y = B.G (model d (S.radial y)) :=
      congrArg Prod.fst (B.splice_mid (not_le.mp a) (not_le.mp a'))
    rw [ey] at eq
    have ty : |S.radial y 0| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact ne (S.emb.injective (model_inj (unit S x) (unit S y) ht ty C.lo C.hi
      (B.inj (C.mem ht) (C.mem ty) eq)))
  · exact B.avoid _ (C.mem ht) i y eq

theorem coverage (x : P) (hx : Hit (B.source C) o x) :
    x ∈ L '' {a | S.radial a 0 ≤ u} ∪ T '' {a | -u ≤ S.radial a 0} := by
  by_cases a : S.radial x 0 ≤ -1/2
  · exact .inl ⟨L.symm x,(C.left_iff _).mp (by simpa using a),L.apply_symm_apply x⟩
  have b' : 1/2 ≤ S.radial x 0 := le_of_not_gt (fun b' => B.clean C (not_le.mp a) b' hx)
  exact .inr ⟨T.symm x,(C.right_iff _).mp (by simpa using b'),T.apply_symm_apply x⟩

end Tube
end Meridian
namespace BandOrientation
set_option maxHeartbeats 300000
open IntersectionFundamental (mat mat_comp coord coord_unit triv chartSign_eq frameSign
  frameSign_stable sign_mul sign_stable)
private theorem mat_id (k : ℕ) : (mat (ContinuousLinearMap.id ℝ (E k))).det = 1 := by
  change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E k))).det = 1
  rw [LinearMap.toMatrix'_id,Matrix.det_one]

def columns {k m : ℕ} (u : Fin k → E m) : E k →L[ℝ] E m :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun i =>
    ∑ j, (u j i) • LinearMap.proj j)

theorem columns_apply {k m : ℕ} (u : Fin k → E m) (v : E k) :
    columns u v = ∑ i, v i • u i := by
  ext i
  simp [columns,LinearMap.sum_apply,Finset.sum_apply,mul_comm]

theorem frame_det_general (h : P.dim+P.dim=R.M.dim) {f : C(P,Total b)}
    {N : Fin P.dim → P → E R.M.dim} (fr : Framing f N) (x : P) :
    (block h (derivative f x) (columns (fun i => N i x))).det ≠ 0 := by
  let M := block h (derivative f x) (columns (fun i => N i x))
  have onto : Function.Surjective M.mulVecLin := by
    intro y
    obtain ⟨⟨u,v⟩,rfl⟩ := (fr.2 x).2 y
    change derivative f x u + ∑ i, v i • N i x ∈ LinearMap.range M.mulVecLin
    apply Submodule.add_mem
    · have eu : ∑ i, u i • (Pi.single i 1 : E P.dim) = u := by
        simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin P.dim)).sum_repr u
      rw [← eu,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr h (Fin.castAdd P.dim i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp [Matrix.col,M,block,finCongr]
    · apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      refine ⟨Pi.single (finCongr h (Fin.natAdd P.dim i)) 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
      ext j
      simp only [Matrix.col,Matrix.transpose_apply,M,block,Matrix.of_apply,finCongr,Equiv.coe_fn_mk,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.append_right]
      have col : columns (fun i => N i x) (Pi.single i 1) = N i x := by
        rw [columns_apply]; simp [Pi.single_apply]
      exact congrFun col j
  exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_surjective_iff_isUnit.mp onto)).ne_zero

theorem sphere_connected (S : FramedSumSpec.Sphere P) : ConnectedSpace P := by
  let : CompactSpace P := S.closed.1
  have emb := Topology.IsEmbedding.subtypeVal.comp
    (S.rim.continuous.isClosedEmbedding (FramedCollar.rim_injective S)).isEmbedding
  have eq : (Subtype.val ∘ S.rim) '' univ = Metric.sphere (0 : E (P.dim+1)) 1 := by
    rw [image_univ,range_comp,S.boundary]
    ext x
    rw [Metric.mem_sphere,dist_zero_right]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x,by simp [Metric.mem_closedBall,hx]⟩,hx,rfl⟩
  have rk : 1 < Module.rank ℝ (E (P.dim+1)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    have hp := S.pos
    simp [E]
    omega
  rw [image_univ] at eq
  rw [emb.toHomeomorph.connectedSpace_iff,← isConnected_iff_connectedSpace,eq]
  exact (isPathConnected_sphere rk _ zero_le_one).isConnected

private theorem normal_cont {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (fr : Framing f N) (x : P) :
    ContinuousAt (fun y => (IntersectionFundamental.coord (baseMap f x) (baseMap f y)).comp
      (columns (fun i => N i y))) x := by
  let t := triv (baseMap f x)
  have hx : baseMap f x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have c (i) : ContinuousAt (fun y =>
      IntersectionFundamental.coord (baseMap f x) (baseMap f y) (N i y)) x := by
    let s := fun y => (⟨baseMap f y,N i y⟩ : TangentBundle R.M.model R.M)
    have cs : Continuous s := (fr.1 i).continuous
    have ht : s x ∈ t.source := t.mem_source.mpr hx
    apply ((t.continuousAt ht).comp cs.continuousAt).snd.congr
    filter_upwards [cs.continuousAt.eventually (t.open_source.eventually_mem ht)] with y hy
    exact (t.continuousLinearMapAt_apply_of_mem ℝ (t.mem_source.mp hy) (N i y)).symm
  apply continuousAt_clm_apply.mpr
  intro v
  simp only [ContinuousLinearMap.comp_apply,columns_apply,map_sum,map_smul]
  fun_prop

def frameParity (h : P.dim+P.dim=R.M.dim) (S : FramedSumSpec.Sphere P)
    (f : C(P,Total b)) (N : Fin P.dim → P → E R.M.dim) (x : P) : ℤ :=
  chartSign S.u x * chartSign R.o (baseMap f x) *
    sign (block h (derivative f x) (columns (fun i => N i x))).det

private theorem parity_calc {r t s d : ℝ} (e : sign t * sign s = sign d * sign r) (u v : ℤ) :
    sign r * u * (sign t * v) * sign s = u * v * sign d := by
  have sq : sign r ^ 2 = 1 := by unfold sign; split <;> norm_num
  linear_combination sign r * u * v * e + u * v * sign d * sq

private def derivAtFrame {M : Space} (f : P → M) (x y : P) : E P.dim →L[ℝ] E M.dim :=
  inTangentCoordinates P.model M.model id f (mfderiv P.model M.model f) x y

private theorem derivAtFrame_cont {M : Space} {f : P → M} (s : GEO12.Smooth P M f) (x : P) :
    ContinuousAt (derivAtFrame f x) x :=
  ((s x).mfderiv_const (m:=∞) (by simp)).continuousAt

private theorem derivAtFrame_comp {M : Space} {b : M} (f : C(P,Total b)) (a z : P)
    (hz : z ∈ (triv a).baseSet) :
    (coord (baseMap f a) (baseMap f z)).comp (derivative f z) =
      (derivAtFrame (baseMap f) a z).comp (coord a z) := by
  apply ContinuousLinearMap.ext
  intro v
  have he := (triv a).symmL_continuousLinearMapAt (R:=ℝ) hz v
  exact congrArg (fun w => coord (baseMap f a) (baseMap f z) (derivative f z w)) he.symm

private theorem block_sign {M : Space} (h : P.dim+P.dim=M.dim)
    (A D B : E P.dim →L[ℝ] E M.dim) (U : E P.dim →L[ℝ] E P.dim)
    (V : E M.dim →L[ℝ] E M.dim) (hc : V.comp A = D.comp U)
    (nu : (mat U).det ≠ 0) (nv : (mat V).det ≠ 0) (nz : (block h A B).det ≠ 0) :
    (block h D (V.comp B)).det ≠ 0 ∧
    sign (mat V).det * sign (block h A B).det =
      sign (block h D (V.comp B)).det * sign (mat U).det := by
  have eq := Intersections.block_change h A D B (V.comp B) U (ContinuousLinearMap.id ℝ _) V hc rfl
  rw [mat_id,mul_one] at eq
  have ne := mul_ne_zero nv nz
  rw [eq] at ne
  have nn := left_ne_zero_of_mul ne
  exact ⟨nn,by rw [← sign_mul nv nz,eq,sign_mul nn nu]⟩

private def parityDet (h : P.dim+P.dim=R.M.dim) (f : C(P,Total b))
    (N : Fin P.dim → P → E R.M.dim) (a z : P) :=
  (block h (derivAtFrame (baseMap f) a z)
    ((coord (baseMap f a) (baseMap f z)).comp (columns fun i => N i z))).det

private theorem parity_local (S : FramedSumSpec.Sphere P) (h : P.dim+P.dim=R.M.dim)
    {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim} (fr : Framing f N)
    (a z : P) (hz : z ∈ (triv a).baseSet) (hm : baseMap f z ∈ (triv (baseMap f a)).baseSet) :
    parityDet h f N a z ≠ 0 ∧ frameParity h S f N z =
      frameSign S.u a z * frameSign R.o (baseMap f a) (baseMap f z) * sign (parityDet h f N a z) := by
  have test := block_sign h _ _ (columns fun i => N i z) _ _
    (derivAtFrame_comp f a z hz) (coord_unit hz) (coord_unit hm) (frame_det_general h fr z)
  refine ⟨test.1,?_⟩
  unfold frameParity
  rw [chartSign_eq S.u hz,chartSign_eq R.o hm]
  exact parity_calc test.2 _ _

private theorem parity_cont (h : P.dim+P.dim=R.M.dim)
    {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (sm : GEO12.Smooth P R.M (baseMap f)) (fr : Framing f N) (a : P) :
    ContinuousAt (parityDet h f N a) a := by
  let F := fun z => (derivAtFrame (baseMap f) a z,
    (coord (baseMap f a) (baseMap f z)).comp (columns fun i => N i z))
  have cf : ContinuousAt F a := (derivAtFrame_cont sm a).prodMk (normal_cont fr a)
  exact (Intersections.block_cont h).continuousAt.comp (f := F) cf

private theorem parity_event (S : FramedSumSpec.Sphere P) (h : P.dim+P.dim=R.M.dim)
    {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (sm : GEO12.Smooth P R.M (baseMap f)) (fr : Framing f N) (a : P) :
    ∀ᶠ z in 𝓝 a, frameParity h S f N z = frameParity h S f N a := by
  have cd := parity_cont h sm fr a
  have ha := parity_local S h fr a a (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hm : ∀ᶠ z in 𝓝 a, baseMap f z ∈ (triv (baseMap f a)).baseSet ∧
      frameSign R.o (baseMap f a) (baseMap f z) = frameSign R.o (baseMap f a) (baseMap f a) :=
    sm.continuous.continuousAt.eventually (frameSign_stable R.o (baseMap f a))
  refine ((sign_stable cd ha.1).and ((frameSign_stable S.u a).and hm)).mono ?_
  rintro z ⟨hd,hz,hm'⟩
  exact (parity_local S h fr a z hz.1 hm'.1).2.trans
    ((congrArg₂ (· * ·) (congrArg₂ (· * ·) hz.2 hm'.2) hd.2).trans ha.2.symm)

theorem frameParity_constant (S : FramedSumSpec.Sphere P) (h : P.dim+P.dim=R.M.dim)
    {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (sm : GEO12.Smooth P R.M (baseMap f)) (fr : Framing f N) (x y : P) :
    frameParity h S f N x = frameParity h S f N y := by
  let : ConnectedSpace P := sphere_connected S
  have lc : IsLocallyConstant (frameParity h S f N) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr (parity_event S h sm fr)
  exact lc.apply_eq_of_preconnectedSpace x y

open Meridian
theorem stretch_deriv_flat {d : ℝ} (hd : |d| < 1) (S : FramedSumSpec.Sphere P)
    (x : P) {w : E (P.dim+1)} (hw : w 0 = 0) :
    fderiv ℝ (stretch d) (S.radial x) w =
      (Real.sqrt (1-d^2)/(1+d*S.radial x 0)) • w := by
  have pos := den_pos hd (abs_le.mpr (latitude_bounds S x))
  have sm : ContDiffAt ℝ ∞ (stretch (k:=P.dim) d) (S.radial x) := by
    rw [contDiffAt_pi]
    intro i
    have ct (j : Fin (P.dim+1)) : ContDiffAt ℝ ∞ (fun v : E (P.dim+1) => v j) (S.radial x) :=
      (contDiff_apply ℝ (fun _ : Fin (P.dim+1) => ℝ) j).contDiffAt
    unfold stretch
    by_cases hi : i = 0
    · simp only [ite_eq_left hi,shift]
      exact ((ct 0).add contDiffAt_const).div
        (contDiffAt_const.add (contDiffAt_const.mul (ct 0))) pos.ne'
    simp only [ite_eq_right hi]
    exact (contDiffAt_const.mul (ct i)).div
      (contDiffAt_const.add (contDiffAt_const.mul (ct 0))) pos.ne'
  let v := S.radial x
  let c := Real.sqrt (1-d^2)/(1+d*v 0)
  have eq : stretch d ∘ (fun t : ℝ => v + t • w) =
      fun t => stretch d v + t • (c • w) := by
    funext t i
    simp only [Function.comp_apply,stretch,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      hw,mul_zero,add_zero]
    split
    · subst i; simp [hw]
    · unfold c; ring
  have dl : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have dr : HasDerivAt (fun t : ℝ => stretch d v + t • (c • w)) (c • w) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (c • w)).const_add (stretch d v)
  rw [← eq] at dr
  exact ((sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dl
    (by simp [v])).unique dr

theorem derivative_south {d : ℝ} (hd : |d| < 1) (S : FramedSumSpec.Sphere P)
    (e : P ≃ P) (sm : ContMDiff P.model P.model ∞ e)
    (re : ∀ x, S.radial (e x) = stretch d (S.radial x))
    (x : P) (hx : S.radial x 0 = -1) (fix : e x = x) :
    ∃ c : ℝ, 0 < c ∧ (mfderiv P.model P.model e x : E P.dim →L[ℝ] E P.dim) =
      c • ContinuousLinearMap.id ℝ _ := by
  refine ⟨Real.sqrt (1-d^2)/(1+d*S.radial x 0),div_pos
    (Real.sqrt_pos.mpr (by nlinarith [sq_abs d,abs_nonneg d]))
    (den_pos hd (abs_le.mpr (latitude_bounds S x))),?_⟩
  have st : ContDiffAt ℝ ∞ (stretch (k:=P.dim) d) (S.radial x) := by
    have pos := den_pos hd (abs_le.mpr (latitude_bounds S x))
    rw [contDiffAt_pi]
    intro i
    by_cases hi : i = 0
    · simp only [stretch,ite_eq_left hi,shift]
      fun_prop (disch := exact pos.ne')
    · simp only [stretch,ite_eq_right hi]
      fun_prop (disch := exact pos.ne')
  have eq := mfderiv_comp x ((S.smooth (e x)).mdifferentiableAt (by simp))
    ((sm x).mdifferentiableAt (by simp))
  have comp : S.radial ∘ e = stretch d ∘ S.radial := funext re
  rw [comp,mfderiv_comp x (st.contMDiffAt.mdifferentiableAt (by simp))
    ((S.smooth x).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at eq
  let D : P → E P.dim →L[ℝ] E (P.dim+1) := fun z => mfderiv P.model 𝓘(ℝ,E (P.dim+1)) S.radial z
  have eq' : (fderiv ℝ (stretch d) (S.radial x)).comp (D x) =
      (D (e x)).comp
      (mfderiv P.model P.model e x : E P.dim →L[ℝ] E P.dim) := eq
  have same := congrArg D fix
  rw [same] at eq'
  apply ContinuousLinearMap.ext
  intro w
  have perp := tangent_perp S x w
  have z : ∀ j : Fin P.dim, S.radial x j.succ = 0 := by
    intro j
    have le := Finset.single_le_sum (f:=fun i => (tail P.dim (S.radial x) i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [tail_sq (unit S x),hx,tail_apply] at le
    nlinarith
  rw [Fin.sum_univ_succ,hx] at perp
  simp [z] at perp
  apply S.regular x
  have step := DFunLike.congr_fun eq' w
  exact step.symm.trans ((stretch_deriv_flat hd S x (w:=D x w) perp).trans
    (map_smul (D x) _ w).symm)

private theorem mat_pos {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < (mat (c • ContinuousLinearMap.id ℝ (E k))).det := by
  have e : mat (c • ContinuousLinearMap.id ℝ (E k)) =
      c • mat (ContinuousLinearMap.id ℝ (E k)) := by
    ext i j
    rfl
  rw [e,Matrix.det_smul,mat_id,mul_one]
  exact pow_pos hc _

theorem parity_at_fixed {a : Sheet S R b h} {e : P ≃ P} {x : P}
    (se : ContMDiff P.model P.model ∞ e) (fix : e x = x) {c : ℝ} (hc : 0 < c)
    (dc : (mfderiv P.model P.model e x : E P.dim →L[ℝ] E P.dim) =
      c • ContinuousLinearMap.id ℝ _)
    {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (eq : f =ᶠ[𝓝 x] a.lift ∘ e) (ne : ∀ i, N i x = a.N i x) :
    frameParity h S f N x = 1 := by
  have ef : baseMap f =ᶠ[𝓝 x] baseMap a.lift ∘ e := eq.fun_comp down
  have base : baseMap f x = baseMap a.lift x := by rw [ef.self_of_nhds,Function.comp_apply,fix]
  have D : derivative f x = (derivative a.lift x).comp (c • ContinuousLinearMap.id ℝ _) := by
    have step : derivative f x = (derivative a.lift (e x)).comp
        (mfderiv P.model P.model e x : E P.dim →L[ℝ] E P.dim) :=
      ef.mfderiv_eq.trans (mfderiv_comp x ((a.immersed.1 _).mdifferentiableAt (by simp))
        ((se x).mdifferentiableAt (by simp)))
    rwa [dc,fix] at step
  have ed := Intersections.block_change h (derivative f x) (derivative a.lift x)
    (columns (fun i => a.N i x)) (columns (fun i => a.N i x))
    (c • ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _)
    D rfl
  rw [mat_id,one_mul,mat_id,mul_one] at ed
  unfold frameParity
  simp only [base,ne]
  rw [ed,sign_mul (frame_det_general h a.framed x) (mat_pos hc _).ne',
    show sign (mat (c • ContinuousLinearMap.id ℝ (E P.dim))).det = 1 from
      ite_eq_left (mat_pos hc _),mul_one]
  exact a.oriented x

theorem oriented {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h}
    {ε u d : ℝ} {L T : P ≃ P} (B : Meridian.Tube l r o ε) (C : Meridian.Cuts S ε u d L T)
    (y : P) : frameParity h S (B.source C) (B.normals d L T) y = 1 := by
  obtain ⟨x,hx,ux⟩ := pole S (-1) (by norm_num)
  have hd : |d| < 1 := by rw [abs_of_pos (by linarith [C.lo])]; exact C.hi
  have fix : L.symm x = x := ux _ (by
    change S.radial (L.symm x) 0 = -1; rw [C.invL]; simp [stretch,hx,(shift_end hd).1])
  obtain ⟨c,hc,dc⟩ := derivative_south hd S L.symm C.left.2.1 C.invL x hx fix
  have localEq : B.splice d L T =ᶠ[𝓝 x] Meridian.Tube.original l ∘ L.symm := by
    have ct := ((continuous_apply (0 : Fin (P.dim+1))).comp S.smooth.continuous).continuousAt (x:=x)
    filter_upwards [ct.eventually (gt_mem_nhds (show S.radial x 0 < -1/2 by linarith))]
      with z hz using B.splice_left (le_of_lt hz)
  rw [frameParity_constant S h (B.immersed C).1 (B.framed C) y x]
  apply parity_at_fixed (a:=l) C.left.2.1 fix hc dc (localEq.fun_comp Prod.fst)
  intro i
  have a : B.normals d L T i x = l.N i (L.symm x) :=
    congrArg (fun p => p.2 i) localEq.self_of_nhds
  rwa [fix] at a

end BandOrientation
namespace Meridian
def Tube.neck {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h}
    {ε u d : ℝ} {L T : P ≃ P} {j : ℕ} (B : Tube l r o ε) (C : Cuts S ε u d L T)
    (A : BoundaryMotion l j) (D : BoundaryMotion r j)
    (ha : Outer A (leftHalf P.dim) (B.source C) (B.normals d L T))
    (hd : Outer D (rightHalf P.dim) (B.source C) (B.normals d L T))
    (seam : ∀ x y, leftHalf P.dim (S.rim x) = rightHalf P.dim (S.rim y) →
      A.H (1,x) = D.H (1,y) ∧ A.D (1,x) = D.D (1,y)) :
    Neck l r o u (-u) L T j :=
  ⟨B.source C,B.normals d L T,B.source_inside C,B.immersed C,B.framed C,
    BandOrientation.oriented B C,B.retainedL C,B.retainedR C,B.coverage C,A,D,ha,hd,seam⟩

end Meridian
namespace Meridian.NeckModel

/-- The radial output is mixed with minus the first normal coordinate.
The tangent speed is normalized before the interpolation. -/
theorem blend_det {s a n u v : ℝ}
    (hs : |s| ≤ 1) (ha : 0 ≤ a) (hn : a^2+n^2 = 1)
    (hc : |s| ≤ 1/2 ∨ (a = 0 ∧ 0 ≤ s*n))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1) :
    0 < (u*a+v)*((1-s^2)*(u^2*a+v^2)) -
      (u^2*n+v^2*s)*(-u*n-v*s) := by
  have hw : 3/4 ≤ (1-s^2)*a^2+n^2 := by
    rcases hc with h|⟨e,_⟩
    · have t : 0 ≤ 1/4-s^2 := by nlinarith [sq_abs s, abs_nonneg s]
      nlinarith [mul_nonneg t (sq_nonneg a),sq_nonneg n]
    · rw [e] at hn ⊢
      nlinarith
  have hb : -(1/2) ≤ (1-s^2)*a+s*n := by
    have t : 0 ≤ 1-s^2 := by nlinarith [sq_abs s,abs_nonneg s]
    have b : -(1/2) ≤ s*n := by
      rcases hc with h|⟨_,e⟩
      · have h' : |n| ≤ 1 := by nlinarith [sq_abs n,sq_nonneg a]
        have g := mul_le_mul h h' (abs_nonneg n) (by norm_num)
        rw [← abs_mul] at g
        linarith [(abs_le.mp g).1]
      · linarith
    linarith [mul_nonneg t ha]
  have pos : 0 < u^3+v^3 := by
    rcases hu.eq_or_lt with h|h
    · rw [← h] at he ⊢
      norm_num at he
      norm_num [he]
    · positivity
  have diff : 0 ≤ (u+v)*(u-v)^2 := by positivity
  have t : 0 < 3/4*(u^3+v^3) - 1/2*(u*v*(u+v)) := by
    linarith
  have hv3 : 0 ≤ v^3 := by positivity
  linear_combination t + u^3*hw + (u*v*(u+v))*hb + (1/4)*hv3

theorem blend_solve {s a n u v w q r : ℝ}
    (hs : |s| ≤ 1) (ha : 0 ≤ a) (hn : a^2+n^2 = 1)
    (hc : |s| ≤ 1/2 ∨ (a = 0 ∧ 0 ≤ s*n))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1)
    (h₁ : u*(a*w+n*r)+v*(w+s*q) = 0)
    (h₂ : u*(-n*w+(1-s^2)*a*r)+v*(-s*w+(1-s^2)*q) = 0)
    (h₃ : u*q-v*r = 0) : w = 0 ∧ q = 0 ∧ r = 0 := by
  have eq : q = v*(q+r) := by linear_combination h₃ - q*he
  have er : r = u*(q+r) := by linear_combination -h₃ - r*he
  obtain ⟨hw,ht⟩ := solve_pair (blend_det hs ha hn hc hu hv he)
    (u:=w) (v:=q+r) (by linear_combination h₁ - u*n*er - v*s*eq)
    (by linear_combination h₂ - u*(1-s^2)*a*er - v*(1-s^2)*eq)
  rw [ht,mul_zero] at eq er
  exact ⟨hw,eq,er⟩

/-- A chart frame with normalized meridional velocity contracts to the
fixed frame (first coordinate, tail, remaining normals, minus first normal).
Here w is the tangent component and q is the radial component. -/
theorem blend_kernel {x w : E (k+1)} {a n u v D H q : ℝ} {p : ℝ × E (k-1)}
    (hx : ∑ i, x i ^ 2 = 1) (hw : ∑ i, x i * w i = 0)
    (hs : |x 0| ≤ 1) (ha : 0 ≤ a) (hn : a^2+n^2 = 1)
    (hc : |x 0| ≤ 1/2 ∨ (a = 0 ∧ 0 ≤ x 0*n))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1)
    (hD : 0 < D) (hH : (1-x 0^2)*H-x 0*D = -n)
    (h₁ : u*(a*w 0+n*p.1)+v*(w 0+q*x 0) = 0)
    (h₂ : u • (D • tail k w + (H*w 0+a*p.1) • tail k x) +
      v • (tail k w + q • tail k x) = 0)
    (h₃ : u*q-v*p.1 = 0) (h₄ : p.2 = 0) :
    w = 0 ∧ q = 0 ∧ p = 0 := by
  rw [Fin.sum_univ_succ] at hw
  have pw : ∑ i, tail k x i * tail k w i = -(x 0*w 0) := by
    simp only [tail_apply]
    linarith
  let dot := fun v : E k => ∑ i, tail k x i * v i
  have sm (u : ℝ) (v : E k) : dot (u • v) = u * dot v := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have add (v z : E k) : dot (v+z) = dot v + dot z := by
    simp [dot,mul_add,Finset.sum_add_distrib]
  have ex : dot (tail k x) = 1-(x 0)^2 := by
    simpa only [dot,← pow_two] using tail_sq hx
  have ey : dot (tail k w) = -(x 0*w 0) := pw
  have db := congrArg dot h₂
  simp only [add,sm,ex,ey,show dot 0 = 0 by simp [dot]] at db
  have ax : u*(a*w 0+n*p.1)+v*(w 0+x 0*q) = 0 := by rwa [mul_comm (x 0) q]
  obtain ⟨z,t,r⟩ := blend_solve hs ha hn hc hu hv he ax (by
    linear_combination db - u*w 0*hH) h₃
  simp only [z,t,r,mul_zero,zero_smul,add_zero,smul_smul,← add_smul] at h₂
  have pos : 0 < u*D+v := by
    rcases hu.eq_or_lt with e|e
    · rw [← e] at he ⊢
      linarith
    · positivity
  have hz := (smul_eq_zero.mp h₂).resolve_left pos.ne'
  refine ⟨?_,t,Prod.ext r h₄⟩
  funext i
  exact Fin.cases z (fun j => congrFun hz j) i

end Meridian.NeckModel
namespace Meridian.NeckModel

def blend (x : E (k+1)) (a n D H u v : ℝ)
    (w : E (k+1)) (q : ℝ) (p : ℝ × E (k-1)) : TubePoint k × ℝ :=
  ((u*(a*w 0+n*p.1)+v*(w 0+q*x 0),
    u • (D • tail k w + (H*w 0+a*p.1) • tail k x) +
      v • (tail k w + q • tail k x), p.2),u*q-v*p.1)

def blendMap (x : E (k+1)) (a n D H u v : ℝ)
    (W : E k →ₗ[ℝ] E (k+1)) (J : E k ≃ₗ[ℝ] ℝ × E (k-1)) :
    ((E k × ℝ) × E k) →ₗ[ℝ] (TubePoint k × ℝ) where
  toFun z := blend x a n D H u v (W z.1.1) z.1.2 (J z.2)
  map_add' z y := by
    ext <;> simp [blend] <;> ring
  map_smul' c z := by
    ext <;> simp [blend] <;> ring

theorem blend_bij (S : FramedSumSpec.Sphere P) (x : P)
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) {a n u v D H : ℝ}
    (ha : 0 ≤ a) (hn : a^2+n^2 = 1)
    (hc : |S.radial x 0| ≤ 1/2 ∨ (a = 0 ∧ 0 ≤ S.radial x 0*n))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1)
    (hD : 0 < D) (hH : (1-S.radial x 0^2)*H-S.radial x 0*D = -n) :
    Function.Bijective (blendMap (S.radial x) a n D H u v
      (NormalSpec.derivative P S.radial x) J) := by
  let F := blendMap (S.radial x) a n D H u v
    (NormalSpec.derivative P S.radial x) J
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro z hz
    change F z = 0 at hz
    obtain ⟨w,q,r⟩ := blend_kernel (unit S x) (tangent_perp S x z.1.1)
      (abs_le.mpr (latitude_bounds S x)) ha hn hc hu hv he hD hH
      (q:=z.1.2) (p:=J z.2) (congrArg (fun t => t.1.1) hz)
      (congrArg (fun t => t.1.2.1) hz) (congrArg Prod.snd hz)
      (congrArg (fun t => t.1.2.2) hz)
    exact show z = 0 from Prod.ext (Prod.ext (S.regular x (w.trans (map_zero _).symm)) q)
      (J.injective (r.trans (map_zero J).symm))
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=F) (by simp [TubePoint,E,Module.finrank_prod]; have := S.pos; omega)).mp inj⟩

end Meridian.NeckModel

namespace Meridian.NeckModel

theorem band_blend {d : ℝ} (hd : 1/2 < d) (he : d < 1)
    (S : FramedSumSpec.Sphere P) (x : P) (ht : |S.radial x 0| ≤ 1/2)
    (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) (t : Time) :
    let s := S.radial x 0
    Function.Bijective (blendMap (S.radial x) (lateralNormal d s) (axialNormal d s)
      (scale d s / speed d s) (deriv (scale d) s / speed d s) (1-t.val) t.val
      (NormalSpec.derivative P S.radial x) J) := by
  have h := speed_pos ht hd he
  have mon : Monotone axis := fun _ _ e => Real.smoothTransition.monotone (by linarith)
  apply blend_bij S x J _ _ (.inl ht) (sub_nonneg.mpr t.property.2) t.property.1
    (sub_add_cancel _ _) (div_pos (scale_pos ht hd he) h)
  · unfold axialNormal radialSpeed
    ring
  · exact div_nonneg mon.deriv_nonneg h.le
  · unfold lateralNormal axialNormal
    rw [div_pow,div_pow,neg_sq,← add_div,div_eq_iff (pow_ne_zero 2 h.ne'),one_mul]
    unfold speed
    rw [Real.sq_sqrt (by positivity),add_comm]

end Meridian.NeckModel

open Meridian

/-- Remaining comparison problem for the particular smooth splice. -/
def Compatible {ε : ℝ} (B : Tube l r o ε) {u d : ℝ} {L T : P ≃ P}
    (C : Cuts S ε u d L T) (j : ℕ) : Prop :=
  ∃ (U : BoundaryMotion l j) (V : BoundaryMotion r j),
    Outer U (leftHalf P.dim) (B.source C) (B.normals d L T) ∧
    Outer V (rightHalf P.dim) (B.source C) (B.normals d L T) ∧
    ∀ x y, leftHalf P.dim (S.rim x) = rightHalf P.dim (S.rim y) →
      U.H (1,x) = V.H (1,y) ∧ U.D (1,x) = V.D (1,y)

theorem assemble
    (motion : ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
      {m : ℕ} {R : NormalMapSpec.Representative m A} [ConnectedSpace R.M] {b : R.M}
      {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
      {ι : Type} {l r : Sheet S R b h} {o : ι → Sheet S R b h}
      {ε u d : ℝ} {L T : P ≃ P} (B : Tube l r o ε) (C : Cuts S ε u d L T)
      (j : ℕ), Compatible B C j) : joinWithTubeType := by
  intro X A m R _ b P S h l r ι _ o p hs ht c hc hc' clear ε hε B
  obtain ⟨u,d,L,T,cu,C⟩ := choose_cuts S hc hc' hε
  obtain ⟨j,hl,hr⟩ := common_rank l r
  obtain ⟨U,V,hu,hv,seam⟩ := motion B C j
  obtain ⟨z,hz,left,right,hits⟩ := (B.neck C U V hu hv seam).finish hs ht clear cu
    (neg_lt_neg cu) C.left.1 C.right.1 hl hr
  refine ⟨z,u,-u,L,T,shift (-d),shift d,hz,cu,C.lt,neg_lt_neg C.lt,neg_lt_neg cu,
    C.left,C.right,?_,left,right,hits⟩
  rw [C.cutL,C.cutR]
  norm_num


namespace Comparison

abbrev FrameMap (P M : Space) :=
  (E (P.dim+1) × E P.dim) ≃ₗ[ℝ] (E M.dim × ℝ)

def Prescribed (S : FramedSumSpec.Sphere P) (f : C(P,Total b))
    (N : Fin P.dim → P → E R.M.dim) (x : P) (F : FrameMap P R.M) : Prop :=
  ∀ (w : Tangent P x) (t : ℝ) (r : E P.dim),
    F (polar S x (w,t),r) = (derivative f x w + ∑ i, r i • N i x,t)

def groupInput {U W Z T : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup T] [Module ℝ T] :
    (U × W × Z × T) ≃ₗ[ℝ] ((U × W) × Z × T) where
  toFun p := ((p.1,p.2.1),p.2.2)
  invFun p := (p.1.1,p.1.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def groupOutput {U W Z : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z] :
    ((U × ℝ) × W × Z) ≃ₗ[ℝ] ((U × W) × ℝ × Z) where
  toFun p := ((p.1.1,p.2.1),p.1.2,p.2.2)
  invFun p := ((p.1.1,p.2.1),p.1.2,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (L : ∀ y : R.M, SplitIso R y)
  (hL : ∀ y a v, L y (a,v) = NormalSpec.derivative R.M R.b.emb y a + v.val)

def stabilized (j : ℕ) (y : R.M) (F : FrameMap P R.M) : Data R P.dim j :=
  let B := ((LinearEquiv.refl ℝ (E R.M.dim)).prodCongr (R.b.iso y).symm).trans (L y)
  ⟨R.f y, groupInput.trans ((F.prodCongr (LinearEquiv.refl ℝ _)).trans
    (groupOutput.trans (B.prodCongr (LinearEquiv.refl ℝ _))))⟩

include hL in
theorem prescribed_match {j : ℕ} {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    {x : P} {F : FrameMap P R.M} (hF : Prescribed S f N x F) :
    Match S f N x (stabilized L j (baseMap f x) F) := by
  intro w t r v z u hu
  have eq : u = R.b.iso (baseMap f x) v := eq_of_heq hu
  subst u
  let y := baseMap f x
  change (L y ((F (polar S x (w,t),r)).1,(R.b.iso y).symm (R.b.iso y v)),
    (F (polar S x (w,t),r)).2,z) = _
  rw [hF,LinearEquiv.symm_apply_apply,hL]

structure Motion (a : Sheet S R b h) where
  H : C(Time × P,Total b)
  start : ∀ x, H (0,x) = a.lift x
  F : Time × P → FrameMap P R.M
  initial : ∀ x, Prescribed S a.lift a.N x (F (0,x))
  continuous : ∀ (Y : Type) [TopologicalSpace Y] (p : C(Y,Time × P))
    (w : C(Y,E (P.dim+1))) (r : C(Y,E P.dim)),
    Continuous fun y => ((⟨down (H (p y)),(F (p y) (w y,r y)).1⟩ :
      TangentBundle R.M.model R.M), (F (p y) (w y,r y)).2)

variable {a : Sheet S R b h}

def Motion.boundary [ConnectedSpace R.M]
    (split : ∀ y v w, L y (v,w) = NormalSpec.derivative R.M R.b.emb y v + w.val)
    (U : Motion a) (j : ℕ) : BoundaryMotion a j where
  H := U.H
  start := U.start
  D p := stabilized L j (down (U.H p)) (U.F p)
  base _ := rfl
  initial x := by rw [U.start]; exact prescribed_match L split (U.initial x)
  good Y _ p := by
    intro v cv w r z
    let y := fun u => down (U.H (p u))
    have cy : Continuous y := (down_cont b).comp (U.H.continuous.comp p.continuous)
    have cn : Continuous fun u => ((R.b.iso (y u)).symm (v u)).val :=
      R.b.inverse.comp ((TOP05.Transport.pull_cont (V R) R.f y cy v).mpr cv)
    let T := fun q : TangentBundle R.M.model R.M =>
      NormalSpec.derivative R.M R.b.emb q.proj q.2
    have cT : Continuous T :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E R.b.ambient)).continuous.snd.comp
        (R.b.regular.1.continuous_tangentMap (by simp))
    have ct := U.continuous Y p w r
    apply (((cT.comp ct.fst).add cn).prodMk (ct.snd.prodMk z.continuous)).congr
    intro u
    change (_,_,_) = (L (y u) ((U.F (p u) (w u,r u)).1,
      (R.b.iso (y u)).symm (v u)),(U.F (p u) (w u,r u)).2,z u)
    rw [split]
    rfl


theorem compatible [ConnectedSpace R.M] {ε u d : ℝ} {K T : P ≃ P}
    (B : Tube l r o ε) (C : Cuts S ε u d K T) (U : Motion l) (W : Motion r)
    (hl : ∀ x y, leftHalf P.dim (S.rim x) = S.rim y →
      U.H (1,x) = B.source C y ∧ Prescribed S (B.source C) (B.normals d K T) y (U.F (1,x)))
    (hr : ∀ x y, rightHalf P.dim (S.rim x) = S.rim y →
      W.H (1,x) = B.source C y ∧ Prescribed S (B.source C) (B.normals d K T) y (W.F (1,x)))
    (hs : ∀ x y, leftHalf P.dim (S.rim x) = rightHalf P.dim (S.rim y) →
      U.H (1,x) = W.H (1,y) ∧ U.F (1,x) = W.F (1,y)) (j : ℕ) :
    Compatible B C j := by
  let : CompactSpace R.M := R.compact
  choose M hm using ((NormalBundles.ambient R.M).2 _ R.b.emb R.b.regular).2
  refine ⟨U.boundary M hm j,W.boundary M hm j,?_,?_,?_⟩
  · intro x y eq
    obtain ⟨e,p⟩ := hl x y eq
    refine ⟨e,?_⟩
    change Match _ _ _ _ (stabilized M j (down (U.H (1,x))) (U.F (1,x)))
    rw [e]
    exact prescribed_match M hm p
  · intro x y eq
    obtain ⟨e,p⟩ := hr x y eq
    refine ⟨e,?_⟩
    change Match _ _ _ _ (stabilized M j (down (W.H (1,x))) (W.F (1,x)))
    rw [e]
    exact prescribed_match M hm p
  · intro x y eq
    obtain ⟨e,p⟩ := hs x y eq
    refine ⟨e,?_⟩
    change stabilized M j (down (U.H (1,x))) (U.F (1,x)) =
      stabilized M j (down (W.H (1,y))) (W.F (1,y))
    rw [e,p]

end Comparison


namespace Comparison

/-- Lift together with a stabilized tangent frame, before adding the
ambient normal bundle. Use the compact-open topology on evaluation. -/
structure Point (P : Space) {M : Space} (b : M) where
  lift : Total b
  frame : FrameMap P M

namespace Point

variable {M : Space} {base : M}
abbrev Input (P : Space) := E (P.dim+1) × E P.dim
abbrev Output (M : Space) := TangentBundle M.model M × ℝ

def eval (p : Point P base) : C(Input P, Output M) where
  toFun z := (⟨down p.lift,(p.frame z).1⟩,(p.frame z).2)
  continuous_toFun := by
    have c := p.frame.toContinuousLinearEquiv.continuous
    exact ((FiberBundle.continuous_totalSpaceMk (E M.dim) (TangentSpace M.model)
      (down p.lift)).comp c.fst).prodMk c.snd

instance : TopologicalSpace (Point P base) :=
  TopologicalSpace.induced (fun p : Point P base => (p.lift,p.eval)) inferInstance

theorem continuous_lift : Continuous (fun p : Point P base => p.lift) :=
  (continuous_induced_dom (f:=fun p : Point P base => (p.lift,p.eval))).fst

theorem continuous_apply {Y : Type} [TopologicalSpace Y] {f : Y → Point P base}
    {w : Y → Input P} (hf : Continuous f) (hw : Continuous w) :
    Continuous (fun y => (f y).eval (w y)) := by
  have g : Continuous fun y => ((f y).lift,(f y).eval) := continuous_induced_rng.mp hf
  exact continuous_eval.comp (g.snd.prodMk hw)

theorem continuous_of_eval {Y : Type} [TopologicalSpace Y] {f : Y → Point P base}
    (hf : Continuous fun y => (f y).lift)
    (hg : Continuous fun p : Y × Input P => (f p.1).eval p.2) : Continuous f :=
  continuous_induced_rng.mpr (hf.prodMk (ContinuousMap.continuous_of_continuous_uncurry
    (fun y => (f y).eval) hg))

def motion (a : Sheet S R b h) (f : C(Time × P,Point P b))
    (hs : ∀ x, (f (0,x)).lift = a.lift x)
    (hi : ∀ x, Prescribed S a.lift a.N x (f (0,x)).frame) : Motion a where
  H := ⟨_,continuous_lift.comp f.continuous⟩
  start := hs
  F p := (f p).frame
  initial := hi
  continuous _ _ p w r := continuous_apply (f.continuous.comp p.continuous)
    (w.continuous.prodMk r.continuous)

end Point
end Comparison
namespace Meridian.Tube

open Comparison Cuts
variable {ε : ℝ} (B : Tube l r o ε)
abbrev LocalIso (k : ℕ) := (E (k+1) × E k) ≃ₗ[ℝ] (TubePoint k × ℝ)

def velocity (z : TubePoint P.dim) (hz : z ∈ Cylinder P.dim ε) :
    TubePoint P.dim ≃ₗ[ℝ] E R.M.dim :=
  let D := (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model (down ∘ B.G) z).toLinearMap
  LinearEquiv.ofBijective D ⟨B.regular z hz,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D) (by
      change Module.finrank ℝ (TubePoint P.dim) = Module.finrank ℝ (E R.M.dim)
      simp [TubePoint,E,Module.finrank_prod]
      have := S.pos
      omega)).mp (B.regular z hz)⟩

def atChart (z : TubePoint P.dim) (hz : z ∈ Cylinder P.dim ε)
    (F : LocalIso P.dim) : Comparison.Point P b :=
  ⟨B.G z,F.trans ((B.velocity z hz).prodCongr (LinearEquiv.refl ℝ ℝ))⟩

theorem atChart_continuous {Y : Type} [TopologicalSpace Y]
    (z : Y → TubePoint P.dim) (hz : ∀ y, z y ∈ Cylinder P.dim ε)
    (F : Y → LocalIso P.dim) (cz : Continuous z)
    (cf : Continuous fun p : Y × Comparison.Point.Input P => F p.1 p.2) :
    Continuous fun y => B.atChart (z y) (hz y) (F y) := by
  apply Comparison.Point.continuous_of_eval
  · exact continuous_iff_continuousAt.mpr fun y =>
      (B.cont (z y) (hz y)).comp cz.continuousAt
  apply Continuous.prodMk _ cf.snd
  apply continuous_iff_continuousAt.mpr
  intro p
  let I := 𝓘(ℝ,TubePoint P.dim)
  let g := (tangentBundleModelSpaceHomeomorph I).symm
  have ct := (g.continuous.comp ((cz.comp continuous_fst).prodMk cf.fst)).continuousAt (x:=p)
  exact ((B.smooth _ (hz p.1)).contMDiffAt_tangentMap
    (X:=g (z p.1,(F p.1 p.2).1)) (m:=∞) (by simp)).continuousAt.comp
      (f:=fun p : Y × Comparison.Point.Input P => g (z p.1,(F p.1 p.2).1)) ct

end Meridian.Tube

namespace RimMotion
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- A compact closed correspondence with a single-valued continuous
observable descends to a continuous map, including at collapsed fibres. -/
theorem descend {U : Type} [TopologicalSpace U] [CompactSpace U] [T2Space U]
    [CompactSpace Y] (R : U → Y → Prop)
    (cl : IsClosed {p : U × Y | R p.1 p.2}) (full : ∀ x, ∃ y, R x y)
    (f : C(U × Y,Z)) (same : ∀ x y z, R x y → R x z → f (x,y) = f (x,z)) :
    ∃ g : C(U,Z), ∀ x y, R x y → g x = f (x,y) := by
  let A := {p : U × Y | R p.1 p.2}
  let : CompactSpace A := isCompact_iff_compactSpace.mp cl.isCompact
  let q : C(A,U) := ⟨fun a => a.val.1,by fun_prop⟩
  have sur : Function.Surjective q := by
    intro x
    obtain ⟨y,h⟩ := full x
    exact ⟨⟨(x,y),h⟩,rfl⟩
  have hq := Topology.IsQuotientMap.of_surjective_continuous sur q.continuous
  let b : C(A,Z) := ⟨fun a => f a.val,by fun_prop⟩
  have fac : Function.FactorsThrough b q := by
    rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨u,z⟩,hz⟩ e
    change x = u at e
    subst u
    exact same _ _ _ hy hz
  exact ⟨hq.lift b fac,fun x y h => DFunLike.congr_fun (hq.lift_comp b fac) ⟨(x,y),h⟩⟩

structure Rim (Y : Type) [TopologicalSpace Y] (k : ℕ) where
  e : C(Y, Disk k)
  inj : Function.Injective e
  onto : range e = {y | ‖y.val‖ = 1}
  equator : ∃ y, (e y).val 0 = 0

namespace Rim
variable (A : Rim Y k)

def dir (v : E (k+1)) (y : Y) : Prop := v = ‖v‖ • (A.e y).val

theorem norm (y : Y) : ‖(A.e y).val‖ = 1 := by
  have h : A.e y ∈ range A.e := mem_range_self y
  rw [A.onto] at h
  exact h

theorem direction (v : E (k+1)) : ∃ y, A.dir v y ∧ (v = 0 → (A.e y).val 0 = 0) := by
  by_cases hv : v = 0
  · obtain ⟨y,h⟩ := A.equator
    exact ⟨y,by simp [dir,hv],fun _ => h⟩
  have m : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let d : Disk k := ⟨‖v‖⁻¹ • v,by rw [Metric.mem_closedBall,dist_zero_right,m]⟩
  have hd : d ∈ range A.e := by rw [A.onto]; exact m
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,?_,fun e => (hv e).elim⟩
  rw [dir,hy]
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm

theorem unique {v : E (k+1)} {x y : Y} (hv : v ≠ 0)
    (hx : A.dir v x) (hy : A.dir v y) : x = y :=
  A.inj (Subtype.ext (smul_right_injective _ (norm_ne_zero_iff.mpr hv) (hx.symm.trans hy)))

theorem self (x : Y) : A.dir (A.e x).val x := by rw [dir,A.norm,one_smul]

theorem closed_dir {U : Type} [TopologicalSpace U] {v : U → E (k+1)}
    (cv : Continuous v) : IsClosed {p : U × Y | A.dir (v p.1) p.2} :=
  isClosed_eq (cv.comp continuous_fst)
    ((cv.comp continuous_fst).norm.smul (continuous_subtype_val.comp
      (A.e.continuous.comp continuous_snd)))

variable {s : ℝ} (hs : s = -1 ∨ s = 1)

def endVec (x : Y) := (half k s hs (A.e x)).val
def slide (p : Time × Y) : E (k+1) :=
  (1-p.1.val) • (A.e p.2).val + p.1.val • A.endVec hs p.2

theorem endVec_cont : Continuous (A.endVec hs) :=
  continuous_subtype_val.comp ((half k s hs).continuous.comp A.e.continuous)

theorem slide_cont : Continuous (A.slide hs) := by
  unfold slide
  have := A.endVec_cont hs
  fun_prop

theorem slide_zero (x : Y) : A.slide hs (0,x) = (A.e x).val := by simp [slide]
theorem slide_one (x : Y) : A.slide hs (1,x) = A.endVec hs x := by simp [slide]

theorem face (x : Y) :
    (‖A.endVec hs x‖ = 1 ∧ ∀ t, A.slide hs (t,x) ≠ 0) ∨ (A.e x).val 0 = -s := by
  obtain ⟨i,hi⟩ : ∃ i, ¬ ‖(A.e x).val i‖ < 1 := by
    by_contra! h
    exact (ne_of_lt ((pi_norm_lt_iff zero_lt_one).mpr h)) (A.norm x)
  have ei : ‖(A.e x).val i‖ = 1 := le_antisymm
    ((norm_le_pi_norm _ i).trans_eq (A.norm x)) (not_lt.mp hi)
  by_cases h : i = 0 ∧ (A.e x).val 0 = -s
  · exact .inr h.2
  have e : A.endVec hs x i = (A.e x).val i := by
    rw [endVec,half_apply]
    split
    · subst i
      rw [Real.norm_eq_abs] at ei
      have ne := fun e => h ⟨rfl,e⟩
      rcases hs with rfl|rfl <;> rcases le_total 0 ((A.e x).val 0) with a|a
      all_goals first | rw [abs_of_nonneg a] at ei | rw [abs_of_nonpos a] at ei
      all_goals first | linarith | exact (ne (by linarith)).elim
    · rfl
  left
  refine ⟨le_antisymm (bound (half k s hs (A.e x))) ?_,?_⟩
  · simpa only [e,ei] using norm_le_pi_norm (A.endVec hs x) i
  intro t eq
  have z := congrFun eq i
  simp only [slide,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,e] at z
  have a : (A.e x).val i = 0 := by linear_combination z
  simp [a] at ei

theorem interior_face {x : Y} (h : ‖A.endVec hs x‖ ≠ 1) :
    (A.e x).val 0 = -s ∧ A.endVec hs x 0 = 0 := by
  have e := (A.face hs x).resolve_left (fun a => h a.1)
  exact ⟨e,by simp [endVec,half_apply,e]⟩

def allowed (p : Time × Y) (y : Y) : Prop :=
  A.dir (A.slide hs p) y ∧ (‖A.endVec hs p.2‖ = 1 ∨ s*(A.e y).val 0 ≤ 0)

theorem allowed_full (p : Time × Y) : ∃ y, A.allowed hs p y := by
  obtain ⟨y,h,hz⟩ := A.direction (A.slide hs p)
  refine ⟨y,h,or_iff_not_imp_left.mpr fun hn => ?_⟩
  by_cases z : A.slide hs p = 0
  · simp [hz z]
  obtain ⟨a,b⟩ := A.interior_face hs hn
  have e := congrFun h 0
  rw [Pi.smul_apply,smul_eq_mul] at e
  apply nonpos_of_mul_nonpos_left _ (norm_pos_iff.mpr z)
  rw [mul_assoc,mul_comm ((A.e y).val 0),← e]
  simp only [slide,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,b]
  rcases hs with rfl|rfl <;> linarith [p.1.property.2]

variable [CompactSpace Y] [T2Space Y]

theorem compress (g : C(Y,Z)) (c : Z) (hg : ∀ y, s*(A.e y).val 0 ≤ 0 → g y = c) :
    ∃ f : C(Time × Y,Z), (∀ x, f (0,x) = g x) ∧
      ∀ x y, A.dir (A.endVec hs x) y → (‖A.endVec hs x‖ = 1 ∨ (A.e y).val 0 = 0) → f (1,x) = g y := by
  have cl : IsClosed {p : (Time × Y) × Y | A.allowed hs p.1 p.2} := by
    refine (A.closed_dir (A.slide_cont hs)).inter (IsClosed.union ?_ ?_)
    · exact isClosed_eq (((A.endVec_cont hs).comp (continuous_snd.comp continuous_fst)).norm)
        continuous_const
    · exact isClosed_le (continuous_const.mul ((continuous_apply 0).comp
        (continuous_subtype_val.comp (A.e.continuous.comp continuous_snd)))) continuous_const
  obtain ⟨f,hf⟩ := descend (A.allowed hs) cl (A.allowed_full hs)
    (⟨fun p => g p.2,by fun_prop⟩ : C((Time × Y) × Y,Z)) (by
      rintro ⟨t,x⟩ y z ⟨hy,ay⟩ ⟨hz,az⟩
      change g y = g z
      by_cases h : A.slide hs (t,x) = 0
      · have ne : ‖A.endVec hs x‖ ≠ 1 := by
          intro e
          rcases A.face hs x with a|a
          · exact a.2 t h
          have hh : A.endVec hs x = 0 := by
            funext i
            by_cases hi : i = 0
            · subst i; simp [endVec,half_apply,a]
            have he : A.endVec hs x i = (A.e x).val i := by simp [endVec,half_apply,hi]
            have m := congrFun h i
            simp only [slide,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,he] at m
            rw [he,Pi.zero_apply]
            linear_combination m
          simp [hh] at e
        rw [hg y (ay.resolve_left ne),hg z (az.resolve_left ne)]
      · rw [A.unique h hy hz])
  refine ⟨f,?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := A.allowed_full hs (0,x)
    have hx := h.1
    rw [A.slide_zero] at hx
    have e := A.unique (show (A.e x).val ≠ 0 by
      intro e; simpa [e] using A.norm x) hx (A.self x)
    subst y
    exact hf _ _ h
  intro x y hy h
  apply hf (1,x) y
  exact ⟨by rwa [A.slide_one],h.imp_right (fun e => by simp [e])⟩

def finalDir (x y : Y) : Prop :=
  A.dir (A.endVec hs x) y ∧ (‖A.endVec hs x‖ = 1 ∨ (A.e y).val 0 = 0)

omit [CompactSpace Y] [T2Space Y] in
theorem final_full (x : Y) : ∃ y, A.finalDir hs x y := by
  obtain ⟨y,hy,hz⟩ := A.direction (A.endVec hs x)
  refine ⟨y,hy,or_iff_not_imp_left.mpr fun hn => ?_⟩
  by_cases h : A.endVec hs x = 0
  · exact hz h
  have e := congrFun hy 0
  rw [(A.interior_face hs hn).2,Pi.smul_apply,smul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (norm_ne_zero_iff.mpr h)

omit [CompactSpace Y] [T2Space Y] in
theorem final_sign {x y : Y} (h : A.finalDir hs x y) : 0 ≤ s*(A.e y).val 0 := by
  rcases h.2 with e|e
  · have m := congrFun h.1 0
    rw [e,one_smul,endVec,half_apply,ite_eq_left rfl] at m
    rw [← m]
    rcases hs with rfl|rfl <;> linarith [cubeCoord (A.e x) 0]
  · simp [e]

def radius (x : Y) : Time :=
  ⟨‖A.endVec hs x‖,norm_nonneg _,bound (half k s hs (A.e x))⟩

theorem restore (H : C(Time × Y,Z)) (c : Z)
    (hH : ∀ y, (A.e y).val 0 = 0 → H (0,y) = c) :
    ∃ g : C(Time × Y,Z), ∀ t x y, A.finalDir hs x y →
      g (t,x) = H (t*A.radius hs x,y) := by
  have cl : IsClosed {p : (Time × Y) × Y | A.finalDir hs p.1.2 p.2} := by
    refine (A.closed_dir ((A.endVec_cont hs).comp continuous_snd)).inter (IsClosed.union ?_ ?_)
    · exact isClosed_eq (((A.endVec_cont hs).comp (continuous_snd.comp continuous_fst)).norm)
        continuous_const
    · exact isClosed_eq ((continuous_apply 0).comp
        (continuous_subtype_val.comp (A.e.continuous.comp continuous_snd))) continuous_const
  have cr : Continuous (A.radius hs) := ((A.endVec_cont hs).norm).subtype_mk _
  let f : C((Time × Y) × Y,Z) := ⟨fun p => H (p.1.1 * A.radius hs p.1.2,p.2), by fun_prop⟩
  obtain ⟨g,hg⟩ := descend (fun p : Time × Y => A.finalDir hs p.2) cl
    (fun p => A.final_full hs p.2) f (by
      rintro ⟨t,x⟩ y z ⟨hy,ay⟩ ⟨hz,az⟩
      change H (t * A.radius hs x,y) = H (t * A.radius hs x,z)
      by_cases h : A.endVec hs x = 0
      · have ne : ‖A.endVec hs x‖ ≠ 1 := by simp [h]
        have e : A.radius hs x = 0 := Subtype.ext (by simp [radius,h])
        rw [e,mul_zero,hH y (ay.resolve_left ne),hH z (az.resolve_left ne)]
      · rw [A.unique h hy hz])
  exact ⟨g,fun t x y h => hg (t,x) y h⟩

theorem move (G H : C(Time × Y,Z)) (c : Z)
    (hg : ∀ y, s*(A.e y).val 0 ≤ 0 → G (1,y) = c)
    (matchH : ∀ y, 0 ≤ s*(A.e y).val 0 → G (1,y) = H (0,y)) :
    ∃ g : C(Time × Y,Z), (∀ x, g (0,x) = G (0,x)) ∧
      ∀ x y, A.finalDir hs x y → g (1,x) = H (A.radius hs x,y) := by
  have eh (y) (e : (A.e y).val 0 = 0) : H (0,y) = c :=
    (matchH y (by simp [e])).symm.trans (hg y (by simp [e]))
  obtain ⟨f,hf,hf'⟩ := A.compress hs ⟨fun y => G (1,y),by fun_prop⟩ c hg
  obtain ⟨g,eg⟩ := A.restore hs H c eh
  have eq (x) : f (1,x) = g (0,x) := by
    obtain ⟨y,e⟩ := A.final_full hs x
    rw [eg _ _ _ e,zero_mul]
    exact (hf' x y e.1 e.2).trans (matchH y (A.final_sign hs e))
  let b : C(Time × Y,Z) := ⟨splice f g,splice_cont f.continuous g.continuous eq⟩
  have m (x) : G (1,x) = b (0,x) := ((splice_zero f g x).trans (hf x)).symm
  refine ⟨⟨splice G b,splice_cont G.continuous b.continuous m⟩,splice_zero G b,?_⟩
  intro x y hy
  exact (splice_one G b x).trans ((splice_one f g x).trans ((eg 1 x y hy).trans (by rw [one_mul])))

end Rim

theorem join [CompactSpace Y] [T2Space Y] (A : Rim Y k) (L R H : C(Time × Y,Z)) (c : Z)
    (lc : ∀ y, 0 ≤ (A.e y).val 0 → L (1,y) = c)
    (rc : ∀ y, (A.e y).val 0 ≤ 0 → R (1,y) = c)
    (lh : ∀ y, (A.e y).val 0 ≤ 0 → L (1,y) = H (0,y))
    (rh : ∀ y, 0 ≤ (A.e y).val 0 → R (1,y) = H (0,y)) :
    ∃ U V : C(Time × Y,Z),
      (∀ x, U (0,x) = L (0,x)) ∧ (∀ x, V (0,x) = R (0,x)) ∧
      (∀ x y, leftHalf k (A.e x) = A.e y → U (1,x) = H (1,y)) ∧
      (∀ x y, rightHalf k (A.e x) = A.e y → V (1,x) = H (1,y)) ∧
      ∀ x y, leftHalf k (A.e x) = rightHalf k (A.e y) → U (1,x) = V (1,y) := by
  obtain ⟨U,hu,eu⟩ := A.move (.inl rfl) L H c (fun y e => lc y (by linarith))
    (fun y e => lh y (by linarith))
  obtain ⟨V,hv,ev⟩ := A.move (.inr rfl) R H c (fun y e => rc y (by linarith))
    (fun y e => rh y (by linarith))
  have outer {s : ℝ} (hs : s = -1 ∨ s = 1) {x y : Y} (e : half k s hs (A.e x) = A.e y) :
      A.finalDir hs x y ∧ A.radius hs x = 1 := by
    have a : A.endVec hs x = (A.e y).val := congrArg Subtype.val e
    have b : ‖A.endVec hs x‖ = 1 := a ▸ A.norm y
    exact ⟨⟨by rw [a]; exact A.self y,.inl b⟩,Subtype.ext b⟩
  refine ⟨U,V,hu,hv,?_,?_,?_⟩
  · intro x y e
    obtain ⟨h,r⟩ := outer (.inl rfl) e
    rw [eu x y h,r]
  · intro x y e
    obtain ⟨h,r⟩ := outer (.inr rfl) e
    rw [ev x y h,r]
  intro x y e
  have eq : A.endVec (.inl rfl) x = A.endVec (.inr rfl) y := congrArg Subtype.val e
  obtain ⟨z,hz⟩ := A.final_full (.inl rfl) x
  have hz' : A.finalDir (.inr rfl) y z := by
    unfold Rim.finalDir
    rw [← eq]
    exact hz
  rw [eu _ _ hz,ev _ _ hz',show A.radius (.inl rfl) x = A.radius (.inr rfl) y from
    Subtype.ext (congrArg norm eq)]

def ofSphere (S : FramedSumSpec.Sphere P) : Rim P P.dim where
  e := S.rim
  inj := rim_injective S
  onto := S.boundary
  equator := by
    let i : Fin (P.dim+1) := ⟨1,Nat.lt_succ_of_le (Nat.le_trans (by decide : 1 ≤ 3) S.pos)⟩
    have n : ‖(Pi.single i (1:ℝ) : E (P.dim+1))‖ = 1 := by rw [Pi.norm_single,norm_one]
    let d : Disk P.dim := ⟨Pi.single i 1,by rw [Metric.mem_closedBall,dist_zero_right,n]⟩
    have m : d ∈ range S.rim := by rw [S.boundary]; exact n
    obtain ⟨y,hy⟩ := m
    exact ⟨y,by rw [hy]; exact Pi.single_eq_of_ne (show (0 : Fin (P.dim+1)) ≠ i by
      intro e; have := congrArg Fin.val e; exact Nat.zero_ne_one this) (1:ℝ)⟩

theorem sign_iff (S : FramedSumSpec.Sphere P) (x : P) :
    (0 ≤ (S.rim x).val 0 ↔ 0 ≤ S.radial x 0) ∧
    ((S.rim x).val 0 ≤ 0 ↔ S.radial x 0 ≤ 0) := by
  have pos : 0 < ‖S.radial x‖ := by
    apply norm_pos_iff.mpr
    intro e
    have h := Meridian.unit S x
    simp [e] at h
  rw [S.coord,Pi.smul_apply,smul_eq_mul]
  constructor <;> constructor <;> intro h <;> nlinarith [inv_pos.mpr pos]

end RimMotion

namespace Comparison
open Meridian

def Fits (S : FramedSumSpec.Sphere P) (f : C(P, Total b))
    (N : Fin P.dim → P → E R.M.dim) (x : P) (p : Point P b) : Prop :=
  p.lift = f x ∧ Prescribed S f N x p.frame

theorem from_hemispheres [ConnectedSpace R.M] {ε u d : ℝ} {K T : P ≃ P}
    (B : Tube l r o ε) (C : Cuts S ε u d K T)
    (L R' H : C(Time × P,Point P b)) (c : Point P b)
    (hl : ∀ x, Fits S l.lift l.N x (L (0,x)))
    (hr : ∀ x, Fits S r.lift r.N x (R' (0,x)))
    (he : ∀ x, Fits S (B.source C) (B.normals d K T) x (H (1,x)))
    (lc : ∀ y, 0 ≤ S.radial y 0 → L (1,y) = c)
    (rc : ∀ y, S.radial y 0 ≤ 0 → R' (1,y) = c)
    (lh : ∀ y, S.radial y 0 ≤ 0 → L (1,y) = H (0,y))
    (rh : ∀ y, 0 ≤ S.radial y 0 → R' (1,y) = H (0,y)) (j : ℕ) :
    Compatible B C j := by
  let : CompactSpace P := S.closed.1
  obtain ⟨U,V,eu,ev,ou,ov,seam⟩ := RimMotion.join (RimMotion.ofSphere S) L R' H c
    (fun y h => lc y ((RimMotion.sign_iff S y).1.mp h))
    (fun y h => rc y ((RimMotion.sign_iff S y).2.mp h))
    (fun y h => lh y ((RimMotion.sign_iff S y).2.mp h))
    (fun y h => rh y ((RimMotion.sign_iff S y).1.mp h))
  have a (x) : Fits S l.lift l.N x (U (0,x)) := by rw [eu]; exact hl x
  have e (x) : Fits S r.lift r.N x (V (0,x)) := by rw [ev]; exact hr x
  apply compatible B C (Point.motion l U (fun x => (a x).1) (fun x => (a x).2))
    (Point.motion r V (fun x => (e x).1) (fun x => (e x).2)) _ _ _ j
  · intro x y h
    change Fits S (B.source C) (B.normals d K T) y (U (1,x))
    rw [ou x y h]
    exact he y
  · intro x y h
    change Fits S (B.source C) (B.normals d K T) y (V (1,x))
    rw [ov x y h]
    exact he y
  · intro x y h
    exact ⟨congrArg Point.lift (seam x y h),congrArg Point.frame (seam x y h)⟩

end Comparison

namespace Comparison

variable {a : Sheet S R b h} {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}

def tangentFrame (fr : Framing f N) (x : P) :
    (E P.dim × E P.dim) ≃ₗ[ℝ] E R.M.dim :=
  LinearEquiv.ofBijective {
    toFun q := derivative f x q.1 + ∑ i, q.2 i • N i x
    map_add' u v := by
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
      abel
    map_smul' t u := by simp [smul_add,Finset.smul_sum,mul_smul] } (fr.2 x)

def swapRadial (k : ℕ) : ((E k × ℝ) × E k) ≃ₗ[ℝ] ((E k × E k) × ℝ) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def canonical (a : Sheet S R b h) (fr : Framing f N) (x : P) : Point P b :=
  ⟨f x,((coords a x).prodCongr (LinearEquiv.refl ℝ _)).trans
    ((swapRadial P.dim).trans ((tangentFrame fr x).prodCongr (LinearEquiv.refl ℝ _)))⟩

theorem canonical_fits (a : Sheet S R b h) (fr : Framing f N) (x : P) :
    Fits S f N x (canonical a fr x) := by
  refine ⟨rfl,?_⟩
  intro w t r
  change (tangentFrame fr x ((coords a x (polar S x (w,t))).1,r),
    (coords a x (polar S x (w,t))).2) = _
  rw [show coords a x (polar S x (w,t)) = (w,t) from (coords a x).apply_symm_apply _]
  rfl

theorem fits_unique (a : Sheet S R b h) {x : P} {p q : Point P b}
    (hp : Fits S f N x p) (hq : Fits S f N x q) : p = q := by
  obtain ⟨u,F⟩ := p
  obtain ⟨v,G⟩ := q
  have e : u = v := hp.1.trans hq.1.symm
  subst v
  congr 1
  apply LinearEquiv.ext
  rintro ⟨l,r⟩
  obtain ⟨⟨w,t⟩,rfl⟩ := (polar_bij a x).2 l
  exact (hp.2 w t r).trans (hq.2 w t r).symm

open IntersectionFundamental (coord triv)
open BandOrientation (columns columns_apply)

theorem add_normals {Y : Type} [TopologicalSpace Y] (fr : Framing f N)
    (x : C(Y,P)) (r : C(Y,E P.dim)) (v : Y → E R.M.dim)
    (cv : Continuous fun y => (⟨baseMap f (x y),v y⟩ : TangentBundle R.M.model R.M)) :
    Continuous fun y => (⟨baseMap f (x y),v y + ∑ i, r y i • N i (x y)⟩ :
      TangentBundle R.M.model R.M) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have u := (FiberBundle.continuousAt_totalSpace _ _).mp (cv.continuousAt (x:=y))
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨u.1,?_⟩
  have m := ((BandOrientation.normal_cont fr (x y)).comp x.continuous.continuousAt).clm_apply
    r.continuous.continuousAt
  apply (u.2.add m).congr
  let t := triv (baseMap f (x y))
  have e : baseMap f (x y) ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  filter_upwards [u.1.preimage_mem_nhds (t.open_baseSet.mem_nhds e)] with z hz
  change baseMap f (x z) ∈ t.baseSet at hz
  let w := columns (fun i => N i (x z)) (r z)
  change (t ⟨baseMap f (x z),v z⟩).2 + t.continuousLinearMapAt ℝ (baseMap f (x z)) w =
    (t ⟨baseMap f (x z),v z + ∑ i, r z i • N i (x z)⟩).2
  have ew : w = ∑ i, r z i • N i (x z) := columns_apply _ _
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ hz (v z),← map_add,
    t.continuousLinearMapAt_apply_of_mem ℝ hz,ew]

theorem canonical_continuous (a : Sheet S R b h) (sm : GEO12.Smooth P R.M (baseMap f))
    (fr : Framing f N) : Continuous (canonical a fr) := by
  apply Point.continuous_of_eval f.continuous
  let Y := P × Point.Input P
  let x : C(Y,P) := ⟨Prod.fst,continuous_fst⟩
  let l : C(Y,E (P.dim+1)) := ⟨fun p => p.2.1,by fun_prop⟩
  let r : C(Y,E P.dim) := ⟨fun p => p.2.2,by fun_prop⟩
  obtain ⟨ct,cr⟩ := coords_cont a x l
  exact (add_normals fr x r (fun y => derivative f (x y) (coords a (x y) (l y)).1)
    ((sm.continuous_tangentMap (by simp)).comp ct)).prodMk cr

end Comparison

namespace Comparison

def familyStretch (z : ℝ × E (k+1)) := stretch z.1 z.2

theorem family_smooth {d : ℝ} (hd : |d| < 1) {v : E (k+1)} (hv : |v 0| ≤ 1) :
    ContDiffAt ℝ ∞ (familyStretch (k:=k)) (d,v) := by
  have pos := den_pos hd hv
  have hp : 0 < 1 - d^2 := by nlinarith [abs_nonneg d,sq_abs d]
  have root : ContDiffAt ℝ ∞ (fun p : ℝ × E (k+1) => Real.sqrt (1-p.1^2)) (d,v) :=
    (contDiffAt_const.sub (contDiffAt_fst.pow 2)).sqrt hp.ne'
  rw [contDiffAt_pi]
  intro i
  unfold familyStretch stretch
  by_cases hi : i = 0
  · simp only [ite_eq_left hi,shift]
    fun_prop (disch := first | exact pos.ne' | exact hp.ne')
  simp only [ite_eq_right hi]
  fun_prop (disch := first | exact pos.ne' | exact hp.ne')

theorem family_differential {d : ℝ} (hd : |d| < 1) (S : FramedSumSpec.Sphere P)
    {e : P ≃ P} (sm : ContMDiff P.model P.model ∞ e)
    (rad : ∀ x, S.radial (e x) = stretch d (S.radial x)) (x : P) (w : Tangent P x) :
    NormalSpec.derivative P S.radial (e x) (mfderiv P.model P.model e x w) =
      fderiv ℝ familyStretch (d,S.radial x) (0,NormalSpec.derivative P S.radial x w) := by
  let g : E (P.dim+1) → ℝ × E (P.dim+1) := fun v => (d,v)
  have dg : HasFDerivAt g ((0 : E (P.dim+1) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))
      (S.radial x) := (hasFDerivAt_const d _).prodMk (hasFDerivAt_id _)
  have ff := family_smooth hd (abs_le.mpr (latitude_bounds S x))
  have dh := (ff.differentiableAt (by simp)).hasFDerivAt.comp (S.radial x) dg
  have h1 := mfderiv_comp x ((S.smooth (e x)).mdifferentiableAt (by simp))
    ((sm x).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp x (dh.differentiableAt.mdifferentiableAt)
    ((S.smooth x).mdifferentiableAt (by simp))
  rw [show S.radial ∘ e = (familyStretch ∘ g) ∘ S.radial from funext rad] at h1
  rw [mfderiv_eq_fderiv,dh.fderiv] at h2
  exact DFunLike.congr_fun (h1.symm.trans h2) w


def pullLift (a : Sheet S R b h) (e : P ≃ P) (se : ContMDiff P.model P.model ∞ e) :
    C(P,Total b) := ⟨a.lift ∘ e,a.lift.continuous.comp se.continuous⟩

theorem pullFraming (a : Sheet S R b h) (e : P ≃ P) (se : ContMDiff P.model P.model ∞ e)
    (si : ContMDiff P.model P.model ∞ e.symm) :
    Framing (pullLift a e se) (fun i => a.N i ∘ e) :=
  ⟨fun i x => (FramedAt.pull a e se si x).columns i,fun x => (FramedAt.pull a e se si x).basis⟩

theorem pull_eval (a : Sheet S R b h) {d : ℝ} (hd : |d| < 1)
    {e : P ≃ P} (se : ContMDiff P.model P.model ∞ e)
    (si : ContMDiff P.model P.model ∞ e.symm)
    (rad : ∀ x, S.radial (e x) = stretch d (S.radial x))
    (x : P) (l : E (P.dim+1)) (r : E P.dim) :
    (canonical a (pullFraming a e se si) x).eval (l,r) =
      (canonical a a.framed (e x)).eval
        (fderiv ℝ familyStretch (d,S.radial x)
          (0,NormalSpec.derivative P S.radial x (coords a x l).1) +
          (coords a x l).2 • S.radial (e x),r) := by
  obtain ⟨⟨w,t⟩,rfl⟩ := (polar_bij a x).2 l
  rw [show coords a x (polar S x (w,t)) = (w,t) from (coords a x).apply_symm_apply _,
    ← family_differential hd S se rad x w]
  let v := mfderiv P.model P.model e x w
  have ee : derivative (pullLift a e se) x w = derivative a.lift (e x) v :=
    DFunLike.congr_fun (mfderiv_comp x ((a.immersed.1 (e x)).mdifferentiableAt (by simp))
      ((se x).mdifferentiableAt (by simp))) w
  let p := canonical a (pullFraming a e se si) x
  let q := canonical a a.framed (e x)
  have E : p.frame (polar S x (w,t),r) = q.frame (polar S (e x) (v,t),r) := by
    rw [(canonical_fits a (pullFraming a e se si) x).2 w t r,
      (canonical_fits a a.framed (e x)).2 v t r,ee]
    rfl
  change ((⟨down p.lift,(p.frame (polar S x (w,t),r)).1⟩ : TangentBundle R.M.model R.M),
    (p.frame (polar S x (w,t),r)).2) = _
  rw [E]
  rfl

set_option synthInstance.maxHeartbeats 160000 in
theorem reparam (a : Sheet S R b h) {d : ℝ} (hd : |d| < 1) {e : P ≃ P}
    (se : ContMDiff P.model P.model ∞ e) (si : ContMDiff P.model P.model ∞ e.symm)
    (rad : ∀ x, S.radial (e x) = stretch d (S.radial x)) :
    ∃ G : C(Time × P, Point P b), (∀ x, Fits S a.lift a.N x (G (0,x))) ∧
      ∀ x, G (1,x) = canonical a (pullFraming a e se si) x := by
  let D := fun t : Time => t.val * d
  have cd : Continuous D := by unfold D; fun_prop
  have hd' (t : Time) : |D t| < 1 := by
    rw [show D t = t.val*d from rfl,abs_mul,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt hd
  choose L sl el using fun t => latitude_stretch S (hd' t)
  let p := fun x : Time × P => (D x.1,S.radial x.2)
  have cp : Continuous p := (cd.comp continuous_fst).prodMk (S.smooth.continuous.comp continuous_snd)
  have sm (x) : ContDiffAt ℝ ∞ familyStretch (p x) :=
    family_smooth (hd' _) (abs_le.mpr (latitude_bounds S x.2))
  have ce : Continuous fun x : Time × P => L x.1 x.2 := by
    apply S.emb.continuous_iff.mpr
    rw [show S.radial ∘ (fun x : Time × P => L x.1 x.2) = familyStretch ∘ p from
      funext fun x => el _ _]
    exact continuous_iff_continuousAt.mpr fun x => (sm x).continuousAt.comp cp.continuousAt
  have cf : Continuous fun x => fderiv ℝ familyStretch (p x) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((sm x).continuousAt_fderiv (by simp)).comp cp.continuousAt
  let g := fun x : Time × P => canonical a (pullFraming a (L x.1) (sl x.1).1 (sl x.1).2.1) x.2
  have cg : Continuous g := by
    apply Point.continuous_of_eval (a.lift.continuous.comp ce)
    let Y := (Time × P) × Point.Input P
    let x : C(Y,P) := ⟨fun y => y.1.2,by fun_prop⟩
    let l : C(Y,E (P.dim+1)) := ⟨fun y => y.2.1,by fun_prop⟩
    obtain ⟨ct,cr⟩ := coords_cont a x l
    have cw : Continuous fun y => NormalSpec.derivative P S.radial (x y) (coords a (x y) (l y)).1 :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E (P.dim+1))).continuous.snd.comp
        ((S.smooth.continuous_tangentMap (by simp)).comp ct)
    have cu := ((cf.comp (continuous_fst (Y:=Point.Input P))).clm_apply
      ((continuous_const (y:=(0:ℝ))).prodMk cw)).add
      (cr.smul (S.smooth.continuous.comp (ce.comp continuous_fst)))
    apply (Point.continuous_apply
      ((canonical_continuous a a.immersed.1 a.framed).comp (ce.comp continuous_fst))
      (cu.prodMk (continuous_snd.comp continuous_snd))).congr
    intro y
    exact (pull_eval a (hd' y.1.1) (sl y.1.1).1 (sl y.1.1).2.1 (el y.1.1) _ _ _).symm
  refine ⟨⟨g,cg⟩,?_,?_⟩
  · have ez : (L 0 : P → P) = id := by
      funext x
      apply S.emb.injective
      rw [el]
      ext i
      simp [D,stretch,shift]
      rintro rfl; rfl
    intro x
    have eq := canonical_fits a (pullFraming a (L 0) (sl 0).1 (sl 0).2.1) x
    have eqf : pullLift a (L 0) (sl 0).1 = a.lift := ContinuousMap.ext fun y =>
      congrArg a.lift (congrFun ez y)
    have eqn : (fun i => a.N i ∘ L 0) = a.N := by rw [ez]; rfl
    change Fits S a.lift a.N x (canonical a (pullFraming a (L 0) (sl 0).1 (sl 0).2.1) x)
    exact (congrArg₂ (fun f N => Fits S f N x (canonical a (pullFraming a (L 0) (sl 0).1 (sl 0).2.1) x)) eqf eqn).mp eq
  · have eo : L 1 = e := by
      apply Equiv.ext
      intro x
      apply S.emb.injective
      rw [el,rad,show D 1 = d by simp [D]]
    intro x
    subst e
    rfl

end Comparison

namespace Meridian

open Comparison Cuts

structure Profile (k : ℕ) where
  z : TubePoint k
  v : ℝ
  D : ℝ
  H : ℝ
  a : ℝ
  n : ℝ

namespace Profile
variable {ε : ℝ} {x : P} {p : Profile P.dim}
structure Valid (S : FramedSumSpec.Sphere P) (ε : ℝ) (x : P) (p : Profile P.dim) : Prop where
  mem : p.z ∈ Cylinder P.dim ε
  pos : 0 < p.v
  bij : ∀ (J : E P.dim ≃ₗ[ℝ] ℝ × E (P.dim-1)) (t : Time),
    Function.Bijective (blendMap (S.radial x) p.a p.n (p.D/p.v) (p.H/p.v)
      (1-t.val) t.val (NormalSpec.derivative P S.radial x) J)

structure Varies {Y : Type} [TopologicalSpace Y] (p : Y → Profile k) : Prop where
  z : Continuous fun y => (p y).z
  v : Continuous fun y => (p y).v
  D : Continuous fun y => (p y).D
  H : Continuous fun y => (p y).H
  a : Continuous fun y => (p y).a
  n : Continuous fun y => (p y).n

def factor (p : Profile k) (t : Time) : ℝ := (1-t.val)*p.v + t.val

theorem factor_pos (hp : Valid S ε x p) (t : Time) : 0 < p.factor t := by
  unfold factor
  rcases t.property.1.eq_or_lt with e|e
  · rw [← e]; simpa using hp.pos
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hp.pos.le) e

variable (B : Tube l r o ε)

def frame (hp : Valid S ε x p) (t : Time) : Tube.LocalIso P.dim :=
  let L := LinearEquiv.smulOfNeZero ℝ (E P.dim) (p.factor t) (factor_pos hp t).ne'
  let Q := (coords l x).trans (L.prodCongr (LinearEquiv.refl ℝ ℝ))
  (Q.prodCongr (LinearEquiv.refl ℝ _)).trans (LinearEquiv.ofBijective _ (hp.bij B.J t))

theorem frame_apply (hp : Valid S ε x p) (t : Time) (w : E (P.dim+1)) (r : E P.dim) :
    frame B hp t (w,r) =
      blend (S.radial x) p.a p.n (p.D/p.v) (p.H/p.v) (1-t.val) t.val
        (p.factor t • NormalSpec.derivative P S.radial x (coords l x w).1)
        (coords l x w).2 (B.J r) := by
  rw [← map_smul]
  rfl

theorem shrink_mem (hp : Valid S ε x p) (t : Time) :
    (1-t.val) • p.z ∈ Cylinder P.dim ε := by
  obtain ⟨⟨a,b⟩,c,d⟩ := hp.mem
  have u := sub_nonneg.mpr t.property.2
  have v : 1-t.val ≤ 1 := sub_le_self _ t.property.1
  have le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (w : W) :
      ‖(1-t.val) • w‖ ≤ ‖w‖ := by
    rw [norm_smul,Real.norm_of_nonneg u]
    exact mul_le_of_le_one_left (norm_nonneg _) v
  exact ⟨⟨mul_nonneg u a,(mul_le_of_le_one_left a v).trans b⟩,
    (le _).trans_lt c,(le _).trans_lt d⟩

def path (hp : Valid S ε x p) (t : Time) : Point P b :=
  B.atChart _ (shrink_mem hp t) (frame B hp t)

theorem frame_end (hp : Valid S ε x p) (w : E (P.dim+1)) (r : E P.dim) :
    frame B hp 1 (w,r) = ((w 0,tail P.dim w,(B.J r).2),-(B.J r).1) := by
  rw [frame_apply]
  have e : NormalSpec.derivative P S.radial x (coords l x w).1 +
      (coords l x w).2 • S.radial x = w := (coords l x).symm_apply_apply w
  have e0 := congrFun e 0
  have et := congrArg (tail P.dim) e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e0
  rw [map_add,map_smul] at et
  simp [factor,blend,e0,et]

theorem end_eq {y : P} {q : Profile P.dim} (hp : Valid S ε x p) (hq : Valid S ε y q) :
    path B hp 1 = path B hq 1 := by
  have eq : frame B hp 1 = frame B hq 1 := by
    apply LinearEquiv.ext
    rintro ⟨w,r⟩
    rw [frame_end,frame_end]
  have z : (1-(1:Time).val) • p.z = (1-(1:Time).val) • q.z := by simp
  unfold path
  simp only [eq]
  congr 1

theorem continuous_blend {Y : Type} [TopologicalSpace Y] {p : Y → Profile k}
    (hp : Varies p) (h : ∀ y, 0 < (p y).v)
    {x w : Y → E (k+1)} {q : Y → ℝ} {r : Y → ℝ × E (k-1)} {t : Y → Time}
    (cx : Continuous x) (cw : Continuous w) (cq : Continuous q) (cr : Continuous r)
    (ct : Continuous t) :
    Continuous fun y => blend (x y) (p y).a (p y).n ((p y).D/(p y).v) ((p y).H/(p y).v)
      (1-(t y).val) (t y).val ((p y).factor (t y) • w y) (q y) (r y) := by
  have ca := hp.a
  have cn := hp.n
  have cv := hp.v
  have cd := hp.D
  have ch := hp.H
  unfold blend factor
  fun_prop (disch := exact fun y => (h y).ne')

theorem Varies.comp {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    {p : Y → Profile k} (hp : Varies p) {g : W → Y} (cg : Continuous g) :
    Varies (p ∘ g) :=
  ⟨hp.z.comp cg,hp.v.comp cg,hp.D.comp cg,hp.H.comp cg,hp.a.comp cg,hp.n.comp cg⟩

set_option synthInstance.maxHeartbeats 160000 in
theorem path_continuous {Y : Type} [TopologicalSpace Y]
    {p : Y → Profile P.dim} {x : Y → P} {t : Y → Time}
    (hp : ∀ y, Valid S ε (x y) (p y)) (cp : Varies p) (cx : Continuous x)
    (ct : Continuous t) : Continuous fun y => path B (hp y) (t y) := by
  apply B.atChart_continuous (fun y => (1-(t y).val) • (p y).z)
    (fun y => shrink_mem (hp y) (t y)) (fun y => frame B (hp y) (t y))
    ((continuous_const.sub (continuous_subtype_val.comp ct)).smul cp.z)
  let U := Y × Point.Input P
  let X : C(U,P) := ⟨fun u => x u.1,cx.comp continuous_fst⟩
  let W : C(U,E (P.dim+1)) := ⟨fun u => u.2.1,by fun_prop⟩
  obtain ⟨cw,cq⟩ := coords_cont l X W
  have cd : Continuous fun u => NormalSpec.derivative P S.radial (X u) (coords l (X u) (W u)).1 :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E (P.dim+1))).continuous.snd.comp
      ((S.smooth.continuous_tangentMap (by simp)).comp cw)
  have cr : Continuous fun u : U => B.J u.2.2 :=
    B.J.toContinuousLinearEquiv.continuous.comp (continuous_snd.comp continuous_snd)
  apply (continuous_blend (cp.comp (continuous_fst (Y:=Point.Input P)))
    (fun y => (hp y.1).pos) (S.smooth.continuous.comp X.continuous) cd cq cr
    (ct.comp continuous_fst)).congr
  intro y
  exact (frame_apply B (hp y.1) (t y.1) y.2.1 y.2.2).symm

def initial (p : Profile k) (x w : E (k+1)) (r : ℝ × E (k-1)) : TubePoint k :=
  (p.a*p.v*w 0+p.n*r.1,p.D • tail k w + (p.H*w 0+p.a*r.1) • tail k x,r.2)

theorem frame_zero (hp : Valid S ε x p) (w : Tangent P x) (q : ℝ) (r : E P.dim) :
    frame B hp 0 (polar S x (w,q),r) =
      (p.initial (S.radial x) (NormalSpec.derivative P S.radial x w) (B.J r),q) := by
  rw [frame_apply,show coords l x (polar S x (w,q)) = (w,q) from (coords l x).apply_symm_apply _]
  have v := hp.pos.ne'
  simp [initial,blend,factor,smul_smul,← mul_assoc,v]

theorem path_zero (hp : Valid S ε x p) :
    path B hp 0 = B.atChart p.z hp.mem (frame B hp 0) := by
  unfold path
  congr 1
  simp

theorem path_fits {f : C(P,Total b)} {N : Fin P.dim → P → E R.M.dim}
    (hp : Valid S ε x p) (e : B.G p.z = f x)
    (eq : ∀ (w : Tangent P x) (r : E P.dim),
      pushColumn (R:=R) B.G p.z
        (p.initial (S.radial x) (NormalSpec.derivative P S.radial x w) (B.J r)) =
      derivative f x w + ∑ i, r i • N i x) :
    Fits S f N x (path B hp 0) := by
  rw [path_zero]
  refine ⟨e,?_⟩
  intro w t r
  change (B.velocity p.z hp.mem (frame B hp 0 (polar S x (w,t),r)).1,
    (frame B hp 0 (polar S x (w,t),r)).2) = _
  rw [frame_zero]
  exact Prod.ext (eq w r) rfl

end Profile
end Meridian

namespace Meridian.Profile
open Comparison Cuts

variable {ε u d : ℝ} {L T : P ≃ P} {x : P}
variable (B : Tube l r o ε) (C : Cuts S ε u d L T)

def surface (f g : ℝ → ℝ) (x : E (k+1)) : TubePoint k :=
  (f (x 0),g (x 0) • tail k x,0)

def profile (f g v a n : ℝ → ℝ) (x : E (k+1)) : Profile k :=
  ⟨surface f g x,v (x 0),g (x 0),deriv g (x 0),a (x 0),n (x 0)⟩

def col (a n : ℝ) (x : E (k+1)) : ℝ × E (k-1) →ₗ[ℝ] TubePoint k where
  toFun r := (n*r.1,(a*r.1) • tail k x,r.2)
  map_add' r s := by simp [mul_add,add_smul]
  map_smul' c r := by simp [mul_smul,mul_left_comm,smul_comm a c]

theorem surface_diff {f g : ℝ → ℝ} {x : E (k+1)}
    (hf : DifferentiableAt ℝ f (x 0)) (hg : DifferentiableAt ℝ g (x 0)) :
    DifferentiableAt ℝ (surface f g) x ∧ ∀ w,
    fderiv ℝ (surface f g) x w = (deriv f (x 0)*w 0,
      g (x 0) • tail k w + (deriv g (x 0)*w 0) • tail k x,0) := by
  let L : E (k+1) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have df := hf.hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt
  have dg := hg.hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt
  have h := df.prodMk ((dg.smul (tail k).hasFDerivAt).prodMk
    (hasFDerivAt_const (𝕜:=ℝ) (0 : E (k-1)) x))
  refine ⟨h.differentiableAt,fun w => ?_⟩
  change fderiv ℝ (fun x : E (k+1) => (f (x 0),g (x 0) • tail k x,(0 : E (k-1)))) x w = _
  rw [show fderiv ℝ (fun x : E (k+1) => (f (x 0),g (x 0) • tail k x,(0 : E (k-1)))) x = _ from h.fderiv]
  simp [L,mul_comm]

theorem surface_fits {f g v a n : ℝ → ℝ} {F : C(P, Total b)} {N : Fin P.dim → P → E R.M.dim}
    (hp : Valid S ε x (profile f g v a n (S.radial x)))
    (hf : DifferentiableAt ℝ f (S.radial x 0)) (hg : DifferentiableAt ℝ g (S.radial x 0))
    (hav : a (S.radial x 0)*v (S.radial x 0) = deriv f (S.radial x 0))
    (he : ∀ᶠ y in 𝓝 x, B.G (surface f g (S.radial y)) = F y)
    (hn : ∀ i, pushColumn (R:=R) B.G (surface f g (S.radial x))
      (col (a (S.radial x 0)) (n (S.radial x 0)) (S.radial x) (B.J (Pi.single i 1))) = N i x) :
    Fits S F N x (path B hp 0) := by
  apply path_fits B hp he.self_of_nhds
  intro w r
  let y := S.radial x
  let M := (mfderiv 𝓘(ℝ,TubePoint P.dim) R.M.model (down ∘ B.G) (surface f g y)).toLinearMap
  let A := col (a (y 0)) (n (y 0)) y
  obtain ⟨sd,ed⟩ := surface_diff (x:=y) hf hg
  have ini : (profile f g v a n y).initial y (NormalSpec.derivative P S.radial x w) (B.J r) =
      fderiv ℝ (surface f g) y (NormalSpec.derivative P S.radial x w) + A (B.J r) := by
    rw [ed]
    simp [initial,profile,A,col,y,hav,add_smul,add_assoc]
  have tang : derivative F x w = M (fderiv ℝ (surface f g) y
      (NormalSpec.derivative P S.radial x w)) := by
    have eq : baseMap F =ᶠ[𝓝 x] (down ∘ B.G) ∘ surface f g ∘ S.radial :=
      he.mono fun _ h => congrArg down h.symm
    have d1 := sd.mdifferentiableAt
    have d2 := (S.smooth x).mdifferentiableAt (by simp)
    unfold derivative
    rw [eq.mfderiv_eq,mfderiv_comp x ((B.smooth _ hp.mem).mdifferentiableAt (by simp))
      (d1.comp x d2),mfderiv_comp x d1 d2,mfderiv_eq_fderiv]
    rfl
  let V : E P.dim →ₗ[ℝ] E R.M.dim := M.comp (A.comp B.J.toLinearMap)
  have nr (i) : N i x = V (Pi.single i 1) := (hn i).symm
  change M ((profile f g v a n y).initial y (NormalSpec.derivative P S.radial x w) (B.J r)) = _
  simp only [ini,map_add,tang,nr,sum_columns]
  rfl

theorem profile_varies {Y : Type} [TopologicalSpace Y] {x : Y → E (k+1)}
    (cx : Continuous x) {f g v a n : ℝ → ℝ}
    (cf : ∀ y, ContinuousAt f (x y 0))
    (cg : ∀ y, ContDiffAt ℝ ∞ g (x y 0))
    (cv : ∀ y, ContinuousAt v (x y 0))
    (ca : ∀ y, ContinuousAt a (x y 0))
    (cn : ∀ y, ContinuousAt n (x y 0)) :
    Varies (fun y => profile f g v a n (x y)) := by
  have ct := (continuous_apply 0).comp cx
  have aux (w : ℝ → ℝ) (c : ∀ y, ContinuousAt w (x y 0)) :
      Continuous fun y => w (x y 0) :=
    continuous_iff_continuousAt.mpr fun y => (c y).comp (f:=fun y => x y 0) ct.continuousAt
  have G := aux g fun y => (cg y).continuousAt
  exact ⟨(aux f cf).prodMk ((G.smul ((tail k).continuous.comp cx)).prodMk continuous_const),
    aux v cv,G,aux (deriv g) (fun y =>
      (show ContDiffAt ℝ ∞ (deriv g) _ from (cg y).derivWithin (by simp)).continuousAt),
    aux a ca,aux n cn⟩

def neck (d : ℝ) (x : E (k+1)) :=
  profile axis (scale d) (speed d) (lateralNormal d) (axialNormal d) x

include C in
theorem neck_valid (ht : |S.radial x 0| ≤ 1/2) : Valid S ε x (neck d (S.radial x)) :=
  ⟨C.mem ht,speed_pos ht C.lo C.hi,band_blend C.lo C.hi S x ht⟩

theorem neck_fits (ht : |S.radial x 0| < 1/2) :
    Fits S (B.source C) (B.normals d L T) x (path B (neck_valid C ht.le) 0) := by
  have h : ∀ᶠ y in 𝓝 x, B.splice d L T y = B.band d y := by
    have ct := ((continuous_apply 0).comp S.smooth.continuous).abs
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds ht)] with y hy
    change |S.radial y 0| < 1/2 at hy
    exact B.splice_mid (by linarith [(abs_lt.mp hy).1]) (abs_lt.mp hy).2
  apply surface_fits B _ (axis_smooth.differentiable (by simp) _)
    ((scale_smooth ht.le C.lo C.hi).differentiableAt (by simp))
    (div_mul_cancel₀ _ (speed_pos ht.le C.lo C.hi).ne')
  · exact h.mono fun _ e => congrArg Prod.fst e.symm
  · intro i
    exact congrArg (fun p => p.2 i) h.self_of_nhds.symm

theorem neck_varies {Y : Type} [TopologicalSpace Y] {x : Y → E (k+1)}
    (cx : Continuous x) (hd : 1/2 < d) (he : d < 1) (ht : ∀ y, |x y 0| ≤ 1/2) :
    Varies fun y => neck d (x y) := by
  apply profile_varies cx (fun y => axis_smooth.continuous.continuousAt)
    (fun y => scale_smooth (ht y) hd he) _
    (fun y => (normal_smooth (ht y) hd he).2.continuousAt)
    (fun y => (normal_smooth (ht y) hd he).1.continuousAt)
  intro y
  have s := scale_smooth (ht y) hd he
  have ds : ContDiffAt ℝ ∞ (deriv (scale d)) (x y 0) := s.derivWithin (by simp)
  have da : ContDiffAt ℝ ∞ (deriv axis) (x y 0) := axis_smooth.contDiffAt.derivWithin (by simp)
  have c : ContDiffAt ℝ ∞ (radialSpeed d) (x y 0) := by unfold radialSpeed; fun_prop
  exact ((c.pow 2).add (da.pow 2)).continuousAt.sqrt

end Meridian.Profile

namespace Meridian.Profile
open Comparison Cuts
variable {ε u d s n t : ℝ} {L T : P ≃ P} {x : P}
variable (B : Tube l r o ε) (C : Cuts S ε u d L T)

def width (a t : ℝ) := Real.sqrt (1-a^2)/(1+a*t)
def capVelocity (a n t : ℝ) := n*shift a t*width a t
def cap (s n d : ℝ) (x : E (k+1)) :=
  profile (fun _ => s) (width (n*d)) (capVelocity (n*d) n) (fun _ => 0) (fun _ => n) x

theorem cap_eq (s n d : ℝ) (x : E (k+1)) :
    surface (fun _ => s) (width (n*d)) x = atEnd s (stretch (n*d) x) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  simp [surface,atEnd,tail_apply,stretch,width,div_mul_eq_mul_div]

theorem width_smooth {a : ℝ} (ha : |a| < 1) (ht : |t| ≤ 1) :
    ContDiffAt ℝ ∞ (width a) t :=
  contDiffAt_const.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
    (den_pos ha ht).ne'

theorem width_speed {a : ℝ} (ha : |a| < 1) (ht : |t| ≤ 1) :
    (1-t^2)*deriv (width a) t - t*width a t = -shift a t*width a t := by
  have p := den_pos ha ht
  have e : HasDerivAt (width a) ((0*(1+a*t) - Real.sqrt (1-a^2)*(a*1))/(1+a*t)^2) t :=
    (hasDerivAt_const t (Real.sqrt (1-a^2))).div
      (((hasDerivAt_id' t).const_mul a).const_add 1) p.ne'
  rw [e.deriv,width,shift]
  field_simp
  ring

theorem cap_varies {Y : Type} [TopologicalSpace Y] {x : Y → E (k+1)}
    (cx : Continuous x) (hd : |n*d| < 1) (ht : ∀ y, |x y 0| ≤ 1) :
    Varies fun y => cap s n d (x y) := by
  apply profile_varies cx (fun _ => continuousAt_const)
    (fun y => width_smooth hd (ht y)) _ (fun _ => continuousAt_const) (fun _ => continuousAt_const)
  intro y
  have h : ContinuousAt (shift (n*d)) (x y 0) :=
    (continuousAt_id.add continuousAt_const).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (den_pos hd (ht y)).ne'
  exact (continuousAt_const.mul h).mul (width_smooth hd (ht y)).continuousAt

include C in
theorem abs_d : |d| < 1 := by rw [abs_of_pos (by linarith [C.lo])]; exact C.hi

include C in
theorem cap_bounds (hn : n = 1 ∨ n = -1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : -1/2 ≤ n*S.radial x 0) :
    0 < n*shift (n*d) (S.radial x 0) ∧
    (cap s n d (S.radial x)).z ∈ Cylinder P.dim ε := by
  have h1 : |n*S.radial x 0| ≤ 1 := by
    rcases hn with rfl|rfl <;> simpa using abs_le.mpr (latitude_bounds S x)
  have h2 : |n*d| < 1 := by rcases hn with rfl|rfl <;> simpa using abs_d C
  have eq : n*shift (n*d) (S.radial x 0) = shift d (n*S.radial x 0) := by
    rcases hn with rfl|rfl
    · simp
    simp only [shift,neg_mul,mul_neg]
    ring
  have low : shift d (-1/2) ≤ n*shift (n*d) (S.radial x 0) := by
    rw [eq,← not_lt,shift_lt (abs_d C) h1 (by norm_num)]
    exact not_lt.mpr ht
  have hp : 0 < shift d (-1/2) := (bounds (by norm_num : |(-1/2:ℝ)| ≤ 1/2) C.lo C.hi).2.2.1
  have thin := C.thin (-1/2) (by norm_num)
  have pe := (Real.sqrt_nonneg _).trans_lt thin
  refine ⟨hp.trans_le low,?_⟩
  change surface (fun _ => s) (width (n*d)) (S.radial x) ∈ _
  rw [cap_eq]
  refine ⟨hs,?_,by simpa [atEnd]⟩
  let w := stretch (n*d) (S.radial x)
  have ew := tail_sq (stretch_unit h2 _ (unit S x) (abs_le.mpr (latitude_bounds S x)))
  have ev : (w 0)^2 = (n*shift (n*d) (S.radial x 0))^2 := by
    have nn : n^2 = 1 := by rcases hn with rfl|rfl <;> norm_num
    rw [mul_pow,nn,one_mul]
    rfl
  change ‖tail P.dim w‖ < ε
  rw [pi_norm_lt_iff pe]
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  apply lt_of_le_of_lt _ thin
  apply Real.sqrt_le_sqrt
  apply le_trans (Finset.single_le_sum (f:=fun j => (tail P.dim w j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  rw [show ∑ i, (tail P.dim w i)^2 = 1-(w 0)^2 from ew,ev,radiusSq_left (by norm_num)]
  exact sub_le_sub_left (pow_le_pow_left₀ hp.le low 2) _

include C in
theorem cap_valid (hn : n = 1 ∨ n = -1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : -1/2 ≤ n*S.radial x 0) :
    Valid S ε x (cap s n d (S.radial x)) := by
  obtain ⟨pos,mem⟩ := cap_bounds C hn hs ht
  have hd : |n*d| < 1 := by rcases hn with rfl|rfl <;> simpa using abs_d C
  have ht' := abs_le.mpr (latitude_bounds S x)
  have sq : n^2 = 1 := by rcases hn with rfl|rfl <;> norm_num
  have wp : 0 < width (n*d) (S.radial x 0) :=
    div_pos (Real.sqrt_pos.mpr (by nlinarith [sq_abs (n*d),abs_nonneg (n*d)])) (den_pos hd ht')
  have vp : 0 < capVelocity (n*d) n (S.radial x 0) := mul_pos pos wp
  refine ⟨mem,vp,fun J t => ?_⟩
  apply blend_bij S x J (le_refl 0) (by simpa [cap,profile] using sq) _
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _) (div_pos wp vp)
  · simp only [cap,profile,← mul_div_assoc,← sub_div,width_speed hd ht']
    rw [div_eq_iff vp.ne',capVelocity]
    linear_combination (shift (n*d) (S.radial x 0)*width (n*d) (S.radial x 0))*sq
  · change |S.radial x 0| ≤ 1/2 ∨ ((0:ℝ) = 0 ∧ 0 ≤ S.radial x 0*n)
    rcases hn with rfl|rfl <;> simp only [abs_le] <;> by_cases a : S.radial x 0 ≤ 0
    all_goals first | exact .inl ⟨by linarith,by linarith⟩ | exact .inr ⟨trivial,by linarith⟩

theorem cap_fits (a : Sheet S R b h) (hn : n = 1 ∨ n = -1) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : Attached a s n ε B.J B.G)
    (e : P ≃ P) (se : ContMDiff P.model P.model ∞ e)
    (rad : ∀ y, S.radial (e y) = stretch (n*d) (S.radial y))
    (ht : -1/2 < n*S.radial x 0) :
    Fits S (pullLift a e se) (fun i => a.N i ∘ e) x (path B (cap_valid C hn hs ht.le) 0) := by
  have hd : |n*d| < 1 := by rcases hn with rfl|rfl <;> simpa using abs_d C
  have eq (y : P) (hy : -1/2 ≤ n*S.radial y 0) :
      B.G (surface (fun _ => s) (width (n*d)) (S.radial y)) = a.lift (e y) ∧
      ∀ i, pushColumn (R:=R) B.G (surface (fun _ => s) (width (n*d)) (S.radial y))
        (firstColumn n (B.J (Pi.single i 1))) = a.N i (e y) := by
    obtain ⟨pos,mem⟩ := cap_bounds C hn hs hy
    change surface (fun _ => s) (width (n*d)) (S.radial y) ∈ _ at mem
    rw [cap_eq,← rad] at mem ⊢
    exact ha _ (by rw [rad]; exact pos) mem
  apply surface_fits B _ (differentiableAt_const _)
    ((width_smooth hd (abs_le.mpr (latitude_bounds S x))).differentiableAt (by simp))
    (by simp)
  · have ct : Continuous fun y => n*S.radial y 0 :=
      continuous_const.mul ((continuous_apply 0).comp S.smooth.continuous)
    filter_upwards [ct.continuousAt.eventually (lt_mem_nhds ht)] with y hy
    exact (eq y hy.le).1
  · intro i
    have ec : col 0 n (S.radial x) (B.J (Pi.single i 1)) =
        firstColumn n (B.J (Pi.single i 1)) := by simp [col,firstColumn]
    rw [ec]
    exact (eq x ht.le).2 i

theorem overlap {x : E (k+1)} (hd : 1/2 < d) (he : d < 1)
    (ht : |x 0| < 1/2) (hn : n = 1 ∨ n = -1) (h : n*x 0 < -1/4)
    (hax : axis (x 0) = s) : cap s n d x = neck d x := by
  have hd' : |n*d| < 1 := by
    have a : |d| < 1 := by rw [abs_of_pos (by linarith)]; exact he
    rcases hn with rfl|rfl <;> simpa using a
  have aux (y : ℝ) (a : |y| ≤ 1/2) (b : n*y < -1/4) :
      width (n*d) y = scale d y ∧ axialNormal d y = n ∧ lateralNormal d y = 0 := by
    rcases hn with rfl|rfl
    · obtain ⟨_,i,j,k⟩ := collar_left a hd he (by linarith)
      exact ⟨by simpa [width] using i.symm,j,k⟩
    · obtain ⟨_,i,j,k⟩ := collar_right a hd he (by linarith)
      exact ⟨by simpa [width,sub_eq_add_neg] using i.symm,j,k⟩
  obtain ⟨D,N,A⟩ := aux _ ht.le h
  have du : width (n*d) =ᶠ[𝓝 (x 0)] scale d := by
    have ct : Continuous fun y : ℝ => n*y := continuous_const.mul continuous_id
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht),
      ct.continuousAt.eventually (gt_mem_nhds h)] with y hy by'
    exact (aux y hy.le by').1
  have dr : radialSpeed d (x 0) = -shift (n*d) (x 0)*width (n*d) (x 0) := by
    rw [radialSpeed,← du.deriv_eq,← D]
    exact width_speed hd' (ht.le.trans (by norm_num))
  have nv : n*speed d (x 0) = -(radialSpeed d (x 0)) :=
    ((div_eq_iff (speed_pos ht.le hd he).ne').mp N).symm
  have v : capVelocity (n*d) n (x 0) = speed d (x 0) := by
    rw [dr] at nv
    have nn : n*n = 1 := by rcases hn with rfl|rfl <;> norm_num
    rw [capVelocity, mul_assoc,show shift (n*d) (x 0)*width (n*d) (x 0) = n*speed d (x 0)
      by rw [nv]; ring,← mul_assoc,nn,one_mul]
  simp only [cap,neck,profile,surface,hax,D,du.deriv_eq,N,A,v]

end Meridian.Profile

namespace Meridian.Profile
open Comparison Cuts
variable {ε u d s n : ℝ} {L T : P ≃ P} {x : P}
variable (B : Tube l r o ε) (C : Cuts S ε u d L T)

def cutoff (a : ℝ) : Time := projIcc 0 1 zero_le_one a

def Result (x : P) (q : Profile P.dim) (a : ℝ) (p z : Point P b) : Prop :=
  (a ≤ 0 → z = p) ∧ (0 ≤ a → ∃ hp : Valid S ε x q, z = path B hp (cutoff a))

theorem same {p p' z z' : Point P b} {q q' : Profile P.dim} {a : ℝ}
    (hz : Result B x q a p z) (hz' : Result B x q' a p' z')
    (left : a ≤ 0 → p = p') (mid : 0 < a → a < 1 → q = q') : z = z' := by
  rcases le_or_gt a 0 with h|h
  · exact (hz.1 h).trans ((left h).trans (hz'.1 h).symm)
  obtain ⟨v,rfl⟩ := hz.2 h.le
  obtain ⟨v',rfl⟩ := hz'.2 h.le
  rcases le_or_gt 1 a with e|e
  · rw [show cutoff a = 1 from projIcc_of_right_le _ e]
    exact end_eq B v v'
  · have := mid h e
    subst q'
    rfl

theorem constant {p z : Point P b} {q : Profile P.dim} {a : ℝ}
    (hz : Result B x q a p z) (ha : 1 ≤ a) {y : P} {p' : Profile P.dim}
    (hp' : Valid S ε y p') : z = path B hp' 1 := by
  obtain ⟨v,rfl⟩ := hz.2 (by linarith)
  rw [show cutoff a = 1 from projIcc_of_right_le _ ha]
  exact end_eq B v hp'

theorem deform (p : P → Point P b) (cp : Continuous p)
    (q : P → Profile P.dim) (a : P → ℝ) (ca : Continuous a)
    (cq : Varies (fun x : {x | 0 ≤ a x} => q x.val))
    (v : ∀ x, 0 ≤ a x → Valid S ε x (q x))
    (start : ∀ x h, path B (v x h) 0 = p x) :
    ∃ g : C(Time × P,Point P b), (∀ x, g (0,x) = p x) ∧
      ∀ x, Result B x (q x) (a x) (p x) (g (1,x)) := by
  let g := fun z : Time × P =>
    if h : 0 ≤ a z.2 then path B (v z.2 h) (z.1*cutoff (a z.2)) else p z.2
  have outside (z : Time × P) (h : a z.2 ≤ 0) : g z = p z.2 := by
    unfold g
    split
    · rw [show cutoff (a z.2) = 0 from projIcc_of_le_left _ h,mul_zero,start]
      assumption
    · rfl
  have cg : Continuous g := by
    let U := {z : Time × P | 0 ≤ a z.2}
    let V := {z : Time × P | a z.2 ≤ 0}
    have hu : IsClosed U := isClosed_le continuous_const (ca.comp continuous_snd)
    have hv : IsClosed V := isClosed_le (ca.comp continuous_snd) continuous_const
    have cu : ContinuousOn g U := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let j : U → {x | 0 ≤ a x} := fun z => ⟨z.val.2,z.property⟩
      have cj : Continuous j := by unfold j; fun_prop
      have cx : Continuous fun z : U => z.val.2 := by fun_prop
      have ct : Continuous fun z : U => z.val.1 * cutoff (a z.val.2) :=
        (continuous_fst.comp continuous_subtype_val).mul (continuous_projIcc.comp (ca.comp cx))
      apply (path_continuous B (fun z : U => v z.val.2 z.property) (cq.comp cj) cx ct).congr
      intro z
      change _ = g z.val
      unfold g
      rw [dite_eq_left (show 0 ≤ a z.val.2 from z.property)]
    have cv : ContinuousOn g V := (cp.comp continuous_snd).continuousOn.congr outside
    apply continuousOn_univ.mp
    exact (cu.union_of_isClosed cv hu hv).mono fun z _ => le_total 0 (a z.2)
  refine ⟨⟨g,cg⟩,?_,?_⟩
  · intro x
    change g (0,x) = p x
    unfold g
    split
    · rw [zero_mul,start]
      assumption
    · rfl
  intro x
  refine ⟨outside (1,x),fun h => ⟨v x h,?_⟩⟩
  change g (1,x) = _
  unfold g
  rw [dite_eq_left h,one_mul]

def ramp (a : ℝ) := 15*(2/5+a)
def old (a : Sheet S R b h) (e : P ≃ P) (se : ContMDiff P.model P.model ∞ e)
    (si : ContMDiff P.model P.model ∞ e.symm) :=
  canonical a (pullFraming a e se si)

include C in
theorem move_cap (a : Sheet S R b h) (hn : n = 1 ∨ n = -1) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : Attached a s n ε B.J B.G)
    (e : P ≃ P) (se : ContMDiff P.model P.model ∞ e)
    (si : ContMDiff P.model P.model ∞ e.symm)
    (rad : ∀ y, S.radial (e y) = stretch (n*d) (S.radial y)) :
    ∃ G : C(Time × P,Point P b), (∀ x, Fits S a.lift a.N x (G (0,x))) ∧
      ∀ x, Result B x (cap s n d (S.radial x)) (ramp (n*S.radial x 0))
        (old a e se si x) (G (1,x)) := by
  have hd : |n*d| < 1 := by rcases hn with rfl|rfl <;> simpa using abs_d C
  obtain ⟨g,hg,eg⟩ := reparam a hd se si rad
  have co : Continuous (old a e se si) :=
    canonical_continuous a (f:=pullLift a e se) (show ContMDiff P.model R.M.model ∞ (baseMap a.lift ∘ e) from a.immersed.1.comp se) (pullFraming a e se si)
  have v (x : P) (h : 0 ≤ ramp (n*S.radial x 0)) : -1/2 < n*S.radial x 0 := by
    unfold ramp at h; linarith
  have cr : Continuous fun x => ramp (n*S.radial x 0) := by
    have := S.smooth.continuous
    unfold ramp
    fun_prop
  obtain ⟨f,hf,ef⟩ := deform B _ co (fun x => cap s n d (S.radial x)) _ cr
    (cap_varies (S.smooth.continuous.comp continuous_subtype_val) hd
      (fun y => abs_le.mpr (latitude_bounds S y.val)))
    (fun x h => cap_valid C hn hs (v x h).le)
    (fun x h => fits_unique a (cap_fits B C a hn hs ha e se rad (v x h))
      (canonical_fits a _ x))
  refine ⟨⟨splice g f,splice_cont g.continuous f.continuous
    (fun x => (eg x).trans (hf x).symm)⟩,?_,?_⟩
  · intro x
    change Fits _ _ _ x (splice g f (0,x))
    rw [splice_zero]
    exact hg x
  intro x
  change Result _ _ _ _ _ (splice g f (1,x))
  rw [splice_one]
  exact ef x

end Meridian.Profile

namespace Meridian.Profile
open Comparison Cuts
variable {ε u d : ℝ} {L T : P ≃ P} {x : P}
variable (B : Tube l r o ε) (C : Cuts S ε u d L T)

def joined := canonical l (B.framed C)

theorem move_neck :
    ∃ G : C(Time × P,Point P b),
      (∀ x, Fits S (B.source C) (B.normals d L T) x (G (1,x))) ∧
      ∀ x, Result B x (neck d (S.radial x)) (ramp (-|S.radial x 0|))
        (joined B C x) (G (0,x)) := by
  have v (x : P) (h : 0 ≤ ramp (-|S.radial x 0|)) : |S.radial x 0| < 1/2 := by
    unfold ramp at h; linarith
  have cr : Continuous fun x => ramp (-|S.radial x 0|) := by
    have := S.smooth.continuous
    unfold ramp
    fun_prop
  have cj : Continuous (joined B C) :=
    canonical_continuous l (B.immersed C).1 (B.framed C)
  obtain ⟨g,hg,eg⟩ := deform B _ cj (fun x => neck d (S.radial x)) _ cr
    (neck_varies (S.smooth.continuous.comp continuous_subtype_val) C.lo C.hi
      (fun y => (v y.val y.property).le))
    (fun x h => neck_valid C (v x h).le)
    (fun x h => fits_unique l (neck_fits B C (v x h)) (canonical_fits l _ x))
  refine ⟨⟨fun p => g (unitInterval.symm p.1,p.2),by fun_prop⟩,?_,?_⟩
  · intro x
    change Fits _ _ _ _ (g (unitInterval.symm 1,x))
    rw [unitInterval.symm_one,hg]
    exact canonical_fits l _ _
  intro x
  change Result _ _ _ _ _ (g (unitInterval.symm 0,x))
  rw [unitInterval.symm_zero]
  exact eg x

theorem old_eq (a : Sheet S R b h) (e : P ≃ P)
    (se : ContMDiff P.model P.model ∞ e) (si : ContMDiff P.model P.model ∞ e.symm)
    (he : B.splice d L T =ᶠ[𝓝 x] Tube.original a ∘ e) :
    old a e se si x = joined B C x := by
  apply fits_unique l _ (canonical_fits l (B.framed C) x)
  have f := canonical_fits a (pullFraming a e se si) x
  have eq : baseMap (B.source C) =ᶠ[𝓝 x] baseMap (pullLift a e se) :=
    he.mono fun y hy => congrArg (fun p : Tube.Values P R b => down p.1) hy
  have en (i) : B.normals d L T i x = (a.N i ∘ e) x :=
    congrArg (fun p => p.2 i) he.self_of_nhds
  have ed : derivative (B.source C) x = derivative (pullLift a e se) x := eq.mfderiv_eq
  refine ⟨congrArg Prod.fst he.self_of_nhds.symm,?_⟩
  intro w t r
  simp only [ed,en]
  exact f.2 w t r

theorem old_left (hx : S.radial x 0 ≤ -2/5) :
    old l L.symm C.left.2.1 C.left.1 x = joined B C x := by
  apply old_eq
  have ct : ContinuousAt (fun y => S.radial y 0) x :=
    ((continuous_apply _).comp S.smooth.continuous).continuousAt
  filter_upwards [ct.eventually (gt_mem_nhds (show S.radial x 0 < -1/4 by linarith))]
    with y (h : S.radial y 0 < -1/4)
  by_cases a : S.radial y 0 ≤ -1/2
  · exact B.splice_left a
  exact (B.splice_mid (not_le.mp a) (by linarith)).trans
    (B.collarL C (abs_le.mpr ⟨by linarith,by linarith⟩) h)

theorem old_right (hx : 2/5 ≤ S.radial x 0) :
    old r T.symm C.right.2.1 C.right.1 x = joined B C x := by
  apply old_eq
  have ct : ContinuousAt (fun y => S.radial y 0) x :=
    ((continuous_apply _).comp S.smooth.continuous).continuousAt
  filter_upwards [ct.eventually (lt_mem_nhds (show 1/4 < S.radial x 0 by linarith))]
    with y (h : 1/4 < S.radial y 0)
  by_cases a : 1/2 ≤ S.radial y 0
  · exact B.splice_right a
  exact (B.splice_mid (by linarith) (not_le.mp a)).trans
    (B.collarR C (abs_le.mpr ⟨by linarith,by linarith⟩) h)

theorem motions [ConnectedSpace R.M] (j : ℕ) : Compatible B C j := by
  obtain ⟨U,hu,eu⟩ := move_cap B C l (.inl rfl) (left_mem_Icc.mpr zero_le_one)
    B.left L.symm C.left.2.1 C.left.1 (fun y => by rw [one_mul]; exact C.invL y)
  obtain ⟨V,hv,ev⟩ := move_cap B C r (.inr rfl) (right_mem_Icc.mpr zero_le_one)
    B.right T.symm C.right.2.1 C.right.1 (fun y => by rw [neg_one_mul]; exact C.invR y)
  obtain ⟨G,hg,eg⟩ := move_neck B C
  obtain ⟨y,hy,_⟩ := pole S 1 (by norm_num)
  have valid := cap_valid C (Or.inl (rfl : (1:ℝ) = 1))
    (left_mem_Icc.mpr zero_le_one) (x:=y) (by rw [hy]; norm_num)
  refine from_hemispheres B C U V G (path B valid 1) hu hv hg ?_ ?_ ?_ ?_ j
  · intro x hx
    exact constant B (eu x) (by unfold ramp; linarith) valid
  · intro x hx
    exact constant B (ev x) (by unfold ramp; linarith) valid
  · intro x hx
    have el := eu x
    have eh := eg x
    rw [one_mul] at el
    rw [abs_of_nonpos hx,neg_neg] at eh
    apply same B el eh
    · intro h
      exact old_left B C (by unfold ramp at h; linarith)
    · intro h h'
      unfold ramp at h h'
      exact overlap C.lo C.hi (abs_lt.mpr ⟨by linarith,by linarith⟩)
        (.inl rfl) (by linarith) (axis_left (by linarith))
  · intro x hx
    have er := ev x
    have eh := eg x
    rw [neg_one_mul] at er
    rw [abs_of_nonneg hx] at eh
    apply same B er eh
    · intro h
      exact old_right B C (by unfold ramp at h; linarith)
    · intro h h'
      unfold ramp at h h'
      exact overlap C.lo C.hi (abs_lt.mpr ⟨by linarith,by linarith⟩)
        (.inr rfl) (by linarith) (axis_right (by linarith))

end Meridian.Profile

theorem joinWithTube : joinWithTubeType := by
  apply assemble
  intro X A m R _ b P S h ι l r o ε u d L T B C j
  exact Meridian.Profile.motions B C j

end IndexGeometry.TOP08.FramedBinary
