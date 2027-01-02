import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullRound
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace IndexGeometry.TOP08.OddNullRound
open GEO12 Geometry IntersectionSpec OddNullTraceSpec OddNullRoundSpec Filter Set
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k n : ℕ}

def q (x : E k) := ∑ i, (x i)^2

theorem q_pos {x : E k} (h : x ≠ 0) : 0 < q x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

structure Caps (k n : ℕ) where
  c : Fin n → E (k+2)
  R : Fin n → E (k+1) →ₗ[ℝ] E (k+2)
  r : ℝ
  pos : 0 < r
  small : r < 1
  unit : ∀ i, q (c i) = 1
  apart : ∀ i j, i ≠ j → (2*r)^2 < q (c i - c j)
  iso : ∀ i v, q (R i v) = q v
  onto : ∀ i, range (R i) = {v | ∑ l, c i l * v l = 0}
  common : ∀ i j, NormalSpec.polarity (axes (c i) (R i)).det =
    NormalSpec.polarity (axes (c j) (R j)).det

private abbrev arc := ↥(Ioo (0:ℝ) 1)
private def b (a : arc) := Real.sqrt (1-a.val^2)

private theorem circle (a : arc) : a.val^2 + b a ^ 2 = 1 := by
  unfold b
  rw [Real.sq_sqrt (by nlinarith [a.property.1,a.property.2])]
  ring

private def pair (s t : ℝ) (v : E k) : E (k+2) :=
  Fin.cons s (Fin.cons t v)

private def center (k : ℕ) (a : arc) := pair a.val (b a) (0 : E k)

private def rot (k : ℕ) (a : arc) : E (k+1) →ₗ[ℝ] E (k+2) where
  toFun x := pair (-b a * x 0) (a.val * x 0) (fun j => x j.succ)
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> simp [pair,mul_add]
  map_smul' s x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> simp [pair] <;> ring

private theorem rot_iso (a : arc) (v : E (k+1)) : q (rot k a v) = q v := by
  unfold q
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => v i ^ 2)]
  simp [rot,pair]
  linear_combination v 0 ^ 2 * circle a

private theorem rot_onto (a : arc) :
    range (rot k a) = {v | ∑ l, center k a l * v l = 0} := by
  ext v
  simp only [mem_ofPred_eq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [center,pair]
  constructor
  · rintro ⟨w,rfl⟩
    simp [rot,pair]
    ring
  · intro h
    refine ⟨Fin.cons (-b a * v 0 + a.val * v 1) (fun j : Fin k => v j.succ.succ), ?_⟩
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> simp [rot,pair]
    · linear_combination v 0 * circle a - a.val * h
    · linear_combination v 1 * circle a - b a * h

theorem small_radius (c : Fin n → E k) (hc : Function.Injective c) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i j, i ≠ j → (2*r)^2 < q (c i - c j) := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → (2*r)^2 < q (c i - c j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h hij)
    have hp := q_pos (sub_ne_zero.mpr (hc.ne hij))
    have ht : Continuous (fun r : ℝ => (2*r)^2) := by fun_prop
    exact ((ht.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (show (2*(0:ℝ))^2 < q (c i - c j) by simpa using hp))).mono
        fun _ hr _ => hr
  have h₀ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  exact (h₀.and (h₁.and h)).exists

theorem caps_exist (k n : ℕ) : Nonempty (Caps k n) := by
  have : Infinite arc := Ioo.infinite zero_lt_one
  let color := fun a : arc => decide (0 < (axes (center k a) (rot k a)).det)
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber color
  let f := fun i : Fin n => Infinite.natEmbedding (color ⁻¹' {s}) i.val
  let a := fun i => (f i).val
  have hi : Function.Injective (fun i => center k (a i)) := by
    intro i j hij
    apply Fin.ext
    apply (Infinite.natEmbedding (color ⁻¹' {s})).injective
    apply Subtype.ext
    apply Subtype.ext
    exact congrFun hij 0
  obtain ⟨r, hp, hl, ha⟩ := small_radius _ hi
  refine ⟨⟨_, fun i => rot k (a i), r, hp, hl, ?_, ha, fun i => rot_iso (a i),
    fun i => rot_onto (a i), ?_⟩⟩
  · intro i
    unfold q
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simpa [center,pair] using circle (a i)
  · intro i j
    have h : color (a i) = color (a j) :=
      (show color (a i) = s from (f i).property).trans (show color (a j) = s from (f j).property).symm
    simp only [color, decide_eq_decide] at h
    unfold NormalSpec.polarity
    simp only [h]

theorem radial_range (F : Family) : range (radial F) = {v | q v = 1} := by
  let e := finCongr (congrArg Nat.succ F.eqdim.symm)
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    have hx := mem_range_self (f := F.sphere.radial) x
    rw [F.sphere.onto] at hx
    exact (e.sum_comp (fun i => (F.sphere.radial x i)^2)).trans hx
  · intro hv
    have h : (fun i => v (e.symm i)) ∈ range F.sphere.radial := by
      rw [F.sphere.onto]
      exact (e.symm.sum_comp (fun i => (v i)^2)).trans hv
    obtain ⟨x,hx⟩ := h
    refine ⟨x,funext fun i => ?_⟩
    change F.sphere.radial x (e i) = _
    simp only [hx,e.symm_apply_apply]

def dot (x y : E k) := ∑ l, x l * y l

theorem q_sub (x y : E k) : q (x-y) = q x + q y - 2 * dot y x := by
  unfold q dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem q_pair (s t : ℝ) (x y : E k) :
    q (s • x + t • y) = s^2*q x + t^2*q y + 2*s*t*dot x y := by
  unfold q dot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem dot_pair (s t : ℝ) (x y : E k) :
    dot x (s • x + t • y) = s*q x + t*dot x y := by
  unfold q dot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

namespace Caps
variable (C : Caps k n)
def height := 1 - C.r^2 / 2
def width := Real.sqrt (1-C.height^2)
def param (i : Fin n) (v : E (k+1)) := C.height • C.c i + C.width • C.R i v
theorem ht : 0 < 1-C.height^2 := by
  have h : 0 < C.height := by unfold height; nlinarith [C.small,C.pos]
  have h' : C.height < 1 := by unfold height; nlinarith [C.pos]
  nlinarith
theorem width_pos : 0 < C.width := Real.sqrt_pos.mpr C.ht
theorem width_sq : C.width ^ 2 = 1-C.height^2 := Real.sq_sqrt C.ht.le

theorem orth (i : Fin n) (v : E (k+1)) : dot (C.c i) (C.R i v) = 0 := by
  have h := mem_range_self (f := C.R i) v
  rw [C.onto] at h
  exact h

theorem param_q (i : Fin n) (v : E (k+1)) :
    q (C.param i v) = C.height^2 + C.width^2*q v := by
  rw [param,q_pair,C.unit,C.iso,C.orth]
  ring

theorem param_range (i : Fin n) :
    C.param i '' {v | q v = 1} = {x | q x = 1 ∧ q (x - C.c i) = C.r^2} := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    change q v = 1 at hv
    have h : q (C.param i v) = 1 := by rw [C.param_q,hv,C.width_sq]; ring
    refine ⟨h,?_⟩
    rw [q_sub,h,C.unit,param,dot_pair,C.unit,C.orth,height]
    ring
  · rintro ⟨hx,hd⟩
    rw [q_sub,hx,C.unit] at hd
    have he : dot (C.c i) x = C.height := by unfold height; linarith
    have hm : C.width⁻¹ • (x - C.height • C.c i) ∈ range (C.R i) := by
      rw [C.onto]
      change dot _ _ = 0
      have h : dot (C.c i) (C.width⁻¹ • (x - C.height • C.c i)) =
          C.width⁻¹ * (dot (C.c i) x - C.height * q (C.c i)) := by
        unfold dot q
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
        ring
      rw [h,he,C.unit]
      ring
    obtain ⟨v,hv⟩ := hm
    have hp : C.param i v = x := by
      rw [param,hv,smul_inv_smul₀ C.width_pos.ne',add_sub_cancel]
    refine ⟨v,?_,hp⟩
    rw [← hp,C.param_q] at hx
    change q v = 1
    apply mul_left_cancel₀ (pow_ne_zero 2 C.width_pos.ne')
    linarith [C.width_sq]
end Caps

namespace Caps
variable (C : Caps k n)

def body : Set (E (k+2)) := {v | q v = 1 ∧ ∀ i, C.r^2 ≤ q (v-C.c i)}
def edge : Set (E (k+2)) := {v | q v = 1 ∧ ∃ i, q (v-C.c i) = C.r^2}

theorem separated {x : E (k+2)} {i j : Fin n} (h : q (x-C.c i) ≤ C.r^2)
    (hne : i ≠ j) : C.r^2 < q (x-C.c j) := by
  have H : q (C.c i-C.c j) ≤ 2*q (x-C.c i) + 2*q (x-C.c j) := by
    unfold q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (2*x l-C.c i l-C.c j l)]
  nlinarith [C.apart i j hne]

theorem edge_subset : C.edge ⊆ C.body := by
  rintro x ⟨hx,i,hi⟩
  refine ⟨hx,fun j => ?_⟩
  by_cases h : i = j
  · exact h ▸ hi.ge
  exact (C.separated hi.le h).le

theorem compact : IsCompact C.body := by
  have hq : Continuous (q (k := k+2)) := by unfold q; fun_prop
  have hcl : IsClosed C.body := by
    unfold body
    simp only [ofPred_and,ofPred_forall]
    exact (isClosed_eq hq continuous_const).inter (isClosed_iInter fun i =>
      isClosed_le continuous_const (hq.comp (continuous_id.sub continuous_const)))
  refine (isCompact_closedBall (0 : E (k+2)) 1).of_isClosed_subset hcl ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : (x i)^2 ≤ q x := Finset.single_le_sum (f := fun l => (x l)^2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ _)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [hx.1]

theorem param_inj (i : Fin n) : Function.Injective (C.param i) := by
  intro x y h
  have h' := add_left_cancel h
  have he : C.R i x = C.R i y := smul_right_injective _ C.width_pos.ne' h'
  by_contra hn
  have hp := q_pos (sub_ne_zero.mpr hn)
  rw [← C.iso i,map_sub,he,sub_self] at hp
  simp [q] at hp

end Caps

variable (F : Family) (C : Caps F.P.dim F.n)

def circleMap (i : Fin F.n) := C.param i ∘ radial F

theorem circle_range (i : Fin F.n) :
    range (circleMap F C i) = {x | q x = 1 ∧ q (x-C.c i) = C.r^2} := by
  rw [circleMap,range_comp,radial_range,C.param_range]

theorem circle_mem (i : Fin F.n) (x : F.S) :
    q (circleMap F C i x) = 1 ∧ q (circleMap F C i x - C.c i) = C.r^2 := by
  have h := mem_range_self (f := circleMap F C i) x
  rw [circle_range] at h
  exact h

def label : F.P ≃ Fin F.n × F.S := (Equiv.ofBijective _ F.union).symm

def marking (p : F.P) := circleMap F C (label F p).1 (label F p).2

theorem marking_e (i : Fin F.n) (x : F.S) :
    marking F C (F.e i x) = circleMap F C i x := by
  have h : label F (F.e i x) = (i,x) := (Equiv.ofBijective _ F.union).symm_apply_apply (i,x)
  rw [marking,h]

theorem marking_range : range (marking F C) = C.edge := by
  ext v
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨⟨i,x⟩,rfl⟩ := F.union.surjective p
    simp only [marking_e]
    exact ⟨(circle_mem F C i x).1,i,(circle_mem F C i x).2⟩
  · rintro ⟨hv,i,hi⟩
    obtain ⟨x,rfl⟩ := (show v ∈ range (circleMap F C i) by rw [circle_range]; exact ⟨hv,hi⟩)
    exact ⟨F.e i x,marking_e F C i x⟩

theorem marking_inj : Function.Injective (marking F C) := by
  intro p p' he
  obtain ⟨⟨i,x⟩,rfl⟩ := F.union.surjective p
  obtain ⟨⟨j,y⟩,rfl⟩ := F.union.surjective p'
  simp only [marking_e] at he
  have hj := (circle_mem F C j y).2
  rw [← he] at hj
  have hij : i = j := by
    by_contra hn
    exact (C.separated (circle_mem F C i x).2.le hn).ne hj.symm
  subst j
  have hr : radial F x = radial F y := C.param_inj i he
  apply congrArg (F.e i)
  apply F.sphere.emb.injective
  ext l
  let e := finCongr (congrArg Nat.succ F.eqdim.symm)
  have h : F.sphere.radial x (e (e.symm l)) = F.sphere.radial y (e (e.symm l)) :=
    congrFun hr (e.symm l)
  simpa using h

theorem local_section (i : Fin F.n) (x : F.S) :
    F.P.model.IsInteriorPoint (F.e i x) ∧ ∃ g : F.P → F.S,
      ContMDiffAt F.P.model F.S.model ∞ g (F.e i x) ∧
      ∀ᶠ p in 𝓝 (F.e i x), F.e i (g p) = p := by
  let f := F.e i
  let a := extChartAt F.S.model x
  let d := extChartAt F.P.model (f x)
  let H := writtenInExtChartAt F.S.model F.P.model x f
  have hi : F.S.model.IsInteriorPoint x := by
    rw [F.S.model.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ F.S.model.boundary F.S
    simp [F.sphere.closed.2]
  have ha := range_mem_nhds_isInteriorPoint hi
  have hf : ContMDiffAt F.S.model F.P.model ∞ f x := (F.emb i).1.1 x
  have hH : ContDiffAt ℝ ∞ H (a x) := (contMDiffAt_iff.mp hf).2.contDiffAt ha
  have inj : Function.Injective (fderiv ℝ H (a x)) := by
    have h := (hf.mdifferentiableAt (by simp)).mfderiv_abuse
    rw [fderivWithin_of_mem_nhds ha] at h
    exact h ▸ (F.emb i).1.2 x
  let L := fderiv ℝ H (a x)
  have sur : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp [SmoothManifolds.ModelData.Euclidean,F.eqdim])).mp
    exact inj
  let A := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : HasFDerivAt H (A : E F.S.dim →L[ℝ] E F.P.dim) (a x) :=
    (hH.differentiableAt hn).hasFDerivAt
  let e := hH.toOpenPartialHomeomorph H hd hn
  have src : a x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hd hn
  have he : e (a x) = d (f x) := by
    change d (f (a.symm (a x))) = _
    rw [a.left_inv (mem_extChartAt_source x)]
  have ht : d (f x) ∈ e.target := he ▸ e.map_source src
  have hj : e.symm (d (f x)) = a x := by rw [← he,e.left_inv src]
  have inv : ContDiffAt ℝ ∞ e.symm (d (f x)) := by rw [← he]; exact hH.to_localInverse hd hn
  have hm : ∀ᶠ y in 𝓝 (d (f x)), d (f (a.symm (e.symm y))) = y ∧
      f (a.symm (e.symm y)) ∈ d.source := by
    have ca := ((contMDiffWithinAt_extChartAt_symm_range_self (n := ∞) x).contMDiffAt ha).continuousAt
    have ct : ContinuousAt (f ∘ a.symm) (e.symm (d (f x))) := by
      rw [hj]
      exact (show ContinuousAt f (a.symm (a x)) by
        rw [a.left_inv (mem_extChartAt_source x)]; exact hf.continuousAt).comp ca
    have hs : d.source ∈ 𝓝 (f (a.symm (e.symm (d (f x))))) := by
      rw [hj,a.left_inv (mem_extChartAt_source x)]
      exact (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
    filter_upwards [e.open_target.mem_nhds ht,(ct.comp inv.continuousAt).preimage_mem_nhds hs]
      with y hy hz
    exact ⟨e.right_inv hy,hz⟩
  constructor
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hm] with y hy
    rw [← hy.1]
    exact ⟨_,rfl⟩
  refine ⟨a.symm ∘ e.symm ∘ d,?_,?_⟩
  · have ca : ContMDiffAt 𝓘(ℝ,E F.S.dim) F.S.model ∞ a.symm (e.symm (d (f x))) := by
      rw [hj]
      exact (contMDiffWithinAt_extChartAt_symm_range_self x).contMDiffAt ha
    exact ca.comp (f x) (f := e.symm ∘ d) (inv.contMDiffAt.comp _ contMDiffAt_extChartAt)
  · filter_upwards [(continuousAt_extChartAt (I := F.P.model) (f x)).eventually hm,
      (isOpen_extChartAt_source (I := F.P.model) (f x)).mem_nhds (mem_extChartAt_source _)]
      with p hp h
    exact d.injOn hp.2 h hp.1

theorem noBoundary : F.P.model.boundary F.P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p
  obtain ⟨⟨i,x⟩,rfl⟩ := F.union.surjective p
  exact (F.P.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp (local_section F i x).1

theorem compactP : CompactSpace F.P := by
  have : CompactSpace F.S := F.sphere.closed.1
  apply isCompact_univ_iff.mp
  have h : (univ : Set F.P) = ⋃ i, range (F.e i) := by
    ext x
    obtain ⟨⟨i,y⟩,rfl⟩ := F.union.surjective x
    exact iff_of_true (mem_univ _) (mem_iUnion.mpr ⟨i,y,rfl⟩)
  rw [h]
  exact isCompact_iUnion fun i => isCompact_range (F.emb i).2.continuous

def coordMap : E (F.S.dim+1) →ₗ[ℝ] E (F.P.dim+1) :=
  LinearMap.pi fun l => LinearMap.proj (Fin.cast (congrArg Nat.succ F.eqdim.symm) l)

def tangentMap (i : Fin F.n) : E (F.S.dim+1) →L[ℝ] E (F.P.dim+2) :=
  (C.width • ((C.R i).comp (coordMap F))).toContinuousLinearMap

theorem tangent_inj (i : Fin F.n) : Function.Injective (tangentMap F C i) := by
  intro x y h
  have he : C.param i (coordMap F x) = C.param i (coordMap F y) :=
    congrArg ((C.height • C.c i) + ·) h
  have hc := C.param_inj i he
  ext l
  obtain ⟨j,rfl⟩ := (finCongr (congrArg Nat.succ F.eqdim.symm)).surjective l
  exact congrFun hc j

theorem circle_smooth (i : Fin F.n) :
    ContMDiff F.S.model 𝓘(ℝ,E (F.P.dim+2)) ∞ (circleMap F C i) := by
  exact contMDiff_const.add ((tangentMap F C i).contDiff.contMDiff.comp F.sphere.smooth)

theorem circle_deriv (i : Fin F.n) (x : F.S) :
    mfderiv F.S.model 𝓘(ℝ,E (F.P.dim+2)) (circleMap F C i) x =
      (tangentMap F C i).comp (mfderiv F.S.model 𝓘(ℝ,E (F.S.dim+1)) F.sphere.radial x) := by
  have h := ((tangentMap F C i).hasFDerivAt (x := F.sphere.radial x)).const_add
    (C.height • C.c i)
  exact (h.hasMFDerivAt.comp x ((F.sphere.smooth x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

theorem marking_smooth :
    ContMDiff F.P.model 𝓘(ℝ,E (F.P.dim+2)) ∞ (marking F C) := by
  intro p
  obtain ⟨⟨i,x⟩,rfl⟩ := F.union.surjective p
  obtain ⟨g,hg,he⟩ := (local_section F i x).2
  apply ((circle_smooth F C i _).comp (F.e i x) hg).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact (congrArg (marking F C) hy.symm).trans (marking_e F C i (g y))

theorem marking_embedding : Topology.IsEmbedding (marking F C) := by
  have := compactP F
  exact ((marking_smooth F C).continuous.isClosedEmbedding (marking_inj F C)).isEmbedding

theorem marking_regular (p : F.P) :
    Function.Injective (NormalSpec.derivative F.P (marking F C) p) := by
  obtain ⟨⟨i,x⟩,rfl⟩ := F.union.surjective p
  let L := mfderiv F.S.model F.P.model (F.e i) x
  have sur : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by
        change Module.finrank ℝ (E F.S.dim) = Module.finrank ℝ (E F.P.dim)
        rw [F.eqdim])).mp
    exact (F.emb i).1.2 x
  have e := mfderiv_comp x ((marking_smooth F C (F.e i x)).mdifferentiableAt (by simp))
    (((F.emb i).1.1 x).mdifferentiableAt (by simp))
  rw [show marking F C ∘ F.e i = circleMap F C i from funext (marking_e F C i),
    circle_deriv] at e
  intro v w h
  obtain ⟨v,rfl⟩ := sur v
  obtain ⟨w,rfl⟩ := sur w
  apply congrArg L
  apply F.sphere.regular x
  apply tangent_inj F C i
  exact (DFunLike.congr_fun e v).trans (h.trans (DFunLike.congr_fun e w).symm)

/-- Data needed from the construction of half-space charts. The last condition
says the chart coordinates extend smoothly to the ambient space locally. -/
structure Surface {k n : ℕ} (D : Caps k n) where
  T : Space
  dim : T.dim = k + 1
  u : T → E (k+2)
  emb : Topology.IsEmbedding u
  smooth : ContMDiff T.model 𝓘(ℝ,E (k+2)) ∞ u
  regular : ∀ x, Function.Injective (NormalSpec.derivative T u x)
  image : range u = D.body
  face : u '' T.model.boundary T = D.edge
  coordinates : ∀ x, ∃ f : E (k+2) → E T.dim, ContDiffAt ℝ ∞ f (u x) ∧
    ∀ᶠ y in 𝓝 x, extChartAt T.model x y = f (u y)

namespace Surface
variable {C} (A : Surface C)

theorem compact : CompactSpace A.T := by
  rw [← isCompact_univ_iff,A.emb.isInducing.isCompact_iff,image_univ,A.image]
  exact C.compact

theorem marked (p : F.P) : marking F C p ∈ range A.u := by
  rw [A.image]
  apply C.edge_subset
  rw [← marking_range F C]
  exact mem_range_self _

def incl (p : F.P) := (A.marked F p).choose

theorem incl_eq : A.u ∘ A.incl F = marking F C := funext fun p => (A.marked F p).choose_spec

theorem incl_emb : Topology.IsEmbedding (A.incl F) := by
  apply (Topology.IsEmbedding.of_comp_iff A.emb).mp
  rw [A.incl_eq]
  exact marking_embedding F C

theorem incl_smooth : GEO12.Smooth F.P A.T (A.incl F) := by
  intro p
  have h := (A.incl_emb F).continuous.continuousAt (x := p)
  obtain ⟨f,hf,he⟩ := A.coordinates (A.incl F p)
  have hc : ContMDiffAt F.P.model 𝓘(ℝ,E A.T.dim) ∞
      (extChartAt A.T.model (A.incl F p) ∘ A.incl F) p := by
    have hm : ContMDiffAt F.P.model 𝓘(ℝ,E (F.P.dim+2)) ∞ (A.u ∘ A.incl F) p := by
      rw [A.incl_eq]
      exact marking_smooth F C p
    apply (hf.contMDiffAt.comp p (f := A.u ∘ A.incl F) hm).congr_of_eventuallyEq
    exact h.eventually he
  refine contMDiffAt_iff.mpr ⟨h,?_⟩
  have hd := (contMDiffAt_iff.mp hc).2
  simp only [extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp] at hd
  exact hd

theorem incl_regular (p : F.P) :
    Function.Injective (mfderiv F.P.model A.T.model (A.incl F) p) := by
  have h := mfderiv_comp p ((A.smooth (A.incl F p)).mdifferentiableAt (by simp))
    ((A.incl_smooth F p).mdifferentiableAt (by simp))
  have hi : Function.Injective
      (mfderiv F.P.model 𝓘(ℝ,E (F.P.dim+2)) (A.u ∘ A.incl F) p) := by
    rw [A.incl_eq]
    exact marking_regular F C p
  rw [h] at hi
  exact fun _ _ he => hi (congrArg (mfderiv A.T.model 𝓘(ℝ,E (F.P.dim+2)) A.u (A.incl F p)) he)

theorem full : range (A.incl F) = A.T.model.boundary A.T := by
  apply A.emb.injective.image_injective
  rw [← range_comp,A.incl_eq,marking_range,A.face]

def boundary : BoundaryMarking F.P A.T where
  dim := A.dim
  noBoundary := noBoundary F
  incl := A.incl F
  embedding := ⟨⟨A.incl_smooth F,A.incl_regular F⟩,A.incl_emb F⟩
  face := ⟨univ,isOpen_univ,by rw [univ_inter,A.full]⟩

theorem rim (i : Fin F.n) : A.u ∘ (A.boundary F).incl ∘ F.e i = circleMap F C i := by
  change (A.u ∘ A.incl F) ∘ F.e i = _
  rw [A.incl_eq]
  exact funext (marking_e F C i)

def toRound (o : GEO12.Orientation A.T) (ho : BoundaryOrientation (A.boundary F) o F.sp) :
    Round F where
  T := A.T
  j := A.boundary F
  full := A.full F
  compact := A.compact
  o := o
  induced := ho
  u := A.u
  c := C.c
  r := C.r
  R := C.R
  pos := C.pos
  small := C.small
  unit := C.unit
  apart := C.apart
  emb := A.emb
  smooth := A.smooth
  regular := A.regular
  image := A.image
  hole i := by rw [A.rim]; exact circle_range F C i
  iso := C.iso
  onto := C.onto
  common := C.common
  rim i x := congrFun (A.rim F i) x
end Surface

def cov (x : E k) : E k →ₗ[ℝ] ℝ := ∑ i, x i • LinearMap.proj i

theorem cov_apply (x y : E k) : cov x y = dot x y := by
  simp [cov,dot,LinearMap.sum_apply]

theorem cov_self (x : E k) : cov x x = q x := by
  simp [cov_apply,q,dot,pow_two]

theorem cov_symm (x y : E k) : cov x y = cov y x := by
  simp [cov_apply,dot,mul_comm]

theorem q_deriv (x : E k) :
    HasFDerivAt q ((2:ℝ) • (cov x).toContinuousLinearMap) x := by
  have h : HasFDerivAt q (∑ i : Fin k,
      (2 * x i) • (ContinuousLinearMap.proj i : E k →L[ℝ] ℝ)) x := by
    unfold q
    apply HasFDerivAt.fun_sum
    intro i _
    simpa using ((ContinuousLinearMap.proj i : E k →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  convert h using 1
  ext y
  simp [cov_apply,dot,Finset.mul_sum,mul_assoc]

namespace Caps
variable (D : Caps k n)

theorem latitude (x : E (k+2)) (hx : q x = 1) (i : Fin n) :
    q (x-D.c i) - D.r^2 = 2 * (D.height - cov (D.c i) x) := by
  rw [q_sub,hx,D.unit,cov_apply,height]
  ring

/-- Choose a local affine inequality with independent normal.
Its last coordinate is nonnegative on the retained side. -/
theorem defining {x : E (k+2)} (hx : x ∈ D.body) :
    ∃ (L : E (k+2) →ₗ[ℝ] ℝ) (b : ℝ),
      Function.Surjective (L.prod ((2:ℝ) • cov x)) ∧
      (∀ᶠ y in 𝓝 x, y ∈ D.body ↔ q y = 1 ∧ 0 ≤ b + L y) ∧
      (x ∈ D.edge ↔ b + L x = 0) ∧
      (∀ i, q (x-D.c i) = D.r^2 → L = -cov (D.c i)) := by
  have hq : Continuous (q (k := k+2)) := by unfold q; fun_prop
  have he : ∀ᶠ y in 𝓝 x, ∀ i, D.r^2 < q (x-D.c i) → D.r^2 < q (y-D.c i) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : D.r^2 < q (x-D.c i)
    · exact ((hq.comp (continuous_id.sub (continuous_const (y := D.c i)))).continuousAt.eventually
        (lt_mem_nhds hi)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hi h).elim
  have hu : cov x x = 1 := (cov_self x).trans hx.1
  have sur : ∀ (L : E (k+2) →ₗ[ℝ] ℝ) (w : E (k+2)), cov x w = 0 → L w ≠ 0 →
      Function.Surjective (L.prod ((2:ℝ) • cov x)) := by
    rintro L w hw hl ⟨s,t⟩
    refine ⟨((s - t/2 * L x) / L w) • w + (t/2) • x, ?_⟩
    apply Prod.ext <;> simp [hw,hu,div_mul_cancel₀ _ hl] ; ring
  by_cases h : x ∈ D.edge
  · obtain ⟨i,hi⟩ := h.2
    have hd : cov (D.c i) x = D.height := by linarith [D.latitude x hx.1 i]
    have hh : ∀ {j}, i ≠ j → D.r^2 < q (x-D.c j) := fun hn => D.separated hi.le hn
    refine ⟨-cov (D.c i),D.height,sur _ (D.c i - D.height • x) ?_ ?_,?_,?_,?_⟩
    · rw [map_sub,map_smul,hu,cov_symm x,hd]
      simp
    · simp only [LinearMap.neg_apply,map_sub,map_smul,smul_eq_mul,cov_self,D.unit,hd]
      nlinarith [D.ht]
    · filter_upwards [he] with y hy
      simp only [body,mem_ofPred_eq,LinearMap.neg_apply]
      refine and_congr_right fun hq' => ⟨fun hy' => ?_,fun hm j => ?_⟩
      · linarith [D.latitude y hq' i,hy' i]
      · by_cases hij : i = j
        · subst j; linarith [D.latitude y hq' i]
        exact (hy j (hh hij)).le
    · simp [h,hd]
    · intro j hj
      have hij : i = j := by by_contra hn; exact (hh hn).ne hj.symm
      rw [hij]
  obtain ⟨w,hw⟩ : ∃ w : E (k+2), w ≠ 0 ∧ cov x w = 0 := by
    by_contra! hn
    have inj : Function.Injective (cov x) := by
      intro y z hy
      by_contra hne
      exact hn _ (sub_ne_zero.mpr hne) (by rw [map_sub,hy,sub_self])
    have hf := LinearMap.finrank_le_finrank_of_injective inj
    simp [E] at hf
  have ht : ∀ i, D.r^2 < q (x-D.c i) :=
    fun i => lt_of_le_of_ne (hx.2 i) fun hi => h ⟨hx.1,i,hi.symm⟩
  have hz : cov w x = 0 := (cov_symm w x).trans hw.2
  refine ⟨cov w,1,sur _ w hw.2 (by rw [cov_self]; exact (q_pos hw.1).ne'),?_,
    by simp [h,hz],fun i hi => ((ht i).ne hi.symm).elim⟩
  have hp : ∀ᶠ y in 𝓝 x, 0 < 1 + cov w y :=
    (continuous_const.add (cov w).toContinuousLinearMap.continuous).continuousAt.eventually
      (lt_mem_nhds (show 0 < 1 + cov w x by simp [hz]))
  filter_upwards [he,hp] with y hy hp'
  exact ⟨fun hm => ⟨hm.1,hp'.le⟩,fun hm => ⟨hm.1,fun i => (hy i (ht i)).le⟩⟩
end Caps

theorem complete_coordinates (L N : E (k+2) →ₗ[ℝ] ℝ)
    (h : Function.Surjective (L.prod N)) :
    ∃ P : E (k+2) →L[ℝ] E (k+1),
      (∀ v, P v (Fin.last k) = L v) ∧ Function.Bijective (P.prod N.toContinuousLinearMap) := by
  let B := L.prod N
  let K := LinearMap.ker B
  obtain ⟨J,hJ⟩ := Submodule.exists_isCompl K
  have hd : Module.finrank ℝ K = Module.finrank ℝ (E k) := by
    have he := B.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h] at he
    simp [E,Module.finrank_prod] at he
    change Module.finrank ℝ (LinearMap.ker B) = _
    simp only [E,Module.finrank_pi,Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq K (E k) hd
  let U := e.toLinearMap.comp (K.projectionOnto J hJ)
  let P : E (k+2) →ₗ[ℝ] E (k+1) :=
    LinearMap.pi (Fin.snoc (fun i => (LinearMap.proj i).comp U) L)
  have last : ∀ v, P v (Fin.last k) = L v := by simp [P]
  have fst : ∀ v i, P v (Fin.castSucc i) = U v i := by simp [P]
  let A := P.prod N
  have ha : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    have hp : P v = 0 := congrArg Prod.fst (show A v = 0 from hv)
    have hn : N v = 0 := congrArg Prod.snd (show A v = 0 from hv)
    have hk : v ∈ K := by
      change (L v,N v) = (0,0)
      rw [← last,hp,hn]; rfl
    have hu : U v = 0 := by ext i; rw [← fst,hp]; rfl
    have hz : K.projectionOnto J hJ v = 0 := e.injective (hu.trans (map_zero e).symm)
    have hj : v ∈ J := (Submodule.projectionOnto_apply_eq_zero_iff hJ).mp hz
    exact hJ.disjoint.le_bot ⟨hk,hj⟩
  refine ⟨P.toContinuousLinearMap,last,ha,?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A) (by simp [E,Module.finrank_prod])).mp ha

namespace Caps
open SmoothManifolds.ModelData SmoothManifolds.AtlasData IndexGeometry.TOP05.Collars
variable {D : Caps k n}

structure Flatten (x : D.body) where
  e : OpenPartialHomeomorph (E (k+2)) (E (k+1) × ℝ)
  src : x.val ∈ e.source
  smooth : ContDiff ℝ ∞ e
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  side : ∀ y ∈ e.source, y ∈ D.body ↔ (e y).2 = 1 ∧ 0 ≤ (e y).1 (Fin.last k)
  rim : x.val ∈ D.edge ↔ (e x.val).1 (Fin.last k) = 0
  normal : ∀ i, q (x.val-D.c i) = D.r^2 →
    ∀ y, (e y).1 (Fin.last k) = D.height - cov (D.c i) y

theorem flatten_exists (x : D.body) : Nonempty (Flatten x) := by
  obtain ⟨L,b,hs,hnear,hedge,hnorm⟩ := D.defining x.property
  obtain ⟨P,hP,hB⟩ := complete_coordinates _ _ hs
  let H := fun y => ((fun _ => b) + P y,q y)
  have hH : ContDiff ℝ ∞ H := (contDiff_const.add P.contDiff).prodMk (by unfold q; fun_prop)
  let B := P.prod ((2:ℝ) • cov x.val).toContinuousLinearMap
  let A := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hB.1)
    (LinearMap.range_eq_top.mpr hB.2)
  have hd : HasFDerivAt H (A : E (k+2) →L[ℝ] E (k+1) × ℝ) x.val :=
    (P.hasFDerivAt.const_add (fun _ => b)).prodMk (q_deriv x.val)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h := hH.contDiffAt (x := x.val)
  let e := h.toOpenPartialHomeomorph H hd hn
  have hx : x.val ∈ e.source := h.mem_toOpenPartialHomeomorph_source hd hn
  have hc := (h.continuousAt_fderiv hn).tendsto
  rw [hd.fderiv] at hc
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (inter_mem hnear (hc A.nhds))
  refine ⟨⟨e.restrOpen U ho,⟨hx,hu⟩,hH,?_,?_,?_,?_⟩⟩
  · intro z hz
    have hz' := (e.restrOpen U ho).map_target hz
    obtain ⟨a,ha⟩ := (hU hz'.2).2
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm (f₀' := a) hz.1 _ hH.contDiffAt
    rw [ha]
    exact (hH.differentiable hn _).hasFDerivAt
  · intro y hy
    change y ∈ D.body ↔ q y = 1 ∧ 0 ≤ b + P y (Fin.last k)
    rw [hP]
    exact (hU hy.2).1
  · change x.val ∈ D.edge ↔ b + P x.val (Fin.last k) = 0
    rwa [hP]
  · intro i hi y
    have he := D.latitude x.val x.property.1 i
    have h0 := hedge.mp ⟨x.property.1,i,hi⟩
    change b + P y (Fin.last k) = _
    rw [hP,hnorm i hi,LinearMap.neg_apply]
    rw [hnorm i hi,LinearMap.neg_apply] at h0
    linarith

namespace Flatten
variable {x : D.body} (a : Flatten x)
abbrev Half (k : ℕ) := ModelSpace (k+1) .halfSpace
def lift (z : E (k+1)) := (z,(1:ℝ))
def project (y : E (k+2)) := (a.e y).1
def back (z : E (k+1)) := a.e.symm (lift z)
def srcSet : Set D.body := Subtype.val ⁻¹' a.e.source
def tgtSet : Set (Half k) := (fun z => lift z.val) ⁻¹' a.e.target

theorem forward {y : D.body} (hy : y ∈ a.srcSet) :
    a.project y.val ∈ modelSet (k+1) .halfSpace :=
  ((a.side y.val hy).mp y.property).2

theorem lift_project {y : D.body} (hy : y ∈ a.srcSet) :
    lift (a.project y.val) = a.e y.val :=
  Prod.ext rfl ((a.side y.val hy).mp y.property).1.symm

theorem backward {z : Half k} (hz : z ∈ a.tgtSet) : a.back z.val ∈ D.body := by
  apply (a.side _ (a.e.map_target hz)).mpr
  rw [a.e.right_inv hz]
  exact ⟨rfl,z.property⟩

def toHalf (y : D.body) : Half k := lastModel k |>.symm (a.project y.val)
def toBody (z : Half k) : D.body := if h : z ∈ a.tgtSet then ⟨_,a.backward h⟩ else x

theorem toHalf_val {y : D.body} (hy : y ∈ a.srcSet) :
    (a.toHalf y).val = a.project y.val :=
  (lastModel k).left_inv (⟨_,a.forward hy⟩ : Half k) |> congrArg Subtype.val

theorem toBody_val {z : Half k} (hz : z ∈ a.tgtSet) :
    (a.toBody z).val = a.back z.val := by simp [toBody,hz]

theorem into {y : D.body} (hy : y ∈ a.srcSet) : a.toHalf y ∈ a.tgtSet := by
  change lift (a.toHalf y).val ∈ a.e.target
  rw [a.toHalf_val hy,a.lift_project hy]
  exact a.e.map_source hy

theorem onto {z : Half k} (hz : z ∈ a.tgtSet) : a.toBody z ∈ a.srcSet := by
  change (a.toBody z).val ∈ a.e.source
  rw [a.toBody_val hz]
  exact a.e.map_target hz

def chart : ModelChart (k+1) .halfSpace D.body where
  toFun := a.toHalf
  invFun := a.toBody
  source := a.srcSet
  target := a.tgtSet
  map_source' _ := a.into
  map_target' _ := a.onto
  left_inv' y hy := by
    apply Subtype.ext
    rw [a.toBody_val (a.into hy),a.toHalf_val hy,back,a.lift_project hy,a.e.left_inv hy]
  right_inv' z hz := by
    apply Subtype.ext
    rw [a.toHalf_val (a.onto hz),a.toBody_val hz,project,back,a.e.right_inv hz]
    rfl
  open_source := a.e.open_source.preimage continuous_subtype_val
  open_target := a.e.open_target.preimage (continuous_subtype_val.prodMk continuous_const)
  continuousOn_toFun := ((lastModel k).continuous_symm.comp
    (a.smooth.continuous.fst.comp continuous_subtype_val)).continuousOn
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (a.e.continuousOn_symm.comp
      (continuous_subtype_val.prodMk continuous_const).continuousOn (fun _ h => h)).congr
        fun _ h => a.toBody_val h

theorem project_smooth : ContDiff ℝ ∞ a.project := a.smooth.fst
def domain := lift ⁻¹' a.e.target
theorem domain_open : IsOpen a.domain := a.e.open_target.preimage (continuous_id.prodMk continuous_const)
theorem back_smooth : ContDiffOn ℝ ∞ a.back a.domain :=
  a.inverse.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => h)

theorem back_project {y : D.body} (hy : y ∈ a.srcSet) :
    a.back (a.project y.val) = y.val := by
  rw [back,a.lift_project hy,a.e.left_inv hy]

theorem extendsAt {w : D.body} (d : Flatten w) (y : D.body) (hy : y ∈ a.chart.source)
    (hz : y ∈ d.chart.source) : ExtendsAt a.chart d.chart y := by
  refine ⟨a.domain,a.domain_open,a.into hy,d.project ∘ a.back,
    d.project_smooth.comp_contDiffOn a.back_smooth,?_⟩
  filter_upwards [a.chart.open_source.mem_nhds hy,d.chart.open_source.mem_nhds hz] with z h g
  change d.project (a.back (a.toHalf z).val) = (d.toHalf z).val
  rw [a.toHalf_val h,a.back_project h,d.toHalf_val g]
end Flatten

def flat (x : D.body) := (flatten_exists x).some
def charts (D : Caps k n) := range fun x : D.body => (flat x).chart

theorem atlas (D : Caps k n) : IsContDiffAtlas ⊤ D.charts := by
  apply atlas_of_extends
  · intro x
    exact ⟨_,mem_range_self x,(flat x).src⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨w,rfl⟩
    exact (flat x).extendsAt (flat w)

/-- Center the preferred chart at the given point. This keeps the outward
coordinate equal to the affine cap coordinate at every boundary point. -/
@[instance_reducible] def preferred (D : Caps k n) : ChartedSpace (Flatten.Half k) D.body where
  atlas := D.charts
  chartAt x := (flat x).chart
  mem_chart_source x := (flat x).src
  chart_mem_atlas x := mem_range_self x

def space (D : Caps k n) : Space where
  dim := k+1
  kind := .halfSpace
  carrier := D.body
  presentation := (fromAtlas (lastModel k) (lastModel_val k) D.charts D.atlas).presentation
  model := lastModel k
  inclusion := lastModel_val k
  charts := D.preferred
  compatible := SmoothManifolds.subset_maximalExtension D.atlas
  regular := by
    refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (lastModel k) ∞ _ _ D.preferred ?_
    intro e d he hd
    exact transition_smooth (lastModel_val k) (D.atlas.2 e he d hd).1

def point (x : D.space) : D.body := x
def u (x : D.space) := (point x).val

theorem coords (x : D.space) :
    ⇑(extChartAt D.space.model x) =ᶠ[𝓝 x] (flat (point x)).project ∘ u := by
  filter_upwards [(isOpen_extChartAt_source (I := D.space.model) x).mem_nhds
    (mem_extChartAt_source x)] with y hy
  exact (flat (point x)).toHalf_val (y := point y) hy.1

theorem smooth_u (D : Caps k n) : ContMDiff D.space.model 𝓘(ℝ,E (k+2)) ∞ (u (D := D)) := by
  intro x
  let a := flat (point x)
  have h : extChartAt D.space.model x x ∈ a.domain := a.into (y := point x) a.src
  have hg := (a.back_smooth.contDiffAt (a.domain_open.mem_nhds h)).contMDiffAt
  apply (hg.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [coords x,(isOpen_extChartAt_source (I := D.space.model) x).mem_nhds
    (mem_extChartAt_source x)] with y he hy
  rw [Function.comp_apply,he]
  exact (a.back_project (y := point y) hy.1).symm

theorem coordinate_deriv (x : D.space) (v : Tangent D.space x) :
    mfderiv 𝓘(ℝ,E (k+2)) 𝓘(ℝ,E (k+1)) (flat (point x)).project (u x)
      (NormalSpec.derivative D.space u x v) = v := by
  have h := (coords x).mfderiv_eq (I := D.space.model) (I' := 𝓘(ℝ,Euclidean D.space.dim))
  rw [mfderiv_extChartAt_self] at h
  have h2 := mfderiv_comp x (f := u (D := D)) (g := (flat (point x)).project)
    ((flat (point x)).project_smooth.contMDiff.mdifferentiable (by simp) _)
    ((smooth_u D).mdifferentiable (by simp) _)
  exact (DFunLike.congr_fun h2.symm v).trans (DFunLike.congr_fun h.symm v)

theorem regular_u (x : D.space) : Function.Injective (NormalSpec.derivative D.space u x) := by
  intro v w h
  exact (coordinate_deriv x v).symm.trans (by rw [h,coordinate_deriv])

theorem on_face (x : D.space) : x ∈ D.space.model.boundary D.space ↔ u x ∈ D.edge := by
  let a := flat (point x)
  have hr : range D.space.model = modelSet (k+1) .halfSpace := by
    change range (lastModel k) = _
    ext v
    exact ⟨by rintro ⟨z,rfl⟩; exact z.property,fun hv => ⟨⟨v,hv⟩,rfl⟩⟩
  change D.space.model.IsBoundaryPoint x ↔ _
  rw [D.space.model.isBoundaryPoint_iff_not_isInteriorPoint,ModelWithCorners.IsInteriorPoint,hr]
  refine (SmoothManifolds.mem_modelFace_iff_not_mem_interior (a.toHalf (point x))).symm.trans ?_
  change (a.toHalf (point x)).val (Fin.last k) = 0 ↔ _
  rw [a.toHalf_val (y := point x) a.src]
  exact a.rim.symm

def surface (D : Caps k n) : Surface D where
  T := D.space
  dim := rfl
  u := u
  emb := Topology.IsEmbedding.subtypeVal
  smooth := D.smooth_u
  regular := regular_u
  image := Subtype.range_val
  face := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (on_face x).mp hx
    · intro h
      let x : D.space := (⟨v,D.edge_subset h⟩ : D.body)
      exact ⟨x,(on_face x).mpr h,rfl⟩
  coordinates x := ⟨_,(flat (point x)).project_smooth.contDiffAt,coords x⟩

theorem normal_deriv (x : D.space) (i : Fin n) (hi : q (u x - D.c i) = D.r^2)
    (v : Tangent D.space x) :
    cov (D.c i) (NormalSpec.derivative D.space u x v) = -(@id (E (k+1)) v) (Fin.last k) := by
  let a := flat (point x)
  let l : E (k+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last k)
  have he : l ∘ a.project = fun y => D.height + (-cov (D.c i)).toContinuousLinearMap y :=
    funext fun y => a.normal i hi y
  have hd := l.hasFDerivAt.comp (u x) (a.project_smooth.differentiable (by simp) _).hasFDerivAt
  rw [he] at hd
  have h := hd.unique ((-cov (D.c i)).toContinuousLinearMap.hasFDerivAt.const_add D.height)
  have hv := DFunLike.congr_fun h (NormalSpec.derivative D.space u x v)
  have hd' : mfderiv 𝓘(ℝ,E (k+2)) 𝓘(ℝ,E (k+1)) a.project (u x) =
      fderiv ℝ a.project (u x) :=
    (a.project_smooth.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.mfderiv
  have hcoord := coordinate_deriv x v
  rw [hd'] at hcoord
  change l (fderiv ℝ a.project (u x) (NormalSpec.derivative D.space u x v)) =
    -cov (D.c i) (NormalSpec.derivative D.space u x v) at hv
  have hh : -cov (D.c i) (NormalSpec.derivative D.space u x v) = l v := hv.symm.trans (congrArg l hcoord)
  exact neg_eq_iff_eq_neg.mp hh
end Caps

theorem radial_normal {M : Space} (f : M → E k) (hf : ContMDiff M.model 𝓘(ℝ,E k) ∞ f)
    (hu : ∀ x, q (f x) = 1) (x : M) (v : Tangent M x) :
    cov (f x) (NormalSpec.derivative M f x v) = 0 := by
  have h := ((q_deriv (f x)).hasMFDerivAt.comp x ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hc : q ∘ f = fun _ => (1:ℝ) := funext hu
  rw [hc,mfderiv_const] at h
  have hv := DFunLike.congr_fun h v
  change (0:ℝ) = 2 * cov (f x) (NormalSpec.derivative M f x v) at hv
  linarith

def prepend {V : Type} (x : V) (v : Fin k → V) : Fin (k+1) → V :=
  Fin.cons x v

@[simp] theorem prepend_zero {V : Type} (x : V) (v : Fin k → V) : prepend x v 0 = x := rfl
@[simp] theorem prepend_succ {V : Type} (x : V) (v : Fin k → V) (i : Fin k) :
    prepend x v i.succ = v i := by simp [prepend]

def columns (v : Fin k → E k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => v j i

theorem columns_ne {v : Fin k → E k} (h : LinearIndependent ℝ v) :
    (columns v).det ≠ 0 :=
  Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_col_iff.mp h)

def diagonalBlock (A : Matrix (Fin k) (Fin k) ℝ) :=
  columns (prepend (Pi.single 0 1 : E (k+1)) (fun j => prepend 0 (fun i => A i j)))

theorem block_det (A : Matrix (Fin k) (Fin k) ℝ) : (diagonalBlock A).det = A.det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp [diagonalBlock,columns,Matrix.submatrix]
  rfl

theorem change_columns {V : Type} [AddCommGroup V] [Module ℝ V]
    (x : E (k+1)) (L : V →ₗ[ℝ] E (k+1)) (a b : Module.Basis (Fin k) ℝ V) :
    (columns (prepend x (L ∘ b))).det =
      (columns (prepend x (L ∘ a))).det * (a.toMatrix b).det := by
  have h : columns (prepend x (L ∘ b)) =
      columns (prepend x (L ∘ a)) * diagonalBlock (a.toMatrix b) := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [diagonalBlock,columns]
    | succ j =>
      have h := congrArg (fun z => L z i) (a.sum_repr (b j))
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
      simpa [diagonalBlock,columns,Module.Basis.toMatrix_apply,mul_comm] using h.symm
  rw [h,Matrix.det_mul,block_det]

variable {M : Space} (f : M → E (M.dim+1))

def volume (x : M) (b : Frame M x) :=
  (columns (prepend (f x) (NormalSpec.derivative M f x ∘ b))).det

theorem volume_ne (hf : ContMDiff M.model 𝓘(ℝ,E (M.dim+1)) ∞ f)
    (hu : ∀ x, q (f x) = 1) (hr : ∀ x, Function.Injective (NormalSpec.derivative M f x))
    (x : M) (b : Frame M x) : volume f x b ≠ 0 := by
  apply columns_ne
  apply linearIndependent_finCons.mpr
  refine ⟨b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (hr x)),?_⟩
  rw [range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  rintro ⟨v,hv⟩
  have h := radial_normal f hf hu x v
  rw [hv,cov_self,hu] at h
  exact one_ne_zero h

open NormalBundles (pol_mul pol_cont nz)
open NormalSpec (polarity)

theorem volume_cont (hf : ContMDiff M.model 𝓘(ℝ,E (M.dim+1)) ∞ f)
    {U : Set M} {b : ∀ x, Frame M x} (hb : FrameOn M U b) :
    ContinuousOn (fun x => volume f x (b x)) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous fun x : U =>
    prepend (f x.val) (NormalSpec.derivative M f x.val ∘ b x.val) j i
  cases j using Fin.cases with
  | zero => exact (continuous_apply i).comp (hf.continuous.comp continuous_subtype_val)
  | succ j =>
    simp only [prepend_succ,Function.comp_apply]
    have h := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E (M.dim+1))).continuous.snd.comp
      (hf.continuous_tangentMap (by simp))).comp_continuousOn (hb j).continuousOn
    exact (continuous_apply i).comp (continuousOn_iff_continuous_domRestrict.mp h)

def orient (hf : ContMDiff M.model 𝓘(ℝ,E (M.dim+1)) ∞ f)
    (hu : ∀ x, q (f x) = 1) (hr : ∀ x, Function.Injective (NormalSpec.derivative M f x))
    (s : ℝ) (hs : |s| = 1) : GEO12.Orientation M where
  sign x b := s * polarity (volume f x b)
  unit x b := by rw [abs_mul,hs]; unfold polarity; split <;> norm_num
  change x a b := by
    have h : volume f x b = volume f x a * (a.toMatrix b).det :=
      change_columns _ _ a b
    rw [h,pol_mul (volume_ne f hf hu hr x a) (nz a b)]
    change _ = polarity _ * _
    ring
  continuous U _ b hb := by
    intro x hx
    exact continuousWithinAt_const.mul
      ((pol_cont (volume_ne f hf hu hr x (b x))).comp_continuousWithinAt (f := fun y => volume f y (b y))
        (volume_cont f hf hb x hx))

theorem cons_basis {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hd : Module.finrank ℝ V = k+1) (v : V) (w : Fin k → V)
    (hi : LinearIndependent ℝ w) (L : V →ₗ[ℝ] ℝ) (hv : L v ≠ 0) (hw : ∀ i, L (w i) = 0) :
    ∃ b : Module.Basis (Fin (k+1)) ℝ V, ⇑b = prepend v w := by
  have h : LinearIndependent ℝ (prepend v w) := by
    apply linearIndependent_finCons.mpr
    refine ⟨hi,fun he => hv ?_⟩
    exact (Submodule.span_le.mpr (show range w ⊆ LinearMap.ker L by
      rintro _ ⟨i,rfl⟩; exact hw i)) he
  exact ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp [hd]),by simp⟩

theorem axis_det (c : E (k+1)) (R : E k →ₗ[ℝ] E (k+1)) (v : Fin k → E k) :
    (columns (prepend c (R ∘ v))).det = (axes c R).det * (columns v).det := by
  have h : columns (prepend c (R ∘ v)) = axes c R * diagonalBlock (columns v) := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [axes,columns,diagonalBlock]
    | succ j =>
      have he : ∑ l, (v j l) • (Pi.single l 1 : E k) = v j := by
        ext t
        simp [Finset.sum_apply,Pi.single_apply]
      have ht := congrArg (fun z => R z i) he
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at ht
      simpa [axes,columns,diagonalBlock,mul_comm] using ht.symm
  rw [h,Matrix.det_mul,block_det]

@[simp] theorem prepend_one {V : Type} (x : V) (v : Fin (k+1) → V) :
    prepend x v 1 = v 0 := prepend_succ x v 0
@[simp] theorem ss_ne_one (j : Fin k) : j.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)

theorem swap_det (x y : E (k+2)) (v : Fin k → E (k+2)) :
    (columns (prepend x (prepend y v))).det = -(columns (prepend y (prepend x v))).det := by
  let s := Equiv.swap (0 : Fin (k+2)) (Fin.succ 0)
  have h : columns (prepend x (prepend y v)) =
      (columns (prepend y (prepend x v))).submatrix id s := by
    ext i j
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => ?_) l) j <;>
      simp [-Fin.succ_zero_eq_one,s,columns,Equiv.swap_apply_def]
  rw [h,Matrix.det_permute']
  simp [s]

theorem replace_det (x y : E (k+1)) (v : Fin k → E (k+1)) (L : E (k+1) →ₗ[ℝ] ℝ)
    (hx : 0 < L x) (hy : 0 < L y) (hv : ∀ i, L (v i) = 0)
    (hd : (columns (prepend x v)).det ≠ 0) :
    polarity (columns (prepend y v)).det = polarity (columns (prepend x v)).det := by
  have hi : LinearIndependent ℝ (prepend x v) := Matrix.linearIndependent_cols_of_det_ne_zero hd
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp [E])
  let t := b.repr y
  have e : ∑ i, t i • prepend x v i = y := by simpa [t,b] using b.sum_repr y
  have hp : 0 < t 0 := by
    have h := congrArg L e
    simp [map_sum,Fin.sum_univ_succ,hv] at h
    exact pos_of_mul_pos_left (h.symm ▸ hy : 0 < t 0 * L x) hx.le
  let A := columns (prepend x v)
  have hu : columns (prepend y v) = A.updateCol 0 (fun l => ∑ i, t i • A l i) := by
    ext i j
    cases j using Fin.cases with
    | zero =>
      simp [columns]
      simpa [Finset.sum_apply,columns,A] using (congrFun e i).symm
    | succ j => simp [A,columns]
  rw [hu,Matrix.det_updateCol_sum,smul_eq_mul,pol_mul hp.ne' hd]
  simp [polarity,hp]

theorem scale_det (c : E (k+2)) (z : E (k+1)) (v : Fin k → E (k+1))
    (R : E (k+1) →ₗ[ℝ] E (k+2)) (s t : ℝ) :
    (columns (prepend c (prepend (s • c + t • R z) (fun j => t • R (v j))))).det =
      (axes c R).det * (t^(k+1) * (columns (prepend z v)).det) := by
  let A := columns (prepend c (R ∘ (fun j => t • prepend z v j)))
  have h : columns (prepend c (prepend (s • c + t • R z) (fun j => t • R (v j)))) =
      A.updateCol (Fin.succ 0) (fun i => A i (Fin.succ 0) + s • A i 0) := by
    ext i j
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => ?_) l) j <;>
      simp [-Fin.succ_zero_eq_one,A,columns,add_comm]
  rw [h,Matrix.det_updateCol_add_smul_self _ (Fin.succ_ne_zero 0)]
  unfold A
  rw [axis_det,show columns (fun j => t • prepend z v j) = t • columns (prepend z v) from rfl,
    Matrix.det_smul,Fintype.card_fin]

theorem transport_det {m d : ℕ} (h : m = d) (x : E (m+1)) (v : Fin m → E (m+1))
    (T : E (m+1) →ₗ[ℝ] E (d+1)) (ht : ∀ y l, T y l = y (Fin.cast (congrArg Nat.succ h.symm) l)) :
    (columns (prepend (T x) (fun i => T (v (Fin.cast h.symm i))))).det =
      (columns (prepend x v)).det := by
  subst d
  have he : ∀ y, T y = y := fun y => funext (ht y)
  simp [he]

theorem source_frame (i : Fin F.n) (x : F.S) (b : Frame F.P (F.e i x)) :
    ∃ a : Frame F.S x, (∀ j, b (Fin.cast F.eqdim j) =
        mfderiv F.S.model F.P.model (F.e i) x (a j)) ∧
      F.sp.sign (F.e i x) b = F.sphere.u.sign x a := by
  let L := mfderiv F.S.model F.P.model (F.e i) x
  have hi : Function.Injective L := (F.emb i).1.2 x
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by change Module.finrank ℝ (E F.S.dim) = Module.finrank ℝ (E F.P.dim); rw [F.eqdim])).mp hi
  let A := LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩
  let a := (b.reindex (finCongr F.eqdim).symm).map A.symm
  obtain ⟨c,hc,hp⟩ := F.positive i x a
  have h : c = b := by
    ext j
    obtain ⟨l,rfl⟩ := (finCongr F.eqdim).surjective j
    rw [show finCongr F.eqdim l = Fin.cast F.eqdim l from rfl,hc]
    unfold a
    rw [Module.Basis.map_apply,Module.Basis.reindex_apply]
    exact A.apply_symm_apply (b (Fin.cast F.eqdim l))
  subst c
  exact ⟨a,hc,hp⟩

theorem Caps.axis_ne (D : Caps k n) (i : Fin n) : (axes (D.c i) (D.R i)).det ≠ 0 := by
  have hin : Function.Injective (D.R i) := by
    intro x y h
    apply D.param_inj i
    rw [Caps.param,Caps.param,h]
  rw [show axes (D.c i) (D.R i) = columns (prepend (D.c i) (D.R i ∘ Pi.basisFun ℝ (Fin (k+1)))) by
    ext l j; cases j using Fin.cases <;> simp [axes,columns,Pi.basisFun_apply]]
  apply columns_ne (v := prepend (D.c i) (D.R i ∘ Pi.basisFun ℝ (Fin (k+1))))
  apply linearIndependent_finCons.mpr
  refine ⟨(Pi.basisFun ℝ _).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hin),?_⟩
  rw [range_comp,← Submodule.map_span,Module.Basis.span_eq,Submodule.map_top]
  rintro ⟨w,hw⟩
  have ha := D.orth i w
  rw [hw,← cov_apply,cov_self,D.unit] at ha
  exact one_ne_zero ha

def rimCols (p : F.P) (b : Frame F.P p) := NormalSpec.derivative F.P (marking F C) p ∘ b

theorem rim_data (i : Fin F.n) (x : F.S) (b : Frame F.P (F.e i x)) :
    (∀ l, cov (C.c i) (rimCols F C (F.e i x) b l) = 0) ∧
    let d := (columns (prepend (C.c i)
      (prepend (marking F C (F.e i x)) (rimCols F C (F.e i x) b)))).det
    d ≠ 0 ∧ polarity d = polarity (axes (C.c i) (C.R i)).det * F.sp.sign (F.e i x) b := by
  obtain ⟨a,ha,hp⟩ := source_frame F i x b
  let w := NormalSpec.derivative F.S F.sphere.radial x ∘ a
  let z := fun j => coordMap F (w (Fin.cast F.eqdim.symm j))
  have hw : rimCols F C (F.e i x) b = fun j => C.width • C.R i (z j) := by
    have h := mfderiv_comp x ((marking_smooth F C _).mdifferentiableAt (by simp))
      (((F.emb i).1.1 x).mdifferentiableAt (by simp))
    rw [show marking F C ∘ F.e i = circleMap F C i from funext (marking_e F C i),
      circle_deriv] at h
    funext j
    obtain ⟨l,rfl⟩ := (finCongr F.eqdim).surjective j
    change NormalSpec.derivative F.P (marking F C) _ (b (Fin.cast F.eqdim l)) =
      C.width • C.R i (coordMap F (w (Fin.cast F.eqdim.symm (Fin.cast F.eqdim l))))
    rw [ha,Fin.cast_cast,Fin.cast_refl]
    exact DFunLike.congr_fun h.symm (a l)
  have hr : ∀ y, q (F.sphere.radial y) = 1 := by
    intro y
    have h := mem_range_self (f := F.sphere.radial) y
    rw [F.sphere.onto] at h
    exact h
  have hd : (columns (prepend (radial F x) z)).det = volume F.sphere.radial x a :=
    transport_det F.eqdim (F.sphere.radial x) w (coordMap F) (fun _ _ => rfl)
  have hn := volume_ne F.sphere.radial F.sphere.smooth hr F.sphere.regular x a
  have hv : polarity (volume F.sphere.radial x a) = F.sp.sign (F.e i x) b :=
    (F.sphere.positive x a).symm.trans hp.symm
  rw [hw]
  constructor
  · intro j
    rw [map_smul,cov_apply,C.orth,smul_zero]
  · have he : marking F C (F.e i x) =
        C.height • C.c i + C.width • C.R i (radial F x) := marking_e F C i x
    dsimp only
    rw [he,scale_det,hd]
    have ht := pow_pos C.width_pos (F.P.dim+1)
    refine ⟨mul_ne_zero (C.axis_ne i) (mul_ne_zero ht.ne' hn),?_⟩
    rw [pol_mul (C.axis_ne i) (mul_ne_zero ht.ne' hn),pol_mul ht.ne' hn,hv,
      show polarity (C.width ^ (F.P.dim+1)) = 1 from ite_eq_left ht,one_mul]

theorem neg_polarity {z : ℝ} (hz : z ≠ 0) : polarity (-z) = -polarity z := by
  unfold polarity
  rcases hz.lt_or_gt with h|h
  · simp [h.not_gt,h]
  · simp [h,h.not_gt]

theorem boundary_sign {c y v : E (k+2)} {w : Fin k → E (k+2)}
    (hc : cov c c = 1) (hy : cov y y = 1) (ht : 0 < 1 - (cov c y)^2)
    (hv : 0 < cov c v) (hyv : cov y v = 0) (hw : ∀ l, cov c (w l) = 0)
    (hyw : ∀ l, cov y (w l) = 0)
    (hd : (columns (prepend c (prepend y w))).det ≠ 0)
    (hn : (columns (prepend y (prepend v w))).det ≠ 0) :
    polarity (columns (prepend y (prepend v w))).det =
      -polarity (columns (prepend c (prepend y w))).det := by
  let L := cov c - cov c y • cov y
  have hl : 0 < L c := by
    simp only [L,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hc,cov_symm y c]
    nlinarith
  have hm : 0 < L v := by simpa [L,hyv] using hv
  have hz : ∀ l, L (prepend y w l) = 0 := by
    intro l
    cases l using Fin.cases <;> simp [L,hy,hw,hyw]
  rw [swap_det] at hn ⊢
  rw [neg_polarity (neg_ne_zero.mp hn),replace_det c v _ L hl hm hz hd]

theorem factor_exists (D : Caps k n) : ∃ s : ℝ, |s| = 1 ∧
    ∀ i, s = -polarity (axes (D.c i) (D.R i)).det := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => exact ⟨1,abs_one,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i⟩ := h
    refine ⟨_,?_,fun j => congrArg Neg.neg (D.common i j)⟩
    unfold polarity
    split <;> norm_num

namespace Caps
variable (D : Caps k n)
theorem norm_u (p : D.space) : q (u p) = 1 := (point p).property.1

def orientation (s : ℝ) (hs : |s| = 1) : GEO12.Orientation D.space :=
  orient (M := D.space) (u (D := D)) D.smooth_u D.norm_u regular_u s hs
end Caps

def push (p : F.P) :=
  mfderiv F.P.model C.surface.T.model (C.surface.incl F) p

theorem push_eq (p : F.P) (w : Tangent F.P p) :
    NormalSpec.derivative C.space Caps.u (C.surface.incl F p) (push F C p w) =
      NormalSpec.derivative F.P (marking F C) p w := by
  have h := mfderiv_comp p ((C.smooth_u _).mdifferentiableAt (by simp))
    ((C.surface.incl_smooth F p).mdifferentiableAt (by simp))
  have he : Caps.u (D := C) ∘ C.surface.incl F = marking F C := C.surface.incl_eq F
  have hd : mfderiv F.P.model 𝓘(ℝ,E (F.P.dim+2)) (Caps.u (D := C) ∘ C.surface.incl F) p w =
      NormalSpec.derivative F.P (marking F C) p w := by
    rw [he]; rfl
  exact (DFunLike.congr_fun h.symm w).trans hd

theorem induced (s : ℝ) (hs : |s| = 1)
    (hc : ∀ i, s = -polarity (axes (C.c i) (C.R i)).det) :
    BoundaryOrientation (C.surface.boundary F) (C.orientation s hs) F.sp := by
  intro p
  obtain ⟨⟨i,x⟩,rfl⟩ := F.union.surjective p
  intro b v hv
  let p := F.e i x
  let y : C.space := C.surface.incl F p
  let D := NormalSpec.derivative C.space Caps.u y
  let c := C.c i
  let W := push F C p ∘ b
  let w := rimCols F C p b
  have he : Caps.u y = marking F C p := congrFun (C.surface.incl_eq F) p
  have hi : q (Caps.u y - C.c i) = C.r^2 := by
    rw [he,show marking F C p = circleMap F C i x from marking_e F C i x]
    exact (circle_mem F C i x).2
  have hpos : 0 < cov c (D v) := by
    obtain ⟨_,l,hl,hv⟩ := hv
    have hel : l = Fin.last F.P.dim := by
      apply Fin.ext
      exact Nat.succ.inj hl
    subst l
    exact (C.normal_deriv y i hi v).symm ▸ neg_pos.mpr hv
  obtain ⟨hw,hd,hsg⟩ := rim_data F C i x b
  have hW : ∀ j, D (W j) = w j := fun j => push_eq F C p (b j)
  have hli : LinearIndependent ℝ W :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (C.surface.incl_regular F p))
  have hf : Module.finrank ℝ (Tangent C.space y) = F.P.dim + 1 := by
    change Module.finrank ℝ (E (F.P.dim+1)) = _
    simp [E]
  have hzero : ∀ j, (cov c).comp D (W j) = 0 := by
    intro j
    rw [LinearMap.comp_apply,hW]
    exact hw j
  obtain ⟨a,ha⟩ := cons_basis hf v W hli ((cov c).comp D) hpos.ne' hzero
  refine ⟨a,?_,?_,?_⟩
  · change a 0 = v
    rw [ha,prepend_zero]
  · intro j
    change a j.succ = W j
    rw [ha,prepend_succ]
  have hmat : volume (M := C.space) Caps.u y a =
      (columns (prepend (Caps.u y) (prepend (D v) w))).det := by
    have h : D ∘ a = prepend (D v) w := by
      rw [ha]
      funext j
      cases j using Fin.cases <;> simp [hW]
    change (columns (prepend (Caps.u y) (D ∘ a))).det = _
    rw [h]
  have hn := volume_ne (M := C.space) Caps.u C.smooth_u C.norm_u Caps.regular_u y a
  rw [hmat] at hn
  have hrad : ∀ t, cov (Caps.u y) (D t) = 0 :=
    radial_normal (M := C.space) Caps.u C.smooth_u C.norm_u y
  have hyw : ∀ l, cov (Caps.u y) (w l) = 0 := by
    intro l
    rw [← hW]
    exact hrad _
  have hlat : cov c (Caps.u y) = C.height := by
    have h := C.latitude (Caps.u y) (C.norm_u y) i
    rw [hi] at h
    unfold c
    linarith
  have hsign := boundary_sign (c := c) (y := Caps.u y) (v := D v) (w := w)
    ((cov_self c).trans (C.unit i)) ((cov_self _).trans (C.norm_u y))
    (by rw [hlat]; exact C.ht) hpos (hrad v) hw hyw (by rw [he]; exact hd) hn
  change s * polarity (volume (M := C.space) Caps.u y a) = F.sp.sign p b
  rw [hmat,hsign,he,hc i]
  change -polarity (axes (C.c i) (C.R i)).det *
    -polarity (columns (prepend (C.c i) (prepend (marking F C (F.e i x))
      (rimCols F C (F.e i x) b)))).det = _
  rw [hsg]
  unfold polarity
  split <;> ring

theorem exists_round : OddNullRoundSpec.conclusion := by
  intro F
  obtain ⟨C⟩ := caps_exist F.P.dim F.n
  obtain ⟨s,hs,hc⟩ := factor_exists C
  exact ⟨C.surface.toRound F (C.orientation s hs) (induced F C s hs hc)⟩

end IndexGeometry.TOP08.OddNullRound
