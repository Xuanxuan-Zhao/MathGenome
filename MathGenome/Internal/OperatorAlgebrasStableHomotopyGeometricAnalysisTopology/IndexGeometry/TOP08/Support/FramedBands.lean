import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedBands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedNull
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedBinary

noncomputable section
namespace IndexGeometry.TOP08.FramedBands
open FramedSumSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

section Preparation
variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
  {n q k : ℕ}

open FramedNull (null_disk change_det columns frame_det_general)
open private bound mat_id from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedNull
open FramedBinary (smooth_of_radial)

private theorem coord (y : Disk k) (i : Fin (k+1)) : -1 ≤ y.val i ∧ y.val i ≤ 1 := by
  have e := (norm_le_pi_norm y.val i).trans (bound y)
  rwa [Real.norm_eq_abs,abs_le] at e

private def first (k : ℕ) (u : C(Time × ℝ, ℝ))
    (hu : ∀ t x, -1 ≤ x → x ≤ 1 → -1 ≤ u (t,x) ∧ u (t,x) ≤ 1) :
    C(Time × Disk k, Disk k) where
  toFun p := ⟨fun i => if i = 0 then u (p.1,p.2.val i) else p.2.val i, by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs,abs_le]
    have hi := coord p.2 i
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

private def half (k : ℕ) (s : ℝ) (hs : s = -1 ∨ s = 1) : C(Disk k, Disk k) :=
  let F := first k ⟨fun p => (p.2+s)/2,by fun_prop⟩ (by
    intro t x l r
    change -1 ≤ (x+s)/2 ∧ (x+s)/2 ≤ 1
    rcases hs with rfl | rfl <;> constructor <;> linarith)
  ⟨fun y => F (0,y),by fun_prop⟩

private def squeeze (k : ℕ) : C(Time × Disk k, Disk k) :=
  first k ⟨fun p => min 1 (p.2 + p.1.val * (p.2+1)),by fun_prop⟩ (by
    intro t x l r
    exact ⟨le_min (by norm_num) (l.trans (le_add_of_nonneg_right
      (mul_nonneg t.property.1 (by linarith)))),min_le_left _ _⟩)

private theorem squeeze_zero (y : Disk k) : squeeze k (0,y) = y := by
  apply Subtype.ext
  funext i
  change (if i = 0 then min 1 (y.val i + (0 : Time).val * (y.val i+1)) else y.val i) = _
  simp [min_eq_right (coord y i).2]

private theorem squeeze_left (y : Disk k) :
    squeeze k (1,half k (-1) (.inl rfl) y) = y := by
  apply Subtype.ext
  funext i
  simp only [squeeze,first,half,ContinuousMap.coe_mk,show (1 : Time).val = 1 from rfl,one_mul]
  split
  · rw [min_eq_right (by linarith [(coord y i).2])]
    ring
  · rfl

private theorem squeeze_right (y : Disk k) :
    (squeeze k (1,half k 1 (.inr rfl) y)).val 0 = 1 := by
  simp only [squeeze,first,half,ContinuousMap.coe_mk,show (1 : Time).val = 1 from rfl,one_mul,ite_true]
  exact min_eq_left (by linarith [(coord y 0).1])

private theorem squeeze_rim (t : Time) (y : Disk k) (hy : ‖y.val‖ = 1) :
    ‖(squeeze k (t,y)).val‖ = 1 := by
  refine le_antisymm (bound _) (le_of_not_gt fun hlt => ?_)
  have small := (pi_norm_lt_iff zero_lt_one).mp hlt
  apply (ne_of_lt ((pi_norm_lt_iff (x := y.val) zero_lt_one).mpr ?_)) hy
  intro i
  specialize small i
  change ‖if i = 0 then min 1 (y.val i + t.val * (y.val i+1)) else y.val i‖ < 1 at small
  split at small
  · rw [Real.norm_eq_abs,abs_lt] at small ⊢
    have hyi := coord y i
    constructor
    · by_contra! hn
      rw [show y.val i = -1 by linarith] at small
      norm_num at small
    · by_contra! hn
      rw [min_eq_left (by nlinarith [t.property.1] : (1:ℝ) ≤ y.val i + t.val * (y.val i+1))] at small
      exact lt_irrefl _ small.2
  · exact small

private theorem factor_rim (S : FramedSumSpec.Sphere P) {Y : Type} [TopologicalSpace Y]
    (f : C(Y,Disk P.dim)) (hf : ∀ y, ‖(f y).val‖ = 1) :
    ∃ r : C(Y,P), ∀ y, S.rim (r y) = f y := by
  let : CompactSpace P := S.closed.1
  have hr (y) : f y ∈ Set.range S.rim := by rw [S.boundary]; exact hf y
  choose r e using hr
  refine ⟨⟨r,?_⟩,e⟩
  apply (S.rim.continuous.isClosedEmbedding (FramedCollar.rim_injective S)).isEmbedding.continuous_iff.mpr
  rw [show S.rim ∘ r = f from funext e]
  exact f.continuous

/-- Insert an extra half cube by squeezing it onto the positive face. -/
theorem singleton_core (a : Fin n → Core S R b) (c : Core S R b)
    (x : Letter (Pi1 R.M b) n) (hc : Copy (a x.1) c x.2.1 x.2.2) :
    SumCore a [x] c := by
  let F := squeeze P.dim
  let L := half P.dim (-1) (.inl rfl)
  let J := half P.dim 1 (.inr rfl)
  let B : C(Time × P,Disk P.dim) := ⟨fun p => F (p.1,S.rim p.2),by fun_prop⟩
  obtain ⟨u,hu⟩ := factor_rim S B (by
    intro p
    apply squeeze_rim
    have mem : S.rim p.2 ∈ Set.range S.rim := Set.mem_range_self _
    rw [S.boundary] at mem
    exact mem)
  have u0 (y) : u (0,y) = y :=
    FramedCollar.rim_injective S ((hu (0,y)).trans (squeeze_zero _))
  let z : Core S R b := {
    lift := ⟨fun y => c.lift (u (1,y)),by fun_prop⟩
    fill := ⟨fun y => c.fill (F (1,y)),by fun_prop⟩
    edge := fun y => (congrArg c.fill (hu (1,y))).symm.trans (c.edge _) }
  have rel : Related c z :=
    ⟨⟨c.lift.comp u,fun y => congrArg c.lift (u0 y),fun _ => rfl⟩,
     ⟨c.fill.comp F,fun y => congrArg c.fill (squeeze_zero y),fun _ => rfl⟩,
     fun t y => (congrArg c.fill (hu (t,y))).symm.trans (c.edge _)⟩
  obtain ⟨v,hv⟩ := factor_rim S (⟨fun y => F (1,J y),by fun_prop⟩ :
      C(Disk P.dim, Disk P.dim)) (by
    intro y
    refine le_antisymm (bound _) ?_
    have he := norm_le_pi_norm (F (1,J y)).val 0
    rw [show (F (1,J y)).val 0 = 1 from squeeze_right y,norm_one] at he
    exact he)
  let g := c.lift.comp v
  let r : Core S R b := ⟨g.comp S.rim,z.fill.comp J,
    fun y => (congrArg c.fill (hv (S.rim y))).symm.trans (c.edge _)⟩
  have nr : SumCore a [] r := null_disk a r g (fun _ => rfl)
    (fun y => (congrArg c.fill (hv y)).symm.trans (c.edge _))
  have refl (d : Core S R b) : Related d d :=
    ⟨.refl _,.refl _,fun _ => d.edge⟩
  refine .cons x [] c c r hc nr ⟨z,c,r,L,J,rel,⟨fun _ _ => rfl,
    fun y => congrArg c.fill (squeeze_left y).symm,?_⟩,⟨fun _ _ => rfl,fun _ => rfl,?_⟩,
    ?_,refl c,refl r⟩
  · intro i j e
    apply congrArg c.lift
    apply FramedCollar.rim_injective S
    exact (squeeze_left (S.rim i)).symm.trans
      ((congrArg (fun y => F (1,y)) e).trans (hu (1,j)).symm)
  · intro i j e
    apply congrArg c.lift
    apply FramedCollar.rim_injective S
    exact (hv (S.rim i)).trans ((congrArg (fun y => F (1,y)) e).trans (hu (1,j)).symm)
  · intro i j e
    apply congrArg c.lift
    apply FramedCollar.rim_injective S
    exact (squeeze_left (S.rim i)).symm.trans
      ((congrArg (fun y => F (1,y)) e).trans (hv (S.rim j)).symm)

private theorem margin {Y : Type} (f : Y → ℝ) (D : Set Y) (hd : D.Finite)
    (hf : ∀ x ∈ D, f x < 1) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ D, f x < c := by
  induction D, hd using Set.Finite.induction_on with
  | empty => exact ⟨1/2, by norm_num, by norm_num, by simp⟩
  | @insert x D _ _ ih =>
    obtain ⟨c,hc,hu,hD⟩ := ih (fun y hy => hf y (Set.mem_insert_of_mem _ hy))
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hu (hf x (Set.mem_insert _ _)))
    refine ⟨r,hc.trans ((le_max_left _ _).trans_lt hr),hr',?_⟩
    rintro y (rfl | hy)
    · exact (le_max_right _ _).trans_lt hr
    · exact (hD _ hy).trans ((le_max_left _ _).trans_lt hr)

private theorem slope_lt {a b t : ℝ} (hu : a^2 + b^2 ≤ 1) (ht : t ≠ b/a) :
    |(a+t*b)/Real.sqrt (1+t^2)| < 1 := by
  have pos : 0 < 1+t^2 := by positivity
  rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr pos),div_lt_iff₀ (Real.sqrt_pos.mpr pos),one_mul]
  have e := Real.sq_sqrt pos.le
  have lt : (a+t*b)^2 < 1+t^2 := by
    by_cases ha : a = 0
    · subst a
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hu ⊢
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu)]
    have ne : t*a - b ≠ 0 := sub_ne_zero.mpr (fun he => ht ((eq_div_iff ha).mpr he))
    nlinarith [sq_pos_of_ne_zero ne, mul_nonneg pos.le (sub_nonneg.mpr hu)]
  rw [abs_lt]
  constructor <;> nlinarith [Real.sqrt_pos.mpr pos]

/-- In the coordinate plane spanned by 0 and i, one choice of rotation
leaves a uniform open latitude margin around the entire finite hit set. -/
theorem cap_margin (S : FramedSumSpec.Sphere P) (i : Fin (P.dim+1)) (hi : i ≠ 0)
    (D : Set P) (hd : D.Finite) :
    ∃ t c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ D,
      |(S.radial x 0 + t*S.radial x i)/Real.sqrt (1+t^2)| < c := by
  obtain ⟨t,ht⟩ := (hd.image (fun x => S.radial x i / S.radial x 0)).exists_notMem
  refine ⟨t,margin _ D hd ?_⟩
  intro x hx
  apply slope_lt _ (fun e => ht ⟨x,hx,e.symm⟩)
  have mem : S.radial x ∈ Set.range S.radial := Set.mem_range_self _
  rw [S.onto] at mem
  have e : ∑ j, (S.radial x j)^2 = 1 := mem
  have le : ∑ j ∈ ({0,i} : Finset (Fin (P.dim+1))), (S.radial x j)^2 ≤
      ∑ j, (S.radial x j)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  simpa [hi.symm] using le.trans_eq e

/-- Rotation taking the direction (1,t) in the 0,i plane to the north pole. -/
def turn (i : Fin (k+1)) (t : ℝ) (v : E (k+1)) : E (k+1) :=
  fun j => if j = 0 then (v 0+t*v i)/Real.sqrt (1+t^2)
    else if j = i then (v i-t*v 0)/Real.sqrt (1+t^2) else v j

theorem turn_zero (i : Fin (k+1)) (v : E (k+1)) : turn i 0 v = v := by
  funext j
  by_cases h0 : j = 0
  · simp [turn,h0]
  by_cases hi : j = i
  · subst j; simp [turn,h0]
  simp [turn,h0,hi]

theorem turn_inv (i : Fin (k+1)) (hi : i ≠ 0) (t : ℝ) (v : E (k+1)) :
    turn i (-t) (turn i t v) = v := by
  have pos : 0 < 1+t^2 := by positivity
  have hs := Real.sqrt_pos.mpr pos
  have sq := Real.sq_sqrt pos.le
  funext j
  by_cases h0 : j = 0
  · subst j
    simp [turn,hi]
    field_simp
    rw [sq]
    ring
  by_cases hj : j = i
  · subst j
    simp [turn,hi]
    field_simp
    rw [sq]
    ring
  simp [turn,h0,hj]

theorem turn_sq (i : Fin (k+1)) (hi : i ≠ 0) (t : ℝ) (v : E (k+1)) :
    ∑ j, (turn i t v j)^2 = ∑ j, (v j)^2 := by
  have mem : i ∈ Finset.univ.erase (0 : Fin (k+1)) := by simp [hi]
  have pair : (turn i t v 0)^2 + (turn i t v i)^2 = (v 0)^2 + (v i)^2 := by
    have pos : 0 < 1+t^2 := by positivity
    simp only [turn,ite_true,ite_eq_right hi,div_pow,Real.sq_sqrt pos.le]
    field_simp
    ring
  have tail : ∑ j ∈ (Finset.univ.erase 0).erase i, (turn i t v j)^2 =
      ∑ j ∈ (Finset.univ.erase 0).erase i, (v j)^2 := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp only [Finset.mem_erase] at hj
    simp [turn,hj.1,hj.2.1]
  have split_sum (w : E (k+1)) : ∑ j, (w j)^2 =
      ((w 0)^2 + (w i)^2) + ∑ j ∈ (Finset.univ.erase 0).erase i, (w j)^2 := by
    rw [add_assoc,Finset.add_sum_erase _ (fun j => (w j)^2) mem,Finset.add_sum_erase _ (fun j => (w j)^2) (Finset.mem_univ _)]
  rw [split_sum (turn i t v),split_sum v,pair,tail]

theorem turn_continuous (i : Fin (k+1)) :
    Continuous (fun p : ℝ × E (k+1) => turn i p.1 p.2) := by
  apply continuous_pi
  intro j
  unfold turn
  by_cases h0 : j = 0
  · simp only [ite_eq_left h0]
    fun_prop (disch := intros; positivity)
  by_cases hj : j = i
  · simp only [ite_eq_right h0,ite_eq_left hj]
    fun_prop (disch := intros; positivity)
  simp only [ite_eq_right h0,ite_eq_right hj]
  exact (continuous_apply j).comp continuous_snd

theorem sphere_turn (S : FramedSumSpec.Sphere P) (i : Fin (P.dim+1)) (hi : i ≠ 0) :
    ∃ H : C(ℝ × P,P), (∀ t x, S.radial (H (t,x)) = turn i t (S.radial x)) ∧
      (∀ x, H (0,x) = x) ∧ ∀ t x, H (-t,H (t,x)) = x := by
  have mem (p : ℝ × P) : turn i p.1 (S.radial p.2) ∈ Set.range S.radial := by
    have e : S.radial p.2 ∈ Set.range S.radial := Set.mem_range_self _
    rw [S.onto] at e ⊢
    exact (turn_sq i hi p.1 (S.radial p.2)).trans e
  choose H hH using mem
  have ch : Continuous H := by
    apply S.emb.continuous_iff.mpr
    rw [show S.radial ∘ H = _ from funext hH]
    exact (turn_continuous i).comp (continuous_fst.prodMk (S.smooth.continuous.comp continuous_snd))
  refine ⟨⟨H,ch⟩,fun _ _ => hH _,fun x => S.emb.injective ((hH (0,x)).trans (turn_zero i _)),?_⟩
  intro t x
  apply S.emb.injective
  change S.radial (H (-t,H (t,x))) = _
  rw [hH,hH]
  exact turn_inv i hi t _

open Set Filter

theorem turn_smooth (i : Fin (k+1)) :
    ContDiff ℝ ∞ (fun p : ℝ × E (k+1) => turn i p.1 p.2) := by
  rw [contDiff_pi]
  intro j
  unfold turn
  have ca : ContDiff ℝ ∞ (fun p : ℝ × E (k+1) => p.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin (k+1) => ℝ) (0 : Fin (k+1))).comp contDiff_snd
  have cb : ContDiff ℝ ∞ (fun p : ℝ × E (k+1) => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin (k+1) => ℝ) i).comp contDiff_snd
  by_cases h0 : j = 0
  · simp only [ite_eq_left h0]
    fun_prop (disch := intros; positivity)
  by_cases hj : j = i
  · simp only [ite_eq_right h0,ite_eq_left hj]
    fun_prop (disch := intros; positivity)
  simp only [ite_eq_right h0,ite_eq_right hj]
  exact (contDiff_apply ℝ (fun _ : Fin (k+1) => ℝ) j).comp contDiff_snd

theorem sphere_turn_smooth (S : FramedSumSpec.Sphere P) (i : Fin (P.dim+1))
    (H : C(ℝ × P,P)) (he : ∀ t x, S.radial (H (t,x)) = turn i t (S.radial x)) :
    ContMDiff (𝓘(ℝ,ℝ).prod P.model) P.model ∞ H := by
  apply smooth_of_radial S
  rw [show S.radial ∘ H = (fun p : ℝ × E (P.dim+1) => turn i p.1 p.2) ∘
    (fun p : ℝ × P => (p.1,S.radial p.2)) from funext (fun p => he _ _)]
  apply (turn_smooth i).contMDiff.comp
  exact contMDiff_fst.prodMk_space (S.smooth.comp contMDiff_snd)

variable {I : Type} [Finite I]

/-- All source points occurring in multiple fibres of the indexed map. -/
theorem finite_branches [ConnectedSpace R.M] (p : I → Sheet S R b h)
    (tr : Pairwise fun i k => ∀ x y, baseMap (p i).lift x = baseMap (p k).lift y →
      (IntersectionSpec.block h (derivative (p i).lift x) (derivative (p k).lift y)).det ≠ 0) :
    {x : P | ∃ i j y, (i,x) ≠ (j,y) ∧ baseMap (p i).lift x = baseMap (p j).lift y}.Finite := by
  let : CompactSpace P := S.closed.1
  let D := fun i j => {z : P × P | (i,z.1) ≠ (j,z.2) ∧
    baseMap (p i).lift z.1 = baseMap (p j).lift z.2}
  have fin (i j) : (D i j).Finite := by
    by_cases hij : i = j
    · subst j
      apply (Intersections.finiteDoubles (p i).lift S.closed (p i).immersed h
        (p i).transverse).subset
      exact fun z hz => ⟨fun he => hz.1 (Prod.ext rfl he),hz.2⟩
    obtain ⟨c,_,wc⟩ := Intersections.fundamentalCycle S.closed S.u
    have hm := Intersections.finiteHits (f := (p i).lift) (g := (p j).lift)
      (z := fun z => orientedSign h R.o S.u (p i).lift (p j).lift z.1 z.2)
      (fun z hz => Intersections.orientedHit S.closed h R.o S.u wc
        (p i).immersed.1 (p j).immersed.1 _ _ (tr hij _ _ hz))
    exact hm.subset (fun z hz => hz.2)
  refine ((Set.finite_iUnion (fun i => Set.finite_iUnion (fin i))).image Prod.fst).subset ?_
  rintro x ⟨i,j,y,hne,he⟩
  exact ⟨(x,y),Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hne,he⟩⟩,rfl⟩

/-- One smooth isotopy works simultaneously for every sheet. Apply its
inverse at the terminal parameter to reparametrize each input lift. -/
theorem move_poles [ConnectedSpace R.M] (p : I → Sheet S R b h)
    (tr : Pairwise fun i k => ∀ x y, baseMap (p i).lift x = baseMap (p k).lift y →
      (IntersectionSpec.block h (derivative (p i).lift x) (derivative (p k).lift y)).det ≠ 0) :
    ∃ (H : C(ℝ × P,P)) (c : ℝ), 0 < c ∧ c < 1 ∧
      ContMDiff (𝓘(ℝ,ℝ).prod P.model) P.model ∞ H ∧
      (∀ x, H (0,x) = x) ∧ (∀ t x, H (-t,H (t,x)) = x) ∧
      ∀ i j x y, (i,x) ≠ (j,y) → baseMap (p i).lift x = baseMap (p j).lift y →
        |S.radial (H (1,x)) 0| < c := by
  have hdim := S.pos
  let l : Fin (P.dim+1) := ⟨1,by omega⟩
  have hl : l ≠ 0 := by simp [l,Fin.ext_iff]
  obtain ⟨t,c,lo,hi,small⟩ := cap_margin S l hl _ (finite_branches p tr)
  obtain ⟨H,he,h0,hinv⟩ := sphere_turn S l hl
  let B : ℝ × P → ℝ × P := fun u => (u.1*t,u.2)
  have sb : ContMDiff (𝓘(ℝ,ℝ).prod P.model) (𝓘(ℝ,ℝ).prod P.model) ∞ B :=
    (contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd
  refine ⟨⟨H ∘ B,H.continuous.comp sb.continuous⟩,c,lo,hi,
    (sphere_turn_smooth S l H he).comp sb,?_,?_,?_⟩
  · intro x
    simp [B,h0]
  · intro u x
    simp [B,neg_mul,hinv]
  · intro i j x y ne eq
    have hsmall := small x ⟨i,j,y,ne,eq⟩
    simpa [B,he,turn] using hsmall

open IntersectionFundamental (mat mat_comp coord coord_unit triv chartSign_eq frameSign
  frameSign_stable sign_mul sign_stable)

private theorem mat_unit {k : ℕ} (D : E k →L[ℝ] E k) (hd : Function.Bijective D) :
    (mat D).det ≠ 0 := by
  rw [mat,LinearMap.det_toMatrix']
  exact (LinearEquiv.ofBijective D.toLinearMap hd).isUnit_det'.ne_zero

private theorem mat_cont (k : ℕ) :
    Continuous (fun D : E k →L[ℝ] E k => (mat D).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [mat,LinearMap.toMatrix'_apply]
  change Continuous (fun D : E k →L[ℝ] E k => D (Pi.single j 1) i)
  fun_prop

/-- A smooth deformation of the source with an explicit time-reversed inverse. -/
structure Rotation (P : Space) where
  H : C(ℝ × P,P)
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod P.model) P.model ∞ H
  start : ∀ x, H (0,x) = x
  inverse : ∀ t x, H (-t,H (t,x)) = x

namespace Rotation
variable (u : Rotation P)

def atTime (t : ℝ) : C(P,P) := ⟨fun x => u.H (t,x),by fun_prop⟩

theorem smooth_atTime (t : ℝ) : GEO12.Smooth P P (u.atTime t) :=
  u.smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem injective (t : ℝ) : Function.Injective (u.atTime t) :=
  Function.LeftInverse.injective (show Function.LeftInverse (u.atTime (-t)) (u.atTime t)
    from u.inverse t)

abbrev D (t : ℝ) (x : P) : E P.dim →L[ℝ] E P.dim :=
  mfderiv P.model P.model (u.atTime t) x

theorem bijective (t : ℝ) (x : P) : Function.Bijective (u.D t x) := by
  have d := mfderiv_comp x ((u.smooth_atTime (-t) (u.atTime t x)).mdifferentiableAt (by simp))
    ((u.smooth_atTime t x).mdifferentiableAt (by simp))
  have e : u.atTime (-t) ∘ u.atTime t = id := funext (u.inverse t)
  have he : (u.D (-t) (u.atTime t x)).comp (u.D t x) = ContinuousLinearMap.id ℝ _ := by
    refine d.symm.trans ?_
    rw [e,mfderiv_id]
    rfl
  have inj : Function.Injective (u.D t x) := by
    intro a b hab
    exact (DFunLike.congr_fun he a).symm.trans
      ((congrArg (u.D (-t) (u.atTime t x)) hab).trans (DFunLike.congr_fun he b))
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (u.D t x).toLinearMap) rfl).mp inj⟩

/-- Trivialize the moving tangent space in a chart at time s. -/
theorem derivative_coordinates (s : ℝ) (x : P) :
    ContinuousAt (fun t => (IntersectionFundamental.coord (u.atTime s x) (u.atTime t x)).comp (u.D t x)) s := by
  let F := fun t : ℝ => (u.atTime t : P → P)
  let B := inTangentCoordinates P.model P.model (fun _ : ℝ => x)
    (fun t => F t x) (fun t => u.D t x) s
  have sm : ContMDiff (𝓘(ℝ,ℝ).prod P.model) P.model ∞ (Function.uncurry F) := u.smooth
  have cx : ContMDiffAt 𝓘(ℝ,ℝ) P.model ∞ (fun _ : ℝ => x) s := contMDiffAt_const
  have cb : ContinuousAt B s := ((sm (s,x)).mfderiv F _ cx (by simp)).continuousAt
  have eq : (fun t => (IntersectionFundamental.coord (u.atTime s x) (u.atTime t x)).comp (u.D t x)) =
      fun t => (B t).comp (IntersectionFundamental.coord x x) := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    have hx : x ∈ (triv x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    have he := (triv x).symmL_continuousLinearMapAt (R:=ℝ) hx v
    exact congrArg (fun z => IntersectionFundamental.coord (u.atTime s x) (u.atTime t x) (u.D t x z)) he.symm
  rw [eq]
  exact cb.clm_comp continuousAt_const

theorem orientation (o : GEO12.Orientation P) (t : ℝ) (x : P) :
    sign (mat (u.D t x)).det * chartSign o (u.atTime t x) = chartSign o x := by
  let f := fun r => sign (mat (u.D r x)).det * chartSign o (u.atTime r x)
  have lc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    let a := u.atTime s x
    let g := fun r => (mat ((IntersectionFundamental.coord a (u.atTime r x)).comp (u.D r x))).det
    have cg : ContinuousAt g s := (mat_cont _).continuousAt.comp (u.derivative_coordinates s x)
    have nz : g s ≠ 0 := by
      unfold g
      rw [mat_comp,Matrix.det_mul]
      exact mul_ne_zero (coord_unit (FiberBundle.mem_baseSet_trivializationAt _ _ _))
        (mat_unit _ (u.bijective _ _))
    have eq (r) (hr : u.atTime r x ∈ (triv a).baseSet) :
        f r = sign (g r) * frameSign o a (u.atTime r x) := by
      unfold f g
      rw [chartSign_eq o hr,mat_comp,Matrix.det_mul,
        sign_mul (coord_unit hr) (mat_unit _ (u.bijective r x))]
      ring
    have ct : Continuous (fun r => u.atTime r x) := u.H.continuous.comp
      (continuous_id.prodMk continuous_const)
    filter_upwards [sign_stable cg nz,ct.continuousAt.eventually (frameSign_stable o a)]
      with r hg hr
    rw [eq r hr.1,eq s (FiberBundle.mem_baseSet_trivializationAt _ _ _),hg.2,hr.2]
  refine (lc.apply_eq_of_preconnectedSpace t 0).trans ?_
  have h0 : (u.atTime 0 : P → P) = id := funext u.start
  have d0 : u.D 0 x = ContinuousLinearMap.id ℝ _ := by
    unfold D
    rw [h0,mfderiv_id]
    rfl
  unfold f
  rw [d0,mat_id,h0]
  norm_num [sign]

theorem spatial {M : Space} (G : ℝ × P → M)
    (sm : ContMDiff (𝓘(ℝ,ℝ).prod P.model) M.model ∞ G) :
    Continuous fun p : ℝ × TangentBundle P.model P =>
      tangentMap P.model M.model (fun x => G (p.1,x)) p.2 := by
  let J := 𝓘(ℝ,ℝ)
  let z : ℝ → TangentBundle J ℝ := Bundle.zeroSection ℝ (TangentSpace J)
  have cz : Continuous z := Bundle.Trivialization.continuous_zeroSection ℝ
  let T := (equivTangentBundleProd J ℝ P.model P).symm
  have ct : Continuous T := (contMDiff_equivTangentBundleProd_symm
    (I := J) (I' := P.model) (M := ℝ) (M' := P) (n := 1)).continuous
  have c := (sm.continuous_tangentMap (by simp)).comp
    (ct.comp ((cz.comp (continuous_fst (Y := TangentBundle P.model P))).prodMk continuous_snd))
  convert c using 1
  funext p
  let i : P → ℝ × P := fun x => (p.1,x)
  have di : MDifferentiableAt P.model (J.prod P.model) i p.2.proj :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have e := tangentMap_comp_at (f := i) (g := G) p.2
    ((sm _).mdifferentiableAt (by simp)) di
  rw [show i = (fun x : P => (p.1,x)) from rfl,tangentMap_prod_right] at e
  exact e

theorem derivative_comp (a : Sheet S R b h) (t : ℝ) (x : P) :
    derivative (a.lift.comp (u.atTime t)) x =
      (derivative a.lift (u.atTime t x)).comp (u.D t x) :=
  mfderiv_comp x ((a.immersed.1 _).mdifferentiableAt (by simp))
    ((u.smooth_atTime t x).mdifferentiableAt (by simp))

theorem immersed (a : Sheet S R b h) (t : ℝ) :
    Immersion P R.M (baseMap (a.lift.comp (u.atTime t))) := by
  refine ⟨a.immersed.1.comp (u.smooth_atTime t),fun x => ?_⟩
  change Function.Injective (derivative (a.lift.comp (u.atTime t)) x)
  rw [u.derivative_comp]
  exact (a.immersed.2 _).comp (u.bijective t x).1

theorem framed (a : Sheet S R b h) (t : ℝ) :
    Framing (a.lift.comp (u.atTime t)) (fun i x => a.N i (u.atTime t x)) := by
  refine ⟨fun i => (a.framed.1 i).comp (u.smooth_atTime t),fun x => ?_⟩
  rw [u.derivative_comp]
  exact (a.framed.2 (u.atTime t x)).comp
    (Function.Bijective.prodMap (u.bijective t x) (Function.bijective_id (α := E P.dim)))

theorem transverse (a c : Sheet S R b h) (t : ℝ) (x y : P)
    (ht : (block h (derivative a.lift (u.atTime t x))
      (derivative c.lift (u.atTime t y))).det ≠ 0) :
    (block h (derivative (a.lift.comp (u.atTime t)) x)
      (derivative (c.lift.comp (u.atTime t)) y)).det ≠ 0 := by
  rw [u.derivative_comp,u.derivative_comp,change_det]
  exact mul_ne_zero ht (mul_ne_zero (mat_unit _ (u.bijective t x)) (mat_unit _ (u.bijective t y)))

theorem oriented (a : Sheet S R b h) (t : ℝ) (x : P) :
    chartSign S.u x * chartSign R.o (baseMap (a.lift.comp (u.atTime t)) x) *
      sign (block h (derivative (a.lift.comp (u.atTime t)) x)
        (columns (fun i => a.N i (u.atTime t x)))).det = 1 := by
  let y := u.atTime t x
  let B := columns (fun i => a.N i y)
  have he : (block h ((derivative a.lift y).comp (u.D t x)) B).det =
      (block h (derivative a.lift y) B).det * (mat (u.D t x)).det := by
    have he := change_det h (derivative a.lift y) B (u.D t x) (ContinuousLinearMap.id ℝ _)
    rw [mat_id,mul_one] at he
    exact he
  rw [u.derivative_comp,he,sign_mul (frame_det_general h a.framed y) (mat_unit _ (u.bijective t x))]
  have ho := u.orientation S.u t x
  change sign (mat (u.D t x)).det * chartSign S.u y = chartSign S.u x at ho
  have sq : sign (mat (u.D t x)).det ^ 2 = 1 := by unfold sign; split <;> norm_num
  change chartSign S.u x * chartSign R.o (baseMap a.lift y) *
    (sign (block h (derivative a.lift y) B).det * sign (mat (u.D t x)).det) = 1
  rw [← ho]
  calc
    _ = (sign (mat (u.D t x)).det ^ 2) * (chartSign S.u y * chartSign R.o
      (baseMap a.lift y) * sign (block h (derivative a.lift y) B).det) := by ring
    _ = 1 := by rw [sq,one_mul]; exact a.oriented y

open FramedCollarSpec

/-- Pull back the representative along the inverse rotation. The two
derivative conditions use the full smooth family on the real line. -/
def deformation (a : Sheet S R b h) : Deformation a where
  H := ⟨fun p => a.lift (u.H (-p.1.val,p.2)),by fun_prop⟩
  N := fun i p => a.N i (u.H (-p.1.val,p.2))
  start := by
    ext x
    change a.lift (u.H (-(0:Time).val,x)) = a.lift x
    simp [u.start]
  initial := by
    intro i x
    simp [u.start]
  inside := by
    rintro _ ⟨p,rfl⟩
    exact a.inside ⟨u.H (-p.1.val,p.2),rfl⟩
  immersed t := u.immersed a (-t.val)
  framed t := u.framed a (-t.val)
  columns i := (a.framed.1 i).continuous.comp (u.H.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd))
  spatial := by
    have sm := a.immersed.1.comp u.smooth
    have c := spatial (baseMap a.lift ∘ u.H) sm
    exact c.comp ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)
  oriented x := u.oriented a (-1) x
  transverse x y ne hit := u.transverse a a (-1) x y
    (a.transverse _ _ ((u.injective (-1)).ne ne) hit)
  simple := by
    intro x y z xy xz
    rcases a.simple (u.atTime (-1) x) (u.atTime (-1) y) (u.atTime (-1) z) xy xz
      with e | e | e
    · exact Or.inl (u.injective _ e)
    · exact Or.inr (Or.inl (u.injective _ e))
    · exact Or.inr (Or.inr (u.injective _ e))

theorem transport [ConnectedSpace R.M] {a e : Sheet S R b h} {g : Pi1 R.M b} {neg : Bool}
    (hp : Parallel a e g neg) :
    ∃ c : Sheet S R b h, c.lift = e.lift.comp (u.atTime (-1)) ∧
      (∀ i x, c.N i x = e.N i (u.atTime (-1) x)) ∧ Parallel a c g neg ∧
      Related c.toCore e.toCore :=
  FramedCollar.transport hp (u.deformation e)

end Rotation

abbrev Words (G : Type) (n q : ℕ) := Fin q → List (Letter G n)
abbrev Slot {G : Type} (w : Words G n q) := Σ i, Fin (w i).length

def Hits {J : Type} (p : J → Sheet S R b h) (i j : J) (x y : P) : Prop :=
  (i,x) ≠ (j,y) ∧ baseMap (p i).lift x = baseMap (p j).lift y

def NoTriple {J : Type} (p : J → Sheet S R b h) : Prop :=
  ∀ i j k x y z, baseMap (p i).lift x = baseMap (p j).lift y →
    baseMap (p i).lift x = baseMap (p k).lift z →
      (i,x) = (j,y) ∨ (i,x) = (k,z) ∨ (j,y) = (k,z)

def Transverse {J : Type} (p : J → Sheet S R b h) : Prop :=
  Pairwise fun i k => ∀ x y, baseMap (p i).lift x = baseMap (p k).lift y →
    (IntersectionSpec.block h (derivative (p i).lift x) (derivative (p k).lift y)).det ≠ 0

def Copies (a : Fin n → Sheet S R b h) (w : Words (Pi1 R.M b) n q)
    (p : Slot w → Sheet S R b h) : Prop :=
  ∀ s, let x := (w s.1).get s.2
       Parallel (a x.1) (p s) x.2.1 x.2.2

variable {w : Words (Pi1 R.M b) n q}
  {a : Fin n → Sheet S R b h} {p : Slot w → Sheet S R b h}

/-- Choose new parametrizations with two uniform caps free of multiple
fibres, preserving framed parallelism and all general-position conditions. -/
theorem prepare_cuts [ConnectedSpace R.M] (hp : Copies a w p) (nt : NoTriple p) (tr : Transverse p) :
    ∃ (u : Rotation P) (e : Slot w → Sheet S R b h) (c : ℝ),
      0 < c ∧ c < 1 ∧ Copies a w e ∧ NoTriple e ∧ Transverse e ∧
      (∀ s, (e s).lift = (p s).lift.comp (u.atTime (-1))) ∧
      (∀ s i x, (e s).N i x = (p s).N i (u.atTime (-1) x)) ∧
      ∀ s t x y, Hits e s t x y → |S.radial x 0| < c := by
  obtain ⟨H,c,lo,hi,sm,start,inv,small⟩ := move_poles p tr
  let u : Rotation P := ⟨H,sm,start,inv⟩
  choose e he hn par rel using fun s => u.transport (hp s)
  let r := u.atTime (-1)
  have inj : Function.Injective (Prod.map (id : Slot w → Slot w) r) :=
    Function.Injective.prodMap Function.injective_id (u.injective _)
  have base (s) (x) : baseMap (e s).lift x = baseMap (p s).lift (r x) := by
    rw [he]; rfl
  refine ⟨u,e,c,lo,hi,par,?_,?_,he,hn,?_⟩
  · intro i j k x y z eq eq'
    rw [base,base] at eq eq'
    exact (nt i j k _ _ _ eq eq').imp (fun h => inj h)
      (Or.imp (fun h => inj h) (fun h => inj h))
  · intro i j ne x y hit
    rw [base,base] at hit
    rw [he,he]
    exact u.transverse _ _ _ _ _ (tr ne _ _ hit)
  · rintro s t x y ⟨ne,hit⟩
    rw [base,base] at hit
    have hsmall := small s t (r x) (r y) (inj.ne ne) hit
    have hx : H (1,r x) = x := by simpa [r,u,Rotation.atTime] using inv (-1) x
    rwa [hx] at hsmall

def zone (S : FramedSumSpec.Sphere P) (l r : ℝ) :=
  {x : P | l ≤ S.radial x 0 ∧ S.radial x 0 ≤ r}

/-- Parametrization data, independent of all ambient sheets and of the
construction in the gaps. Every change of latitude is globally smooth. -/
structure Belts (S : FramedSumSpec.Sphere P) (c : ℝ) (m : ℕ) where
  r : Fin m → C(P,P)
  l : Fin m → ℝ
  u : Fin m → ℝ
  L : Fin m → ℝ
  U : Fin m → ℝ
  cut : ∀ j, -1 ≤ l j ∧ l j < u j ∧ u j ≤ 1 ∧
    -1 ≤ L j ∧ L j < U j ∧ U j ≤ 1 ∧
    (l j = -1 ↔ j.val = 0) ∧ (L j = -1 ↔ j.val = 0) ∧
    (u j = 1 ↔ j.val + 1 = m) ∧ (U j = 1 ↔ j.val + 1 = m)
  gap : ∀ j k, j < k → U j < L k
  large : ∀ j, l j ≤ -c ∧ c ≤ u j
  bij : ∀ j, Function.Bijective (r j)
  smooth : ∀ j, GEO12.Smooth P P (r j)
  image : ∀ j, r j '' zone S (l j) (u j) = zone S (L j) (U j)

/-- The open equatorial region is sufficient for tracking every hit.
The closed belts can be chosen larger when attaching the necks. -/
def middle (S : FramedSumSpec.Sphere P) (c : ℝ) : Set P := {x | |S.radial x 0| < c}

theorem middle_open (S : FramedSumSpec.Sphere P) (c : ℝ) : IsOpen (middle S c) :=
  isOpen_lt ((continuous_apply _).comp S.smooth.continuous).abs continuous_const

namespace Belts
variable {c : ℝ} {m : ℕ} (B : Belts S c m)
def src (j : Fin m) : Set P := zone S (B.l j) (B.u j)
def dst (j : Fin m) : Set P := zone S (B.L j) (B.U j)

theorem contains (j) : middle S c ⊆ B.src j := by
  intro x hx
  exact ⟨(B.large j).1.trans (abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le.trans (B.large j).2⟩

theorem separated : Pairwise (fun j k => Disjoint (B.dst j) (B.dst k)) := by
  intro j k ne
  apply Set.disjoint_left.mpr
  intro x h1 h2
  rcases lt_or_gt_of_ne ne with e | e
  · exact (B.gap _ _ e).not_ge (h2.1.trans h1.2)
  · exact (B.gap _ _ e).not_ge (h1.1.trans h2.2)

end Belts

/-- Matching on the uncut pieces and exclusion of new crossings.
This condition does not impose transversality or a particular construction
in the necks. -/
structure Matches (w : Words (Pi1 R.M b) n q) (e : Slot w → Sheet S R b h)
    (out : Fin q → Sheet S R b h) (c : ℝ) where
  belt : ∀ i, Belts S c (w i).length
  agree : ∀ i j x, x ∈ (belt i).src j →
    (out i).lift ((belt i).r j x) = (e ⟨i,j⟩).lift x ∧
    ∀ l, (out i).N l ((belt i).r j x) = (e ⟨i,j⟩).N l x
  cover : ∀ i k x y, Hits out i k x y → ∃ j, x ∈ (belt i).dst j

namespace Matches
variable {e : Slot w → Sheet S R b h} {out : Fin q → Sheet S R b h} {c : ℝ}
  (B : Matches w e out c)

include B in
theorem bands (hp : Copies a w e)
    (small : ∀ s t x y, Hits e s t x y → |S.radial x 0| < c) : Bands a w out := by
  refine ⟨fun i j => e ⟨i,j⟩,fun i j => (B.belt i).r j,
    fun i => (B.belt i).l,fun i => (B.belt i).u,fun i => (B.belt i).L,
    fun i => (B.belt i).U,?_,fun i k x y ne eq => B.cover i k x y ⟨ne,eq⟩,?_⟩
  · intro i j
    obtain ⟨l,lt,u,L,LT,U,h1,h2,h3,h4⟩ := (B.belt i).cut j
    exact ⟨hp ⟨i,j⟩,l,lt,u,L,LT,U,h1,h2,h3,h4,(B.belt i).gap j,
      ((B.belt i).bij j).1.injOn,(B.belt i).image j,
      ((B.belt i).smooth j).contMDiffOn,B.agree i j⟩
  · intro i j k l x y ne hit
    exact (B.belt i).contains j (small ⟨i,j⟩ ⟨k,l⟩ x y ⟨ne,hit⟩)

include B in
theorem hit_middle (small : ∀ s t x y, Hits e s t x y → |S.radial x 0| < c)
    (i k : Fin q) (x y : P) (hit : Hits out i k x y) :
    ∃ j, x ∈ (B.belt i).r j '' middle S c := by
  obtain ⟨j,hx⟩ := B.cover i k x y hit
  obtain ⟨l,hy⟩ := B.cover k i y x ⟨Ne.symm hit.1,hit.2.symm⟩
  change x ∈ zone S _ _ at hx
  change y ∈ zone S _ _ at hy
  rw [← (B.belt i).image j] at hx
  rw [← (B.belt k).image l] at hy
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨z,hz,rfl⟩ := hy
  refine ⟨j,v,small ⟨i,j⟩ ⟨k,l⟩ v z ⟨?_,?_⟩,rfl⟩
  · intro eq
    exact hit.1 (congrArg (fun p : Slot w × P =>
      (p.1.1,(B.belt p.1.1).r p.1.2 p.2)) eq)
  · exact (congrArg down (B.agree i j v hv).1).symm.trans
      (hit.2.trans (congrArg down (B.agree k l z hz).1))

end Matches

/-- Transfer a geometric assembly on the rotated sheets to the original
slot coordinates, retaining open neighbourhoods of the multiple fibres. -/
theorem assemble {e : Slot w → Sheet S R b h} {out : Fin q → Sheet S R b h}
    {c : ℝ} (B : Matches w e out c) (u : Rotation P) (hp : Copies a w e)
    (he : ∀ s, (e s).lift = (p s).lift.comp (u.atTime (-1)))
    (hn : ∀ s i x, (e s).N i x = (p s).N i (u.atTime (-1) x))
    (small : ∀ s t x y, Hits e s t x y → |S.radial x 0| < c)
    (cores : ∀ i, SumCore (fun k => (a k).toCore) (w i) (out i).toCore) :
    ∃ out : Fin q → Sheet S R b h, Bands a w out ∧
      (∀ i, SumCore (fun k => (a k).toCore) (w i) (out i).toCore) ∧
      ∃ (U : (Σ i, Fin (w i).length) → Set P)
        (j : (Σ i, Fin (w i).length) → P → P),
      (∀ s, Set.InjOn (j s) (U s) ∧
        ∀ x ∈ U s, ContMDiffAt P.model P.model ∞ (j s) x ∧
          (∀ᶠ y in 𝓝 x, (out s.1).lift (j s y) = (p s).lift y) ∧
          ∀ l, (out s.1).N l (j s x) = (p s).N l x) ∧
      (∀ i, Pairwise fun r t : Fin (w i).length =>
        Disjoint (j ⟨i,r⟩ '' U ⟨i,r⟩) (j ⟨i,t⟩ '' U ⟨i,t⟩)) ∧
      (∀ s t x y, (s,x) ≠ (t,y) → baseMap (p s).lift x = baseMap (p t).lift y →
        x ∈ U s) ∧
      ∀ i k x y, (i,x) ≠ (k,y) → baseMap (out i).lift x = baseMap (out k).lift y →
        ∃ r, x ∈ j ⟨i,r⟩ '' U ⟨i,r⟩ := by
  let U := (u.atTime 1) ⁻¹' middle S c
  let j := fun s : Slot w => (B.belt s.1).r s.2 ∘ (u.atTime 1)
  have hu : IsOpen U := (middle_open S c).preimage (u.atTime 1).continuous
  have inv (x : P) : u.atTime (-1) (u.atTime 1 x) = x := u.inverse 1 x
  have inv' (x : P) : u.atTime 1 (u.atTime (-1) x) = x := by
    simpa [Rotation.atTime] using u.inverse (-1) x
  have lift (s : Slot w) (x : P) : (e s).lift (u.atTime 1 x) = (p s).lift x := by
    rw [he,ContinuousMap.comp_apply,inv]
  have sub (i) (r : Fin (w i).length) : j ⟨i,r⟩ '' U ⊆ (B.belt i).dst r := by
    change _ ⊆ zone S _ _
    rw [← (B.belt i).image r]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(B.belt i).contains r (show u.atTime 1 x ∈ middle S c from hx),rfl⟩
  refine ⟨out,B.bands hp small,cores,fun _ => U,j,?_,?_,?_,?_⟩
  · rintro ⟨i,r⟩
    refine ⟨(((B.belt i).bij r).1.comp (u.injective 1)).injOn,?_⟩
    intro x hx
    refine ⟨(((B.belt i).smooth r).comp (u.smooth_atTime 1)) x,?_,?_⟩
    · filter_upwards [hu.mem_nhds hx] with y hy
      exact (B.agree i r _ ((B.belt i).contains r (show u.atTime 1 y ∈ middle S c from hy))).1.trans (lift ⟨i,r⟩ y)
    · intro l
      exact (B.agree i r _ ((B.belt i).contains r (show u.atTime 1 x ∈ middle S c from hx))).2 l |>.trans
        ((hn ⟨i,r⟩ l _).trans (congrArg ((p ⟨i,r⟩).N l) (inv x)))
  · intro i r t ne
    exact ((B.belt i).separated ne).mono (sub i r) (sub i t)
  · intro s t x y ne eq
    have inj : Function.Injective (Prod.map (id : Slot w → Slot w) (u.atTime 1)) :=
      Function.Injective.prodMap Function.injective_id (u.injective 1)
    refine small s t (u.atTime 1 x) (u.atTime 1 y) ⟨inj.ne ne,?_⟩
    exact (congrArg down (lift s x)).trans (eq.trans (congrArg down (lift t y)).symm)
  · intro i k x y ne eq
    obtain ⟨r,z,hz,rfl⟩ := B.hit_middle small i k x y ⟨ne,eq⟩
    refine ⟨r,u.atTime (-1) z,?_,?_⟩
    · exact Set.mem_preimage.mpr ((inv' z).symm ▸ hz)
    · exact congrArg ((B.belt i).r r) (inv' z)

end Preparation

open Set Filter
open FramedBinary (latitude_bounds)
open FramedNull (change_det)
variable {P : Space} {S : FramedSumSpec.Sphere P}

/-- A smooth change of parameters carrying latitudes to latitudes.
We only need the forward map and its effect on the order of latitudes. -/
structure Axis (S : FramedSumSpec.Sphere P) where
  e : P ≃ P
  f : ℝ → ℝ
  smooth : ContMDiff P.model P.model ∞ e
  mono : StrictMonoOn f (Icc (-1) 1)
  south : f (-1) = -1
  north : f 1 = 1
  level : ∀ x, S.radial (e x) 0 = f (S.radial x 0)

namespace Axis

def ofLatitude {L : P ≃ P} {f : ℝ → ℝ} (hL : FramedBinarySpec.Latitude S L f) : Axis S :=
  ⟨L, f, hL.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩

def refl (S : FramedSumSpec.Sphere P) : Axis S :=
  ⟨Equiv.refl _, id, contMDiff_id, fun _ _ _ _ h => h, rfl, rfl, fun _ => rfl⟩

variable (D : Axis S)

theorem bounds {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : D.f s ∈ Icc (-1 : ℝ) 1 := by
  have h₁ := D.mono.monotoneOn (left_mem_Icc.mpr (by norm_num)) hs hs.1
  have h₂ := D.mono.monotoneOn hs (right_mem_Icc.mpr (by norm_num)) hs.2
  rw [D.south] at h₁
  rw [D.north] at h₂
  exact ⟨h₁,h₂⟩

theorem south_iff {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : D.f s = -1 ↔ s = -1 := by
  exact ⟨fun h => D.mono.injOn hs (left_mem_Icc.mpr (by norm_num)) (h.trans D.south.symm),
    fun h => h.symm ▸ D.south⟩

theorem north_iff {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : D.f s = 1 ↔ s = 1 := by
  exact ⟨fun h => D.mono.injOn hs (right_mem_Icc.mpr (by norm_num)) (h.trans D.north.symm),
    fun h => h.symm ▸ D.north⟩

def comp (E : Axis S) : Axis S where
  e := E.e.trans D.e
  f := D.f ∘ E.f
  smooth := D.smooth.comp E.smooth
  mono := fun _ ha _ hb lt => D.mono (E.bounds ha) (E.bounds hb) (E.mono ha hb lt)
  south := by rw [Function.comp_apply,E.south,D.south]
  north := by rw [Function.comp_apply,E.north,D.north]
  level x := (D.level (E.e x)).trans (congrArg D.f (E.level x))

theorem image {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    D.e '' zone S s t = zone S (D.f s) (D.f t) := by
  ext y
  obtain ⟨x,rfl⟩ := D.e.surjective y
  have hx : S.radial x 0 ∈ Icc (-1 : ℝ) 1 := latitude_bounds S x
  rw [D.e.injective.mem_set_image]
  simp only [zone,mem_ofPred_eq,D.level,D.mono.le_iff_le hs hx,D.mono.le_iff_le hx ht]

end Axis

/-- Fixed cuts in each original copy. The first and last copy keep
their outer pole. The gap condition uses only the two inner cut levels. -/
structure Layout (S : FramedSumSpec.Sphere P) (c : ℝ) (m : ℕ) where
  pos : 0 < c
  lt : c < 1
  axis : Fin m → Axis S
  gap : ∀ j k, j < k → (axis j).f c < (axis k).f (-c)

namespace Layout
variable {c : ℝ} {d : ℕ} (D : Layout S c d)

def lower (c : ℝ) (j : Fin d) : ℝ := if j.val = 0 then -1 else -c
def upper (c : ℝ) (j : Fin d) : ℝ := if j.val + 1 = d then 1 else c

def belts : Belts S c d where
  r j := ⟨(D.axis j).e,(D.axis j).smooth.continuous⟩
  l := lower c
  u := upper c
  L j := (D.axis j).f (lower c j)
  U j := (D.axis j).f (upper c j)
  cut := by
    intro j
    have pos := D.pos
    have lt := D.lt
    have hl : lower c j ∈ Icc (-1 : ℝ) 1 := by
      unfold lower; split <;> constructor <;> linarith
    have hu : upper c j ∈ Icc (-1 : ℝ) 1 := by
      unfold upper; split <;> constructor <;> linarith
    have hlt : lower c j < upper c j := by
      unfold lower upper; split <;> split <;> linarith
    have first : lower c j = -1 ↔ j.val = 0 := by unfold lower; split <;> grind
    have last : upper c j = 1 ↔ j.val + 1 = d := by unfold upper; split <;> grind
    exact ⟨hl.1,hlt,hu.2,((D.axis j).bounds hl).1,(D.axis j).mono hl hu hlt,
      ((D.axis j).bounds hu).2,first,((D.axis j).south_iff hl).trans first,
      last,((D.axis j).north_iff hu).trans last⟩
  gap := by
    intro j k hjk
    have ne : j.val + 1 ≠ d := by omega
    have nk : k.val ≠ 0 := by omega
    simp only [upper,lower,ite_eq_right ne,ite_eq_right nk]
    exact D.gap j k hjk
  large := by
    intro j
    have lt := D.lt
    constructor
    · unfold lower; split <;> linarith
    · unfold upper; split <;> linarith
  bij j := (D.axis j).e.bijective
  smooth j := (D.axis j).smooth
  image := by
    intro j
    have pos := D.pos
    have lt := D.lt
    exact (D.axis j).image (s:=lower c j) (t:=upper c j)
      (by unfold lower; split <;> constructor <;> linarith)
      (by unfold upper; split <;> constructor <;> linarith)

def kept : Set P := {x | ∃ j, x ∈ (D.axis j).e '' middle S c}

/-- Leave space for the next joining disk even when the previous
changes of latitude have pushed some copies close to a pole. -/
theorem margin_exists :
    ∃ t : ℝ, c < t ∧ t < 1 ∧ ∀ j, -t < (D.axis j).f (-c) ∧ (D.axis j).f c < t := by
  let f := fun j => max (-(D.axis j).f (-c)) ((D.axis j).f c)
  have pos := D.pos
  have lt := D.lt
  have hf (j) (_ : j ∈ (univ : Set (Fin d))) : f j < 1 := by
    have hl := (D.axis j).mono (a := -1) (b := -c) (by constructor <;> norm_num)
      (by constructor <;> linarith) (by linarith)
    have hu := (D.axis j).mono (a := c) (b := 1) (by constructor <;> linarith)
      (by constructor <;> norm_num) lt
    rw [(D.axis j).south] at hl
    rw [(D.axis j).north] at hu
    exact max_lt (by linarith) hu
  obtain ⟨r,_,hr,hr'⟩ := margin f _ finite_univ hf
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt lt hr)
  refine ⟨t,(lt_of_le_of_lt (le_max_left _ _) ht),ht',fun j => ?_⟩
  have hj := (hr' j (mem_univ j)).trans (lt_of_le_of_lt (le_max_right _ _) ht)
  exact ⟨neg_lt.mp (max_lt_iff.mp hj).1,(max_lt_iff.mp hj).2⟩

theorem kept_small {t : ℝ} (ht : ∀ j, -t < (D.axis j).f (-c) ∧ (D.axis j).f c < t)
    {x : P} (hx : x ∈ D.kept) : |S.radial x 0| < t := by
  obtain ⟨j,y,hy,rfl⟩ := hx
  have lo := D.pos
  have hi := D.lt
  have b : S.radial y 0 ∈ Icc (-1 : ℝ) 1 := latitude_bounds S y
  rw [(D.axis j).level,abs_lt]
  exact ⟨(ht j).1.trans ((D.axis j).mono (by constructor <;> linarith) b (abs_lt.mp hy).1),
    ((D.axis j).mono b (by constructor <;> linarith) (abs_lt.mp hy).2).trans (ht j).2⟩

end Layout

variable {c : ℝ}

namespace Layout
variable {d : ℕ} (D : Layout S c d) (L T : Axis S) {t : ℝ}

/-- Compose all the old latitude maps with the right inclusion.
Only the first copy of the old row loses its southern cap. -/
def prepend (ct : c < t) (ht : t < 1)
    (inside : ∀ j, -t < (D.axis j).f (-c) ∧ (D.axis j).f c < t)
    (sep : L.f t < T.f (-t)) : Layout S c (d+1) where
  pos := D.pos
  lt := D.lt
  axis := Fin.cons L (fun j => T.comp (D.axis j))
  gap := by
    intro j k jk
    have pos := D.pos
    cases k using Fin.cases with
    | zero => exact False.elim (Nat.not_lt_zero j.val jk)
    | succ k =>
      cases j using Fin.cases with
      | zero =>
        have h₁ := L.mono (a:=c) (b:=t) (by constructor <;> linarith)
          (by constructor <;> linarith) ct
        have h₂ := T.mono (a:= -t) (by constructor <;> linarith)
          ((D.axis k).bounds (by constructor <;> linarith)) (inside k).1
        exact h₁.trans (sep.trans h₂)
      | succ j =>
        exact T.mono ((D.axis j).bounds (by constructor <;> linarith))
          ((D.axis k).bounds (by constructor <;> linarith))
          (D.gap j k (Fin.succ_lt_succ_iff.mp jk))

variable (ct : c < t) (ht : t < 1)
  (inside : ∀ j, -t < (D.axis j).f (-c) ∧ (D.axis j).f c < t)
  (sep : L.f t < T.f (-t))

theorem kept_prepend :
    (D.prepend L T ct ht inside sep).kept = L.e '' middle S c ∪ T.e '' D.kept := by
  ext x
  constructor
  · rintro ⟨j,y,hy,rfl⟩
    cases j using Fin.cases with
    | zero => exact .inl ⟨_,hy,rfl⟩
    | succ j => exact .inr ⟨_,⟨j,y,hy,rfl⟩,rfl⟩
  · rintro (⟨y,hy,rfl⟩ | ⟨_,⟨j,y,hy,rfl⟩,rfl⟩)
    · exact ⟨0,y,hy,rfl⟩
    · exact ⟨j.succ,y,hy,rfl⟩

end Layout

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {h : P.dim + P.dim = R.M.dim}
  {n q k : ℕ}

variable {I : Type}
variable {w : Words (Pi1 R.M b) n q}
  {a : Fin n → Sheet S R b h} {p : Slot w → Sheet S R b h}

/-- A sheet together with the part of its source in which it can meet
another branch, including branches of the same sheet. -/
structure Marked (S : FramedSumSpec.Sphere P) (R : NormalMapSpec.Representative m A)
    (b : R.M) (h : P.dim + P.dim = R.M.dim) where
  sheet : Sheet S R b h
  region : Set P

variable {J : Type}

def sheets (p : I → Marked S R b h) := fun i => (p i).sheet

structure Good (p : I → Marked S R b h) : Prop where
  simple : NoTriple (sheets p)
  trans : Transverse (sheets p)
  cover : ∀ i j x y, Hits (sheets p) i j x y → x ∈ (p i).region

namespace Good
variable {p : I → Marked S R b h} {q : J → Marked S R b h}

/-- Restrict or relabel a configuration, without duplicating branches. -/
theorem reindex (hp : Good p) (f : J → I) (hf : Function.Injective f)
    (eq : ∀ j, p (f j) = q j) : Good q := by
  rw [show q = p ∘ f from (funext eq).symm]
  have inj := hf.prodMap (Function.injective_id (α := P))
  constructor
  · intro i j k x y z xy xz
    exact (hp.simple (f i) (f j) (f k) x y z xy xz).imp
      (fun e => inj e) (Or.imp (fun e => inj e) (fun e => inj e))
  · exact fun _ _ ne => hp.trans (hf.ne ne)
  · exact fun i j x y hit => hp.cover (f i) (f j) x y ⟨inj.ne hit.1,hit.2⟩

/-- A hit on a new sheet can be traced back through one smooth
parametrization of a piece of an old sheet. -/
def Traces (p : I → Marked S R b h) (q : J → Marked S R b h)
    (π : I → J) (r : I → P → P) : Prop :=
  ∀ i j x y, Hits (sheets q) i j x y →
    ∃ s u, π s = i ∧ r s u = x ∧ ContMDiffAt P.model P.model ∞ (r s) u ∧
      (∀ᶠ v in 𝓝 u, (sheets p s).lift v = (sheets q i).lift (r s v)) ∧
      (u ∈ (p s).region → x ∈ (q i).region)

theorem det (hp : Good p) {i j : I} {x y : P} (hit : Hits (sheets p) i j x y) :
    (block h (derivative (sheets p i).lift x) (derivative (sheets p j).lift y)).det ≠ 0 := by
  by_cases e : i = j
  · subst j
    exact (sheets p i).transverse x y (fun e => hit.1 (Prod.ext rfl e)) hit.2
  exact hp.trans e x y hit.2

/-- General position passes to the next stage. Two distinct new
branches cannot have the same old indexed preimage. -/
theorem transfer (hp : Good p) (π : I → J) (r : I → P → P) (ht : Traces p q π r) :
    Good q := by
  let F := fun z : I × P => (π z.1,r z.1 z.2)
  have old (i j x y) (hit : Hits (sheets q) i j x y) :
      ∃ s u, F (s,u) = (i,x) ∧
        baseMap (sheets p s).lift u = baseMap (sheets q i).lift x ∧
        (u ∈ (p s).region → x ∈ (q i).region) ∧
        ∃ D : E P.dim →L[ℝ] E P.dim, derivative (sheets p s).lift u =
          (derivative (sheets q i).lift x).comp D := by
    obtain ⟨s,u,ei,rfl,sm,eq,reg⟩ := ht i j x y hit
    exact ⟨s,u,Prod.ext ei rfl,congrArg down eq.self_of_nhds,reg,
      FramedBinary.transfer_branch (p := sheets p s) (sheets q i).immersed sm eq⟩
  have back {i j x y s u t v} (hit : Hits (sheets q) i j x y)
      (hi : F (s,u) = (i,x)) (ei : baseMap (sheets p s).lift u = baseMap (sheets q i).lift x)
      (hj : F (t,v) = (j,y)) (ej : baseMap (sheets p t).lift v = baseMap (sheets q j).lift y) :
      Hits (sheets p) s t u v :=
    ⟨fun e => hit.1 (hi.symm.trans ((congrArg F e).trans hj)),ei.trans (hit.2.trans ej.symm)⟩
  constructor
  · intro i j k x y z xy xz
    by_cases ij : (i,x) = (j,y)
    · exact .inl ij
    by_cases ik : (i,x) = (k,z)
    · exact .inr (.inl ik)
    obtain ⟨s,u,hs,es,_⟩ := old i j x y ⟨ij,xy⟩
    obtain ⟨t,v,ht,et,_⟩ := old j i y x ⟨Ne.symm ij,xy.symm⟩
    obtain ⟨l,w,hl,el,_⟩ := old k i z x ⟨Ne.symm ik,xz.symm⟩
    have orig := hp.simple s t l u v w (es.trans (xy.trans et.symm)) (es.trans (xz.trans el.symm))
    rw [← hs,← ht,← hl]
    exact orig.imp (congrArg F) (Or.imp (congrArg F) (congrArg F))
  · intro i j ne x y xy
    have dist : (i,x) ≠ (j,y) := fun e => ne (congrArg Prod.fst e)
    obtain ⟨s,u,hs,es,_,D,dD⟩ := old i j x y ⟨dist,xy⟩
    obtain ⟨t,v,ht,et,_,T,dT⟩ := old j i y x ⟨Ne.symm dist,xy.symm⟩
    have nz := hp.det (back ⟨dist,xy⟩ hs es ht et)
    rw [dD,dT,change_det] at nz
    exact left_ne_zero_of_mul nz
  · intro i j x y hit
    obtain ⟨s,u,hs,es,reg,_⟩ := old i j x y hit
    obtain ⟨t,v,ht,et,_⟩ := old j i y x ⟨Ne.symm hit.1,hit.2.symm⟩
    exact reg (hp.cover s t u v (back hit hs es ht et))
end Good

def front {Y : Type} (z : Y) (o : I → Y) : Option I → Y
  | none => z
  | some i => o i

/-- Contract the first two indices of the family. -/
def merge : Option (Option I) → Option I
  | none => none
  | some i => i

def inclusion (L T : Axis S) : Option (Option I) → P → P
  | none => L.e
  | some none => T.e
  | some (some _) => id

def combined (z : Sheet S R b h) (l r : Marked S R b h) (L T : Axis S) :
    Marked S R b h :=
  ⟨z, L.e '' l.region ∪ T.e '' r.region⟩

/-- The strict coverage and open middle supplied by the tube construction
let us use the chain rule on every retained branch. -/
theorem traces_merge {z : Sheet S R b h} {l r : Marked S R b h} {o : I → Marked S R b h}
    {L T : Axis S} {t : ℝ}
    (left : ∀ x, S.radial x 0 ≤ t → z.lift (L.e x) = l.sheet.lift x)
    (right : ∀ x, -t ≤ S.radial x 0 → z.lift (T.e x) = r.sheet.lift x)
    (cover : ∀ x, ((∃ y, x ≠ y ∧ baseMap z.lift x = baseMap z.lift y) ∨
        (∃ i y, baseMap z.lift x = baseMap (sheets o i).lift y)) →
      x ∈ L.e '' middle S t ∪ T.e '' middle S t) :
    Good.Traces (front l (front r o)) (front (combined z l r L T) o) merge (inclusion L T) := by
  rintro (_|i) j x y hit
  · have hx : x ∈ L.e '' middle S t ∪ T.e '' middle S t := by
      apply cover
      cases j with
      | none => exact .inl ⟨y,fun e => hit.1 (Prod.ext rfl e),hit.2⟩
      | some j => exact .inr ⟨j,y,hit.2⟩
    rcases hx with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · refine ⟨none,u,rfl,rfl,L.smooth u,?_,fun h => .inl ⟨u,h,rfl⟩⟩
      filter_upwards [(middle_open S t).mem_nhds hu] with v hv
      exact (left v (abs_lt.mp hv).2.le).symm
    · refine ⟨some none,u,rfl,rfl,T.smooth u,?_,fun h => .inr ⟨u,h,rfl⟩⟩
      filter_upwards [(middle_open S t).mem_nhds hu] with v hv
      exact (right v (abs_lt.mp hv).1.le).symm
  · exact ⟨some (some i),x,rfl,rfl,contMDiffAt_id,Eventually.of_forall (fun _ => rfl),id⟩

/-- Join in the presence of all the other sheets, preserving the marked
regions on those sheets as well as on the two joining pieces. -/
theorem binary [Finite I] [ConnectedSpace R.M] {l r : Marked S R b h} {o : I → Marked S R b h} {t : ℝ}
    (good : Good (front l (front r o))) (lo : 0 < t) (hi : t < 1)
    (left : l.region ⊆ middle S t) (right : r.region ⊆ middle S t) :
    ∃ (z : Sheet S R b h) (L T : Axis S), Join l.sheet.toCore r.sheet.toCore z.toCore ∧
      L.f t < T.f (-t) ∧
      (∀ x, S.radial x 0 ≤ t → z.lift (L.e x) = l.sheet.lift x ∧
        ∀ j, z.N j (L.e x) = l.sheet.N j x) ∧
      (∀ x, -t ≤ S.radial x 0 → z.lift (T.e x) = r.sheet.lift x ∧
        ∀ j, z.N j (T.e x) = r.sheet.N j x) ∧
      Good (front (combined z l r L T) o) := by
  have eq : FramedBinarySpec.family l.sheet r.sheet (sheets o) =
      sheets (front l (front r o)) := by
    funext i
    rcases i with _ | (_ | i) <;> rfl
  have H := FramedBinary.joinTwo R b P S h l.sheet r.sheet (sheets o)
  dsimp only at H
  rw [eq] at H
  have clear : ∀ i k x y, i = none ∨ i = some none → (i,x) ≠ (k,y) →
      baseMap (sheets (front l (front r o)) i).lift x =
        baseMap (sheets (front l (front r o)) k).lift y → |S.radial x 0| < t := by
    intro i k x y first ne hit
    have mem := good.cover i k x y ⟨ne,hit⟩
    rcases first with rfl|rfl
    · exact left mem
    · exact right mem
  obtain ⟨z,u,v,L,T,f,g,hj,tu,hu,hv,vt,latL,latT,sep,hl,hr,hc⟩ :=
    H good.simple good.trans t lo hi clear
  let B := Axis.ofLatitude latL
  let C := Axis.ofLatitude latT
  have lt : B.f t < C.f (-t) := by
    have h₁ := B.mono (a := t) (b := u) (by constructor <;> linarith)
      (by constructor <;> linarith) tu
    have h₂ := C.mono (a := v) (b := -t) (by constructor <;> linarith)
      (by constructor <;> linarith) vt
    exact h₁.trans (sep.trans h₂)
  have a := fun x (hx : S.radial x 0 ≤ t) => hl x (hx.trans tu.le)
  have b' := fun x (hx : -t ≤ S.radial x 0) => hr x (vt.le.trans hx)
  refine ⟨z,B,C,hj,lt,a,b',good.transfer merge (inclusion B C) ?_⟩
  exact traces_merge (t:=t) (fun x hx => (a x hx).1) (fun x hx => (b' x hx).1) hc
def mark (c : ℝ) (s : Sheet S R b h) : Marked S R b h := ⟨s,middle S c⟩

/-- An assembled row, keeping the original list indexing on the pieces. -/
structure Row (a : Fin n → Sheet S R b h) (c : ℝ)
    (v : List (Letter (Pi1 R.M b) n)) (e : Fin v.length → Sheet S R b h) where
  out : Sheet S R b h
  layout : Layout S c v.length
  core : SumCore (fun i => (a i).toCore) v out.toCore
  agree : ∀ (j : Fin v.length) x, (j.val = 0 ∨ -c ≤ S.radial x 0) →
    (j.val+1 = v.length ∨ S.radial x 0 ≤ c) →
    out.lift ((layout.axis j).e x) = (e j).lift x ∧
      ∀ i, out.N i ((layout.axis j).e x) = (e j).N i x

namespace Row
variable {v : List (Letter (Pi1 R.M b) n)} {e : Fin v.length → Sheet S R b h}

def marked (D : Row a c v e) : Marked S R b h := ⟨D.out,D.layout.kept⟩

theorem on_belt (D : Row a c v e) (j) (x : P) (hx : x ∈ D.layout.belts.src j) :
    D.out.lift (D.layout.belts.r j x) = (e j).lift x ∧
      ∀ i, D.out.N i (D.layout.belts.r j x) = (e j).N i x := by
  change Layout.lower c j ≤ S.radial x 0 ∧ S.radial x 0 ≤ Layout.upper c j at hx
  apply D.agree
  · exact or_iff_not_imp_left.mpr fun ne => by simpa only [Layout.lower,ite_eq_right ne] using hx.1
  · exact or_iff_not_imp_left.mpr fun ne => by simpa only [Layout.upper,ite_eq_right ne] using hx.2

end Row

/-- One induction step for a nonempty suffix. All previously assembled
rows and all still unused copies stay in the obstacle family. -/
theorem extendRow [Finite I] [ConnectedSpace R.M] {x : Letter (Pi1 R.M b) n} {v : List (Letter (Pi1 R.M b) n)}
    (len : 0 < v.length) (e : Fin (v.length+1) → Sheet S R b h)
    (o : I → Marked S R b h) (D : Row a c v (fun j => e j.succ))
    (copy : Copy (a x.1).toCore (e 0).toCore x.2.1 x.2.2)
    (good : Good (front (mark c (e 0)) (front D.marked o))) :
    ∃ F : Row a c (x :: v) e, Good (front F.marked o) := by
  obtain ⟨t,ct,ht,inside⟩ := D.layout.margin_exists
  have lo := D.layout.pos
  have sub : (mark c (e 0)).region ⊆ middle S t := fun _ h => lt_trans h ct
  obtain ⟨z,L,T,hj,sep,left,right,ok⟩ :=
    binary good (lo.trans ct) ht sub (fun _ h => D.layout.kept_small inside h)
  let B := D.layout.prepend L T ct ht inside sep
  have agree (j : Fin (v.length+1)) (y : P) (hy : j.val = 0 ∨ -c ≤ S.radial y 0)
      (hy' : j.val+1 = v.length+1 ∨ S.radial y 0 ≤ c) :
      z.lift ((B.axis j).e y) = (e j).lift y ∧ ∀ i, z.N i ((B.axis j).e y) = (e j).N i y := by
    cases j using Fin.cases with
    | zero =>
      have le : S.radial y 0 ≤ c := hy'.resolve_left (fun e => len.ne (Nat.succ.inj e))
      exact left y (le.trans ct.le)
    | succ j =>
      have le := hy.resolve_left (by simp)
      have mem : S.radial y 0 ∈ Icc (-1 : ℝ) 1 := latitude_bounds S y
      have hh : -t ≤ S.radial ((D.layout.axis j).e y) 0 := by
        rw [(D.layout.axis j).level]
        exact (inside j).1.le.trans ((D.layout.axis j).mono.monotoneOn
          (by constructor <;> linarith) mem le)
      have old := D.agree j y (.inr le) (hy'.imp_left (fun eq => Nat.succ.inj eq))
      have new := right _ hh
      exact ⟨new.1.trans old.1,fun i => (new.2 i).trans (old.2 i)⟩
  let F : Row a c (x :: v) e := ⟨z,B,.cons x v _ _ _ copy D.core hj,agree⟩
  have hm : F.marked = combined z (mark c (e 0)) D.marked L T :=
    congrArg (Marked.mk z) (D.layout.kept_prepend L T ct ht inside sep)
  exact ⟨F,by rw [hm]; exact ok⟩

theorem emptyRow [Finite I] [ConnectedSpace R.M] (a : Fin n → Sheet S R b h) (lo : 0 < c) (hi : c < 1)
    (e : Fin 0 → Sheet S R b h) (o : I → Marked S R b h) (good : Good o) :
    ∃ D : Row a c [] e, Good (front D.marked o) := by
  obtain ⟨d,core,inj,free⟩ :=
    FramedNull.disjoint_null_family (fun i => (a i).toCore) h 1 (sheets o)
  let B : Layout S c 0 := ⟨lo,hi,Fin.elim0,fun j => j.elim0⟩
  let D : Row a c [] e := ⟨d 0,B,core 0,fun j => Fin.elim0 j⟩
  refine ⟨D,good.transfer some (fun _ => id) ?_⟩
  rintro (_|i) j x y hit
  · cases j with
    | none =>
      have eq := inj (a₁:=(0,x)) (a₂:=(0,y)) hit.2
      exact (hit.1 (Prod.ext rfl (congrArg (fun z : Fin 1 × P => z.2) eq))).elim
    | some j => exact (free 0 j x y hit.2).elim
  · exact ⟨i,x,rfl,rfl,contMDiffAt_id,Eventually.of_forall (fun _ => rfl),id⟩

theorem oneRow {x : Letter (Pi1 R.M b) n} (lo : 0 < c) (hi : c < 1)
    (e : Fin 1 → Sheet S R b h) (o : I → Marked S R b h)
    (copy : Copy (a x.1).toCore (e 0).toCore x.2.1 x.2.2)
    (good : Good (Sum.elim (fun j => mark c (e j)) o)) :
    ∃ D : Row a c [x] e, Good (front D.marked o) := by
  let B : Layout S c 1 :=
    ⟨lo,hi,fun _ => Axis.refl S,fun j k lt => False.elim (by omega)⟩
  have keep : B.kept = middle S c := by
    ext y
    constructor
    · rintro ⟨j,z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨0,y,hy,rfl⟩
  let D : Row a c [x] e := ⟨e 0,B,singleton_core _ _ x copy,by
    intro j y _ _
    have eq : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
    subst j
    exact ⟨rfl,fun _ => rfl⟩⟩
  let f : Option I → Fin 1 ⊕ I := front (.inl 0) Sum.inr
  have inj : Function.Injective f := by
    rintro (_|i) (_|j) <;> simp [f,front]
  refine ⟨D,good.reindex f inj ?_⟩
  rintro (_|i)
  · exact congrArg (Marked.mk (e 0)) keep.symm
  · rfl

/-- Move the head of a tuple into the obstacle family. -/
def moveHead {d : ℕ} : Fin d ⊕ Option I → Fin (d+1) ⊕ I
  | .inl j => .inl j.succ
  | .inr none => .inl 0
  | .inr (some i) => .inr i

theorem moveHead_injective {d : ℕ} :
    Function.Injective (moveHead (I:=I) (d:=d)) := by
  rintro (i|(_|i)) (j|(_|j)) <;> simp [moveHead]
  exact (Fin.succ_ne_zero _).symm

def swapFirst : Option (Option I) → Option (Option I)
  | none => some none
  | some none => none
  | some (some i) => some (some i)

theorem Good.swap {l r : Marked S R b h} {o : I → Marked S R b h}
    (ok : Good (front l (front r o))) : Good (front r (front l o)) := by
  have inv : Function.LeftInverse (swapFirst (I:=I)) swapFirst := by
    rintro (_|(_|i)) <;> rfl
  exact ok.reindex swapFirst inv.injective (by rintro (_|(_|i)) <;> rfl)

/-- Construct one row by right-associated joining, using the same
bracketing for the extending cores and for the geometric bands. -/
theorem buildRow [Finite I] [ConnectedSpace R.M] (a : Fin n → Sheet S R b h) (lo : 0 < c) (hi : c < 1)
    (v : List (Letter (Pi1 R.M b) n)) (e : Fin v.length → Sheet S R b h)
    (o : I → Marked S R b h)
    (copies : ∀ j, let x := v.get j
                   Copy (a x.1).toCore (e j).toCore x.2.1 x.2.2)
    (good : Good (Sum.elim (fun j => mark c (e j)) o)) :
    ∃ D : Row a c v e, Good (front D.marked o) := by
  induction v generalizing I with
  | nil =>
    exact emptyRow a lo hi e o (good.reindex Sum.inr Sum.inr_injective (fun _ => rfl))
  | cons x v ih =>
    have head : Copy (a x.1).toCore (e 0).toCore x.2.1 x.2.2 := copies 0
    by_cases hlen : 0 < v.length
    · let o' := front (mark c (e 0)) o
      have safe : Good (Sum.elim (fun j : Fin v.length => mark c (e j.succ)) o') :=
        good.reindex moveHead moveHead_injective (by rintro (j|(_|i)) <;> rfl)
      obtain ⟨D,ok⟩ := ih (fun j => e j.succ) o' (fun j => copies j.succ) safe
      exact extendRow hlen e o D head ok.swap
    · have hv : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hlen)
      subst v
      exact oneRow lo hi e o head good

section Indices
variable {G : Type} (v : Words G n (q+1))

def rest : Words G n q := fun i => v i.succ

/-- Separate the slots of the first word from all remaining slots. -/
def splitSlots : Fin (v 0).length ⊕ (Slot (rest v) ⊕ I) → Slot v ⊕ I
  | .inl j => .inl ⟨0,j⟩
  | .inr (.inl s) => .inl ⟨s.1.succ,s.2⟩
  | .inr (.inr i) => .inr i

theorem splitSlots_injective : Function.Injective (splitSlots (I:=I) v) := by
  rintro (i|(⟨j,k⟩|l)) (i'|(⟨j',k'⟩|l')) eq
  · exact congrArg Sum.inl (sigma_mk_injective (β:=fun i => Fin (v i).length) (i:=0) (Sum.inl.inj eq))
  · exact (Fin.succ_ne_zero j' (congrArg Sigma.fst (Sum.inl.inj eq)).symm).elim
  · cases eq
  · exact (Fin.succ_ne_zero j (congrArg Sigma.fst (Sum.inl.inj eq))).elim
  · have ej : j.succ = j'.succ := congrArg Sigma.fst (Sum.inl.inj eq)
    obtain rfl := Fin.succ_injective _ ej
    have ek : k = k' := sigma_mk_injective (β:=fun i => Fin (v i).length) (i:=j.succ) (Sum.inl.inj eq)
    subst k'
    rfl
  · cases eq
  · cases eq
  · cases eq
  · exact congrArg (fun i => Sum.inr (Sum.inr i)) (Sum.inr.inj eq)

def saveFirst : J ⊕ Option I → Option (J ⊕ I)
  | .inl j => some (.inl j)
  | .inr none => none
  | .inr (some i) => some (.inr i)

theorem saveFirst_injective : Function.Injective (saveFirst (I:=I) (J:=J)) := by
  rintro (i|(_|i)) (j|(_|j)) <;> simp [saveFirst]

def restoreHead : Fin (q+1) ⊕ I → Fin q ⊕ Option I :=
  Sum.elim (Fin.cons (.inr none) Sum.inl) (fun i => .inr (some i))

theorem restoreHead_injective : Function.Injective (restoreHead (q:=q) (I:=I)) := by
  have inv : Function.LeftInverse moveHead (restoreHead (q:=q) (I:=I)) := by
    rintro (j|i)
    · cases j using Fin.cases <;> rfl
    · rfl
  exact inv.injective

end Indices

/-- Work through the rows. Each completed row is a single new obstacle
when the remaining rows are built, with its own frame and hit region. -/
theorem buildRows [Finite I] [ConnectedSpace R.M]
    (a : Fin n → Sheet S R b h) (lo : 0 < c) (hi : c < 1)
    (w : Words (Pi1 R.M b) n q) (p : Slot w → Sheet S R b h)
    (o : I → Marked S R b h) (copies : Copies a w p)
    (good : Good (Sum.elim (fun s => mark c (p s)) o)) :
    ∃ D : ∀ i, Row a c (w i) (fun j => p ⟨i,j⟩),
      Good (Sum.elim (fun i => (D i).marked) o) := by
  induction q generalizing I with
  | zero =>
    refine ⟨fun i => i.elim0,good.reindex (Sum.elim Fin.elim0 Sum.inr) ?_ ?_⟩
    · rintro (j|i) (k|l)
      · exact j.elim0
      · exact j.elim0
      · exact k.elim0
      · exact fun eq => congrArg Sum.inr (Sum.inr.inj eq)
    · rintro (j|i)
      · exact j.elim0
      · rfl
  | succ q ih =>
    let p₀ := fun j : Fin (w 0).length => p ⟨0,j⟩
    let p' := fun s : Slot (rest w) => p ⟨s.1.succ,s.2⟩
    let o₀ := Sum.elim (fun s => mark c (p' s)) o
    have ok : Good (Sum.elim (fun j => mark c (p₀ j)) o₀) :=
      good.reindex (splitSlots w) (splitSlots_injective w) (by rintro (j|(s|i)) <;> rfl)
    obtain ⟨D₀,ok₀⟩ := buildRow a lo hi (w 0) p₀ o₀ (fun j => (copies ⟨0,j⟩).1) ok
    let o' := front D₀.marked o
    have next : Good (Sum.elim (fun s => mark c (p' s)) o') :=
      ok₀.reindex saveFirst saveFirst_injective (by rintro (s|(_|i)) <;> rfl)
    obtain ⟨D',ok'⟩ := ih (rest w) p' o' (fun s => copies ⟨s.1.succ,s.2⟩) next
    let D : ∀ i, Row a c (w i) (fun j => p ⟨i,j⟩) := Fin.cons D₀ D'
    refine ⟨D,ok'.reindex restoreHead restoreHead_injective ?_⟩
    rintro (j|i)
    · cases j using Fin.cases <;> rfl
    · rfl

/-- With no external obstacles, the marked regions give the complete
matching on the rotated copies. -/
theorem matchRows [ConnectedSpace R.M] (lo : 0 < c) (hi : c < 1)
    (copies : Copies a w p) (nt : NoTriple p) (tr : Transverse p)
    (small : ∀ i j x y, Hits p i j x y → |S.radial x 0| < c) :
    ∃ out : Fin q → Sheet S R b h, Nonempty (Matches w p out c) ∧
      ∀ i, SumCore (fun k => (a k).toCore) (w i) (out i).toCore := by
  let o : Empty → Marked S R b h := Empty.elim
  have valid : Good (fun i => mark c (p i)) := ⟨nt,tr,small⟩
  have init : Good (Sum.elim (fun i => mark c (p i)) o) := by
    refine valid.reindex _ (Equiv.sumEmpty (Slot w) Empty).injective ?_
    rintro (i|i)
    · rfl
    · exact i.elim
  obtain ⟨D,done⟩ := buildRows a lo hi w p o copies init
  have good : Good (fun i => (D i).marked) :=
    done.reindex Sum.inl Sum.inl_injective (fun _ => rfl)
  refine ⟨fun i => (D i).out,⟨⟨fun i => (D i).layout.belts,fun i => (D i).on_belt,?_⟩⟩,
    fun i => (D i).core⟩
  intro i k x y hit
  obtain ⟨j,z,hz,rfl⟩ := good.cover i k x y hit
  let B := (D i).layout.belts
  refine ⟨j,?_⟩
  change B.r j z ∈ zone S (B.L j) (B.U j)
  rw [← B.image]
  exact ⟨z,B.contains j hz,rfl⟩

/-- Simultaneous framed sums with extending cores and retained open
parametrizations of every original branch at a multiple value. -/
theorem join : FramedBandsSpec.joinType := by
  intro X A m R _ b P S h n q a w p nt tr copies
  obtain ⟨u,e,c,lo,hi,par,simple,trans,he,hn,small⟩ :=
    prepare_cuts (a:=a) (w:=w) (p:=p) copies nt tr
  obtain ⟨out,⟨B⟩,cores⟩ := matchRows lo hi par simple trans small
  exact assemble (p:=p) B u par he hn small cores

end IndexGeometry.TOP08.FramedBands
