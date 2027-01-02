import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeInteriorHigher
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeInteriorFirst
import Batteries.Tactic.OpenPrivate

/-!
Uniform interior estimates for the smooth Coulomb representatives in D02.05.

We iterate the interior L⁶ estimate in dimension four. Morrey gives a uniform
supremum bound one derivative below the top order. This suffices for all
Leibniz products, including the commutator with the principal operator.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ContDiff ENNReal
namespace IndexGeometry.GEO12.GaugeInteriorHigher
open Gauge BoundaryHodge GaugeCompact GaugeInteriorFirst
open P201Specs (Domain domainMeasure W)
open P201Specs.Elliptic.LocalW2p (RelativelyCompactIn RepresentsOn)
open P102.Sobolev
open private atBall smoothPd pd_local component_d largerDisk covectorBound matrixBound
  weightFamily fluxFamily covariantFamily ExtendsSmoothly extendFamily ExtendsSmoothly.diff
  partialOn domOfLp projectPartial from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeInteriorFirst

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {T : Type} [TopologicalSpace T] {r : ℕ}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
abbrev Seq (E : Type) := ℕ → X → E
def diff (i : D) (f : Seq E) : Seq E := fun n => pd i (f n)
def Sm (f : Seq E) := ∀ n, ContDiffOn ℝ ∞ (f n) ball
abbrev Disk := A056.Disk (3+1)
def SupB (f : Seq E) := ∀ d : Disk, RelativelyCompactIn (disk d) ball →
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, x ∈ (disk d : Set X) → ‖f n x‖ ≤ B
def Six (f : Seq E) := ∀ d : Disk, RelativelyCompactIn (disk d) ball →
  Dom (disk d) (fun n x => ‖f n x‖)
/-- On each relatively compact disk, derivatives below order k are uniformly
bounded and those of order k have a uniform L⁶ majorant for each sequence
member (the majorant may vary, its norm bound is uniform). -/
def Reg : ℕ → Seq E → Prop
  | 0, f => Sm f ∧ Six f
  | k+1, f => Sm f ∧ SupB f ∧ ∀ i, Reg k (diff i f)

variable {f g : Seq E} {k : ℕ}
theorem Reg.sm (h : Reg k f) : Sm f := by cases k <;> exact h.1
theorem Reg.supB (h : Reg (k+1) f) : SupB f := h.2.1
theorem Reg.d (h : Reg (k+1) f) (i : D) : Reg k (diff i f) := h.2.2 i
omit [NormedSpace ℝ E] in
theorem SupB.six (h : SupB f) : Six f := by
  intro d hd
  obtain ⟨B,_,hb⟩ := h d hd
  let : IsFiniteMeasure (domainMeasure (disk d)) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono subset_closure) hd.1.measure_lt_top).ne
  exact ⟨_,fun n => ⟨fun _ => B,⟨memLp_const _,le_rfl⟩,hb n⟩⟩

theorem Reg.lower (h : Reg (k+1) f) : Reg k f := by
  induction k generalizing f with
  | zero => exact ⟨h.sm,h.supB.six⟩
  | succ k ih => exact ⟨h.sm,h.supB,fun i => ih (h.d i)⟩

theorem Reg.congr (h : Reg k f) (e : ∀ n x, x ∈ (ball : Set X) → g n x = f n x) :
    Reg k g := by
  have sm : Sm g := fun n => (h.sm n).congr (fun _ hx => e n _ hx)
  induction k generalizing f g with
  | zero =>
    refine ⟨sm,fun d hd => (h.2 d hd).mono fun n x hx => ?_⟩
    rw [e n x (hd.2 (subset_closure hx))]
  | succ k ih =>
    refine ⟨sm,?_,fun i => ih (h.d i) (fun n _ hx => pd_local hx (e n) i)
      (fun n => smoothPd (sm n) i)⟩
    intro d hd
    obtain ⟨B,hB,H⟩ := h.supB d hd
    refine ⟨B,hB,fun n x hx => ?_⟩
    rw [e n x (hd.2 (subset_closure hx))]
    exact H n x hx

theorem Reg.add (h : Reg k f) (a : Reg k g) : Reg k (fun n x => f n x + g n x) := by
  induction k generalizing f g with
  | zero =>
    exact ⟨fun n => (h.sm n).add (a.sm n),fun d hd =>
      ((h.2 d hd).add (a.2 d hd)).mono fun _ _ _ => norm_add_le _ _⟩
  | succ k ih =>
    refine ⟨fun n => (h.sm n).add (a.sm n),?_,fun i =>
      (ih (h.d i) (a.d i)).congr fun n x hx => ?_⟩
    · intro d hd
      obtain ⟨B,hB,H⟩ := h.supB d hd
      obtain ⟨C,hC,L⟩ := a.supB d hd
      exact ⟨B+C,by positivity,fun n x hx => (norm_add_le _ _).trans
        (add_le_add (H n x hx) (L n x hx))⟩
    · unfold diff pd
      rw [fderiv_fun_add (atBall (h.sm n) hx) (atBall (a.sm n) hx)]
      rfl

theorem Reg.map (h : Reg k f) (L : E →L[ℝ] F) : Reg k (fun n x => L (f n x)) := by
  induction k generalizing f with
  | zero =>
    exact ⟨fun n => L.contDiff.comp_contDiffOn (h.sm n),fun d hd =>
      ((h.2 d hd).scale (norm_nonneg L)).mono fun _ _ _ => L.le_opNorm _⟩
  | succ k ih =>
    refine ⟨fun n => L.contDiff.comp_contDiffOn (h.sm n),?_,fun i =>
      (ih (h.d i)).congr fun n x hx => ?_⟩
    · intro d hd
      obtain ⟨B,hB,H⟩ := h.supB d hd
      exact ⟨‖L‖*B,by positivity,fun n x hx => (L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (H n x hx) (norm_nonneg L))⟩
    · exact congrArg (fun M : X →L[ℝ] F => M (vec i))
        (L.hasFDerivAt.comp x (atBall (h.sm n) hx).hasFDerivAt).fderiv

theorem Reg.neg (h : Reg k f) : Reg k (fun n x => -f n x) :=
  h.map (-ContinuousLinearMap.id ℝ E)
theorem Reg.sub (h : Reg k f) (a : Reg k g) : Reg k (fun n x => f n x - g n x) := by
  simpa only [sub_eq_add_neg] using h.add a.neg

theorem Reg.sum {p : D → Seq E} (h : ∀ i, Reg k (p i)) :
    Reg k (fun n x => ∑ i, p i n x) := by
  simp only [D, Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem Reg.bilin {v : Seq F} (h : Reg k f) (a : Reg k v)
    (L : E →L[ℝ] F →L[ℝ] G) (s : SupB f ∨ SupB v) :
    Reg k (fun n x => L (f n x) (v n x)) := by
  have le (x : E) (y : F) : ‖L x y‖ ≤ ‖L‖ * ‖x‖ * ‖y‖ :=
    ((L x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _))
  induction k generalizing f v with
  | zero =>
    refine ⟨fun n => (L.contDiff.comp_contDiffOn (h.sm n)).clm_apply (a.sm n),?_⟩
    intro d hd
    rcases s with b|b
    · obtain ⟨B,hB,H⟩ := b d hd
      exact ((a.2 d hd).scale (show 0 ≤ ‖L‖ * B by positivity)).mono fun n x hx =>
        (le _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (H n x hx) (norm_nonneg L)) (norm_nonneg _))
    · obtain ⟨B,hB,H⟩ := b d hd
      refine ((h.2 d hd).scale (show 0 ≤ ‖L‖ * B by positivity)).mono fun n x hx => ?_
      rw [mul_right_comm]
      exact (le _ _).trans (mul_le_mul_of_nonneg_left (H n x hx) (by positivity))
  | succ k ih =>
    refine ⟨fun n => (L.contDiff.comp_contDiffOn (h.sm n)).clm_apply (a.sm n),?_,fun i =>
      ((ih h.lower (a.d i) (.inl h.supB)).add
       (ih (h.d i) a.lower (.inr a.supB))).congr fun n x hx => ?_⟩
    · intro d hd
      obtain ⟨B,hB,H⟩ := h.supB d hd
      obtain ⟨C,hC,J⟩ := a.supB d hd
      exact ⟨‖L‖*B*C,by positivity,fun n x hx => (le _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (H n x hx) (norm_nonneg L))
          (J n x hx) (norm_nonneg _) (by positivity))⟩
    · unfold diff pd
      rw [L.fderiv_of_bilinear (atBall (h.sm n) hx) (atBall (a.sm n) hx)]
      rfl

theorem Reg.scale {c : Seq ℝ} (h : Reg k f) (a : Reg (k+1) c) :
    Reg k (fun n x => c n x • f n x) :=
  a.lower.bilin h (ContinuousLinearMap.lsmul ℝ ℝ) (.inl a.supB)

def mm : Mat r →L[ℝ] Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (Mat r)))

variable {u v : Seq (Mat r)}
theorem Reg.mulR (h : Reg k u) (a : Reg (k+1) v) :
    Reg k (fun n x => u n x * v n x) := h.bilin a.lower mm (.inr a.supB)
theorem Reg.mulL (h : Reg k u) (a : Reg (k+1) v) :
    Reg k (fun n x => v n x * u n x) := a.lower.bilin h mm (.inl a.supB)

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Identify the weak partial with the classical partial on the open disk. -/
theorem weakSix {V : Domain 4} {w : X → ℝ} {M : ℝ}
    (s : ContDiffOn ℝ ∞ w V) (h : InteriorLp.WeakBounds V 6 1 M w) (i : D) :
    InteriorLp.LpBound V 6 M (pd i w) := by
  obtain ⟨g,hg,b,e⟩ := h.2.2 {i} (by simp)
  have c : ContinuousOn (pd i w) V :=
    ((s.fderiv_of_isOpen V.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have ae : g =ᵐ[domainMeasure V] pd i w :=
    (P102.U4.regular_injectivity 4 ℝ V _ _
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable Fact.out))
      (c.locallyIntegrableOn V.isOpen.measurableSet)).mp (e.symm.trans (partialOn s i))
  refine ⟨hg.ae_eq ae,?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae ae, toReal_eLpNorm]
  exact b

variable [CompactSpace T]
theorem scalarGain (m : Metrics T) (t : ℕ → T) {a b : Seq ℝ}
    (ha : Reg 1 a) (hb : Reg 0 b)
    (eqn : ∀ n x, x ∈ (ball : Set X) →
      (∑ i, ∑ j, weight m (t n) i j x * pd i (pd j (a n)) x) = b n x) :
    Reg 2 a := by
  have est (d : Disk) (hd : RelativelyCompactIn (disk d) ball) (i : D) :
      ∃ M, ∀ n, InteriorLp.WeakBounds (disk d) 6 1 M (diff i a n) := by
    obtain ⟨e,he,sub⟩ := largerDisk hd.1 hd.2
    have le : (disk e : Set X) ⊆ ball := subset_closure.trans sub.2
    obtain ⟨P,hP⟩ := Dom.bound (f := a) (ha.supB.six e sub)
      (fun n => (ha.sm n).continuousOn.mono le)
    obtain ⟨Q,hQ⟩ := Dom.bound (f := b) (hb.2 e sub)
      (fun n => (hb.sm n).continuousOn.mono le)
    obtain ⟨C,hC,H⟩ := scalarInterior m 6 (by norm_num) (disk d) _ ⟨hd.1,he⟩ sub
    refine ⟨C*(Q+P),fun n => ?_⟩
    have aux (p : ℝ≥0∞) [Fact (1 ≤ p)] (ep : p = 6)
        (h : ∃ w : W ℝ (disk d) 2 p, RepresentsOn (a n) w ∧
          ‖w‖ ≤ C * ((eLpNorm (b n) p (domainMeasure (disk e))).toReal +
            (eLpNorm (a n) p (domainMeasure (disk e))).toReal)) :
        InteriorLp.WeakBounds (disk d) 6 1 (C*(Q+P)) (diff i a n) := by
      subst p
      obtain ⟨w,hw,hbound⟩ := h
      exact partialBounds ((ha.sm n).mono (subset_closure.trans hd.2)) hw
        (hbound.trans (mul_le_mul_of_nonneg_left (add_le_add (hQ n) (hP n)) hC)) i
    let : Fact (1 ≤ ENNReal.ofReal 6) := ⟨by norm_num⟩
    exact aux (ENNReal.ofReal 6) (by norm_num) (H (t n) (a n) (b n) (ha.sm n) (eqn n))
  refine ⟨ha.sm,ha.supB,fun i => ⟨(ha.d i).sm,?_,fun j =>
    ⟨fun n => smoothPd ((ha.d i).sm n) j,?_⟩⟩⟩
  · intro d hd
    obtain ⟨M,hM⟩ := est d hd i
    obtain ⟨L,hL⟩ := morreySix d
    exact ⟨max (L*M) 0,le_max_right _ _,fun n x hx =>
      ((hL (((ha.d i).sm n).continuousOn.mono hd.2) (hM n)).1 x hx).trans (le_max_left _ _)⟩
  · intro d hd
    obtain ⟨M,hM⟩ := est d hd i
    exact domOfLp (f := diff j (diff i a)) (M := M) fun n =>
      weakSix (((ha.d i).sm n).mono (subset_closure.trans hd.2)) (hM n) j

theorem matrixReg (hu : Sm u) (h : ∀ i j b, Reg k (fun n x => proj i j b (u n x))) :
    Reg k u := by
  let I := Fin r × Fin r × Bool
  let p : I → Mat r →L[ℝ] ℝ := fun a => proj a.1 a.2.1 a.2.2
  induction k generalizing u with
  | zero =>
    refine ⟨hu,fun d hd => ?_⟩
    have H := Dom.sum (U := disk d) (f := fun a : I => fun n x => ‖p a (u n x)‖)
      (fun a => (h a.1 a.2.1 a.2.2).2 d hd)
    refine (H.scale (show (0:ℝ) ≤ 2 by norm_num)).mono fun n x _ =>
      matrixBound _ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) fun i j b => ?_
    exact Finset.single_le_sum (f := fun a : I => ‖p a (u n x)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (i,j,b))
  | succ k ih =>
    refine ⟨hu,?_,fun l => ih (fun n => smoothPd (hu n) l) fun i j b =>
      ((h i j b).d l).congr fun n x hx => (projectPartial _ (hu n) hx l).symm⟩
    intro d hd
    choose c hc H using fun a : I => (h a.1 a.2.1 a.2.2).supB d hd
    obtain ⟨B,hB⟩ := (finite_range c).bddAbove
    refine ⟨2 * max B 0,by positivity,fun n x hx =>
      matrixBound _ (le_max_right _ _) fun i j b =>
        (H (i,j,b) n x hx).trans ((hB (mem_range_self _)).trans (le_max_left _ _))⟩

private theorem swap {a : X → ℝ} {x : X} (h : ContDiffOn ℝ ∞ a ball)
    (hx : x ∈ (ball : Set X)) (i j : D) : pd i (pd j a) x = pd j (pd i a) x := by
  have hf := atBall (h.fderiv_of_isOpen ball.isOpen (m := ∞) (by simp)) hx
  exact (component_d hf i j).trans (((ball.isOpen.contDiffOn_iff.mp h hx).isSymmSndFDerivAt
    (by simp) _ _).trans (component_d hf j i).symm)

private theorem diffSum {p : D → X → ℝ} {x : X} (l : D)
    (h : ∀ i, ContDiffOn ℝ ∞ (p i) ball) (hx : x ∈ (ball : Set X)) :
    pd l (fun y => ∑ i, p i y) x = ∑ i, pd l (p i) x := by
  unfold pd
  rw [fderiv_fun_sum (fun i _ => atBall (h i) hx), sum_apply]

theorem differentiated {a b : X → ℝ} {c : D → D → X → ℝ}
    (ha : ContDiffOn ℝ ∞ a ball) (hc : ∀ i j, ContDiffOn ℝ ∞ (c i j) ball)
    (he : ∀ x ∈ (ball : Set X), (∑ i, ∑ j, c i j x * pd i (pd j a) x) = b x)
    (l : D) (x : X) (hx : x ∈ (ball : Set X)) :
    (∑ i, ∑ j, c i j x * pd i (pd j (pd l a)) x) =
      pd l b x - ∑ i, ∑ j, pd l (c i j) x • pd i (pd j a) x := by
  let p := fun i j y => c i j y * pd i (pd j a) y
  have hp (i j) : ContDiffOn ℝ ∞ (p i j) ball :=
    (hc i j).mul (smoothPd (smoothPd ha j) i)
  rw [eq_sub_iff_add_eq, ← pd_local hx he l,
    diffSum (p := fun i y => ∑ j, p i j y) l
      (fun i => ContDiffOn.sum fun j _ => hp i j) hx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diffSum l (hp i) hx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : pd l (pd i (pd j a)) x = pd i (pd j (pd l a)) x :=
    (swap (smoothPd ha j) hx l i).trans
      (pd_local hx (fun _ hy => swap ha hy l j) i)
  rw [← e]
  have H := congrArg (fun L : X →L[ℝ] ℝ => L (vec l))
    (fderiv_fun_mul (atBall (hc i j) hx) (atBall (smoothPd (smoothPd ha j) i) hx))
  refine Eq.trans ?_ H.symm
  simp only [pd, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem metricReg (t : ℕ → T) {c : T → X → ℝ} (h : ExtendsSmoothly c)
    (k : ℕ) : Reg k (fun n => c (t n)) := by
  induction k generalizing c <;> have aux : Sm (fun n => c (t n)) ∧ SupB (fun n => c (t n)) := by
    obtain ⟨g,hg,he⟩ := h
    have sub : (ball : Set X) ⊆ full := Metric.ball_subset_closedBall
    refine ⟨fun n => ((hg.smooth (t n)).mono sub).congr (he (t n)),fun d hd => ?_⟩
    obtain ⟨B,hB⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : X) 1)).exists_bound_of_continuousOn
      hg.cont
    refine ⟨max B 0,le_max_right _ _,fun n x hx => ?_⟩
    have hx' := hd.2 (subset_closure hx)
    change ‖c (t n) x‖ ≤ _
    rw [he _ hx']
    exact (hB (t n,x) ⟨trivial,sub hx'⟩).trans (le_max_left _ _)
  case zero => exact ⟨aux.1,aux.2.six⟩
  case succ k ih =>
    refine ⟨aux.1,aux.2,fun i => ?_⟩
    exact ih (ExtendsSmoothly.diff h i)

/-- Differentiate once. The derivative falling on the weight leaves a second
derivative of the old unknown, controlled to order k by the induction data. -/
theorem higherGain (m : Metrics T) (t : ℕ → T) {a b : Seq ℝ}
    (ha : Reg (k+1) a) (hb : Reg k b)
    (eqn : ∀ n x, x ∈ (ball : Set X) →
      (∑ i, ∑ j, weight m (t n) i j x * pd i (pd j (a n)) x) = b n x) :
    Reg (k+2) a := by
  induction k generalizing a b with
  | zero => exact scalarGain m t ha hb eqn
  | succ k ih =>
    refine ⟨ha.sm,ha.supB,fun l => ?_⟩
    have w (i j) := extendFamily (weightFamily m i j)
    have err (i j) := ((ha.d j).d i).scale (metricReg t (ExtendsSmoothly.diff (w i j) l) (k+1))
    apply ih (ha.d l) ((hb.d l).sub (Reg.sum fun i => Reg.sum (err i)))
    intro n
    exact differentiated (ha.sm n) (fun i j => (metricReg t (w i j) 0).sm n) (eqn n) l

theorem forcingReg (m : Metrics T) (t : ℕ → T) (A : Seq (One r)) (ha : Sm A)
    (h : ∀ i, Reg (k+1) (fun n => coeff (A n) i)) (l : D) :
    Reg k (fun n => forcing m (t n) (A n) l) := by
  have dr (i j) : Reg k (fun n y => fderiv ℝ (A n) y (vec i) (vec j)) :=
    ((h j).d i).congr fun n _ hy => (component_d (atBall (ha n) hy) i j).symm
  have fld (i j) : Reg k (fun n y => field (A n) y i j) :=
    ((dr i j).sub (dr j i)).add
      (((h i).lower.mulR (h j)).sub ((h j).lower.mulR (h i)))
  have fw (i j a b) := extendFamily (fluxFamily m i j a b)
  have fl (i j) : Reg k (fun n => flux m (t n) (A n) i j) :=
    Reg.sum fun a => Reg.sum fun b => (fld a b).scale (metricReg t (fw i j a b) (k+1))
  have br (i a b) : Reg k (fun n => bracketDerivative (A n) i a b) :=
    ((((h b).d i).mulL (h a)).add (((h a).d i).mulR (h b))).sub
      ((((h a).d i).mulL (h b)).add (((h b).d i).mulR (h a)))
  have fe (i j a b) : Reg k (fun n => fluxError m (t n) (A n) i j a b) :=
    ((br i a b).scale (metricReg t (fw i j a b) (k+1))).add
      ((fld a b).scale (metricReg t (ExtendsSmoothly.diff (fw i j a b) i) (k+1)))
  have ym (j) : Reg k (fun n => ymError m (t n) (A n) j) :=
    (Reg.sum fun i => Reg.sum fun a => Reg.sum (fe i j a)).add
      (Reg.sum fun i => ((fl i j).mulL (h i)).sub ((fl i j).mulR (h i)))
  have ge (i a) : Reg k (fun n => gaugeError m (t n) (A n) i a l) := by
    have w := extendFamily (weightFamily m i a)
    exact ((((h a).d i).scale (metricReg t (ExtendsSmoothly.diff w l) (k+1))).add
      (((h a).d l).scale (metricReg t (ExtendsSmoothly.diff w i) (k+1)))).add
      ((h a).lower.scale (metricReg t (ExtendsSmoothly.diff (ExtendsSmoothly.diff w i) l) (k+1)))
  exact (Reg.sum fun j => (ym j).scale
    (metricReg t (extendFamily (covariantFamily m l j)) (k+1))).neg.sub
      (Reg.sum fun i => Reg.sum (ge i))

theorem initialReg {A : Seq (One r)} (ha : Sm A) (h : FirstControl A) :
    Reg 1 A := by
  refine ⟨ha,?_,fun i => ⟨fun n => smoothPd (ha n) i,SupB.six ?_⟩⟩
  · intro d hd
    obtain ⟨C,hC,H⟩ := h _ hd.1 hd.2
    exact ⟨C,hC,fun n x hx => (H n x (subset_closure hx)).1⟩
  · intro d hd
    obtain ⟨C,hC,H⟩ := h _ hd.1 hd.2
    exact ⟨C * ‖vec i‖,by positivity,fun n x hx =>
      ((fderiv ℝ (A n) x).le_opNorm (vec i)).trans
        (mul_le_mul_of_nonneg_right (H n x (subset_closure hx)).2.1 (norm_nonneg _))⟩

theorem Reg.eval {w : Seq (Covector E)} (h : Reg k w) (i : D) :
    Reg k (fun n x => w n x (vec i)) :=
  h.map (ContinuousLinearMap.apply ℝ E (vec i))

theorem allOrders (m : Metrics T) (t : ℕ → T) (A : Seq (One r)) (ha : Sm A)
    (he : ∀ n l x, x ∈ (ball : Set X) →
      principal m (t n) (A n) l x = forcing m (t n) (A n) l x)
    (h : FirstControl A) (q : ℕ) (l : D) :
    Reg (q+1) (fun n => coeff (A n) l) := by
  induction q generalizing l with
  | zero => exact (initialReg ha h).eval l
  | succ q ih =>
    refine matrixReg (ih l).sm fun i j b => ?_
    let L := proj i j b
    exact higherGain m t ((ih l).map L) ((forcingReg m t A ha ih l).map L)
      fun n _ hx => scalarEquation m (t n) (ha n) l (he n l) hx L

def JetBound (K : Set X) (f : Seq E) (q : ℕ) :=
  ∃ C : ℝ, ∀ n x, x ∈ K → ‖iteratedFDeriv ℝ q (f n) x‖ ≤ C

/-- Estimate a covector-valued jet by projecting the output after differentiation. -/
theorem fromComponents {w : Seq (Covector E)} (hw : Sm w) {K : Set X}
    (hs : K ⊆ ball) (h : ∀ i, JetBound K (fun n x => w n x (vec i)) k) :
    JetBound K w k := by
  unfold JetBound at h
  choose C H using h
  obtain ⟨M,hM⟩ := (finite_range C).bddAbove
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨4 * B,fun n x hx =>
    ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_⟩
  rw [mul_assoc]
  apply covectorBound _ (by positivity)
  intro i
  let L := ContinuousLinearMap.apply ℝ E (vec i)
  have eq := L.iteratedFDeriv_comp_left
    ((hw n).contDiffAt (ball.isOpen.mem_nhds (hs hx))) (i := k) (by simp)
  have b : ‖iteratedFDeriv ℝ k (L ∘ w n) x‖ ≤ B :=
    (H i n x hx).trans ((hM (mem_range_self _)).trans (le_max_left _ _))
  rw [eq] at b
  exact ContinuousMultilinearMap.le_of_opNorm_le b v

theorem jetOfReg {K : Set X} (hc : IsCompact K) (hs : K ⊆ ball)
    (h : Reg (k+1) f) : JetBound K f k := by
  induction k generalizing f with
  | zero =>
    obtain ⟨d,hd,hb⟩ := largerDisk hc hs
    obtain ⟨C,_,H⟩ := h.supB d hb
    refine ⟨C,fun n x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact H n x (hd hx)
  | succ k ih =>
    have sm : Sm (fun n => fderiv ℝ (f n)) :=
      fun n => (h.sm n).fderiv_of_isOpen ball.isOpen (by simp)
    obtain ⟨C,H⟩ := fromComponents sm hs (k := k) fun i => ih (h.d i)
    refine ⟨C,fun n x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact H n x hx

theorem bound : Specs.IndexGeometry.GEO12.GaugeInteriorHigher.bound := by
  intro T _ _ m r t A ha he h K hc hs k
  exact fromComponents (w := A) ha hs (k := k) fun l =>
    jetOfReg hc hs (allOrders m t A ha he h k l)

end IndexGeometry.GEO12.GaugeInteriorHigher
