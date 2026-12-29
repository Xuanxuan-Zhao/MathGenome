import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greville
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C05_BSPLINE_RECURSION
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace JointExpansions.AN13
open Set Filter Topology GrevilleSpec
open private central from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C05_BSPLINE_RECURSION

def greville := GrevilleSpec.g
def schoenberg := GrevilleSpec.q

namespace GrevilleProof
variable {t : List ℝ} {a b u : ℝ} {r i : ℕ}

/-- A multiplier killing both possible full endpoint jumps suffices.
In the recursion the outer jumps are killed by the linear factors,
while a run strictly between the endpoints gives the central spline. -/
private theorem weighted (c : Clamped t r a b) (v : validIndex t r i)
    {w : ℝ → ℝ} (hw : ContinuousAt w u)
    (L : knot t i = u → knot t (i+r) = u → w u = 0)
    (R : knot t (i+1) = u → knot t (i+r+1) = u → w u = 0) :
    ContinuousAt (fun x => w x * bspline t r i x) u := by
  unfold validIndex at v
  induction r generalizing i w with
  | zero =>
    simp only [Nat.add_zero] at L R v
    by_cases z : w u = 0
    · unfold ContinuousAt
      simp only [z, zero_mul]
      have h : Tendsto (fun x => |w x|) (𝓝 u) (𝓝 0) := by
        simpa [z] using hw.abs.tendsto
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.neg) h
      · intro x
        simp only [bspline]
        split_ifs <;> simp [neg_abs_le]
      · intro x
        simp only [bspline]
        split_ifs <;> simp [le_abs_self]
    have hl : knot t i ≠ u := fun e => z (L e e)
    have hr : knot t (i+1) ≠ u := fun e => z (R e e)
    apply hw.mul
    rcases hl.lt_or_gt with l|l
    · rcases hr.lt_or_gt with h|h
      · apply (continuousAt_const (y := (0 : ℝ))).congr
        filter_upwards [lt_mem_nhds h] with x hx
        exact ((bspline_basic c v).2.1 x (.inr (.inl hx))).symm
      · apply (continuousAt_const (y := (1 : ℝ))).congr
        filter_upwards [Ioo_mem_nhds l h] with x hx
        have e := (hx.2.trans_le (c.upper v)).ne'
        simp [bspline,c.end_eq,e,hx.1.le,hx.2]
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [gt_mem_nhds l] with x hx
      exact ((bspline_basic c v).2.1 x (.inl hx)).symm
  | succ r ih =>
    have mid : knot t (i+1) = u → knot t (i+r+1) = u →
        w u = 0 ∨ ContinuousAt (bspline t (r+1) i) u := by
      intro e f
      have l := (c.mono (show i ≤ i+1 by omega) (by omega)).trans e.le
      have h := f.ge.trans (c.mono (show i+r+1 ≤ i+r+2 by omega) (by omega))
      rcases l.eq_or_lt with l|l
      · exact .inl (L l f)
      rcases h.eq_or_lt with h|h
      · exact .inl (R e h.symm)
      exact .inr (central c v l e f h).1
    by_cases H : ContinuousAt (bspline t (r+1) i) u
    · exact hw.mul H
    have M := fun e f => (mid e f).resolve_right H
    simp only [bspline, mul_add, ← mul_assoc]
    apply ContinuousAt.add
    · apply ih c.down (by omega) (hw.mul ((continuousAt_id.sub continuousAt_const).div_const _))
      · intro e _
        simp [e]
      · intro e f
        simp [M e f]
    · apply ih c.down (by omega) (hw.mul ((continuousAt_const.sub continuousAt_id).div_const _))
      · intro e f
        rw [show i+1+r = i+r+1 by omega] at f
        simp [M e f]
      · intro _ f
        rw [show i+1+r+1 = i+r+2 by omega] at f
        simp [f]

def S (t : List ℝ) (r i : ℕ) := ∑ j ∈ Finset.range r, knot t (i+1+j)

theorem moment (c : Clamped t r a b) (x : ℝ) (hx : x ∈ Icc a b) :
    ∑ i ∈ Finset.range (t.length-r-1), S t r i * bspline t r i x = r * x := by
  induction r with
  | zero => simp [S]
  | succ r ih =>
    let n := t.length-(r+1)-1
    have sz := c.size
    have en : t.length-r-1 = n+1 := by unfold n; omega
    let A := fun i => S t (r+1) i * ((x-knot t i)/(knot t (i+r+1)-knot t i) *
      bspline t r i x)
    let B := fun i => (S t r i + knot t i) * ((knot t (i+r+1)-x)/
      (knot t (i+r+1)-knot t i) * bspline t r i x)
    have an : A n = 0 := by
      have e : knot t n = b := c.last _ (by unfold n; omega) (by unfold n; omega)
      have f : knot t (n+r+1) = b := c.last _ (by unfold n; omega) (by unfold n; omega)
      simp [A,e,f]
    have b0 : B 0 = 0 := by simp [B,c.first 0 (by omega),c.first (r+1) le_rfl]
    have step (i : ℕ) : S t (r+1) i = S t r (i+1) + knot t (i+1) := by
      unfold S
      rw [Finset.sum_range_succ']
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    calc
      _ = ∑ i ∈ Finset.range n, (A i + B (i+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [A,B,bspline,mul_add,step,show i+1+r+1=i+r+2 by omega]
      _ = ∑ i ∈ Finset.range (t.length-r-1), (A i + B i) := by
        rw [Finset.sum_add_distrib,en,Finset.sum_add_distrib,
          Finset.sum_range_succ A,Finset.sum_range_succ' B,an,b0,add_zero,add_zero]
      _ = ∑ i ∈ Finset.range (t.length-r-1),
          (S t r i * bspline t r i x + x * bspline t r i x) := by
        apply Finset.sum_congr rfl
        intro i hi
        have vi : validIndex t r i := by simp at hi; unfold validIndex; omega
        by_cases e : knot t i = knot t (i+r+1)
        · simp [A,B,(bspline_basic c.down vi).2.1 x (.inr (.inr e))]
        have D := sub_ne_zero.mpr (Ne.symm e)
        have E : S t (r+1) i = S t r i + knot t (i+r+1) := by
          unfold S
          rw [Finset.sum_range_succ,show i+1+r=i+r+1 by omega]
        dsimp only [A,B]
        rw [E]
        field_simp
        <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,ih c.down,bspline_partition c.down x hx,
          Nat.cast_succ]
        ring

variable (d : KnotData) (hp : 1 ≤ d.p)

theorem idx {j : ℕ} (hj : j ∈ Finset.range d.n) : validIndex d.knots d.p j := by
  simp at hj
  unfold validIndex
  rw [d.knots_length]
  omega

theorem unity (x : Icc d.a d.b) :
    ∑ i ∈ Finset.range d.n, bspline d.knots d.p i x = 1 := by
  have h := bspline_partition (clamped_knots d _ le_rfl) x x.property
  rwa [d.knots_length,show d.n+(d.p+1)-d.p-1=d.n by omega] at h

include hp in
theorem avg {j : ℕ} (hj : j < d.n) :
    g d j ∈ Icc (knot d.knots (j+1)) (knot d.knots (j+d.p)) := by
  have c := clamped_knots d _ le_rfl
  have pos : (0 : ℝ) < d.p := by exact_mod_cast hp
  unfold g
  constructor
  · apply (le_div_iff₀ pos).mpr
    calc
      _ = ∑ _i ∈ Finset.range d.p, knot d.knots (j+1) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi => c.mono (by omega)
        (by simp at hi; rw [d.knots_length]; omega)
  · apply (div_le_iff₀ pos).mpr
    calc
      _ ≤ ∑ _i ∈ Finset.range d.p, knot d.knots (j+d.p) :=
        Finset.sum_le_sum fun i hi => c.mono (by simp at hi; omega)
          (by rw [d.knots_length]; omega)
      _ = _ := by simp [mul_comm]

include hp in
theorem inside (j : ℕ) (hj : j < d.n) : g d j ∈ Icc d.a d.b := by
  have c := clamped_knots d _ le_rfl
  obtain ⟨l,h⟩ := avg d hp hj
  exact ⟨(c.first 0 (by omega)).ge.trans ((c.mono (Nat.zero_le _)
    (by rw [d.knots_length]; omega)).trans l), h.trans (c.upper (by rw [d.knots_length]; omega))⟩

include hp in
theorem cont (f : CSpace d) : Continuous (q d f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let W := fun i => f (projIcc d.a d.b d.ab.le (g d i)) - f x
  have eq : q d f = fun y : Icc d.a d.b =>
      (∑ i ∈ Finset.range d.n, W i * bspline d.knots d.p i y) + f x := by
    funext y
    simp only [q,W,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,unity d y,mul_one,
      sub_add_cancel]
  rw [eq]
  apply ContinuousAt.add _ continuousAt_const
  apply tendsto_finsetSum
  intro j hj
  have v := idx d hj
  have c := clamped_knots d _ le_rfl
  obtain ⟨l,h⟩ := avg d hp (Finset.mem_range.mp hj)
  have vanish (e : g d j = x) : W j = 0 := by
    simp [W,e,projIcc_of_mem _ x.property]
  have H : ContinuousAt (fun y => W j * bspline d.knots d.p j y) (x : ℝ) := by
    apply weighted c v continuousAt_const
    · intro e h'
      apply vanish
      unfold validIndex at v
      exact le_antisymm (h.trans h'.le) (e.ge.trans ((c.mono
        (show j ≤ j+1 by omega) (by omega)).trans l))
    · intro e h'
      apply vanish
      unfold validIndex at v
      exact le_antisymm (h.trans ((c.mono (show j+d.p ≤ j+d.p+1 by omega)
        v).trans h'.le)) (e.ge.trans l)
  exact H.tendsto.comp continuous_subtype_val.continuousAt

include hp in
theorem affine (m b : ℝ) (f : CSpace d) (hf : ∀ x, f x = m * (x : ℝ) + b)
    (x : Icc d.a d.b) : q d f x = f x := by
  have mom := moment (clamped_knots d _ le_rfl) x x.property
  rw [d.knots_length,show d.n+(d.p+1)-d.p-1=d.n by omega] at mom
  have pos : (0 : ℝ) < d.p := by exact_mod_cast hp
  calc
    _ = ∑ i ∈ Finset.range d.n, (m / d.p * (S d.knots d.p i * bspline d.knots d.p i x)
        + b * bspline d.knots d.p i x) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hf,projIcc_of_mem _ (inside d hp i (Finset.mem_range.mp hi))]
      simp only [g,S]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mom,unity,hf]
      field_simp

theorem nonneg {j : ℕ} (hj : j ∈ Finset.range d.n) (x : ℝ) :
    0 ≤ bspline d.knots d.p j x :=
  (bspline_basic (clamped_knots d _ le_rfl) (idx d hj)).1 x

end GrevilleProof
open GrevilleProof

theorem greville_properties : GrevilleSpec.properties := by
  intro d hp
  let T : CSpace d →ₗ[ℝ] CSpace d :=
    { toFun := fun f => ⟨q d f,cont d hp f⟩
      map_add' := by
        intro f h
        ext x
        simp [q,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c f
        ext x
        simp [q,Finset.mul_sum,mul_assoc] }
  have bound (f : CSpace d) : ‖T f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖q d f x‖ ≤ _
    unfold q
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range d.n, ‖f‖ * bspline d.knots d.p i x := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul,Real.norm_of_nonneg (nonneg d hi _)]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (nonneg d hi _)
      _ = _ := by rw [← Finset.mul_sum,unity,mul_one]
  let Q := T.mkContinuous 1 bound
  have rep (m b : ℝ) (f : CSpace d) (hf : ∀ x, f x = m * (x : ℝ) + b) : Q f = f :=
    ContinuousMap.ext (affine d hp m b f hf)
  refine ⟨inside d hp,Q,fun _ _ => rfl,?_,?_,rep⟩
  · intro f hf x
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hf _) (nonneg d hi x)
  · apply le_antisymm (Q.opNorm_le_bound zero_le_one bound)
    letI : Nonempty (Icc d.a d.b) := ⟨⟨d.a,le_rfl,d.ab.le⟩⟩
    have h := Q.le_opNorm (1 : CSpace d)
    rwa [rep 0 1 1 (by simp),norm_one,mul_one] at h

end JointExpansions.AN13
