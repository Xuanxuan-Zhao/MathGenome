import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.HyperfiniteBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory MeasurableSpace Filter
open scoped Topology
namespace JointAnalysis.Loeb
universe u
noncomputable section
variable {U : Ultrafilter ℕ} {X : Type u}

private def clip (m : ℕ) (t : ℝ) := max (-(m : ℝ)) (min t (m : ℝ))

private theorem clip_bounds (m : ℕ) (t : ℝ) :
    |clip m t| ≤ (m : ℝ) ∧ |clip m t| ≤ |t| ∧
    |t - clip m t| = |t| - min |t| (m : ℝ) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  unfold clip
  simp only [abs_eq_max_neg]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;>
    first | linarith | constructor <;> linarith

private def cut (F : InternalFun U X ℝ) (m : ℕ) :=
  Germ.map (fun f : X → ℝ => fun x => clip m (f x)) F

private def truncAbs (F : InternalFun U X ℝ) (m : ℕ) :=
  Germ.map (fun f : X → ℝ => fun x => min |f x| (m : ℝ)) F

private theorem cut_eval (F : InternalFun U X ℝ) (m : ℕ) (x : Star U X) :
    |evalFun (cut F m) x| ≤ standard U (m : ℝ) ∧
    (IsFiniteReal (evalFun F x) →
      st (evalFun (cut F m) x) = clip m (st (evalFun F x))) := by
  obtain ⟨f,rfl⟩ := representative U _ F
  obtain ⟨y,rfl⟩ := representative U _ x
  let a (i : ℕ) := f i (y i)
  change |starMk U (fun i => clip m (a i))| ≤ standard U (m : ℝ) ∧
    (IsFiniteReal (starMk U a) → st (starMk U (fun i => clip m (a i))) = _)
  rw [Germ.abs_def]
  refine ⟨Eventually.of_forall fun i => (clip_bounds m (a i)).1, fun h => ?_⟩
  exact (finite_and_st_of_tendsto (V := U) (f := fun i => clip m (a i))
    ((tendsto_const_nhds (x := -(m : ℝ))).max ((tendsto_st h).min tendsto_const_nhds))).2

private theorem finite_estimates (A : Set X) (ha : A.Finite) (w f : X → ℝ)
    (hw : ∀ x ∈ A, 0 ≤ w x) (m k : ℕ) (hk : 2*m ≤ k) :
    let s := finitePart A
    let T (n : ℕ) := (finitePart {x | x ∈ A ∧ (n : ℝ) < |f x|}).sum (fun x => w x * |f x|)
    let B := s.sum (fun x => w x * |f x|)
    let D := B - s.sum (fun x => w x * min |f x| (m : ℝ))
    |s.sum (fun x => w x * f x)| ≤ B ∧
    |s.sum (fun x => w x * f x) - s.sum (fun x => w x * clip m (f x))| ≤ D ∧
    D ≤ T m ∧ 0 ≤ T k ∧ T k ≤ 2 * D := by
  classical
  intro s T B D
  have pos (x) (hx : x ∈ s) : 0 ≤ w x := hw x (by simpa [s, finitePart, ha] using hx)
  have tail (n : ℕ) : T n = s.sum (fun x => if (n : ℝ) < |f x| then w x * |f x| else 0) := by
    have ht : {x | x ∈ A ∧ (n : ℝ) < |f x|}.Finite := ha.subset fun _ h => h.1
    have e : finitePart {x | x ∈ A ∧ (n : ℝ) < |f x|} =
        s.filter (fun x => (n : ℝ) < |f x|) := by
      ext
      simp [s, finitePart, ha, ht]
    unfold T
    rw [e, Finset.sum_filter]
  have d : D = s.sum (fun x => w x * (|f x| - min |f x| (m : ℝ))) := by
    simp only [D, B, mul_sub, Finset.sum_sub_distrib]
  rw [d, tail m, tail k, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_),
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_), Finset.sum_le_sum ?_,
    Finset.sum_nonneg ?_, Finset.sum_le_sum ?_⟩
  · intro x hx
    exact le_of_eq (by rw [abs_mul, abs_of_nonneg (pos x hx)])
  · intro x hx
    rw [← mul_sub, abs_mul, abs_of_nonneg (pos x hx), (clip_bounds m _).2.2]
  · intro x hx
    split
    · exact mul_le_mul_of_nonneg_left (sub_le_self _ (le_min (abs_nonneg _) (Nat.cast_nonneg _))) (pos x hx)
    · rename_i h
      rw [min_eq_left (le_of_not_gt h), sub_self, mul_zero]
  · intro x hx
    split
    · exact mul_nonneg (pos x hx) (abs_nonneg _)
    · exact le_rfl
  · intro x hx
    split
    · rename_i h
      have h' : (2 : ℝ) * m ≤ k := by exact_mod_cast hk
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (pos x hx)
      linarith [min_le_right |f x| (m : ℝ)]
    · exact mul_nonneg (by norm_num) (mul_nonneg (pos x hx) (sub_nonneg.mpr (min_le_left _ _)))

private theorem pass_estimates (a b c d t r : ℕ → ℝ)
    (hb : IsFiniteReal (starMk U b)) (hc : IsFiniteReal (starMk U c))
    (hd : IsFiniteReal (starMk U d)) (ht : IsFiniteReal (starMk U t))
    (hr : IsFiniteReal (starMk U r))
    (h : ∀ᶠ i in (U : Filter ℕ), |a i| ≤ b i ∧ |a i - c i| ≤ b i - d i ∧
      b i - d i ≤ t i ∧ 0 ≤ r i ∧ r i ≤ 2 * (b i - d i)) :
    IsFiniteReal (starMk U a) ∧
    |st (starMk U a) - st (starMk U c)| ≤ st (starMk U b) - st (starMk U d) ∧
    st (starMk U b) - st (starMk U d) ≤ st (starMk U t) ∧
    0 ≤ st (starMk U r) ∧ st (starMk U r) ≤ 2 * (st (starMk U b) - st (starMk U d)) := by
  have ha : IsFiniteReal (starMk U a) := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨C, le_trans (b := starMk U b) ?_ ((le_abs_self _).trans hC)⟩
    rw [Germ.abs_def]
    exact h.mono fun _ hi => hi.1
  have hl := (tendsto_st hb).sub (tendsto_st hd)
  exact ⟨ha, le_of_tendsto_of_tendsto ((tendsto_st ha).sub (tendsto_st hc)).abs hl
    (h.mono fun _ hi => hi.2.1),
    le_of_tendsto_of_tendsto hl (tendsto_st ht) (h.mono fun _ hi => hi.2.2.1),
    ge_of_tendsto (tendsto_st hr) (h.mono fun _ hi => hi.2.2.2.1),
    le_of_tendsto_of_tendsto (tendsto_st hr) (tendsto_const_nhds.mul hl)
      (h.mono fun _ hi => hi.2.2.2.2)⟩

private theorem estimates [Nonempty X] (H : InternalSet U X) (w F : InternalFun U X ℝ)
    (hh : Hyperfinite H) (hw : ∀ x ∈ realize H, 0 ≤ evalFun w x)
    (hf : IsFiniteReal (absMass H w F)) (m k : ℕ) (hk : 2*m ≤ k)
    (hc : IsFiniteReal (hfSum H (w * cut F m)))
    (hd : IsFiniteReal (hfSum H (w * truncAbs F m))) :
    let D := st (absMass H w F) - st (hfSum H (w * truncAbs F m))
    IsFiniteReal (hfSum H (w * F)) ∧
    |st (hfSum H (w * F)) - st (hfSum H (w * cut F m))| ≤ D ∧
    D ≤ st (tailMass H w F m) ∧ 0 ≤ st (tailMass H w F k) ∧
    st (tailMass H w F k) ≤ 2 * D := by
  have ht := tailFinite H w F hh hw hf
  obtain ⟨A,rfl⟩ := representative U _ H
  obtain ⟨g,rfl⟩ := representative U _ w
  obtain ⟨f,rfl⟩ := representative U _ F
  have pos : ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ A i, 0 ≤ g i x := by
    apply (inclusion U X A (fun i => {x | 0 ≤ g i x})).mp
    intro x hx
    obtain ⟨y,rfl⟩ := representative U _ x
    exact hw _ hx
  let T (n : ℕ) (i : ℕ) := (finitePart {x | x ∈ A i ∧ (n : ℝ) < |f i x|}).sum
    (fun x => g i x * |f i x|)
  refine pass_estimates (U := U)
    (fun i => (finitePart (A i)).sum fun x => g i x * f i x)
    (fun i => (finitePart (A i)).sum fun x => g i x * |f i x|)
    (fun i => (finitePart (A i)).sum fun x => g i x * clip m (f i x))
    (fun i => (finitePart (A i)).sum fun x => g i x * min |f i x| (m : ℝ))
    (T m) (T k) hf hc hd (ht m) (ht k) ?_
  filter_upwards [(Hyperfinite.finite_iff U A).mp hh, pos] with i hi hp
  exact finite_estimates (A i) hi (g i) (f i) hp m k hk

private theorem limit_argument {a b x y : ℝ} {c d t : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 y))
    (h : ∀ n k : ℕ, 2*(n+1) ≤ k+1 →
      |a - c n| ≤ b - d n ∧ b - d n ≤ t n ∧ 0 ≤ t k ∧ t k ≤ 2 * (b - d n)) :
    (Tendsto t atTop (𝓝 0) → x = a ∧ y = b) ∧
    (y = b → Tendsto t atTop (𝓝 0)) := by
  have hl := (tendsto_const_nhds (x := b)).sub hd
  constructor
  · intro ht
    have h₁ : |a - x| ≤ b - y :=
      le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hc).abs) hl
        (Eventually.of_forall fun n => (h n (2*(n+1)) (Nat.le_succ _)).1)
    have h₂ : b - y ≤ 0 := le_of_tendsto_of_tendsto hl ht
      (Eventually.of_forall fun n => (h n (2*(n+1)) (Nat.le_succ _)).2.1)
    exact ⟨(sub_eq_zero.mp (abs_nonpos_iff.mp (h₁.trans h₂))).symm,
      le_antisymm (sub_nonneg.mp ((abs_nonneg _).trans h₁)) (sub_nonpos.mp h₂)⟩
  · rintro rfl
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_const_nhds (x := (2 : ℝ))).mul hl |>.eventually
      (gt_mem_nhds (show 2 * (y - y) < ε by simpa using hε))).exists
    filter_upwards [eventually_ge_atTop (2*(n+1))] with k hk
    obtain ⟨_,_,hp,hu⟩ := h n k (hk.trans (Nat.le_succ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
    exact hu.trans_lt hn

private theorem integral_limit {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (g : ℕ → ℝ → ℝ)
    (hi : ∀ n, Integrable (fun x => g n (f x)) μ)
    (hb : ∀ n t, |g n t| ≤ |t|)
    (he : ∀ n t, |t| ≤ ((n+1 : ℕ) : ℝ) → g n t = t) :
    Tendsto (fun n => ∫ x, g n (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun n => (hi n).aestronglyMeasurable) hf.abs
  · exact fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb n _
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨k,hk⟩ := exists_nat_gt |f x|
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (he n _ (hk.le.trans (Nat.cast_le.mpr (hn.trans (Nat.le_succ n))))).symm

theorem standardPartIntegral : Expected.standardPartIntegral.{u} := by
  intro U X _ H w F hh hw ht hf M hfamily hmap ν agree
  let : MeasurableSpace (realize H) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  let f := standardPartOn H F
  obtain ⟨_, _, hnull, _⟩ := loebMeasurability H w F hh hw ht hf M hfamily hmap ν agree
  have hfin : ∀ᵐ x : realize H ∂ν.completion, IsFiniteReal (evalFun F x.val) :=
    ae_iff.mpr hnull
  obtain ⟨trunc, hi, hb⟩ := hyperfiniteBound H w F hh hw ht hf M hfamily hmap ν agree
  have signed (m : ℕ) :
      IsFiniteReal (hfSum H (w * cut F m)) ∧
      Integrable (fun x => clip m (f x)) ν.completion ∧
      (∫ x, clip m (f x) ∂ν.completion) = st (hfSum H (w * cut F m)) := by
    obtain ⟨hs, hg, he⟩ := boundedSum H w (cut F m) hh hw ht m
      (fun x _ => (cut_eval F m x).1) M hfamily hmap ν agree
    have eq : standardPartOn H (cut F m) =ᵐ[ν.completion] (fun x => clip m (f x)) := by
      filter_upwards [hfin] with x hx
      have hc : IsFiniteReal (evalFun (cut F m) x.val) := ⟨m, (cut_eval F m _).1⟩
      change IsFiniteReal (evalFun F x.val) at hx
      simp only [f, standardPartOn, ite_eq_left hx, ite_eq_left hc]
      exact (cut_eval F m _).2 hx
    exact ⟨hs, hg.congr eq, (integral_congr_ae eq.symm).trans he⟩
  have hc := integral_limit hi (fun n => clip (n+1)) (fun n => (signed _).2.1)
    (fun n t => (clip_bounds _ _).2.1) (by
      intro n t h
      rw [clip, min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1])
  have hd := integral_limit hi.abs (fun n t => min t ((n+1 : ℕ) : ℝ))
    (fun n => (trunc _ (Nat.succ_pos n)).2.1) (by
      intro n t
      exact abs_le.mpr ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans
        (Nat.cast_nonneg _)), (min_le_left _ _).trans (le_abs_self _)⟩)
    (fun _ _ h => min_eq_left ((le_abs_self _).trans h))
  have est (n k : ℕ) (hk : 2*(n+1) ≤ k+1) :=
    estimates H w F hh hw hf (n+1) (k+1) hk (signed _).1 (trunc _ (Nat.succ_pos n)).1
  have hd' : Tendsto (fun n : ℕ => st (hfSum H (w * truncAbs F (n+1)))) atTop
      (𝓝 (∫ x, |f x| ∂ν.completion)) :=
    hd.congr' (Eventually.of_forall fun n => (trunc _ (Nat.succ_pos n)).2.2.1)
  have hc' : Tendsto (fun n : ℕ => st (hfSum H (w * cut F (n+1)))) atTop
      (𝓝 (∫ x, f x ∂ν.completion)) :=
    hc.congr' (Eventually.of_forall fun n => (signed (n+1)).2.2)
  obtain ⟨forward, backward⟩ := limit_argument
    (a := st (hfSum H (w * F))) (b := st (absMass H w F))
    (t := fun n => st (tailMass H w F (n+1))) hc' hd' (fun n k hk => (est n k hk).2)
  exact ⟨hfin, hi, hb, (est 0 1 (by decide)).1, fun h => (forward h.2).1,
    fun h => (forward h.2).2, fun he => ⟨hf, backward he⟩⟩

end
end JointAnalysis.Loeb
