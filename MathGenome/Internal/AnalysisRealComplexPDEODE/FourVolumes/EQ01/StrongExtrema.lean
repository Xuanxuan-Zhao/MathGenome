import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.StrongExtrema
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Gaussian
import MathGenome.Internal.LinearPDE.P201.Heat.CubeDirichletKernel
import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
open Set Filter P201Specs P201Specs.Heat
open scoped ContDiff Topology
namespace FourVolumes.EQ01.StrongExtrema

theorem componentMaximum : Spec.componentMaximum := by
  intro n hn Ω hΩ T u hc hu x₀ hx t₀ ht hm x hx' t ht'
  have hs := connectedComponentIn_subset Ω x₀
  exact P201.Heat.strongMaximum n hn _ hΩ.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hx) T (ht.1.trans_le ht.2) u
    (hc.mono (prod_mono hs Subset.rfl))
    (P201.Heat.IsClassicalCaloricOn.mono hu (prod_mono hs Subset.rfl))
    _ (fun z hz => hm z ⟨hs hz.1,hz.2⟩) x₀ (mem_connectedComponentIn hx)
    t₀ ht.1 ht.2 rfl x hx' t ht'.1 ht'.2

variable {n : ℕ}

private lemma shifted (f : Space n → ℝ) (y : Space n) (l : List (Fin n)) :
    P102.U4.partialWord (fun x => -f (x-y)) l =
      fun x => -P102.U4.partialWord f l (x-y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [P102.U4.partialWord, ih, fderiv_fun_neg, fderiv_comp_sub,
      neg_apply]

private lemma lapShift (f : Space n → ℝ) (x y : Space n) :
    laplacian (fun w => -f (w-y)) x = -laplacian f (x-y) := by
  unfold laplacian
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (shifted f y (({i,i} : Multiset (Fin n)).sort (· ≤ ·))) x

private lemma lapZero (x : Space n) : laplacian (fun _ => (0 : ℝ)) x = 0 := by
  have h (l : List (Fin n)) : P102.U4.partialWord (fun _ : Space n => (0 : ℝ)) l = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => funext z; simp [P102.U4.partialWord, ih]
  exact Finset.sum_eq_zero fun i _ =>
    congrFun (h (({i,i} : Multiset (Fin n)).sort (· ≤ ·))) x

theorem sharpness : Spec.sharpness := by
  intro n hn Ω hΩ hb T a _ _
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb.closure
  obtain ⟨y,hy⟩ := NormedSpace.exists_lt_norm ℝ (Space n) R
  have hout : y ∉ closure Ω := fun h => hy.not_ge (hR y h)
  refine ⟨y,hout,?_⟩
  let u := fun z : SpaceTime n => -causalKernel n (z.1-y,z.2-a)
  have smooth (x : Space n) (hx : x ∈ Ω) (t : ℝ) : ContDiffAt ℝ ∞ u (x,t) := by
    have hxy : x-y ≠ 0 := sub_ne_zero.mpr (fun e => hout (e ▸ subset_closure hx))
    exact ((P201.Heat.causalKernel_contDiffAt_spatial_nonzero n (x-y,t-a) hxy).comp
      (x,t) ((contDiffAt_fst.sub contDiffAt_const).prodMk
        (contDiffAt_snd.sub contDiffAt_const))).neg
  have hs : ContDiffOn ℝ ∞ u (Ω ×ˢ univ) :=
    fun z hz => (smooth z.1 hz.1 z.2).contDiffWithinAt
  have past (x : Space n) (t : ℝ) (ht : t ≤ a) : u (x,t) = 0 := by
    simp [u, causalKernel, ht.not_gt]
  have future (x : Space n) (t : ℝ) (ht : a < t) :
      u (x,t) = -gaussianKernel n (t-a) (x-y) := by
    simp [u, causalKernel, ht]
  refine ⟨hs, P201.Heat.Cube.classicalCaloricOn_of_contDiffOn
    (hΩ.prod isOpen_univ) hs ?_, ?_, fun x _ => past x, ?_⟩
  · rintro ⟨x,t⟩ hz
    change deriv (fun s => u (x,s)) t = laplacian (fun w => u (w,t)) x
    rcases le_or_gt t a with ht|ht
    · rw [show (fun w => u (w,t)) = fun _ => 0 from funext fun w => past w t ht, lapZero]
      have hd : DifferentiableAt ℝ (fun s => u (x,s)) t :=
        ((smooth x hz.1 t).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)
      have hd0 : HasDerivWithinAt (fun s => u (x,s)) 0 (Iic t) t :=
        (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
          (fun s h => past x s (le_trans h ht)) (past x t ht)
      rw [← hd.derivWithin (uniqueDiffWithinAt_Iic t), hd0.derivWithin (uniqueDiffWithinAt_Iic t)]
    · have he : (fun s => u (x,s)) =ᶠ[𝓝 t]
          -(fun s => gaussianKernel n (s-a) (x-y)) :=
        (eventually_gt_nhds ht).mono fun s h => future x s h
      rw [he.deriv_eq, deriv.neg, deriv_comp_sub_const (fun r => gaussianKernel n r (x-y)),
        show (fun w => u (w,t)) = fun w => -gaussianKernel n (t-a) (w-y) from
          funext fun w => future w t ht, lapShift,
        P201.Heat.gaussianHeatEquation n hn _ (sub_pos.mpr ht)]
  · intro x hx k
    have hc := (smooth x hx a).continuousAt_iteratedFDeriv (k := k) (by simp)
    have hl := hc.tendsto.comp
      (tendsto_const_nhds (x := x) |>.prodMk_nhds (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio a) (a := a))))
    apply tendsto_nhds_unique hl
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have he : u =ᶠ[𝓝 (x,t)] (fun _ => 0) := by
      filter_upwards [continuous_snd.continuousAt.eventually_lt_const
        (show (x,t).2 < a from ht)] with z hz
      exact past z.1 z.2 hz.le
    simpa using (he.iteratedFDeriv ℝ k).eq_of_nhds.symm
  · intro x _ t ht
    change u (x,t) < 0
    rw [future x t ht.1, neg_lt_zero]
    unfold gaussianKernel
    have := sub_pos.mpr ht.1
    positivity

end FourVolumes.EQ01.StrongExtrema
