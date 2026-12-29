import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EnergyTransport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set Topology
namespace JointExpansions.AN14
open Painleve

open private moveCenter from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains

private theorem removePole {f l j : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicAt f x) (hl : AnalyticAt ℂ l x) (hj : AnalyticAt ℂ j x)
    (he : ∀ᶠ z in 𝓝[≠] x, deriv f z = l z * f z + j z) :
    ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[𝓝[≠] x] g ∧ deriv g x = l x * g x + j x := by
  have hn : 0 ≤ meromorphicOrderAt f x := by
    by_contra! h
    obtain ⟨n, en⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
    have nz : n ≠ 0 := by
      rintro rfl
      simp [← en] at h
    have lb : meromorphicOrderAt f x ≤ meromorphicOrderAt (deriv f) x := by
      rw [meromorphicOrderAt_congr (show deriv f =ᶠ[𝓝[≠] x] l * f + j from he)]
      refine le_trans (le_min ?_ (h.le.trans hj.meromorphicOrderAt_nonneg))
        (meromorphicOrderAt_add (hl.meromorphicAt.mul hf) hj.meromorphicAt)
      rw [meromorphicOrderAt_mul hl.meromorphicAt hf]
      exact le_add_of_nonneg_left hl.meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr nz) en.symm, ← en,
      WithTop.coe_le_coe] at lb
    omega
  obtain ⟨g, hg, eg⟩ := hf.meromorphicOrderAt_nonneg_iff.mp hn
  refine ⟨g, hg, eg, ?_⟩
  suffices deriv g =ᶠ[𝓝 x] (fun z => l z * g z + j z) from this.eq_of_nhds
  apply (hg.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    ((hl.continuousAt.mul hg.continuousAt).add hj.continuousAt)).mp
  filter_upwards [he, eg, (eventually_nhdsWithin_iff.mp eg).eventually_nhds.filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz ez hez hne
  have eq : f =ᶠ[𝓝 z] g := by
    filter_upwards [hez, isOpen_compl_singleton.mem_nhds hne] with w hw h using hw h
  exact eq.deriv_eq.symm.trans (hz.trans (by rw [ez]; rfl))

private theorem along {f : ℂ → ℂ → ℂ} {x : ℂ} {y : ℂ → ℂ}
    (hf : DifferentiableAt ℂ (Function.uncurry f) (x, y x))
    (hy : HasDerivAt y (deriv y x) x) :
    DifferentiableAt ℂ (fun t => f t (y x)) x ∧
    HasDerivAt (fun t => f t (y t))
      (deriv (fun t => f t (y x)) x + deriv (f x) (y x) * deriv y x) x := by
  let d := fderiv ℂ (Function.uncurry f) (x, y x)
  have h₁ : HasDerivAt (fun t => f t (y x)) (d (1,0)) x :=
    hf.hasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (l' := d) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (y x)))
  have h₂ : HasDerivAt (f x) (d (0,1)) (y x) :=
    hf.hasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (l' := d) (y x) ((hasDerivAt_const (y x) x).prodMk (hasDerivAt_id' (y x)))
  refine ⟨h₁.differentiableAt, ?_⟩
  rw [h₁.deriv, h₂.deriv, mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
  simpa using (show HasDerivAt (fun t => f t (y t)) (d (1, deriv y x)) x from
    hf.hasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) (l' := d) x ((hasDerivAt_id' x).prodMk hy))

set_option maxHeartbeats 1500000 in
private theorem regularCoeffs {e : EnergyRow} {x y : ℂ} (p : Parameters)
    (h : e.regular x y) :
    e.m x y ≠ 0 ∧ DifferentiableAt ℂ (Function.uncurry e.m) (x,y) ∧
    DifferentiableAt ℂ (Function.uncurry e.n) (x,y) ∧
    DifferentiableAt ℂ (Function.uncurry (e.c p)) (x,y) := by
  change e.m x y ≠ 0 ∧ DifferentiableAt ℂ (fun z : ℂ × ℂ => e.m z.1 z.2) (x,y) ∧
    DifferentiableAt ℂ (fun z : ℂ × ℂ => e.n z.1 z.2) (x,y) ∧
    DifferentiableAt ℂ (fun z : ℂ × ℂ => e.c p z.1 z.2) (x,y)
  cases e <;>
    simp [EnergyRow.regular, EnergyRow.admissibleBase, ordinary, base, exceptional,
      EnergyRow.reference, EnergyRow.equation, EnergyRow.m, EnergyRow.n, EnergyRow.c] at h ⊢ <;>
    (repeat' apply And.intro) <;>
    first | (solve | fun_prop (disch := try simp [sub_eq_zero, add_eq_zero_iff_eq_neg] <;> grind))
          | grind

theorem energyDerivative : Expected.energyDerivative := by
  intro e p P y x sol reg cancel diff prim
  obtain ⟨hm,dm,dn,dc⟩ := regularCoeffs p reg
  have hy := sol.1.differentiableAt.hasDerivAt
  have hz := sol.1.deriv.differentiableAt.hasDerivAt
  rw [sol.2.self_of_nhds.2] at hz
  obtain ⟨dp, hp⟩ := along diff hy
  rw [prim.deriv] at hp
  refine ⟨reg, prim, dp, ?_⟩
  have hd := (((((along dm hy).2.mul (hz.pow 2)).add ((along dn hy).2.mul hz)).add
    (along dc hy).2).sub hp)
  convert hd using 1 <;> try rfl
  unfold EnergyRow.corrected EnergyRow.E EnergyRow.J EnergyRow.R EnergyRow.D rhs
  rw [show deriv (e.m x) (y x) = _ from eq_neg_of_add_eq_zero_left cancel]
  unfold EnergyRow.L
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  field_simp
  ring

private theorem growth {a b K : ℝ} {γ v : ℝ → ℂ} (hab : a ≤ b)
    (hbv : BoundedVariationOn γ (Icc a b)) (hk : 0 ≤ K)
    (h : ∀ t : Icc a b, ∃ S ∈ 𝓝 t, ∀ u ∈ S, ∀ w ∈ S,
      ‖v w‖ + 1 ≤ (‖v u‖ + 1) * Real.exp (K * dist (γ w) (γ u))) :
    ‖v b‖ + 1 ≤ (‖v a‖ + 1) * Real.exp (K * (eVariationOn γ (Icc a b)).toReal) := by
  choose S hs hS using h
  obtain ⟨t, ht, mono, ⟨m, hm⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab (c := fun i => interior (S i))
      (fun _ => isOpen_interior) (fun i _ => mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (hs i)⟩)
  suffices ∀ n, ‖v (t n)‖ + 1 ≤ (‖v a‖ + 1) *
      Real.exp (K * (eVariationOn γ (Icc a (t n : ℝ))).toReal) by
    simpa only [hm m le_rfl] using this m
  intro n
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    obtain ⟨i, hi⟩ := sub n
    have le : (t n : ℝ) ≤ t (n+1) := mono (Nat.le_succ n)
    have step := hS i _ (interior_subset (hi (left_mem_Icc.mpr le)))
      _ (interior_subset (hi (right_mem_Icc.mpr le)))
    have h₁ := hbv.mono (Icc_subset_Icc le_rfl (t n).property.2)
    have h₂ := hbv.mono (Icc_subset_Icc (t n).property.1 (t (n+1)).property.2)
    have add := eVariationOn.Icc_add_Icc γ (t n).property.1 le (mem_univ _)
    simp only [univ_inter] at add
    rw [← add, ENNReal.toReal_add h₁ h₂, mul_add, Real.exp_add, ← mul_assoc]
    exact step.trans (mul_le_mul ih (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (h₂.dist_le (right_mem_Icc.mpr le) (left_mem_Icc.mpr le)) hk))
      (Real.exp_pos _).le (by positivity))

theorem energyTransport : Expected.energyTransport := by
  intro s γ U L J M hu hl hj he
  let v := fun t => limUnder (𝓝[≠] (γ t)) (U t)
  have ext : ∀ t ∈ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (γ t) ∧ U t =ᶠ[𝓝[≠] (γ t)] g ∧
      deriv g (γ t) = L t (γ t) * g (γ t) + J t (γ t) :=
    fun t ht => removePole (hu.2 t ht).1 (hl.2 t ht).1 (hj.2 t ht).1 (he t ht).2.2
  have val : ∀ t (g : ℂ → ℂ), AnalyticAt ℂ g (γ t) → U t =ᶠ[𝓝[≠] (γ t)] g →
      v t = g (γ t) := fun t g hg eg =>
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' eg.symm).limUnder_eq
  refine ⟨v, ?_, ?_⟩
  · intro t ht
    obtain ⟨g,hg,eg,-⟩ := ext t ht
    rw [val t g hg eg]
    exact (sphericalFinite (hu.2 t ht).1).mpr
      ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' eg.symm)
  intro a b hab hs hb
  let d := (eVariationOn γ (Icc a b)).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hm := (norm_nonneg _).trans (he a (hs (left_mem_Icc.mpr hab))).1
  have main : ‖v b‖ + 1 ≤ (‖v a‖ + 1) * Real.exp (M * d) := by
    have cont : ContinuousAt (fun k : ℝ => (‖v a‖ + 1) * Real.exp (k * d)) M := by fun_prop
    apply ge_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi M)))
    filter_upwards [self_mem_nhdsWithin] with K hK
    change M < K at hK
    apply growth hab hb (hm.trans hK.le)
    intro t
    have ht := hs t.property
    obtain ⟨g,hg,eg,de⟩ := ext t ht
    obtain ⟨hL,hJ,-⟩ := he t ht
    have lt : ‖deriv g (γ t)‖ < K * (‖g (γ t)‖ + 1) := by
      rw [de]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul]
      apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hK (by positivity : 0 < ‖g (γ t)‖ + 1))
      rw [mul_add, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hJ
    obtain ⟨c, hc, hc'⟩ := exists_between lt
    let C : NNReal := ⟨c, (norm_nonneg _).trans hc.le⟩
    obtain ⟨B,hB,lip⟩ := hg.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt
      C (by rw [ContinuousLinearMap.nnnorm_toSpanSingleton]; exact hc)
    have tend : Tendsto (fun u : Icc a b => γ u) (𝓝 t) (𝓝 (γ t)) :=
      (continuousOn_iff_continuous_restrict.mp (hu.1.mono hs)).continuousAt
    have near : ∀ᶠ u : Icc a b in 𝓝 t, γ u ∈ B ∧ v u = g (γ u) ∧
        c < K * (‖g (γ u)‖ + 1) := by
      have hcN : ∀ᶠ z in 𝓝 (γ t), c < K * (‖g z‖ + 1) :=
        (continuousAt_const.mul (hg.continuousAt.norm.add continuousAt_const)).eventually
          (eventually_gt_nhds hc')
      have eq := (hu.2 t ht).2.filter_mono (nhdsWithin_mono _ hs)
      filter_upwards [tend.eventually hB, tend.eventually hg.eventually_analyticAt,
        tend.eventually (moveCenter (P := fun z => U t z = g z) eg),
        tend.eventually hcN, (tendsto_nhdsWithin_iff.mpr
          ⟨continuous_subtype_val.continuousAt, Eventually.of_forall (fun u : Icc a b => u.property)⟩).eventually eq]
        with u huB gu eu cu uu
      exact ⟨huB, val u g gu (uu.symm.trans eu), cu⟩
    refine ⟨_, near, ?_⟩
    rintro u ⟨ub,uv,uc⟩ w ⟨wb,wv,-⟩
    rw [uv,wv]
    have step := (lip.dist_le_mul _ wb _ ub).trans
      (mul_le_mul_of_nonneg_right uc.le dist_nonneg)
    have dif := (norm_sub_norm_le (g (γ w)) (g (γ u))).trans (by rw [← dist_eq_norm]; exact step :
      ‖g (γ w) - g (γ u)‖ ≤ K * (‖g (γ u)‖ + 1) * dist (γ w) (γ u))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    linarith only [dif]
  have q := Real.add_one_le_exp (-(M*d))
  have r := mul_le_mul_of_nonneg_right q (Real.exp_pos (M*d)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at r
  dsimp only
  change ‖v b‖ ≤ (‖v a‖ + M * d) * Real.exp (M * d)
  linarith only [main, r]
end JointExpansions.AN14
