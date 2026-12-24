import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLocalPeriods
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Set Filter
open scoped Topology

namespace YeChenII

private theorem eq_fract_of_local_period {g : ℝ → ℂ} {ε x : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hx : x ∈ Ioo (-ε) (1 + ε))
    (hstep : ∀ t ∈ Ioo (-ε) (1 + ε), t + 1 ∈ Ioo (-ε) (1 + ε) →
      g (t + 1) = g t) :
    g (Int.fract x) = g x := by
  have hl := hx.1
  have hr := hx.2
  by_cases hneg : x < 0
  · have hfloor : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr (by
      constructor <;> norm_num <;> linarith)
    have hfract : Int.fract x = x + 1 := by simp [Int.fract, hfloor, sub_neg_eq_add]
    rw [hfract]
    exact hstep x hx ⟨by linarith, by linarith⟩
  by_cases hsmall : x < 1
  · have hfloor : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨le_of_not_gt hneg, hsmall⟩
    simp [Int.fract, hfloor]
  · have hfloor : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr (by
      constructor
      · simpa using le_of_not_gt hsmall
      · norm_num
        linarith)
    have hfract : Int.fract x + 1 = x := by simp [Int.fract, hfloor]
    have ht : Int.fract x ∈ Ioo (-ε) (1 + ε) :=
      ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
    have ht' : Int.fract x + 1 ∈ Ioo (-ε) (1 + ε) := hfract.symm ▸ hx
    simpa only [hfract] using (hstep (Int.fract x) ht ht').symm

theorem eqOn_const_of_local_periods :
    RtLocalPeriodsSpec.eqOn_const_of_local_periods_type := by
  classical
  intro U f ξ A B ε hU hf hind hε hε' P hPU hA hB
  let b := basisOfLinearIndependentOfCardEqFinrank hind
    (by simp [Complex.finrank_real_complex])
  let e : ℂ ≃L[ℝ] (Fin 2 → ℝ) := b.equivFun.toContinuousLinearEquiv
  let p (u v : ℝ) := ξ + u • A + v • B
  have hp (u v : ℝ) : ξ + e.symm ![u, v] = p u v := by
    have hb : ⇑b = ![A, B] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    change ξ + b.equivFun.symm ![u, v] = p u v
    simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, hb, p, add_assoc]
  let J := Ioo (-ε) (1 + ε)
  have hpP {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) : p u v ∈ P :=
    ⟨u, v, hu, hv, rfl⟩
  have hcoord (u v : ℝ) : e (p u v - ξ) = ![u, v] := by
    rw [← hp, add_sub_cancel_left, e.apply_symm_apply]
  have hcoords (z : ℂ) : p (e (z - ξ) 0) (e (z - ξ) 1) = z := by
    have hvec (x : Fin 2 → ℝ) : ![x 0, x 1] = x := by
      funext i
      fin_cases i <;> rfl
    rw [← hp, hvec, e.symm_apply_apply, add_sub_cancel]
  have hP : P = (fun z => e (z - ξ) 0) ⁻¹' J ∩ (fun z => e (z - ξ) 1) ⁻¹' J := by
    ext z
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      change e (p u v - ξ) 0 ∈ J ∧ e (p u v - ξ) 1 ∈ J
      rw [hcoord]
      exact ⟨hu, hv⟩
    · rintro ⟨hu, hv⟩
      exact ⟨_, _, hu, hv, (hcoords z).symm⟩
  have hPopen : IsOpen P := by
    rw [hP]
    exact (isOpen_Ioo.preimage ((continuous_apply 0).comp
      (e.continuous.comp (continuous_id.sub continuous_const)))).inter
      (isOpen_Ioo.preimage ((continuous_apply 1).comp
        (e.continuous.comp (continuous_id.sub continuous_const))))
  have hfracJ (x : ℝ) : Int.fract x ∈ J :=
    ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
  have hnormalize {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) :
      f (p (Int.fract u) (Int.fract v)) = f (p u v) := by
    have stepA (t : ℝ) : p (t + 1) (Int.fract v) = p t (Int.fract v) + A := by
      simp only [p, add_smul, one_smul]
      abel
    have stepB (t : ℝ) : p u (t + 1) = p u t + B := by
      simp only [p, add_smul, one_smul, add_assoc]
    calc
      f (p (Int.fract u) (Int.fract v)) = f (p u (Int.fract v)) := by
        refine eq_fract_of_local_period (g := fun t => f (p t (Int.fract v))) hε (by linarith) hu ?_
        intro t ht ht'
        rw [stepA]
        exact hA _ (hpP ht (hfracJ v)) (stepA t ▸ hpP ht' (hfracJ v))
      _ = f (p u v) := by
        refine eq_fract_of_local_period (g := fun t => f (p u t)) hε (by linarith) hv ?_
        intro t ht ht'
        rw [stepB]
        exact hB _ (hpP hu ht) (stepB t ▸ hpP hu ht')
  let G (z : ℂ) := f (p (Int.fract (e (z - ξ) 0)) (Int.fract (e (z - ξ) 1)))
  have hG : EqOn G f P := by
    rintro z ⟨u, v, hu, hv, rfl⟩
    change f (p (Int.fract (e (p u v - ξ) 0)) (Int.fract (e (p u v - ξ) 1))) =
      f (p u v)
    rw [hcoord]
    exact hnormalize hu hv
  -- Integer shifts leave the fractional coordinates unchanged.
  let shift (n : Fin 2 → ℤ) := e.symm (fun i => (n i : ℝ))
  have hshift (w : ℂ) (n : Fin 2 → ℤ) (i : Fin 2) :
      e (w + shift n - ξ) i = e (w - ξ) i + (n i : ℝ) := by
    rw [add_sub_right_comm, map_add]
    change _ + e (shift n) i = _
    simp [shift]
  have hperiod (w : ℂ) (n : Fin 2 → ℤ) : G (w + shift n) = G w := by
    simp only [G, hshift, Int.fract_add_intCast]
  have hGdiff : Differentiable ℂ G := by
    intro z
    let n (i : Fin 2) := ⌊e (z - ξ) i⌋
    let d := shift n
    have hzd : z - d + d = z := sub_add_cancel z d
    have hlocal (i : Fin 2) : e (z - d - ξ) i = Int.fract (e (z - ξ) i) := by
      have he := hshift (z - d) n i
      change e (z - d + d - ξ) i = _ at he
      rw [hzd] at he
      exact (sub_eq_of_eq_add he).symm
    have hzP : z - d ∈ P := by
      rw [hP]
      change e (z - d - ξ) 0 ∈ J ∧ e (z - d - ξ) 1 ∈ J
      simp only [hlocal]
      exact ⟨hfracJ _, hfracJ _⟩
    have hnb : ∀ᶠ w in 𝓝 z, w - d ∈ P :=
      ((hPopen.preimage (continuous_id.sub continuous_const)).mem_nhds hzP)
    have hagree : G =ᶠ[𝓝 z] (fun w => f (w - d)) := by
      filter_upwards [hnb] with w hw
      have he := (hperiod (w - d) n).trans (hG hw)
      change G (w - d + d) = _ at he
      simpa only [sub_add_cancel] using he
    exact hagree.differentiableAt_iff.mpr
      ((hf.2 _ (hPU hzP)).comp z (differentiableAt_id.sub_const d))
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let q (uv : ℝ × ℝ) := p uv.1 uv.2
  have hq : Continuous q :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hKP : q '' K ⊆ P := by
    rintro z ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hpP ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcont : ContinuousOn f (q '' K) :=
    fun z hz => (hf.2 z (hPU (hKP hz))).continuousAt.continuousWithinAt
  have hcompact : IsCompact (f '' (q '' K)) :=
    ((isCompact_Icc.prod isCompact_Icc).image hq).image_of_continuousOn hcont
  have hbound : Bornology.IsBounded (range G) := by
    apply hcompact.isBounded.subset
    rintro _ ⟨z, rfl⟩
    refine ⟨_, ⟨(Int.fract (e (z - ξ) 0), Int.fract (e (z - ξ) 1)), ?_, rfl⟩, rfl⟩
    exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  have hξP : ξ ∈ P := by
    have hz : (0 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
    simpa [p] using hpP hz hz
  have hc : EqOn f (fun _ => f ξ) P := by
    intro z hz
    exact (hG hz).symm.trans ((hGdiff.apply_eq_apply_of_bounded hbound z ξ).trans (hG hξP))
  have han : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf.2 z hz).differentiableWithinAt).analyticOnNhd hU.2.1
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU.2.2 (hPU hξP)
    (mem_of_superset (hPopen.mem_nhds hξP) fun _ hz => hc hz)

end YeChenII
