import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.OrderForward
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.OrderForward

variable {n : ℕ}
local notation "V" m:max => EuclideanSpace ℝ (Fin m)

variable {T I J : Set ℝ} {U : Set (ℝ × V n)} {f : ℝ → V n → V n}
  {u v du dv : ℝ → V n} {s t : ℝ}

private theorem firstContact (hq : QuasimonotoneField U f)
    (hu : GraphIn U (Icc s t) u) (hv : GraphIn U (Icc s t) v)
    (hu' : ∀ r ∈ Icc s t, HasDerivWithinAt u (du r) (Icc s t) r)
    (hv' : ∀ r ∈ Icc s t, HasDerivWithinAt v (dv r) (Icc s t) r)
    (hst : s ≤ t) (h0 : ComponentLT (u s) (v s))
    (hp : ∀ r ∈ Icc s t, ComponentLT (du r - f r (u r)) (dv r - f r (v r))) :
    ComponentLT (u t) (v t) := by
  have coord {w dw : ℝ → V n}
      (h : ∀ r ∈ Icc s t, HasDerivWithinAt w (dw r) (Icc s t) r)
      (i : Fin n) (r) (hr : r ∈ Icc s t) :
      HasDerivWithinAt (fun x => w x i) (dw r i) (Icc s t) r :=
    (@EuclideanSpace.proj (Fin n) ℝ _ i).hasFDerivAt.comp_hasDerivWithinAt r (h r hr)
  let B := ⋃ i : Fin n, {x | x ∈ Icc s t ∧ v x i ≤ u x i}
  have hb : IsClosed B := isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.isClosed_le (fun r hr => (coord hv' i r hr).continuousWithinAt)
      (fun r hr => (coord hu' i r hr).continuousWithinAt)
  have hc : IsCompact B := isCompact_Icc.of_isClosed_subset hb
    (iUnion_subset fun _ _ h => h.1)
  intro j
  by_contra! hj
  obtain ⟨r,hr,hmin⟩ := hc.exists_isLeast ⟨t,mem_iUnion.mpr ⟨j,⟨hst,le_rfl⟩,hj⟩⟩
  obtain ⟨i,hr,hi⟩ := mem_iUnion.mp hr
  have hs : s < r := hr.1.lt_of_ne (by rintro rfl; exact (h0 i).not_ge hi)
  have before : ∀ᶠ x in 𝓝[<] r, ComponentLT (u x) (v x) := by
    filter_upwards [Ico_mem_nhdsLT hs] with x hx k
    exact lt_of_not_ge fun h => hx.2.not_ge (hmin (mem_iUnion.mpr
      ⟨k,⟨hx.1,hx.2.le.trans hr.2⟩,h⟩))
  have sub : 𝓝[<] r ≤ 𝓝[Icc s t \ {r}] r := by
    rw [nhdsWithin]
    apply le_inf
    · exact nhdsWithin_le_nhds
    · rw [le_principal_iff]
      filter_upwards [Ico_mem_nhdsLT hs] with x hx
      exact ⟨⟨hx.1,hx.2.le.trans hr.2⟩,hx.2.ne⟩
  have sub' := sub.trans (nhdsWithin_mono r (sdiff_subset (s := Icc s t) (t := {r})))
  have he : ComponentLE (u r) (v r) := fun k =>
    le_of_tendsto_of_tendsto
      ((coord hu' k r hr).continuousWithinAt.tendsto.mono_left sub')
      ((coord hv' k r hr).continuousWithinAt.tendsto.mono_left sub')
      (before.mono fun _ h => (h k).le)
  have eq := (he i).antisymm hi
  have hd : dv r i ≤ du r i := by
    apply le_of_tendsto_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope.mp (coord hv' i r hr)).mono_left sub)
      ((hasDerivWithinAt_iff_tendsto_slope.mp (coord hu' i r hr)).mono_left sub)
    filter_upwards [before,self_mem_nhdsWithin] with x hx hxr
    rw [slope_def_field,slope_def_field,eq]
    exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr (le_of_lt hxr))
      (sub_le_sub (hx i).le le_rfl)
  have hf := hq r _ _ (hu r hr) (hv r hr) he i eq
  exact (hp r hr i).not_ge (sub_le_sub hd hf)

theorem strictForward : OrderForwardSpec.strictForward := by
  intro n T U f I J u v s t _ hq hu hv si sj ti tj st h0 hp
  have a := hu.1.1.out si ti
  have b := hv.1.1.out sj tj
  exact firstContact (du := derivWithin u I) (dv := derivWithin v J) hq
    (fun r hr => hu.2.1 r (a hr)) (fun r hr => hv.2.1 r (b hr))
    (fun r hr => (hu.2.2 r (a hr)).hasDerivWithinAt.mono a)
    (fun r hr => (hv.2.2 r (b hr)).hasDerivWithinAt.mono b) st h0 hp

private theorem tube (hl : LocalStateLipschitzOnTime T U f)
    (hv : GraphIn U (Icc s t) v) (cv : ContinuousOn v (Icc s t)) :
    ∃ d > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Icc s t, ∀ y : V n, dist y (v r) < d →
      (r,y) ∈ U ∧ ‖f r y - f r (v r)‖ ≤ L * ‖y - v r‖ := by
  let P : Set ℝ → Prop := fun S =>
    ∃ d > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ S, ∀ y : V n, dist y (v r) < d →
      (r,y) ∈ U ∧ ‖f r y - f r (v r)‖ ≤ L * ‖y - v r‖
  refine isCompact_Icc.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,0,le_rfl,fun _ h => False.elim h⟩
  · rintro S W hsw ⟨d,hd,L,hL,h⟩
    exact ⟨d,hd,L,hL,fun r hr => h r (hsw hr)⟩
  · rintro S W ⟨d,hd,L,hL,h⟩ ⟨e,he,M,_,g⟩
    refine ⟨min d e,lt_min hd he,max L M,hL.trans (le_max_left _ _),?_⟩
    rintro r (hr|hr) y hy
    · obtain ⟨a,b⟩ := h r hr y (lt_min_iff.mp hy).1
      exact ⟨a,b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
    · obtain ⟨a,b⟩ := g r hr y (lt_min_iff.mp hy).2
      exact ⟨a,b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  intro x hx
  obtain ⟨_,A,hA,B,hB,D,hD,_,inc,L,hL,h⟩ := hl ((x,v x),()) (hv x hx)
  obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp hB
  have sub : Icc s t ⊆ T := fun r hr => (hl ((r,v r),()) (hv r hr)).1
  have near : ∀ᶠ r in 𝓝[Icc s t] x, r ∈ A ∧ dist (v r) (v x) < d/2 :=
    (show ∀ᶠ r in 𝓝[Icc s t] x, r ∈ A from nhdsWithin_mono x sub hA).and
      ((cv x hx).tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hd)))
  refine ⟨_,near,d/2,half_pos hd,L,hL,?_⟩
  rintro r ⟨ha,hb⟩ y hy
  have by' : y ∈ B := ball (show dist y (v x) < d from
    (dist_triangle y (v r) (v x)).trans_lt (by linarith))
  have unit : () ∈ D := mem_of_mem_nhds hD
  exact ⟨inc (a := ((r,y),())) ⟨⟨ha,by'⟩,unit⟩,
    h r ha y by' _ (ball (show dist (v r) (v x) < d from hb.trans (half_lt_self hd))) () unit⟩

theorem weakForward : OrderForwardSpec.weakForward := by
  intro n T U f I J u v s t _ hq hl hu hv si sj ti tj st h0 hp
  have a := hu.1.1.out si ti
  have b := hv.1.1.out sj tj
  obtain ⟨d,hd,L,hL,H⟩ := tube hl (v := v) (s := s) (t := t)
    (fun r hr => hv.2.1 r (b hr)) (hv.2.2.continuousOn.mono b)
  let e : V n := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have he (i : Fin n) : e i = 1 := rfl
  let k := L * ‖e‖ + 1
  have hk : 0 < k := by unfold k; positivity
  intro i
  have lim : Tendsto (fun ε : ℝ => v t i + ε) (𝓝[>] 0) (𝓝 (v t i)) := by
    simpa using (tendsto_const_nhds (x := v t i)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  apply ge_of_tendsto lim
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * ‖e‖ < d := by
    have c : Continuous (fun ε : ℝ => ε * ‖e‖) := by fun_prop
    exact (c.continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (show (0 : ℝ) * ‖e‖ < d by simpa))
  filter_upwards [self_mem_nhdsWithin,small] with ε hε hsmall
  change 0 < ε at hε
  let w := fun r => ε * Real.exp (k * (r - t))
  have pos (r) : 0 < w r := mul_pos hε (Real.exp_pos _)
  have dw (r) : HasDerivAt w (k * w r) r := by
    have h := ((((hasDerivAt_id' r).sub_const t).const_mul k).exp).const_mul ε
    convert h using 1
    unfold w
    ring
  let z := fun r => v r + w r • e
  have hz (r) (hr : r ∈ Icc s t) : (r,z r) ∈ U ∧
      ‖f r (z r) - f r (v r)‖ ≤ L * (w r * ‖e‖) := by
    have norm : ‖z r - v r‖ = w r * ‖e‖ := by
      simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos (pos r)]
    have le : w r ≤ ε := mul_le_of_le_one_right hε.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hr.2)))
    rw [← norm]
    apply H r hr
    rw [dist_eq_norm,norm]
    exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_lt hsmall
  have comp : ComponentLT (u t) (z t) := by
    refine firstContact (du := derivWithin u I)
      (dv := fun r => derivWithin v J r + (k * w r) • e) hq
      (fun r hr => hu.2.1 r (a hr)) (fun r hr => (hz r hr).1)
      (fun r hr => (hu.2.2 r (a hr)).hasDerivWithinAt.mono a)
      (fun r hr => ((hv.2.2 r (b hr)).hasDerivWithinAt.mono b).add
        ((dw r).smul_const e).hasDerivWithinAt) st ?_ ?_
    · intro j
      simp only [z,PiLp.add_apply,PiLp.smul_apply,he,smul_eq_mul,mul_one]
      exact (h0 j).trans_lt (lt_add_of_pos_right _ (pos s))
    intro r hr j
    have bound : f r (z r) j - f r (v r) j ≤ L * (w r * ‖e‖) :=
      (le_abs_self _).trans ((PiLp.norm_apply_le (f r (z r) - f r (v r)) j).trans (hz r hr).2)
    have h := hp r hr j
    simp only [barrierResidual,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,he,
      smul_eq_mul,mul_one] at h ⊢
    unfold k
    linarith only [bound,h,pos r]
  simpa [z,w,he] using (comp i).le

end FourVolumes.EQ02.OrderForward
