import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HeatMax
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201.Elliptic.StrongMaximum

open Set Filter
open scoped Topology
namespace FourVolumes.EQ01.HeatMax
open FourVolumes.EQ01.Spatial

private theorem spatial_sign {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (hm : IsLocalMax f x) (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (h2 : ∀ i : Fin n, DifferentiableAt ℝ (multiPartial f {i}) x) :
    laplacian f x ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  let v := P201Specs.coordinate n i
  let g := fun y => fderiv ℝ f y v
  have hg : DifferentiableAt ℝ g x := by
    simpa only [P102.U4.multiPartial, Multiset.sort_singleton, P102.U4.partialWord] using h2 i
  have he : Multiset.sort ({i,i} : MultiIndex n) (· ≤ ·) = [i,i] := by
    change Multiset.sort (i ::ₘ ({i} : Multiset (Fin n))) (· ≤ ·) = _
    rw [Multiset.sort_cons, Multiset.sort_singleton]
    simp
  change P102.U4.multiPartial f {i,i} x ≤ 0
  rw [P102.U4.multiPartial, he]
  change fderiv ℝ g x v ≤ 0
  have line (r : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add x
  have hz : x + (0 : ℝ) • v = x := by simp
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) :=
    by simpa only [hz] using (line 0).continuousAt.tendsto
  apply P201.Elliptic.second_derivative_nonpos_of_local_max
    (F := fun r : ℝ => f (x + r • v)) (G := fun r : ℝ => g (x + r • v))
  · filter_upwards [ht.eventually hm] with r hr
    simpa only [hz] using hr
  · filter_upwards [ht.eventually hd] with r hr
    exact hr.hasFDerivAt.comp_hasDerivAt r (line r)
  · exact hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line 0) hz.symm

private theorem time_sign {f : ℝ → ℝ} {d s : ℝ} (hs : 0 < s)
    (hd : HasDerivAt f d s) (hm : ∀ r ∈ Icc 0 s, f r ≤ f s) : 0 ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
    with r hr hr0
  change r < s at hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r ⟨le_of_lt hr0, hr.le⟩))
    (sub_nonpos.mpr hr.le)

theorem maximumPrinciple : Spec.maximumPrinciple := by
  intro n Ω T κ M u hb hk hc hp h0 hl t ht x hx
  by_cases hT : 0 < T
  · have before (q : ℝ × Space n)
        (hq : q ∈ Ico 0 T ×ˢ closure (Ω : Set (Space n))) : u q.1 q.2 ≤ M := by
      obtain ⟨b,z⟩ := q
      obtain ⟨⟨hb0,hbT⟩,hz⟩ := hq
      change u b z ≤ M
      have perturb (ε : ℝ) (hε : 0 < ε) : u b z - ε * b ≤ M := by
        let K := Icc 0 b ×ˢ closure (Ω : Set (Space n))
        let v : ℝ × Space n → ℝ := fun p => u p.1 p.2 - ε * p.1
        have sub : K ⊆ Icc 0 T ×ˢ closure (Ω : Set (Space n)) :=
          prod_mono (Icc_subset_Icc_right hbT.le) Subset.rfl
        have cv : ContinuousOn v K :=
          (hc.mono sub).sub (continuousOn_const.mul continuous_fst.continuousOn)
        have ck : IsCompact K := isCompact_Icc.prod hb.isCompact_closure
        have mem : (b,z) ∈ K := ⟨⟨hb0,le_rfl⟩,hz⟩
        obtain ⟨⟨s,y⟩,hsy,hm⟩ := ck.exists_isMaxOn ⟨_,mem⟩ cv
        refine (hm mem).trans ?_
        change u s y - ε * s ≤ M
        have hs : s ∈ Icc 0 b := hsy.1
        have hy : y ∈ closure (Ω : Set (Space n)) := hsy.2
        have hsT : s < T := hs.2.trans_lt hbT
        rcases hs.1.eq_or_lt with h|h
        · subst s
          simpa using h0 y hy
        by_cases hi : y ∈ Ω
        · have st : s ∈ Ioo 0 T := ⟨h,hsT⟩
          obtain ⟨dt,_,d2,pde⟩ := hp s st y hi
          have mx : IsLocalMax (u s) y := by
            filter_upwards [Ω.isOpen.mem_nhds hi] with w hw
            simpa only [sub_le_sub_iff_right] using
              (show u s w - ε * s ≤ u s y - ε * s from
                hm (show (s,w) ∈ K from ⟨hs,subset_closure hw⟩))
          have lap := spatial_sign mx
            ((Ω.isOpen.eventually_mem hi).mono fun w hw => (hp s st w hw).2.1) d2
          have deriv_le := pde.trans (mul_nonpos_of_nonneg_of_nonpos hk.le lap)
          have hd := dt.hasDerivAt.sub ((hasDerivAt_id' s).const_mul ε)
          have hn := time_sign h hd (fun r hr =>
            hm (show (r,y) ∈ K from ⟨⟨hr.1,hr.2.trans hs.2⟩,hy⟩))
          simp only [mul_one] at hn
          exact False.elim (by linarith only [hn,deriv_le,hε])
        · have fy : y ∈ frontier (Ω : Set (Space n)) :=
            ⟨hy,fun hy' => hi (interior_subset hy')⟩
          exact (sub_le_self _ (mul_nonneg hε.le h.le)).trans (hl s ⟨h.le,hsT.le⟩ y fy)
      have lim : Tendsto (fun ε : ℝ => u b z - ε * b) (𝓝[>] 0) (𝓝 (u b z)) := by
        have c : Continuous (fun ε : ℝ => u b z - ε * b) := by fun_prop
        simpa using (c.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact le_of_tendsto lim (eventually_mem_nhdsWithin.mono perturb)
    have cl : closure (Ico 0 T ×ˢ closure (Ω : Set (Space n))) =
        Icc 0 T ×ˢ closure (Ω : Set (Space n)) := by
      rw [closure_prod_eq, closure_Ico hT.ne, closure_closure]
    exact le_on_closure (f := Function.uncurry u) (g := fun _ => M) before
      (cl.symm ▸ hc) continuousOn_const (x := (t,x)) (by rw [cl]; exact ⟨ht,hx⟩)
  · have et : t = 0 := le_antisymm (ht.2.trans (le_of_not_gt hT)) ht.1
    exact et.symm ▸ h0 x hx

end FourVolumes.EQ01.HeatMax
