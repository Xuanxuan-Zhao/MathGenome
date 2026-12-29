import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.OrderForward
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.C06_06

theorem comparison : C06_06Spec.comparison :=
  ⟨OrderForward.strictForward, OrderForward.weakForward⟩

variable {n : ℕ}
local notation "V" m:max => EuclideanSpace ℝ (Fin m)

private lemma right_le {u v : ℝ → ℝ} {a b s : ℝ}
    (hu : HasDerivWithinAt u a (Ioi s) s) (hv : HasDerivWithinAt v b (Ioi s) s)
    (eq : u s = v s) (h : ∀ᶠ r in 𝓝[>] s, u r ≤ v r) : a ≤ b := by
  have sub : 𝓝[>] s ≤ 𝓝[Ioi s \ {s}] s :=
    nhdsWithin_mono _ fun _ hx => ⟨hx, (show s < _ from hx).ne'⟩
  apply le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope.mp hu).mono_left sub)
    ((hasDerivWithinAt_iff_tendsto_slope.mp hv).mono_left sub)
  filter_upwards [h,self_mem_nhdsWithin] with r hr hrs
  rw [slope_def_field,slope_def_field,eq]
  exact div_le_div_of_nonneg_right (sub_le_sub hr le_rfl) (sub_nonneg.mpr (le_of_lt hrs))

theorem necessity : C06_06Spec.necessity := by
  intro n T U f hf sol s y z hy hz hle i eq
  have main (r : ℝ) (hr : ∃ b ∈ T, r < b) (ay : (r,y) ∈ U) (az : (r,z) ∈ U) :
      f r y i ≤ f r z i := by
    obtain ⟨a,ha,u,v,hu,hv,h⟩ := sol r hr y z ay az hle
    have coord {w : ℝ → V n} {x : V n} (hw : ClassicalIVP U f (Icc r a) w r x) :
        HasDerivWithinAt (fun t => w t i) (f r x i) (Ioi r) r := by
      have d := hw.1.2.2.2.2 r hw.2.1
      rw [hw.2.2] at d
      apply (HasDerivWithinAt.Ioi_iff_Ioo ha).mp
      exact (@EuclideanSpace.proj (Fin n) ℝ _ i).hasFDerivAt.comp_hasDerivWithinAt r
        (d.mono Ioo_subset_Icc_self)
    apply right_le (coord hu) (coord hv) (by rw [hu.2.2,hv.2.2,eq])
    filter_upwards [Ioc_mem_nhdsGT ha] with t ht
    exact h t ⟨ht.1.le, ht.2⟩ i
  by_cases hs : ∃ b ∈ T, s < b
  · exact main s hs hy hz
  have st : s ∈ T := (hf.2.1.1 hy).1
  obtain ⟨a,ha,ane⟩ := hf.1.2.exists_ne s
  have lt : a < s := lt_of_le_of_ne (le_of_not_gt fun h => hs ⟨a,ha,h⟩) ane
  have mem : ∀ᶠ r in 𝓝[<] s, r ∈ T := by
    filter_upwards [Ico_mem_nhdsLT lt] with r hr
    exact hf.1.1.out ha st ⟨hr.1,hr.2.le⟩
  have path (x : V n) (hx : (s,x) ∈ U) :
      Tendsto (fun r => (r,x)) (𝓝[<] s) (𝓝[U] (s,x)) := by
    have p : Tendsto (fun r => (r,x)) (𝓝[<] s) (𝓝 (s,x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const))
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ p
      ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (s := T ×ˢ univ) _ p (mem.mono fun _ h => ⟨h,mem_univ _⟩)) (hf.2.1.2 _ hx))
  have lim (x : V n) (hx : (s,x) ∈ U) :
      Tendsto (fun r => f r x i) (𝓝[<] s) (𝓝 (f s x i)) :=
    (@EuclideanSpace.proj (Fin n) ℝ _ i).continuous.continuousAt.tendsto.comp
      ((hf.2.2 _ hx).tendsto.comp (path x hx))
  apply le_of_tendsto_of_tendsto (lim y hy) (lim z hz)
  filter_upwards [(path y hy) self_mem_nhdsWithin,(path z hz) self_mem_nhdsWithin,
    self_mem_nhdsWithin] with r ry rz hr
  exact main r ⟨s,st,hr⟩ ry rz

private lemma along (g : V n → V n) (x d : V n) (i : Fin n) (r : ℝ)
    (hg : DifferentiableAt ℝ g (x + r • d)) :
    HasDerivAt (fun s : ℝ => g (x + s • d) i)
      (fderiv ℝ g (x + r • d) d i) r := by
  have hd : HasDerivAt (fun s : ℝ => x + s • d) d r := by
    simpa using (((hasDerivAt_id' r).smul_const d).const_add x)
  exact (@EuclideanSpace.proj (Fin n) ℝ _ i).hasFDerivAt.comp_hasDerivAt r
    (hg.hasFDerivAt.comp_hasDerivAt r hd)

private lemma apply_nonneg (A : V n →L[ℝ] V n) (i : Fin n)
    (h : ∀ j, j ≠ i → 0 ≤ A (EuclideanSpace.single j 1) i)
    (d : V n) (hd : ∀ j, 0 ≤ d j) (hi : d i = 0) : 0 ≤ A d i := by
  have decomp : d = ∑ j, d j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    change d k = (@EuclideanSpace.proj (Fin n) ℝ _ k) _
    rw [map_sum]
    simp [EuclideanSpace.single]
  let B := (@EuclideanSpace.proj (Fin n) ℝ _ i).comp A
  change 0 ≤ B d
  rw [decomp,map_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [map_smul,smul_eq_mul]
  by_cases e : j = i
  · simp [e,hi]
  exact mul_nonneg (hd j) (h j e)

theorem partials : C06_06Spec.partials := by
  intro n T U f hf hc hd
  constructor
  · intro h t x hx i j hji
    let d : V n := EuclideanSpace.single j 1
    have p : Tendsto (fun r : ℝ => (t,x + r • d)) (𝓝 0) (𝓝 (t,x)) := by
      simpa using (show Continuous (fun r : ℝ => (t,x + r • d)) by fun_prop).tendsto 0
    have m : ∀ᶠ r : ℝ in 𝓝 0, (t,x + r • d) ∈ U :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ p
        (s := T ×ˢ univ) (Eventually.of_forall fun _ => ⟨(hf.2.1.1 hx).1,mem_univ _⟩))
        (hf.2.1.2 _ hx)
    have a := along (f t) x d i 0 (by simpa using hd t x hx)
    rw [zero_smul,add_zero] at a
    apply right_le (hasDerivAt_const (0 : ℝ) (f t x i)).hasDerivWithinAt
      a.hasDerivWithinAt (by simp)
    filter_upwards [m.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr pos
    apply h t x _ hx hr _ i
    · simp [d,EuclideanSpace.single,hji.symm]
    · intro k
      have rp : 0 < r := pos
      by_cases e : k = j <;> simp [d,EuclideanSpace.single,e,rp.le]
  · intro h t y z hy hz le i eq
    let d := z - y
    have mem (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : (t,y + r • d) ∈ U := by
      have a := hc t (hf.2.1.1 hy).1 hy hz (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
      change (t,(1-r) • y + r • z) ∈ U at a
      rw [show y + r • d = (1-r) • y + r • z by unfold d; module]
      exact a
    have der (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :=
      along (f t) y d i r (hd t _ (mem r hr))
    have mono : MonotoneOn (fun r : ℝ => f t (y + r • d) i) (Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => fderiv ℝ (f t) (y + r • d) d i)
        (convex_Icc _ _) (fun r hr => (der r hr).continuousAt.continuousWithinAt)
        (fun r hr => (der r (interior_subset hr)).hasDerivWithinAt)
      intro r hr
      exact apply_nonneg _ i (h t _ (mem r (interior_subset hr)) i) d
        (fun j => sub_nonneg.mpr (le j)) (sub_eq_zero.mpr eq.symm)
    simpa [d] using mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

end FourVolumes.EQ02.C06_06
