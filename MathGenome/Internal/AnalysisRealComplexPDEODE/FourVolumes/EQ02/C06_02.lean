import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StrictOrder
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_10
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Filter Real
open scoped Topology
namespace FourVolumes.EQ02.C06_02

theorem comparison : C06_02Types.comparison :=
  ⟨StrictOrder.right, StrictOrder.rightStart, StrictOrder.left, StrictOrder.leftStart⟩

local notation "F" => (fun t y : ℝ => t ^ 2 + y ^ 2)

private theorem lip : LocalStateLipschitzOnTime univ univ F := by
  rintro ⟨⟨s, z⟩, p⟩ _
  let r := |z| + 1
  have hr : |z| < r := lt_add_one _
  have hr' := (abs_nonneg z).trans_lt hr
  refine ⟨mem_univ _, univ, univ_mem, Ioo (-r) r, Ioo_mem_nhds
    (abs_lt.mp hr).1 (abs_lt.mp hr).2, univ, univ_mem, Subset.rfl,
    fun _ _ => mem_univ _, 2*r, by positivity, ?_⟩
  intro t _ x hx y hy _ _
  simp only [Real.norm_eq_abs, add_sub_add_left_eq_sub, sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans
    (by linarith [abs_lt.mpr hx, abs_lt.mpr hy])) (abs_nonneg _)

theorem lifetime : C06_02Types.lifetime := by
  have hf : ContinuousOn (Function.uncurry F) univ := by
    unfold Function.uncurry
    fun_prop
  have hu := lip.twoSidedLocalUniqueness isOpen_univ hf
  have hl : ∀ t z : ℝ, (t,z) ∈ (univ : Set (ℝ × ℝ)) →
      ∃ J ∈ 𝓝 t, ∃ y, ClassicalIVP univ F J y t z := by
    intro t z h
    obtain ⟨d, hd, y, hy⟩ := peano_local (show
      (t,z) ∈ interior (univ : Set (ℝ × ℝ)) by simp) hf
    exact ⟨_, Icc_mem_nhds (sub_lt_self _ hd) (lt_add_of_pos_right _ hd), y, hy⟩
  obtain ⟨I,y,hm,⟨h0,hy0⟩,ho,he,_⟩ :=
    hu.exists_unique_maximal hl (mem_univ ((0 : ℝ), (1 : ℝ)))
  have hd : ∀ t ∈ I, HasDerivAt y (t^2 + y t ^ 2) t :=
    fun t ht => (hm.1.2.2.2.2 t ht).hasDerivAt (ho.mem_nhds ht)
  have hc : Convex ℝ I := convex_iff_ordConnected.mpr hm.1.1.1
  have hmono : MonotoneOn y I := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hc hm.1.2.2.1
      (f' := fun t => t^2 + y t ^ 2)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t _
    positivity
  let D := I ∩ Ici (0 : ℝ)
  have hD : Convex ℝ D := hc.inter (convex_Ici _)
  have hz : 0 ∈ D := ⟨h0, mem_Ici.mpr le_rfl⟩
  have hp : ∀ t ∈ D, 0 < y t := by
    intro t ht
    exact lt_of_lt_of_le (by rw [hy0]; norm_num : 0 < y 0) (hmono h0 ht.1 ht.2)
  have hy : ContinuousOn y D := hm.1.2.2.1.mono inter_subset_left
  have hinv : StrictAntiOn (y⁻¹ + id) D := by
    refine strictAntiOn_of_deriv_neg hD ((hy.inv₀ fun t ht => (hp t ht).ne').add
      continuousOn_id) ?_
    intro t ht
    have ht' : t ∈ D := interior_subset ht
    have ht0 : 0 < t := by
      have h := interior_mono (show D ⊆ Ici 0 from inter_subset_right) ht
      rwa [interior_Ici] at h
    rw [(((hd t ht'.1).inv (hp t ht').ne').add (hasDerivAt_id t)).deriv]
    have hsq := sq_pos_of_pos (hp t ht')
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hsq]
    nlinarith [sq_pos_of_pos ht0]
  obtain ⟨b,hb,hb0⟩ := ((eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h0) : I ∈ 𝓝[>] (0 : ℝ))).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨a,ha0,hab⟩ := exists_between (show 0 < b from hb0)
  have ha : a ∈ D := ⟨hm.1.1.1.out h0 hb ⟨ha0.le, hab.le⟩, ha0.le⟩
  have gap := hinv hz ha ha0
  simp only [Pi.add_apply, Pi.inv_apply, id_eq, hy0, inv_one, add_zero] at gap
  have bound : (y a)⁻¹ + a ∈ upperBounds I := by
    intro t ht
    rcases le_total t a with h|h
    · exact h.trans (le_add_of_nonneg_left (inv_pos.mpr (hp a ha)).le)
    have ht' : t ∈ D := ⟨ht, ha0.le.trans h⟩
    exact (le_add_of_nonneg_left (inv_pos.mpr (hp t ht')).le).trans
      (hinv.antitoneOn ha ht' h)
  let T := sSup I
  have ht : IsLUB I T := isLUB_csSup ⟨0,h0⟩ ⟨_, bound⟩
  have ht1 : T < 1 := (ht.2 bound).trans_lt gap
  refine ⟨I,y,T,hm,⟨h0,hy0⟩,he,ht,?_,ht1⟩
  have hang : StrictAntiOn ((fun t => arctan (y t)) - id) D := by
    refine strictAntiOn_of_deriv_neg hD
      ((continuous_arctan.comp_continuousOn hy).sub continuousOn_id) ?_
    intro t h
    have h' : t ∈ D := interior_subset h
    have h1 := (ht.1 h'.1).trans_lt ht1
    have h0t : 0 ≤ t := h'.2
    rw [((hd t h'.1).arctan.sub (hasDerivAt_id t)).deriv, sub_neg,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hgap := hang hz ha ha0
  simp only [Pi.sub_apply, id_eq, hy0, arctan_one, sub_zero] at hgap
  have haT : a < T := hab.trans_le (ht.1 hb)
  have tailD : ∀ᶠ t in 𝓝[<] T, t ∈ D ∧ a < t := by
    filter_upwards [Ioo_mem_nhdsLT haT] with t h
    obtain ⟨c,hc',htc,_⟩ := ht.exists_between h.2
    exact ⟨⟨hm.1.1.1.out ha.1 hc' ⟨h.1.le,htc.le⟩, ha0.le.trans h.1.le⟩, h.1⟩
  have blow : Tendsto y (𝓝[<] T) atTop := by
    refine (Escape.divergeRight hf hm.1 ht (Escape.maximalNoRight hm ht)).congr' ?_
    filter_upwards [tailD] with t h
    exact Real.norm_of_nonneg (hp t h.1).le
  have lim : Tendsto (fun t => arctan (y t) - t) (𝓝[<] T) (𝓝 (π / 2 - T)) :=
    ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp blow).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have last : π / 2 - T ≤ arctan (y a) - a := by
    apply le_of_tendsto lim
    filter_upwards [tailD] with t h
    exact (hang ha h.1 h.2).le
  linarith
end FourVolumes.EQ02.C06_02
