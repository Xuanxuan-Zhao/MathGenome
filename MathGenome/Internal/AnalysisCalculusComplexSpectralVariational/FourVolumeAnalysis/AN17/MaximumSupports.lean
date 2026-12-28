import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MaximumSupports
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MaximumExpansion
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D04_06
import Batteries.Tactic.OpenPrivate

open Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace FourVolumeAnalysis.AN17
open private compactHull from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D04_06
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {ι : Type*} [Finite ι] {U : Set (V n)}
    {f : ι → V n → ℝ} {x : V n}

private theorem stepFilter (hU : IsOpen U) (hx : x ∈ U) (d : V n) :
    𝓝[{z : V n × ℝ | 0 < z.2 ∧ z.1 ∈ U ∧ z.1 + z.2 • d ∈ U}] (x, (0 : ℝ)) =
      𝓝 x ×ˢ 𝓝[>] 0 := by
  have he : Tendsto (fun z : V n × ℝ => z.1 + z.2 • d) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    simpa using (show Continuous (fun z : V n × ℝ => z.1 + z.2 • d) by fun_prop).tendsto
      (x, (0 : ℝ))
  rw [← nhdsWithin_univ x, ← nhdsWithin_prod_eq, nhdsWithin_eq_iff_eventuallyEqSet]
  filter_upwards [he (hU.mem_nhds hx), (continuous_fst.tendsto (x,(0 : ℝ)))
    (hU.mem_nhds hx)] with z hz hy
  exact propext ⟨fun h => ⟨trivial,h.1⟩, fun h => ⟨h.2,hy,hz⟩⟩

private theorem hullRegular (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ 1 (f i) U)
    (hx : x ∈ U) :
    convexHull ℝ (range (fun i : {i // f i x = familyMax f x} => gradient (f i.val) x)) ⊆
      regularSubdiff U hU (fun y => (familyMax f y : EReal)) x := by
  intro p hp
  refine ⟨hx, EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  obtain ⟨r, hbr, hr⟩ := EReal.exists_between_coe_real hb
  have hr0 : r < 0 := by exact_mod_cast hr
  let I := {i // f i x = familyMax f x}
  have ev : ∀ᶠ h in 𝓝 (0 : V n), ∀ i : I,
      r < (f i.val (x+h) - f i.val x - ⟪gradient (f i.val) x,h⟫) / ‖h‖ := by
    apply eventually_all.mpr
    intro i
    have hd := ((hf i.val).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have ht : Tendsto (fun h => x + h) (𝓝 (0 : V n)) (𝓝 x) := by
      simpa using (show Continuous (fun h : V n => x + h) by fun_prop).tendsto (0 : V n)
    have hq : Tendsto (fun h => (f i.val (x+h) - f i.val x -
        ⟪gradient (f i.val) x,h⟫) / ‖h‖) (𝓝 (0 : V n)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Function.comp_def, norm_div, div_eq_inv_mul] using
        (hasGradientAt_iff_tendsto.mp hd.hasGradientAt).comp ht
    exact hq.eventually (lt_mem_nhds hr0)
  apply le_liminf_of_le
  · isBoundedDefault
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ev] with h hh ha
  have hn := norm_pos_iff.mpr ha.1
  let c := familyMax f (x+h) - familyMax f x - r * ‖h‖
  have hc : Convex ℝ {q : V n | ⟪q,h⟫ ≤ c} := by
    intro u hu v hv a b ha hb hab
    change ⟪a • u + b • v,h⟫ ≤ c
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hp' : ⟪p,h⟫ ≤ c := by
    refine convexHull_min ?_ hc hp
    rintro _ ⟨i,rfl⟩
    change ⟪gradient (f i.val) x,h⟫ ≤ c
    have hi := (lt_div_iff₀ hn).mp (hh i)
    rw [i.property] at hi
    unfold c
    linarith [le_familyMax f i.val (x+h)]
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_div]
  apply hbr.le.trans
  apply EReal.coe_le_coe
  apply (le_div_iff₀ hn).mpr
  unfold c at hp'
  linarith

theorem maximumSupports : maximumSupportsStatement := by
  intro n ι _ _ U f hU hf
  have hL := maxLocallyLipschitz hU hf
  refine ⟨hL, ?_⟩
  intro x hx
  let I := {i // f i x = familyMax f x}
  obtain ⟨j,hj⟩ := exists_active f x
  let : Nonempty I := ⟨⟨j,hj⟩⟩
  let S := range (fun i : I => gradient (f i.val) x)
  let R := regularSubdiff U hU (fun y => (familyMax f y : EReal)) x
  let L := limitingSubdiff U hU (fun y => (familyMax f y : EReal)) x
  let C := clarkeSubdiff U hU (familyMax f) hL x hx
  have hHR : convexHull ℝ S ⊆ R := hullRegular hU hf hx
  have hRL : R ⊆ L := by
    intro p hp
    exact ⟨hx, EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ => x, fun _ => p,
      fun _ => hp, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
  have hLC : L ⊆ C := LimitingClarke.limiting_subset_clarke U hU _ hL x hx
  have hCH : C ⊆ convexHull ℝ S := by
    intro p hp
    by_contra hn
    have hS : IsCompact S := (finite_range _).isCompact
    obtain ⟨l,u,hu,hl⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ S) (compactHull hS).isClosed hn
    let d := (InnerProductSpace.toDual ℝ (V n)).symm l
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
      (f := fun i : I => ⟪gradient (f i.val) x, d⟫)
    have hdir := hp d
    unfold clarkeDerivative at hdir
    rw [stepFilter hU hx d] at hdir
    have hh : ⟪p,d⟫ ≤ ⟪gradient (f i.val) x,d⟫ :=
      hdir.trans ((maxJointLimsup hU hf hx d).trans_eq hi.symm)
    rw [real_inner_comm d p, real_inner_comm d (gradient (f i.val) x)] at hh
    simp only [d, InnerProductSpace.toDual_symm_apply] at hh
    exact (hu _ (subset_convexHull ℝ S ⟨i,rfl⟩)).not_ge (hl.le.trans hh)
  exact ⟨(hRL.trans (hLC.trans hCH)).antisymm hHR,
    (hLC.trans hCH).antisymm (hHR.trans hRL), hCH.antisymm (hHR.trans (hRL.trans hLC))⟩

end FourVolumeAnalysis.AN17
