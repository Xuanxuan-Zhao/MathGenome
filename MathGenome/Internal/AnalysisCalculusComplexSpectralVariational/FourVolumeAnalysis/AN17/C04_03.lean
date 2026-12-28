import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeComparison
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.RegularCount
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_03

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 Forms MeasureTheory Set
open scoped ContDiff Topology
open private coeff from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.RegularCount
open private separated from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeComparison

def degree {n : ℕ} (F : E n → E n) (U : Set (E n)) (y : E n) : ℤ :=
  by
    classical
    exact if U.Nonempty then
      if n = 0 then 1
      else if h : ∃ k : ℤ, ∃ G w, choice F U y G w ∧
          (k : ℝ) = choiceIntegral U G w then h.choose else 0
    else 0

variable {n : ℕ} {F : E n → E n} {U : Set (E n)} {y : E n} {G : E n → E n} {w : field n n}

private lemma count_in_box (hf : admissible F U y) (hn : 1 ≤ n)
    (hu : U.Nonempty) (hg : approximation F U (boundaryDistance F U y / 4) G)
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hb : centeredBox y r ⊆ Metric.ball y (boundaryDistance F U y / 4))
    {z : E n} (hz : centeredBox y r ∈ 𝓝 z)
    (hreg : ∀ x ∈ U, G x = z → Function.Bijective (fderiv ℝ G x)) :
    ∃ h : {x ∈ U | G x = z}.Finite, ∃ v, choice F U y G v ∧
      choiceIntegral U G v = ∑ x ∈ h.toFinset, Real.sign (fderiv ℝ G x).det := by
  obtain ⟨V,ho,hs,hd⟩ := hg.1
  have hz' : z ∉ G '' frontier U := by
    rintro ⟨x,hx,rfl⟩
    exact separated hx (hg.mem_ball (frontier_subset_closure hx)) (hb (mem_of_mem_nhds hz))
  obtain ⟨h,W,hW,hzW,hw⟩ := regularCount G U V z hf.1 hf.2.1 ho hs hd hz' hreg
  obtain ⟨v,hv,hi,sv⟩ := exists_unitForm (Filter.inter_mem hz (hW.mem_nhds hzW))
  have ht : testForm y (boundaryDistance F U y / 4) v :=
    ⟨hv,hi,r,hr,sv.trans inter_subset_left,hb⟩
  have hk : HasCompactSupport v :=
    (isCompact_closedBall y _).of_isClosed_subset (isClosed_tsupport v)
      (ht.support_ball.trans Metric.ball_subset_closedBall)
  exact ⟨h,v,⟨hf,hn,hu,hg,ht⟩,hw v hv hk (sv.trans inter_subset_right) hi⟩

lemma choiceIntegral_integer (hc : choice F U y G w) :
    ∃ k : ℤ, (k : ℝ) = choiceIntegral U G w := by
  obtain ⟨hf,hn,hu,hg,_,_,r,hr,_,hb⟩ := id hc
  obtain ⟨V,ho,hs,hd⟩ := hg.1
  let S := G '' {x ∈ closure U | (fderiv ℝ G x).det = 0}
  have hS : volume S = 0 :=
    regularValuesEqualDimensions hn hf.2.1.isCompact_closure ho hs (hd.of_le (by simp))
  have hnsub : ¬ interior (centeredBox y r) ⊆ S := by
    intro h
    have hp := volume.measure_pos_of_mem_nhds
      (interior_mem_nhds.mpr (centeredBox_mem (y := y) hr))
    exact hp.not_ge ((measure_mono h).trans_eq hS)
  obtain ⟨z,hz,hout⟩ := Set.not_subset.mp hnsub
  have hreg : ∀ x ∈ U, G x = z → Function.Bijective (fderiv ℝ G x) := by
    intro x hx he
    have hne : (fderiv ℝ G x).det ≠ 0 := fun h =>
      hout ⟨x,⟨subset_closure hx,h⟩,he⟩
    exact (LinearMap.equivOfDetNeZero (fderiv ℝ G x).toLinearMap hne).bijective
  obtain ⟨h,v,hv,he⟩ := count_in_box hf hn hu hg hr hb (mem_interior_iff_mem_nhds.mp hz) hreg
  let s (a : ℝ) : ℤ := if a < 0 then -1 else if 0 < a then 1 else 0
  refine ⟨∑ x ∈ h.toFinset, s (fderiv ℝ G x).det, ?_⟩
  rw [choiceIntegral_eq hc hv, he, Int.cast_sum]
  simp [s, Real.sign]

theorem degree_integral (hc : choice F U y G w) :
    (degree F U y : ℝ) = choiceIntegral U G w ∧
    choiceIntegral U G w = ∫ x in U, top w (G x) * (fderiv ℝ G x).det ∂volume := by
  constructor
  · obtain ⟨k,hk⟩ := choiceIntegral_integer hc
    have h : ∃ j : ℤ, ∃ H v, choice F U y H v ∧ (j : ℝ) = choiceIntegral U H v :=
      ⟨k,G,w,hc,hk⟩
    unfold degree
    rw [ite_eq_left hc.2.2.1, ite_eq_right (Nat.ne_of_gt hc.2.1), dite_eq_left h]
    obtain ⟨H,v,hv,he⟩ := h.choose_spec
    exact he.trans (choiceIntegral_eq hv hc)
  · unfold choiceIntegral Forms.integral
    simp only [coeff]

theorem degree_signed_count (hf : admissible F U y) (hn : 1 ≤ n) (hu : U.Nonempty)
    (V : Set (E n)) (ho : IsOpen V) (hs : closure U ⊆ V) (hd : ContDiffOn ℝ ∞ F V)
    (hreg : ∀ x ∈ U, F x = y → Function.Bijective (fderiv ℝ F x)) :
    ∃ h : {x ∈ U | F x = y}.Finite,
      (degree F U y : ℝ) = ∑ x ∈ h.toFinset, Real.sign (fderiv ℝ F x).det := by
  have hp : 0 < boundaryDistance F U y / 4 :=
    div_pos (boundaryDistance_pos hf hn hu) (by norm_num)
  have ha : approximation F U (boundaryDistance F U y / 4) F :=
    ⟨⟨V,ho,hs,hd⟩,0,hp,fun x _ => by simp⟩
  obtain ⟨_,_,_,r,hr,_,hb⟩ := exists_testForm y hp
  obtain ⟨h,v,hv,he⟩ := count_in_box hf hn hu ha hr hb (centeredBox_mem hr) hreg
  exact ⟨h,(degree_integral hv).1.trans he⟩

theorem degree_conventions {n : ℕ} : conventions (n := n) degree := by
  refine ⟨?_,?_,?_⟩
  · intro F U y hf H he
    by_cases hu : U.Nonempty
    · by_cases hn : n = 0
      · simp [degree,hu,hn]
      obtain ⟨G,w,hc,_,_⟩ := exists_choice hf (Nat.one_le_iff_ne_zero.mpr hn) hu 1 one_pos
      have hi := (he.mono frontier_subset_closure).image_eq
      have hh : admissible H U y :=
        ⟨hf.1,hf.2.1,hf.2.2.1.congr he.symm,by rw [← hi]; exact hf.2.2.2⟩
      have heq : boundaryDistance H U y = boundaryDistance F U y := by
        unfold boundaryDistance
        rw [hi]
      have hc' : choice H U y G w := by
        refine ⟨hh,hc.2.1,hu,?_⟩
        rw [heq]
        obtain ⟨hd,ε,hε,hb⟩ := hc.2.2.2.1
        exact ⟨⟨hd,ε,hε,fun x hx => by rw [← he hx]; exact hb x hx⟩,hc.2.2.2.2⟩
      exact Int.cast_injective (α := ℝ) ((degree_integral hc).1.trans (degree_integral hc').1.symm)
    · simp [degree,hu]
  · intro F y
    simp [degree]
  · intro hn F U y _ hu
    simp [degree,hu,hn]

end FourVolumeAnalysis.AN17.Brouwer
