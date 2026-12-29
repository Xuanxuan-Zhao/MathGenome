import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerShellClassical
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerShellTails
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerComparableExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerComparableExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerShellTails
noncomputable section
open scoped ContDiff
open Filter Topology
namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

namespace Annular
variable {n : ℕ} {s : ℝ} {b : Sym n} {c : ℕ → Sym n}

lemma jets {K : Set (E n × E n)} {F : ℝ → Sym n} (h : shellBounds K s F)
    (d : ℕ) : Jet K s F d := by
  induction d generalizing F with
  | zero => rw [Jet]; exact h []
  | succ d ih =>
    rw [Jet]
    refine ⟨by rw [Jet]; exact h [],fun v => ih ?_⟩
    intro ds
    have a := h (ds ++ [v])
    simp only [partials,List.foldr_append,List.foldr_cons,List.foldr_nil] at a
    exact a

def err (s : ℝ) (b : Sym n) (c : ℕ → Sym n) (L : ℕ) (r : ℝ) (p : E n × E n) :=
  b (p.1,r • p.2) - ∑ j ∈ Finset.range L, (r ^ (s-j) : ℝ) • c j p

def Estimates (s : ℝ) (b : Sym n) (c : ℕ → Sym n) : Prop :=
  ∀ (L : ℕ) (X : Set (E n)), IsCompact X → ∀ d,
    Jet (X ×ˢ frequencyBand n) (s-L) (err s b c L) d

lemma overlap (h : Estimates s b c) (x η : E n) (hη : η ∈ frequencyBand n)
    (t : ℝ) (ht : 0 < t) (htη : t • η ∈ frequencyBand n) (j : ℕ) :
    c j (x,t • η) = (t ^ (s-j) : ℝ) • c j (x,η) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨C,_,bd⟩ := Jet.bound [] (h (j+1) {x} isCompact_singleton 0)
    let u : ℝ := s - j
    have bound (r : ℝ) (hr : 1 ≤ r) (z : E n) (hz : z ∈ frequencyBand n) :
        ‖err s b c (j+1) r (x,z)‖ ≤ C * r ^ (u-1) := by
      rw [show u-1 = s - ((j+1 : ℕ) : ℝ) by unfold u; push_cast; ring]
      exact bd r hr (x,z) ⟨rfl,hz⟩
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have lim : Tendsto (fun r : ℝ => (C * t ^ (u-1) + C) / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1/t)] with r hr hrt
    have rp : 0 < r := by linarith
    have e : (r ^ u : ℝ) • (c j (x,t • η) - (t ^ (s-j) : ℝ) • c j (x,η)) =
        err s b c (j+1) (r*t) (x,η) - err s b c (j+1) r (x,t • η) := by
      have eq : ∑ i ∈ Finset.range j, ((r*t) ^ (s-i) : ℝ) • c i (x,η) =
          ∑ i ∈ Finset.range j, (r ^ (s-i) : ℝ) • c i (x,t • η) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih i (Finset.mem_range.mp hi),Real.mul_rpow rp.le ht.le,mul_smul]
      rw [err,err,Finset.sum_range_succ,Finset.sum_range_succ,eq]
      simp only [smul_smul,Real.mul_rpow rp.le ht.le,smul_sub,u]
      abel
    have a := (norm_sub_le _ _).trans (add_le_add
      (bound (r*t) ((div_le_iff₀ ht).mp hrt) η hη) (bound r hr _ htη))
    rw [← e,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg rp.le _),
      Real.mul_rpow rp.le ht.le, Real.rpow_sub_one rp.ne'] at a
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos rp u)
    refine a.trans (le_of_eq ?_)
    ring

def extCoeff (s : ℝ) (c : ℕ → Sym n) (j : ℕ) : Sym n :=
  fun p => (‖p.2‖ ^ (s-j) : ℝ) • c j (p.1,‖p.2‖⁻¹ • p.2)

lemma unit_mem {z : E n} (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ frequencyBand n := by
  have hp := norm_pos_iff.mpr hz
  unfold frequencyBand
  simp only [Set.mem_ofPred_eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_cancel₀ hp.ne']
  norm_num

lemma agrees (h : Estimates s b c) (x z : E n) (hz : z ∈ frequencyBand n) (j : ℕ) :
    extCoeff s c j (x,z) = c j (x,z) := by
  have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz.1
  have e := overlap h x _ (unit_mem (norm_pos_iff.mp hp)) ‖z‖ hp
    (by rwa [smul_inv_smul₀ hp.ne']) j
  rw [smul_inv_smul₀ hp.ne'] at e
  exact e.symm

lemma homogeneous (s : ℝ) (c : ℕ → Sym n) (j : ℕ) :
    HomogeneousOn Set.univ (s-j) (extCoeff s c j) := by
  intro x _ z hz r hr
  simp only [extCoeff,norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _),
    smul_smul, mul_inv_rev, mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

lemma smooth (hc : ∀ j, ∀ᶠ p in 𝓝ˢ (Set.univ ×ˢ frequencyBand n), ContDiffAt ℝ ∞ (c j) p)
    (s : ℝ) (j : ℕ) : ContDiffOn ℝ ∞ (extCoeff s c j) (Set.univ ×ˢ {z | z ≠ 0}) := by
  intro p hp
  have hn : ContDiffAt ℝ ∞ (fun q : E n × E n => ‖q.2‖) p := contDiffAt_snd.norm ℝ hp.2
  have ne := (norm_pos_iff.mpr (show p.2 ≠ 0 from hp.2)).ne'
  have a : ContDiffAt ℝ ∞ (c j) (p.1,‖p.2‖⁻¹ • p.2) :=
    subset_of_mem_nhdsSet (hc j) ⟨trivial,unit_mem hp.2⟩
  apply ContDiffAt.contDiffWithinAt
  exact (hn.rpow_const_of_ne ne).smul
    (a.comp p (contDiffAt_fst.prodMk ((hn.inv ne).smul contDiffAt_snd)))

lemma transfer {a : Sym n} {F : ℝ → Sym n} (ha : ContDiff ℝ ∞ a)
    (h : ∀ X : Set (E n), IsCompact X → ∀ d, Jet (X ×ˢ frequencyBand n) s F d)
    (R : ℝ) (e : ∀ r : ℝ, R < r → ∀ p : E n × E n, ‖p.2‖ = 1 →
      a ∘ dilate r =ᶠ[𝓝 p] F r) :
    IsSymbol Set.univ s a := by
  refine ⟨isOpen_univ, ha.contDiffOn, ?_⟩
  intro X _ hX α β
  let ds := (coords α).map (fun x => (x,(0 : E n))) ++ (coords β).map (fun y => ((0 : E n),y))
  let k := (coords β).length
  have hk : k = ∑ i, β i := by
    simp [k,coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)]
  rw [← hk]
  let u := s - k
  have sm (l : List (E n × E n)) : ContDiff ℝ ∞ (partials l a) := by
    induction l with
    | nil => exact ha
    | cons z l ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have pos (z : E n) : 0 < rho z := by unfold rho; positivity
  have wc : Continuous (fun p : E n × E n => rho p.2 ^ u) := by
    have w : Continuous (fun p : E n × E n => rho p.2) := by unfold rho; fun_prop
    exact w.rpow_const fun p => Or.inl (pos _).ne'
  obtain ⟨D,db⟩ := (hX.prod (isCompact_closedBall (0 : E n) (max 1 R))).exists_bound_of_continuousOn
    (((sm ds).continuous.norm.div wc (fun p => (Real.rpow_pos_of_pos (pos _) u).ne')).continuousOn)
  obtain ⟨C,hC,bd⟩ := Jet.bound ds (h X hX ds.length)
  let B := (2:ℝ) ^ |u|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨max (C*B) D, le_max_of_le_left (mul_nonneg hC hB.le),?_⟩
  intro x hx z
  change ‖partials ds a (x,z)‖ ≤ max (C*B) D * rho z ^ u
  have hp := Real.rpow_pos_of_pos (pos z) u
  by_cases hr : max 1 R < ‖z‖
  · obtain ⟨h1,h2⟩ := max_lt_iff.mp hr
    have rp : 0 < ‖z‖ := by linarith
    let p := (x,‖z‖⁻¹ • z)
    have hn : ‖p.2‖ = 1 := by
      simp only [p,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le),inv_mul_cancel₀ rp.ne']
    have he := e ‖z‖ h2 p hn
    have eq (l : List (E n × E n)) :
        partials l (a ∘ dilate ‖z‖) =ᶠ[𝓝 p] partials l (F ‖z‖) := by
      induction l with
      | nil => exact he
      | cons v l ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ hv => DFunLike.congr_fun hv v
    have b := bd ‖z‖ h1.le p ⟨hx,unit_mem (norm_pos_iff.mp rp)⟩
    rw [← (eq ds).eq_of_nhds] at b
    unfold ds at b
    rw [rescalePartials ha,norm_smul,Real.norm_of_nonneg (pow_nonneg rp.le _),
      show dilate ‖z‖ p = (x,z) by simp [p,dilate,smul_inv_smul₀ rp.ne'],mul_comm (‖z‖ ^ _)] at b
    have first : ‖partials ds a (x,z)‖ ≤ C * ‖z‖ ^ u := by
      unfold u
      rw [Real.rpow_sub rp,Real.rpow_natCast,← mul_div_assoc, le_div_iff₀ (pow_pos rp _)]
      exact b
    have rs : rho z ^ 2 = 1 + ‖z‖^2 := Real.sq_sqrt (by positivity)
    have hρ := pos z
    have hz : ‖z‖ ≤ rho z := by nlinarith
    have hz' : rho z ≤ 2 * ‖z‖ := by nlinarith
    have cmp : ‖z‖ ^ u ≤ B * rho z ^ u := by
      rcases le_total 0 u with hu | hu
      · exact (Real.rpow_le_rpow rp.le hz hu).trans
          (le_mul_of_one_le_left hp.le (Real.one_le_rpow one_le_two (abs_nonneg _)))
      · unfold B
        rw [abs_of_nonpos hu,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),le_inv_mul_iff₀
          (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) u),← Real.mul_rpow (by norm_num) rp.le]
        exact Real.rpow_le_rpow_of_nonpos hρ hz' hu
    apply first.trans
    apply le_trans (mul_le_mul_of_nonneg_left cmp hC)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le
  · rw [← div_le_iff₀ hp]
    exact le_max_of_le_right ((le_abs_self _).trans (db (x,z)
      ⟨hx, by simpa [Metric.mem_closedBall] using le_of_not_gt hr⟩))

lemma classical (hb : ContDiff ℝ ∞ b)
    (hc : ∀ j, ∀ᶠ p in 𝓝ˢ (Set.univ ×ˢ frequencyBand n), ContDiffAt ℝ ∞ (c j) p)
    (h : Estimates s b c) : ClassicalSymbol Set.univ s b := by
  obtain ⟨τ,hτ⟩ := KernelLimit.exists_cutoff n
  let χ := fun ξ => 1 - τ ξ
  have cut : SymbolCutoff χ := by
    refine ⟨contDiff_const.sub hτ.1,hτ.2.2.mono (fun ξ hξ => by simp [χ,hξ]),?_⟩
    obtain ⟨R,hR⟩ := hτ.2.1.isCompact.isBounded.exists_norm_le
    refine ⟨R,fun ξ hξ => ?_⟩
    have out : ξ ∉ tsupport τ := fun ht => hξ.not_ge (hR ξ ht)
    simp [χ,image_eq_zero_of_notMem_tsupport out]
  obtain ⟨R,hR⟩ := cut.2.2
  have rem (L : ℕ) : IsSymbol Set.univ (s-L) (remainderSym b χ (extCoeff s c) L) := by
    have hs : ContDiff ℝ ∞ (remainderSym b χ (extCoeff s c) L) := by
      unfold remainderSym
      apply hb.sub
      rw [contDiff_iff_contDiffAt]
      intro p
      apply ContDiffAt.sum
      intro j _
      by_cases hp : p.2 = 0
      · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        have ev : ∀ᶠ z in 𝓝 p.2, χ z = 0 := hp.symm ▸ cut.2.1
        filter_upwards [continuousAt_snd.eventually ev] with z hz
        simp [hz]
      · exact (cut.1.contDiffAt.comp p contDiffAt_snd).mul
          ((smooth hc s j).contDiffAt ((isOpen_univ.prod (isOpen_ne_fun continuous_id continuous_const)).mem_nhds
            (show p ∈ Set.univ ×ˢ {t | t ≠ 0} from ⟨trivial,hp⟩)))
    apply transfer hs (h L) (max 0 R)
    intro r hr p hp
    obtain ⟨rp,hr'⟩ := max_lt_iff.mp hr
    have ct : ContinuousAt (fun q : E n × E n => ‖r • q.2‖) p := by fun_prop
    have gt : R < ‖r • p.2‖ := by rw [norm_smul,Real.norm_of_nonneg rp.le,hp,mul_one]; exact hr'
    have ev : ∀ᶠ q : E n × E n in 𝓝 p, R < ‖r • q.2‖ := ct.eventually (lt_mem_nhds gt)
    have ct₂ : ContinuousAt (fun q : E n × E n => ‖q.2‖) p := by fun_prop
    have hi : Set.Ioo (1/2:ℝ) 2 ∈ 𝓝 ‖p.2‖ := by rw [hp]; exact Ioo_mem_nhds (by norm_num) (by norm_num)
    have ev' : ∀ᶠ q : E n × E n in 𝓝 p, ‖q.2‖ ∈ Set.Ioo (1/2:ℝ) 2 := ct₂.preimage_mem_nhds hi
    filter_upwards [ev,ev'] with q hq hq'
    have nz : q.2 ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) hq'.1)
    change b (q.1,r • q.2) - ∑ j ∈ Finset.range L, χ (r • q.2) * extCoeff s c j (q.1,r • q.2) =
      b (q.1,r • q.2) - ∑ j ∈ Finset.range L, (r ^ (s-j) : ℝ) • c j q
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hR _ hq,one_mul,homogeneous s c j q.1 trivial q.2 nz r rp,
      agrees h q.1 q.2 ⟨hq'.1.le,hq'.2.le⟩ j]
  refine ⟨χ,extCoeff s c,?_,cut,fun j => ⟨homogeneous s c j,smooth hc s j⟩,fun L _ => rem L⟩
  have ez : remainderSym b χ (extCoeff s c) 0 = b := by funext p; simp [remainderSym]
  simpa only [ez,Nat.cast_zero,sub_zero] using rem 0

end Annular

theorem shell_classical_conditional (comp : Expected.comparable_expansion)
    (tails : Expected.shell_tails) : Expected.shell_classical := by
  intro n N l m S φ a Γ D hl hD hΓ hf hz τ hτ χ hχ hw
  obtain ⟨hb,ψ,hψ,hk,h0,ht⟩ := tails hl hD hΓ hf hz τ hτ χ hχ hw
  obtain ⟨c,hc,he⟩ := comp hl hD hΓ hf hz ψ hψ hk h0
  refine Annular.classical hb hc ?_
  intro L X hX d
  apply ((Annular.jets (ht X hX (2*m + ((l : ℝ)-n)/2 - L)) d).add
    (Annular.jets (he L X hX) d)).congr
  intro r _ p _
  filter_upwards with q
  unfold Annular.err
  rw [sub_add_sub_cancel]

end JointExpansions.AN19.Bolker.DiagonalPsi

theorem _root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«shell_classical» : _root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«Expected».«shell_classical» :=
  @_root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«shell_classical_conditional» (@_root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«comparable_expansion») (@_root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«shell_tails»)
