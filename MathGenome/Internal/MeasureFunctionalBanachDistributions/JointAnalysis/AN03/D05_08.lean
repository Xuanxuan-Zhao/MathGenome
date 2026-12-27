import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.SaturatedLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.SimpleLifts
import Batteries.Tactic.OpenPrivate

open MeasureTheory MeasurableSpace Filter Topology
namespace JointAnalysis.Loeb
universe u
open private evalSub magnitude evalMagnitude massEq from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.SaturatedLift

private theorem st_sub {U : Ultrafilter ℕ} {a b : StarReal U}
    (ha : IsFiniteReal a) (hb : IsFiniteReal b) :
    IsFiniteReal (a - b) ∧ st (a - b) = st a - st b := by
  obtain ⟨f,rfl⟩ := representative U _ a
  obtain ⟨g,rfl⟩ := representative U _ b
  exact finite_and_st_of_tendsto ((tendsto_st ha).sub (tendsto_st hb))

private theorem approx_bounds {Y : Type u} [MeasurableSpace Y] {μ : Measure Y}
    {g s f : Y → ℝ} (ig : Integrable g μ) (is' : Integrable s μ) (iF : Integrable f μ)
    {r m : ℝ}
    (e : (∫ x, |g x - s x| ∂μ) ≤ r)
    (d : (∫ x, ‖s x - f x‖ ∂μ) ≤ r)
    (b : m ≤ r + ∫ x, |s x| ∂μ) :
    (∫ x, |g x - f x| ∂μ) ≤ r + r ∧
    m - (∫ x, |g x| ∂μ) ≤ r + r := by
  have h := (ig.sub is').abs
  simp only [Real.norm_eq_abs] at d
  constructor
  · calc
      _ ≤ ∫ x, |g x - s x| + |s x - f x| ∂μ := by
        apply integral_mono (ig.sub iF).abs (h.add (is'.sub iF).abs)
        exact fun x => abs_sub_le (g x) (s x) (f x)
      _ = _ := integral_add h (is'.sub iF).abs
      _ ≤ _ := add_le_add e d
  · have aux : (∫ x, |s x| ∂μ) ≤ (∫ x, |g x - s x| ∂μ) + ∫ x, |g x| ∂μ := by
      refine le_trans ?_ (le_of_eq (integral_add h ig.abs))
      apply integral_mono is'.abs (h.add ig.abs)
      intro x
      change |s x| ≤ |g x - s x| + |g x|
      simpa [abs_sub_comm (s x) (g x)] using abs_sub_le (s x) (g x) 0
    linarith

private theorem small {a : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → a ≤ ((2 : ℝ)^n)⁻¹ + ((2 : ℝ)^n)⁻¹) : a ≤ 0 := by
  have t : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simp only [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ge_of_tendsto (t.add t) ((eventually_ge_atTop 1).mono h)

theorem internalLift : Expected.internalLift.{u} := by
  classical
  intro U X _ H w hu hh hw ht M hm hmap ν agree
  let : MeasurableSpace (realize H) :=
    eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)
  intro f hf
  have approx (n : ℕ) :
      ∃ (s : realize H → ℝ) (G : InternalFun U X ℝ), 1 ≤ n →
        Integrable s ν.completion ∧
        (∫ x, ‖s x - f x‖ ∂ν.completion) < ((2 : ℝ) ^ (n + 3))⁻¹ ∧
        (∃ C : ℝ, ∀ x ∈ realize H, |evalFun G x| ≤ standard U C) ∧
        (∀ᵐ x ∂ν.completion, st (evalFun G x.val) = s x) := by
    by_cases hn : 1 ≤ n
    · obtain ⟨s,G,C,_,hs,_,e,b,a⟩ := M.simpleLifts hu ν agree f hf n hn
      exact ⟨s,G,fun _ => ⟨hs,e,⟨C,b⟩,a⟩⟩
    exact ⟨f,w,fun h => (hn h).elim⟩
  choose s G h using approx
  obtain ⟨F,fin,close⟩ := saturatedLift H w hu hh hw ht M hm hmap ν agree f hf s G h
  have spi : Expected.standardPartIntegral.{u} := standardPartIntegral
  unfold Expected.standardPartIntegral at spi
  obtain ⟨aeF,ig,bg,_,signed,crit⟩ := spi H w F hh hw ht fin M hm hmap ν agree
  let g := standardPartOn H F
  have estimates (n : ℕ) (hn : 1 ≤ n) :
      (∫ x, |g x - f x| ∂ν.completion) ≤ ((2 : ℝ)^n)⁻¹ + ((2 : ℝ)^n)⁻¹ ∧
      st (absMass H w F) - (∫ x, |g x| ∂ν.completion) ≤
        ((2 : ℝ)^n)⁻¹ + ((2 : ℝ)^n)⁻¹ := by
    obtain ⟨isn,err,⟨C,bd⟩,aeG⟩ := h n hn
    have fd : IsFiniteReal (absMass H w (F - G n)) := by
      refine ⟨((2 : ℝ)^n)⁻¹, ?_⟩
      have pos : 0 ≤ absMass H w (F - G n) := by
        apply hfSum_nonneg
        intro x hx
        rw [eval_weightedAbs]
        exact mul_nonneg (hw x hx) (abs_nonneg _)
      rw [abs_of_nonneg pos]
      exact (close n hn).le
    have ed := stMono fd (finite_standard _).1 (close n hn).le
    rw [(finite_standard _).2] at ed
    apply approx_bounds ig isn hf
    · refine le_trans ?_ ed
      refine le_trans (le_of_eq ?_) (spi H w (F - G n) hh hw ht fd M hm hmap ν agree).2.2.1
      apply integral_congr_ae
      filter_upwards [aeF, aeG] with x hx ex
      change IsFiniteReal (evalFun F x.val) at hx
      change st (evalFun (G n) x.val) = s n x at ex
      have sub := st_sub hx (show IsFiniteReal (evalFun (G n) x.val) from ⟨C,bd _ x.property⟩)
      simp only [standardPartOn, evalSub, ite_eq_left hx, ite_eq_left sub.1, sub.2, ex]
    · exact err.le.trans (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n 3)))
    · have b : ∀ x ∈ realize H, |evalFun (magnitude (G n)) x| ≤ standard U C := by
        intro x hx
        rw [evalMagnitude, abs_abs]
        exact bd x hx
      obtain ⟨fg,_,eq⟩ := boundedSum H w _ hh hw ht C b M hm hmap ν agree
      rw [← massEq] at fg eq
      have tri := stMono fin (stAdd fd fg).1 (absMass_triangle H w F (G n) hw)
      rw [(stAdd fd fg).2, ← eq] at tri
      refine tri.trans (add_le_add ed (le_of_eq ?_))
      apply integral_congr_ae
      filter_upwards [aeG] with x ex
      change st (evalFun (G n) x.val) = s n x at ex
      have ab := stAbs (show IsFiniteReal (evalFun (G n) x.val) from ⟨C,bd _ x.property⟩)
      simp only [standardPartOn, evalMagnitude, ite_eq_left ab.1, ab.2, ex]
  have si := crit.mpr (le_antisymm bg (sub_nonpos.mp (small fun n hn => (estimates n hn).2)))
  have eq : g =ᵐ[ν.completion] f := by
    have zero : (∫ x, |g x - f x| ∂ν.completion) = 0 :=
      le_antisymm (small fun n hn => (estimates n hn).1) (integral_nonneg fun _ => abs_nonneg _)
    have ae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => abs_nonneg _) (ig.sub hf).abs).mp zero
    filter_upwards [ae0] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  refine ⟨F,si,?_,(integral_congr_ae eq.symm).trans (signed si)⟩
  filter_upwards [aeF,eq] with x hx ex
  refine ⟨hx,?_⟩
  change IsFiniteReal (evalFun F x.val) at hx
  change g x = f x at ex
  simpa only [g,standardPartOn,ite_eq_left hx] using ex

end JointAnalysis.Loeb
