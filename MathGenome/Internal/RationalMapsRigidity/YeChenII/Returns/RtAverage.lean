import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtAverage
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter Set Function
open scoped Topology BigOperators ContDiff NNReal

noncomputable section

namespace YeChenII.RtAverage

open RtAverageSpec
open DiskSpec (S disk)
open LimitSpec (chartInverse chartInverseDomain compDomain)
open GermSpec CompactConvergenceSpec
open RatdefsSpec (Rat ratIterate)

private theorem latticeVector_add (A B : ℂ) (m k : LatticeIndex) :
    latticeVector A B (m + k) = latticeVector A B m + latticeVector A B k := by
  simp only [latticeVector, Prod.fst_add, Prod.snd_add, add_zsmul]
  abel

private theorem wordIndex_append (w v : Word) :
    wordIndex (w ++ v) = wordIndex w + wordIndex v := by
  induction w with
  | nil => simp [wordIndex]
  | cons s w ih => simp [wordIndex, ih, add_assoc]

private theorem wordIndex_replicate (s : Step) (n : ℕ) :
    wordIndex (List.replicate n s) = n • stepIndex s := by
  induction n with
  | zero => simp [wordIndex]
  | succ n ih => rw [List.replicate_succ, wordIndex, ih, succ_nsmul]; exact add_comm _ _

private theorem signed_natAbs (m : ℤ) :
    (if 0 ≤ m then (m.natAbs : ℤ) else -(m.natAbs : ℤ)) = m := by
  split
  · exact Int.natAbs_of_nonneg ‹_›
  · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge ‹_›), neg_neg]

theorem wordIndex_indexWord (m : LatticeIndex) : wordIndex (indexWord m) = m := by
  rw [indexWord, wordIndex_append, wordIndex_replicate, wordIndex_replicate]
  have h₁ := signed_natAbs m.1
  have h₂ := signed_natAbs m.2
  by_cases h1 : 0 ≤ m.1 <;> by_cases h2 : 0 ≤ m.2 <;>
    simp [h1, h2] at h₁ h₂ <;>
    ext <;> simp [stepIndex, basisStep, h1, h2, h₁, h₂, abs_of_nonneg]

/-- Summing a family over a finite set and its translate gives the same sum
when all terms in the symmetric difference vanish. -/
private theorem sum_eq_of_edge_zero {E : Type*} [AddCommMonoid E]
    (s t : Finset LatticeIndex) (h : LatticeIndex → E)
    (hs : ∀ m ∈ s, m ∉ t → h m = 0) (ht : ∀ m ∈ t, m ∉ s → h m = 0) :
    ∑ m ∈ s, h m = ∑ m ∈ t, h m := by
  classical
  calc
    ∑ m ∈ s, h m = ∑ m ∈ s ∩ t, h m := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro m hm hn
      exact hs m hm (fun hmt => hn (Finset.mem_inter.mpr ⟨hm, hmt⟩))
    _ = ∑ m ∈ t, h m := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro m hm hn
      exact ht m hm (fun hms => hn (Finset.mem_inter.mpr ⟨hms, hm⟩))

/-- Exact reindexing of the weighted average at a point. The two edge
conditions record the vanishing terms for the finite cutoff. -/
theorem cutoffAverage_shift (s : Finset LatticeIndex) (ρ : ℂ → ℝ)
    (M : LatticeIndex → ℂ → ℂ) (A B x y : ℂ) (k : LatticeIndex)
    (hM : ∀ m ∈ s, M m y = M (m + k) x)
    (hedge₁ : ∀ m ∈ s, m + k ∉ s → ρ (M (m + k) x) = 0)
    (hedge₂ : ∀ m ∈ s, m - k ∉ s → ρ (M m x) = 0)
    (hden : cutoffDenominator s ρ M x ≠ 0) :
    cutoffAverage s ρ M A B y = cutoffAverage s ρ M A B x + latticeVector A B k := by
  classical
  let e := (Equiv.addRight k).toEmbedding
  let t := s.map e
  have hmem (m : LatticeIndex) : m ∈ t ↔ m - k ∈ s := by
    simp only [t, Finset.mem_map]
    change (∃ j ∈ s, j + k = m) ↔ m - k ∈ s
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
    · exact fun hm => ⟨m - k, hm, sub_add_cancel _ _⟩
  have hw₁ (m : LatticeIndex) (hm : m ∈ t) (hn : m ∉ s) : ρ (M m x) = 0 := by
    simpa using hedge₁ (m - k) ((hmem m).mp hm) (by simpa using hn)
  have hw₂ (m : LatticeIndex) (hm : m ∈ s) (hn : m ∉ t) : ρ (M m x) = 0 :=
    hedge₂ m hm (fun h => hn ((hmem m).mpr h))
  have hD : cutoffDenominator s ρ M y = cutoffDenominator s ρ M x := by
    unfold cutoffDenominator
    calc
      ∑ m ∈ s, ρ (M m y) = ∑ m ∈ t, ρ (M m x) := by
        rw [show t = s.map e from rfl, Finset.sum_map]
        exact Finset.sum_congr rfl fun m hm => congrArg ρ (hM m hm)
      _ = ∑ m ∈ s, ρ (M m x) := sum_eq_of_edge_zero t s _ hw₁ hw₂
  let v := latticeVector A B k
  let g := fun m => ρ (M m x) • (M m x - latticeVector A B m + v)
  have hN : (∑ m ∈ s, ρ (M m y) • (M m y - latticeVector A B m)) = ∑ m ∈ s, g m := by
    calc
      _ = ∑ m ∈ t, g m := by
        rw [show t = s.map e from rfl, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro m hm
        change _ = g (m + k)
        rw [hM m hm]
        congr 1
        dsimp [g, v]
        rw [latticeVector_add]
        abel
      _ = _ := sum_eq_of_edge_zero t s g
        (fun m hm hn => by simp [g, hw₁ m hm hn])
        (fun m hm hn => by simp [g, hw₂ m hm hn])
  rw [cutoffAverage, hD, hN, cutoffAverage]
  simp only [g, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [smul_smul]
  change _ + ((cutoffDenominator s ρ M x)⁻¹ * cutoffDenominator s ρ M x) • v = _
  simp [hden, v]

/-- A norm estimate used at both boundaries of the reindexing. -/
theorem cutoffWeight_eq_zero {ρ : ℂ → ℝ} {w z v : ℂ} {support : ℝ}
    (hρ : ∀ a, support < ‖a‖ → ρ a = 0)
    (h : ‖w - (z + v)‖ < 1) (hv : support + ‖z‖ + 1 ≤ ‖v‖) :
    ρ w = 0 := by
  apply hρ
  have hv' : ‖v‖ ≤ ‖w‖ + ‖w - (z + v)‖ + ‖z‖ := by
    calc
      ‖v‖ = ‖(w - (w - (z + v))) - z‖ := by congr 1; abel
      _ ≤ ‖w - (w - (z + v))‖ + ‖z‖ := norm_sub_le ..
      _ ≤ ‖w‖ + ‖w - (z + v)‖ + ‖z‖ := by gcongr; exact norm_sub_le ..
  linarith

open private inverse_holomorphic injOn_of_derivative_close
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem returnMap_holomorphic {d : ℕ} (f : Rat d) (r : ℕ → ℝ)
    (Y : ℕ → ℂ → S) (p u : ℕ → ℕ) (n : ℕ) (i : Fin 2)
    (hY : DiskSpec.PlaneSphereUnivalentOn (disk 0 (r n)) (Y n)) :
    Holomorphic (M := .plane) (N := .plane) (returnDomain f r Y p u n i)
      (returnMap f r Y p u n i) := by
  let U := disk 0 (r n)
  let F := ratIterate f (returnTime p u i n) ∘ Y n
  have hi : Holomorphic (M := .sphere) (N := .plane) (Y n '' U)
      (chartInverse U (Y n)) := inverse_holomorphic hY.1 hY.2
  obtain ⟨g, hg⟩ := rat_iterate f (returnTime p u i n)
  have hF : Holomorphic (M := .plane) (N := .sphere) U F := by
    have hg' : Holomorphic (M := .sphere) (N := .sphere) univ g.val := rat_holomorphic g
    rw [hg] at hg'
    exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hY.1 hg' (mapsTo_univ _ _)
  have hc := (Germs.holomorphic_iff (M := .plane) (N := .sphere) U F).mp hF
  have hU : IsOpen (returnDomain f r Y p u n i) :=
    (continuousOn_of_forall_continuousAt fun x hx => (hc.2 x hx).1).isOpen_inter_preimage
      hc.1 ((Germs.holomorphic_iff (M := .sphere) (N := .plane) _ _).mp hi).1
  have hF' : Holomorphic (M := .plane) (N := .sphere) (returnDomain f r Y p u n i) F :=
    (Germs.holomorphic_iff (M := .plane) (N := .sphere) _ _).mpr ⟨hU, fun x hx => hc.2 x hx.1⟩
  exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane) hF' hi (fun _ hx => hx.2)

private theorem derivative_on_balls {l : Filter ℕ} [l.NeBot]
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {a : ℂ}
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l D F univ (fun z => z + a))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, Metric.closedBall 0 R ⊆ D n ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ (F n) z ∧
        ‖F n z - (z + a)‖ < ε ∧ ‖deriv (F n) z - 1‖ < ε := by
  have hd := coordinateDerivativeConvergence h () () 1
  simp only [coordinateDomain, chart, PartialEquiv.refl_source, PartialEquiv.refl_target,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, preimage_id_eq, preimage_univ,
    inter_univ, univ_inter, id_eq, iteratedDeriv_succ, iteratedDeriv_zero] at hd
  have hder : deriv (fun x : ℂ => x + a) = fun _ => 1 := by
    funext z
    exact ((hasDerivAt_id z).add_const a).deriv
  change LimitSpec.TendstoLocallyUniformlyOn l dist D (fun n => deriv (F n)) univ
    (deriv (fun z : ℂ => z + a)) at hd
  rw [hder] at hd
  have hK := isCompact_closedBall (0 : ℂ) R
  filter_upwards [h.2.1, h.2.2.1 _ hK (subset_univ _),
    h.2.2.2 _ hK (subset_univ _) ε hε, hd.2 _ hK (subset_univ _) ε hε] with n hn hD hf hg
  exact ⟨hD, fun z hz => ⟨hn.2 z (hD hz), by simpa [distance, dist_eq_norm] using hf z hz,
    by simpa [distance, dist_eq_norm] using hg z hz⟩⟩

/-- Choose one finite depth per index from countably many eventual estimates. -/
theorem exists_test_depth {l : Filter ℕ} (hl : l ≤ atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ n in l, P k n) :
    ∃ depth : ℕ → ℕ, Tendsto depth l atTop ∧
      ∀ᶠ n in l, P (depth n) n := by
  classical
  let tests := fun n => (Finset.range (n + 1)).filter (fun k => P k n)
  let depth := fun n => (tests n).sup id
  have hmem (k : ℕ) : ∀ᶠ n in l, k ∈ tests n := by
    filter_upwards [hP k, hl (eventually_ge_atTop k)] with n h hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), h⟩
  refine ⟨depth, tendsto_atTop.2 fun k => (hmem k).mono fun n hn => ?_, ?_⟩
  · exact Finset.le_sup (f := id) hn
  · filter_upwards [hmem 0] with n hn
    have hne : (tests n).Nonempty := ⟨0, hn⟩
    have heq : depth n = (tests n).max' hne :=
      le_antisymm (Finset.sup_le fun k hk => Finset.le_max' _ _ hk)
        (Finset.le_sup (f := id) (Finset.max'_mem _ hne))
    rw [heq]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

private theorem returnMap_convergence {d : ℕ} {l : Filter ℕ} {hd : 2 ≤ d}
    {f : Rat d} {μ r Y p u A B ν}
    (h : RtTranslationsSpec.TwoTranslationLimits l hd f μ r Y p u A B ν)
    (i : Fin 2) :
    HolomorphicConvergence (M := .plane) (N := .plane) l (fun n => returnDomain f r Y p u n i)
      (fun n => returnMap f r Y p u n i) univ (fun z => z + latticeVector A B (basisStep i)) := by
  refine ⟨isOpen_univ, Eventually.of_forall (fun n =>
    returnMap_holomorphic f r Y p u n i (h.2.1 n).2.1), ?_⟩
  fin_cases i
  · simpa [returnDomain, returnMap, returnTime, latticeVector, basisStep, distance, Model.Point, instTopologicalSpacePoint] using h.2.2.1
  · simpa [returnDomain, returnMap, returnTime, latticeVector, basisStep, distance, Model.Point, instTopologicalSpacePoint] using h.2.2.2.1

private theorem restrict_return_maps {d : ℕ} {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {hd : 2 ≤ d} {f : Rat d} {μ r Y p u A B ν}
    (h : RtTranslationsSpec.TwoTranslationLimits l hd f μ r Y p u A B ν) :
    ∃ U : ℕ → Set ℂ,
      (∀ᶠ n in l, ∀ i : Fin 2, U n ⊆ returnDomain f r Y p u n i ∧
        InjOn (returnMap f r Y p u n i) (U n)) ∧
      (∀ i : Fin 2, HolomorphicConvergence (M := .plane) (N := .plane) l U
        (fun n => returnMap f r Y p u n i) univ
        (fun z => z + latticeVector A B (basisStep i))) := by
  let P := fun (k n : ℕ) => ∀ i : Fin 2, Metric.closedBall (0 : ℂ) k ⊆ returnDomain f r Y p u n i ∧
    InjOn (returnMap f r Y p u n i) (Metric.closedBall 0 k)
  have hP (k : ℕ) : ∀ᶠ n in l, P k n := by
    apply Filter.eventually_all.mpr
    intro i
    refine (derivative_on_balls (returnMap_convergence h i) k (show 0 < (1 : ℝ) / 2 by norm_num)).mono ?_
    intro n hn
    exact ⟨hn.1, injOn_of_derivative_close (convex_closedBall _ _) one_ne_zero
      (fun z hz => (hn.2 z hz).1) (fun z hz => by simpa using (hn.2 z hz).2.2.le)⟩
  obtain ⟨j, hj, hpass⟩ := exists_test_depth hl hP
  let U := fun n => Metric.ball (0 : ℂ) (j n)
  have hU : ∀ᶠ n in l, ∀ i : Fin 2, U n ⊆ returnDomain f r Y p u n i ∧
      InjOn (returnMap f r Y p u n i) (U n) :=
    hpass.mono fun n hn i => ⟨Metric.ball_subset_closedBall.trans (hn i).1,
      (hn i).2.mono Metric.ball_subset_closedBall⟩
  refine ⟨U, hU, fun i => ⟨isOpen_univ, hU.mono ?_, ?_, (returnMap_convergence h i).2.2.2⟩⟩
  · intro n hn
    exact ⟨Metric.isOpen_ball, fun z hz => (returnMap_holomorphic f r Y p u n i
      (h.2.1 n).2.1).2 z ((hn i).1 hz)⟩
  · intro K hK _
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    obtain ⟨N, hN⟩ := exists_nat_ge R
    exact ((tendsto_atTop.1 hj) N).mono fun n hn =>
      hR.trans (Metric.ball_subset_ball (hN.trans (by exact_mod_cast hn)))

private theorem inverse_translation_convergence {l : Filter ℕ} [l.NeBot]
    {U : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {a : ℂ}
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l U F univ (fun z => z + a))
    (hi : ∀ᶠ n in l, InjOn (F n) (U n)) :
    HolomorphicConvergence (M := .plane) (N := .plane) l (fun n => F n '' U n)
      (fun n => chartInverse (U n) (F n)) univ (fun z => z + -a) := by
  have e : LeftInverse (fun z : ℂ => z + -a) (fun z => z + a) := by
    intro z
    change z + _ + _ = z
    simp [add_assoc]
  have e' : RightInverse (fun z : ℂ => z + -a) (fun z => z + a) := by
    intro z
    change z + _ + _ = z
    simp [add_assoc]
  have hcov : (fun z : ℂ => z + a) '' univ = univ := by rw [image_univ, e'.surjective.range_eq]
  have hident : chartInverse univ (fun z : ℂ => z + a) = fun z => z + -a := by
    funext z
    obtain ⟨w, rfl⟩ := e'.surjective z
    exact (e.injective.injOn.leftInvOn_invFunOn (mem_univ w)).trans (e w).symm
  simpa only [hcov, hident] using
    (inverseOnCompacta (M := .plane) (N := .plane) h e.injective.injOn hi)

private theorem near_translation_mapsTo {F : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (h : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖F z - (z + a)‖ < 1) :
    MapsTo F (Metric.closedBall 0 R) (Metric.closedBall 0 (R + ‖a‖ + 1)) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
  calc
    ‖F z‖ = ‖(F z - (z + a)) + (z + a)‖ := by rw [sub_add_cancel]
    _ ≤ ‖F z - (z + a)‖ + ‖z + a‖ := norm_add_le ..
    _ ≤ R + ‖a‖ + 1 := by
      linarith [h z (by simpa [Metric.mem_closedBall] using hz), norm_add_le z a]

private theorem translation_convergence_comp {l : Filter ℕ} [l.NeBot]
    {D E : ℕ → Set ℂ} {F H : ℕ → ℂ → ℂ} {a b : ℂ}
    (hf : HolomorphicConvergence (M := .plane) (N := .plane) l D F univ (fun z => z + a))
    (hh : HolomorphicConvergence (M := .plane) (N := .plane) l E H univ (fun z => z + b)) :
    HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => compDomain (D n) (F n) (E n)) (fun n => H n ∘ F n) univ
      (fun z => z + (a + b)) := by
  refine ⟨isOpen_univ, ?_, ?_, ?_⟩
  · filter_upwards [hf.2.1, hh.2.1] with n hnF hnH
    have hcont : ContinuousOn (F n) (D n) :=
      continuousOn_of_forall_continuousAt fun z hz => (hnF.2 z hz).continuousAt
    exact ⟨hcont.isOpen_inter_preimage hnF.1 hnH.1, fun z hz =>
      (hnH.2 _ hz.2).comp z (hnF.2 _ hz.1)⟩
  · intro K hK _
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    have hKR := hR.trans Metric.ball_subset_closedBall
    have hRC := isCompact_closedBall (0 : ℂ) R
    have hLC := isCompact_closedBall (0 : ℂ) (R + ‖a‖ + 1)
    filter_upwards [hf.2.2.1 K hK (subset_univ _), hf.2.2.2 _ hRC (subset_univ _) 1 zero_lt_one,
      hh.2.2.1 _ hLC (subset_univ _)] with n hD hv hE
    exact fun z hz => ⟨hD hz, hE (near_translation_mapsTo
      (fun x hx => by simpa [distance, dist_eq_norm] using hv x hx) (hKR hz))⟩
  · intro K hK _ ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    have hKR := hR.trans Metric.ball_subset_closedBall
    have hRC := isCompact_closedBall (0 : ℂ) R
    have hLC := isCompact_closedBall (0 : ℂ) (R + ‖a‖ + 1)
    filter_upwards [hf.2.2.2 _ hRC (subset_univ _) 1 zero_lt_one,
      hf.2.2.2 K hK (subset_univ _) (ε / 2) (half_pos hε),
      hh.2.2.2 _ hLC (subset_univ _) (ε / 2) (half_pos hε)] with n hv hnF hnH
    intro z hz
    have hz' := near_translation_mapsTo (F := F n) (a := a) (R := R) (fun x hx => by simpa [distance, dist_eq_norm] using hv x hx) (hKR hz)
    calc
      dist ((H n ∘ F n) z) (z + (a + b)) ≤
          dist (H n (F n z)) (F n z + b) + dist (F n z + b) (z + a + b) := by
        rw [add_assoc]
        exact dist_triangle ..
      _ < ε := by
        rw [dist_add_right]
        have h₁ : dist (F n z) (z + a) < ε / 2 := hnF z hz
        have h₂ : dist (H n (F n z)) (F n z + b) < ε / 2 := hnH (F n z) hz'
        linarith

private theorem word_convergence {l : Filter ℕ} [l.NeBot]
    {D : ℕ → Step → Set ℂ} {G : ℕ → Step → ℂ → ℂ} {A B : ℂ}
    (h : ∀ s : Step, HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => D n s) (fun n => G n s) univ (fun z => z + latticeVector A B (stepIndex s)))
    (w : Word) :
    HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => wordDomain (D n) (G n) w) (fun n => wordMap (G n) w) univ
      (fun z => z + latticeVector A B (wordIndex w)) := by
  induction w with
  | nil =>
    refine ⟨isOpen_univ, Eventually.of_forall (fun _ => ⟨isOpen_univ, fun z _ => differentiableAt_id⟩), ?_, ?_⟩
    · exact fun _ _ hK => Eventually.of_forall (fun _ => hK)
    · intro K hK hKU ε hε
      exact Eventually.of_forall fun n z hz => by simpa [wordMap, wordIndex, latticeVector, distance] using hε
  | cons s w ih =>
    simpa only [wordIndex, wordDomain, wordMap, latticeVector_add] using translation_convergence_comp (h s) ih

/-- Quantitative injectivity and disk coverage for the average once its
value and derivative are uniformly close to those of the identity. -/
theorem image_of_close_to_id {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : ∀ z ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℝ F z)
    (hval : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖F z - z‖ ≤ R / 4)
    (hder : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖fderiv ℝ F z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    InjOn F (disk 0 R) ∧ disk 0 (R / 2) ⊆ F '' disk 0 R := by
  let K := Metric.closedBall (0 : ℂ) R
  let E := fun z => F z - z
  have hE (x y : ℂ) (hx : x ∈ K) (hy : y ∈ K) : ‖E y - E x‖ ≤ 1 / 2 * ‖y - x‖ := by
    apply (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun z => fderiv ℝ F z - ContinuousLinearMap.id ℝ ℂ) _ hder hx hy
    intro z hz
    exact (((hF z hz).hasFDerivAt).sub (hasFDerivAt_id z)).hasFDerivWithinAt
  constructor
  · intro x hx y hy he
    have hb := hE x y (Metric.ball_subset_closedBall hx) (Metric.ball_subset_closedBall hy)
    have hrewrite : E y - E x = -(y - x) := by dsimp [E]; rw [he]; abel
    rw [hrewrite, norm_neg] at hb
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - x)]))).symm
  · intro y hy
    have hyn : ‖y‖ < R / 2 := by
      change dist y (0 : ℂ) < R / 2 at hy
      simpa using hy
    have hK : Metric.closedBall y (R / 4) ⊆ K := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      change dist z 0 ≤ R
      rw [dist_zero_right]
      calc
        ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le ..
        _ ≤ R := by linarith
    let T := fun z => y - E z
    have hT : MapsTo T (Metric.closedBall y (R / 4)) (Metric.closedBall y (R / 4)) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      have he : T z - y = - E z := by dsimp [T]; abel
      rw [he, norm_neg]
      exact hval z (hK hz)
    have hLip : LipschitzOnWith (1 / 2 : ℝ≥0) T (Metric.closedBall y (R / 4)) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx z hz
      have he : T x - T z = E z - E x := by dsimp [T]; abel
      rw [dist_eq_norm, he, dist_comm x z, dist_eq_norm]
      exact_mod_cast hE x z (hK hx) (hK hz)
    have hcontract : ContractingWith (1 / 2 : ℝ≥0)
        (hT.restrict T (Metric.closedBall y (R / 4)) (Metric.closedBall y (R / 4))) :=
      ⟨by norm_num, fun x z => hLip x.property z.property⟩
    obtain ⟨z, hz, hfix, _⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hT hcontract
      (Metric.mem_closedBall_self (by positivity : 0 ≤ R / 4)) (edist_ne_top _ _)
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz
      change dist z 0 < R
      rw [dist_zero_right, ← sub_add_cancel z y]
      exact (norm_add_le (z - y) y).trans_lt (by linarith)
    · have he : y - (F z - z) = z := hfix
      linear_combination -he

/-- A family of maps with eventual bounded images on each fixed disk. -/
private def BoundedFamilies (l : Filter ℕ) :=
  {F : ℕ → ℂ → ℂ // ∀ R : ℝ, ∃ T : ℝ, ∀ᶠ n in l,
    MapsTo (F n) (Metric.closedBall 0 R) (Metric.closedBall 0 T)}

private instance (l : Filter ℕ) : Setoid (BoundedFamilies l) where
  r F H := ∀ R : ℝ, ∀ᶠ n in l,
    EqOn (F.val n) (H.val n) (Metric.closedBall 0 R)
  iseqv := ⟨fun _ _ => Eventually.of_forall fun _ _ _ => rfl,
    fun h R => (h R).mono fun _ hn => hn.symm,
    fun h₁ h₂ R => ((h₁ R).and (h₂ R)).mono fun _ hn => hn.1.trans hn.2⟩

private def boundedOne (l : Filter ℕ) : BoundedFamilies l :=
  ⟨fun _ => id, fun R => ⟨R, Eventually.of_forall fun _ => mapsTo_id _⟩⟩

private def boundedComp {l : Filter ℕ} (F H : BoundedFamilies l) : BoundedFamilies l :=
  ⟨fun n => F.val n ∘ H.val n, fun R => by
    obtain ⟨T, hT⟩ := H.property R
    obtain ⟨U, hU⟩ := F.property T
    exact ⟨U, (hT.and hU).mono fun _ hh => hh.2.comp hh.1⟩⟩

private theorem boundedComp_congr {l : Filter ℕ} {F F' H H' : BoundedFamilies l}
    (hF : F ≈ F') (hH : H ≈ H') : boundedComp F H ≈ boundedComp F' H' := by
  intro R
  obtain ⟨T, hT⟩ := H.property R
  filter_upwards [hT, hF T, hH R] with n hm he₁ he₂
  intro z hz
  exact (he₁ (hm hz)).trans (congrArg (F'.val n) (he₂ hz))

private def LocalMaps (l : Filter ℕ) := Quotient (inferInstance : Setoid (BoundedFamilies l))

private def localMap {l : Filter ℕ} (F : BoundedFamilies l) : LocalMaps l :=
  Quotient.mk _ F

private instance (l : Filter ℕ) : Monoid (LocalMaps l) where
  one := localMap (boundedOne l)
  mul := Quotient.map₂ boundedComp (fun _ _ h₁ _ _ h₂ => boundedComp_congr h₁ h₂)
  one_mul := by
    intro a
    induction a using Quotient.inductionOn
    apply Quotient.sound
    exact fun R => Eventually.of_forall fun _ _ _ => rfl
  mul_one := by
    intro a
    induction a using Quotient.inductionOn
    apply Quotient.sound
    exact fun R => Eventually.of_forall fun _ _ _ => rfl
  mul_assoc := by
    intro a b c
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    apply Quotient.sound
    exact fun R => Eventually.of_forall fun _ _ _ => rfl

private def boundedFamily {l : Filter ℕ} [l.NeBot]
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {a : ℂ}
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l D F univ (fun z => z + a)) :
    BoundedFamilies l :=
  ⟨F, fun R => ⟨R + ‖a‖ + 1, (derivative_on_balls h R zero_lt_one).mono fun _ hn =>
    near_translation_mapsTo (fun z hz => (hn.2 z hz).2.1)⟩⟩

private def boundedWord {l : Filter ℕ} (G : Step → BoundedFamilies l) :
    Word → BoundedFamilies l
  | [] => boundedOne l
  | s :: w => boundedComp (boundedWord G w) (G s)

private theorem boundedWord_val {l : Filter ℕ} (G : Step → BoundedFamilies l)
    (w : Word) (n : ℕ) :
    (boundedWord G w).val n = wordMap (fun s => (G s).val n) w := by
  induction w with
  | nil => rfl
  | cons s w ih => change (boundedWord G w).val n ∘ (G s).val n = _; rw [ih]; rfl

private theorem localMap_comp {l : Filter ℕ} (F H : BoundedFamilies l) :
    localMap (boundedComp F H) = localMap F * localMap H := rfl

private theorem local_word_index {l : Filter ℕ} (G : Step → BoundedFamilies l)
    (U : Fin 2 → (LocalMaps l)ˣ) (hc : Commute (U 0) (U 1))
    (hU : ∀ s : Step, localMap (G s) =
      ((if s.2 then U s.1 else (U s.1)⁻¹) : (LocalMaps l)ˣ).val)
    (w : Word) :
    localMap (boundedWord G w) = ((U 0 ^ (wordIndex w).1 * U 1 ^ (wordIndex w).2) :
      (LocalMaps l)ˣ).val := by
  have hs (s : Step) : (if s.2 then U s.1 else (U s.1)⁻¹) =
      U 0 ^ (stepIndex s).1 * U 1 ^ (stepIndex s).2 := by
    rcases s with ⟨i, b⟩
    fin_cases i <;> cases b <;> simp [stepIndex, basisStep]
  induction w with
  | nil => simp [wordIndex, boundedWord]; rfl
  | cons s w ih =>
    rw [boundedWord, localMap_comp, ih, hU, hs, ← Units.val_mul]
    congr 1
    simp only [wordIndex, Prod.fst_add, Prod.snd_add, zpow_add]
    have hcomm := (hc.zpow_zpow (stepIndex s).1 (wordIndex w).2).eq
    calc
      _ = U 0 ^ (wordIndex w).1 * (U 1 ^ (wordIndex w).2 * U 0 ^ (stepIndex s).1) *
          U 1 ^ (stepIndex s).2 := by simp only [mul_assoc]
      _ = U 0 ^ (wordIndex w).1 * (U 0 ^ (stepIndex s).1 * U 1 ^ (wordIndex w).2) *
          U 1 ^ (stepIndex s).2 := by rw [hcomm]
      _ = (U 0 ^ (wordIndex w).1 * U 0 ^ (stepIndex s).1) *
          (U 1 ^ (wordIndex w).2 * U 1 ^ (stepIndex s).2) := by simp only [mul_assoc]
      _ = _ := by
        rw [((Commute.refl (U 0)).zpow_zpow (wordIndex w).1 (stepIndex s).1).eq,
          ((Commute.refl (U 1)).zpow_zpow (wordIndex w).2 (stepIndex s).2).eq]

private theorem returnMap_semiconj {d : ℕ} (f : Rat d) (r : ℕ → ℝ)
    (Y : ℕ → ℂ → S) (p u : ℕ → ℕ) (n : ℕ) (i : Fin 2) {z : ℂ}
    (hz : z ∈ returnDomain f r Y p u n i) :
    returnMap f r Y p u n i z ∈ disk 0 (r n) ∧
    Y n (returnMap f r Y p u n i z) = ratIterate f (returnTime p u i n) (Y n z) := by
  exact ⟨(surjOn_image (Y n) (disk 0 (r n))).mapsTo_invFunOn hz.2,
    (surjOn_image (Y n) (disk 0 (r n))).rightInvOn_invFunOn hz.2⟩

private theorem returnMap_commute {d : ℕ} {f : Rat d} {r : ℕ → ℝ}
    {Y : ℕ → ℂ → S} {p u : ℕ → ℕ} {n : ℕ} {i j : Fin 2} {z : ℂ}
    (hY : InjOn (Y n) (disk 0 (r n)))
    (hi : z ∈ returnDomain f r Y p u n i) (hj : z ∈ returnDomain f r Y p u n j)
    (hij : returnMap f r Y p u n i z ∈ returnDomain f r Y p u n j)
    (hji : returnMap f r Y p u n j z ∈ returnDomain f r Y p u n i) :
    returnMap f r Y p u n i (returnMap f r Y p u n j z) =
      returnMap f r Y p u n j (returnMap f r Y p u n i z) := by
  have H₁ := returnMap_semiconj f r Y p u n i hi
  have H₂ := returnMap_semiconj f r Y p u n j hj
  have H₃ := returnMap_semiconj f r Y p u n i hji
  have H₄ := returnMap_semiconj f r Y p u n j hij
  apply hY H₃.1 H₄.1
  rw [H₃.2, H₄.2, H₁.2, H₂.2]
  exact (Function.Commute.iterate_iterate (Function.Commute.refl f.val) _ _) _

theorem _root_.YeChenII.translationWords : translationWords_type := by
  intro d l _ hl hd f μ r Y p u A B ν h
  obtain ⟨U, hU, hPos⟩ := restrict_return_maps hl h
  let F := fun (n : ℕ) (i : Fin 2) => returnMap f r Y p u n i
  let D := fun (n : ℕ) (s : Step) => if s.2 then U n else F n s.1 '' U n
  let G := fun (n : ℕ) (s : Step) =>
    if s.2 then F n s.1 else chartInverse (U n) (F n s.1)
  have hNeg (i : Fin 2) := inverse_translation_convergence (hPos i)
    (hU.mono fun n hn => (hn i).2)
  have hStep (s : Step) : HolomorphicConvergence (M := .plane) (N := .plane) l
      (fun n => D n s) (fun n => G n s) univ (fun z => z + latticeVector A B (stepIndex s)) := by
    rcases s with ⟨i, b⟩
    cases b
    · simpa [D, G, F, stepIndex, latticeVector, add_comm] using hNeg i
    · simpa [D, G, F, stepIndex] using hPos i
  refine ⟨D, G, hU.mono ?_,
    fun w R ε hε => derivative_on_balls (word_convergence hStep w) R hε, ?_, ?_⟩
  · intro n hn i
    change U n ⊆ returnDomain f r Y p u n i ∧
      EqOn (F n i) (F n i) (U n) ∧
      MapsTo (chartInverse (U n) (F n i)) (F n i '' U n) (U n) ∧
      LeftInvOn (F n i) (chartInverse (U n) (F n i)) (F n i '' U n) ∧ InjOn (F n i) (U n)
    exact ⟨(hn i).1, fun _ _ => rfl, (surjOn_image (F n i) (U n)).mapsTo_invFunOn,
      (surjOn_image (F n i) (U n)).rightInvOn_invFunOn, (hn i).2⟩
  · let g := fun s => boundedFamily (hStep s)
    let units (i : Fin 2) : (LocalMaps l)ˣ := {
      val := localMap (g (i, true))
      inv := localMap (g (i, false))
      val_inv := by
        change localMap (boundedComp (g (i, true)) (g (i, false))) = localMap (boundedOne l)
        apply Quotient.sound
        intro R
        have htest : ∀ᶠ n in l, Metric.closedBall (0 : ℂ) R ⊆ F n i '' U n :=
          (hNeg i).2.2.1 _ (isCompact_closedBall _ _) (subset_univ _)
        refine htest.mono ?_
        intro n hn z hz
        exact (surjOn_image (F n i) (U n)).rightInvOn_invFunOn (hn hz)
      inv_val := by
        change localMap (boundedComp (g (i, false)) (g (i, true))) = localMap (boundedOne l)
        apply Quotient.sound
        intro R
        filter_upwards [hU, (hPos i).2.2.1 _ (isCompact_closedBall _ _) (subset_univ _)] with n hUn hn
        intro z hz
        exact (hUn i).2.leftInvOn_invFunOn (hn hz)
    }
    have hc : Commute (units 0) (units 1) := by
      apply Units.ext
      change localMap (boundedComp (g (0, true)) (g (1, true))) =
        localMap (boundedComp (g (1, true)) (g (0, true)))
      apply Quotient.sound
      intro R
      have hdom (i j : Fin 2) := (translation_convergence_comp (hPos i) (hPos j)).2.2.1
        (Metric.closedBall 0 R) (isCompact_closedBall _ _) (subset_univ _)
      filter_upwards [hU, hdom 0 1, hdom 1 0] with n hUn h01 h10
      intro z hz
      exact returnMap_commute (h.2.1 n).2.1.2
        ((hUn 0).1 (h01 hz).1) ((hUn 1).1 (h10 hz).1)
        ((hUn 1).1 (h01 hz).2) ((hUn 0).1 (h10 hz).2)
    have hug (s : Step) : localMap (g s) =
        ((if s.2 then units s.1 else (units s.1)⁻¹) : (LocalMaps l)ˣ).val := by
      rcases s with ⟨i, b⟩
      cases b <;> rfl
    intro w v he R
    have heq : localMap (boundedWord g w) = localMap (boundedWord g v) := by
      rw [local_word_index g units hc hug w, local_word_index g units hc hug v, he]
    have hrel := Quotient.exact heq
    refine (hrel R).mono fun n hn => ?_
    rw [boundedWord_val, boundedWord_val] at hn
    exact hn

  · intro w k
    have hd := coordinateDerivativeConvergence (word_convergence hStep w) () () k
    simp only [coordinateDomain, chart, PartialEquiv.refl_source, PartialEquiv.refl_target,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, preimage_id_eq, preimage_univ,
      inter_univ, univ_inter, id_eq] at hd
    exact hd

private def translationBasis {A B : ℂ} (h : RtTranslationsSpec.TranslationDirectionsIndependent A B) :
    Module.Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank' ![A, B] h (by simp [Complex.finrank_real_complex])

private theorem translationBasis_zero {A B : ℂ}
    (h : RtTranslationsSpec.TranslationDirectionsIndependent A B) : translationBasis h 0 = A := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ![A, B] h _) _

private theorem translationBasis_one {A B : ℂ}
    (h : RtTranslationsSpec.TranslationDirectionsIndependent A B) : translationBasis h 1 = B := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ![A, B] h _) _

private theorem lattice_cover {A B : ℂ}
    (h : RtTranslationsSpec.TranslationDirectionsIndependent A B) (z : ℂ) :
    ∃ m : LatticeIndex, ‖z + latticeVector A B m‖ ≤ ‖A‖ + ‖B‖ := by
  let b := translationBasis h
  let x := b.repr z 0
  let y := b.repr z 1
  have hz : z = x • A + y • B := by
    have hz := b.sum_repr z
    rw [Fin.sum_univ_two] at hz
    exact (by simpa [x, y, b, translationBasis_zero, translationBasis_one] using hz.symm)
  refine ⟨(-⌊x⌋, -⌊y⌋), ?_⟩
  rw [hz]
  change ‖x • A + y • B + ((-⌊x⌋) • A + (-⌊y⌋) • B)‖ ≤ _
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_neg, Int.cast_neg]
  have he : x • A + y • B + ((- (⌊x⌋ : ℤ) : ℝ) • A + (- (⌊y⌋ : ℤ) : ℝ) • B) =
      (x - (⌊x⌋ : ℤ)) • A + (y - (⌊y⌋ : ℤ)) • B := by
    simp only [sub_smul, neg_smul]; abel
  rw [he]
  calc
    _ ≤ ‖(x - (⌊x⌋ : ℤ)) • A‖ + ‖(y - (⌊y⌋ : ℤ)) • B‖ := norm_add_le ..
    _ ≤ _ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      change |Int.fract x| * ‖A‖ + |Int.fract y| * ‖B‖ ≤ _
      rw [abs_of_nonneg (Int.fract_nonneg x), abs_of_nonneg (Int.fract_nonneg y)]
      exact add_le_add ((mul_le_mul_of_nonneg_right (Int.fract_lt_one x).le (norm_nonneg _)).trans_eq (one_mul _))
        ((mul_le_mul_of_nonneg_right (Int.fract_lt_one y).le (norm_nonneg _)).trans_eq (one_mul _))

private theorem finite_lattice_ball {A B : ℂ}
    (h : RtTranslationsSpec.TranslationDirectionsIndependent A B) (R : ℝ) :
    {m : LatticeIndex | ‖latticeVector A B m‖ ≤ R}.Finite := by
  let b := translationBasis h
  have hcoord (m : LatticeIndex) (i : Fin 2) :
      b.coord i (latticeVector A B m) = if i = 0 then (m.1 : ℝ) else (m.2 : ℝ) := by
    rw [latticeVector, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
    have h₀ : b 0 = A := translationBasis_zero h
    have h₁ : b 1 = B := translationBasis_one h
    calc
      _ = b.coord i ((m.1 : ℝ) • b 0 + (m.2 : ℝ) • b 1) := by rw [h₀, h₁]
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        fin_cases i <;> simp [Module.Basis.coord_apply, Module.Basis.repr_self]
  have hb (i : Fin 2) :
      ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ‖b.coord i z‖ ≤ C := by
    have hcont := (b.coord i).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) R).image hcont).isBounded.subset_closedBall 0
    refine ⟨C, ?_⟩
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall] using hz
    have hc := hC (mem_image_of_mem _ hz')
    simpa [Metric.mem_closedBall] using hc
  obtain ⟨C₀, h₀⟩ := hb 0
  obtain ⟨C₁, h₁⟩ := hb 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge C₀
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge C₁
  refine ((Set.finite_Icc (a := -(N₀ : ℤ)) (b := N₀)).prod
    (Set.finite_Icc (a := -(N₁ : ℤ)) (b := N₁))).subset ?_
  intro m hm
  have h₀' := (h₀ _ hm).trans hN₀
  have h₁' := (h₁ _ hm).trans hN₁
  rw [hcoord, ite_eq_left rfl, Real.norm_eq_abs, abs_le] at h₀'
  rw [hcoord, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Real.norm_eq_abs, abs_le] at h₁'
  exact ⟨⟨by exact_mod_cast h₀'.1, by exact_mod_cast h₀'.2⟩,
    ⟨by exact_mod_cast h₁'.1, by exact_mod_cast h₁'.2⟩⟩

private theorem cutoff_reindex_on_disk {d : ℕ} {l : Filter ℕ}
    {f : Rat d} {r Y p u A B D G}
    (h : TranslationWords l f r Y p u A B D G)
    {s : Finset LatticeIndex} {ρ : ℂ → ℝ} {R C support : ℝ}
    (hs : ∀ m, m ∈ s ↔ ‖latticeVector A B m‖ ≤ R + C)
    (hρ : ∀ z, support < ‖z‖ → ρ z = 0)
    (hR : 2 * (‖A‖ + ‖B‖ + 1) < R)
    (hC : support + 2 * ‖A‖ + 2 * ‖B‖ + 10 < C) :
    ∀ᶠ n in l, let M := fun m => wordMap (G n) (indexWord m)
      ∀ i : Fin 2, ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2),
        z ∈ D n (i, true) ∧ returnMap f r Y p u n i z ∈ disk 0 R ∧
        (cutoffDenominator s ρ M z ≠ 0 →
          cutoffAverage s ρ M A B (returnMap f r Y p u n i z) =
            cutoffAverage s ρ M A B z + latticeVector A B (basisStep i)) := by
  apply Filter.eventually_all.mpr
  intro i
  let k := basisStep i
  have hk : ‖latticeVector A B k‖ ≤ ‖A‖ + ‖B‖ := by
    fin_cases i <;> simp [k, latticeVector, basisStep, norm_nonneg]
  have hGen := h.2.1 [(i, true)] (R / 2) 1 zero_lt_one
  have hs₁ := s.eventually_all.mpr fun m hm =>
    h.2.1 (indexWord (m + k)) (R / 2) 1 zero_lt_one
  have hs₂ := s.eventually_all.mpr fun m hm =>
    h.2.1 (indexWord m) (R / 2) 1 zero_lt_one
  have hs₃ := s.eventually_all.mpr fun m hm =>
    h.2.2.1 ((i, true) :: indexWord m) (indexWord (m + k))
      (by simp [wordIndex, stepIndex, k, wordIndex_indexWord, add_comm]) (R / 2)
  filter_upwards [h.1, hGen, hs₁, hs₂, hs₃] with n hn hgen hs₁ hs₂ hs₃
  intro z hz
  have hzD : z ∈ D n (i, true) := (hgen.1 hz).1
  have he := (hn i).2.1 hzD
  have hnear : ‖G n (i, true) z - (z + latticeVector A B k)‖ < 1 := by
    simpa [wordMap, wordIndex, stepIndex, k] using (hgen.2 z hz).2.1
  have hzn : ‖z‖ ≤ R / 2 := by simpa [Metric.mem_closedBall] using hz
  refine ⟨hzD, ?_, ?_⟩
  · rw [← he]
    change dist (G n (i, true) z) 0 < R
    rw [dist_zero_right]
    calc
      _ ≤ ‖G n (i, true) z - (z + latticeVector A B k)‖ + ‖z + latticeVector A B k‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (G n (i, true) z - (z + latticeVector A B k)) (z + latticeVector A B k)
      _ < R := by linarith [norm_add_le z (latticeVector A B k)]
  · intro hd
    rw [← he]
    apply cutoffAverage_shift _ _ _ _ _ _ _ k _ _ _ hd
    · intro m hm
      exact hs₃ m hm hz
    · intro m hm hnm
      apply cutoffWeight_eq_zero hρ
      · simpa only [wordIndex_indexWord] using ((hs₁ m hm).2 z hz).2.1
      · have hlarge := lt_of_not_ge (fun hh => hnm ((hs _).mpr hh))
        linarith [norm_nonneg A, norm_nonneg B]
    · intro m hm hnm
      apply cutoffWeight_eq_zero hρ
      · simpa only [wordIndex_indexWord] using ((hs₂ m hm).2 z hz).2.1
      · have hlarge := lt_of_not_ge (fun hh => hnm ((hs _).mpr hh))
        have htri : ‖latticeVector A B (m - k)‖ ≤ ‖latticeVector A B m‖ + ‖latticeVector A B k‖ := by
          have hsub : latticeVector A B (m - k) = latticeVector A B m - latticeVector A B k := by
            rw [eq_sub_iff_add_eq, ← latticeVector_add, sub_add_cancel]
          rw [hsub]
          exact norm_sub_le ..
        linarith [norm_nonneg A, norm_nonneg B]

private theorem real_fderiv_error {F : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ F z) :
    ‖fderiv ℝ F z - ContinuousLinearMap.id ℝ ℂ‖ = ‖deriv F z - 1‖ := by
  have hd := h.hasDerivAt
  have he := hd.sub (hasDerivAt_id z)
  have hc := (he.hasFDerivAt.restrictScalars ℝ).fderiv
  have hr := ((hd.hasFDerivAt.restrictScalars ℝ).sub (hasFDerivAt_id z)).fderiv
  have hEq : fderiv ℝ F z - ContinuousLinearMap.id ℝ ℂ =
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv F z - 1)).restrictScalars ℝ := by
    rw [← hc, hr, (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  rw [hEq, ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]

private theorem compact_uniform_near {X E H : Type*} [TopologicalSpace X] [MetricSpace E]
    [MetricSpace H] {K : Set X} (hK : IsCompact K) {L : X → E} (hL : Continuous L)
    (J : E → H) (hJ : ∀ z ∈ K, ContinuousAt J (L z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ y, dist (L z) y < δ → dist (J (L z)) (J y) < ε := by
  have hr := (hK.image hL).uniformContinuousAt_of_continuousAt J
    (by rintro a ⟨z, hz, rfl⟩; exact hJ z hz) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp hr
  exact ⟨δ, hδ, fun z hz y hy => h hy (mem_image_of_mem _ hz)⟩

private theorem cutoffAverage_fixed {l : Filter ℕ}
    {M : ℕ → LatticeIndex → ℂ → ℂ} {A B : ℂ} {s : Finset LatticeIndex}
    {ρ : ℂ → ℝ} {R : ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hlim : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      (∑ m ∈ s, ρ (z + latticeVector A B m)) ≠ 0)
    (hden : ∀ᶠ n in l, ∀ z ∈ Metric.closedBall (0 : ℂ) R, cutoffDenominator s ρ (M n) z ≠ 0)
    (hM : ∀ m ∈ s, ∀ ε > 0, ∀ᶠ n in l, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      AnalyticAt ℂ (M n m) z ∧
      ‖M n m z - (z + latticeVector A B m)‖ < ε ∧ ‖deriv (M n m) z - 1‖ < ε) :
    ∀ ε > 0, ∀ᶠ n in l,
      ContDiffOn ℝ ∞ (cutoffAverage s ρ (M n) A B) (disk 0 R) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) R,
        DifferentiableAt ℝ (cutoffAverage s ρ (M n) A B) z ∧
        ‖cutoffAverage s ρ (M n) A B z - z‖ < ε ∧
        ‖fderiv ℝ (cutoffAverage s ρ (M n) A B) z - ContinuousLinearMap.id ℝ ℂ‖ < ε) := by
  let E := s → ℂ
  let den : E → ℝ := fun a => ∑ m : s, ρ (a m)
  let avg : E → ℂ := fun a => (den a)⁻¹ • ∑ m : s, ρ (a m) • (a m - latticeVector A B m)
  let V : ℕ → ℂ → E := fun n z m => M n m z
  let L : ℂ → E := fun z m => z + latticeVector A B m
  let J₀ : ℂ →L[ℝ] E := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ
  let jet : E × (ℂ →L[ℝ] E) → ℂ × (ℂ →L[ℝ] ℂ) :=
    fun a => (avg a.1, (fderiv ℝ avg a.1).comp a.2)
  have hden_smooth : ContDiff ℝ ∞ den := by
    dsimp [den]
    exact ContDiff.sum fun i _ => hρ.comp (contDiff_apply ℝ (fun _ : s => ℂ) i)
  have havg {a : E} (ha : den a ≠ 0) : ContDiffAt ℝ ∞ avg a := by
    apply (hden_smooth.contDiffAt.inv ha).smul
    apply ContDiffAt.sum
    intro i _
    exact (hρ.comp (contDiff_apply ℝ (fun _ : s => ℂ) i)).contDiffAt.smul
      ((contDiff_apply ℝ (fun _ : s => ℂ) i).contDiffAt.sub contDiffAt_const)
  have hdenV (n : ℕ) (z : ℂ) : den (V n z) = cutoffDenominator s ρ (M n) z :=
    Finset.sum_coe_sort s (fun m => ρ (M n m z))
  have havgV (n : ℕ) : avg ∘ V n = cutoffAverage s ρ (M n) A B := by
    funext z
    simp only [Function.comp_apply, avg, cutoffAverage, hdenV, V]
    rw [Finset.sum_coe_sort s (fun m => ρ (M n m z) • (M n m z - latticeVector A B m))]
  have hL : Continuous L := continuous_pi fun i => continuous_id.add continuous_const
  have hDL (z : ℂ) : HasFDerivAt L J₀ z :=
    hasFDerivAt_pi.mpr fun i => (hasFDerivAt_id z).add_const _
  have hlim' (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) : den (L z) ≠ 0 := by
    change (∑ m : s, ρ (z + latticeVector A B m)) ≠ 0
    rw [Finset.sum_coe_sort s (fun m => ρ (z + latticeVector A B m))]
    exact hlim z hz
  have hLid {z : ℂ} (hz : den (L z) ≠ 0) : avg (L z) = z := by
    simp only [avg, L, add_sub_cancel_right, ← Finset.sum_smul]
    change (den (L z))⁻¹ • (den (L z)) • z = z
    rw [smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hjetL (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
      jet (L z, J₀) = (z, ContinuousLinearMap.id ℝ ℂ) := by
    refine Prod.ext (hLid (hlim' z hz)) ?_
    have he : avg ∘ L =ᶠ[𝓝 z] id :=
      ((hden_smooth.continuous.comp hL).continuousAt.eventually_ne (hlim' z hz)).mono
        fun w hw => hLid hw
    have hd := ((havg (hlim' z hz)).differentiableAt (by simp)).hasFDerivAt.comp z (hDL z)
    exact hd.fderiv.symm.trans ((he.fderiv_eq).trans (hasFDerivAt_id z).fderiv)
  intro ε hε
  have hJ (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
      ContinuousAt jet (L z, J₀) := by
    have hh := havg (hlim' z hz)
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have hf : ContinuousAt (@Prod.fst E (ℂ →L[ℝ] E)) (L z, J₀) := continuousAt_fst
    have h₁ : ContinuousAt (fun a : E × (ℂ →L[ℝ] E) => avg a.1) (L z, J₀) :=
      ContinuousAt.comp_of_eq hh.continuousAt hf rfl
    have h₂ : ContinuousAt (fun a : E × (ℂ →L[ℝ] E) => fderiv ℝ avg a.1) (L z, J₀) :=
      ContinuousAt.comp_of_eq (hh.continuousAt_fderiv hn) hf rfl
    exact h₁.prodMk (h₂.clm_comp continuousAt_snd)
  obtain ⟨δ, hδ, hj⟩ := compact_uniform_near (isCompact_closedBall (0 : ℂ) R)
    (hL.prodMk (continuous_const (y := J₀))) jet hJ hε
  have hwords := s.eventually_all.mpr fun m hm => hM m hm (δ / 2) (half_pos hδ)
  filter_upwards [hwords, hden] with n hn hnD
  have hD (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) : den (V n z) ≠ 0 :=
    (hdenV n z).trans_ne (hnD z hz)
  have hSmooth (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
      ContDiffAt ℝ ∞ (cutoffAverage s ρ (M n) A B) z := by
    rw [← havgV]
    apply (havg (hD z hz)).comp z
    exact contDiffAt_pi.mpr fun m => ((hn m m.property z hz).1.contDiffAt).restrict_scalars ℝ
  refine ⟨fun z hz => (hSmooth z (Metric.ball_subset_closedBall hz)).contDiffWithinAt, ?_⟩
  intro z hz
  let DV : ℂ →L[ℝ] E := ContinuousLinearMap.pi (fun m => fderiv ℝ (M n m) z)
  have hdV : HasFDerivAt (V n) DV z :=
    hasFDerivAt_pi.mpr fun m => (hn m m.property z hz).1.differentiableAt.restrictScalars ℝ |>.hasFDerivAt
  have hDistV : dist (L z) (V n z) < δ := by
    rw [dist_comm, dist_pi_lt_iff hδ]
    exact fun m => by simpa only [dist_eq_norm] using (hn m m.property z hz).2.1.trans (by linarith : δ / 2 < δ)
  have hDistD : dist J₀ DV < δ := by
    rw [dist_comm, dist_eq_norm]
    suffices he : ‖DV - J₀‖ ≤ δ / 2 by linarith
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro m
      change ‖(fderiv ℝ (M n m) z - ContinuousLinearMap.id ℝ ℂ) x‖ ≤ _
      exact ((fderiv ℝ (M n m) z - ContinuousLinearMap.id ℝ ℂ).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right
          (by rw [real_fderiv_error (hn m m.property z hz).1.differentiableAt]; exact (hn m m.property z hz).2.2.le)
          (norm_nonneg x))
  have hDist := hj z hz (V n z, DV) (by rw [Prod.dist_eq]; exact max_lt hDistV hDistD)
  have hDavg : fderiv ℝ (cutoffAverage s ρ (M n) A B) z =
      (fderiv ℝ avg (V n z)).comp DV := by
    rw [← havgV]
    exact (((havg (hD z hz)).differentiableAt (by simp)).hasFDerivAt.comp z hdV).fderiv
  rw [hjetL z hz, Prod.dist_eq] at hDist
  exact ⟨(hSmooth z hz).differentiableAt (by simp),
    by
      rw [← havgV]
      simpa [jet, dist_comm z, dist_eq_norm] using (max_lt_iff.mp hDist).1,
    by simpa [jet, ← hDavg, dist_comm (ContinuousLinearMap.id ℝ ℂ), dist_eq_norm] using (max_lt_iff.mp hDist).2⟩

private theorem one_le_cutoff {s : Finset LatticeIndex} {A B z : ℂ} {R cover C : ℝ}
    {ρ : ℂ → ℝ} {M : LatticeIndex → ℂ → ℂ}
    (hρ : ∀ z, 0 ≤ ρ z) (hplateau : ∀ z, ‖z‖ ≤ cover + 1 → ρ z = 1)
    (hcover : ∃ m, ‖z + latticeVector A B m‖ ≤ cover)
    (hz : ‖z‖ ≤ R) (hC : cover ≤ C)
    (hs : ∀ m, m ∈ s ↔ ‖latticeVector A B m‖ ≤ R + C)
    (hM : ∀ m ∈ s, ‖M m z - (z + latticeVector A B m)‖ < 1) :
    1 ≤ cutoffDenominator s ρ M z := by
  obtain ⟨m, hm⟩ := hcover
  have hm' : m ∈ s := by
    apply (hs _).mpr
    calc
      ‖latticeVector A B m‖ = ‖(z + latticeVector A B m) - z‖ := by congr 1; abel
      _ ≤ ‖z + latticeVector A B m‖ + ‖z‖ := norm_sub_le ..
      _ ≤ R + C := by linarith
  have hval : ρ (M m z) = 1 := by
    apply hplateau
    calc
      ‖M m z‖ ≤ ‖M m z - (z + latticeVector A B m)‖ + ‖z + latticeVector A B m‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (M m z - (z + latticeVector A B m)) (z + latticeVector A B m)
      _ ≤ cover + 1 := by linarith [hM m hm']
  rw [← hval]
  exact Finset.single_le_sum (f := fun i => ρ (M i z)) (fun i _ => hρ _) hm'

private theorem smooth_inverse_on_image {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hi : InjOn F U)
    (hder : ∀ z ∈ U, ‖fderiv ℝ F z - ContinuousLinearMap.id ℝ ℂ‖ < 1) :
    IsOpen (F '' U) ∧ ContDiffOn ℝ ∞ (chartInverse U F) (F '' U) := by
  have hlocal (x : ℂ) (hx : x ∈ U) :
      (F '' U) ∈ 𝓝 (F x) ∧ ContDiffAt ℝ ∞ (chartInverse U F) (F x) := by
    let L := fderiv ℝ F x
    have hL : Injective L := by
      intro v w hvw
      have hzero : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      have hnorm := (L - ContinuousLinearMap.id ℝ ℂ).le_opNorm (v - w)
      have hneg : (L - ContinuousLinearMap.id ℝ ℂ) (v - w) = -(v - w) := by simp [hzero]
      rw [hneg, norm_neg] at hnorm
      by_contra hne
      exact (not_lt_of_ge hnorm) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (hder x hx))
    let eL := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hL))
    have hf := (hF x hx).contDiffAt (hU.mem_nhds hx)
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have hd : HasFDerivAt F (eL : ℂ →L[ℝ] ℂ) x := by
      rw [ContinuousLinearEquiv.coe_ofBijective]
      exact (hf.differentiableAt hn).hasFDerivAt
    let e := hf.toOpenPartialHomeomorph F hd hn
    have htarget : F x ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target hd hn
    have hx' : e.symm (F x) = x := hf.localInverse_apply_image hd hn
    have hxU : e.symm (F x) ∈ U := by rw [hx']; exact hx
    have hnear : ∀ᶠ y in 𝓝 (F x), y ∈ e.target ∧ e.symm y ∈ U :=
      (show ∀ᶠ y in 𝓝 (F x), y ∈ e.target from e.open_target.mem_nhds htarget).and
        ((e.continuousAt_symm htarget) (hU.mem_nhds hxU))
    have hr (y : ℂ) (hy : y ∈ e.target) : F (e.symm y) = y := e.right_inv hy
    refine ⟨hnear.mono (fun y hy => ⟨e.symm y, hy.2, hr y hy.1⟩), ?_⟩
    apply (hf.to_localInverse hd hn).congr_of_eventuallyEq
    refine hnear.mono fun y hy => ?_
    change chartInverse U F y = e.symm y
    calc
      chartInverse U F y = chartInverse U F (F (e.symm y)) := congrArg _ (hr y hy.1).symm
      _ = e.symm y := hi.leftInvOn_invFunOn hy.2
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hlocal x hx).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hlocal x hx).2.contDiffWithinAt

theorem _root_.YeChenII.equivariantAverage : equivariantAverage_type := by
  classical
  intro d l _ hl f r Y p u A B D G hi h
  let cover := ‖A‖ + ‖B‖
  have hc0 : 0 ≤ cover := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let bump : ContDiffBump (0 : ℂ) := {
    rIn := cover + 1
    rOut := cover + 3
    rIn_pos := by linarith
    rIn_lt_rOut := by linarith
  }
  let ρ : ℂ → ℝ := bump
  let support := cover + 3
  let C := support + 2 * ‖A‖ + 2 * ‖B‖ + 11
  have hC : support + 2 * ‖A‖ + 2 * ‖B‖ + 10 < C := by dsimp [C]; linarith
  have hCc : cover ≤ C := by dsimp [C, support]; linarith [norm_nonneg A, norm_nonneg B]
  have hρ : ContDiff ℝ ∞ ρ := bump.contDiff
  have hρn (z : ℂ) : 0 ≤ ρ z := bump.nonneg
  have hplateau (z : ℂ) (hz : ‖z‖ ≤ cover + 1) : ρ z = 1 :=
    bump.one_of_mem_closedBall (by simpa [bump, Metric.mem_closedBall] using hz)
  have hsupport (z : ℂ) (hz : support < ‖z‖) : ρ z = 0 := by
    apply bump.zero_of_le_dist
    simpa [bump, support] using hz.le
  let R := fun (k : ℕ) => 2 * (cover + 1) + 4 + (k : ℝ)
  have hR (k : ℕ) : 2 * (cover + 1) < R k := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR4 (k : ℕ) : 4 ≤ R k := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let s := fun k => (finite_lattice_ball hi (R k + C)).toFinset
  have hs (k : ℕ) (m : LatticeIndex) : m ∈ s k ↔ ‖latticeVector A B m‖ ≤ R k + C :=
    Set.Finite.mem_toFinset _
  let M := fun n m => wordMap (G n) (indexWord m)
  let avg := fun k n => cutoffAverage (s k) ρ (M n) A B
  let δ := fun (k : ℕ) => (1 : ℝ) / ((k : ℝ) + 2)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδle (k : ℕ) : δ k ≤ 1 / 2 := by
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let Test := fun k n =>
    (∀ z ∈ Metric.closedBall (0 : ℂ) (R k), 1 ≤ cutoffDenominator (s k) ρ (M n) z) ∧
    ContDiffOn ℝ ∞ (avg k n) (disk 0 (R k)) ∧
    InjOn (avg k n) (disk 0 (R k)) ∧
    disk 0 (R k / 2) ⊆ avg k n '' disk 0 (R k) ∧
    (∀ i : Fin 2, ∀ z ∈ Metric.closedBall (0 : ℂ) (R k / 2),
      z ∈ D n (i, true) ∧ returnMap f r Y p u n i z ∈ disk 0 (R k) ∧
      avg k n (returnMap f r Y p u n i z) = avg k n z + latticeVector A B (basisStep i)) ∧
    ∀ z ∈ Metric.closedBall (0 : ℂ) (R k),
      ‖avg k n z - z‖ < δ k ∧ ‖fderiv ℝ (avg k n) z - ContinuousLinearMap.id ℝ ℂ‖ < δ k
  have hTest (k : ℕ) : ∀ᶠ n in l, Test k n := by
    have hW (m : LatticeIndex) (hm : m ∈ s k) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ n in l, ∀ z ∈ Metric.closedBall (0 : ℂ) (R k),
          AnalyticAt ℂ (M n m) z ∧ ‖M n m z - (z + latticeVector A B m)‖ < ε ∧
            ‖deriv (M n m) z - 1‖ < ε := by
      refine (h.2.1 (indexWord m) (R k + 1) ε hε).mono ?_
      intro n hn z hz
      have hzo : z ∈ Metric.ball (0 : ℂ) (R k + 1) :=
        Metric.closedBall_subset_ball (lt_add_one _) hz
      have ha : DifferentiableOn ℂ (M n m) (Metric.ball 0 (R k + 1)) :=
        fun w hw => (hn.2 w (Metric.ball_subset_closedBall hw)).1.differentiableWithinAt
      have he := (hn.2 z (Metric.ball_subset_closedBall hzo)).2
      exact ⟨ha.analyticOnNhd Metric.isOpen_ball z hzo, by simpa only [M, wordIndex_indexWord] using he⟩
    have hDen : ∀ᶠ n in l, ∀ z ∈ Metric.closedBall (0 : ℂ) (R k),
        1 ≤ cutoffDenominator (s k) ρ (M n) z := by
      refine ((s k).eventually_all.mpr fun m hm => hW m hm 1 zero_lt_one).mono ?_
      intro n hn z hz
      exact one_le_cutoff hρn hplateau (lattice_cover hi z)
        (by simpa [Metric.mem_closedBall] using hz) hCc (hs k) (fun m hm => (hn m hm z hz).2.1)
    have hLimit (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (R k)) :
        (∑ m ∈ s k, ρ (z + latticeVector A B m)) ≠ 0 := by
      have hd := one_le_cutoff (M := fun m z => z + latticeVector A B m) hρn hplateau
        (lattice_cover hi z) (by simpa [Metric.mem_closedBall] using hz) hCc (hs k)
        (fun _ _ => by simp)
      exact ne_of_gt (zero_lt_one.trans_le hd)
    have hAvg := cutoffAverage_fixed hρ hLimit (hDen.mono fun n hn z hz =>
      ne_of_gt (zero_lt_one.trans_le (hn z hz))) hW (δ k) (hδ k)
    have hEq := cutoff_reindex_on_disk h (hs k) hsupport (hR k) hC
    filter_upwards [hDen, hAvg, hEq] with n hnDen hnAvg hnEq
    have him := image_of_close_to_id (R := R k) (F := avg k n) (by linarith [hR4 k])
      (fun z hz => (hnAvg.2 z hz).1)
      (fun z hz => (hnAvg.2 z hz).2.1.le.trans (by linarith [hδle k, hR4 k]))
      (fun z hz => (hnAvg.2 z hz).2.2.le.trans (hδle k))
    refine ⟨hnDen, hnAvg.1, him.1, him.2, ?_, fun z hz => (hnAvg.2 z hz).2⟩
    intro i z hz
    obtain ⟨ha, hb, hc⟩ := hnEq i z hz
    refine ⟨ha, hb, hc (ne_of_gt (zero_lt_one.trans_le (hnDen z ?_)))⟩
    exact Metric.closedBall_subset_closedBall (by linarith [hR4 k]) hz
  obtain ⟨depth, hdepth, hpass⟩ := exists_test_depth hl hTest
  have hRlim : Tendsto (R ∘ depth) l atTop := by
    apply tendsto_atTop.mpr
    intro a
    obtain ⟨k, hk⟩ := exists_nat_ge a
    exact ((tendsto_atTop.mp hdepth) k).mono fun n hn => by
      have hnk : (k : ℝ) ≤ (depth n : ℝ) := by exact_mod_cast hn
      dsimp [R]
      linarith
  refine ⟨R ∘ depth, s ∘ depth, ρ, cover, support, C, 1, fun n => avg (depth n) n,
    hRlim, hρ, hρn, lattice_cover hi, ?_, hsupport, hC, zero_lt_one, ?_, ?_⟩
  · intro z hz
    rw [hplateau z (by linarith)]
    exact zero_lt_one
  · filter_upwards [hpass] with n hn
    have hInv := smooth_inverse_on_image (U := disk 0 (R (depth n))) Metric.isOpen_ball
      hn.2.1 hn.2.2.1 (fun z hz =>
        (((hn.2.2.2.2.2) z (Metric.ball_subset_closedBall hz)).2.trans_le (hδle _)).trans
          (by norm_num))
    exact ⟨hs (depth n), rfl, hn.1, hn.2.1, hn.2.2.1, hInv.1, hInv.2,
      hn.2.2.2.1, hn.2.2.2.2.1⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk' : (1 : ℝ) < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    filter_upwards [hpass, (tendsto_atTop.mp hdepth) k] with n hn hn'
    have hkn : (k : ℝ) ≤ (depth n : ℝ) := by exact_mod_cast hn'
    have he : δ (depth n) < ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    intro z hz
    exact ⟨((hn.2.2.2.2.2) z hz).1.trans he, ((hn.2.2.2.2.2) z hz).2.trans he⟩

end YeChenII.RtAverage
