import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiManyLifts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.PlanarEquivalences
import Mathlib.Analysis.Complex.RealDeriv
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.FiniteSphericalLimits

noncomputable section

open Set Filter Function
open scoped Topology BigOperators ENNReal

namespace YeChenII

open HiManyLiftsSpec
open DiskSpec (S disk)
open LimitSpec (freeFilter TendstoLocallyUniformlyOn)
local notation "orbitIter" => RatdefsSpec.ratIterate

open private rat_reduced_fraction reduced_nonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps

private theorem fiber_card_bound {d : ℕ} (f : RatdefsSpec.Rat d) (s : Finset S) (y : S)
    (hs : ∀ x ∈ s, f.val x = y) : s.card ≤ d := by
  classical
  obtain ⟨A, hA, hsum⟩ := rat_fiber_total f y
  obtain ⟨P, Q, hQ, hc, hdeg, he⟩ := rat_reduced_fraction f
  have hp (x : S) : 1 ≤ DegreeDefsSpec.localDegree f.val x := by
    rw [← rat_localMultiplicity f x, he]
    exact (D12Complex.RationalDegree.multiplicity_pos_iff P Q hQ hc.isRelPrime
      (reduced_nonconstant hc (hdeg ▸ f.property.1)) _ _).mpr rfl
  calc
    s.card ≤ A.card := Finset.card_le_card fun x hx => (hA x).mpr (hs x hx)
    _ = ∑ x ∈ A, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ A, DegreeDefsSpec.localDegree f.val x :=
      Finset.sum_le_sum fun x _ => hp x
    _ = d := hsum

private theorem image_card_bound {d : ℕ} (f : RatdefsSpec.Rat d) (s : Finset S)
    [DecidableEq S] : s.card ≤ (s.image f.val).card * d := by
  classical
  rw [Finset.card_eq_sum_card_image (f := f.val) (s := s)]
  calc
    ∑ y ∈ s.image f.val, (s.filter fun x => f.val x = y).card
        ≤ ∑ _y ∈ s.image f.val, d :=
      Finset.sum_le_sum fun y _ => fiber_card_bound f _ y fun x hx => (Finset.mem_filter.mp hx).2
    _ = _ := by simp

private theorem select_mergers {d k N : ℕ} (f : RatdefsSpec.Rat d)
    (v : Fin (d ^ k + 1) → S) (hv : Injective v)
    (hf : ∀ a b, orbitIter f N (v a) = orbitIter f N (v b)) :
    ∃ (a b : Fin (k + 1) → Fin (d ^ k + 1)) (i : Fin (k + 1) → ℕ),
      (∀ j, a j < b j) ∧ StrictMono i ∧ ∀ j,
        1 ≤ i j ∧ i j ≤ N ∧
        orbitIter f (N - i j) (v (a j)) ≠ orbitIter f (N - i j) (v (b j)) ∧
        orbitIter f (N - i j + 1) (v (a j)) = orbitIter f (N - i j + 1) (v (b j)) := by
  classical
  let stage (j : ℕ) := Finset.univ.image (fun a => orbitIter f j (v a))
  let count (j : ℕ) := (stage j).card
  let loss (j : ℕ) := (Finset.range j).filter (fun t => count (t + 1) < count t)
  have hstage (j : ℕ) : stage (j + 1) = (stage j).image f.val := by
    simp [stage, Finset.image_image, RatdefsSpec.ratIterate, iterate_succ_apply', Function.comp_def]
  have hcount (j : ℕ) : count (j + 1) ≤ count j := by
    change (stage (j + 1)).card ≤ (stage j).card
    rw [hstage]
    exact Finset.card_image_le
  have hdegree (j : ℕ) : count j ≤ count (j + 1) * d := by
    change (stage j).card ≤ (stage (j + 1)).card * d
    rw [hstage]
    exact image_card_bound f (stage j)
  have hbound (j : ℕ) : count 0 ≤ count j * d ^ (loss j).card := by
    induction j with
    | zero => simp [loss]
    | succ j ih =>
      rw [show loss (j + 1) = if count (j + 1) < count j then insert j (loss j)
          else loss j by
        ext t
        simp only [loss, Finset.mem_filter, Finset.mem_range]
        split_ifs with hlt
        · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          by_cases ht : t = j
          · subst t; simp [hlt]
          · simp only [ht, false_or]; omega
        · by_cases ht : t = j
          · subst t; simp [hlt]
          · simp only [Finset.mem_filter, Finset.mem_range]; omega]
      split_ifs with hlt
      · have hn : j ∉ loss j := by simp [loss]
        rw [Finset.card_insert_of_notMem hn, pow_succ]
        exact ih.trans (by
          calc
            count j * d ^ (loss j).card ≤ (count (j + 1) * d) * d ^ (loss j).card :=
              Nat.mul_le_mul_right _ (hdegree j)
            _ = _ := by ac_rfl)
      · rw [Nat.le_antisymm (hcount j) (Nat.le_of_not_gt hlt)]
        exact ih
  have hzero : count 0 = d ^ k + 1 := by
    change (Finset.univ.image (fun a => orbitIter f 0 (v a))).card = _
    simp [RatdefsSpec.ratIterate, Finset.card_image_of_injective _ hv]
  let first : Fin (d ^ k + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hfinal : count N = 1 := by
    change (stage N).card = 1
    rw [show stage N = {orbitIter f N (v first)} by
      ext x
      simp only [stage, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨a, ha⟩ => ha.symm.trans (hf a first), fun hx => ⟨first, hx.symm⟩⟩]
    simp
  have hmany : k + 1 ≤ (loss N).card := by
    by_contra! hn
    have hb := hbound N
    rw [hzero, hfinal, one_mul] at hb
    have h₁ := Nat.pow_le_pow_right f.property.1 (show (loss N).card ≤ k by omega)
    omega
  let lags := (loss N).image (fun t => N - t)
  have hcard : lags.card = (loss N).card := by
    apply Finset.card_image_of_injOn
    intro s hs t ht he
    have hs' := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    change N - s = N - t at he
    omega
  let i := lags.orderEmbOfCardLe (by omega : k + 1 ≤ lags.card)
  have hlabels (j : Fin (k + 1)) : ∃ a b : Fin (d ^ k + 1),
      a < b ∧ 1 ≤ i j ∧ i j ≤ N ∧
      orbitIter f (N - i j) (v a) ≠ orbitIter f (N - i j) (v b) ∧
      orbitIter f (N - i j + 1) (v a) = orbitIter f (N - i j + 1) (v b) := by
    obtain ⟨t, ht, hit⟩ := Finset.mem_image.mp (Finset.orderEmbOfCardLe_mem lags _ j)
    obtain ⟨htN, htlt⟩ := Finset.mem_filter.mp ht
    have htN' := Finset.mem_range.mp htN
    change N - t = i j at hit
    have hit' : N - i j = t := by omega
    have hnot : ¬ InjOn f.val (stage t) := by
      intro hinj
      have heq := Finset.card_image_of_injOn hinj
      rw [← hstage] at heq
      exact (ne_of_lt htlt) heq
    simp only [InjOn] at hnot
    push Not at hnot
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hnot
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := by intro he; subst b; exact hne rfl
    have hs : orbitIter f (t + 1) (v a) = orbitIter f (t + 1) (v b) := by
      simpa [RatdefsSpec.ratIterate, iterate_succ_apply'] using hxy
    rw [hit']
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact ⟨a, b, hab, by omega, by omega, hne, hs⟩
    · exact ⟨b, a, hba, by omega, by omega, hne.symm, hs.symm⟩
  choose a b hab hi using hlabels
  exact ⟨a, b, i, hab, i.strictMono, hi⟩

open D12Complex.Mobius in
private theorem physicalChart_injective (c : D12Complex.SphereCoordinate)
    (u : DiskSpec.UnitPhase) (x : S) {r : ℝ} (hr : r ≠ 0) :
    Injective (DiskSpec.A c u x r) := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u x
  intro a b h
  change DiskSpec.rotationAt c u x (DiskSpec.sphereFinite ((r : ℂ) * a)) =
    DiskSpec.rotationAt c u x (DiskSpec.sphereFinite ((r : ℂ) * b)) at h
  change DiskSpec.rotationAt c u x = mobiusMap M at hrot
  rw [hrot] at h
  have he := OnePoint.coe_injective ((mobiusMap_bijective M hM).1 h)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr) he

theorem positiveLiftMergers : positiveLiftMergers_type := by
  classical
  intro d f u h α Φ Ψ z₀ V p hh hp
  obtain ⟨⟨r, hr, rfl⟩, _, hp, _⟩ := hp
  have hz : z₀ ∈ disk z₀ r := Metric.mem_ball_self hr
  obtain ⟨_, _, ⟨_, _, _, hsource⟩, _⟩ := hh.1
  let L := Fin (d ^ criticalCount f + 1)
  let J := Fin (criticalCount f + 1)
  let P (n : ℕ) (ab : (J → L) × (J → L)) :=
    (∀ j, ab.1 j < ab.2 j) ∧ ∃ i : J → ℕ,
      StrictMono i ∧ ∀ j, 1 ≤ i j ∧ i j ≤ (h.levels.history n).length ∧
        h.physicalPrefix (i j) n (p (ab.1 j) n z₀) ≠
          h.physicalPrefix (i j) n (p (ab.2 j) n z₀) ∧
        orbitIter f ((h.levels.history n).length - i j + 1)
          (h.sourceChart n (p (ab.1 j) n z₀)) =
        orbitIter f ((h.levels.history n).length - i j + 1)
          (h.sourceChart n (p (ab.2 j) n z₀))
  have he : ∀ᶠ n in freeFilter u, ∃ ab, P n ab := by
    filter_upwards [hp, hsource] with n ⟨hinj, hn⟩ hs
    have hS : Injective (h.sourceChart n) :=
      physicalChart_injective _ _ _ hs.2.ne'
    let v : L → S := fun a => h.sourceChart n (p a n z₀)
    have hEnd (a : L) :
        orbitIter f (h.levels.history n).length (v a) =
          h.terminalChart n (h.F z₀) := by
      have hmem := (hn a).2.1 hz
      have he := (hn a).2.2 hz
      change h.physicalPrefix 0 n (p a n z₀) ∈ range (h.terminalChart n) at hmem
      change LimitSpec.chartInverse univ (h.terminalChart n)
        (h.physicalPrefix 0 n (p a n z₀)) = h.F z₀ at he
      have hinv := (surjOn_image (h.terminalChart n) univ).rightInvOn_invFunOn
      change h.physicalPrefix 0 n (p a n z₀) = _
      rw [← he]
      exact (hinv (by simpa only [image_univ] using hmem)).symm
    obtain ⟨a, b, i, hab, him, hi⟩ :=
      select_mergers f v (hS.comp hinj) (fun a b => (hEnd a).trans (hEnd b).symm)
    exact ⟨(a,b), hab, i, him, hi⟩
  obtain ⟨ab, hab⟩ := finiteLabelSelection u.val P he
  have : NeBot (freeFilter u) := Ultrafilter.neBot u.val
  have ho := hab.exists.choose_spec.1
  let i (n : ℕ) : J → ℕ := if hn : P n ab then hn.2.choose else fun _ => 0
  refine ⟨ab.1, ab.2, i, ho, ?_⟩
  filter_upwards [hab] with n hn
  rw [show i n = hn.2.choose by simp [i, hn]]
  exact hn.2.choose_spec

open GermSpec (Holomorphic Model)

open private inverse_holomorphic degree_one_of_injOn from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

open D12Complex.Mobius in
private theorem physicalChart_holomorphic (c : D12Complex.SphereCoordinate)
    (u : DiskSpec.UnitPhase) (x : S) (r : ℝ) :
    Holomorphic (M := .plane) (N := .sphere) univ (DiskSpec.A c u x r) := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u x
  have hlin : D12Complex.HolomorphicOn univ (fun z : ℂ => (r : ℂ) * z) :=
    ⟨isOpen_univ, fun _ _ => (differentiableAt_const _).mul differentiableAt_id⟩
  have hA : DiskSpec.A c u x r =
      mobiusMap M ∘ (fun z => DiskSpec.sphereFinite ((r : ℂ) * z)) := by
    funext z
    change DiskSpec.rotationAt c u x _ = _
    change DiskSpec.rotationAt c u x = mobiusMap M at hrot
    rw [hrot]
    rfl
  rw [hA]
  exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    (D12Complex.FiniteSphericalLimits.finite_holomorphic_lift hlin)
    (mobiusMap_holomorphic M hM) (mapsTo_univ _ _)

private theorem fullPrefix_holomorphic {d : ℕ} {f : RatdefsSpec.Rat d}
    {u : LimitSpec.FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}
    (hh : HiRescaledSpec.IsPositiveRescaledHistory h) {n : ℕ} (hr : 0 < h.r n) :
    Holomorphic (M := .plane) (N := .plane) (h.prefixDomain 0 n) (h.prefix 0 n) := by
  have hT : h.terminalChart n = h.referenceChart n := by
    simp [HiRescaledSpec.RescaledHistory.terminalChart, hh.2.1]
  have hThi : Holomorphic (M := .plane) (N := .sphere) univ (h.terminalChart n) := by
    rw [hT]
    exact physicalChart_holomorphic _ _ _ _
  have hTi : InjOn (h.terminalChart n) univ := by
    rw [hT]
    exact (physicalChart_injective _ _ _ hr.ne').injOn
  have hInv := inverse_holomorphic hThi hTi
  obtain ⟨g, hg⟩ := rat_iterate f ((h.levels.history n).length - 0)
  have hG : Holomorphic (M := .plane) (N := .sphere) univ (h.physicalPrefix 0 n) := by
    change Holomorphic (M := .plane) (N := .sphere) univ (orbitIter f ((h.levels.history n).length - 0) ∘ h.sourceChart n)
    rw [← hg]
    exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (physicalChart_holomorphic _ _ _ _) (rat_holomorphic g) (mapsTo_univ _ _)
  rw [image_univ] at hInv
  have hD : IsOpen (h.prefixDomain 0 n) := by
    have hGo := ((Germs.holomorphic_iff _ _).mp hG)
    have hcont : Continuous (h.physicalPrefix 0 n) :=
      continuous_iff_continuousAt.mpr fun z => (hGo.2 z trivial).1
    exact ((Germs.holomorphic_iff _ _).mp hInv).1.preimage hcont
  exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
    (holomorphic_restrict hG hD (subset_univ _)) hInv (by intro z hz; exact hz)

private theorem deckCoordinate_mem (m : ℤ) {w : ℂ} (hw : w ∈ rightHalfPlane) :
    deckCoordinate m w ∈ rightHalfPlane := by
  simpa [rightHalfPlane, deckCoordinate, Complex.add_re, Complex.mul_re,
    Complex.mul_im] using hw

private theorem deckPower_maps {C : Set ℂ} {Φ Ψ : ℂ → ℂ}
    (hΦ : D12Complex.BiholomorphicPair C rightHalfPlane Φ Ψ) (m : ℤ) :
    MapsTo (deckPower Φ Ψ m) C C :=
  fun _ hz => hΦ.2.2.2.1 (deckCoordinate_mem m (hΦ.2.2.1 hz))

private theorem deckPower_holomorphic {C : Set ℂ} {Φ Ψ : ℂ → ℂ}
    (hΦ : D12Complex.BiholomorphicPair C rightHalfPlane Φ Ψ) (m : ℤ) :
    Holomorphic (M := .plane) (N := .plane) C (deckPower Φ Ψ m) := by
  have hhol : Holomorphic (M := .plane) (N := .plane) univ (deckCoordinate m) :=
    ⟨isOpen_univ, fun _ _ => differentiableAt_id.add (differentiableAt_const _)⟩
  have hG := Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
    hΦ.1 hhol (mapsTo_univ _ _)
  exact Germs.holomorphic_comp hG hΦ.2.1 fun _ hz => deckCoordinate_mem _ (hΦ.2.2.1 hz)

theorem punctureDeckTransformations : punctureDeckTransformations_type := by
  intro C Φ Ψ hΦ
  have hzero : EqOn (deckPower Φ Ψ 0) id C := by
    intro z hz
    have hinv := hΦ.2.2.2.2.1 hz
    simpa [deckPower, deckCoordinate] using hinv
  have hcoord (m : ℤ) : EqOn (Φ ∘ deckPower Φ Ψ m) (deckCoordinate m ∘ Φ) C :=
    fun _ hz => hΦ.2.2.2.2.2 (deckCoordinate_mem m (hΦ.2.2.1 hz))
  have hadd (m n : ℤ) :
      EqOn (deckPower Φ Ψ m ∘ deckPower Φ Ψ n) (deckPower Φ Ψ (m + n)) C := by
    intro z hz
    change Ψ (deckCoordinate m ((Φ ∘ deckPower Φ Ψ n) z)) =
      Ψ (deckCoordinate (m + n) (Φ z))
    rw [hcoord n hz]
    congr 1
    simp only [Function.comp_apply, deckCoordinate, Int.cast_add]
    ring
  refine ⟨hzero, fun m => ⟨⟨deckPower_holomorphic hΦ m, deckPower_holomorphic hΦ (-m),
    deckPower_maps hΦ m, deckPower_maps hΦ (-m), ?_, ?_⟩, hcoord m⟩, hadd⟩
  · intro z hz
    exact (hadd (-m) m hz).trans (by simpa only [neg_add_cancel, id_eq] using hzero hz)
  · intro z hz
    exact (hadd m (-m) hz).trans (by simpa only [add_neg_cancel, id_eq] using hzero hz)

private theorem deckPower_properties {C Δ : Set ℂ} {F M MInv Φ Ψ : ℂ → ℂ}
    (hM : D12Complex.BiholomorphicPair Δ DiskSpec.unitDisk M MInv)
    (hΦ : D12Complex.BiholomorphicPair C rightHalfPlane Φ Ψ)
    (hF : MapsTo F C Δ) (he : EqOn (M ∘ F) (fun z => Complex.exp (-Φ z)) C)
    (m : ℤ) :
    Holomorphic (M := .plane) (N := .plane) C (deckPower Φ Ψ m) ∧
    MapsTo (deckPower Φ Ψ m) C C ∧ EqOn (F ∘ deckPower Φ Ψ m) F C := by
  refine ⟨deckPower_holomorphic hΦ m, deckPower_maps hΦ m, ?_⟩
  intro z hz
  have hz' := deckCoordinate_mem m (hΦ.2.2.1 hz)
  have hw : deckPower Φ Ψ m z ∈ C := deckPower_maps hΦ m hz
  apply hM.2.2.2.2.1.injOn (hF hw) (hF hz)
  change (M ∘ F) (deckPower Φ Ψ m z) = (M ∘ F) z
  rw [he hw, he hz]
  change Complex.exp (-Φ (Ψ (deckCoordinate m (Φ z)))) = _
  rw [show Φ (Ψ (deckCoordinate m (Φ z))) = deckCoordinate m (Φ z) from hΦ.2.2.2.2.2 hz']
  have hp : Complex.exp (-((2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I)) = 1 := by
    rw [Complex.exp_neg, show (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I =
      (m : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, inv_one]
  rw [deckCoordinate, neg_add, Complex.exp_add, hp, mul_one]

private theorem puncture_regular {C Δ : Set ℂ} {F M MInv Φ Ψ : ℂ → ℂ}
    (hM : D12Complex.BiholomorphicPair Δ DiskSpec.unitDisk M MInv)
    (hΦ : D12Complex.BiholomorphicPair C rightHalfPlane Φ Ψ)
    (hF : Holomorphic (M := .plane) (N := .plane) C F) (hmap : MapsTo F C Δ)
    (he : EqOn (M ∘ F) (fun z => Complex.exp (-Φ z)) C) {x : ℂ} (hx : x ∈ C) :
    GermSpec.degree (M := .plane) (N := .plane) F x = 1 := by
  have hΦ' := (hΦ.1.2 x hx).hasDerivAt
  have hΨ' := (hΦ.2.1.2 _ (hΦ.2.2.1 hx)).hasDerivAt
  have hidentity : (Ψ ∘ Φ) =ᶠ[𝓝 x] id :=
    (show ∀ᶠ z in 𝓝 x, z ∈ C from hΦ.1.1.mem_nhds hx).mono fun _ hz => hΦ.2.2.2.2.1 hz
  have hdΦ : deriv Φ x ≠ 0 := by
    intro hz
    have hd := (hΨ'.comp x hΦ').congr_of_eventuallyEq hidentity.symm
    rw [hz, mul_zero] at hd
    simpa using hd.deriv
  have hderiv : deriv F x ≠ 0 := by
    intro hz
    have hleft := (hM.1.2 _ (hmap hx)).hasDerivAt.comp x (hF.2 x hx).hasDerivAt
    have hright := hΦ'.neg.cexp
    have he' : (M ∘ F) =ᶠ[𝓝 x] (fun z => Complex.exp (-Φ z)) :=
      (show ∀ᶠ z in 𝓝 x, z ∈ C from hF.1.mem_nhds hx).mono fun _ hx' => he hx'
    rw [hz, mul_zero] at hleft
    exact (mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr hdΦ))
      (hright.unique ((hleft.congr_of_eventuallyEq he'.symm)))
  have ha : AnalyticAt ℂ F x :=
    (show DifferentiableOn ℂ F C from fun z hz => (hF.2 z hz).differentiableWithinAt)
      |>.analyticOnNhd hF.1 x hx
  have ha' := ha.sub (analyticAt_const (v := F x))
  have hord : analyticOrderAt (fun z => F z - F x) x = 1 := by
    apply (analyticOrderAt_deriv_eq_iff (n := 0) ha' (sub_self (F x))).mpr
    change analyticOrderAt (deriv (fun z => F z - F x)) x = (0 : ℕ∞)
    rw [deriv_sub_const_fun, ha.deriv.analyticOrderAt_eq_zero]
    exact hderiv
  change (analyticOrderAt (fun z => F z - F x) x).toNat = 1
  simp [hord]

open CompactConvergenceSpec in
private theorem local_lift_of_regular {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : ι → Set ℂ} {G : ι → ℂ → ℂ} {B C : Set ℂ} {F T : ℂ → ℂ} {z : ℂ}
    (hG : HolomorphicConvergence (M := .plane) (N := .plane) l D G B F)
    (hC : C ⊆ B) (hz : z ∈ C)
    (hT : Holomorphic (M := .plane) (N := .plane) C T)
    (hm : MapsTo T C C) (he : EqOn (F ∘ T) F C)
    (hreg : ∀ x ∈ C, GermSpec.degree (M := .plane) (N := .plane) F x = 1) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ C ∧ ∃ p : ι → ℂ → ℂ,
      (∀ᶠ n in l, DiskSpec.UnivalentOn U (p n) ∧ MapsTo (p n) U (D n) ∧
        EqOn (G n ∘ p n) F U) ∧
      TendstoLocallyUniformlyOn l dist (fun _ => U) p U T := by
  obtain ⟨r, s, hr, hs, hball, hFInj, hFhits, hGh, hInv⟩ :=
    regularInverseGermConvergence (M := .plane) (N := .plane) () () hG
      (hC (hm hz)) trivial trivial (hreg _ (hm hz))
  let W := Metric.ball (T z) r
  let V := Metric.ball (F (T z)) s
  change InjOn F W at hFInj
  change V ⊆ F '' W at hFhits
  have hGh' : ∀ᶠ n in l, W ⊆ D n ∧ InjOn (G n) W ∧ V ⊆ G n '' W := by
    filter_upwards [hGh] with n hn
    exact ⟨fun x hx => (hn.1 (Metric.ball_subset_closedBall hx)).2.1, hn.2.1, hn.2.2⟩
  change HolomorphicConvergence (M := .plane) (N := .plane) l (fun _ => V)
    (fun n => LimitSpec.chartInverse W (G n)) V (LimitSpec.chartInverse W F) at hInv
  have hF := holomorphicLimit hG
  obtain ⟨U₀, _, inv, hzU, _, hU₀, hFU, _, _, _, hinv, _⟩ :=
    Germs.local_inverse hF (hC hz) (hreg _ hz)
  have hCU : IsOpen (C ∩ U₀) := hT.1.inter hFU.1
  have hFC := holomorphic_restrict hF hT.1 hC
  have hFcont : ContinuousOn F C := fun x hx => (hFC.2 x hx).continuousAt.continuousWithinAt
  have hTcont : ContinuousOn T C := fun x hx => (hT.2 x hx).continuousAt.continuousWithinAt
  let U := (C ∩ F ⁻¹' V) ∩ (C ∩ T ⁻¹' W) ∩ U₀
  have hU : IsOpen U :=
    (hFcont.isOpen_inter_preimage hT.1 Metric.isOpen_ball).inter
      (hTcont.isOpen_inter_preimage hT.1 Metric.isOpen_ball) |>.inter hFU.1
  have hzV : F z ∈ V := by
    have hval : F (T z) = F z := he hz
    rw [← hval]
    exact Metric.mem_ball_self hs
  have hz' : z ∈ U := ⟨⟨⟨hz, hzV⟩, ⟨hz, Metric.mem_ball_self hr⟩⟩, hzU⟩
  have hUC : U ⊆ C := fun _ hu => hu.1.1.1
  have hFV : MapsTo F U V := fun _ hu => hu.1.1.2
  have hTW : MapsTo T U W := fun _ hu => hu.1.2.2
  have hFU' := holomorphic_restrict hF hU (hUC.trans hC)
  let p (n : ι) := LimitSpec.chartInverse W (G n) ∘ F
  refine ⟨U, hU, hz', hUC, p, ?_, ?_⟩
  · filter_upwards [hGh', hInv.2.1] with n ⟨hnD, hnInj, hnHits⟩ hnHol
    have hinv' : RightInvOn (LimitSpec.chartInverse W (G n)) (G n) (G n '' W) :=
      (surjOn_image (G n) W).rightInvOn_invFunOn
    refine ⟨⟨Germs.holomorphic_comp hFU' hnHol hFV, ?_⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      exact hinv.injOn hx.2 hy.2 (by
        simpa only [p, Function.comp_apply, hinv' (hnHits (hFV hx)),
          hinv' (hnHits (hFV hy))] using congrArg (G n) hxy)
    · intro x hx
      exact hnD (invFunOn_mem (hnHits (hFV hx)))
    · intro x hx
      exact hinv' (hnHits (hFV hx))
  · refine ⟨fun K _ hK => Eventually.of_forall fun _ => hK, ?_⟩
    intro K hK hKU ε hε
    filter_upwards [hInv.2.2.2 (F '' K) (hK.image_of_continuousOn
      (hFcont.mono (hKU.trans hUC))) (image_subset_iff.mpr (hFV.mono_left hKU)) ε hε]
      with n hn x hx
    have heq : LimitSpec.chartInverse W F (F x) = T x := by
      rw [← show F (T x) = F x from he (hUC (hKU hx))]
      exact hFInj.leftInvOn_invFunOn (hTW (hKU hx))
    simpa only [p, Function.comp_apply, heq, GermSpec.distance] using hn _ (mem_image_of_mem F hx)

open HiRescaledSpec in
theorem positiveManyLocalLifts : positiveManyLocalLifts_type := by
  classical
  intro d f u h α a M MInv Φ Ψ hh hα hα₀ ha hMa hM hΦ he z₀ hz₀
  have : NeBot (freeFilter u) := Ultrafilter.neBot u.val
  let C := h.positiveComponent α
  have hCB : C ⊆ h.kernel := connectedComponentIn_subset _ _ |>.trans inter_subset_left
  have hmaps : MapsTo h.F C (disk 0 α) :=
    fun z hz => (connectedComponentIn_subset _ _ hz).2
  have hfull := hh.1.2.2.2.2.2.2.1
  obtain ⟨hF, j, hj, hlim⟩ := hfull
  have hj' : ∀ᶠ n in freeFilter u, j.val n = 0 := Quotient.exact hj
  have hconv : TendstoLocallyUniformlyOn (freeFilter u) dist
      (h.prefixDomain 0) (h.prefix 0) h.kernel h.F := by
    constructor
    · intro K hK hKB
      filter_upwards [hj', hlim.1 K hK hKB] with n hn hc
      simpa only [hn] using hc
    · intro K hK hKB ε hε
      filter_upwards [hj', hlim.2 K hK hKB ε hε] with n hn hc
      simpa only [hn] using hc
  obtain ⟨lo, hi, ht⟩ := hh.1.2.2.2.2.2.1
  have hG : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
      (freeFilter u) (h.prefixDomain 0) (h.prefix 0) h.kernel h.F :=
    ⟨hF.1, ht.mono fun n hn => fullPrefix_holomorphic hh hn.2.2.2.1, hconv⟩
  have hFC := holomorphic_restrict (M := .plane) (N := .plane) hF hΦ.1.1 hCB
  have hreg (x : ℂ) (hx : x ∈ C) := puncture_regular hM hΦ hFC hmaps he hx
  let L := Fin (d ^ criticalCount f + 1)
  let T (m : L) := deckPower Φ Ψ (m.val : ℤ)
  have hl (m : L) := local_lift_of_regular hG hCB hz₀
    (deckPower_properties hM hΦ hmaps he (m.val : ℤ)).1
    (deckPower_properties hM hΦ hmaps he (m.val : ℤ)).2.1
    (deckPower_properties hM hΦ hmaps he (m.val : ℤ)).2.2 hreg
  choose U hU hzU hUC p hp hlim using hl
  have hN : ∀ᶠ z in 𝓝 z₀, ∀ m, z ∈ U m :=
    eventually_all.mpr fun m => (hU m).mem_nhds (hzU m)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_ball.mem_iff.mp hN
  let V := disk z₀ r
  have hVU (m : L) : V ⊆ U m := fun z hz => hrU hz m
  have hTinj : Injective fun m : L => T m z₀ := by
    intro a b hab
    have hlo (m : L) : deckCoordinate (m.val : ℤ) (Φ z₀) ∈ rightHalfPlane :=
      deckCoordinate_mem _ (hΦ.2.2.1 hz₀)
    have he' := hΦ.2.2.2.2.2.injOn (hlo a) (hlo b) hab
    have him := congrArg Complex.im he'
    simp [deckCoordinate, Complex.add_im, Complex.mul_re, Complex.mul_im] at him
    exact Fin.ext (by exact_mod_cast him)
  have hpt (m : L) : Tendsto (fun n => p m n z₀) (freeFilter u) (𝓝 (T m z₀)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact ((hlim m).2 {z₀} isCompact_singleton (singleton_subset_iff.mpr (hzU m)) ε hε).mono
      fun n hn => hn _ (mem_singleton _)
  refine ⟨V, p, ⟨r, hr, rfl⟩, (hVU ⟨0, Nat.zero_lt_succ _⟩).trans (hUC _), ?_, ?_⟩
  · have hsep : ∀ᶠ n in freeFilter u, ∀ a b : L, a ≠ b → p a n z₀ ≠ p b n z₀ := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ h => (h hab).elim
      · have hne : (T a z₀, T b z₀) ∈ (diagonal ℂ)ᶜ :=
          fun he => hab (hTinj he)
        have hne' : ∀ᶠ n in freeFilter u, p a n z₀ ≠ p b n z₀ :=
          (hpt a).prodMk_nhds (hpt b) (isClosed_diagonal.isOpen_compl.mem_nhds hne)
        exact hne'.mono fun _ hn _ => hn
    filter_upwards [hsep, eventually_all.mpr hp] with n hsep hn
    refine ⟨fun a b he => by by_contra hab; exact hsep a b hab he, fun m => ?_⟩
    obtain ⟨⟨hh, hi⟩, hm, he⟩ := hn m
    exact ⟨⟨holomorphic_restrict (M := .plane) (N := .plane) hh Metric.isOpen_ball (hVU m), hi.mono (hVU m)⟩,
      hm.mono_left (hVU m), he.mono (hVU m)⟩
  · intro m
    exact ⟨fun K _ hKV => Eventually.of_forall fun _ => hKV,
      fun K hK hKV => (hlim m).2 K hK (hKV.trans (hVU m))⟩

open SchwarzSpec (orientedHalfPlane halfPlaneToDisk halfPlaneFromDisk halfPlaneDistance
  halfPlaneDensity diskDistance IsSmoothPath weightedLength)

private theorem rightHalfPlane_eq : rightHalfPlane = orientedHalfPlane 0 Complex.I := by
  ext z
  simp [rightHalfPlane, orientedHalfPlane, Complex.mul_im]

private theorem biholomorphic_cover {V U : Set ℂ} {p q : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair V U p q) :
    CoverdefsSpec.IsPlaneHolomorphicCover V U p := by
  let e := D12Complex.PlanarEquivalences.biholomorphicPairHomeomorph h
  refine ⟨h.1, h.2.1.1, ⟨h.2.2.1, e.surjective, ?_⟩, ?_⟩
  · change IsCoveringMap e
    intro x
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    refine ⟨inferInstance, univ, trivial, isOpen_univ, by simp, ?_⟩
    let H : ↥(e ⁻¹' (univ : Set ↥U)) ≃ₜ ↥(univ : Set ↥U) × Unit :=
      (Homeomorph.setCongr (preimage_univ : e ⁻¹' univ = univ)).trans
        ((Homeomorph.Set.univ V).trans (e.trans ((Homeomorph.Set.univ U).symm.trans
          (Homeomorph.prodUnique ↥(univ : Set ↥U) Unit).symm)))
    exact ⟨H, fun _ => rfl⟩
  · intro x hx
    exact ⟨V, U, q, h.1.1, h.2.1.1, hx, h.2.2.1 hx, Subset.rfl, Subset.rfl,
      h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.1⟩

private theorem distance_of_disk_pair {C : Set ℂ} {p q : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair DiskSpec.unitDisk C p q)
    {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) :
    CoverdefsSpec.planeHyperbolicDistance C x y = ENNReal.ofReal (SchwarzSpec.diskDistance (q x) (q y)) := by
  have hC : IsPreconnected C := by
    have himage : Set.image p DiskSpec.unitDisk = C :=
      Subset.antisymm (image_subset_iff.mpr h.2.2.1)
        (fun y hy => ⟨q y, h.2.2.2.1 hy, h.2.2.2.2.2 hy⟩)
    rw [← himage]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image _
      (fun z hz => (h.1.2 z hz).continuousAt.continuousWithinAt)
  have h0 : (0 : ℂ) ∈ DiskSpec.unitDisk := Metric.mem_ball_self zero_lt_one
  have hp0 := h.2.2.1 h0
  have hc : connectedComponentIn C (p 0) = C :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hC.subset_connectedComponentIn hp0 Subset.rfl)
  have hcover : RadiusSpec.PointedDiskCover (M := .plane) C (p 0) p :=
    ⟨hp0, by rw [hc]; exact biholomorphic_cover h, rfl⟩
  have hd := distance_lift hcover (q x) (h.2.2.2.1 hx) y (hc.symm ▸ hy)
  obtain ⟨z, hz, hpz, hdist⟩ := hd.1.1
  have hzq := h.2.2.2.2.1 hz
  rw [hpz] at hzq
  have hfin := hd.2
  change (CoverdefsSpec.planeHyperbolicDistance C (p (q x)) y).toReal = _ at hdist
  change CoverdefsSpec.planeHyperbolicDistance C (p (q x)) y ≠ ⊤ at hfin
  rw [h.2.2.2.2.2 hx, ← hzq] at hdist
  rw [h.2.2.2.2.2 hx] at hfin
  rw [← hdist, ENNReal.ofReal_toReal hfin]

private theorem halfPlane_vertical_bound (ν b : ℝ) (hν : 0 < ν) :
    halfPlaneDistance 0 Complex.I (ν : ℂ) ((ν : ℂ) + (b : ℂ) * Complex.I) ≤ |b| / ν := by
  let γ (t : ℝ) := (ν : ℂ) + (b : ℂ) * (t : ℂ) * Complex.I
  have hγ (t : ℝ) : γ t ∈ orientedHalfPlane 0 Complex.I := by
    simpa [γ, orientedHalfPlane, Complex.mul_im, Complex.mul_re, Complex.add_re] using hν
  have hder (t : ℝ) : deriv γ t = (b : ℂ) * Complex.I := by
    have hval : HasDerivAt (fun z : ℂ => (ν : ℂ) + (b : ℂ) * z * Complex.I)
        ((b : ℂ) * Complex.I) (t : ℂ) := by
      simpa using ((((hasDerivAt_id (t : ℂ)).const_mul (b : ℂ)).mul_const Complex.I).const_add (ν : ℂ))
    exact hval.comp_ofReal.deriv
  have hpath : IsSmoothPath (orientedHalfPlane 0 Complex.I) (ν : ℂ)
      ((ν : ℂ) + (b : ℂ) * Complex.I) γ := by
    refine ⟨by simp [γ], by simp [γ], fun t _ => hγ t, fun t _ => ?_⟩
    exact (contDiff_const.add ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul
      contDiff_const)).contDiffAt
  have hlen : weightedLength (halfPlaneDensity 0 Complex.I) γ = |b| / ν := by
    unfold weightedLength
    calc
      _ = ∫ _t in (0 : ℝ)..1, (|b| / ν) := by
        apply intervalIntegral.integral_congr
        intro t _
        change halfPlaneDensity 0 Complex.I (γ t) * ‖deriv γ t‖ = |b| / ν
        rw [hder]
        simp [halfPlaneDensity, γ, Complex.mul_im, Complex.mul_re, Complex.add_re,
          div_eq_mul_inv, mul_comm]
      _ = _ := by simp
  have ha : (ν : ℂ) ∈ orientedHalfPlane 0 Complex.I := by simpa [γ] using hγ 0
  have hb : (ν : ℂ) + (b : ℂ) * Complex.I ∈ orientedHalfPlane 0 Complex.I :=
    by simpa [γ] using hγ 1
  exact ((halfPlaneMetric 0 Complex.I (by simp)).2.2.1 _ ha _ hb).2 ⟨γ, hpath, hlen⟩

theorem puncturePath : puncturePath_type := by
  intro C Δ F M MInv Φ Ψ a ha hMa hM hΦ hF he
  have hM0 : MInv 0 = a := by rw [← hMa]; exact hM.2.2.2.2.1 ha
  let Dν (ν : ℝ) (m : ℤ) := CoverdefsSpec.planeHyperbolicDistance C
    (Ψ (ν : ℂ)) (deckPower Φ Ψ m (Ψ (ν : ℂ)))
  have hbound (ν : ℝ) (hν : 0 < ν) (m : ℤ) :
      Dν ν m ≤ ENNReal.ofReal (2 * Real.pi * |(m : ℝ)| / ν) := by
    let D := DiskSpec.unitDisk
    let P := halfPlaneFromDisk 0 Complex.I
    let Q := halfPlaneToDisk 0 Complex.I
    have hH : D12Complex.BiholomorphicPair rightHalfPlane D Q P := by
      rw [rightHalfPlane_eq]
      exact (halfPlaneMetric 0 Complex.I (by simp)).1
    have hpq : D12Complex.BiholomorphicPair D C (Ψ ∘ P) (Q ∘ Φ) := by
      refine ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
        hH.2.1 hΦ.2.1 hH.2.2.2.1,
        Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
          hΦ.1 hH.1 hΦ.2.2.1, hΦ.2.2.2.1.comp hH.2.2.2.1, hH.2.2.1.comp hΦ.2.2.1, ?_, ?_⟩
      · intro z hz
        change Q (Φ (Ψ (P z))) = z
        rw [hΦ.2.2.2.2.2 (hH.2.2.2.1 hz)]
        exact hH.2.2.2.2.2 hz
      · intro z hz
        change Ψ (P (Q (Φ z))) = z
        rw [hH.2.2.2.2.1 (hΦ.2.2.1 hz)]
        exact hΦ.2.2.2.2.1 hz
    have haH : (ν : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using hν
    have hbH := deckCoordinate_mem m haH
    change CoverdefsSpec.planeHyperbolicDistance C (Ψ (ν : ℂ))
      (Ψ (deckCoordinate m (Φ (Ψ (ν : ℂ))))) ≤ _
    rw [hΦ.2.2.2.2.2 haH, distance_of_disk_pair hpq (hΦ.2.2.2.1 haH) (hΦ.2.2.2.1 hbH)]
    simp only [Function.comp_apply, hΦ.2.2.2.2.2 haH, hΦ.2.2.2.2.2 hbH]
    apply ENNReal.ofReal_le_ofReal
    change halfPlaneDistance 0 Complex.I (ν : ℂ) (deckCoordinate m (ν : ℂ)) ≤ _
    convert halfPlane_vertical_bound ν (2 * Real.pi * (m : ℝ)) hν using 1
    · simp [deckCoordinate]
    · rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]

  refine ⟨?_, hbound, ?_⟩
  · have hExp : Tendsto (fun ν : ℝ => Complex.exp (-(ν : ℂ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, ← Complex.ofReal_neg, ← Complex.ofReal_exp] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hCont := (hM.2.1.2 0 (Metric.mem_ball_self zero_lt_one)).continuousAt.tendsto
    rw [hM0] at hCont
    refine (hCont.comp hExp).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    have hν' : (ν : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using hν
    have hz := hΦ.2.2.2.1 hν'
    change MInv (Complex.exp (-(ν : ℂ))) = F (Ψ (ν : ℂ))
    have he' : M (F (Ψ (ν : ℂ))) = Complex.exp (-(ν : ℂ)) := by
      simpa only [Function.comp_apply, hΦ.2.2.2.2.2 hν'] using he hz
    rw [← he']
    exact hM.2.2.2.2.1 (hF hz)
  · intro m
    have hlim : Tendsto (fun ν : ℝ => (2 * Real.pi * |(m : ℝ)|) / ν) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim' : Tendsto (fun ν : ℝ => ENNReal.ofReal ((2 * Real.pi * |(m : ℝ)|) / ν))
        atTop (𝓝 0) := by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
    exact tendsto_const_nhds.squeeze' hlim' (Eventually.of_forall fun _ => bot_le)
      ((eventually_gt_atTop (0 : ℝ)).mono fun ν hν => hbound ν hν m)

end YeChenII
