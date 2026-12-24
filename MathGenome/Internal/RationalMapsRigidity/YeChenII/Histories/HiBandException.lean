import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandException
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiBandRange
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPacking
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function
open scoped Topology ENNReal

namespace YeChenII

open DiskSpec (S)
open CoverdefsSpec (IsUniformlyThick)

local notation "δ" => CoverdefsSpec.boundaryDistance
local notation "R" => CoverdefsSpec.coveringRadius
open RatdefsSpec (Rat)
open GreenSpec (sphereGreenExtended)
open HiBandExceptionSpec

open private band_gap_of_same_residue band_scale_pos band_end_width_gt
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiBandRange
open private boundedSphericalCells from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPacking
open private sphericalSpace from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private boundary_eq_infDist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private boundary_lip from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private zeroExtendedGreen from MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Green

private theorem criticalLabels_finite {d : ℕ} {f : Rat d} (hd : 2 ≤ d) :
    Finite (HistoryCriticalPoint f) := by
  classical
  obtain ⟨C, hC, _⟩ := rat_total_ramification hd f
  exact Finite.of_injective (fun c : HistoryCriticalPoint f =>
    (⟨c.val, (hC c.val).mpr c.property⟩ : ↥C)) (fun _ _ h => Subtype.ext (congrArg (fun x : ↥C => x.val) h))

private theorem bandGreenValues_finite {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (H : BackwardHistory f U N) (m : HistoryCutoffs f) (a l : Fin (N + 1)) :
    (historyBandGreenValues H m a l).Finite := by
  let := criticalLabels_finite (f := f) H.degree_ge_two
  exact (finite_range (fun p : Fin (N + 1) × HistoryCriticalPoint f =>
    sphereGreen (U a.val) p.2.val (H.mark p.1))).subset (by
      rintro _ ⟨i, c, _, _, _, rfl⟩
      exact ⟨(i, c), rfl⟩)

private theorem bandGreenHeight_nonneg {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (H : BackwardHistory f U N) (m : HistoryCutoffs f) (a l : Fin (N + 1)) :
    0 ≤ historyBandGreenHeight H m a l := by
  classical
  simp only [historyBandGreenHeight, HiBandSpec.historyBandGreenHeight]
  split_ifs with hv
  · obtain ⟨v, hval⟩ := hv
    refine le_trans ?_ (le_csSup (bandGreenValues_finite H m a l).bddAbove hval)
    obtain ⟨i, c, _, _, _, rfl⟩ := hval
    unfold GreenSpec.sphereGreen
    split_ifs with ho
    · unfold zeroExtendedGreen
      split_ifs with hm hex
      · exact ((Classical.choose_spec hex).1.2.2.2.2 _ hm).le
      all_goals exact le_rfl
    · exact le_rfl
  · exact le_rfl

private theorem bandGreenHeight_witness {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (H : BackwardHistory f U N) (m : HistoryCutoffs f) (a l : Fin (N + 1)) {χ : ℝ}
    (hχ : 0 < χ) (h : χ < historyBandGreenHeight H m a l) :
    ∃ (i : Fin (N + 1)) (c : HistoryCriticalPoint f), a < i ∧ i ≤ l ∧
      m c ≤ (i.val : ℕ∞) ∧ χ < sphereGreen (U a.val) c.val (H.mark i) := by
  classical
  simp only [historyBandGreenHeight, HiBandSpec.historyBandGreenHeight] at h
  split_ifs at h with hv
  · obtain ⟨v, ⟨i, c, hai, hil, hm, rfl⟩, hval⟩ := exists_lt_of_lt_csSup hv h
    exact ⟨i, c, hai, hil, hm, hval⟩
  · exact (hχ.not_gt h).elim

private theorem boundary_mono {U V : Set S} (hUV : U ⊆ V) (hV : Vᶜ.Nonempty)
    (x : S) : δ U x ≤ δ V x := by
  let : MetricSpace S := sphericalSpace
  rw [boundary_eq_infDist, boundary_eq_infDist]
  exact Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hUV) hV

private theorem band_dyadic_gap {b : ℝ} (hb : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ 1 / (2 : ℝ) ^ k < b := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k + 1, by omega, ?_⟩
  rw [one_div, ← inv_pow, inv_eq_one_div, pow_succ]
  exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans_lt hk

private theorem encard_fibers_le {X : Type} {Y : Type} [Fintype Y]
    (tag : X → Y) (M : ℕ)
    (h : ∀ y, ENat.card {x : X // tag x = y} ≤ (M : ℕ∞)) :
    ENat.card X ≤ ((Fintype.card Y * M : ℕ) : ℕ∞) := by
  classical
  have maps (y : Y) : ∃ g : {x : X // tag x = y} → Fin M, Injective g := by
    let V := {x : X | tag x = y}
    have hv : V.encard ≤ (M : ℕ∞) := h y
    let := (finite_of_encard_le_coe hv).fintype
    have hcard : Fintype.card V ≤ M := by
      rw [← Nat.cast_le (α := ℕ∞), ← ENat.card_eq_coe_fintype_card]
      exact hv
    exact ⟨fun x => Fin.castLE hcard (Fintype.equivFin V x),
      (Fin.castLE_injective _).comp (Fintype.equivFin V).injective⟩
  choose g hg using maps
  let e : (Σ y : Y, {x : X // tag x = y}) → Y × Fin M :=
    fun x => (x.1, g x.1 x.2)
  have he : Injective e := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ hxy
    have hy : y = y' := congrArg Prod.fst hxy
    subst y'
    have hx : x = x' := hg y (congrArg Prod.snd hxy)
    exact congrArg (Sigma.mk y) hx
  have hf := he.comp (Equiv.sigmaFiberEquiv tag).symm.injective
  simpa [ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective hf

private theorem largeGreen_geometry {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (H : BackwardHistory f U N) {F : Set (Set S)} (hU : range U ⊆ F)
    {η ε χ C L T : ℝ} (hχ : 0 < χ) (hC : 0 < C) (hL : 0 < L) (hT : 0 < T)
    (hcmp : ∀ V ∈ F, IsOpen V ∧ ∀ x ∈ V,
      L * R V x ≤ δ V x ∧
        δ V x ≤ T * R V x)
    (hcompl : ∀ V ∈ F, Vᶜ.Nonempty)
    (hgreen : ∀ V ∈ F, ∀ x ∈ V, ∀ y : S,
      ENNReal.ofReal χ < sphereGreenExtended V x y →
      DiskSpec.sphericalDist x y ≤ C * min (δ V x) (δ V y))
    (m : HistoryCutoffs f) (s : HistoryUnits f) (hc : HasHistoryClearance H η ε m s)
    {a i : Fin (N + 1)} (ha : 1 ≤ a.val) (hai : a < i)
    (c : HistoryCriticalPoint f) (hma : m c ≤ (a.val : ℕ∞))
    (hmi : m c ≤ (i.val : ℕ∞)) (hg : χ < sphereGreen (U a.val) c.val (H.mark i)) :
    DiskSpec.sphericalDist c.val (H.mark i) ≤ (C * T) * (s c).val ∧
    (ε / C) * (s c).val ≤ δ (U a.val) (H.mark i) ∧
    historyRadius H i ≤ ((T + C * T) / L) * (s c).val := by
  have hFa := hU (mem_range_self a.val)
  have hFi := hU (mem_range_self i.val)
  have hi : 1 ≤ i.val := ha.trans hai.le
  have hsep := ((hc.2.2 i hi c).2 hmi).1
  have hcap := ((hc.2.2 a ha c).2 hma).2
  have hp : H.mark i ∈ connectedComponentIn (U a.val) c.val \ {c.val} := by
    by_contra hn
    rw [sphereGreen_eq_zero hn] at hg
    exact hχ.not_gt hg
  have hca : c.val ∈ U a.val :=
    connectedComponentIn_nonempty_iff.mp ⟨H.mark i, hp.1⟩
  have hdist := hgreen _ hFa _ hca (H.mark i) (by
    rw [sphereGreenExtended_of_ne (by simpa using hp.2), ENNReal.ofReal_lt_ofReal_iff_of_nonneg hχ.le]
    exact hg)
  have hdc : δ (U a.val) c.val ≤ T * (s c).val :=
    ((hcmp _ hFa).2 _ hca).2.trans (mul_le_mul_of_nonneg_left hcap hT.le)
  have hdist'' := hdist.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
  have hupper : DiskSpec.sphericalDist c.val (H.mark i) ≤ (C * T) * (s c).val := by
    calc
      _ ≤ C * δ (U a.val) c.val :=
        hdist.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdc hC.le
  have hlow : (ε / C) * (s c).val ≤ δ (U a.val) (H.mark i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    rw [sphericalDist_comm] at hsep
    exact (hsep.trans hdist'').trans_eq (mul_comm _ _)
  have hnest := boundary_mono (H.system.1 hai.le) (hcompl _ hFa) (H.mark i)
  have hlip := boundary_lip (U a.val) c.val (H.mark i)
  rw [sphericalDist_comm] at hlip
  refine ⟨hupper, hlow, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm _ L, add_mul]
  exact (((hcmp _ hFi).2 _ (H.mem_level i)).1.trans hnest).trans
    (hlip.trans (add_le_add hdc hupper))


private theorem band_mark_width_ratio {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (H : BackwardHistory f U N)
    {β A e₀ q : ℝ} {p h h' : ℕ} {a l a' l' i j : Fin (N + 1)}
    (hβ : β ∈ Ioo 0 1) (hq : 0 < q)
    (hw : ∀ i, 0 < historyWidth H i)
    (hr : ∀ i : Fin N, β ≤ historyWidth H i.succ / historyWidth H i.castSucc ∧
      historyWidth H i.succ / historyWidth H i.castSucc ≤ 1)
    (hp : 1 / (2 : ℝ) ^ p < q * (β / A)) (hgap : h + p ≤ h')
    (hb : IsCompleteHistoryBand H A e₀ h a l) (hb' : IsCompleteHistoryBand H A e₀ h' a' l')
    (hil : i ≤ l) (haj : a' < j) :
    historyWidth H j / historyWidth H i < q := by
  have ha : 0 < A := by have := hb.1; linarith
  have he := band_scale_pos H (h := h) (hw 0) hb.2.1
  have he₀ : 0 < e₀ := (half_pos ((historyWidth_zero H) ▸ hw 0)).trans_le hb.2.1
  have hmono : Antitone (historyWidth H) :=
    Fin.antitone_iff_succ_le.mpr fun i => (div_le_one (hw i.castSucc)).mp (hr i).2
  have hlow := (band_end_width_gt hβ.1 he hb.1 hw hr hb.2.2.2.2.1.1
    hb.2.2.2.2.2).trans_le (hmono hil)
  have hup : historyWidth H j < historyBandScale e₀ h' :=
    lt_of_not_ge fun hj => (not_le_of_gt haj) (hb'.2.2.2.2.1.2 hj)
  apply (div_lt_iff₀ (hw i)).mpr
  calc
    _ < historyBandScale e₀ h' := hup
    _ ≤ historyBandScale e₀ (h + p) :=
      div_le_div_of_nonneg_left he₀.le (by positivity) (pow_le_pow_right₀ (by norm_num) hgap)
    _ = (1 / (2 : ℝ) ^ p) * historyBandScale e₀ h := by
      unfold historyBandScale HiBandSpec.historyBandScale
      rw [pow_add, div_mul_div_comm, one_mul, mul_comm ((2 : ℝ) ^ p)]
    _ < (q * (β / A)) * historyBandScale e₀ h := mul_lt_mul_of_pos_right hp he
    _ = q * (β * (historyBandScale e₀ h / A)) := by ring
    _ ≤ q * historyWidth H i := mul_le_mul_of_nonneg_left hlow.le hq.le

private theorem largeGreen_fiber_bound {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (H : BackwardHistory f U N)
    {β A e₀ q L T g C : ℝ} {k p K J : ℕ}
    (hβ : β ∈ Ioo 0 1) (hq : 0 < q) (hT : 0 < T)
    (hw : ∀ i, 0 < historyWidth H i)
    (hr : ∀ i : Fin N, β ≤ historyWidth H i.succ / historyWidth H i.castSucc ∧
      historyWidth H i.succ / historyWidth H i.castSucc ≤ 1)
    (hk : 1 / (2 : ℝ) ^ k < β ^ 2 / A)
    (hp : 1 / (2 : ℝ) ^ p < q * (β / A)) (hp₀ : 0 < p)
    (hcompl : ∀ n, (U n)ᶜ.Nonempty)
    (hcmp : ∀ n x, x ∈ U n → δ (U n) x ≤ T * R (U n) x)
    (hcells : ∀ (y : S) (s : ℝ), 0 < s → ∀ (X : Type) [Fintype X] (x : X → S),
      (∀ j, DiskSpec.sphericalDist y (x j) ≤ C * s) →
      ∃ cell : X → Fin K, ∀ i j, cell i = cell j →
        DiskSpec.sphericalDist (x i) (x j) ≤ (g / 2) * s)
    (hpack : ∀ (y : S) (s : ℝ), 0 < s → ∀ I : Finset (Fin (N + 1)),
      (∀ i ∈ I, DiskSpec.sphericalDist y (H.mark i) ≤ C * s ∧
        g / (2 * T) * s ≤ historyRadius H i ∧ historyRadius H i ≤ L * s) →
      ∃ cell : ↥I → Fin J, ∀ i j, cell i = cell j →
        i.val < j.val → q ≤ historyWidth H j.val / historyWidth H i.val)
    (X : Type) (index : X → ℕ) (hindex : Injective index)
    (hres : ∀ n n' : X, index n % k = index n' % k)
    (y : S) (s : ℝ) (hs : 0 < s)
    (a l i : X → Fin (N + 1))
    (hb : ∀ n : X, IsCompleteHistoryBand H A e₀ (index n) (a n) (l n))
    (hai : ∀ n, a n < i n) (hil : ∀ n, i n ≤ l n)
    (hnear : ∀ n, DiskSpec.sphericalDist y (H.mark (i n)) ≤ C * s)
    (hlow : ∀ n, g * s ≤ δ (U (a n).val) (H.mark (i n)))
    (hhigh : ∀ n, historyRadius H (i n) ≤ L * s) :
    ENat.card X ≤ ((K + J * p : ℕ) : ℕ∞) := by
  classical
  have htime (n n' : X) (hn : index n < index n') : (l n).val < (a n').val :=
    historyBandsSeparated H hβ hw hr hk (band_gap_of_same_residue hn (hres n n')) (hb n) (hb n')
  have hmark (n n' : X) (hn : index n < index n') : i n < i n' :=
    lt_of_le_of_lt (hil n) ((htime n n' hn).trans (hai n'))
  have hinj : Injective i := by
    intro n n' he
    rcases lt_trichotomy (index n) (index n') with hlt | heq | hgt
    · exact ((hmark n n' hlt).ne he).elim
    · exact hindex heq
    · exact ((hmark n' n hgt).ne he.symm).elim
  let : Fintype X := Fintype.ofInjective i hinj
  obtain ⟨cell, hcell⟩ := hcells y s hs X (fun n => H.mark (i n)) hnear
  -- A later mark in the same cell gives a lower bound on the radius at this time.
  let retained (n : X) : Prop := ∃ n' : X, index n < index n' ∧ cell n = cell n'
  have hρ (n : X) (hn : retained n) : g / (2 * T) * s ≤ historyRadius H (i n) := by
    obtain ⟨n', hnn, hsame⟩ := hn
    have hmono := boundary_mono (H.system.1 ((hil n).trans (htime n n' hnn).le))
      (hcompl (i n).val) (H.mark (i n'))
    have hlip := boundary_lip (U (i n).val) (H.mark (i n)) (H.mark (i n'))
    rw [sphericalDist_comm] at hlip
    have hcomp := hcmp (i n).val _ (H.mem_level (i n))
    change δ (U (i n).val) (H.mark (i n)) ≤ T * historyRadius H (i n) at hcomp
    have hbound := (hlow n').trans (hmono.trans (hlip.trans (add_le_add hcomp (hcell n n' hsame))))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * T)]
    nlinarith only [hbound]
  let I := (Finset.univ.filter retained).image i
  obtain ⟨labels, hlabels⟩ := hpack y s hs I (by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨hnear n, hρ n (Finset.mem_filter.mp hn).2, hhigh n⟩)
  -- Only the last mark of each geometric cell needs a separate label.
  let encode (n : X) : Fin K ⊕ (Fin J × Fin p) :=
    if hn : retained n then
      Sum.inr (labels ⟨i n, Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hn⟩, rfl⟩⟩, ⟨index n % p, Nat.mod_lt _ hp₀⟩)
    else Sum.inl (cell n)
  have hno (n n' : X) (hnn : index n < index n') (he : encode n = encode n') : False := by
    by_cases hn : retained n <;> by_cases hn' : retained n' <;> simp [encode, hn, hn'] at he
    · have hmod : index n % p = index n' % p := he.2
      have hq' := hlabels _ _ he.1 (hmark n n' hnn)
      have hlt := band_mark_width_ratio H hβ hq hw hr hp
        (band_gap_of_same_residue hnn hmod) (hb n) (hb n') (hil n) (hai n')
      exact hlt.not_ge hq'
    · exact hn ⟨n', hnn, he⟩
  have hencode : Injective encode := by
    intro n n' he
    rcases lt_trichotomy (index n) (index n') with hlt | heq | hgt
    · exact (hno n n' hlt he).elim
    · exact hindex heq
    · exact (hno n' n hgt he.symm).elim
  simpa [ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective hencode


theorem historyBandExceptions : historyBandExceptions_type := by
  classical
  intro d f F hF η ε A χ hη hε hA hχ
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨0, fun H => (hd H.degree_ge_two).elim⟩
  let := criticalLabels_finite (f := f) hd
  let := Fintype.ofFinite (HistoryCriticalPoint f)
  obtain ⟨β, hβ, ratios⟩ := historyWidthRatios f F hF η ε hη hε
  obtain ⟨k, hk₀, hk⟩ := band_dyadic_gap (show 0 < β ^ 2 / A by
    have := hβ.1
    have : 0 < A := by linarith
    positivity)
  obtain ⟨C, hC, hgreen⟩ := (uniformlyThick_green hF).2.2.2.2 χ hχ
  obtain ⟨L, T, hL, hT, hcmp⟩ := hF.2
  have hcompl (V : Set S) (hV : V ∈ F) : Vᶜ.Nonempty := by
    obtain ⟨σ, _, htr⟩ := hF.1
    obtain ⟨x, hx, _⟩ := htr V hV
    exact ⟨x, hx⟩
  let C' := C * T
  let g := ε / C
  let b := (T + C * T) / L
  have hC' : 0 < C' := mul_pos hC hT
  have hg : 0 < g := div_pos hε hC
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨K, hcells⟩ := boundedSphericalCells C' (g / 2) hC' (by positivity)
  obtain ⟨J, _, q, _, hq, pack⟩ := historyPacking f F hF η ε C' (g / (2 * T)) b hη hε
    hC' (by positivity) hb
  obtain ⟨p, hp₀, hp⟩ := band_dyadic_gap (show 0 < q * (β / A) by
    have := hβ.1
    have : 0 < A := by linarith
    positivity)
  refine ⟨k * (2 * d - 1) + (k * Fintype.card (HistoryCriticalPoint f)) * (K + J * p), ?_⟩
  intro N U H hU m s hc e₀
  obtain ⟨hw, hr⟩ := ratios H hU m s hc
  have hpack := (pack H hU m s hc).2
  let bad := {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
    (a = 0 ∨ ¬ HistoryBandHasConstantStatus m a l)}
  let X := {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
    a ≠ 0 ∧ HistoryBandHasConstantStatus m a l ∧ χ < historyBandGreenHeight H m a l}
  have hsub : {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
      (a = 0 ∨ ¬ HistoryBandHasConstantStatus m a l ∨
        χ < historyBandGreenHeight H m a l)} ⊆ bad ∪ X := by
    rintro h ⟨a, l, hband, hzero | hstatus | hlarge⟩
    · exact Or.inl ⟨a, l, hband, Or.inl hzero⟩
    · exact Or.inl ⟨a, l, hband, Or.inr hstatus⟩
    · by_cases hz : a = 0
      · exact Or.inl ⟨a, l, hband, Or.inl hz⟩
      by_cases hs : HistoryBandHasConstantStatus m a l
      · exact Or.inr ⟨a, l, hband, hz, hs, hlarge⟩
      · exact Or.inl ⟨a, l, hband, Or.inr hs⟩
  have hbad : bad.encard ≤ (↑(k * (2 * d - 1)) : ℕ∞) :=
    historyExceptionalBandsBound H m hβ hw hr hA hk
  have hselect (n : X) : ∃ (a l i : Fin (N + 1)) (c : HistoryCriticalPoint f),
      IsCompleteHistoryBand H A e₀ n.val a l ∧ 1 ≤ a.val ∧ a < i ∧ i ≤ l ∧
        m c ≤ (a.val : ℕ∞) ∧ m c ≤ (i.val : ℕ∞) ∧
        χ < sphereGreen (U a.val) c.val (H.mark i) := by
    obtain ⟨a, l, hband, hza, hstatus, hlarge⟩ := n.property
    obtain ⟨i, c, hai, hil, hm, hG⟩ := bandGreenHeight_witness H m a l hχ hlarge
    have ha : 1 ≤ a.val := Nat.pos_of_ne_zero fun h => hza (Fin.ext h)
    have hma : m c ≤ (a.val : ℕ∞) := by
      rcases hstatus c with hearly | hlate
      · exact ((hearly i hai.le hil).not_ge hm).elim
      · exact hlate a le_rfl (hai.le.trans hil)
    exact ⟨a, l, i, c, hband, ha, hai, hil, hma, hm, hG⟩
  choose a l i c hdata using hselect
  let tag (n : X) : Fin k × HistoryCriticalPoint f :=
    (⟨n.val % k, Nat.mod_lt _ hk₀⟩, c n)
  have hX : X.encard ≤ (↑((k * Fintype.card (HistoryCriticalPoint f)) * (K + J * p)) : ℕ∞) := by
    rw [← Fintype.card_fin k, ← Fintype.card_prod]
    apply encard_fibers_le tag
    intro z
    let Y := {n : X // tag n = z}
    have geom (n : Y) :
        DiskSpec.sphericalDist z.2.val (H.mark (i n.val)) ≤ C' * (s z.2).val ∧
        g * (s z.2).val ≤ δ (U (a n.val).val) (H.mark (i n.val)) ∧
        historyRadius H (i n.val) ≤ b * (s z.2).val := by
      have hcz : c n.val = z.2 := congrArg Prod.snd n.property
      obtain ⟨_, ha, hai, _, hma, hmi, hG⟩ := hdata n.val
      rw [← hcz]
      exact largeGreen_geometry H hU hχ hC hL hT hcmp hcompl hgreen m s hc ha hai _ hma hmi hG
    refine largeGreen_fiber_bound H hβ hq hT hw hr hk hp hp₀
      (fun n => hcompl _ (hU (mem_range_self n)))
      (fun n x hx => ((hcmp _ (hU (mem_range_self n))).2 x hx).2)
      hcells (fun y t ht I hI => ?_)
      Y (fun n => n.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h)) ?_
      z.2.val (s z.2).val (s z.2).property (a ∘ Subtype.val) (l ∘ Subtype.val)
      (i ∘ Subtype.val) (fun n => (hdata n.val).1)
      (fun n => (hdata n.val).2.2.1) (fun n => (hdata n.val).2.2.2.1)
      (fun n => (geom n).1) (fun n => (geom n).2.1) (fun n => (geom n).2.2)
    · obtain ⟨labels, hlabels⟩ := hpack y t ht I hI
      exact ⟨labels, fun i j he => (hlabels i j he).2⟩
    · intro n n'
      exact (congrArg (fun z : Fin k × HistoryCriticalPoint f => z.1.val) n.property).trans
        (congrArg (fun z : Fin k × HistoryCriticalPoint f => z.1.val) n'.property).symm
  exact (encard_le_encard hsub).trans ((encard_union_le _ _).trans (by
    rw [Nat.cast_add]
    exact add_le_add hbad hX))

theorem historyBandFailureSequence : historyBandFailureSequence_type := by
  classical
  intro d f 𝒰 h𝒰 η ε A κ κ₀ τ hη hε hA _ _ _ hfail
  -- At step n, discard the first n indices and use a Green threshold tending to zero.
  let test (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < test n := by dsimp [test]; positivity
  have existsBand (n : ℕ) : ∃ b : HistoryBandData f,
      range b.levels ⊆ 𝒰 ∧
      HasHistoryClearance b.history η ε b.cutoffs b.units ∧
      IsCompleteHistoryBand b.history A b.initialScale b.gridIndex b.a b.l ∧
      1 ≤ b.a.val ∧ HistoryBandHasConstantStatus b.cutoffs b.a b.l ∧
      n ≤ b.gridIndex ∧ historyBandGreenHeight b.history b.cutoffs b.a b.l ≤ test n ∧
      ¬ HasHistoryBandRepetition b.history b.a b.l
        (historyBandScale b.initialScale b.gridIndex) κ κ₀ τ := by
    obtain ⟨B, hB⟩ := historyBandExceptions f 𝒰 h𝒰 η ε A (test n) hη hε hA (ht n)
    by_contra hn
    apply hfail
    refine ⟨B + n, ?_⟩
    intro N U H hU m s hc e₀
    let bad := {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
      (a = 0 ∨ ¬ HistoryBandHasConstantStatus m a l ∨ test n < historyBandGreenHeight H m a l)}
    have hbad : bad.encard ≤ (B : ℕ∞) := hB H hU m s hc e₀
    have hsub : {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
        ¬ HasHistoryBandRepetition H a l (historyBandScale e₀ h) κ κ₀ τ} ⊆
        bad ∪ {h : ℕ | h < n} := by
      rintro h ⟨a, l, hband, hrep⟩
      by_contra hout
      have hbad' : h ∉ bad := fun hmem => hout (Or.inl hmem)
      have hz : a ≠ 0 := fun he => hbad' ⟨a, l, hband, Or.inl he⟩
      have hs : HistoryBandHasConstantStatus m a l := by
        by_contra hh
        exact hbad' ⟨a, l, hband, Or.inr (Or.inl hh)⟩
      have hG : historyBandGreenHeight H m a l ≤ test n :=
        le_of_not_gt fun hG => hbad' ⟨a, l, hband, Or.inr (Or.inr hG)⟩
      exact hn ⟨⟨N, U, H, m, s, e₀, h, a, l⟩, hU, hc, hband,
        Nat.pos_of_ne_zero (fun he => hz (Fin.ext he)), hs,
        le_of_not_gt (fun he => hout (Or.inr he)), hG, hrep⟩
    refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
    rw [Nat.encard_range, Nat.cast_add]
    exact add_le_add hbad le_rfl
  choose bands hb using existsBand
  obtain ⟨β, hβ, ratios⟩ := historyWidthRatios f 𝒰 h𝒰 η ε hη hε
  have hratio (n : ℕ) :
      let b := bands n
      0 ≤ historyBandWidth b.history b.a / historyRadius b.history 0 ∧
        historyBandWidth b.history b.a / historyRadius b.history 0 ≤
          (1 / β) * (1 / 2 : ℝ) ^ n := by
    dsimp only
    let b := bands n
    obtain ⟨hU, hc, hband, _, _, hgrid, _, _⟩ := hb n
    obtain ⟨hw, hr⟩ := ratios b.history hU b.cutoffs b.units hc
    have hρ : 0 < historyRadius b.history 0 := by
      change 0 < HistorySpec.historyRadius b.history 0
      rw [← historyWidth_zero b.history]
      exact hw 0
    obtain ⟨a, l, _, hu, _, _, hupper, _, _⟩ :=
      historyBandRange b.history hβ hw hr hA hband.2.1 hband.2.2.1 hband.2.2.2.1
    obtain ⟨ha, _⟩ := hu _ _ hband
    rw [← ha] at hupper
    refine ⟨div_nonneg (hw b.a).le hρ.le, (div_le_div_of_nonneg_right hupper hρ.le).trans ?_⟩
    have hpower : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ b.gridIndex :=
      pow_le_pow_right₀ (by norm_num) hgrid
    have hδ : b.initialScale ≤ historyRadius b.history 0 := hband.2.2.1
    calc
      _ ≤ (historyRadius b.history 0 / (2 : ℝ) ^ n / β) / historyRadius b.history 0 := by
        apply div_le_div_of_nonneg_right _ hρ.le
        apply div_le_div_of_nonneg_right _ hβ.1.le
        exact (div_le_div_of_nonneg_right hδ (by positivity)).trans
          (div_le_div_of_nonneg_left hρ.le (by positivity) hpower)
      _ = _ := by
        rw [div_pow, one_pow]
        field_simp
  have hlim₁ : Tendsto (fun n => let b := bands n
      historyBandWidth b.history b.a / historyRadius b.history 0) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
          (by norm_num)).const_mul (1 / β)) (fun n => (hratio n).1) (fun n => (hratio n).2)
  have hlim₂ : Tendsto (fun n => let b := bands n
      historyBandGreenHeight b.history b.cutoffs b.a b.l) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => bandGreenHeight_nonneg _ _ _ _) (fun n => (hb n).2.2.2.2.2.2.1)
  refine ⟨bands, ?_, fun n => ⟨(hb n).1, (hb n).2.2.2.2.2.2.2⟩⟩
  intro F hF
  refine ⟨hA, ?_, ?_, hlim₁.mono_left hF, hlim₂.mono_left hF⟩
  · have hsub : {V | ∃ n i, (bands n).levels i = V} ⊆ 𝒰 := by
      rintro V ⟨n, i, rfl⟩
      exact (hb n).1 (mem_range_self i)
    obtain ⟨⟨σ, hσ, htr⟩, L, T, hL, hT, hcmp⟩ := h𝒰
    exact ⟨⟨σ, hσ, fun V hV => htr V (hsub hV)⟩,
      L, T, hL, hT, fun V hV => hcmp V (hsub hV)⟩
  · intro n
    obtain ⟨_, hc, hcomplete, ha, hstatus, _⟩ := hb n
    exact ⟨hc, hcomplete, ha, hstatus⟩

end YeChenII
