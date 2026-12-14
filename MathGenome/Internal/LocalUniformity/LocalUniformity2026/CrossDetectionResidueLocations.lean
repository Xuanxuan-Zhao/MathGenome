import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CrossDetectionResidueLocations
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Responses
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom
import Mathlib.Logic.Equiv.Fin.Basic
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.Floor

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.CrossDetectionResidueLocations

noncomputable section

open ResponsesSpec SampleSpec

abbrev residue := @LocalUniformity.CrossDetectionResidueLocationsSpec.residue
abbrev rowTerm := @LocalUniformity.CrossDetectionResidueLocationsSpec.rowTerm
abbrev windowEmbedding := @LocalUniformity.CrossDetectionResidueLocationsSpec.windowEmbedding
abbrev locationResidues := @LocalUniformity.CrossDetectionResidueLocationsSpec.locationResidues
abbrev locationRows := @LocalUniformity.CrossDetectionResidueLocationsSpec.locationRows

/-- The residue index and the consecutive index used by the sampling response. -/
theorem field_indices {p i : ℕ} (hp : 0 < p) (hi : 1 ≤ i) :
    (residue p hp (i : ℤ)).val = (i - 1) % p ∧
      ((i : ℤ) - 1) / (p : ℤ) = progressionIndex p i := by
  have hi' : (1 : ℤ) ≤ i := by exact_mod_cast hi
  have he : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  constructor
  · change ((↑i - 1 : ℤ) % ↑p).toNat = _
    rw [← he, ← Int.natCast_emod, Int.toNat_natCast]
  · rw [progressionIndex, ← he, Int.natCast_ediv]


/-- The consecutive index in the virtual grid differs from the original
division index by a translation depending only on the location and label. -/
theorem rowTerm_translate
    {primes : Finset ℕ} (ν : ℕ → ℝ) (a : PairingSpec.GridArray) (b : ℤ)
    (hp : ∀ p : Label primes, 0 < p.val) (p : Label primes) (i : ℕ) (hi : 1 ≤ i) :
    let rs : Residues primes := fun q => residue q.val (hp q) (-b)
    let rows : Rows primes := fun q =>
      ControlledSpec.translate ((b + (rs q).val + 1) / (q.val : ℤ)) (a q.val)
    rowTerm ν rs rows p i =
      ν p.val • PairingSpec.gridComponent p.val (a p.val) (b + (i : ℤ)) := by
  let rs : Residues primes := fun q => residue q.val (hp q) (-b)
  let rows : Rows primes := fun q =>
    ControlledSpec.translate ((b + (rs q).val + 1) / (q.val : ℤ)) (a q.val)
  change rowTerm ν rs rows p i = _
  have hpz : (0 : ℤ) < p.val := by exact_mod_cast hp p
  have he : (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
  have hmod : (i - 1) % p.val = (rs p).val ↔ (p.val : ℤ) ∣ b + (i : ℤ) := by
    have hcast : ((rs p).val : ℤ) = (-b - 1) % (p.val : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')
    rw [← Int.ofNat_inj, hcast, Int.natCast_emod, ← he,
      Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have h : (i : ℤ) - 1 - (-b - 1) = b + i := by ring
    rw [h, ← Int.dvd_iff_emod_eq_zero]
  by_cases hd : (p.val : ℤ) ∣ b + (i : ℤ)
  · have hr := hmod.mpr hd
    have hindex : b + (i : ℤ) = (b + (rs p).val + 1) +
        (p.val : ℤ) * progressionIndex p.val i := by
      have hformula := Int.emod_add_mul_ediv ((i : ℤ) - 1) (p.val : ℤ)
      rw [(field_indices (hp p) hi).2, he, ← Int.natCast_emod, hr] at hformula
      omega
    have hdiv : (b + (i : ℤ)) / (p.val : ℤ) =
        progressionIndex p.val i + (b + (rs p).val + 1) / (p.val : ℤ) := by
      rw [hindex, Int.add_mul_ediv_left _ _ hpz.ne', add_comm]
    simp only [rowTerm, CrossDetectionResidueLocationsSpec.rowTerm, gridIndicator, ite_eq_left hr, mul_one, PairingSpec.gridComponent,
      ite_eq_left hd, rows, ControlledSpec.translate, hdiv, Algebra.smul_def]
    push_cast
    ring
  · simp [rowTerm, CrossDetectionResidueLocationsSpec.rowTerm, gridIndicator, mt hmod.mp hd, PairingSpec.gridComponent, hd]


theorem windowEmbedding_apply (I : ShortInterval) (i : ℕ) :
    windowEmbedding I i = ⌊I.v⌋ + (i : ℤ) := rfl

theorem window_map (I : ShortInterval) :
    I.integers = (initialSegment I.integers.card).map (windowEmbedding I) := by
  ext n
  rw [Quant.residue_coordinate, Finset.mem_map]
  simp only [windowEmbedding_apply, eq_comm]


theorem countWeight_location (I : ShortInterval) {primes : Finset ℕ}
    (ν : ℕ → ℝ) (hp : ∀ p : Label primes, 0 < p.val)
    {i : ℕ} (hi : 1 ≤ i) :
    countWeight ν (locationResidues I hp) i =
      QuantSpec.currentWeight primes ν (⌊I.v⌋ + (i : ℤ)).natAbs := by
  classical
  rw [Quant.current_weight_formula]
  unfold countWeight
  let b := ⌊I.v⌋
  have hk (q : Label primes) :
      ν q.val * q.val * gridIndicator q.val (locationResidues I hp q) i =
        ν q.val * (if q.val ∣ (b + (i : ℤ)).natAbs then (q.val : ℝ) else 0) := by
    have ht := rowTerm_translate ν (fun _ _ => 1) b hp q i hi
    simp only [rowTerm, CrossDetectionResidueLocationsSpec.rowTerm, b, Complex.real_smul, ControlledSpec.translate, mul_one,
      PairingSpec.gridComponent, mul_one] at ht
    have he : (q.val : ℤ) ∣ b + (i : ℤ) ↔ q.val ∣ (b + (i : ℤ)).natAbs := by
      simp [← Int.natAbs_dvd_natAbs]
    by_cases h : (q.val : ℤ) ∣ b + (i : ℤ)
    · rw [ite_eq_left h] at ht
      rw [ite_eq_left (he.mp h)]
      exact_mod_cast ht
    · rw [ite_eq_right h, mul_zero] at ht
      rw [ite_eq_right (mt he.mpr h), mul_zero]
      exact_mod_cast ht
  calc
    _ = ∑ q : Label primes, ν q.val * (if q.val ∣ (b + (i : ℤ)).natAbs then (q.val : ℝ) else 0) :=
      Finset.sum_congr rfl (fun q _ => hk q)
    _ = _ := Finset.sum_finset_coe (fun q => ν q * (if q ∣ (b + (i : ℤ)).natAbs then (q : ℝ) else 0)) primes


/-- Apply the sampling result to the full controlled row and column classes.
The finite nets are chosen at each scale before the clip or residues are given. -/
private theorem controlled_sampling.{w}
    (sampling : SampleSpec.samplingStatement.{w})
    (controlledNets : SampleSpec.controlledNetsStatement.{w})
    {ι : Type w} (l : Filter ι) (t h P X : ι → ℝ)
    (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ)
    (da db fa fb J : ℕ) (A Ca Cb c E₀ : ℝ)
    (hs : QuantSpec.LocalScale l t h P X primes ν)
    (hA : 0 < A) (hCa : 0 < Ca) (hCb : 0 < Cb) (hc : 0 < c) (hE₀ : 0 < E₀) :
    ∀ E : ℝ, 0 < E → ∀ᶠ i in l,
      ∀ (L : ℕ) (D₀ D₁ : ℝ) (S T : Set IntegerSequence),
        (L : ℝ) ≤ P i ^ J →
        CutoffBounds D₀ D₁ (Real.exp (t i ^ E₀)) →
        ControlledFamilyAt da fa (t i) Ca S →
        ControlledFamilyAt db fb (t i) Cb T →
        ∃ bad : (Fin L → ℕ → ℝ) → Set (Residues (primes i)),
          ∀ Wc : Fin L → ℕ → ℝ,
            (SampleUniformSpec.residueMeasure (primes i)).real (bad Wc) ≤ Real.exp (-(t i ^ E)) ∧
            ∀ (n : Fin L) (rs : Residues (primes i)), rs ∉ bad Wc →
              let N := n.val + 1
              c * (h i * P i) ≤ N →
              ClippedWeight N D₀ (Wc n) → Count N (ν i) rs D₁ →
              ∀ a : Rows (primes i), (∀ p, a p ∈ S) →
              ∀ b : Rows (primes i), (∀ q, b q ∈ T) →
                Real.exp (-(t i ^ A)) ≤ ‖offDiagonal N (ν i) rs (Wc n) a b‖ →
                Real.exp (-(t i ^ A)) / 2 ≤ allResidueMean N (ν i) rs (Wc n) a (fun _ _ => T) := by
  intro E hE
  obtain ⟨Fa, hFa, hnetA⟩ := controlledNets l t h P da fa J A Ca E₀ hs.1 hA hCa hE₀
  obtain ⟨Fb, hFb, hnetB⟩ := controlledNets l t h P db fb J A Cb E₀ hs.1 hA hCb hE₀
  let C := max E₀ (max Fa Fb)
  have hC : 0 < C := hE₀.trans_le (le_max_left _ _)
  have hsam := sampling l t h P X primes ν A C c J hs hA hC hc E hE
  filter_upwards [hnetA, hnetB, hsam, hs.1.1.eventually_ge_atTop 1] with i hnetA hnetB hsam ht
  intro L D₀ D₁ S T hL hcut hS hT
  obtain ⟨K, center, hcenter, hK⟩ := hnetA L D₀ D₁ S hL hcut hS
  obtain ⟨H, test, htest, hH⟩ := hnetB L D₀ D₁ T hL hcut hT
  have he (x : ℝ) (hx : x ≤ C) : Real.exp (t i ^ x) ≤ Real.exp (t i ^ C) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht hx)
  have hcutC : CutoffBounds D₀ D₁ (Real.exp (t i ^ C)) :=
    ⟨hcut.1, hcut.2.1.trans (he E₀ (le_max_left _ _)), hcut.2.2.1,
      hcut.2.2.2.trans (he E₀ (le_max_left _ _))⟩
  let m := sampleSize (P i) (h i)
  let ξ := Real.exp (-(t i ^ A)) / 1000
  refine ⟨fun Wc => SampleUniformSpec.exceptional m L (ν i) Wc (fun _ _ _ => T) center D₀ D₁ ξ, ?_⟩
  intro Wc
  obtain ⟨hbad, hgood⟩ := hsam L K H D₀ D₁ S T center test hL hcutC
    (Responses.controlledFamily_oneBounded _ _ _ _ _ hS)
    (Responses.controlledFamily_oneBounded _ _ _ _ _ hT) hcenter htest
    (hK.trans (he Fa ((le_max_left _ _).trans (le_max_right _ _))))
    (hH.trans (he Fb ((le_max_right _ _).trans (le_max_right _ _))))
    Wc (fun _ _ _ => T) (fun _ _ _ => Set.Subset.rfl)
  refine ⟨hbad, ?_⟩
  intro n rs hrs
  dsimp only
  intro hN hW hcount a ha
  exact (hgood n rs hrs hN hW hcount a ha).2


set_option maxHeartbeats 500000 in
open Classical in
/-- Transfer a finite residue event to a measurable real-location event once
the CRT comparison for its indicator is available. -/
private theorem location_exception_of_crt
    {α : Type*} [Fintype α] (d : α → ℕ) [∀ p, NeZero (d p)]
    (V : ℝ → ℝ) (hV : Measurable V) (a b Z δ ε : ℝ)
    (ha : 0 < a) (hab : a < b) (hZ : 0 < Z)
    (events : ℕ → Set (∀ p, ZMod (d p)))
    (hδ : ∀ N : ℕ, WeightMomSpec.residueMean d
      (fun r => if r ∈ events N then (1 : ℝ) else 0) ≤ δ)
    (hcrt :
      let S := Set.Ioc (a * Z) (b * Z)
      let N := fun z => (ShortInterval.mk z (V z)).integers.card
      |(∫ z in S, (if WeightMomSpec.residueAt d ⌊z⌋ ∈ events (N z) then (1 : ℝ) else 0)) -
        (∫ z in S, WeightMomSpec.residueMean d
          (fun r => if r ∈ events (N z) then (1 : ℝ) else 0))| ≤ ((b - a) * Z) * ε) :
    let bad := Set.Ioc (a * Z) (b * Z) ∩
      {z | WeightMomSpec.residueAt d ⌊z⌋ ∈ events (ShortInterval.mk z (V z)).integers.card}
    MeasurableSet bad ∧ QuantSpec.locationMeasure bad ≤
      ENNReal.ofReal (((b - a) / a) * (δ + ε)) := by
  classical
  dsimp only at hcrt ⊢
  let S := Set.Ioc (a * Z) (b * Z)
  let N := fun z => (ShortInterval.mk z (V z)).integers.card
  let A : Set ℝ := {z | WeightMomSpec.residueAt d ⌊z⌋ ∈ events (N z)}
  let G (k : ℕ) := WeightMomSpec.residueMean d (fun r => if r ∈ events k then (1 : ℝ) else 0)
  have hN : Measurable N :=
    (measurable_of_countable (fun x : ℤ × ℤ => (Finset.Ioc x.1 x.2).card)).comp
      (Int.measurable_floor.prodMk (measurable_id.add hV).floor)
  have hp := Int.measurable_floor.prodMk hN
  have hA : MeasurableSet A := hp ((Set.to_countable
    {x : ℤ × ℕ | WeightMomSpec.residueAt d x.1 ∈ events x.2}).measurableSet)
  have hS : MeasurableSet S := measurableSet_Ioc
  have hm : MeasurableSet (S ∩ A) := hS.inter hA
  refine ⟨hm, ?_⟩
  have hvol : MeasureTheory.volume S = ENNReal.ofReal ((b - a) * Z) := by
    simp [S, Real.volume_Ioc, sub_mul]
  have hsfinite : MeasureTheory.volume S ≠ ⊤ := hvol ▸ ENNReal.ofReal_ne_top
  have hbfinite : MeasureTheory.volume (S ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hsfinite (MeasureTheory.measure_mono Set.inter_subset_left)
  have hI :
      (∫ z in S, (if WeightMomSpec.residueAt d ⌊z⌋ ∈ events (N z) then (1 : ℝ) else 0)) =
        MeasureTheory.volume.real (S ∩ A) := by
    change (∫ z in S, Set.indicator A (fun _ => (1 : ℝ)) z) = _
    rw [MeasureTheory.integral_indicator hA, MeasureTheory.Measure.restrict_restrict hA,
      MeasureTheory.integral_const, smul_eq_mul, mul_one, Set.inter_comm,
      MeasureTheory.measureReal_restrict_apply_univ]
  have hG (k : ℕ) : 0 ≤ G k := by
    unfold G WeightMomSpec.residueMean
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num))
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hGi : MeasureTheory.IntegrableOn (G ∘ N) S := by
    refine MeasureTheory.IntegrableOn.of_bound (hsfinite.lt_top) (by exact
      ((measurable_of_countable G).comp hN).aestronglyMeasurable) δ ?_
    exact Filter.Eventually.of_forall fun z => (Real.norm_of_nonneg (hG _)).trans_le (hδ _)
  have hGbound : (∫ z in S, G (N z)) ≤ ((b - a) * Z) * δ := by
    calc
      _ ≤ ∫ _z in S, δ := MeasureTheory.setIntegral_mono_on hGi
        (MeasureTheory.integrableOn_const hsfinite) hS (fun z _ => hδ (N z))
      _ = _ := by
        rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
          MeasureTheory.Measure.real, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hv : MeasureTheory.volume.real (S ∩ A) ≤ ((b - a) * Z) * (δ + ε) := by
    change |(∫ z in S, if WeightMomSpec.residueAt d ⌊z⌋ ∈ events (N z) then (1 : ℝ) else 0) -
      (∫ z in S, G (N z))| ≤ ((b - a) * Z) * ε at hcrt
    rw [hI] at hcrt
    have hh := (le_abs_self _).trans hcrt
    rw [mul_add]
    linarith only [hh, hGbound]
  have hb : MeasureTheory.volume (S ∩ A) ≤ ENNReal.ofReal (((b - a) * Z) * (δ + ε)) := by
    change (MeasureTheory.volume (S ∩ A)).toReal ≤ _ at hv
    exact (ENNReal.ofReal_toReal hbfinite).symm.le.trans (ENNReal.ofReal_le_ofReal hv)
  change QuantSpec.locationMeasure (S ∩ A) ≤ _
  rw [QuantSpec.locationMeasure, MeasureTheory.withDensity_apply _ hm]
  calc
    _ ≤ ∫⁻ _ in S ∩ A, ENNReal.ofReal (a * Z)⁻¹ := by
      apply MeasureTheory.lintegral_mono_ae
      exact MeasureTheory.ae_restrict_of_forall_mem hm fun z hz => ENNReal.ofReal_le_ofReal
        (inv_anti₀ (mul_pos ha hZ) hz.1.1.le)
    _ ≤ ENNReal.ofReal (a * Z)⁻¹ * ENNReal.ofReal (((b - a) * Z) * (δ + ε)) := by
      rw [MeasureTheory.setLIntegral_const]
      exact mul_le_mul (le_refl _) hb (by positivity) (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

section FiniteResidueLaws

open WeightMomSpec MeasureTheory Classical

private theorem expect_residueMean {α : Type*} [Fintype α] (d : α → ℕ)
    [∀ a, NeZero (d a)] (f : (∀ a, ZMod (d a)) → ℝ) :
    (𝔼 x, f x) = residueMean d f := by
  rw [Fintype.expect_eq_sum_div_card, residueMean, Fintype.card_pi]
  simp [Nat.cast_prod, ZMod.card]

private theorem expect_bound {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {b : ℝ} (hf : ∀ x, f x ≤ b) : (𝔼 x, f x) ≤ b := by
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := α))]
  simpa [mul_comm, nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset α))
    fun x _ => hf x

private theorem expect_split {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (e : Ω ≃ A × B) (F : A → B → ℝ) :
    (𝔼 x, F (e x).1 (e x).2) = 𝔼 a, 𝔼 b, F a b := by
  rw [Fintype.expect_equiv e _ (fun y => F y.1 y.2) (fun _ => rfl)]
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product' (Finset.univ : Finset A) (Finset.univ : Finset B) F

private theorem zmod_fin_value (n : ℕ) [NeZero n] (v : ZMod n) :
    ((ZMod.finEquiv n).symm v).val = v.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The first coordinate is the high digit. The second is the least
nonnegative residue of the negative translated coordinate minus one. -/
private def residueDigits (p : ℕ) (hp : 0 < p) : ZMod (p ^ 2) ≃ Fin p × Fin p := by
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne'⟩
  exact ((Equiv.neg _).trans (Equiv.subRight 1)).trans
    (((ZMod.finEquiv (p ^ 2)).symm.toEquiv).trans
      ((finCongr (pow_two p)).trans finProdFinEquiv.symm))

private theorem residueDigits_cast (p : ℕ) (hp : 0 < p) (z : ℤ) :
    ((residueDigits p hp (z : ZMod (p ^ 2))).2.val : ℤ) = (-z - 1) % (p : ℤ) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne'⟩
  change ((((ZMod.finEquiv (p ^ 2)).symm (-(z : ZMod (p ^ 2)) - 1)).val % p : ℕ) : ℤ) = _
  rw [zmod_fin_value, Int.natCast_emod, ← Int.cast_one, ← Int.cast_neg, ← Int.cast_sub,
    ZMod.val_intCast, Nat.cast_pow, Int.emod_emod_of_dvd _ (dvd_pow_self _ (by decide))]

private abbrev BandLabel (s : Finset ℕ) := {p : ℕ // p ∈ s}
private abbrev OldCoordinate (s o : Finset ℕ) :=
  (p : {p : BandLabel (s ∪ o) // p.1 ∉ s}) → ZMod (squaredPrimeModulus (s ∪ o) p.val)
private abbrev CurrentCoordinate (s : Finset ℕ) := (p : BandLabel s) → Fin p.val

private def currentLabelEquiv (s o : Finset ℕ) :
    {p : BandLabel (s ∪ o) // p.1 ∈ s} ≃ BandLabel s where
  toFun p := ⟨p.1.1, p.property⟩
  invFun p := ⟨⟨p.val, Finset.mem_union_left o p.property⟩, p.property⟩
  left_inv p := by ext; rfl
  right_inv p := by ext; rfl

private theorem square_eq (s : Finset ℕ) (p : BandLabel s) (hp : 0 < p.val) :
    squaredPrimeModulus s p = p.val ^ 2 := by
  simp [squaredPrimeModulus, max_eq_right (Nat.succ_le_of_lt hp)]

private def splitResidues (s o : Finset ℕ) (hp : ∀ p ∈ s, 0 < p) :
    ((p : BandLabel (s ∪ o)) → ZMod (squaredPrimeModulus (s ∪ o) p)) ≃
      (CurrentCoordinate s × CurrentCoordinate s) × OldCoordinate s o :=
  (Equiv.piEquivPiSubtypeProd (fun p : BandLabel (s ∪ o) => p.val ∈ s)
      (fun p => ZMod (squaredPrimeModulus (s ∪ o) p))).trans
    (Equiv.prodCongr
      ((Equiv.piCongr (currentLabelEquiv s o) (fun p =>
        (Equiv.cast (congrArg ZMod (square_eq (s ∪ o) p.val (hp _ p.property)))).trans
          (residueDigits _ (hp _ p.property)))).trans
        (show ((p : BandLabel s) → Fin p.val × Fin p.val) ≃
            (CurrentCoordinate s × CurrentCoordinate s) from
          { toFun := fun f => (fun p => (f p).1, fun p => (f p).2)
            invFun := fun f p => (f.1 p, f.2 p)
            left_inv := fun f => by funext p; rfl
            right_inv := fun f => rfl }))
      (Equiv.refl _))

private theorem splitResidues_old (s o : Finset ℕ) (hp : ∀ p ∈ s, 0 < p)
    (x : (p : BandLabel (s ∪ o)) → ZMod (squaredPrimeModulus (s ∪ o) p)) :
    (splitResidues s o hp x).2 = fun (p : {p : BandLabel (s ∪ o) // p.val ∉ s}) => x p.val := rfl

private theorem splitResidues_cast (s o : Finset ℕ) (hp : ∀ p ∈ s, 0 < p) (z : ℤ)
    (p : BandLabel s) :
    (((splitResidues s o hp (residueAt _ z)).1.2 p).val : ℤ) =
      (-z - 1) % (p.val : ℤ) := by
  let q := (currentLabelEquiv s o).symm p
  have he : squaredPrimeModulus (s ∪ o) q.val = p.val ^ 2 :=
    square_eq (s ∪ o) q.val (hp _ q.property)
  change ((residueDigits p.val (hp _ p.property)
    (cast (congrArg ZMod he) (residueAt _ z q.val))).2.val : ℤ) = _
  have hcast : cast (congrArg ZMod he) (residueAt _ z q.val) = (z : ZMod (p.val ^ 2)) := by
    have h (n m : ℕ) (hnm : n = m) : cast (congrArg ZMod hnm) (z : ZMod n) = (z : ZMod m) := by
      subst m
      rfl
    exact h _ _ he
  rw [hcast, residueDigits_cast]

private theorem joint_residue_bound (s o : Finset ℕ) (hp : ∀ p ∈ s, 0 < p)
    (F : OldCoordinate s o → CurrentCoordinate s → ℝ) (c : ℝ)
    (hF : ∀ r, (𝔼 x, F r x) ≤ c) :
    residueMean (squaredPrimeModulus (s ∪ o))
      (fun x => F (splitResidues s o hp x).2 (splitResidues s o hp x).1.2) ≤ c := by
  let _ : DecidableEq (BandLabel (s ∪ o)) := fun a b => Classical.propDecidable (a = b)
  let _ : Nonempty (CurrentCoordinate s) := ⟨fun p => ⟨0, hp _ p.property⟩⟩
  let _ : Nonempty (OldCoordinate s o) := ⟨fun _ => 0⟩
  let e := (splitResidues s o hp).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl (OldCoordinate s o))
      (Equiv.prodComm (CurrentCoordinate s) (CurrentCoordinate s))))
  rw [← expect_residueMean]
  have heq : (fun x => F (splitResidues s o hp x).2 (splitResidues s o hp x).1.2) =
      (fun x => F (e x).1 (e x).2.1) := rfl
  rw [heq]
  refine le_trans ?_ (expect_bound hF)
  have hsplit := expect_split e (fun a b => F a b.1)
  have hinner (r : OldCoordinate s o) :
      (𝔼 a : CurrentCoordinate s × CurrentCoordinate s, F r a.1) = 𝔼 u, F r u := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [Fintype.expect_const]
  simp_rw [hinner] at hsplit
  exact (le_of_eq hsplit)

private theorem residueMeasure_expect (s : Finset ℕ) (S : Set (ResponsesSpec.Residues s))
    (hp : ∀ p ∈ s, 0 < p) :
    (SampleUniformSpec.residueMeasure s).real S = 𝔼 r, if r ∈ S then (1 : ℝ) else 0 := by
  let T := Finset.univ.filter fun r : ResponsesSpec.Residues s => r ∈ S
  have hT : (T : Set (ResponsesSpec.Residues s)) = S := by ext r; simp [T]
  let _ : ∀ p : ResponsesSpec.Label s, Nonempty (Fin p.val) := fun p => ⟨⟨0, hp _ p.property⟩⟩
  let _ : IsProbabilityMeasure (SampleUniformSpec.residueMeasure s) := by
    unfold SampleUniformSpec.residueMeasure
    infer_instance
  rw [← hT, ← MeasureTheory.sum_measureReal_singleton]
  simp_rw [SampleUniform.residueMeasure_singleton, ResponsesSpec.residueLaw]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin, div_eq_mul_inv, Finset.prod_inv_distrib]
  simp [T, nsmul_eq_mul]

/-- A bound holding for the sampling law with every prescribed previous
residue vector also holds for the full prime-square law. -/
private theorem sampling_probability_on_squares
    (s o : Finset ℕ) (hp : ∀ p ∈ s, 0 < p)
    (bad : OldCoordinate s o → Set (ResponsesSpec.Residues s)) (δ : ℝ)
    (hbad : ∀ r, (SampleUniformSpec.residueMeasure s).real (bad r) ≤ δ) :
    residueMean (squaredPrimeModulus (s ∪ o)) (fun x =>
      if (splitResidues s o hp x).1.2 ∈ bad ((splitResidues s o hp x).2)
      then 1 else 0) ≤ δ :=
  joint_residue_bound s o hp (fun r x => if x ∈ bad r then 1 else 0) δ
    (fun r => (residueMeasure_expect s (bad r) hp).ge.trans (hbad r))


/-- An integer lifting an arbitrary vector of prime-square residues. -/
private theorem represents_residues {α : Type*} [Fintype α] (d : α → ℕ)
    [∀ p, NeZero (d p)] (hcop : Pairwise fun p q => Nat.Coprime (d p) (d q))
    (r : (p : α) → ZMod (d p)) :
    ∃ z : ℤ, residueAt d z = r := by
  obtain ⟨e, _, he, _⟩ := Congruences.chineseRemainder d
    (fun p => Nat.pos_of_ne_zero (NeZero.ne (d p))) hcop
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (e.symm r)
  refine ⟨z, funext fun p => ?_⟩
  change (z : ZMod (d p)) = r p
  rw [← he z p, hz, e.apply_symm_apply]

private theorem previousWeight_same_residues (o : Finset ℕ) (μ : ℕ → ℝ)
    (hprime : ∀ p ∈ o, Nat.Prime p) {x y : ℤ}
    (h : ∀ p ∈ o, Int.ModEq ((p : ℤ) ^ 2) x y) :
    QuantSpec.previousWeight (some (o, μ)) x.natAbs =
      QuantSpec.previousWeight (some (o, μ)) y.natAbs := by
  rw [Quant.previous_weight_formula.2, Quant.previous_weight_formula.2]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hdiv : p * q ∣ x.natAbs ↔ p * q ∣ y.natAbs := by
    have hd (d : ℕ) (hm : Int.ModEq (d : ℤ) x y) :
        d ∣ x.natAbs ↔ d ∣ y.natAbs := by
      have hx : d ∣ x.natAbs ↔ (d : ℤ) ∣ x := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      have hy : d ∣ y.natAbs ↔ (d : ℤ) ∣ y := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      rw [hx, hy, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
      exact ⟨fun hx => hm.symm.trans hx, fun hy => hm.trans hy⟩
    by_cases he : p = q
    · subst q
      apply hd
      simpa only [pow_two, Nat.cast_mul] using h p hp
    · have hcp := (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr he
      have hf (r : ℕ) (hr : r ∈ o) : r ∣ x.natAbs ↔ r ∣ y.natAbs :=
        hd r ((h r hr).of_dvd (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)))
      constructor
      · intro hx
        exact hcp.mul_dvd_of_dvd_of_dvd ((hf p hp).mp (dvd_of_mul_right_dvd hx))
          ((hf q hq).mp (dvd_of_mul_left_dvd hx))
      · intro hy
        exact hcp.mul_dvd_of_dvd_of_dvd ((hf p hp).mpr (dvd_of_mul_right_dvd hy))
          ((hf q hq).mpr (dvd_of_mul_left_dvd hy))
  by_cases hx : p * q ∣ x.natAbs
  · simp [hx, hdiv.mp hx]
  · have hy : ¬p * q ∣ y.natAbs := mt hdiv.mpr hx
    simp [hx, hy]


open private squaredPrime_coprime from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

private theorem old_coordinate_exists (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (r : OldCoordinate s o) :
    ∃ z : ℤ, ∀ p, (z : ZMod (squaredPrimeModulus (s ∪ o) p.val)) = r p := by
  let d (p : {p : BandLabel (s ∪ o) // p.val ∉ s}) := squaredPrimeModulus (s ∪ o) p.val
  have hcop : Pairwise (fun p q => (d p).Coprime (d q)) :=
    fun _ _ hne => squaredPrime_coprime hp (fun h => hne (Subtype.ext h))
  let _ : ∀ p, NeZero (d p) := fun _ => inferInstanceAs (NeZero (squaredPrimeModulus _ _))
  obtain ⟨z, hz⟩ := represents_residues d hcop r
  exact ⟨z, fun p => congrFun hz p⟩

private def oldLocation (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (r : OldCoordinate s o) : ℤ := Classical.choose (old_coordinate_exists s o hp r)

/-- The virtual old weight depends only on old coordinates. -/
private theorem oldLocation_weight (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (hdis : Disjoint s o) (μ : ℕ → ℝ) (z n : ℤ) :
    let r : OldCoordinate s o := fun p => residueAt _ z p.val
    QuantSpec.previousWeight (some (o, μ)) (oldLocation s o hp r + n).natAbs =
      QuantSpec.previousWeight (some (o, μ)) (z + n).natAbs := by
  dsimp only
  apply previousWeight_same_residues o μ (fun p hp' => hp p (Finset.mem_union_right s hp'))
  intro p hp'
  let q : BandLabel (s ∪ o) := ⟨p, Finset.mem_union_right s hp'⟩
  have hqs : q.val ∉ s := fun h => Finset.disjoint_left.mp hdis h hp'
  have he := Classical.choose_spec (old_coordinate_exists s o hp (fun p => residueAt _ z p.val)) ⟨q, hqs⟩
  change ((oldLocation s o hp (fun p => residueAt _ z p.val) : ℤ) :
    ZMod (squaredPrimeModulus (s ∪ o) q)) = (z : ZMod _) at he
  have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp he
  rw [square_eq (s ∪ o) q (hp _ q.prop).pos] at hm
  push_cast at hm
  exact hm.add_right n


private theorem expect_fintype_irrel {α : Type*} (I₁ I₂ : Fintype α) (F : α → ℝ) :
    (𝔼 x ∈ @Finset.univ α I₁, F x) = 𝔼 x ∈ @Finset.univ α I₂, F x := by
  rw [Subsingleton.elim I₁ I₂]

private theorem expect_finset_sum {α β : Type*} [Fintype α] (s : Finset β)
    (f : β → α → ℝ) :
    (𝔼 x, ∑ b ∈ s, f b x) = ∑ b ∈ s, 𝔼 x, f b x := by
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem expect_coordinate {α : Type*} [Fintype α] [DecidableEq α]
    (β : α → Type*) [∀ x, Fintype (β x)] [∀ x, Nonempty (β x)] (p : α) (F : β p → ℝ) :
    (𝔼 x : (q : α) → β q, F (x p)) = 𝔼 y, F y := by
  calc
    _ = (𝔼 a : β p, 𝔼 _ : ((q : {j // j ≠ p}) → β q.val), F a) :=
      expect_split (Equiv.piSplitAt p β) (fun a _ => F a)
    _ = _ := by simp only [Fintype.expect_const]

private def allResidueDigits (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p) :
    ((p : BandLabel s) → ZMod (squaredPrimeModulus s p)) ≃
      CurrentCoordinate s × CurrentCoordinate s :=
  (Equiv.piCongrRight (fun p : BandLabel s =>
    (Equiv.cast (congrArg ZMod (square_eq s p (hp _ p.property)))).trans
      (residueDigits _ (hp _ p.property)))).trans
    { toFun := fun f => (fun p => (f p).1, fun p => (f p).2)
      invFun := fun f p => (f.1 p, f.2 p)
      left_inv := fun f => by funext p; rfl
      right_inv := fun f => rfl }

/-- The shifted residues modulo the primes retain their uniform law when
obtained from independent uniform residues modulo the squares. -/
private theorem lower_residue_mean (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p)
    (F : CurrentCoordinate s → ℝ) :
    residueMean (squaredPrimeModulus s) (fun x => F (allResidueDigits s hp x).2) = 𝔼 r, F r := by
  let _ : DecidableEq (BandLabel s) := fun a b => Classical.propDecidable (a = b)
  let _ : Nonempty (CurrentCoordinate s) := ⟨fun p => ⟨0, hp _ p.property⟩⟩
  rw [← expect_residueMean, expect_split (allResidueDigits s hp) (fun _ b => F b)]
  simp only [Fintype.expect_const]
  exact expect_fintype_irrel _ _ _

private def lowerToZMod (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p) :
    CurrentCoordinate s ≃ ((p : BandLabel s) → ZMod (currentModulus s p)) :=
  Equiv.piCongrRight (fun p : BandLabel s =>
    ((finCongr (max_eq_right (Nat.succ_le_of_lt (hp _ p.property))).symm).trans
      (ZMod.finEquiv (currentModulus s p)).toEquiv))

private theorem lowerZMod_residue_cast (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p) (z : ℤ) :
    lowerToZMod s hp (allResidueDigits s hp (residueAt _ z)).2 =
      residueAt _ (-z - 1) := by
  funext p
  have h₁ := square_eq s p (hp _ p.property)
  have h₂ : currentModulus s p = p.val := max_eq_right (Nat.succ_le_of_lt (hp _ p.property))
  have h₃ : cast (congrArg ZMod h₁) (residueAt (squaredPrimeModulus s) z p) =
      (z : ZMod (p.val ^ 2)) := by
    exact (show ∀ {u v : ℕ} (h : u = v), cast (congrArg ZMod h) (z : ZMod u) = (z : ZMod v) from
      fun h => by subst h; rfl) h₁
  change ZMod.finEquiv _ (finCongr h₂.symm
    ((residueDigits p.val (hp _ p.property))
      (cast (congrArg ZMod h₁) (residueAt (squaredPrimeModulus s) z p))).2) = _
  rw [h₃]
  have hval := residueDigits_cast p.val (hp _ p.property) z
  have he : ((ZMod.finEquiv (currentModulus s p))
      (finCongr h₂.symm ((residueDigits p.val (hp _ p.property)) (z : ZMod (p.val ^ 2))).2)).val =
      ((residueDigits p.val (hp _ p.property)) (z : ZMod (p.val ^ 2))).2.val := by
    rw [← zmod_fin_value, RingEquiv.symm_apply_apply]
    rfl
  apply (ZMod.val_injective (n := currentModulus s p))
  rw [he]
  have hcast := ZMod.val_intCast (n := currentModulus s p) (-z - 1)
  rw [h₂] at hcast
  have hh := ZMod.val_intCast (n := currentModulus s p) (-z - 1)
  have hm : ((currentModulus s p : ℕ) : ℤ) = (p.val : ℤ) := by exact_mod_cast h₂
  rw [hm] at hh
  change _ = ((-z - 1 : ℤ) : ZMod (currentModulus s p)).val
  exact_mod_cast hval.trans hh.symm

private theorem lowerZMod_residue_mean (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p)
    (F : ((p : BandLabel s) → ZMod (currentModulus s p)) → ℝ) :
    residueMean (squaredPrimeModulus s)
      (fun r => F (lowerToZMod s hp (allResidueDigits s hp r).2)) =
      residueMean (currentModulus s) F := by
  let _ : DecidableEq (BandLabel s) := fun a b => Classical.propDecidable (a = b)
  calc
    _ = 𝔼 r, F (lowerToZMod s hp r) := (lower_residue_mean s hp (fun r => F (lowerToZMod s hp r))).trans
      (expect_fintype_irrel _ _ _)
    _ = _ := (Fintype.expect_equiv (lowerToZMod s hp) _ _ (fun _ => rfl)).trans
      (expect_residueMean _ F)


open private singleton_exp_mean residueMean_mono residueMean_mul band_inv_sum
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

private theorem residueMean_sum {α β : Type*} [Fintype α] (d : α → ℕ)
    [∀ p, NeZero (d p)] (s : Finset β) (f : β → ((p : α) → ZMod (d p)) → ℝ) :
    residueMean d (fun r => ∑ b ∈ s, f b r) = ∑ b ∈ s, residueMean d (f b) := by
  simp_rw [← expect_residueMean]
  exact expect_finset_sum s f

private theorem residueMean_coordinate_eq {α : Type*} [Fintype α] (d : α → ℕ)
    [∀ p, NeZero (d p)] (p : α) (a : ZMod (d p)) :
    residueMean d (fun r => if r p = a then (1 : ℝ) else 0) = (d p : ℝ)⁻¹ := by
  let _ : DecidableEq α := fun x y => Classical.propDecidable (x = y)
  rw [← expect_residueMean]
  have he := expect_coordinate (fun q => ZMod (d q)) p (fun y => if y = a then (1 : ℝ) else 0)
  refine he.trans ?_
  simp [ZMod.card]

private theorem residue_union_count_tail (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p)
    (V : ℝ) (N : ℕ) (hV : ∑ p : BandLabel s, (1 : ℝ) / currentModulus s p ≤ V)
    (u : ℝ) :
    residueMean (squaredPrimeModulus s) (fun r =>
      if ∃ i ∈ initialSegment N, u < (successCount (currentModulus s)
          (fun p => {(((i : ℤ) - 1 : ℤ) : ZMod (currentModulus s p))}) (lowerToZMod s hp (allResidueDigits s hp r).2) : ℝ)
        then 1 else 0) ≤
      (N : ℝ) * (Real.exp (-u) * Real.exp ((Real.exp 1 - 1) * V)) := by
  let d := currentModulus s
  let D (i : ℕ) (r : ∀ p : BandLabel s, ZMod (d p)) :=
    (successCount d (fun p => {(((i : ℤ) - 1 : ℤ) : ZMod (d p))}) r : ℝ)
  have hpoint (r : ∀ p : BandLabel s, ZMod (d p)) :
      (if ∃ i ∈ initialSegment N, u < D i r then (1 : ℝ) else 0) ≤
        ∑ i ∈ initialSegment N, Real.exp (-u) * Real.exp (D i r) := by
    split_ifs with hh
    · obtain ⟨i, hi, hu⟩ := hh
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => Real.exp (-u) * Real.exp (D j r))
        (fun _ _ => by positivity) hi)
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    · exact Finset.sum_nonneg (fun _ _ => by positivity)
  have he := lowerZMod_residue_mean s hp
    (fun r => if ∃ i ∈ initialSegment N, u < D i r then (1 : ℝ) else 0)
  rw [he]
  refine (residueMean_mono d hpoint).trans ?_
  rw [residueMean_sum]
  calc
    _ ≤ ∑ _i ∈ initialSegment N, Real.exp (-u) * Real.exp ((Real.exp 1 - 1) * V) := by
      apply Finset.sum_le_sum
      intro i _
      rw [residueMean_mul]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hm := singleton_exp_mean d (fun p => (((i : ℤ) - 1 : ℤ) : ZMod (d p))) 1 zero_le_one
      simp only [one_mul] at hm
      exact hm.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV
        (sub_nonneg.mpr (Real.one_le_exp zero_le_one))))
    _ = _ := by simp [initialSegment, Nat.card_Icc, nsmul_eq_mul]


private def diagonalMass (s o : Finset ℕ) (ν : ℕ → ℝ) (N : ℕ)
    (r : (p : BandLabel (s ∪ o)) → ZMod (squaredPrimeModulus (s ∪ o) p)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ p : BandLabel s, (ν p.val) ^ 2 * (p.val : ℝ) ^ 2 *
    ∑ i ∈ initialSegment N,
      if r ⟨p.val, Finset.mem_union_left o p.property⟩ = -((i : ℤ) : ZMod _) then 1 else 0

private theorem diagonalMass_mean (s o : Finset ℕ) (ν : ℕ → ℝ) (N : ℕ)
    (hp : ∀ p ∈ s, 0 < p) :
    residueMean (squaredPrimeModulus (s ∪ o)) (diagonalMass s o ν N) ≤
      ∑ p ∈ s, (ν p) ^ 2 := by
  by_cases hN : N = 0
  · subst N
    simp only [diagonalMass, Nat.cast_zero, inv_zero, zero_mul, residueMean, Finset.sum_const_zero,
      zero_div]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  unfold diagonalMass
  rw [residueMean_mul, residueMean_sum]
  simp_rw [residueMean_mul, residueMean_sum, residueMean_coordinate_eq]
  have hNcard : (initialSegment N).card = N := by simp [initialSegment, Nat.card_Icc]
  have he (p : BandLabel s) : squaredPrimeModulus (s ∪ o)
      ⟨p.val, Finset.mem_union_left o p.property⟩ = p.val ^ 2 :=
    square_eq _ _ (hp _ p.property)
  simp_rw [he, ← Nat.cast_pow, Finset.sum_const, hNcard, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine le_of_eq ?_
  refine (Finset.sum_congr rfl (fun p _ => ?_)).trans
    (Finset.sum_finset_coe (fun p => (ν p) ^ 2) s)
  have hp₀ : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp _ p.property).ne'
  field_simp

private theorem diagonalMass_tail (s o : Finset ℕ) (ν : ℕ → ℝ) (N : ℕ)
    (hp : ∀ p ∈ s, 0 < p) (D₀ η : ℝ) (hD₀ : 0 ≤ D₀) (hη : 0 < η) :
    residueMean (squaredPrimeModulus (s ∪ o)) (fun r =>
      if η < D₀ * diagonalMass s o ν N r then 1 else 0) ≤
      (D₀ / η) * ∑ p ∈ s, (ν p) ^ 2 := by
  have hdiag (r : (p : BandLabel (s ∪ o)) →
      ZMod (squaredPrimeModulus (s ∪ o) p)) : 0 ≤ diagonalMass s o ν N r := by
    unfold diagonalMass
    positivity
  refine (residueMean_mono _ (G := fun r => (D₀ / η) * diagonalMass s o ν N r)
    (fun r => ?_)).trans ?_
  · by_cases h : η < D₀ * diagonalMass s o ν N r
    · rw [ite_eq_left h, div_mul_eq_mul_div, le_div_iff₀ hη, one_mul]
      exact h.le
    · rw [ite_eq_right h]
      exact mul_nonneg (div_nonneg hD₀ hη.le) (hdiag r)
  · rw [residueMean_mul]
    exact mul_le_mul_of_nonneg_left (diagonalMass_mean s o ν N hp) (div_nonneg hD₀ hη.le)


private theorem oldWeight_le_count (o : Finset ℕ) (μ : ℕ → ℝ) (n : ℕ)
    (A : ℝ) (_hA : 0 ≤ A) (hμ : ∀ p ∈ o, 0 ≤ μ p)
    (hcoeff : ∀ p ∈ o, μ p * p ≤ A) :
    QuantSpec.previousWeight (some (o, μ)) n ≤
      (A * ((o.filter fun p => p ∣ n).card : ℝ)) ^ 2 := by
  rw [Quant.previous_weight_formula.2]
  let c (p : ℕ) := if p ∣ n then μ p * (p : ℝ) else 0
  calc
    _ ≤ ∑ p ∈ o, ∑ q ∈ o, c p * c q := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      by_cases h : p * q ∣ n
      · simp [c, h, dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h, Nat.cast_mul]
        ring_nf; exact le_rfl
      · rw [ite_eq_right h, mul_zero]
        have hp' := hμ p hp
        have hq' := hμ q hq
        unfold c
        split_ifs <;> positivity
    _ = (∑ p ∈ o, c p) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, pow_two]
    _ ≤ _ := by
      apply pow_le_pow_left₀
      · exact Finset.sum_nonneg (fun p hp => by
          have hp' := hμ p hp
          unfold c
          split_ifs <;> positivity)
      · rw [← Finset.sum_filter]
        calc
          _ ≤ ∑ _p ∈ o.filter (fun p => p ∣ n), A :=
            Finset.sum_le_sum fun p hp => by
              have h := Finset.mem_filter.mp hp
              simpa [c, h.2] using hcoeff p h.1
          _ = _ := by simp [nsmul_eq_mul, mul_comm]


private theorem successCount_at_location (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p)
    (z : ℤ) (i : ℕ) :
    successCount (currentModulus s)
      (fun p => {(((i : ℤ) - 1 : ℤ) : ZMod (currentModulus s p))})
      (lowerToZMod s hp (allResidueDigits s hp (residueAt _ z)).2) =
    (s.filter fun p => p ∣ (z + (i : ℤ)).natAbs).card := by
  rw [lowerZMod_residue_cast]
  unfold successCount
  have hfilter :
      (Finset.univ.filter fun p : BandLabel s => residueAt (currentModulus s) (-z - 1) p ∈
        ( {(((i : ℤ) - 1 : ℤ) : ZMod (currentModulus s p))} : Finset (ZMod (currentModulus s p)))).map
          ⟨Subtype.val, Subtype.val_injective⟩ =
      (s.filter fun p => p ∣ (z + (i : ℤ)).natAbs) := by
    ext p
    have he (hp' : p ∈ s) : (residueAt (currentModulus s) (-z - 1) ⟨p, hp'⟩ =
        (((i : ℤ) - 1 : ℤ) : ZMod (currentModulus s ⟨p, hp'⟩))) ↔
          p ∣ (z + (i : ℤ)).natAbs := by
      change ((-z - 1 : ℤ) : ZMod (currentModulus s ⟨p, hp'⟩)) =
        (((i : ℤ) - 1 : ℤ) : ZMod (currentModulus s ⟨p, hp'⟩)) ↔ _
      rw [ZMod.intCast_eq_intCast_iff]
      rw [currentModulus, max_eq_right (Nat.succ_le_of_lt (hp p hp'))]
      rw [Int.modEq_iff_dvd]
      have hz : (i : ℤ) - 1 - (-z - 1) = z + (i : ℤ) := by ring
      rw [hz, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, (he q.property).mp hq⟩
    · rintro ⟨hp', hdvd⟩
      exact ⟨⟨p, hp'⟩, (he hp').mpr hdvd, rfl⟩
  rw [← hfilter, Finset.card_map]



end FiniteResidueLaws

section TransferToLocations

open QuantSpec WeightMomSpec MeasureTheory Classical

private theorem location_events_from_residue_events.{w}
    {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (s o : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ)
    (hs : LocalScale l t h P X s ν)
    (ho : (∀ᶠ i in l, o i = ∅) ∨ PreviousPrimeBand l t h R o μ)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ) (ha : 0 < a) (hab : a < b)
    (hI : IntervalRegime l h P X Z a b J V) :
    ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∀ (events : ℕ → Set ((p : BandLabel (s i ∪ o i)) →
          ZMod (squaredPrimeModulus (s i ∪ o i) p))) (δ : ℝ),
        (∀ N, residueMean (squaredPrimeModulus (s i ∪ o i))
          (fun r => if r ∈ events N then 1 else 0) ≤ δ) →
        ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z i) a b ∧
          locationMeasure bad ≤ ENNReal.ofReal (((b - a) / a) * (δ + X i ^ (-1 / 2 : ℝ))) ∧
          ∀ z ∈ locationRange (Z i) a b, z ∉ bad →
            residueAt _ ⌊z⌋ ∉ events (ShortInterval.mk z (V i j z)).integers.card := by
  obtain ⟨B, C, hZ, hwindows⟩ :=
    WeightMom.intervalRegimeLocationInputs l t h P X Z a b J V hs.1 hI
  obtain ⟨_, _, _, _, _, _, _, _, _, hdata⟩ := hI
  have hZpos := hdata.mono (fun _ hi => hi.2.1)
  have hCRT := WeightMom.normalizedLocationCRT l t h P X R Z s o ν μ hs ho
    a b B C ha hab hZ (1 / 2) (by norm_num)
  filter_upwards [hwindows, hZpos, hCRT] with i hw hZi hcrt
  intro j hj hj' events δ hδ
  obtain ⟨K, hK, hWin, hShape⟩ := hw j hj hj'
  obtain ⟨v, hv, hV, hvShape⟩ : ∃ v : ℝ → ℝ, Measurable v ∧
      (∀ z ∈ locationRange (Z i) a b, v z = V i j z) ∧
      ((∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ locationRange (Z i) a b, v z = c) ∨
        (∃ θ : ℝ, 0 ≤ θ ∧ ∀ z ∈ locationRange (Z i) a b, v z = θ * z)) := by
    rcases hShape with ⟨c, hc, h⟩ | ⟨θ, hθ, h⟩
    · exact ⟨fun _ => c, measurable_const, fun z hz => (h z hz).symm,
        Or.inl ⟨c, hc, fun _ _ => rfl⟩⟩
    · exact ⟨fun z => θ * z, measurable_const.mul measurable_id, fun z hz => (h z hz).symm,
        Or.inr ⟨θ, hθ, fun _ _ => rfl⟩⟩
  have hcrt' := hcrt K v (fun z hz => by rw [hV z hz]; exact hWin _ hz) hvShape 1 zero_le_one
    (by simpa only [mul_one] using hK) (fun _ N r => if r ∈ events N then 1 else 0)
    (fun _ _ _ _ r => by split <;> norm_num) (fun _ _ => measurable_const)
  dsimp only at hcrt'
  have hL := (div_le_iff₀ (mul_pos (sub_pos.mpr hab) hZi)).mp hcrt'
  rw [mul_comm (X i ^ (-1 + 1 / 2 : ℝ))] at hL
  rw [show (-1 + 1 / 2 : ℝ) = -1 / 2 by norm_num] at hL
  obtain ⟨hmeas, hsmall⟩ := location_exception_of_crt
    (squaredPrimeModulus (s i ∪ o i)) v hv a b (Z i) δ (X i ^ (-1 / 2 : ℝ))
    ha hab hZi events hδ hL
  let S : Set ℝ := Set.Ioc (a * Z i) (b * Z i) ∩
    {z | residueAt (squaredPrimeModulus (s i ∪ o i)) ⌊z⌋ ∈
      events (ShortInterval.mk z (v z)).integers.card}
  have hEndpoint : locationMeasure {a * Z i} = 0 := by
    rw [locationMeasure, withDensity_apply _ (measurableSet_singleton _)]
    simp
  refine ⟨S ∪ {a * Z i}, hmeas.union (measurableSet_singleton _), ?_, ?_, ?_⟩
  · rintro z (hz | hz)
    · exact ⟨hz.1.1.le, hz.1.2⟩
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right hab.le hZi.le⟩
  · exact (measure_union_le _ _).trans (by rw [hEndpoint, add_zero]; exact hsmall)
  · intro z hz hbad hEvent
    have hza : a * Z i < z :=
      hz.1.lt_of_ne (fun he => hbad (Or.inr (Set.mem_singleton_iff.mpr he.symm)))
    refine hbad (Or.inl ⟨⟨hza, hz.2⟩, ?_⟩)
    change residueAt _ ⌊z⌋ ∈ events (ShortInterval.mk z (v z)).integers.card
    rw [hV z hz]
    exact hEvent

end TransferToLocations


section DiagonalAtLocation

open QuantSpec WeightMomSpec Classical

private theorem divide_integer_card (I : ShortInterval) (d : ℕ) (hd : 0 < d) :
    (I.divide d).integers.card =
      ∑ i ∈ initialSegment I.integers.card, if (d : ℤ) ∣ ⌊I.v⌋ + (i : ℤ) then 1 else 0 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmul (m : ℤ) : m ∈ (I.divide d).integers ↔ (d : ℤ) * m ∈ I.integers := by
    rw [LocalUniformity.mem_integers, LocalUniformity.mem_integers, LocalUniformity.mem_divide I _ _ hdR]
    push_cast
    rw [mul_comm]
  let e : ℤ ↪ ℤ := ⟨fun m => (d : ℤ) * m, fun _ _ h => mul_left_cancel₀
    (Int.natCast_ne_zero.mpr hd.ne') h⟩
  have him : (I.divide d).integers.map e = I.integers.filter (fun n => (d : ℤ) ∣ n) := by
    ext n
    rw [Finset.mem_map, Finset.mem_filter]
    dsimp [e]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨(hmul m).mp hm, dvd_mul_right _ _⟩
    · rintro ⟨hn, m, rfl⟩
      exact ⟨m, (hmul m).mpr hn, rfl⟩
  rw [← Finset.card_map (f := e), him, Finset.card_filter]
  have hw := congrArg (fun S : Finset ℤ => ∑ n ∈ S, if (d : ℤ) ∣ n then (1 : ℕ) else 0)
    (window_map I)
  rw [Finset.sum_map] at hw
  exact hw

private theorem diagonal_envelope_at_location (I : ShortInterval) (s o : Finset ℕ)
    (ν : ℕ → ℝ) (hp : ∀ p ∈ s, 0 < p) (hV : 0 < I.length)
    (hN : 0 < I.integers.card) (D₀ : ℝ) (W : ℤ → ℝ)
    (hW : ∀ p ∈ s, ∀ m, W ((p : ℤ) * m) = W m) (hcap : ∀ n ∈ I.integers, W n ≤ D₀) :
    (∑ p ∈ s, (ν p) ^ 2 *
      ((∑ m ∈ (I.divide ((p : ℝ) ^ 2)).integers, W m) /
        (I.divide ((p : ℝ) ^ 2)).length)) ≤
      ((I.integers.card : ℝ) / I.length) * (D₀ * diagonalMass s o ν I.integers.card
        (residueAt (squaredPrimeModulus (s ∪ o)) ⌊I.v⌋)) := by
  have hN' : (I.integers.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold diagonalMass
  rw [← mul_assoc D₀, ← mul_assoc, show (I.integers.card : ℝ) / I.length *
    (D₀ * (I.integers.card : ℝ)⁻¹) = D₀ / I.length by field_simp, Finset.mul_sum]
  rw [← Finset.sum_finset_coe (fun p : ℕ => (ν p) ^ 2 *
    ((∑ m ∈ (I.divide ((p : ℝ) ^ 2)).integers, W m) /
      (I.divide ((p : ℝ) ^ 2)).length)) s]
  apply Finset.sum_le_sum
  intro q _
  let p := q.val
  have hp' : p ∈ s := q.prop
  have hpos := hp p hp'
  have hd : 0 < p ^ 2 := pow_pos hpos 2
  let e : BandLabel (s ∪ o) := ⟨p, Finset.mem_union_left o hp'⟩
  have hm (m : ℤ) (hm : m ∈ (I.divide ((p : ℝ) ^ 2)).integers) : W m ≤ D₀ := by
    have hmem : ((p : ℤ) * ((p : ℤ) * m)) ∈ I.integers := by
      have hpr : (0 : ℝ) < p := by exact_mod_cast hpos
      rw [LocalUniformity.mem_integers, LocalUniformity.mem_divide I _ _ (pow_pos hpr 2)] at hm
      rw [LocalUniformity.mem_integers]
      push_cast
      convert hm using 1; ring
    simpa only [hW p hp'] using hcap _ hmem
  have hcnt : ((I.divide ((p : ℝ) ^ 2)).integers.card : ℝ) =
      ∑ i ∈ initialSegment I.integers.card,
        if residueAt (squaredPrimeModulus (s ∪ o)) ⌊I.v⌋ e =
          -((i : ℤ) : ZMod (squaredPrimeModulus (s ∪ o) e)) then 1 else 0 := by
    rw [← Nat.cast_pow, divide_integer_card I (p ^ 2) hd, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1
    apply propext
    change ((p ^ 2 : ℕ) : ℤ) ∣ ⌊I.v⌋ + (i : ℤ) ↔
      ((⌊I.v⌋ : ℤ) : ZMod (squaredPrimeModulus (s ∪ o) e)) =
        -((i : ℤ) : ZMod (squaredPrimeModulus (s ∪ o) e))
    rw [← add_eq_zero_iff_eq_neg, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd,
      square_eq _ e hpos]
  have hdiv : 0 < (I.divide ((p : ℝ) ^ 2)).length :=
    div_pos hV (by exact pow_pos (by exact_mod_cast hpos) 2)
  calc
    _ ≤ (ν p) ^ 2 *
        ((∑ _m ∈ (I.divide ((p : ℝ) ^ 2)).integers, D₀) /
          (I.divide ((p : ℝ) ^ 2)).length) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Finset.sum_le_sum hm) hdiv.le)
        (sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcnt]
      simp only [ShortInterval.divide]
      have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      field_simp
      ring

end DiagonalAtLocation


section SampleLocation

open WeightMomSpec QuantSpec Classical

private def clippedOldSample (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (μ : ℕ → ℝ) (useOld : Bool) (D₀ : ℝ) (L : ℕ)
    (r : OldCoordinate s o) : Fin L → ℕ → ℝ :=
  fun _ i => min (previousWeight (if useOld then some (o, μ) else none)
    (oldLocation s o hp r + (i : ℤ)).natAbs) D₀

private theorem clippedOldSample_eq (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (hdis : Disjoint s o) (μ : ℕ → ℝ) (useOld : Bool) (D₀ : ℝ) (L : ℕ)
    (z : ℤ) (n : Fin L) (i : ℕ) (hpos : ∀ p ∈ s, 0 < p) :
    clippedOldSample s o hp μ useOld D₀ L ((splitResidues s o hpos (residueAt _ z)).2) n i =
      min (PairingSpec.previousGridWeight (if useOld then some (o, μ) else none)
        (z + (i : ℤ))) D₀ := by
  cases useOld
  · rfl
  · unfold clippedOldSample PairingSpec.previousGridWeight
    rw [splitResidues_old]
    congr 1
    exact oldLocation_weight s o hp hdis μ z i

private theorem splitResidues_eq_locationResidues (s o : Finset ℕ)
    (hp : ∀ p ∈ s, 0 < p) (I : ShortInterval) :
    (splitResidues s o hp (residueAt _ ⌊I.v⌋)).1.2 =
      locationResidues I (fun p => hp p.val p.property) := by
  funext p
  apply Fin.ext
  have he := splitResidues_cast s o hp ⌊I.v⌋ p
  have hpos : (0 : ℤ) < p.val := by exact_mod_cast hp p.val p.property
  have hmod := Int.toNat_of_nonneg (Int.emod_nonneg (-⌊I.v⌋ - 1) hpos.ne')
  change _ = ((-⌊I.v⌋ - 1) % (p.val : ℤ)).toNat
  exact_mod_cast he.trans hmod.symm

private def samplingEvent (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (μ : ℕ → ℝ) (useOld : Bool) (D₀ : ℝ) (L : ℕ)
    (bad : (Fin L → ℕ → ℝ) → Set (Residues s)) :
    Set ((p : BandLabel (s ∪ o)) → ZMod (squaredPrimeModulus (s ∪ o) p)) :=
  {r | let x := splitResidues s o (fun p h => (hp p (Finset.mem_union_left o h)).pos) r
       x.1.2 ∈ bad (clippedOldSample s o hp μ useOld D₀ L x.2)}

private theorem samplingEvent_probability (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (μ : ℕ → ℝ) (useOld : Bool) (D₀ : ℝ) (L : ℕ) (ε : ℝ)
    (bad : (Fin L → ℕ → ℝ) → Set (Residues s))
    (hbad : ∀ Wc, (SampleUniformSpec.residueMeasure s).real (bad Wc) ≤ ε) :
    residueMean (squaredPrimeModulus (s ∪ o))
      (fun r => if r ∈ samplingEvent s o hp μ useOld D₀ L bad then 1 else 0) ≤ ε :=
  sampling_probability_on_squares s o (fun p h => (hp p (Finset.mem_union_left o h)).pos)
    (fun r => bad (clippedOldSample s o hp μ useOld D₀ L r)) ε
    (fun _ => hbad _)

private theorem samplingEvent_location (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (hdis : Disjoint s o) (μ : ℕ → ℝ) (useOld : Bool) (D₀ : ℝ) (L : ℕ)
    (bad : (Fin L → ℕ → ℝ) → Set (Residues s)) (I : ShortInterval)
    (hgood : residueAt _ ⌊I.v⌋ ∉ samplingEvent s o hp μ useOld D₀ L bad) :
    locationResidues I (fun p => (hp p.val (Finset.mem_union_left o p.property)).pos) ∉
      bad (fun _ i => min (PairingSpec.previousGridWeight (if useOld then some (o, μ) else none)
        (⌊I.v⌋ + (i : ℤ))) D₀) := by
  let hpos (p : ℕ) (h : p ∈ s) := (hp p (Finset.mem_union_left o h)).pos
  let x := splitResidues s o hpos (residueAt _ ⌊I.v⌋)
  change x.1.2 ∉ bad (clippedOldSample s o hp μ useOld D₀ L x.2) at hgood
  have he : clippedOldSample s o hp μ useOld D₀ L x.2 =
      fun (_ : Fin L) (i : ℕ) => min (PairingSpec.previousGridWeight (if useOld then some (o, μ) else none)
        (⌊I.v⌋ + (i : ℤ))) D₀ := by
    funext n i
    exact clippedOldSample_eq s o hp hdis μ useOld D₀ L ⌊I.v⌋ n i hpos
  rw [splitResidues_eq_locationResidues s o hpos I, he] at hgood
  exact hgood

end SampleLocation


section JointException

open WeightMomSpec Classical

private def exceedsWindowCount (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p) (N : ℕ) (u : ℝ) :
    Set ((p : BandLabel s) → ZMod (squaredPrimeModulus s p)) :=
  {r | ∃ i ∈ initialSegment N, u < (successCount (currentModulus s)
    (fun p => {(((i : ℤ) - 1 : ℤ) : ZMod (currentModulus s p))})
    (lowerToZMod s hp (allResidueDigits s hp r).2) : ℝ)}

private theorem good_location_counts (s : Finset ℕ) (hp : ∀ p ∈ s, 0 < p)
    (I : ShortInterval) (u : ℝ)
    (hgood : residueAt _ ⌊I.v⌋ ∉ exceedsWindowCount s hp I.integers.card u) :
    ∀ n ∈ I.integers, ((s.filter fun p => p ∣ n.natAbs).card : ℝ) ≤ u := by
  intro n hn
  obtain ⟨i, hi, hn⟩ := (Quant.residue_coordinate I n).mp hn
  rw [hn, ← successCount_at_location s hp ⌊I.v⌋ i]
  exact le_of_not_gt (fun h => hgood ⟨i, hi, h⟩)

open private residueMean_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

private theorem residueMean_union_le {α : Type*} [Fintype α] (d : α → ℕ)
    [∀ p, NeZero (d p)] (S T : Set ((p : α) → ZMod (d p))) :
    residueMean d (fun r => @ite ℝ (r ∈ S ∪ T) (Classical.propDecidable _) 1 0) ≤
      residueMean d (fun r => @ite ℝ (r ∈ S) (Classical.propDecidable _) 1 0) +
      residueMean d (fun r => @ite ℝ (r ∈ T) (Classical.propDecidable _) 1 0) := by
  have h (r : (p : α) → ZMod (d p)) :
      (@ite ℝ (r ∈ S ∪ T) (Classical.propDecidable _) 1 0) ≤ (@ite ℝ (r ∈ S) (Classical.propDecidable _) 1 0) +
        (@ite ℝ (r ∈ T) (Classical.propDecidable _) 1 0) := by
    by_cases hs : r ∈ S <;> by_cases ht : r ∈ T <;> simp [hs, ht]
  exact (residueMean_mono d h).trans_eq (by
    simp only [residueMean, Finset.sum_add_distrib, add_div])

private def detectionBadResidues (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (ν μ : ℕ → ℝ) (useOld : Bool) (D₀ u η : ℝ) (L N : ℕ)
    (bad : (Fin L → ℕ → ℝ) → Set (Residues s)) :
    Set ((p : BandLabel (s ∪ o)) → ZMod (squaredPrimeModulus (s ∪ o) p)) :=
  if N ≤ L then
    (samplingEvent s o hp μ useOld D₀ L bad ∪
      exceedsWindowCount (s ∪ o) (fun p h => (hp p h).pos) N u) ∪
      {r | η < D₀ * diagonalMass s o ν N r}
  else ∅

private theorem detectionBadResidues_probability (s o : Finset ℕ) (hp : ∀ p ∈ s ∪ o, Nat.Prime p)
    (ν μ : ℕ → ℝ) (useOld : Bool) (D₀ u η : ℝ) (L N : ℕ) (ε U : ℝ)
    (hU : ∑ p : BandLabel (s ∪ o), (1 : ℝ) / currentModulus (s ∪ o) p ≤ U)
    (hD₀ : 0 ≤ D₀) (hη : 0 < η)
    (bad : (Fin L → ℕ → ℝ) → Set (Residues s))
    (hbad : ∀ Wc, (SampleUniformSpec.residueMeasure s).real (bad Wc) ≤ ε) :
    residueMean (squaredPrimeModulus (s ∪ o))
      (fun r => if r ∈ detectionBadResidues s o hp ν μ useOld D₀ u η L N bad then 1 else 0) ≤
      ε + (L : ℝ) * (Real.exp (-u) * Real.exp ((Real.exp 1 - 1) * U)) +
        (D₀ / η) * ∑ p ∈ s, (ν p) ^ 2 := by
  have hε := (MeasureTheory.measureReal_nonneg (μ := SampleUniformSpec.residueMeasure s)
    (s := bad (fun _ _ => 0))).trans (hbad _)
  unfold detectionBadResidues
  by_cases hN : N ≤ L
  · rw [ite_eq_left hN]
    refine (residueMean_union_le (squaredPrimeModulus (s ∪ o)) _ _).trans (add_le_add ?_ ?_)
    · refine (residueMean_union_le (squaredPrimeModulus (s ∪ o)) _ _).trans (add_le_add
        (samplingEvent_probability s o hp μ useOld D₀ L ε bad hbad) ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ L by exact_mod_cast hN)
        (by positivity : 0 ≤ Real.exp (-u) * Real.exp ((Real.exp 1 - 1) * U)))
      have htail := residue_union_count_tail (s ∪ o) (fun p h => (hp p h).pos) U N hU u
      refine le_trans (residueMean_mono _ (fun r => ?_)) htail
      by_cases h : r ∈ exceedsWindowCount (s ∪ o) (fun p h => (hp p h).pos) N u
      · rw [ite_eq_left h]
        exact le_of_eq (Eq.symm (ite_eq_left (show ∃ i ∈ initialSegment N, _ from h)))
      · rw [ite_eq_right h]
        have hn : ¬ (∃ i ∈ initialSegment N, u < (successCount (currentModulus (s ∪ o))
            (fun p => {(((i : ℤ) - 1 : ℤ) : ZMod (currentModulus (s ∪ o) p))})
            (lowerToZMod (s ∪ o) (fun p h => (hp p h).pos)
              (allResidueDigits (s ∪ o) (fun p h => (hp p h).pos) r).2) : ℝ)) := h
        rw [ite_eq_right hn]
    · exact diagonalMass_tail s o ν N (fun p h => (hp p (Finset.mem_union_left o h)).pos)
        D₀ η hD₀ hη
  · simp only [ite_eq_right hN, Set.mem_empty_iff_false, ite_false, residueMean,
      Finset.sum_const_zero, zero_div]
    exact add_nonneg (add_nonneg hε (by positivity)) (mul_nonneg (div_nonneg hD₀ hη.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))


private theorem currentWeight_le_count (s : Finset ℕ) (ν : ℕ → ℝ)
    (n : ℕ) (A : ℝ) (hA : ∀ p ∈ s, ν p * (p : ℝ) ≤ A) :
    QuantSpec.currentWeight s ν n ≤ A * ((s.filter fun p => p ∣ n).card : ℝ) := by
  rw [Quant.current_weight_formula]
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  calc
    _ ≤ ∑ p ∈ s.filter (fun p => p ∣ n), A :=
      Finset.sum_le_sum fun p hp => hA p (Finset.mem_filter.mp hp).1
    _ = _ := by simp [mul_comm, nsmul_eq_mul]

private theorem sampled_count_at_location (I : ShortInterval) (s o : Finset ℕ) (ν : ℕ → ℝ)
    (hp : ∀ p ∈ s ∪ o, 0 < p) (A u : ℝ) (hA₀ : 0 ≤ A)
    (hA : ∀ p ∈ s, ν p * (p : ℝ) ≤ A)
    (hcnt : ∀ n ∈ I.integers, (((s ∪ o).filter fun p => p ∣ n.natAbs).card : ℝ) ≤ u) :
    Count I.integers.card ν (locationResidues I (fun p => hp p.val
      (Finset.mem_union_left o p.property))) (A * u) := by
  intro i hi
  rw [countWeight_location I ν _ (Finset.mem_Icc.mp hi).1]
  have hm := (Quant.residue_coordinate I (⌊I.v⌋ + (i : ℤ))).mpr ⟨i, hi, rfl⟩
  refine (currentWeight_le_count s ν _ A hA).trans (mul_le_mul_of_nonneg_left ?_ hA₀)
  refine (show (((s.filter fun p => p ∣ (⌊I.v⌋ + (i : ℤ)).natAbs).card : ℝ)) ≤
    (((s ∪ o).filter fun p => p ∣ (⌊I.v⌋ + (i : ℤ)).natAbs).card : ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_union_left))).trans
    (hcnt _ hm)

private theorem previousWeight_cap_at_location (I : ShortInterval) (s o : Finset ℕ) (μ : ℕ → ℝ)
    (useOld : Bool) (A u : ℝ) (hA₀ : 0 ≤ A) (hμ : ∀ p ∈ o, 0 ≤ μ p)
    (hA : ∀ p ∈ o, μ p * (p : ℝ) ≤ A)
    (hcnt : ∀ n ∈ I.integers, (((s ∪ o).filter fun p => p ∣ n.natAbs).card : ℝ) ≤ u) :
    ∀ n ∈ I.integers, PairingSpec.previousGridWeight (if useOld then some (o, μ) else none) n ≤
      max 1 ((A * u) ^ 2) := by
  intro n hn
  cases useOld
  · exact le_max_left _ _
  · refine (oldWeight_le_count o μ n.natAbs A hA₀ hμ hA).trans ?_
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hA₀) _).trans (le_max_right _ _)
    refine (show ((o.filter fun p => p ∣ n.natAbs).card : ℝ) ≤
      (((s ∪ o).filter fun p => p ∣ n.natAbs).card : ℝ) by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_union_right))).trans
      (hcnt _ hn)

end JointException


section SizeBounds

open QuantSpec


open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private theorem h_tendsto {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) : Tendsto h l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [log_h_ge_rpow hs 1, hs.1.eventually_ge_atTop b, hs.2.1] with x hlog hb hp
  rw [Real.rpow_one] at hlog
  exact hb.trans (hlog.trans (Real.log_le_self (zero_lt_one.trans hp.1).le))

private theorem P_tendsto {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) : Tendsto P l atTop := by
  have hh := (Quant.comparison_length l t h P hs).eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [(h_tendsto hs).eventually_ge_atTop b, hh, hs.2.1] with i hb hh hp
  exact hb.trans (by rwa [div_le_iff₀ (zero_lt_one.trans hp.2), one_mul] at hh)

private theorem window_card_bounds (I : ShortInterval) (hI : 0 ≤ I.length) :
    I.length - 1 ≤ (I.integers.card : ℝ) ∧ (I.integers.card : ℝ) ≤ I.length + 1 := by
  change I.length - 1 ≤ ((Finset.Ioc ⌊I.v⌋ ⌊I.v + I.length⌋).card : ℝ) ∧
    ((Finset.Ioc ⌊I.v⌋ ⌊I.v + I.length⌋).card : ℝ) ≤ I.length + 1
  rw [Int.card_Ioc]
  have hn : 0 ≤ ⌊I.v + I.length⌋ - ⌊I.v⌋ :=
    sub_nonneg.mpr (Int.floor_mono (by linarith))
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_sub]
  constructor <;> linarith [Int.floor_le I.v, Int.lt_floor_add_one I.v,
    Int.floor_le (I.v + I.length), Int.lt_floor_add_one (I.v + I.length)]

private theorem size_bounds {ι : Type*} (l : Filter ι) (t h P : ι → ℝ) (hs : GrowthRegime l t h P)
    (c d : ℝ) (hc : 0 < c) (hcd : c ≤ d) (J : ℕ) :
    ∀ᶠ i in l, ∃ L : ℕ, (L : ℝ) ≤ P i ^ (J + 3) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
      ∀ I : ShortInterval, c * (h i * P i ^ j) ≤ I.length → I.length ≤ d * (h i * P i ^ j) →
        0 < I.integers.card ∧ I.integers.card ≤ L ∧
        c / 2 * (h i * P i ^ j) ≤ (I.integers.card : ℝ) ∧
        (I.integers.card : ℝ) ≤ (d + 1) * (h i * P i ^ j) ∧
        2 ≤ I.length ∧ 1 / 2 ≤ (I.integers.card : ℝ) / I.length ∧
        (I.integers.card : ℝ) / I.length ≤ 2 ∧
        2 * P i ≤ (I.integers.card : ℝ) := by
  have hh := (h_tendsto hs).eventually_ge_atTop (4 / c)
  have hP := (P_tendsto hs).eventually_ge_atTop (d + 2)
  have hhp := (Quant.comparison_length l t h P hs).eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hh, hP, hhp, hs.2.1] with i hh hP hhp hp
  have hPd : 0 < d := hc.trans_le hcd
  have hPi : 0 < P i := zero_lt_one.trans hp.2
  have hhi : 0 < h i := zero_lt_one.trans hp.1
  have hsmall : h i ≤ P i := by rwa [div_le_iff₀ hPi, one_mul] at hhp
  let L := ⌈d * (h i * P i ^ J) + 1⌉₊
  have hL : (L : ℝ) ≤ d * (h i * P i ^ J) + 2 := by
    dsimp [L]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ d * (h i * P i ^ J) + 1 by positivity)]
  refine ⟨L, ?_, ?_⟩
  · calc
      _ ≤ (d + 2) * (P i * P i ^ J) := hL.trans (by
        have h₁ : (1 : ℝ) ≤ P i * P i ^ J :=
          one_le_mul_of_one_le_of_one_le hp.2.le (one_le_pow₀ hp.2.le)
        nlinarith only [mul_le_mul_of_nonneg_left hsmall (pow_nonneg hPi.le J),
          mul_nonneg hPd.le (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hsmall (pow_nonneg hPi.le J))),
          h₁])
      _ ≤ P i ^ (J + 3) := by
        rw [pow_add]
        have h₁ : d + 2 ≤ P i ^ 2 := hP.trans (by nlinarith only [hp.2])
        have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ P i * P i ^ J by positivity)
        calc
          _ ≤ P i ^ 2 * (P i * P i ^ J) := h₂
          _ = _ := by ring
  · intro j hj hjJ I hlow hupp
    have hpow : P i ≤ P i ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ hp.2.le hj
    have hhp₁ : 1 ≤ h i * P i ^ j :=
      one_le_mul_of_one_le_of_one_le hp.1.le (one_le_pow₀ hp.2.le)
    have hch : 4 ≤ c * h i := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp hh
    have hlow' : 4 * P i ≤ I.length :=
      (mul_le_mul hch hpow hPi.le (by positivity : 0 ≤ c * h i)).trans (by
        simpa only [mul_assoc] using hlow)
    have hV : 2 ≤ I.length := by linarith [hp.2]
    obtain ⟨hrl, hru⟩ := window_card_bounds I (by linarith)
    have hN₂ : 2 * P i ≤ (I.integers.card : ℝ) := by linarith [hp.2]
    have hN : 0 < I.integers.card := by exact_mod_cast (show (0 : ℝ) < I.integers.card by linarith)
    have hVpos : 0 < I.length := by linarith
    refine ⟨hN, ?_, ?_, ?_, hV, (le_div_iff₀ hVpos).mpr (by linarith),
      (div_le_iff₀ hVpos).mpr (by linarith), hN₂⟩
    · have hu : (I.integers.card : ℝ) ≤ d * (h i * P i ^ J) + 1 :=
        hru.trans (add_le_add (hupp.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp.2.le hjJ) hhi.le)
            hPd.le)) (le_refl _))
      exact_mod_cast hu.trans (Nat.le_ceil _)
    · have hhP : 2 ≤ c * (h i * P i ^ j) := by
        have ht := mul_le_mul_of_nonneg_right hch (pow_nonneg hPi.le j)
        have ht' : 1 ≤ P i ^ j := one_le_pow₀ hp.2.le
        nlinarith only [ht, ht']
      linarith only [hrl, hlow, hhP]
    · linarith only [hru, hupp, hhp₁]

end SizeBounds

section QuantitativeBounds

open QuantSpec WeightMomSpec Classical

open private qBound_const qBound_mul qBound_add qBound_pow qBound_of_le qBound_le_prime
  inverse_X_le_inverse_P band_inv_sum from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

private theorem exp_power_bound {ι : Type*} (l : Filter ι) (t : ι → ℝ) {C : ℝ}
    (hC : 0 < C) : QBound l t (fun x => Real.exp (t x ^ C)) :=
  ⟨C, hC, Filter.Eventually.of_forall fun _ => le_of_eq (abs_of_pos (Real.exp_pos _))⟩

/-- A fixed exponential in a power of the temperature is absorbed by the prime scale. -/
private theorem prime_error {ι : Type*} {l : Filter ι} {t h P f : ι → ℝ}
    (hs : GrowthRegime l t h P) (hf : QBound l t f) {E : ℝ} (hE : 0 < E) :
    ∀ᶠ x in l, f x / P x ≤ Real.exp (-(t x ^ E)) := by
  have hq := qBound_mul hs.1 hf (exp_power_bound l t hE)
  filter_upwards [qBound_le_prime hs hq, hs.2.1] with x hx hp
  have he := Real.exp_pos (t x ^ E)
  have h := (le_abs_self (f x * Real.exp (t x ^ E))).trans hx
  -- Cancel the positive exponential without taking logarithms.
  rw [Real.exp_neg, div_le_iff₀ (zero_lt_one.trans hp.2), ← div_eq_inv_mul]
  exact (le_div_iff₀ he).mpr h

private theorem band_coefficient (s : Finset ℕ) (ν : ℕ → ℝ) (P B : ℝ)
    (hlaw : PrimeBandLaw P s ν) (hB : P / (s.card : ℝ) ≤ B) :
    ∀ p ∈ s, ν p * (p : ℝ) ≤ 4 * B := by
  intro p hp
  calc
    _ ≤ (2 / (s.card : ℝ)) * (2 * P) := mul_le_mul (hlaw.2 p hp).2.2.2.2
      (hlaw.2 p hp).2.2.1 (Nat.cast_nonneg _) (by positivity)
    _ = 4 * (P / (s.card : ℝ)) := by ring
    _ ≤ _ := by linarith

private theorem squared_masses (s : Finset ℕ) (ν : ℕ → ℝ) (P : ℝ)
    (hlaw : PrimeBandLaw P s ν) : (∑ p ∈ s, (ν p) ^ 2) ≤ 2 / (s.card : ℝ) := by
  calc
    _ ≤ ∑ p ∈ s, (2 / (s.card : ℝ)) * ν p := by
      apply Finset.sum_le_sum
      intro p hp
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hlaw.2 p hp).2.2.2.2 (hlaw.1.1 p hp)
    _ = _ := by rw [← Finset.mul_sum, hlaw.1.2, mul_one]

private theorem union_reciprocal_sum (s o : Finset ℕ) (P R : ℝ)
    (hs : PrimeBandLaw P s ν) (ho : ∀ p ∈ o, p.Prime ∧ R ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * R)
    (hdis : Disjoint s o) :
    (∑ p : BandLabel (s ∪ o), (1 : ℝ) / currentModulus (s ∪ o) p) ≤ 6 := by
  have hp : ∀ p ∈ s ∪ o, Nat.Prime p := by
    intro p hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact (hs.2 p hm).1
    · exact (ho p hm).1
  have hm (p : BandLabel (s ∪ o)) : currentModulus (s ∪ o) p = p.val :=
    max_eq_right (hp p.val p.property).pos
  calc
    _ = ∑ p ∈ s ∪ o, (1 : ℝ) / p := by
      simp only [hm]
      exact Finset.sum_finset_coe (fun p : ℕ => (1 : ℝ) / p) (s ∪ o)
    _ ≤ 6 := by
      rw [Finset.sum_union hdis]
      have h₁ := band_inv_sum s P fun p hm =>
        ⟨(hs.2 p hm).1, (hs.2 p hm).2.1, (hs.2 p hm).2.2.1⟩
      have h₂ := band_inv_sum o R ho
      linarith only [h₁, h₂]

private def countCutoff (J : ℕ) (P t : ℝ) : ℝ := (J + 3 : ℕ) * Real.log P + Real.exp t

private theorem countCutoff_qBound {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) (J : ℕ) :
    QBound l t (fun x => countCutoff J (P x) (t x)) := by
  have hlog := Quant.log_powers_qBound l t h P hs 1
  simp only [Real.rpow_one] at hlog
  have hexp := exp_power_bound l t zero_lt_one
  simp only [Real.rpow_one] at hexp
  exact qBound_add hs.1 (qBound_mul hs.1 (qBound_const hs.1 _) hlog) hexp

private theorem count_error {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : GrowthRegime l t h P) (J : ℕ) (E : ℝ) :
    ∀ᶠ x in l, ∀ L : ℕ, (L : ℝ) ≤ P x ^ (J + 3) →
      (L : ℝ) * (Real.exp (-countCutoff J (P x) (t x)) *
          Real.exp ((Real.exp 1 - 1) * 6)) ≤ Real.exp (-(t x ^ E)) := by
  let C : ℝ := (Real.exp 1 - 1) * 6
  have h₂ := ((tendsto_exp_div_rpow_atTop E).comp hs.1).eventually_ge_atTop 2
  have hC := (Real.tendsto_exp_atTop.comp hs.1).eventually_ge_atTop (2 * C)
  filter_upwards [h₂, hC, hs.2.1, hs.1.eventually_ge_atTop 1] with x h₂ hC hp ht
  intro L hL
  change 2 * C ≤ Real.exp (t x) at hC
  have hP := zero_lt_one.trans hp.2
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) E)).mp h₂
  calc
    _ ≤ P x ^ (J + 3) * (Real.exp (-countCutoff J (P x) (t x)) * Real.exp C) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = Real.exp (C - Real.exp (t x)) := by
      have hpw : P x ^ (J + 3) = Real.exp (((J + 3 : ℕ) : ℝ) * Real.log (P x)) := by
        rw [Real.exp_nat_mul, Real.exp_log hP]
      rw [hpw, countCutoff]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end QuantitativeBounds
section GoodLocations

open QuantSpec WeightMomSpec Classical

open private qBound_const qBound_mul qBound_add qBound_pow qBound_of_le
  inverse_X_le_inverse_P from MathGenome.Internal.LocalUniformity.LocalUniformity2026.WeightMom

set_option maxHeartbeats 2400000 in
theorem good_locations.{w} : CrossDetectionResidueLocationsSpec.good_locationsStatement.{w} := by
  intro ι l t h P X R Z s old ν μ useOld hs hprev a b J V hI da db Ca Cb A hCa hCb hA
  obtain ⟨ha, hab, hJ, c, d, B, hc, hcd, hB, hdata⟩ := hI
  have hI : IntervalRegime l h P X Z a b J V :=
    ⟨ha, hab, hJ, c, d, B, hc, hcd, hB, hdata⟩
  obtain ⟨C₀, hC₀, hscale⟩ := hs.2
  have hcur := hscale.mono fun _ hx => hx.2.2.1
  let o : ι → Finset ℕ := fun x => if useOld then old x else ∅
  have ho : (∀ᶠ x in l, o x = ∅) ∨ PreviousPrimeBand l t h R o μ := by
    cases useOld
    · exact Or.inl (Eventually.of_forall fun _ => rfl)
    · exact Or.inr (hprev rfl)
  have holdLaw : ∀ x, oldLaw useOld old μ x = (if useOld then some (o x, μ x) else none) := by
    cases useOld <;> intro x <;> rfl
  obtain ⟨C₁, hC₁, hold⟩ : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ x in l,
      Disjoint (s x) (o x) ∧
      (∀ p ∈ o x, p.Prime ∧ R x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * R x) ∧
      (∀ p ∈ o x, 0 ≤ μ x p) ∧
      (∀ p ∈ o x, μ x p * (p : ℝ) ≤ 4 * Real.exp (t x ^ C₁)) := by
    rcases ho with hempty | hband
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [hempty] with x hx
      simp [hx]
    · obtain ⟨C₁, hC₁, hq⟩ := hband.2.2
      refine ⟨C₁, hC₁, ?_⟩
      filter_upwards [Quant.previous_band_disjoint l t h P R s o ν μ hs.1 hband hcur,
        hband.1, hq] with x hdis hx hq
      have hlaw := hx.2.2
      exact ⟨hdis,
        fun p hp => ⟨(hlaw.2 p hp).1, (hlaw.2 p hp).2.1, (hlaw.2 p hp).2.2.1⟩,
        hlaw.1.1, band_coefficient _ _ _ _ hlaw ((le_abs_self _).trans hq)⟩
  let q₀ x := Real.exp (t x ^ C₀)
  let q₁ x := Real.exp (t x ^ C₁)
  let u x := countCutoff J (P x) (t x)
  let D₀ x := max 1 ((4 * q₁ x * u x) ^ 2)
  let D₁ x := max 1 (4 * q₀ x * u x)
  have ht := hs.1.1
  have hq₀ : QBound l t q₀ := exp_power_bound l t hC₀
  have hq₁ : QBound l t q₁ := exp_power_bound l t hC₁
  have hu : QBound l t u := countCutoff_qBound hs.1 J
  have haux : ∀ q : ι → ℝ, QBound l t q → QBound l t (fun x => 4 * q x * u x) :=
    fun q hq => qBound_mul ht (qBound_mul ht (qBound_const ht 4) hq) hu
  have hmax {f : ι → ℝ} (hf : QBound l t f) : QBound l t (fun x => max 1 (f x)) := by
    apply qBound_of_le (qBound_add ht (qBound_const ht 1) ?_)
    · exact Eventually.of_forall fun x => by
        rw [abs_of_nonneg (zero_le_one.trans (le_max_left _ _)),
          abs_of_nonneg (by positivity : 0 ≤ 1 + |f x|)]
        exact max_le (by linarith [abs_nonneg (f x)]) (by linarith [le_abs_self (f x)])
    · obtain ⟨C, hC, hb⟩ := hf
      exact ⟨C, hC, hb.mono fun _ hx => by simpa only [abs_abs] using hx⟩
  have hD₀ : QBound l t D₀ := hmax (qBound_pow ht (haux q₁ hq₁) 2)
  have hD₁ : QBound l t D₁ := hmax (haux q₀ hq₀)
  have hD₀exists := hD₀
  obtain ⟨F₀, hF₀, hb₀⟩ := hD₀exists
  obtain ⟨F₁, hF₁, hb₁⟩ := hD₁
  let F := max F₀ F₁
  have hF : 0 < F := hF₀.trans_le (le_max_left _ _)
  have hcut : ∀ᶠ x in l, CutoffBounds (D₀ x) (D₁ x) (Real.exp (t x ^ F)) := by
    filter_upwards [hb₀, hb₁, ht.eventually_ge_atTop 1] with x h₀ h₁ hx
    exact ⟨le_max_left _ _, (le_abs_self _).trans (h₀.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)))),
      le_max_left _ _, (le_abs_self _).trans (h₁.trans (Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _))))⟩
  refine ⟨c / 2, d + 1, F, by positivity, by linarith, hF, D₀, D₁, ?_⟩
  intro E hE
  let ε x := Real.exp (-(t x ^ E))
  let σ x := Real.exp (-(t x ^ (A + 1)))
  let η x := Real.exp (-(t x ^ A)) / 8
  have hη : ∀ x, 0 < η x := fun x => by dsimp [η]; positivity
  have hmass : ∀ᶠ x in l,
      P x / ((s x).card : ℝ) ≤ q₀ x ∧
      1 / ((s x).card : ℝ) ≤ q₀ x / P x := by
    filter_upwards [hscale, hs.1.2.1] with x hx hp
    have hP := zero_lt_one.trans hp.2
    have hM : (0 : ℝ) < (s x).card :=
      (mul_pos hP (Real.exp_pos _)).trans_le hx.2.2.2
    have h := hx.2.2.2
    rw [Real.exp_neg, ← div_eq_mul_inv] at h
    have hm := (div_le_iff₀ (Real.exp_pos (t x ^ C₀))).mp h
    exact ⟨(div_le_iff₀ hM).mpr (by simpa [q₀, mul_comm] using hm),
      (div_le_div_iff₀ hM hP).mpr (by simpa [mul_comm] using hm)⟩
  have hq16 := qBound_mul ht (qBound_const ht 16) hD₀
  have hrest : ∀ᶠ x in l, 4 * D₀ x / ((s x).card : ℝ) ≤ σ x / 4 := by
    filter_upwards [hmass, prime_error hs.1 (qBound_mul ht hq16 hq₀) (by linarith : 0 < A + 1)]
      with x hm hx
    have hm := mul_le_mul_of_nonneg_left hm.2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (show 0 ≤ D₀ x from zero_le_one.trans (le_max_left _ _)))
    have he : 16 * D₀ x / ((s x).card : ℝ) ≤ σ x := calc
      _ = (16 * D₀ x) * (1 / ((s x).card : ℝ)) := by ring
      _ ≤ (16 * D₀ x) * (q₀ x / P x) := hm
      _ = (16 * D₀ x * q₀ x) / P x := by ring
      _ ≤ σ x := hx
    calc
      _ = (16 * D₀ x / ((s x).card : ℝ)) / 4 := by ring
      _ ≤ σ x / 4 := div_le_div_of_nonneg_right he (by norm_num)
  have hdiag : ∀ᶠ x in l, (D₀ x / η x) * ∑ p ∈ s x, (ν x p) ^ 2 ≤ ε x := by
    have hq := qBound_mul ht (qBound_mul ht hq16 hq₀) (exp_power_bound l t hA)
    filter_upwards [hcur, hmass, prime_error hs.1 hq hE] with x hx hm herr
    calc
      _ ≤ (D₀ x / η x) * (2 / ((s x).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (squared_masses _ _ _ hx) (by positivity)
      _ = (16 * D₀ x * Real.exp (t x ^ A)) * (1 / ((s x).card : ℝ)) := by
        dsimp [η]
        rw [Real.exp_neg, div_div_eq_mul_div, div_inv_eq_mul]
        ring
      _ ≤ (16 * D₀ x * Real.exp (t x ^ A)) * (q₀ x / P x) :=
        mul_le_mul_of_nonneg_left hm.2 (by positivity)
      _ = (16 * D₀ x * q₀ x * Real.exp (t x ^ A)) / P x := by ring
      _ ≤ _ := herr
  have hxerr : ∀ᶠ x in l, X x ^ (-1 / 2 : ℝ) ≤ ε x := by
    filter_upwards [inverse_X_le_inverse_P hs,
      prime_error hs.1 (qBound_const ht 1) hE] with x hx he
    exact hx.trans (by simpa only [Real.rpow_neg_one, one_div] using he)
  have hpall : ∀ᶠ x in l, ∀ p ∈ s x, 0 < p := hcur.mono fun _ hx p hp => (hx.2 p hp).1.pos
  by_cases heq : a = b
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hcut, hpall, hrest] with x hh hp hr
    refine ⟨hh, hp, hr, {a * Z x}, measurableSet_singleton _, ?_, ?_, ?_⟩
    · simp [locationRange, ← heq]
    · rw [locationMeasure, withDensity_apply _ (measurableSet_singleton _)]
      simp
    · intro j hj hj' z hz hn
      exact (hn (by simpa [locationRange, ← heq] using hz)).elim
  have hab' := lt_of_le_of_ne hab heq
  let K : ℝ := J * (((b - a) / a) * 4)
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (mul_pos (div_pos (sub_pos.mpr hab') ha) (by norm_num))
  refine ⟨K, hK, ?_⟩
  have htransfer := location_events_from_residue_events l t h P X R Z s o ν μ hs ho
    a b J V ha hab' hI
  have hsample := controlled_sampling Sample.sampling Sample.controlled_nets l t h P X s ν
    da db 1 1 (J + 3) (A + 1) Ca Cb (c / 2) F hs
    (by linarith) hCa hCb (by positivity) hF E hE
  filter_upwards [hcut, hrest, hcur, hold, hmass, hdiag, hxerr, hs.1.2.1, hdata, htransfer,
    hsample, size_bounds l t h P hs.1 c d hc hcd J, count_error hs.1 J E] with
    x hcut hrest hcur hold hmass hdiag hxerr hpos hdata htransfer hsample hsize hcount
  obtain ⟨L, hL, hsize⟩ := hsize
  obtain ⟨hdis, hop, hμ, hcoef⟩ := hold
  have hp : ∀ p ∈ s x ∪ o x, Nat.Prime p := by
    intro p hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact (hcur.2 p hm).1
    · exact (hop p hm).1
  have hp' : ∀ p ∈ s x ∪ o x, 0 < p := fun p hm => (hp p hm).pos
  let S := {B : IntegerSequence | ControlledSpec.IsTestAt.{0,0} da (t x) Ca B}
  let T := {B : IntegerSequence | ControlledSpec.IsTestAt.{0,0} db (t x) Cb B}
  obtain ⟨badS, hbadS⟩ := hsample L (D₀ x) (D₁ x) S T hL hcut
    (fun _ h => Or.inl h) (fun _ h => Or.inl h)
  let events N := detectionBadResidues (s x) (o x) hp (ν x) (μ x) useOld (D₀ x) (u x) (η x) L N badS
  have hevents : ∀ N, residueMean (squaredPrimeModulus (s x ∪ o x))
      (fun r => if r ∈ events N then 1 else 0) ≤ 3 * ε x := by
    intro N
    have h := detectionBadResidues_probability (s x) (o x) hp (ν x) (μ x) useOld (D₀ x)
      (u x) (η x) L N (ε x) 6 (union_reciprocal_sum _ _ _ _ hcur hop hdis)
      (zero_le_one.trans hcut.1) (hη x) badS (fun Wc => (hbadS Wc).1)
    exact h.trans (by linarith only [hcount L hL, hdiag])
  have hlevels (j : Fin J) := htransfer (j.val + 1) (by omega) (by omega) events (3 * ε x) hevents
  choose bad hmeas hsub hsmall hgood using hlevels
  refine ⟨hcut, fun p hm => (hcur.2 p hm).1.pos, hrest, ⋃ j, bad j,
    MeasurableSet.iUnion hmeas, ?_, ?_, ?_⟩
  · exact Set.iUnion_subset hsub
  · refine (measure_iUnion_le bad).trans ?_
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _j : Fin J, ENNReal.ofReal (((b - a) / a) * (4 * ε x)) := by
        apply Finset.sum_le_sum
        intro j _
        exact (hsmall j).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith only [hxerr]) (div_nonneg (sub_nonneg.mpr hab) ha.le)))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul]
        congr 1
        simp only [K, nsmul_eq_mul]
        ring
  intro j hj hjJ z hz hgoodZ hlabel
  dsimp only
  let j' : Fin J := ⟨j - 1, by omega⟩
  have hj' : j'.val + 1 = j := by dsimp [j']; omega
  let I : ShortInterval := ⟨z, V x j z⟩
  let N := I.integers.card
  obtain ⟨hlo, hhi⟩ := (hdata.2.2.2.2 j hj hjJ).1 z hz
  obtain ⟨hN, hNL, hlow, hhigh, hV, hratioLo, hratioHi, hlabels⟩ := hsize j hj hjJ I hlo hhi
  have hevent := hgood j' z hz (fun h => hgoodZ (Set.mem_iUnion.mpr ⟨j', h⟩))
  rw [hj'] at hevent
  change residueAt _ ⌊I.v⌋ ∉ events N at hevent
  change residueAt _ ⌊I.v⌋ ∉ (if N ≤ L then _ else ∅) at hevent
  rw [ite_eq_left hNL] at hevent
  have hnCount : ∀ n ∈ I.integers, (((s x ∪ o x).filter fun p => p ∣ n.natAbs).card : ℝ) ≤ u x :=
    good_location_counts (s x ∪ o x) hp' I (u x) (fun h => hevent (Or.inl (Or.inr h)))
  have hnDiag : D₀ x * diagonalMass (s x) (o x) (ν x) N (residueAt _ ⌊I.v⌋) ≤ η x :=
    le_of_not_gt (fun h => hevent (Or.inr h))
  have hnSample := samplingEvent_location (s x) (o x) hp hdis (μ x) useOld (D₀ x) L badS I
    (fun h => hevent (Or.inl (Or.inl h)))
  let W := PairingSpec.previousGridWeight (oldLaw useOld old μ x)
  let Wc := fun i => min (W (windowEmbedding I i)) (D₀ x)
  have hcap : ∀ n ∈ I.integers, W n ≤ D₀ x := by
    simpa only [W, holdLaw, D₀, q₁] using previousWeight_cap_at_location I (s x) (o x)
      (μ x) useOld (4 * q₁ x) (u x) (by positivity) hμ hcoef hnCount
  have hnonneg : ∀ n : ℤ, 0 ≤ W n := by
    intro n
    dsimp [W, PairingSpec.previousGridWeight]
    rw [holdLaw]
    cases useOld
    · exact zero_le_one
    · rw [ite_eq_left rfl, Quant.previous_weight_formula.2]
      apply Finset.sum_nonneg
      intro p hp
      apply Finset.sum_nonneg
      intro q hq
      have hp' := hμ p hp
      have hq' := hμ q hq
      split_ifs <;> positivity
  have hcountN : Count N (ν x) (locationResidues I hlabel) (D₁ x) := by
    have h := sampled_count_at_location I (s x) (o x) (ν x) hp' (4 * q₀ x) (u x)
      (by positivity) (band_coefficient _ _ _ _ hcur hmass.1) hnCount
    intro i hi
    exact (h i hi).trans (le_max_right _ _)
  have hdil : ∀ p ∈ s x, ∀ m : ℤ, W ((p : ℤ) * m) = W m := by
    apply Pairing.previous_grid_weight_dilation (P x) (s x) (ν x) _ hcur
    intro band law he
    rw [holdLaw] at he
    cases useOld
    · simp at he
    · change some (o x, μ x) = some (band, law) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨hdis, fun p hp => (hop p hp).1⟩
  have hclipped : ClippedWeight N (D₀ x) Wc :=
    fun i _ => ⟨le_min (hnonneg _) (zero_le_one.trans hcut.1), min_le_right _ _⟩
  refine ⟨hN, hlow, hhigh, hratioLo, hratioHi, ?_, fun n hn => ⟨hnonneg n, hcap n hn⟩,
    hcountN, ?_, ?_⟩
  · intro p hp
    exact_mod_cast ((hcur.2 p hp).2.2.1.trans hlabels)
  · calc
      _ ≤ ((N : ℝ) / I.length) * (D₀ x * diagonalMass (s x) (o x) (ν x) N (residueAt _ ⌊I.v⌋)) :=
        diagonal_envelope_at_location I (s x) (o x) (ν x)
          (fun p hp => hp' p (Finset.mem_union_left _ hp)) (by linarith) hN (D₀ x) W hdil hcap
      _ ≤ ((N : ℝ) / I.length) * η x :=
        mul_le_mul_of_nonneg_left hnDiag ((show (0 : ℝ) ≤ 1 / 2 by norm_num).trans hratioLo)
      _ ≤ 2 * η x := mul_le_mul_of_nonneg_right hratioHi (hη x).le
      _ = Real.exp (-(t x ^ A)) / 4 := by dsimp [η]; ring
  · intro rows cols hrows hcols hpair
    let n : Fin L := ⟨N - 1, by omega⟩
    have hn : n.val + 1 = N := by dsimp [n]; omega
    have hpow : P x ≤ P x ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ hpos.2.le hj
    have hshort : c / 2 * (h x * P x) ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by linarith)) (by positivity)).trans hlow
    have hs0 := (hbadS (fun _ => Wc)).2 n (locationResidues I hlabel) (by
      simpa only [Wc, W, holdLaw, windowEmbedding_apply] using hnSample)
    dsimp only at hs0
    rw [hn] at hs0
    exact hs0 hshort hclipped hcountN rows hrows cols hcols hpair

end GoodLocations

end

end LocalUniformity.CrossDetectionResidueLocations
