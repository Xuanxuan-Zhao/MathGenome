import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMessage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBackground
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilies
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRows
import Mathlib.Data.ZMod.QuotientRing

namespace OrdinaryV89.CodingMessage

open Filter MeasureTheory ProbabilityTheory CodingBackgroundSpec CodingInvariantSpec
open CodingModelSpec CodingObservableSpec CodingTableSpec CodingTestsSpec
open scoped BigOperators

noncomputable section

abbrev testPrimesAt := @CodingMessageSpec.testPrimesAt
abbrev testPhases := @CodingMessageSpec.testPhases
abbrev alphabet := @CodingMessageSpec.alphabet

variable {Ω : Type*} [MeasurableSpace Ω] {κ : ℝ} {N : ℕ}

private def representative (n : ℕ) [NeZero n] (r : ZMod n) : Fin n :=
  ⟨r.val, ZMod.val_lt r⟩

private theorem uniform_representative (n : ℕ) [NeZero n] :
    (uniformOn (Set.univ : Set (ZMod n))).map (representative n) =
      uniformOn (Set.univ : Set (Fin n)) := by
  apply Measure.ext_of_singleton
  intro i
  have hpre : representative n ⁻¹' {i} = {(i.val : ZMod n)} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, representative]
    rw [← (ZMod.val_injective n).eq_iff, ZMod.val_natCast_of_lt i.isLt]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre,
    uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton,
    ZMod.card, Fintype.card_fin]

private theorem phase_reduction (P : PrefixData Ω) {m n : ℕ} [NeZero m] [NeZero n]
    (h : m ∣ n) (y : Ω) :
    ZMod.castHom h (ZMod m) (stepPhase P n y) = stepPhase P m y := by
  simp only [stepPhase, map_neg, ProfiniteInt.residue_compatible m n h]

private def internalModulus (a : Table κ N) : ℕ :=
  ∏ p : ↥(internalPrimes a), p.val.val

private instance (a : Table κ N) : NeZero (internalModulus a) :=
  ⟨(Finset.prod_pos fun p _ => p.val.property.pos).ne'⟩

private theorem internal_dvd (a : Table κ N) (p : ↥(internalPrimes a)) :
    p.val.val ∣ internalModulus a :=
  Finset.dvd_prod_of_mem (fun q : ↥(internalPrimes a) => q.val.val) (Finset.mem_univ p)

private theorem background_le_modulus (P : PrefixData Ω) (a : Table κ N) :
    initialInformation P a ≤ P.lowPrimeInformation N ⊔
      MeasurableSpace.comap (stepPhase P (internalModulus a)) inferInstance := by
  refine sup_le le_sup_left (iSup_le fun p => le_sup_of_le_right ?_)
  apply measurable_iff_comap_le.mp
  let : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
  let f : ZMod (internalModulus a) → Fin p.val.val :=
    representative p.val.val ∘ ZMod.castHom (internal_dvd a p) (ZMod p.val.val)
  have heq : samplePhase P ⟨p.val.val, p.val.property.pos⟩ =
      f ∘ stepPhase P (internalModulus a) := by
    funext y
    exact congrArg (representative p.val.val) (phase_reduction P (internal_dvd a p) y).symm
  rw [heq]
  exact (measurable_of_countable f).comp (Measurable.of_comap_le le_rfl)

private theorem mem_testPrimesAt (B : ℕ) (a : Table κ N) {p : Nat.Primes}
    (hp : p ∈ testPrimesAt B a) : ∃ t : TestFamily, p ∈ testPrimes B (scale a) t := by
  rcases Finset.mem_union.mp hp with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact ⟨.q, h⟩
    · exact ⟨.r, h⟩
  · exact ⟨.tst, h⟩

private theorem mem_internal_family (B : ℕ) (a : Table κ N) {p : Nat.Primes}
    (hp : p ∈ internalPrimes a) :
    ∃ f : CodingFamiliesSpec.Family κ,
      p ∈ CodingFamiliesSpec.primes B a f ∧ ∀ t : TestFamily, f ≠ .inr (.inr t) := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
  rcases Finset.mem_union.mp hj with hA | hD
  · exact ⟨.inl j, hA, fun _ => by simp⟩
  by_cases h : j.val = 0
  · exact ⟨.inl j, by simpa [CodingFamiliesSpec.primes, D, h] using hD, fun _ => by simp⟩
  · exact ⟨.inr (.inl ⟨j, h⟩), hD, fun _ => by simp⟩

theorem conditionalPhases : CodingMessageSpec.conditionalPhasesStatement := by
  classical
  intro κ hκ hκ₁ B hB
  filter_upwards [CodingFamilies.separation κ hκ hκ₁ B hB] with N hsep a Ω mΩ P T
  let F := testPrimesAt B a
  let (p : ↥F) : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
  have hF (p : Nat.Primes) (hp : p ∈ F) :
      (N : ℝ) < (p.val : ℝ) ∧ p.val.Coprime (internalModulus a) := by
    obtain ⟨t, ht⟩ := mem_testPrimesAt B a hp
    refine ⟨?_, Nat.Coprime.prod_right fun q _ => ?_⟩
    · have hlarge := (hsep a).2 (.inr (.inr t)) p ht
      have hN : N ≤ (2 * N)^3 :=
        (show N ≤ 2 * N by omega).trans (Nat.le_self_pow (by decide) _)
      exact_mod_cast hN.trans_lt hlarge
    · obtain ⟨f, hf, hne⟩ := mem_internal_family B a q.property
      apply (Nat.coprime_primes p.property q.val.property).2
      intro heq
      have he : p = q.val := Nat.Primes.coe_nat_injective heq
      exact Finset.disjoint_left.mp ((hsep a).1 f (.inr (.inr t)) (hne t)) hf (he ▸ ht)
  intro E hE
  let R (y : Ω) (p : ↥F) := stepPhase P p.val.val y
  let φ (r : (p : ↥F) → ZMod p.val.val) (p : ↥F) := representative p.val.val (r p)
  let ν (p : ↥F) := uniformOn (Set.univ : Set (ZMod p.val.val))
  have hφ : Measurable φ := Measurable.of_eval fun p =>
    (measurable_of_countable (representative p.val.val)).comp (measurable_pi_apply p)
  have hR : Measurable R := Measurable.of_eval fun p =>
    (measurable_of_countable (fun r : ZMod p.val.val => -r)).comp
      ((ProfiniteInt.continuous_residue p.val.val).measurable.comp P.measurable_z)
  have h := CodingInvariant.coprimePhases P (longCutoff a T) (N : ℝ) (internalModulus a) F hF E
    (background_le_modulus P a E hE)
  have hprod : (Measure.pi ν).map φ =
      Measure.pi (fun p : ↥F => uniformOn (Set.univ : Set (Fin p.val.val))) := by
    have hmap (p : ↥F) := uniform_representative p.val.val
    let (p : ↥F) : SigmaFinite ((ν p).map (representative p.val.val)) := by
      rw [show ν p = uniformOn (Set.univ : Set (ZMod p.val.val)) from rfl, hmap]
      apply IsFiniteMeasure.toSigmaFinite
    rw [Measure.pi_map_pi (fun p => (measurable_of_countable (representative p.val.val)).aemeasurable)]
    exact congrArg Measure.pi (funext hmap)
  change ((P.M (longCutoff a T)).restrict E).map R =
    P.M (longCutoff a T) E • Measure.pi ν at h
  change ((P.M (longCutoff a T)).restrict E).map (φ ∘ R) = _
  rw [← Measure.map_map hφ hR, h, Measure.map_smul _ hφ.aemeasurable, hprod]

/-- The CRT reconstructs the phase modulo the product of internal primes from the
prime phases already present in the background. -/
private theorem modulusPhase_known (P : PrefixData Ω) (a : Table κ N) :
    Measurable[initialInformation P a] (stepPhase P (internalModulus a)) := by
  classical
  let I := ↥(internalPrimes a)
  let p (i : I) := i.val.val
  let (i : I) : NeZero (p i) := ⟨i.val.property.ne_zero⟩
  have hcop : Pairwise (fun i j : I => (p i).Coprime (p j)) := by
    intro i j hij
    exact (Nat.coprime_primes i.val.property j.val.property).2
      fun he => hij (Subtype.ext (Nat.Primes.coe_nat_injective he))
  let crt : ZMod (internalModulus a) ≃+* ((i : I) → ZMod (p i)) := ZMod.prodEquivPi p hcop
  have hphase (i : I) : Measurable[initialInformation P a]
      (samplePhase P ⟨p i, i.val.property.pos⟩) :=
    Measurable.of_comap_le (le_sup_of_le_right
      (le_iSup (fun q : I => MeasurableSpace.comap
        (samplePhase P ⟨p q, q.val.property.pos⟩) inferInstance) i))
  let W (y : Ω) (i : I) : ZMod (p i) :=
    ((samplePhase P ⟨p i, i.val.property.pos⟩ y).val : ZMod (p i))
  have hW : Measurable[initialInformation P a] W := by
    let : MeasurableSpace Ω := initialInformation P a
    exact Measurable.of_eval fun i =>
      (measurable_of_countable (fun x : Fin (p i) => (x.val : ZMod (p i)))).comp (hphase i)
  have heq (y : Ω) : crt (stepPhase P (internalModulus a) y) = W y := by
    funext i
    calc
      crt (stepPhase P (internalModulus a) y) i =
          ZMod.castHom (internal_dvd a i) (ZMod (p i)) (stepPhase P (internalModulus a) y) :=
        ZMod.prodEquivPi_apply p hcop _ i
      _ = stepPhase P (p i) y := phase_reduction P (internal_dvd a i) y
      _ = W y i := (ZMod.natCast_zmod_val (stepPhase P (p i) y)).symm
  have hrecon : stepPhase P (internalModulus a) = crt.symm ∘ W := by
    funext y
    exact (crt.symm_apply_apply _).symm.trans (congrArg crt.symm (heq y))
  rw [hrecon]
  exact (measurable_of_countable crt.symm).comp hW

private theorem firstStep_dvd (B : ℕ) (a : Table κ N) (hκ : 0 < κ)
    (hsep : ∀ f g : CodingFamiliesSpec.Family κ, f ≠ g →
      Disjoint (CodingFamiliesSpec.primes B a f) (CodingFamiliesSpec.primes B a g))
    (s : ↥(firstSteps a hκ)) : s.val.val ∣ internalModulus a := by
  classical
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp s.property
  rw [← congrArg PNat.val hd]
  let j := firstLevel hκ
  let idx (i : Option (Later j)) : Fin (height κ) := i.elim j Subtype.val
  let pick (i : Option (Later j)) : Nat.Primes := i.elim d.1.val (fun k => (d.2 k).val)
  have hmem (i : Option (Later j)) : pick i ∈ A a (idx i) := by
    cases i with
    | none => exact d.1.property
    | some k => exact (d.2 k).property
  have hidx : Function.Injective idx := by
    intro i k he
    cases i with
    | none =>
      cases k with
      | none => rfl
      | some k => exact False.elim (k.property.ne he)
    | some i =>
      cases k with
      | none => exact False.elim (i.property.ne he.symm)
      | some k => exact congrArg some (Subtype.ext he)
  have hinj : Function.Injective pick := by
    intro i k he
    apply hidx
    by_contra hne
    have hd := hsep (.inl (idx i)) (.inl (idx k)) (by simpa using hne)
    exact Finset.disjoint_left.mp hd (hmem i) (he ▸ hmem k)
  have hsubset : Finset.univ.image pick ⊆ internalPrimes a := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨idx i, Finset.mem_univ _, Finset.mem_union_left _ (hmem i)⟩
  change levelStep d ∣ ∏ p : ↥(internalPrimes a), p.val.val
  rw [Finset.prod_coe_sort (internalPrimes a) (fun p : Nat.Primes => p.val)]
  have hstep : ∏ i : Option (Later j), (pick i).val = levelStep d := by
    rw [Fintype.prod_option]
    rfl
  have himage : (∏ p ∈ Finset.univ.image pick, (p : Nat.Primes).val) = levelStep d :=
    (Finset.prod_image (f := fun p : Nat.Primes => p.val) hinj.injOn).trans hstep
  rw [← himage]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun p : Nat.Primes => p.val) hsubset

theorem positionsKnown : CodingMessageSpec.positionsKnownStatement := by
  classical
  intro κ hκ hκ₁ B hB
  filter_upwards [CodingFamilies.separation κ hκ hκ₁ B hB] with N hsep a Ω mΩ P s
  let : NeZero s.val.val := ⟨s.val.property.ne'⟩
  let reduce := ZMod.castHom (firstStep_dvd B a hκ (hsep a).1 s) (ZMod s.val.val)
  let slot (r : ZMod (internalModulus a)) (l : Fin N) :=
    slotPosition a (representative s.val.val (reduce r)) l
  have heq : (fun y (l : Fin N) => slotPosition a (samplePhase P s.val y) l) =
      slot ∘ stepPhase P (internalModulus a) := by
    funext y l
    exact congrArg (fun r => slotPosition a (representative s.val.val r) l)
      (phase_reduction P (firstStep_dvd B a hκ (hsep a).1 s) y).symm
  rw [heq]
  have hslot : @Measurable _ _ inferInstance ⊤ slot := @measurable_of_countable _ _ _ ⊤ _ _ slot
  exact hslot.comp (modulusPhase_known P a)

theorem rowsReported : CodingMessageSpec.rowsReportedStatement := by
  classical
  intro Ω mΩ M V κ N a hκ y s
  dsimp only
  let : NeZero s.val.val := ⟨s.val.property.ne'⟩
  let α := samplePhase M.toPrefixData s.val y
  let row := CodingRowsSpec.rowIndices (N * scale a) s.val.val (M.z y)
  have hrow : row = CodingRowsSpec.phaseIndices (N * scale a) α :=
    CodingRows.rowIndicesAtPhase (N * scale a) s.val.val (M.z y)
  have hcover (i) : i ∈ row ↔ ∃ l : Fin N, slotPosition a α l = some i := by
    rw [hrow]
    exact (CodingBackground.slotsCoverRow a hκ s α i).symm
  let slots := Finset.univ.image (slotPosition a α)
  have hcard : row.card ≤ N := by
    calc
      row.card = (row.image some).card :=
        (Finset.card_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ slots.card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨l, hl⟩ := (hcover i).mp hi
        exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
      _ ≤ N := by simpa [slots] using
        (Finset.card_image_le (s := Finset.univ) (f := slotPosition a α))
  refine ⟨hcard, hcover, fun l => ?_⟩
  unfold message
  cases slotPosition a (samplePhase M.toPrefixData s.val y) l <;> rfl

theorem messageMemAlphabet : CodingMessageSpec.messageMemAlphabetStatement := by
  classical
  intro Ω mΩ M V κ N a hκ y
  unfold CodingMessageSpec.alphabet
  apply Fintype.mem_piFinset.mpr
  intro s
  apply Fintype.mem_piFinset.mpr
  intro l
  rw [Set.Finite.mem_toFinset]
  unfold message
  cases slotPosition a (samplePhase M.toPrefixData s.val y) l with
  | none => exact Set.mem_insert 0 _
  | some i => exact Set.mem_insert_of_mem 0 ⟨shift M (i.val : ℤ) y, rfl⟩

private theorem card_firstSteps (a : Table κ N) (hκ : 0 < κ) :
    (firstSteps a hκ).card = (CodingFamiliesSpec.firstSteps a (firstLevel hκ)).card := by
  classical
  rw [← Finset.card_image_of_injective (firstSteps a hκ) (fun _ _ h => PNat.coe_inj.mp h)]
  congr 1
  ext n
  constructor
  · intro hn
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨d, hd, hds⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨d, hd, congrArg PNat.val hds⟩
  · intro hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
    let s : ℕ+ := ⟨levelStep d, Nat.mul_pos d.1.val.property.pos
      (Finset.prod_pos fun i _ => (d.2 i).val.property.pos)⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_image.mpr ⟨d, hd, rfl⟩, rfl⟩

theorem alphabetLogBound : CodingMessageSpec.alphabetLogBoundStatement := by
  classical
  intro Ω mΩ M V κ hκ hκ₁
  obtain ⟨C, hC, hcount⟩ := CodingFamilies.firstStepCount κ hκ hκ₁
  let K := (V.finite_range.insert (0 : ℝ)).toFinset.card
  have hK : 1 ≤ (K : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      (show (V.finite_range.insert (0 : ℝ)).toFinset.Nonempty from
        ⟨0, (V.finite_range.insert (0 : ℝ)).mem_toFinset.mpr (Set.mem_insert 0 _)⟩)
  have hlog := Real.log_nonneg hK
  refine ⟨C * (Real.log K + 1), mul_pos hC (by linarith), ?_⟩
  filter_upwards [hcount, eventually_ge_atTop (1 : ℕ)] with N hcount hN a
  have hcard : (alphabet V a hκ).card = (K ^ N) ^ (firstSteps a hκ).card := by
    simp [alphabet, CodingMessageSpec.alphabet, Fintype.card_piFinset, K]
  have hsteps := (hcount a (firstLevel hκ) rfl).2
  rw [← card_firstSteps a hκ] at hsteps
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [hcard, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  calc
    ((firstSteps a hκ).card : ℝ) * ((N : ℝ) * Real.log K)
        ≤ (C * scale a * (N : ℝ) ^ (-25 : ℝ)) * ((N : ℝ) * (Real.log K + 1)) :=
      mul_le_mul hsteps (mul_le_mul_of_nonneg_left (by linarith) hNpos.le)
        (mul_nonneg hNpos.le hlog) (by positivity)
    _ = C * (Real.log K + 1) * scale a * (N : ℝ) ^ (-24 : ℝ) := by
      have hpow : (N : ℝ) ^ (-25 : ℝ) * (N : ℝ) = (N : ℝ) ^ (-24 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hNpos]
        norm_num
      rw [← hpow]
      ring

end

end OrdinaryV89.CodingMessage
