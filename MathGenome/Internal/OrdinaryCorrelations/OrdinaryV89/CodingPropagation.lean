import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPropagation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBackground
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilies
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilySampling
open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology BigOperators

namespace OrdinaryV89.CodingPropagation

open CodingBackgroundSpec CodingCodeSpec CodingModelSpec CodingObservableSpec
open CodingRowsSpec CodingTableSpec CodingPropagationSpec

noncomputable section

universe u v

@[instance_reducible] private def borelField {Ω : Type u} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (info : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' T := @MeasurableSet Ω mΩ T ∧ ∃ S : Set Ω, MeasurableSet[info] S ∧ T =ᵐ[μ] S
  measurableSet_empty := ⟨@MeasurableSet.empty Ω mΩ, ∅, @MeasurableSet.empty Ω info, .rfl⟩
  measurableSet_compl := fun _ ⟨hT, S, hS, h⟩ => ⟨hT.compl, Sᶜ, hS.compl, h.compl⟩
  measurableSet_iUnion := by
    intro T hT
    choose S hS h using fun n => (hT n).2
    exact ⟨MeasurableSet.iUnion fun n => (hT n).1, ⋃ n, S n, MeasurableSet.iUnion hS,
      EventuallyEqSet.countable_iUnion h⟩

private theorem conditionalPair_exists {Ω : Type u} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (info : MeasurableSpace Ω) (hinfo : ∀ S : Set Ω, MeasurableSet[info] S → @NullMeasurableSet Ω mΩ S μ) :
    ∃ ν, @ConditionalPair Ω mΩ μ info ν := by
  let m := @borelField Ω mΩ μ info
  letI : MeasurableSpace Ω := mΩ
  have field_iff (T : Set Ω) : MeasurableSet[m] T ↔
      @MeasurableSet Ω mΩ T ∧ ∃ S : Set Ω, MeasurableSet[info] S ∧ T =ᵐ[μ] S := Iff.rfl
  have hm : m ≤ mΩ := fun T h => ((field_iff T).mp h).1
  let k := condExpKernel (mΩ := mΩ) μ m
  refine ⟨@Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) ((μ.trim hm) ⊗ₘ (k ×ₖ k)),
    m, hm, ?_, fun T h => ((field_iff T).mp h).2, k, inferInstance, compProd_trim_condExpKernel hm, rfl⟩
  intro S hS
  obtain ⟨T, hT, heq⟩ := hinfo S hS
  exact ⟨T, (field_iff T).mpr ⟨hT, S, hS, heq.symm⟩, heq⟩

theorem coupling_conditional : couplingStatement.{u} := by
  intro Ω mΩ P O κ hκ n a T
  let μ := longMeasure (P := P) a T
  letI : IsProbabilityMeasure μ := P.probability _
  letI : StandardBorelSpace Ω := CodingModel.standardBorel P.toPrefixData
  apply conditionalPair_exists μ (information O a hκ)
  intro S hS
  obtain ⟨T', hT', heq⟩ := CodingBackground.informationLeCompleted O a hκ S hS
  exact ⟨T', hT', (CodingModel.prefix_absolutelyContinuous P.toPrefixData _).ae_le heq⟩

private theorem pair_event_sharing {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {info : MeasurableSpace Ω}
    {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)} (hc : @ConditionalPair Ω mΩ μ info ν) :
    @MeasurePreserving (Ω × Ω) Ω (mΩ.prod mΩ) mΩ Prod.fst ν μ ∧
    @MeasurePreserving (Ω × Ω) Ω (mΩ.prod mΩ) mΩ Prod.snd ν μ ∧
    ∀ S : Set Ω, MeasurableSet[info] S →
      (Prod.fst ⁻¹' S) =ᵐ[ν] (Prod.snd ⁻¹' S) := by
  obtain ⟨m, hm, hrep, _, k, hk, hdiag, rfl⟩ := hc
  let Q := (μ.trim hm) ⊗ₘ (k ×ₖ k)
  letI : MeasurableSpace Ω := mΩ
  let ν' := @Measure.snd Ω (Ω × Ω) m (mΩ.prod mΩ) Q
  have hdiagMeas : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hsnd : @Measure.snd Ω Ω m mΩ ((μ.trim hm) ⊗ₘ k) = μ := by
    apply Measure.ext
    intro S hS
    rw [hdiag, @Measure.snd_apply Ω Ω m mΩ _ S hS]
    exact Measure.map_apply hdiagMeas (@measurable_snd Ω Ω m mΩ _ hS)
  have hmarg (f : Ω × Ω → Ω) (hf : Measurable f)
      (hfprod : ∀ a, ((k a).prod (k a)).map f = k a) :
      MeasurePreserving f ν' μ := by
    refine ⟨hf, Measure.ext fun S hS => ?_⟩
    have hpre : MeasurableSet (f ⁻¹' S) := hf hS
    have hmain : (ν' : Measure (Ω × Ω)) (f ⁻¹' S) =
        (@Measure.snd Ω Ω m mΩ ((μ.trim hm) ⊗ₘ k)) S := by
      rw [show ν' (f ⁻¹' S) = Q (Prod.snd ⁻¹' (f ⁻¹' S)) from
        @Measure.snd_apply Ω (Ω × Ω) m (mΩ.prod mΩ) Q _ hpre,
        @Measure.snd_apply Ω Ω m mΩ _ S hS,
        Measure.compProd_apply (@measurable_snd Ω (Ω × Ω) m (mΩ.prod mΩ) _ hpre),
        Measure.compProd_apply (@measurable_snd Ω Ω m mΩ _ hS)]
      apply lintegral_congr
      intro a
      change ((k ×ₖ k) a) (f ⁻¹' S) = k a S
      simpa only [Kernel.prod_apply, Measure.map_apply hf hS] using
        congrArg (fun M : Measure Ω => M S) (hfprod a)
    rw [Measure.map_apply hf hS, hmain, hsnd]
  have h₁ := hmarg Prod.fst measurable_fst fun a => measurePreserving_fst.map_eq
  have h₂ := hmarg Prod.snd measurable_snd fun a => measurePreserving_snd.map_eq
  refine ⟨h₁, h₂, fun S hS => ?_⟩
  obtain ⟨T, hT, hST⟩ := hrep S hS
  suffices ht : (Prod.fst ⁻¹' T) =ᵐ[ν'] (Prod.snd ⁻¹' T) by
    exact (h₁.quasiMeasurePreserving.preimage_ae_eq hST).trans
      (ht.trans (h₂.quasiMeasurePreserving.preimage_ae_eq hST.symm))
  have hT' := hm T hT
  have agree {α : Type u} [MeasurableSpace α] {A B : Set α}
      (hA : MeasurableSet A) (hB : MeasurableSet B) :
      MeasurableSet {x | (x ∈ A) = (x ∈ B)} := by
    convert (hA.inter hB).union (hA.compl.inter hB.compl) using 1
    ext x
    simp [eq_iff_iff]
    tauto
  have heq : MeasurableSet[m.prod mΩ] {x : Ω × Ω | (x.1 ∈ T) = (x.2 ∈ T)} :=
    @agree (Ω × Ω) (m.prod mΩ) _ _
      (@measurable_fst Ω Ω m mΩ _ hT) (@measurable_snd Ω Ω m mΩ _ hT')
  have hdiagAE : ∀ᵐ x ∂((μ.trim hm) ⊗ₘ k), (x.1 ∈ T) = (x.2 ∈ T) := by
    rw [hdiag, @ae_map_iff Ω (Ω × Ω) mΩ (m.prod mΩ) μ _ (@Measurable.aemeasurable Ω (Ω × Ω) mΩ (m.prod mΩ) _ μ hdiagMeas) _ heq]
    exact ae_of_all _ fun _ => rfl
  have hfib := Measure.ae_ae_of_ae_compProd hdiagAE
  have hp : MeasurableSet {x : Ω × Ω | (x.1 ∈ T) = (x.2 ∈ T)} :=
    agree (measurable_fst hT') (measurable_snd hT')
  change ∀ᵐ x ∂(@Measure.map (Ω × Ω × Ω) (Ω × Ω)
    (m.prod (mΩ.prod mΩ)) (mΩ.prod mΩ) Prod.snd Q), (x.1 ∈ T) = (x.2 ∈ T)
  rw [@ae_map_iff (Ω × Ω × Ω) (Ω × Ω) (m.prod (mΩ.prod mΩ)) (mΩ.prod mΩ) Q _
    (@measurable_snd Ω (Ω × Ω) m (mΩ.prod mΩ)).aemeasurable _ hp]
  apply Measure.ae_compProd_of_ae_ae (@measurable_snd Ω (Ω × Ω) m (mΩ.prod mΩ) _ hp)
  filter_upwards [hfib] with a ha
  rw [Kernel.prod_apply]
  have hh₁ := (measurePreserving_fst (μ := k a) (ν := k a)).quasiMeasurePreserving.ae ha
  have hh₂ := (measurePreserving_snd (μ := k a) (ν := k a)).quasiMeasurePreserving.ae ha
  filter_upwards [hh₁, hh₂] with x h1 h2
  exact h1.symm.trans h2

private theorem shared_function {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {ν : Measure (Ω × Ω)} {m : MeasurableSpace Ω}
    (hshare : ∀ S : Set Ω, MeasurableSet[m] S →
      (Prod.fst ⁻¹' S) =ᵐ[ν] (Prod.snd ⁻¹' S))
    {Y : Type v} [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
    (f : Ω → Y) (hf : Measurable[m] f) :
    (f ∘ Prod.fst) =ᵐ[ν] (f ∘ Prod.snd) := by
  obtain ⟨g, hg, hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have h (n : ℕ) := hshare ((fun x => g (f x) n) ⁻¹' {true})
    (((measurable_pi_apply n).comp (hg.comp hf)) (measurableSet_singleton true))
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply hi
  funext n
  have hn := hx n
  change (g (f x.1) n = true) = (g (f x.2) n = true) at hn
  cases g (f x.1) n <;> cases g (f x.2) n <;> simp_all

open private blockWeight_congr from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame

theorem sharing_conditional : sharingStatement.{u} := by
  intro Ω mΩ P N L O κ hκ a ν hc
  letI : IsProbabilityMeasure (longMeasure (P := P) a L.T) := P.probability _
  obtain ⟨h₁, h₂, hshare⟩ := pair_event_sharing (μ := longMeasure (P := P) a L.T) hc
  refine ⟨h₁, h₂, hshare, ?_⟩
  have hinit : initialInformation P.toPrefixData a ≤ information O a hκ := le_sup_left
  have phases (q : internalPrimes a) :
      (fun x : Ω × Ω => samplePhase P.toPrefixData ⟨q.val.val, q.val.property.pos⟩ x.1) =ᵐ[ν]
      fun x => samplePhase P.toPrefixData ⟨q.val.val, q.val.property.pos⟩ x.2 :=
    shared_function hshare _ (measurable_iff_comap_le.mpr
      ((le_iSup (fun p : internalPrimes a => MeasurableSpace.comap
        (samplePhase P.toPrefixData ⟨p.val.val, p.val.property.pos⟩) inferInstance) q).trans
        (le_sup_right.trans hinit)))
  have coords (q : L.primes) : (fun x : Ω × Ω => P.z x.1 q.val) =ᵐ[ν] fun x => P.z x.2 q.val := by
    let r : {r : Nat.Primes // (r.val : ℝ) ≤ (N.val : ℝ)} :=
      ⟨q.val, by exact_mod_cast L.primes_le q.val q.property⟩
    refine shared_function hshare (fun x => P.z x q.val) ?_
    exact measurable_iff_comap_le.mpr
      ((le_iSup (fun p : {r : Nat.Primes // (r.val : ℝ) ≤ (N.val : ℝ)} =>
        MeasurableSpace.comap (fun x => P.z x p.val) inferInstance) r).trans
        (le_sup_right.trans (le_sup_left.trans hinit)))
  have msg := shared_function hshare (message O a hκ) (measurable_iff_comap_le.mpr le_sup_right)
  filter_upwards [ae_all_iff.mpr phases, ae_all_iff.mpr coords, msg] with x hp hz hm
  refine ⟨fun q hq => hp ⟨q, hq⟩, fun i => ?_, hm⟩
  exact blockWeight_congr L fun q hq => congrArg
    (fun r : PrimeIntegers q => r + (i.val : PrimeIntegers q)) (hz ⟨q, hq⟩)


open CodingFamiliesSpec CodingTestsSpec
open ProfiniteInt (Divides residue)
open private divides_mul_iff from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

private def levelFamily {κ : ℝ} (j : Fin (height κ)) : Family κ :=
  if h : j.val = 0 then .inl j else .inr (.inl ⟨j, h⟩)

private theorem primes_levelFamily {κ : ℝ} {n : ℕ} (B : ℕ) (a : Table κ n)
    (j : Fin (height κ)) : primes B a (levelFamily j) = D a j := by
  by_cases h : j.val = 0 <;> simp [levelFamily, h, primes, D]

private theorem levelFamily_ne_tail {κ : ℝ} {i j : Fin (height κ)} (h : i < j) :
    levelFamily i ≠ Sum.inl j := by
  unfold levelFamily
  split
  · simpa using h.ne
  · simp

private theorem primes_coprime_of_disjoint {F G : Finset Nat.Primes}
    (h : Disjoint F G) {p q : Nat.Primes} (hp : p ∈ F) (hq : q ∈ G) :
    p.val.Coprime q.val := by
  have hne : p.val ≠ q.val := fun he =>
    (Finset.disjoint_left.mp h hp) ((Subtype.ext he : p = q) ▸ hq)
  exact (Nat.coprime_primes p.property q.property).mpr hne

private theorem divides_congr_mod {a b : ℕ} [NeZero a] [NeZero b]
    (h : a = b) (z : ProfiniteInt) : Divides a z ↔ Divides b z := by
  subst b
  rfl

private theorem hit_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i, 0 < f i) (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (z : ProfiniteInt) :
    letI : ∀ i, NeZero (f i) := fun i => ⟨(hf i).ne'⟩
    letI : NeZero (∏ i ∈ s, f i) := ⟨(Finset.prod_pos fun i _ => hf i).ne'⟩
    Divides (∏ i ∈ s, f i) z ↔ ∀ i ∈ s, Divides (f i) z := by
  classical
  letI : ∀ i, NeZero (f i) := fun i => ⟨(hf i).ne'⟩
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.notMem_empty, false_implies, implies_true,
      iff_true] using (ProfiniteInt.one_divides z)
  | @insert i s hi ih =>
    letI : NeZero (∏ j ∈ s, f j) := ⟨(Finset.prod_pos fun j _ => hf j).ne'⟩
    have hcop : (f i).Coprime (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => hc i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
    letI : NeZero (∏ j ∈ insert i s, f j) := ⟨(Finset.prod_pos fun j _ => hf j).ne'⟩
    have heq : (∏ j ∈ insert i s, f j) = f i * ∏ j ∈ s, f j := Finset.prod_insert hi
    refine (divides_congr_mod heq z).trans ((divides_mul_iff _ _ hcop z).trans ?_)
    have hi' : (∀ j ∈ s, ∀ k ∈ s, j ≠ k → (f j).Coprime (f k)) :=
      fun j hj k hk hjk => hc j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    have hs := ih hi'
    change (Divides (f i) z ∧ Divides (∏ j ∈ s, f j) z) ↔ _
    simp only [hs, Finset.forall_mem_insert]

private theorem levelHit {κ : ℝ} {n : ℕ} {B : ℕ} {a : Table κ n}
    (hsep : ∀ f g : Family κ, f ≠ g → Disjoint (primes B a f) (primes B a g))
    {j : Fin (height κ)} (s : LevelDraw a j) (z : ProfiniteInt) :
    letI : NeZero (levelStep s) := ⟨(stepPNat s).property.ne'⟩
    letI : NeZero s.1.val.val := ⟨s.1.val.property.ne_zero⟩
    letI : ∀ r : Later j, NeZero (s.2 r).val.val := fun r => ⟨(s.2 r).val.property.ne_zero⟩
    Divides (levelStep s) z ↔
      Divides s.1.val.val z ∧ ∀ r : Later j, Divides (s.2 r).val.val z := by
  classical
  letI : NeZero s.1.val.val := ⟨s.1.val.property.ne_zero⟩
  letI : ∀ r : Later j, NeZero (s.2 r).val.val := fun r => ⟨(s.2 r).val.property.ne_zero⟩
  letI : NeZero (∏ r : Later j, (s.2 r).val.val) :=
    ⟨(Finset.prod_pos fun r _ => (s.2 r).val.property.pos).ne'⟩
  have hhead (r : Later j) : s.1.val.val.Coprime (s.2 r).val.val := by
    have hd := hsep (levelFamily j) (.inl r.val) (levelFamily_ne_tail r.property)
    rw [primes_levelFamily] at hd
    exact primes_coprime_of_disjoint hd s.1.property (s.2 r).property
  have htail (r t : Later j) (hne : r ≠ t) : (s.2 r).val.val.Coprime (s.2 t).val.val :=
    primes_coprime_of_disjoint (hsep (.inl r.val) (.inl t.val)
      (fun h => hne (Subtype.ext (Sum.inl.inj h)))) (s.2 r).property (s.2 t).property
  change Divides (s.1.val.val * ∏ r : Later j, (s.2 r).val.val) z ↔ _
  rw [divides_mul_iff _ _ (Nat.Coprime.prod_right fun r _ => hhead r),
    hit_product _ _ (fun r => (s.2 r).val.property.pos) (fun r _ t _ h => htail r t h)]
  simp

private theorem phase_eq_iff_divides_sub {Ω : Type u} [MeasurableSpace Ω] {P : PrefixData Ω} (s : ℕ+) (x y : Ω) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    samplePhase P s x = samplePhase P s y ↔ Divides s.val (P.z x - P.z y) := by
  simp only [samplePhase, phase, Fin.mk.injEq, Divides, map_sub, sub_eq_zero,
    (ZMod.val_injective s.val).eq_iff, neg_inj]

theorem levelPhases_conditional : levelPhasesStatement.{u} := by
  intro κ hκ hκ' B hB
  filter_upwards [CodingFamilies.separation κ hκ hκ' B hB] with n hn
  intro Ω mΩ P N hN L O a ν hc
  subst n
  filter_upwards [(sharing_conditional L O hκ a ν hc).2.2.2] with x hx
  intro j s
  letI : NeZero (stepPNat s).val := ⟨(stepPNat s).property.ne'⟩
  apply (phase_eq_iff_divides_sub (P := P.toPrefixData) (stepPNat s) x.1 x.2).mpr
  apply (levelHit (hn a).1 s _).mpr
  have hin (r : Fin (height κ)) : A a r ∪ D a r ⊆ internalPrimes a :=
    fun p hp => Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hp⟩
  constructor
  · letI : NeZero s.1.val.val := ⟨s.1.val.property.ne_zero⟩
    exact (phase_eq_iff_divides_sub (P := P.toPrefixData) ⟨s.1.val.val, s.1.val.property.pos⟩ x.1 x.2).mp
      (hx.1 _ (hin j (Finset.mem_union_right _ s.1.property)))
  · intro r
    letI : NeZero (s.2 r).val.val := ⟨(s.2 r).val.property.ne_zero⟩
    exact (phase_eq_iff_divides_sub (P := P.toPrefixData) ⟨(s.2 r).val.val, (s.2 r).val.property.pos⟩ x.1 x.2).mp
      (hx.1 _ (hin r.val (Finset.mem_union_left _ (s.2 r).property)))

theorem first_conditional : firstStatement.{u} := by
  intro κ hκ hκ' B hB
  filter_upwards [levelPhases_conditional κ hκ hκ' B hB] with n hn
  intro Ω mΩ P N hN L O a ν hc
  classical
  unfold levelGap
  apply Finset.sum_eq_zero
  intro s _
  suffices heq : rowGap L O (CodingFamilySamplingSpec.rowScale a) (stepPNat s)
      (fun _ => 1) =ᵐ[ν] (fun _ => 0) by
    rw [integral_congr_ae heq, integral_zero, mul_zero]
  filter_upwards [hn N hN L O a ν hc, (sharing_conditional L O hκ a ν hc).2.2.2] with x hp hs
  let t : firstSteps a hκ := ⟨stepPNat s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
  unfold rowGap rowAverage
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i hi
  letI : NeZero (stepPNat s).val := ⟨(stepPNat s).property.ne'⟩
  change i ∈ rowIndices (N.val * scale a) (stepPNat s).val (P.z x.1) at hi
  have hidx : rowIndices (N.val * scale a) (stepPNat s).val (P.z x.1) =
      phaseIndices (N.val * scale a) (samplePhase P.toPrefixData (stepPNat s) x.1) :=
    OrdinaryV89.CodingRows.rowIndicesAtPhase _ _ _
  rw [hidx] at hi
  obtain ⟨l, hl⟩ := (CodingBackground.slotsCoverRow a hκ t
    (samplePhase P.toPrefixData (stepPNat s) x.1) i).mpr hi
  have hl' : slotPosition a (samplePhase P.toPrefixData (stepPNat s) x.2) l = some i := by
    rwa [← hp _ s]
  have he := congrFun (congrFun hs.2.2 t) l
  have hlt : slotPosition a (samplePhase P.toPrefixData t.val x.1) l = some i := hl
  have hlt' : slotPosition a (samplePhase P.toPrefixData t.val x.2) l = some i := hl'
  simp only [CodingBackgroundSpec.message, hlt, hlt'] at he
  change blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) * 1 *
    delta O (N.val * scale a) x i = 0
  simp [delta, he]


open CodingAveragedWeightsSpec (weight)
open private weight_measurable weight_nonneg_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame

private def hitWeight (s : ℕ+) (z : ProfiniteInt) : ℝ := by
  classical
  letI : NeZero s.val := ⟨s.property.ne'⟩
  exact if Divides s.val z then (s.val : ℝ) else 0

private theorem hitWeight_measurable (s : ℕ+) : Measurable (hitWeight s) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  classical
  have h : MeasurableSet {z : ProfiniteInt | Divides s.val z} :=
    (ProfiniteInt.continuous_residue s.val).measurable (measurableSet_singleton 0)
  exact measurable_const.ite h measurable_const

private theorem hitWeight_bounds (s : ℕ+) (z : ProfiniteInt) :
    0 ≤ hitWeight s z ∧ hitWeight s z ≤ s.val := by
  unfold hitWeight
  split_ifs
  · exact ⟨Nat.cast_nonneg _, le_rfl⟩
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

private theorem hitWeight_levelStep {κ : ℝ} {n : ℕ} {B : ℕ} {a : Table κ n}
    (hsep : ∀ f g : Family κ, f ≠ g → Disjoint (primes B a f) (primes B a g))
    {j : Fin (height κ)} (s : LevelDraw a j) (z : ProfiniteInt) :
    hitWeight (stepPNat s) z =
      hitWeight ⟨s.1.val.val, s.1.val.property.pos⟩ z *
        ∏ r : Later j, hitWeight ⟨(s.2 r).val.val, (s.2 r).val.property.pos⟩ z := by
  classical
  letI : NeZero (stepPNat s).val := ⟨(stepPNat s).property.ne'⟩
  letI : NeZero s.1.val.val := ⟨s.1.val.property.ne_zero⟩
  letI : ∀ r : Later j, NeZero (s.2 r).val.val := fun r => ⟨(s.2 r).val.property.ne_zero⟩
  change (if Divides (stepPNat s).val z then ((stepPNat s).val : ℝ) else 0) =
    (if Divides s.1.val.val z then (s.1.val.val : ℝ) else 0) *
      ∏ r : Later j, (if Divides (s.2 r).val.val z then ((s.2 r).val.val : ℝ) else 0)
  rw [Fintype.prod_ite_zero]
  have hhits : Divides (stepPNat s).val z ↔
      Divides s.1.val.val z ∧ ∀ r : Later j, Divides (s.2 r).val.val z := levelHit hsep s z
  rw [if_congr hhits rfl rfl]
  have he : (stepPNat s).val = s.1.val.val * ∏ r : Later j, (s.2 r).val.val := rfl
  by_cases hh : Divides s.1.val.val z <;>
    by_cases ht : ∀ r : Later j, Divides (s.2 r).val.val z <;>
    simp [hh, ht, he]

private theorem sum_hitWeight (F : Finset Nat.Primes) (z : ProfiniteInt) :
    (∑ q : F, (F.card : ℝ)⁻¹ * hitWeight ⟨q.val.val, q.val.property.pos⟩ z) =
      weight F z := by
  classical
  rw [← Finset.mul_sum]
  exact congrArg ((F.card : ℝ)⁻¹ * ·)
    (Finset.sum_subtype F (fun _ => Iff.rfl) (fun p : Nat.Primes =>
      hitWeight ⟨p.val, p.property.pos⟩ z)).symm

private theorem average_hitWeight {κ : ℝ} {n : ℕ} {B : ℕ} {a : Table κ n}
    (hsep : ∀ f g : Family κ, f ≠ g → Disjoint (primes B a f) (primes B a g))
    (j : Fin (height κ)) (z : ProfiniteInt) :
    (∑ s : LevelDraw a j, levelMass a j s * hitWeight (stepPNat s) z) =
      weight (D a j) z * ∏ r : Later j, weight (A a r.val) z := by
  classical
  simp_rw [hitWeight_levelStep hsep, levelMass, Fintype.sum_prod_type]
  trans ∑ q : D a j, ∑ t : (r : Later j) → ↥(A a r.val),
      (((D a j).card : ℝ)⁻¹ * hitWeight ⟨q.val.val, q.val.property.pos⟩ z) *
        ∏ r : Later j, (((A a r.val).card : ℝ)⁻¹ *
          hitWeight ⟨(t r).val.val, (t r).val.property.pos⟩ z)
  · apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_mul_distrib]
    ring
  · calc
      _ = ∑ q : D a j, (((D a j).card : ℝ)⁻¹ *
            hitWeight ⟨q.val.val, q.val.property.pos⟩ z) *
            ∏ r : Later j, weight (A a r.val) z := by
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.mul_sum]
        congr 1
        let g (r : Later j) (p : A a r.val) : ℝ :=
          ((A a r.val).card : ℝ)⁻¹ * hitWeight ⟨p.val.val, p.val.property.pos⟩ z
        change (∑ t : (r : Later j) → ↥(A a r.val), ∏ r, g r (t r)) = _
        rw [← Fintype.prod_sum g]
        exact Finset.prod_congr rfl fun r _ => sum_hitWeight (A a r.val) z
      _ = _ := by rw [← Finset.sum_mul, sum_hitWeight]

private theorem tail_product {κ : ℝ} {i j : Fin (height κ)} (h : i.val + 1 = j.val)
    (g : Fin (height κ) → ℝ) :
    (∏ r : Later i, g r.val) = g j * ∏ r : Later j, g r.val := by
  classical
  let T (s : Fin (height κ)) := Finset.univ.filter (fun r => s < r)
  have ht (s : Fin (height κ)) : (∏ r : Later s, g r.val) = ∏ r ∈ T s, g r :=
    (Finset.prod_subtype _ (by simp [T]) g).symm
  have hsplit : T i = insert j (T j) := by
    ext r
    simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    change i.val < r.val ↔ r = j ∨ j.val < r.val
    rw [← Fin.val_inj]
    omega
  rw [ht, ht, hsplit, Finset.prod_insert (by simp [T])]

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

private def rowFunctional (L : Block P N) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (F : (Ω × Ω) → Fin (N.val * p.val) → ℝ) (x : Ω × Ω) : ℝ :=
  letI : NeZero s.val := ⟨s.property.ne'⟩
  letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.property.ne' p.property.ne'⟩
  rowAverage ℝ (N.val * p.val) s.val (P.z x.1) fun i =>
    blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) *
      W (P.z x.1 + (i.val : ProfiniteInt)) * F x i

private theorem rowFunctional_interval (L : Block P N) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (F : (Ω × Ω) → Fin (N.val * p.val) → ℝ) (x : Ω × Ω) :
    rowFunctional L p s W F x =
      (1 / (N.val * p.val : ℕ) : ℝ) *
        ∑ i : Fin (N.val * p.val),
          hitWeight s (P.z x.1 + (i.val : ProfiniteInt)) *
            (blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) *
              W (P.z x.1 + (i.val : ProfiniteInt)) * F x i) := by
  classical
  unfold rowFunctional rowAverage
  simp only [rowIndices, Finset.sum_filter, hitWeight]
  rw [show ((s.val : ℝ) / ((N.val * p.val : ℕ) : ℝ)) =
    (1 / ((N.val * p.val : ℕ) : ℝ)) * s.val by ring, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

private theorem rowGap_interval (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (x : Ω × Ω) :
    rowGap L O p s W x =
      (1 / (N.val * p.val : ℕ) : ℝ) *
        ∑ i : Fin (N.val * p.val),
          hitWeight s (P.z x.1 + (i.val : ProfiniteInt)) *
            (blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) *
              W (P.z x.1 + (i.val : ProfiniteInt)) * delta O (N.val * p.val) x i) :=
  rowFunctional_interval L p s W (delta O _) x

private theorem rowFunctional_integrable (L : Block P N) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (hW : Measurable W)
    (c : ℝ) (hcW : ∀ z, ‖W z‖ ≤ c)
    (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν]
    (F : (Ω × Ω) → Fin (N.val * p.val) → ℝ)
    (hF : ∀ i, AEMeasurable (fun x => F x i) ν) (hb : ∀ x i, ‖F x i‖ ≤ 2) :
    Integrable (rowFunctional L p s W F) ν := by
  convert (show Integrable (fun x => (1 / ((N.val * p.val : ℕ) : ℝ)) *
    ∑ i : Fin (N.val * p.val), hitWeight s (P.z x.1 + (i.val : ProfiniteInt)) *
      (blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) *
        W (P.z x.1 + (i.val : ProfiniteInt)) * F x i)) ν from ?_) using 1
  · exact funext (rowFunctional_interval L p s W F)
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  have hZ : Measurable (fun x : Ω × Ω => P.z x.1 + (i.val : ProfiniteInt)) :=
    (P.measurable_z.comp measurable_fst).add_const _
  have hU : Measurable (blockWeight L) := CodingWeight.measurable_weight L.law L.w₀
  refine (integrable_const ((s.val : ℝ) * (L.M * c * 2))).mono'
    (((hitWeight_measurable s).comp hZ).aemeasurable.mul
      (((hU.comp hZ).aemeasurable.mul (hW.comp hZ).aemeasurable).mul (hF i))).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [norm_mul]
  have hz := hitWeight_bounds s (P.z x.1 + (i.val : ProfiniteInt))
  rw [Real.norm_of_nonneg hz.1, Real.norm_of_nonneg (CodingCode.weight_nonneg L _)]
  exact mul_le_mul hz.2
    (mul_le_mul (mul_le_mul (L.weight_le _) (hcW _) (norm_nonneg _)
      (le_trans (by norm_num) L.M_ge_one)) (hb x i) (norm_nonneg _)
      (mul_nonneg (le_trans (by norm_num) L.M_ge_one) (le_trans (norm_nonneg (W 0)) (hcW 0))))
    (mul_nonneg (mul_nonneg (CodingCode.weight_nonneg L _) (norm_nonneg _)) (norm_nonneg _))
    (Nat.cast_nonneg _)

private theorem word_aemeasurable (L : Block P N) (O : Observable P) (p : ℕ+)
    (i : Fin (N.val * p.val)) :
    AEMeasurable (fun y => word O (N.val * p.val) y i) (P.M (scaleCutoff p L.T)) := by
  have h : NullMeasurable (letter O (i.val : ℤ)) P.toPrefixData.reference :=
    (CodingObservable.letter_properties O (i.val : ℤ)).1
  exact (h.aemeasurable.mono_ac (CodingModel.prefix_absolutelyContinuous P.toPrefixData _))

private theorem difference_bound {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖|a - b|‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_abs]
  linarith [abs_sub a b]

private theorem rowGap_integrable (L : Block P N) (O : Observable P) (p s : ℕ+)
    (W : ProfiniteInt → ℝ) (hW : Measurable W)
    (c : ℝ) (hcW : ∀ z, ‖W z‖ ≤ c)
    (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν]
    (h₁ : MeasurePreserving Prod.fst ν (P.M (scaleCutoff p L.T)))
    (h₂ : MeasurePreserving Prod.snd ν (P.M (scaleCutoff p L.T))) :
    Integrable (rowGap L O p s W) ν :=
  rowFunctional_integrable L p s W hW c hcW ν (delta O _)
    (fun i => continuous_abs.measurable.comp_aemeasurable
      (((word_aemeasurable L O p i).comp_quasiMeasurePreserving h₁.quasiMeasurePreserving).sub
        ((word_aemeasurable L O p i).comp_quasiMeasurePreserving h₂.quasiMeasurePreserving)))
    (fun x i => difference_bound (O.abs_le_one _) (O.abs_le_one _))

private theorem rowGap_weighted_sum {κ : ℝ} {B : ℕ} {a : Table κ N.val}
    (L : Block P N) (O : Observable P)
    (hsep : ∀ f g : Family κ, f ≠ g → Disjoint (primes B a f) (primes B a g))
    (j : Fin (height κ)) (W : ProfiniteInt → ℝ) (x : Ω × Ω) :
    (∑ s : LevelDraw a j, levelMass a j s *
        rowGap L O (CodingFamilySamplingSpec.rowScale a) (stepPNat s) W x) =
      (1 / ((N.val * scale a : ℕ) : ℝ)) *
        ∑ i : Fin (N.val * scale a),
          let z := P.z x.1 + (i.val : ProfiniteInt)
          (weight (D a j) z * ∏ r : Later j, weight (A a r.val) z) *
            (blockWeight L z * W z * delta O (N.val * scale a) x i) := by
  classical
  let Z (i : Fin (N.val * scale a)) := P.z x.1 + (i.val : ProfiniteInt)
  let G (i : Fin (N.val * scale a)) := blockWeight L (Z i) * W (Z i) *
    delta O (N.val * scale a) x i
  let c := (1 / ((N.val * scale a : ℕ) : ℝ))
  have hrow (s : LevelDraw a j) :
      rowGap L O (CodingFamilySamplingSpec.rowScale a) (stepPNat s) W x =
        c * ∑ i, hitWeight (stepPNat s) (Z i) * G i :=
    rowGap_interval L O _ _ W x
  simp only [hrow]
  change _ = c * ∑ i, (weight (D a j) (Z i) * ∏ r : Later j, weight (A a r.val) (Z i)) * G i
  calc
    _ = c * ∑ s : LevelDraw a j, ∑ i,
        (levelMass a j s * hitWeight (stepPNat s) (Z i)) * G i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, average_hitWeight hsep]

theorem intersection_conditional : intersectionStatement.{u} := by
  intro κ hκ hκ' B hB
  filter_upwards [CodingFamilies.separation κ hκ hκ' B hB] with n hn
  intro Ω mΩ P N hN L O a ν hν i j hij
  subst n
  let p := CodingFamilySamplingSpec.rowScale a
  have hlong : longMeasure (P := P) a L.T = P.M (scaleCutoff p L.T) := rfl
  have hp := sharing_conditional L O hκ a ν hν
  letI : IsProbabilityMeasure (P.M (scaleCutoff p L.T)) := P.probability _
  have hf : MeasurePreserving Prod.fst ν (P.M (scaleCutoff p L.T)) := hlong ▸ hp.1
  have hs : MeasurePreserving Prod.snd ν (P.M (scaleCutoff p L.T)) := hlong ▸ hp.2.1
  letI : IsProbabilityMeasure ν := ⟨by simpa using hf.measure_preimage (s := Set.univ) MeasurableSet.univ⟩
  have hspec (k : Fin (height κ)) (W : ProfiniteInt → ℝ) (hw : Measurable W)
      (c : ℝ) (hb : ∀ z, ‖W z‖ ≤ c) :
      levelGap L O a ν k W =
        ∫ x, ∑ s : LevelDraw a k, levelMass a k s * rowGap L O p (stepPNat s) W x ∂ν := by
    unfold levelGap
    rw [integral_finsetSum _ (fun s _ =>
      (rowGap_integrable L O p (stepPNat s) W hw c hb ν hf hs).const_mul (levelMass a k s))]
    exact Finset.sum_congr rfl fun s _ => (integral_const_mul _ _).symm
  let c (F : Finset Nat.Primes) := (F.card : ℝ)⁻¹ * ∑ q ∈ F, (q.val : ℝ)
  have hw (F : Finset Nat.Primes) (z : ProfiniteInt) : ‖weight F z‖ ≤ c F := by
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg_bound F z).1]
    exact (weight_nonneg_bound F z).2
  rw [hspec i _ (weight_measurable _) _ (hw _),
    hspec j (fun z => weight (D a i) z * weight (A a j) z)
      ((weight_measurable _).mul (weight_measurable _)) (c (D a i) * c (A a j))]
  · congr 1
    funext x
    rw [rowGap_weighted_sum L O (hn a).1, rowGap_weighted_sum L O (hn a).1]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    dsimp only
    rw [tail_product hij (fun t => weight (A a t) (P.z x.1 + (r.val : ProfiniteInt)))]
    ring
  · intro z
    rw [norm_mul]
    exact mul_le_mul (hw _ _) (hw _ _) (norm_nonneg _) (by positivity)


private theorem tableAverage_mono {κ : ℝ} {n : ℕ} {f g : Table κ n → ℝ}
    (h : ∀ a, f a ≤ g a) : tableAverage f ≤ tableAverage g :=
  Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (h a) (CodingTable.tableMassNonnegative κ n a)

private theorem rowGap_one_nonneg (L : Block P N) (O : Observable P) (p s : ℕ+)
    (x : Ω × Ω) : 0 ≤ rowGap L O p s (fun _ => 1) x := by
  unfold rowGap rowAverage
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (CodingCode.weight_nonneg L _) zero_le_one) (abs_nonneg _))

private theorem last_levelGap (L : Block P N) (O : Observable P)
    {κ : ℝ} (hκ : 0 < κ) (a : Table κ N.val) (ν : Measure (Ω × Ω)) :
    let j := lastLevel hκ
    levelGap L O a ν j (fun _ => 1) =
      ∑ p : D a j, ((D a j).card : ℝ)⁻¹ *
        (∫ x, rowGap L O (CodingFamilySamplingSpec.rowScale a)
          ⟨p.val.val, p.val.property.pos⟩ (fun _ => 1) x ∂ν) := by
  classical
  let j := lastLevel hκ
  change levelGap L O a ν j (fun _ => 1) = _
  have hj : j.val + 1 = height κ := by
    have h := (firstLevel hκ).isLt
    change 0 < height κ at h
    change height κ - 1 + 1 = _
    omega
  letI : IsEmpty (Later j) := ⟨fun i => by
    have hi := i.property
    have hi' := i.val.isLt
    change j.val < i.val.val at hi
    omega⟩
  letI : Unique ((i : Later j) → ↥(A a i.val)) :=
    ⟨⟨fun i => isEmptyElim i⟩, fun _ => funext fun i => isEmptyElim i⟩
  unfold levelGap
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_unique]
  simp only [levelMass, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have he : stepPNat (a := a) (j := j) (q, default) = ⟨q.val.val, q.val.property.pos⟩ := by
    apply Subtype.ext
    simp [stepPNat, levelStep]
  rw [he]

private theorem final_of_consecutive (hcon : consecutiveStatement.{u}) :
    finalStatement.{u} := by
  intro κ hκ hκ' B hB E hE Ω mΩ P length O L habs ν hν
  let d (j : Fin (height κ)) (n : ℕ) :=
    tableAverage fun a : Table κ (length n).val => levelGap (L n) O a (ν n a) j (fun _ => 1)
  have hn : ∀ j n, 0 ≤ d j n := by
    intro j n
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg (CodingTable.tableMassNonnegative κ _ a)
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (CodingTable.levelMassNonnegative κ _ a j s)
    exact integral_nonneg (rowGap_one_nonneg _ _ _ _)
  have hlimit (k : ℕ) (hk : k < height κ) : Tendsto (d ⟨k, hk⟩) atTop (𝓝 0) := by
    induction k with
    | zero =>
      have hev : ∀ᶠ n : ℕ in atTop, d (firstLevel hκ) n = 0 := by
        have hlarge := habs.2.2.1.1.eventually (first_conditional κ hκ hκ' B hB)
        filter_upwards [hlarge] with n hn'
        exact Finset.sum_eq_zero fun a _ =>
          mul_eq_zero_of_right _ (hn' (length n) rfl (L n) O a (ν n a) (hν n a))
      exact tendsto_const_nhds.congr' (by filter_upwards [hev] with n h using h.symm)
    | succ k ih =>
      let i : Fin (height κ) := ⟨k, by omega⟩
      let j : Fin (height κ) := ⟨k + 1, hk⟩
      change Tendsto (d j) atTop (𝓝 0)
      let A (n : ℕ) := tableAverage fun a : Table κ (length n).val =>
        |levelGap (L n) O a (ν n a) j (fun _ => 1) -
          levelGap (L n) O a (ν n a) i (fun _ => 1)|
      have hA : Tendsto A atTop (𝓝 0) :=
        hcon κ hκ hκ' B hB E hE O L habs ν hν i j rfl
      have hupper : ∀ n, d j n ≤ d i n + A n := by
        intro n
        unfold d A tableAverage
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro a _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (CodingTable.tableMassNonnegative κ _ a)
        linarith [le_abs_self (levelGap (L n) O a (ν n a) j (fun _ => 1) -
          levelGap (L n) O a (ν n a) i (fun _ => 1))]
      exact squeeze_zero (hn j) hupper (by simpa using (ih i.isLt).add hA)
  have hlast := hlimit (lastLevel hκ).val (lastLevel hκ).isLt
  change Tendsto (d (lastLevel hκ)) atTop (𝓝 0) at hlast
  simpa only [d, last_levelGap] using hlast


open CodingFamilySamplingSpec (CorrectMarginal decodedDifference deviation rowScale
  samplingWeight supports familyWeight RowStep rate)
open CodingSampleSpec (offset envelope)
open CodingDescentSpec (rowWord background)

private theorem completedMarginal {X : Type v} [mX : MeasurableSpace X]
    {μ : Measure X} {ν : Measure Ω} {f : X → Ω} (hf : MeasurePreserving f μ ν) :
    @MeasurePreserving X Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ)))
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω ν)))
      f μ.completion ν.completion := by
  have hm : @Measurable X Ω
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ)))
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω ν))) f := fun S hS =>
    (show NullMeasurableSet S ν from hS).preimage hf.quasiMeasurePreserving
  let mX' : MeasurableSpace X := inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ))
  let mΩ' : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω ν))
  refine ⟨hm, @Measure.ext Ω mΩ' _ _ fun S hS => ?_⟩
  exact (@Measure.map_apply X Ω mX' mΩ' μ.completion f hm S hS).trans
    (@MeasurePreserving.measure_preimage X Ω mX mΩ μ ν f hf S hS)

private def agreementField {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → Ω) : MeasurableSpace Ω where
  MeasurableSet' S := (f ⁻¹' S) =ᵐ[μ] (g ⁻¹' S)
  measurableSet_empty := by simp
  measurableSet_compl := fun _ h => by simpa only [preimage_compl] using h.compl
  measurableSet_iUnion := fun _ h => by
    simp only [preimage_iUnion]
    exact EventuallyEqSet.countable_iUnion h

private theorem integral_completion {X : Type v} [mX : MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    @integral X ℝ _ _ (inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ)))
      μ.completion f = ∫ x, f x ∂μ := by
  let m : MeasurableSpace X := inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ))
  have hm : mX ≤ m := fun _ h => h.nullMeasurableSet
  have ht : μ.completion.trim hm = μ :=
    @Measure.ext X mX _ _ fun A hA => trim_measurableSet_eq hm hA
  exact (integral_trim_ae hm (ht.symm ▸ hf)).trans
    (congrArg (fun ρ : @Measure X mX => @integral X ℝ _ _ mX ρ f) ht)

private theorem share_background (L : Block P N) (O : Observable P)
    {κ : ℝ} (hκ : 0 < κ) (a : Table κ N.val) (ν : Measure (Ω × Ω))
    (hc : TableCoupling O a hκ L.T ν) (j : Fin (height κ)) (s : LevelDraw a j)
    (hphase : (fun x : Ω × Ω => samplePhase P.toPrefixData (stepPNat s) x.1) =ᵐ[ν]
      fun x => samplePhase P.toPrefixData (stepPNat s) x.2) :
    ∀ S : Set Ω, MeasurableSet[background P N (stepPNat s)] S →
      (Prod.fst ⁻¹' S) =ᵐ[ν] (Prod.snd ⁻¹' S) := by
  have hsh := (sharing_conditional L O hκ a ν hc).2.2.1
  let m := agreementField ν (Prod.fst : Ω × Ω → Ω) Prod.snd
  letI : MeasurableSpace Ω := mΩ
  have hle : @background Ω mΩ P N (stepPNat s) ≤ m := by
    change (@PrefixData.lowPrimeInformation Ω mΩ P.toPrefixData (N.val : ℝ) ⊔
      MeasurableSpace.comap (@samplePhase Ω mΩ P.toPrefixData (stepPNat s)) inferInstance) ≤ m
    apply sup_le
    · exact fun S hS => hsh S
        (((le_sup_left : _ ≤ @initialInformation Ω mΩ κ N.val P.toPrefixData a).trans
          (le_sup_left : _ ≤ @information Ω mΩ κ N.val P O a hκ)) S hS)
    · rintro S ⟨A, _, rfl⟩
      filter_upwards [hphase] with x hx
      exact congrArg (fun t => t ∈ A) hx
  exact fun S hS => hle S hS

private theorem sum_row_offsets (p s : ℕ+) (hps : p.val ≤ s.val) (y : Ω)
    (H : Fin (N.val * p.val) → ℝ) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    (∑ i ∈ rowIndices (N.val * p.val) s.val (P.z y), H i) =
      ∑ l : Fin N.val,
        if h : offset P s l y < N.val * p.val then H ⟨offset P s l y, h⟩ else 0 := by
  classical
  letI : NeZero s.val := ⟨s.property.ne'⟩
  let α := phase s.val (P.z y)
  have hrow : rowIndices (N.val * p.val) s.val (P.z y) = phaseIndices (N.val * p.val) α :=
    OrdinaryV89.CodingRows.rowIndicesAtPhase _ _ _
  rw [hrow]
  let T := Finset.univ.filter fun l : Fin N.val => offset P s l y < N.val * p.val
  trans ∑ l ∈ T, if h : offset P s l y < N.val * p.val then H ⟨offset P s l y, h⟩ else 0
  · have hmem (i : Fin (N.val * p.val)) (hi : i ∈ phaseIndices (N.val * p.val) α) :
        i.val % s.val = α.val := (Finset.mem_filter.mp hi).2
    let toSlot (i : Fin (N.val * p.val)) : Fin N.val :=
      ⟨i.val / s.val, (Nat.div_lt_iff_lt_mul s.property).mpr
        (i.isLt.trans_le (Nat.mul_le_mul_left _ hps))⟩
    have hoff (i : Fin (N.val * p.val)) (hi : i ∈ phaseIndices (N.val * p.val) α) :
        offset P s (toSlot i) y = i.val := by
      change α.val + s.val * (i.val / s.val) = i.val
      rw [← hmem i hi, Nat.mod_add_div]
    let toIndex (l : Fin N.val) (hl : l ∈ T) : Fin (N.val * p.val) :=
      ⟨offset P s l y, (Finset.mem_filter.mp hl).2⟩
    have hToSlot (i : Fin (N.val * p.val)) (hi : i ∈ phaseIndices (N.val * p.val) α) :
        toSlot i ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoff i hi]; exact i.isLt⟩
    have hToIndex (l : Fin N.val) (hl : l ∈ T) :
        toIndex l hl ∈ phaseIndices (N.val * p.val) α := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change (α.val + s.val * l.val) % s.val = α.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt α.isLt]
    refine Finset.sum_bij' (fun i _ => toSlot i) toIndex hToSlot hToIndex ?_ ?_ ?_
    · intro i hi
      exact Fin.ext (hoff i hi)
    · intro l hl
      apply Fin.ext
      change (α.val + s.val * l.val) / s.val = l.val
      exact (Nat.add_mul_div_left α.val l.val s.property).trans
        (congrArg (· + l.val) (@Nat.div_eq_of_lt α.val s.val α.isLt) |>.trans (Nat.zero_add _))
    · intro i hi
      have hlt : offset P s (toSlot i) y < N.val * p.val := by rw [hoff i hi]; exact i.isLt
      rw [dif_pos hlt]
      exact congrArg H (Fin.ext (hoff i hi).symm)
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> simp_all

private def decodedDelta (L : Block P N) (O : Observable P) (p s : ℕ+)
    (x : Ω × Ω) (i : Fin (N.val * p.val)) :=
  |rowWord L O p s x.1 i - rowWord L O p s x.2 i|

private theorem deviation_eq (L : Block P N) (O : Observable P) (p s : ℕ+)
    (hps : p.val ≤ s.val) (W : ProfiniteInt → ℝ) (x : Ω × Ω) :
    deviation L p s W Prod.fst (decodedDifference L O p s Prod.fst Prod.snd) x =
      |rowFunctional L p s W (decodedDelta L O p s) x -
        rowFunctional L p s (fun _ => 1) (decodedDelta L O p s) x| := by
  classical
  unfold deviation rowFunctional rowAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib, sum_row_offsets p s hps x.1]
  push_cast
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  simp only [envelope, decodedDifference, Function.comp_apply]
  split_ifs <;> simp [decodedDelta] <;> ring


open CodingRowErrorSpec (rowWeightedError)
open private rowWord_aemeasurable rowSum_aestronglyMeasurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowError

private theorem rowWord_bound (L : Block P N) (O : Observable P) (p s : ℕ+) (y : Ω)
    (i : Fin (N.val * p.val)) : |rowWord L O p s y i| ≤ 1 := by
  unfold rowWord
  split_ifs
  · rw [abs_mul]
    rcases O.sign s with h | h <;> rw [h] <;> simpa using L.bounded_B (CodingDescentSpec.descend P s y) _
  · norm_num

private theorem rowError_aemeasurable (L : Block P N) (O : Observable P) (p s : ℕ+)
    (hps : p.val ≤ s.val) (W : ProfiniteInt → ℝ) (hw : Measurable W) :
    AEMeasurable (rowWeightedError L p s O W) (P.M (scaleCutoff p L.T)) := by
  unfold rowWeightedError rowAverage
  apply AEMeasurable.const_mul
  apply AEStronglyMeasurable.aemeasurable
  apply rowSum_aestronglyMeasurable
  intro i
  have hz : Measurable (fun y : Ω => P.z y + (i.val : ProfiniteInt)) :=
    P.measurable_z.add_const _
  exact (((CodingWeight.measurable_weight L.law L.w₀).comp hz).aemeasurable.mul
      (hw.comp hz).aemeasurable).mul
    (continuous_abs.measurable.comp_aemeasurable
      ((word_aemeasurable L O p i).sub (rowWord_aemeasurable L O p s hps i)))

private theorem weighted_comparison (L : Block P N) (O : Observable P) (p s : ℕ+)
    (hps : p.val ≤ s.val) (W : ProfiniteInt → ℝ) (hW : Measurable W)
    (hW₀ : ∀ z, 0 ≤ W z) (C : ℝ) (hWb : ∀ z, ‖W z‖ ≤ C)
    (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν]
    (hf : MeasurePreserving Prod.fst ν (P.M (scaleCutoff p L.T)))
    (hg : MeasurePreserving Prod.snd ν (P.M (scaleCutoff p L.T)))
    (hphase : ∀ᵐ x ∂ν, samplePhase P.toPrefixData s x.1 = samplePhase P.toPrefixData s x.2)
    (hweight : ∀ᵐ x ∂ν, ∀ i : Fin (N.val * p.val),
      blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) * W (P.z x.1 + (i.val : ProfiniteInt)) =
      blockWeight L (P.z x.2 + (i.val : ProfiniteInt)) * W (P.z x.2 + (i.val : ProfiniteInt))) :
    |(∫ x, rowGap L O p s W x ∂ν) -
      (∫ x, rowFunctional L p s W (decodedDelta L O p s) x ∂ν)| ≤
      2 * ∫ y, rowWeightedError L p s O W y ∂P.M (scaleCutoff p L.T) := by
  let v (x : Ω × Ω) := word O (N.val * p.val) x.1
  let v' (x : Ω × Ω) := word O (N.val * p.val) x.2
  let b (x : Ω × Ω) := rowWord L O p s x.1
  let b' (x : Ω × Ω) := rowWord L O p s x.2
  let F (x : Ω × Ω) i := |v x i - b x i|
  let G (x : Ω × Ω) i := |v' x i - b' x i|
  have hI {J : (Ω × Ω) → Fin (N.val * p.val) → ℝ}
      (hJ : ∀ i, AEMeasurable (fun x => J x i) ν) (hb : ∀ x i, ‖J x i‖ ≤ 2) :
      Integrable (rowFunctional L p s W J) ν :=
    rowFunctional_integrable L p s W hW C hWb ν J hJ hb
  have hv (i) := (word_aemeasurable L O p i).comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  have hv' (i) := (word_aemeasurable L O p i).comp_quasiMeasurePreserving hg.quasiMeasurePreserving
  have hb (i) := (rowWord_aemeasurable L O p s hps i).comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  have hb' (i) := (rowWord_aemeasurable L O p s hps i).comp_quasiMeasurePreserving hg.quasiMeasurePreserving
  have hD : Integrable (rowFunctional L p s W (decodedDelta L O p s)) ν :=
    hI (fun i => continuous_abs.measurable.comp_aemeasurable ((hb i).sub (hb' i)))
      (fun x i => difference_bound (rowWord_bound L O p s x.1 i) (rowWord_bound L O p s x.2 i))
  have hF : Integrable (rowFunctional L p s W F) ν :=
    hI (fun i => continuous_abs.measurable.comp_aemeasurable ((hv i).sub (hb i)))
      (fun x i => difference_bound (O.abs_le_one _) (rowWord_bound L O p s x.1 i))
  have hG : Integrable (rowFunctional L p s W G) ν :=
    hI (fun i => continuous_abs.measurable.comp_aemeasurable ((hv' i).sub (hb' i)))
      (fun x i => difference_bound (O.abs_le_one _) (rowWord_bound L O p s x.2 i))
  have hV := rowGap_integrable L O p s W hW C hWb ν hf hg
  have hbound (x : Ω × Ω) :
      |rowGap L O p s W x - rowFunctional L p s W (decodedDelta L O p s) x| ≤
        rowFunctional L p s W F x + rowFunctional L p s W G x := by
    classical
    unfold rowGap rowFunctional rowAverage
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.val : ℝ) / (N.val * p.val : ℕ)),
      ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    let z := P.z x.1 + (i.val : ProfiniteInt)
    let w := blockWeight L z * W z
    have hw₀ : 0 ≤ w := mul_nonneg (CodingCode.weight_nonneg L z) (hW₀ z)
    change |w * delta O (N.val * p.val) x i - w * decodedDelta L O p s x i| ≤
      w * F x i + w * G x i
    rw [← mul_sub, abs_mul, abs_of_nonneg hw₀, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hw₀
    change abs (abs (v x i - v' x i) - abs (b x i - b' x i)) ≤ |v x i - b x i| + |v' x i - b' x i|
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      rw [show v x i - v' x i - (b x i - b' x i) =
        (v x i - b x i) - (v' x i - b' x i) by ring]
      exact abs_sub _ _)
  have hG' : rowFunctional L p s W G =ᵐ[ν] fun x => rowWeightedError L p s O W x.2 := by
    letI : NeZero s.val := ⟨s.property.ne'⟩
    filter_upwards [hphase, hweight] with x hx hw
    have hr (y : Ω) : rowIndices (N.val * p.val) s.val (P.z y) =
        phaseIndices (N.val * p.val) (samplePhase P.toPrefixData s y) :=
      OrdinaryV89.CodingRows.rowIndicesAtPhase _ _ _
    unfold rowFunctional rowWeightedError rowAverage
    rw [hr x.1, hr x.2, hx]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (· * G x i) (hw i)
  have hmap (y : Ω × Ω → Ω) (hy : MeasurePreserving y ν (P.M (scaleCutoff p L.T))) :
      (∫ x, rowWeightedError L p s O W (y x) ∂ν) =
        ∫ x, rowWeightedError L p s O W x ∂P.M (scaleCutoff p L.T) := by
    rw [← hy.map_eq, integral_map hy.measurable.aemeasurable]
    rw [hy.map_eq]
    exact (rowError_aemeasurable L O p s hps W hW).aestronglyMeasurable
  rw [← integral_sub hV hD]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hV.sub hD).abs (hF.add hG) hbound).trans_eq ?_
  change (∫ x, rowFunctional L p s W F x + rowFunctional L p s W G x ∂ν) = _
  rw [integral_add hF hG, integral_congr_ae hG', hmap Prod.snd hg]
  have hmap₁ : (∫ x, rowFunctional L p s W F x ∂ν) =
      ∫ x, rowWeightedError L p s O W x ∂P.M (scaleCutoff p L.T) := hmap Prod.fst hf
  rw [hmap₁, two_mul]


open CodingSameSpec (ExtraWeight)
open private extra_regular extra_congr from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame

private theorem row_difference_bound (L : Block P N) (O : Observable P) (p s : ℕ+)
    (hps : p.val ≤ s.val) (W : ProfiniteInt → ℝ) (hW : Measurable W)
    (hW₀ : ∀ z, 0 ≤ W z) (C : ℝ) (hWb : ∀ z, ‖W z‖ ≤ C)
    (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν]
    (hf : MeasurePreserving Prod.fst ν (P.M (scaleCutoff p L.T)))
    (hg : MeasurePreserving Prod.snd ν (P.M (scaleCutoff p L.T)))
    (hphase : ∀ᵐ x ∂ν, samplePhase P.toPrefixData s x.1 = samplePhase P.toPrefixData s x.2)
    (hU : ∀ᵐ x ∂ν, ∀ i : Fin (N.val * p.val),
      blockWeight L (P.z x.1 + (i.val : ProfiniteInt)) =
      blockWeight L (P.z x.2 + (i.val : ProfiniteInt)))
    (hWs : ∀ᵐ x ∂ν, ∀ i : Fin (N.val * p.val),
      W (P.z x.1 + (i.val : ProfiniteInt)) = W (P.z x.2 + (i.val : ProfiniteInt)))
    (β : ℝ)
    (hdev : (∫ x, deviation L p s W Prod.fst (decodedDifference L O p s Prod.fst Prod.snd) x ∂ν) ≤ β) :
    |(∫ x, rowGap L O p s W x ∂ν) - (∫ x, rowGap L O p s (fun _ => 1) x ∂ν)| ≤
      2 * (∫ y, rowWeightedError L p s O W y ∂P.M (scaleCutoff p L.T)) +
        β + 2 * (∫ y, rowWeightedError L p s O (fun _ => 1) y ∂P.M (scaleCutoff p L.T)) := by
  have hweighted := weighted_comparison L O p s hps W hW hW₀ C hWb ν hf hg hphase
    (by filter_upwards [hU, hWs] with x h₁ h₂ i using congrArg₂ (· * ·) (h₁ i) (h₂ i))
  have hunweighted := weighted_comparison L O p s hps (fun _ => 1) measurable_const
    (fun _ => zero_le_one) 1 (fun _ => by simp) ν hf hg hphase
    (by filter_upwards [hU] with x h i using congrArg (· * (1 : ℝ)) (h i))
  have hI (U : ProfiniteInt → ℝ) (hUm : Measurable U) (c : ℝ) (hub : ∀ z, ‖U z‖ ≤ c) :
      Integrable (rowFunctional L p s U (decodedDelta L O p s)) ν :=
    rowFunctional_integrable L p s U hUm c hub ν (decodedDelta L O p s)
      (fun i => continuous_abs.measurable.comp_aemeasurable
        (((rowWord_aemeasurable L O p s hps i).comp_quasiMeasurePreserving hf.quasiMeasurePreserving).sub
          ((rowWord_aemeasurable L O p s hps i).comp_quasiMeasurePreserving hg.quasiMeasurePreserving)))
      (fun x i => difference_bound (rowWord_bound L O p s x.1 i) (rowWord_bound L O p s x.2 i))
  have hremoved : |(∫ x, rowFunctional L p s W (decodedDelta L O p s) x ∂ν) -
      (∫ x, rowFunctional L p s (fun _ => 1) (decodedDelta L O p s) x ∂ν)| ≤ β := by
    rw [← integral_sub (hI W hW C hWb) (hI _ measurable_const 1 (fun _ => by simp))]
    exact abs_integral_le_integral_abs.trans
      ((integral_congr_ae (ae_of_all ν fun x => (deviation_eq L O p s hps W x).symm)).le.trans hdev)
  let A := ∫ x, rowGap L O p s W x ∂ν
  let B := ∫ x, rowFunctional L p s W (decodedDelta L O p s) x ∂ν
  let D := ∫ x, rowGap L O p s (fun _ => 1) x ∂ν
  let E := ∫ x, rowFunctional L p s (fun _ => 1) (decodedDelta L O p s) x ∂ν
  calc
    |A - D| = |(A - B) + ((B - E) + (E - D))| := by ring_nf
    _ ≤ |A - B| + (|B - E| + |E - D|) := (abs_add_le _ _).trans
      (add_le_add_right (abs_add_le _ _) _)
    _ ≤ _ := by
      rw [abs_sub_comm E D, add_assoc]
      exact add_le_add hweighted (add_le_add hremoved hunweighted)

private theorem shared_extraWeight (L : Block P N) (O : Observable P)
    {κ : ℝ} (hκ : 0 < κ) (B : ℕ) (a : Table κ N.val) (ν : Measure (Ω × Ω))
    (hc : TableCoupling O a hκ L.T ν) (w : ExtraWeight κ)
    (hw : w.support B a ⊆ internalPrimes a) :
    ∀ᵐ x ∂ν, ∀ i : Fin (N.val * scale a),
      w.eval B a (P.z x.1 + (i.val : ProfiniteInt)) =
        w.eval B a (P.z x.2 + (i.val : ProfiniteInt)) := by
  filter_upwards [(sharing_conditional L O hκ a ν hc).2.2.2] with x hx
  intro i
  apply extra_congr
  intro q hq
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  have hh := (phase_eq_iff_divides_sub (P := P.toPrefixData) ⟨q.val, q.property.pos⟩ x.1 x.2).mp
    (hx.1 q (hw hq))
  have he : residue q.val (P.z x.1) = residue q.val (P.z x.2) := by
    change residue q.val (P.z x.1 - P.z x.2) = 0 at hh
    rwa [map_sub, sub_eq_zero] at hh
  simp only [Divides, map_add, he]

private theorem coprime_levelStep {κ : ℝ} {n : ℕ} {a : Table κ n} {j : Fin (height κ)}
    (s : LevelDraw a j) (q : Nat.Primes) (hD : q ∉ D a j)
    (hA : ∀ r : Later j, q ∉ A a r.val) : q.val.Coprime (levelStep s) := by
  apply Nat.Coprime.mul_right
  · exact (Nat.coprime_primes q.property s.1.val.property).mpr fun h =>
      hD ((Subtype.ext h : q = s.1.val) ▸ s.1.property)
  · apply Nat.Coprime.prod_right
    intro r _
    exact (Nat.coprime_primes q.property (s.2 r).val.property).mpr fun h =>
      hA r ((Subtype.ext h : q = (s.2 r).val) ▸ (s.2 r).property)

private theorem samplingWeight_eq (F : Finset Nat.Primes) :
    familyWeight F = weight F := by
  classical
  funext z
  by_cases h : F.Nonempty
  · simp [familyWeight, h, OrdinaryV89.CodingAveragedWeights.weight_eq_primeWeight F h]
  · simp [familyWeight, h, Finset.not_nonempty_iff_eq_empty.mp h, weight]

private theorem tableAverage_abs_sum_le {κ : ℝ} {n : ℕ} (j : Fin (height κ))
    (f : ∀ a : Table κ n, LevelDraw a j → ℝ) :
    tableAverage (fun a => |∑ s, levelMass a j s * f a s|) ≤
      tableAverage (fun a => ∑ s, levelMass a j s * |f a s|) := by
  apply tableAverage_mono
  intro a
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun s _ => by
    rw [abs_mul, abs_of_nonneg (CodingTable.levelMassNonnegative κ n a j s)]


private theorem positiveNat_coe (s : ℕ+) : CodingSameSpec.positiveNat s.val = s :=
  Subtype.ext (max_eq_right s.property)

private theorem scale_positiveNat {κ : ℝ} {n : ℕ} (a : Table κ n) :
    CodingSameSpec.positiveNat (scale a) = rowScale a := positiveNat_coe (rowScale a)

set_option maxHeartbeats 800000 in
theorem consecutive_conditional
    (hcpr : CodingFamilySamplingSpec.coprimeStatement.{u})
    (hpair : CodingFamilySamplingSpec.pairStatement.{u, u})
    (hrate : CodingFamilySamplingSpec.rateStatement) : consecutiveStatement.{u} := by
  intro κ hκ hκ' B hB E hE Ω mΩ P length O L habs ν hν i j hij
  obtain ⟨C, hC, hsame⟩ := CodingSame.allowedRows κ hκ hκ' B hB E hE
  obtain ⟨c, hc, hsteps⟩ := CodingFamilies.steps κ hκ hκ' B hB E hE
  obtain ⟨c', hc', hsample⟩ := hpair κ hκ hκ' B hB E hE
  have hsample := hsample O L habs
  have hn := habs.2.2.1.1
  let bound (m : ℕ) : ℝ := 2 * (C * Real.sqrt (absoluteError (L m) O)) +
    c' * rate κ (length m).val + 2 * ((c : ℝ)^2 * absoluteError (L m) O)
  have hlimε : Tendsto (fun m => absoluteError (L m) O) atTop (𝓝 0) := habs.2.2.2.2
  have hlim : Tendsto bound atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun m => Real.sqrt (absoluteError (L m) O)) atTop (𝓝 0) :=
      by simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlimε
    simpa [bound] using (((hsqrt.const_mul C).const_mul 2).add
      (((hrate κ hκ).comp hn).const_mul c')).add ((hlimε.const_mul ((c : ℝ)^2)).const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun m => ?_) ?_ (by simpa using hlim.add hlim)
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (CodingTable.tableMassNonnegative κ _ a) (abs_nonneg _)
  filter_upwards [hn.eventually hsame, hn.eventually hsteps, hsample, hcpr κ B hB E hE O L habs,
    hn.eventually (CodingFamilies.nonempty κ hκ hκ' B hB),
    hn.eventually (CodingFamilies.separation κ hκ hκ' B hB),
    hn.eventually (intersection_conditional κ hκ hκ' B hB),
    hn.eventually (levelPhases_conditional κ hκ hκ' B hB),
    hn.eventually (CodingTable.tableLawEventuallyNormalized κ hκ hκ')] with
      m hsame' hsteps' hsample' hcpr' hne hsep hcross hphase htable
  classical
  let N := length m
  let d := L m
  have hstep (a : Table κ N.val) (k : Fin (height κ)) (s : LevelDraw a k) :
      RowStep a B E (stepPNat s) := Or.inl ⟨k, s, rfl⟩
  have hDne (a : Table κ N.val) (k : Fin (height κ)) : (D a k).Nonempty := by
    rw [← primes_levelFamily B a k]
    exact hne.2 a _
  have hlevel (a : Table κ N.val) (k : Fin (height κ)) :
      ∑ s, levelMass a k s = 1 :=
    CodingTable.levelLawNormalized κ N.val a k (hDne a k) (fun r => hne.2 a (.inl r.val))
  have hsmall (a : Table κ N.val) (k : Fin (height κ)) (s : LevelDraw a k)
      (q : Nat.Primes) (hq : q ∈ d.primes) : ¬q.val ∣ (stepPNat s).val :=
    q.property.coprime_iff_not_dvd.mp (hcpr' a _ (hstep a k s) q hq)
  have transfer (k : Fin (height κ)) (w : ExtraWeight κ) (f : Family κ)
      (g : Option (Family κ)) (hfg : g ≠ some f)
      (hw : ∀ a : Table κ N.val, w.eval B a = samplingWeight B a f g)
      (hws : ∀ a : Table κ N.val, w.support B a = supports B a f g)
      (hwi : ∀ a : Table κ N.val, w.support B a ⊆ internalPrimes a)
      (hcop : ∀ (a : Table κ N.val) (s : LevelDraw a k), ∀ q ∈ w.support B a,
        q.val.Coprime (stepPNat s).val) :
      tableAverage (fun a : Table κ N.val =>
        |levelGap d O a (ν m a) k (w.eval B a) -
          levelGap d O a (ν m a) k (fun _ => 1)|) ≤ bound m := by
    have hrow (a : Table κ N.val) (s : LevelDraw a k) :
        let p := rowScale a
        let S := stepPNat s
        let μ := P.M (scaleCutoff p d.T)
        |(∫ x, rowGap d O p S (w.eval B a) x ∂ν m a) -
          (∫ x, rowGap d O p S (fun _ => 1) x ∂ν m a)| ≤
          2 * (∫ y, rowWeightedError d p S O (w.eval B a) y ∂μ) +
            (c' * rate κ N.val + 2 * ((c : ℝ)^2 * absoluteError d O)) := by
      let p := rowScale a
      let S := stepPNat s
      let μ := P.M (scaleCutoff p d.T)
      let Q := ν m a
      have hμ : longMeasure (P := P) a d.T = μ := rfl
      have hp := sharing_conditional d O hκ a Q (hν m a)
      letI : IsProbabilityMeasure μ := P.probability _
      have hf : MeasurePreserving Prod.fst Q μ := hμ ▸ hp.1
      have hg : MeasurePreserving Prod.snd Q μ := hμ ▸ hp.2.1
      letI : IsProbabilityMeasure Q := ⟨by simpa using hf.measure_preimage (s := Set.univ) MeasurableSet.univ⟩
      have hs : p.val ≤ S.val := ((hsteps' a).1 k s).1
      have hs' : (S.val : ℝ) ≤ (c : ℝ) * p.val := by
        exact_mod_cast ((hsteps' a).1 k s).2
      have hφ : ∀ᵐ x ∂Q, samplePhase P.toPrefixData S x.1 = samplePhase P.toPrefixData S x.2 := by
        filter_upwards [hphase N rfl d O a Q (hν m a)] with x hx
        exact hx k s
      have hqm : IsProbabilityMeasure Q.completion := ⟨(inferInstance : IsProbabilityMeasure Q).measure_univ⟩
      have hdev := @hsample' a S (hstep a k s) f g hfg
        (fun q hq => hcop a s q (hws a ▸ hq))
        (NullMeasurableSpace (Ω × Ω) Q) inferInstance Q.completion hqm
        Prod.fst Prod.snd (completedMarginal (mX := mΩ.prod mΩ) (mΩ := mΩ) hf)
        (completedMarginal (mX := mΩ.prod mΩ) (mΩ := mΩ) hg)
        (share_background d O hκ a Q (hν m a) k s hφ)
      rw [← hw a] at hdev
      obtain ⟨hW, K, _, hWb⟩ := extra_regular B a w
      have hvd (U : ProfiniteInt → ℝ) (hUm : Measurable U) (cU : ℝ)
          (hub : ∀ z, ‖U z‖ ≤ cU) : Integrable (rowFunctional d p S U (decodedDelta d O p S)) Q :=
        rowFunctional_integrable d p S U hUm cU hub Q (decodedDelta d O p S)
          (fun i => continuous_abs.measurable.comp_aemeasurable
            (((rowWord_aemeasurable d O p S hs i).comp_quasiMeasurePreserving hf.quasiMeasurePreserving).sub
              ((rowWord_aemeasurable d O p S hs i).comp_quasiMeasurePreserving hg.quasiMeasurePreserving)))
          (fun x i => difference_bound (rowWord_bound d O p S x.1 i) (rowWord_bound d O p S x.2 i))
      have hbnd (z : ProfiniteInt) : ‖w.eval B a z‖ ≤ K := by
        rw [Real.norm_of_nonneg (hWb z).1]
        exact (hWb z).2
      have hDmeas : AEStronglyMeasurable (fun x => deviation d p S (w.eval B a) Prod.fst
          (decodedDifference d O p S Prod.fst Prod.snd) x) Q := by
        simp_rw [deviation_eq d O p S hs]
        exact ((hvd _ hW _ hbnd).sub (hvd (fun _ => 1) measurable_const 1 (by simp))).abs.aestronglyMeasurable
      have hdev' : (∫ x, deviation d p S (w.eval B a) Prod.fst
          (decodedDifference d O p S Prod.fst Prod.snd) x ∂Q) ≤ c' * rate κ N.val := by
        exact (integral_completion Q hDmeas).ge.trans hdev
      have hbound := row_difference_bound d O p S hs (w.eval B a) hW (fun z => (hWb z).1)
        K (fun z => by rw [Real.norm_of_nonneg (hWb z).1]; exact (hWb z).2)
        Q hf hg hφ (by filter_upwards [hp.2.2.2] with x hx using hx.2.1)
        (shared_extraWeight d O hκ B a Q (hν m a) w (hwi a))
        _ hdev'
      have he := CodingRowError.error d p S O (c : ℝ) hs hs' (hsmall a k s)
      linarith
    have hmass (a : Table κ N.val) :
        (∑ s : LevelDraw a k, levelMass a k s *
          (2 * (∫ y, rowWeightedError d (rowScale a) (stepPNat s) O (w.eval B a) y ∂
            P.M (scaleCutoff (rowScale a) d.T)) +
          (c' * rate κ N.val + 2 * ((c : ℝ)^2 * absoluteError d O)))) =
        2 * (∑ s : LevelDraw a k, levelMass a k s *
          (∫ y, rowWeightedError d (rowScale a) (stepPNat s) O (w.eval B a) y ∂
            P.M (scaleCutoff (rowScale a) d.T))) +
          (c' * rate κ N.val + 2 * ((c : ℝ)^2 * absoluteError d O)) := by
      simp_rw [mul_add, mul_left_comm (levelMass a k _), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hlevel, one_mul]
    have hEw := hsame' N rfl d O w (CodingSameSpec.RowChoice.level k)
      (hsmall · k ·)
      (fun a s q hq => q.property.coprime_iff_not_dvd.mp (hcop a s q hq))
    simp only [CodingSameSpec.RowChoice.mass, CodingSameSpec.RowChoice.step,
      scale_positiveNat, show ∀ (a : Table κ N.val) (s : LevelDraw a k),
        CodingSameSpec.positiveNat (levelStep s) = stepPNat s from
        fun a s => positiveNat_coe (stepPNat s)] at hEw
    unfold levelGap
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine (tableAverage_abs_sum_le _ _).trans ?_
    refine (tableAverage_mono fun a => Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hrow a s) (CodingTable.levelMassNonnegative κ _ a k s)).trans ?_
    let err (a : Table κ N.val) := ∑ s : LevelDraw a k, levelMass a k s *
      (∫ y, rowWeightedError d (rowScale a) (stepPNat s) O (w.eval B a) y ∂
        P.M (scaleCutoff (rowScale a) d.T))
    let b := c' * rate κ N.val + 2 * ((c : ℝ)^2 * absoluteError d O)
    have hrewrite : tableAverage (fun a : Table κ N.val => 2 * err a + b) =
        2 * tableAverage err + b := by
      unfold tableAverage
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      · rw [← Finset.sum_mul, htable, one_mul]
    simp_rw [hmass]
    change tableAverage (fun a : Table κ N.val => 2 * err a + b) ≤ _
    rw [hrewrite]
    have he := mul_le_mul_of_nonneg_left hEw (by norm_num : (0 : ℝ) ≤ 2)
    change 2 * tableAverage err ≤ 2 * (C * Real.sqrt (absoluteError d O)) at he
    unfold bound
    linarith
  have hij' : i < j := by change i.val < j.val; omega
  have hj0 : j.val ≠ 0 := by omega
  let wi : ExtraWeight κ := .single (levelFamily j)
  let wj : ExtraWeight κ := .adjacent i j hij
  have hsubA (a : Table κ N.val) (k : Fin (height κ)) : A a k ⊆ internalPrimes a :=
    fun q hq => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_left _ hq⟩
  have hsubD (a : Table κ N.val) (k : Fin (height κ)) : D a k ⊆ internalPrimes a :=
    fun q hq => Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_union_right _ hq⟩
  have hwi (a : Table κ N.val) : wi.support B a = D a j := primes_levelFamily B a j
  have hwi' (a : Table κ N.val) : wi.eval B a = weight (D a j) := by
    change weight (primes B a (levelFamily j)) = _
    rw [primes_levelFamily]
  have hwj (a : Table κ N.val) : wj.support B a = D a i ∪ A a j := rfl
  have hsepD (a : Table κ N.val) {l k : Fin (height κ)} (hlk : l ≠ k) :
      Disjoint (D a l) (D a k) := by
    have hne' : levelFamily l ≠ levelFamily k := by
      intro h
      apply hlk
      unfold levelFamily at h
      split at h <;> split at h
      · exact Sum.inl.inj h
      · contradiction
      · contradiction
      · exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))
    simpa only [primes_levelFamily] using (hsep a).1 _ _ hne'
  have hsepA (a : Table κ N.val) {l k : Fin (height κ)} (hne' : levelFamily l ≠ Sum.inl k) :
      Disjoint (D a l) (A a k) := by
    have hs := (hsep a).1 _ _ hne'
    rw [primes_levelFamily] at hs
    exact hs
  have hi := transfer i wi (levelFamily j) none (by simp)
    (fun a => by
      rw [hwi']
      funext z
      change weight (D a j) z = familyWeight (primes B a (levelFamily j)) z * 1
      rw [samplingWeight_eq, primes_levelFamily, mul_one])
    (fun a => by simp [hwi, supports, primes_levelFamily])
    (fun a => hwi a ▸ hsubD a j) (by
      intro a s q hq
      rw [hwi] at hq
      refine coprime_levelStep s q (Finset.disjoint_left.mp (hsepD a hij'.ne.symm) hq) ?_
      intro r
      apply Finset.disjoint_left.mp (hsepA a ?_) hq
      simp [levelFamily, hj0])
  have hj := transfer j wj (levelFamily i) (some (.inl j)) (by
      simpa [ne_comm] using levelFamily_ne_tail hij')
    (fun a => by
      funext z
      change weight (D a i) z * weight (A a j) z =
        familyWeight (primes B a (levelFamily i)) z * familyWeight (A a j) z
      rw [samplingWeight_eq, primes_levelFamily, samplingWeight_eq])
    (fun a => by
      rw [hwj]
      change D a i ∪ A a j = primes B a (levelFamily i) ∪ A a j
      rw [primes_levelFamily])
    (fun a => Finset.union_subset (hsubD a i) (hsubA a j)) (by
      intro a s q hq
      rw [hwj, Finset.mem_union] at hq
      refine coprime_levelStep s q ?_ ?_
      · rcases hq with h | h
        · exact Finset.disjoint_left.mp (hsepD a hij'.ne) h
        · exact Finset.disjoint_right.mp (hsepA a (by simp [levelFamily, hj0])) h
      · intro r
        rcases hq with h | h
        · exact Finset.disjoint_left.mp (hsepA a (levelFamily_ne_tail (hij'.trans r.property))) h
        · exact Finset.disjoint_left.mp ((hsep a).1 (.inl j) (.inl r.val)
            (fun h => r.property.ne (Sum.inl.inj h))) h)
  calc
    _ ≤ tableAverage (fun a : Table κ N.val =>
        |levelGap d O a (ν m a) i (wi.eval B a) - levelGap d O a (ν m a) i (fun _ => 1)| +
        |levelGap d O a (ν m a) j (wj.eval B a) - levelGap d O a (ν m a) j (fun _ => 1)|) := by
      apply tableAverage_mono
      intro a
      rw [hwi']
      have he := hcross N rfl d O a (ν m a) (hν m a) i j hij
      change _ = levelGap d O a (ν m a) j (wj.eval B a) at he
      rw [he, abs_sub_comm (levelGap d O a (ν m a) j (wj.eval B a))
        (levelGap d O a (ν m a) j (fun _ => 1))]
      simpa only [add_comm] using abs_sub_le (levelGap d O a (ν m a) j (fun _ => 1))
        (levelGap d O a (ν m a) j (wj.eval B a)) (levelGap d O a (ν m a) i (fun _ => 1))
    _ ≤ bound m + bound m := by
      simp only [tableAverage, mul_add, Finset.sum_add_distrib]
      exact add_le_add hi hj

theorem final_conditional
    (hcpr : CodingFamilySamplingSpec.coprimeStatement.{u})
    (hpair : CodingFamilySamplingSpec.pairStatement.{u, u})
    (hrate : CodingFamilySamplingSpec.rateStatement) : finalStatement.{u} :=
  final_of_consecutive (consecutive_conditional hcpr hpair hrate)

end
end OrdinaryV89.CodingPropagation

universe v8_closure_f9b5977a861f4d36_u0
theorem _root_.«OrdinaryV89».«CodingPropagation».«consecutive» : _root_.«OrdinaryV89».«CodingPropagationSpec».«consecutiveStatement».{v8_closure_f9b5977a861f4d36_u0} :=
  @_root_.«OrdinaryV89».«CodingPropagation».«consecutive_conditional».{v8_closure_f9b5977a861f4d36_u0} (@_root_.«OrdinaryV89».«CodingFamilySampling».«coprime».{v8_closure_f9b5977a861f4d36_u0}) (@_root_.«OrdinaryV89».«CodingFamilySampling».«pairedSampling».{v8_closure_f9b5977a861f4d36_u0, v8_closure_f9b5977a861f4d36_u0}) (@_root_.«OrdinaryV89».«CodingFamilySampling».«rateTendsToZero»)
theorem _root_.«OrdinaryV89».«CodingPropagation».«coupling» : _root_.«OrdinaryV89».«CodingPropagationSpec».«couplingStatement».{v8_closure_f9b5977a861f4d36_u0} :=
  @_root_.«OrdinaryV89».«CodingPropagation».«coupling_conditional».{v8_closure_f9b5977a861f4d36_u0}
theorem _root_.«OrdinaryV89».«CodingPropagation».«final» : _root_.«OrdinaryV89».«CodingPropagationSpec».«finalStatement».{v8_closure_f9b5977a861f4d36_u0} :=
  @_root_.«OrdinaryV89».«CodingPropagation».«final_conditional».{v8_closure_f9b5977a861f4d36_u0} (@_root_.«OrdinaryV89».«CodingFamilySampling».«coprime».{v8_closure_f9b5977a861f4d36_u0}) (@_root_.«OrdinaryV89».«CodingFamilySampling».«pairedSampling».{v8_closure_f9b5977a861f4d36_u0, v8_closure_f9b5977a861f4d36_u0}) (@_root_.«OrdinaryV89».«CodingFamilySampling».«rateTendsToZero»)
theorem _root_.«OrdinaryV89».«CodingPropagation».«first» : _root_.«OrdinaryV89».«CodingPropagationSpec».«firstStatement».{v8_closure_f9b5977a861f4d36_u0} :=
  @_root_.«OrdinaryV89».«CodingPropagation».«first_conditional».{v8_closure_f9b5977a861f4d36_u0}
theorem _root_.«OrdinaryV89».«CodingPropagation».«intersection» : _root_.«OrdinaryV89».«CodingPropagationSpec».«intersectionStatement».{v8_closure_f9b5977a861f4d36_u0} :=
  @_root_.«OrdinaryV89».«CodingPropagation».«intersection_conditional».{v8_closure_f9b5977a861f4d36_u0}
theorem _root_.«OrdinaryV89».«CodingPropagation».«levelPhases» : _root_.«OrdinaryV89».«CodingPropagationSpec».«levelPhasesStatement».{v8_closure_f9b5977a861f4d36_u0} :=
  @_root_.«OrdinaryV89».«CodingPropagation».«levelPhases_conditional».{v8_closure_f9b5977a861f4d36_u0}
theorem _root_.«OrdinaryV89».«CodingPropagation».«sharing» : _root_.«OrdinaryV89».«CodingPropagationSpec».«sharingStatement».{v8_closure_f9b5977a861f4d36_u0} :=
  @_root_.«OrdinaryV89».«CodingPropagation».«sharing_conditional».{v8_closure_f9b5977a861f4d36_u0}
