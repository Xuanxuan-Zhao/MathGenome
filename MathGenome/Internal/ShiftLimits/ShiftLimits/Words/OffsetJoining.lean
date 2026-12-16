import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.OffsetJoining
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ShiftLimits

open OffsetJoiningSpec

noncomputable section

open private translate measurable_translate measurePreserving_translate letterEntropy_map
  letterEntropy_comp_le letterEntropy_pair_le letterEntropy_comp_eq from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
open private groupingClassEntropy_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound

private abbrev Offsets (m : ℕ → ℕ+) := ∀ j, Fin (m j : ℕ)

private def offsetMeasure (m : ℕ+) : Measure (Fin (m : ℕ)) :=
  uniformOn univ

private instance (m : ℕ+) : IsProbabilityMeasure (offsetMeasure m) := by
  let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  unfold offsetMeasure
  infer_instance

private theorem position_val (m : ℕ+) (r : Fin (m : ℕ)) (i : ℤ) :
    ((blockPosition m r i).val : ℤ) = (i + (r.val : ℤ)) % (m : ℕ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast m.ne_zero))

private theorem position_zero (m : ℕ+) (r : Fin (m : ℕ)) :
    blockPosition m r 0 = r := by
  apply Fin.ext
  have hr : (r.val : ℤ) < (m : ℕ) := by exact_mod_cast r.isLt
  have h := position_val m r 0
  rw [zero_add, Int.emod_eq_of_lt (by positivity) hr] at h
  exact_mod_cast h

private def cycleOffset (m : ℕ+) (r : Fin (m : ℕ)) := blockPosition m r 1

private theorem position_cycle (m : ℕ+) (r : Fin (m : ℕ)) (i : ℤ) :
    blockPosition m (cycleOffset m r) i = blockPosition m r (i + 1) := by
  apply Fin.ext
  have h : ((blockPosition m (cycleOffset m r) i).val : ℤ) =
      ((blockPosition m r (i + 1)).val : ℤ) := by
    rw [position_val, position_val, cycleOffset, position_val, Int.add_emod_emod, add_assoc]
  exact_mod_cast h

private theorem cycleOffset_map (m : ℕ+) :
    (offsetMeasure m).map (cycleOffset m) = offsetMeasure m := by
  have hinj : Function.Injective (cycleOffset m) := by
    intro r s hrs
    have h := congrArg (blockPosition m · (-1)) hrs
    simpa only [position_cycle, neg_add_cancel, position_zero] using h
  obtain hsurj := Finite.surjective_of_injective hinj
  apply Measure.ext_of_singleton
  intro r
  obtain ⟨s, rfl⟩ := hsurj r
  have hp : cycleOffset m ⁻¹' {cycleOffset m s} = {s} := by
    ext t
    exact hinj.eq_iff
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
    hp, offsetMeasure, uniformOn_univ, uniformOn_univ,
    Measure.count_singleton, Measure.count_singleton]

private theorem measurable_offsetPhase (m : ℕ+) (c : WordGrouping (m : ℕ)) :
    Measurable (fun ω : Path Circle × Fin (m : ℕ) => offsetPhase m c ω.1 ω.2) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_from_prod_countable_left
  intro r
  let p := blockPosition m r i
  change Measurable (fun x : Path Circle => c.val (fun t => x (i - (p.val : ℤ) + (t.val : ℤ))) p)
  exact (measurable_pi_apply p).comp (c.property.1.comp
    (measurable_pi_iff.mpr fun t => measurable_pi_apply (i - (p.val : ℤ) + (t.val : ℤ))))

private def joinedPath (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ))
    (ω : Path Circle × Offsets m) : Path (Circle × (ℕ → Circle)) :=
  fun i => (ω.1 i, fun j => offsetPhase (m j) (c j) ω.1 (ω.2 j) i)

private theorem measurable_joinedPath (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ)) :
    Measurable (joinedPath m c) := by
  refine measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun j => ?_)
  exact (measurable_pi_apply i).comp ((measurable_offsetPhase (m j) (c j)).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))

private theorem cycle_product_preserving (μ : ProcessLaw Circle) (hμ : Stationary μ)
    (m : ℕ → ℕ+) :
    MeasurePreserving (Prod.map shift (fun r : Offsets m => fun j => cycleOffset (m j) (r j)))
      (offsetExtension μ m : Measure (Path Circle × Offsets m)) (offsetExtension μ m) := by
  let η := Measure.infinitePi (fun j => offsetMeasure (m j))
  have ht : Measurable (fun r : Offsets m => fun j => cycleOffset (m j) (r j)) :=
    measurable_pi_iff.mpr fun j => (measurable_of_finite (cycleOffset (m j))).comp (measurable_pi_apply j)
  refine ⟨measurable_shift.prodMap ht, ?_⟩
  change Measure.map _ ((μ : Measure (Path Circle)).prod η) = (μ : Measure (Path Circle)).prod η
  rw [← Measure.map_prod_map _ _ measurable_shift ht,
    ((stationary_iff_measurePreserving μ).mp hμ).map_eq]
  congr 1
  unfold η
  rw [Measure.infinitePi_map_pi (fun j => offsetMeasure (m j)) (fun _ => measurable_of_finite _)]
  simp only [cycleOffset_map]

private theorem joint_stationary (μ : ProcessLaw Circle) (hμ : Stationary μ)
    (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ)) :
    Stationary (offsetJointLaw μ m c) := by
  apply (stationary_iff_measurePreserving _).2
  refine ⟨measurable_shift, ?_⟩
  change Measure.map shift (Measure.map (joinedPath m c) _) = Measure.map (joinedPath m c) _
  have ht := cycle_product_preserving μ hμ m
  rw [Measure.map_map measurable_shift (measurable_joinedPath m c)]
  have hcomm :
      shift ∘ joinedPath m c =
        joinedPath m c ∘ Prod.map shift (fun r : Offsets m => fun j => cycleOffset (m j) (r j)) := by
    funext ω i
    apply Prod.ext
    · rfl
    · funext j
      simp only [Function.comp_apply, ProcessSpec.shift, shift, joinedPath, Prod.map, offsetPhase,
        position_cycle]
      apply congrArg (fun w => (c j).val w (blockPosition (m j) (ω.2 j) (i + 1)))
      funext t
      apply congrArg ω.1
      ring
  rw [hcomm, ← Measure.map_map (measurable_joinedPath m c) ht.measurable, ht.map_eq]

private theorem joint_first (μ : ProcessLaw Circle) (m : ℕ → ℕ+)
    (c : ∀ j, WordGrouping (m j : ℕ)) :
    firstProcessMarginal (offsetJointLaw μ m c) = μ := by
  apply Subtype.ext
  change Measure.map _ (Measure.map (joinedPath m c) _) = _
  rw [Measure.map_map (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i).fst) (measurable_joinedPath m c)]
  exact measurePreserving_fst.map_eq

private theorem joint_phase (μ : ProcessLaw Circle) (m : ℕ → ℕ+)
    (c : ∀ j, WordGrouping (m j : ℕ)) (j : ℕ) :
    (offsetJointLaw μ m c).map (fun x i => (x i).2 j) = offsetPhaseLaw μ m c j := by
  apply Subtype.ext
  exact Measure.map_map (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply i).snd) (measurable_joinedPath m c)

private theorem phase_stationary (μ : ProcessLaw Circle) (hμ : Stationary μ) (m : ℕ → ℕ+)
    (c : ∀ j, WordGrouping (m j : ℕ)) (j : ℕ) : Stationary (offsetPhaseLaw μ m c j) :=
  (joint_phase μ m c j) ▸ stationary_symbolCoding (joint_stationary μ hμ m c)
    ((measurable_pi_apply j).comp measurable_snd)

private def singleExtension (μ : ProcessLaw Circle) (m : ℕ+) :
    ProbabilityMeasure (Path Circle × Fin (m : ℕ)) :=
  ⟨(μ : Measure (Path Circle)).prod (offsetMeasure m), inferInstance⟩

private theorem extension_eval (μ : ProcessLaw Circle) (m : ℕ → ℕ+) (j : ℕ) :
    MeasurePreserving (fun ω : Path Circle × Offsets m => (ω.1, ω.2 j))
      (offsetExtension μ m : Measure (Path Circle × Offsets m)) (singleExtension μ (m j)) := by
  refine ⟨measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd), ?_⟩
  change Measure.map (Prod.map id (fun r : Offsets m => r j))
      ((μ : Measure (Path Circle)).prod (Measure.infinitePi fun j => offsetMeasure (m j))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply j), Measure.map_id,
    Measure.infinitePi_map_eval]
  rfl

private theorem offsetPhaseLaw_eq (μ : ProcessLaw Circle) (m : ℕ → ℕ+)
    (c : ∀ j, WordGrouping (m j : ℕ)) (j : ℕ) :
    offsetPhaseLaw μ m c j =
      (singleExtension μ (m j)).map (fun ω => offsetPhase (m j) (c j) ω.1 ω.2) := by
  apply Subtype.ext
  change Measure.map _ _ = Measure.map (fun ω => offsetPhase (m j) (c j) ω.1 ω.2)
    (singleExtension μ (m j) : Measure (Path Circle × Fin (m j : ℕ)))
  rw [← (extension_eval μ m j).map_eq,
    Measure.map_map (measurable_offsetPhase _ _) (extension_eval μ m j).measurable]
  rfl

private def translatedByOffset (m : ℕ+) (a : Fin (m : ℕ) → ℤ)
    (ω : Path Circle × Fin (m : ℕ)) : Path Circle × Fin (m : ℕ) :=
  (translate (a ω.2) ω.1, ω.2)

private theorem translatedByOffset_preserving (μ : ProcessLaw Circle) (hμ : Stationary μ)
    (m : ℕ+) (a : Fin (m : ℕ) → ℤ) :
    MeasurePreserving (translatedByOffset m a)
      (singleExtension μ m : Measure (Path Circle × Fin (m : ℕ))) (singleExtension μ m) := by
  have ht : Measurable (translatedByOffset m a) := by
    apply measurable_from_prod_countable_left
    intro r
    exact (measurable_translate (a r)).prodMk (measurable_const (a := r))
  refine ⟨ht, Measure.ext fun s hs => ?_⟩
  change Measure.map _ ((μ : Measure (Path Circle)).prod (offsetMeasure m)) s =
    ((μ : Measure (Path Circle)).prod (offsetMeasure m)) s
  rw [Measure.map_apply ht hs, Measure.prod_apply_symm (ht hs), Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro r
  exact (measurePreserving_translate μ hμ (a r)).measure_preimage
    ((measurable_id.prodMk measurable_const) hs).nullMeasurableSet

private theorem residualLaw_eq_pooled (μ : ProcessLaw Circle) (hμ : Stationary μ)
    (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ)) (j : ℕ)
    [NeZero (m j : ℕ)] :
    offsetResidualLaw μ m c j = pooledResidual (groupingJointLaw (wordLaw (m j : ℕ) μ) (c j)) := by
  let n := m j
  let f : CircleWord (n : ℕ) → CircleWord (n : ℕ) × CircleWord (n : ℕ) :=
    fun w => (w, (c j).val w)
  have hf : Measurable f := measurable_id.prodMk (c j).property.1
  let g : (CircleWord (n : ℕ) × CircleWord (n : ℕ)) × Fin (n : ℕ) → Circle :=
    fun z => z.1.1 z.2 * (z.1.2 z.2)⁻¹
  have hg : Measurable g := measurable_groupingResidual (n : ℕ)
  let k := Prod.map (f ∘ word (n : ℕ)) (id : Fin (n : ℕ) → Fin (n : ℕ))
  have hk : Measurable k := (hf.comp (measurable_word _)).prodMap measurable_id
  have ht := translatedByOffset_preserving μ hμ n (fun r => -(r.val : ℤ))
  have he := extension_eval μ m j
  apply Subtype.ext
  change Measure.map _ _ = Measure.map g
    ((Measure.map f (Measure.map (word (n : ℕ)) (μ : Measure (Path Circle)))).prod (offsetMeasure n))
  rw [Measure.map_map hf (measurable_word _), ← (Measure.map_id (μ := offsetMeasure n)),
    Measure.map_prod_map _ _ (hf.comp (measurable_word _)) measurable_id,
    Measure.map_map hg hk]
  change _ = Measure.map (g ∘ k) (singleExtension μ n : Measure (Path Circle × Fin (n : ℕ)))
  rw [← ht.map_eq,
    Measure.map_map (hg.comp hk) ht.measurable, ← he.map_eq,
    Measure.map_map ((hg.comp hk).comp ht.measurable) he.measurable]
  congr 1
  funext ω
  simp only [Function.comp_apply, g, k, f, translatedByOffset, Prod.map, id_eq,
    offsetPhase, position_zero, zero_sub]
  change ω.1 0 * _ = ω.1 ((ω.2 j).val + -( (ω.2 j).val : ℤ)) * _
  rw [add_neg_cancel]
  congr 2
  apply congrArg (fun w => (c j).val w (ω.2 j))
  funext t
  exact congrArg ω.1 (add_comm _ _)


open private letterEntropyBits_sum from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity

private theorem classEntropy_eq_labels {m : ℕ} (W : ProbabilityMeasure (CircleWord m))
    (c : WordGrouping m) :
    letI : Fintype (range c.val) := c.property.2.fintype
    letterEntropyBits (W : Measure (CircleWord m)) (rangeFactorization c.val) =
      groupingClassEntropy (groupingJointLaw W c) := by
  classical
  let s := c.property.2.toFinset
  let e : range c.val ≃ {a // a ∈ s} :=
    Equiv.subtypeEquivRight (fun a => c.property.2.mem_toFinset.symm)
  have hs : ((groupingJointLaw W c).map Prod.snd : Measure (CircleWord m))
      (s : Set (CircleWord m)) = 1 := by
    rw [Set.Finite.coe_toFinset]
    change (Measure.map Prod.snd (Measure.map (fun w => (w, c.val w)) (W : Measure _))) _ = _
    have hg : Measurable (fun w => (w, c.val w)) := measurable_id.prodMk c.property.1
    rw [Measure.map_map measurable_snd hg]
    change Measure.map c.val (W : Measure _) _ = _
    rw [Measure.map_apply c.property.1 c.property.2.measurableSet]
    rw [show c.val ⁻¹' range c.val = univ from eq_univ_of_forall mem_range_self, measure_univ]
  let : Fintype (range c.val) := c.property.2.fintype
  refine (letterEntropyBits_sum W (rangeFactorization c.val)).trans ?_
  rw [groupingClassEntropy_eq_sum _ s hs]
  congr 1
  let F : CircleWord m → ℝ := fun a =>
    Real.negMulLog (((groupingJointLaw W c).map Prod.snd : Measure (CircleWord m)).real {a})
  calc
    _ = ∑ a : range c.val, F a.val := by
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      change (W : Measure (CircleWord m)).real _ = (Measure.map Prod.snd
        (Measure.map (fun w => (w, c.val w)) (W : Measure (CircleWord m)))).real _
      have hg : Measurable (fun w => (w, c.val w)) := measurable_id.prodMk c.property.1
      rw [measureReal_def, measureReal_def, Measure.map_map measurable_snd hg,
        Measure.map_apply (measurable_snd.comp hg) (measurableSet_singleton _)]
      apply congrArg ENNReal.toReal
      apply congrArg (W : Measure (CircleWord m))
      ext w
      simp [rangeFactorization, ← Subtype.val_inj]
    _ = ∑ a : {a // a ∈ s}, F a.val := e.sum_comp (fun a => F a.val)
    _ = _ := Finset.sum_attach s F

private theorem letterEntropy_tuple_le {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (P : ProbabilityMeasure Ω) :
    ∀ {n : ℕ} {B : Ω → Fin n → A}, Measurable B →
      letterEntropyBits (P : Measure Ω) B ≤ ∑ i, letterEntropyBits (P : Measure Ω) (fun ω => B ω i) := by
  classical
  intro n
  induction n with
  | zero =>
    intro B hB
    have h := (letterEntropyRangeBound (P : Measure Ω) hB).2
    have hr : (range B).ncard = 1 := by
      obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure (P : Measure Ω)
      rw [show range B = {B ω} from by
        ext a
        simp only [mem_range, mem_singleton_iff]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨ω, Subsingleton.elim _ _⟩⟩]
      simp
    simpa [hr] using h
  | succ n ih =>
    intro B hB
    let D : A × (Fin n → A) → Fin (n + 1) → A := fun z => Fin.cons z.1 z.2
    let head : Ω → A := fun ω => B ω 0
    let tail : Ω → Fin n → A := fun ω => Fin.tail (B ω)
    have hh : Measurable head := (measurable_pi_apply _).comp hB
    have ht : Measurable tail := measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).comp hB
    have he : D ∘ (fun ω => (head ω, tail ω)) = B := funext fun ω => Fin.cons_self_tail (B ω)
    calc
      letterEntropyBits (P : Measure Ω) B ≤
          letterEntropyBits (P : Measure Ω) (fun ω => (head ω, tail ω)) :=
        he ▸ letterEntropy_comp_le _ (hh.prodMk ht) D
      _ ≤ letterEntropyBits (P : Measure Ω) head + letterEntropyBits (P : Measure Ω) tail :=
        letterEntropy_pair_le _ hh ht
      _ ≤ _ := by
        rw [Fin.sum_univ_succ]
        exact add_le_add_right (ih ht) _

private theorem rate_offsetPhase (μ : ProcessLaw Circle) (hμ : Stationary μ)
    (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ)) (j : ℕ) :
    processEntropy (offsetPhaseLaw μ m c j) ≤
      ENNReal.ofReal (groupingClassEntropy (groupingJointLaw (wordLaw (m j : ℕ) μ) (c j)) /
        ((m j : ℕ) : ℝ)) := by
  classical
  let M := m j
  let d := c j
  let W := wordLaw (M : ℕ) μ
  let S := singleExtension μ M
  let Y : Path Circle × Fin (M : ℕ) → Path Circle := fun ω => offsetPhase M d ω.1 ω.2
  let H := groupingClassEntropy (groupingJointLaw W d)
  let R := letterEntropyBits (S : Measure _) (Prod.snd : Path Circle × Fin (M : ℕ) → Fin (M : ℕ))
  let : Fintype (range d.val) := d.property.2.fintype
  have hM : 0 < ((M : ℕ) : ℝ) := by exact_mod_cast M.pos
  change processEntropy _ ≤ ENNReal.ofReal (H / ((M : ℕ) : ℝ))
  unfold processEntropy EntropySpec.processEntropy
  apply iSup_le
  intro b
  apply iSup_le
  intro Q
  apply ENNReal.ofReal_le_ofReal
  let ρ := (offsetPhaseLaw μ m c j).map (symbolCoding Q.val)
  change entropyRate ρ ≤ _
  have hρ : Stationary ρ := stationary_symbolCoding (phase_stationary μ hμ m c j) Q.property
  have hmap : MeasurePreserving (symbolCoding Q.val ∘ Y) (S : Measure _) (ρ : Measure (Path (Fin (b : ℕ)))) := by
    refine ⟨(measurable_symbolCoding Q.property).comp (measurable_offsetPhase M d), ?_⟩
    exact (Measure.map_map (measurable_symbolCoding Q.property) (measurable_offsetPhase M d)).symm.trans
      (congrArg (fun u : ProcessLaw Circle => Measure.map (symbolCoding Q.val) (u : Measure _))
        (offsetPhaseLaw_eq μ m c j).symm)
  have hlabel (a : ℕ) :
      MeasurePreserving (fun ω : Path Circle × Fin (M : ℕ) =>
        word (M : ℕ) (translate ((a : ℤ) * (M : ℕ) - (ω.2.val : ℤ)) ω.1))
        (S : Measure _) (W : Measure _) := by
    have hword : MeasurePreserving (word (M : ℕ)) (μ : Measure (Path Circle)) (W : Measure _) :=
      ⟨measurable_word _, rfl⟩
    exact hword.comp (measurePreserving_fst.comp
      (translatedByOffset_preserving μ hμ M (fun r => (a : ℤ) * (M : ℕ) - (r.val : ℤ))))
  have hC : Measurable (rangeFactorization d.val) := d.property.1.subtype_mk
  have hbound (k : ℕ) :
      letterEntropyBits (ρ : Measure (Path (Fin (b : ℕ)))) (word (k * (M : ℕ))) ≤ R + ((k : ℝ) + 1) * H := by
    let N := k * (M : ℕ)
    let B : Path Circle × Fin (M : ℕ) → Fin (k + 1) → range d.val := fun ω a =>
      rangeFactorization d.val (word (M : ℕ)
        (translate ((a.val : ℤ) * (M : ℕ) - (ω.2.val : ℤ)) ω.1))
    have hB : Measurable B := measurable_pi_iff.mpr fun a => hC.comp (hlabel a.val).measurable
    let blockIndex (r : Fin (M : ℕ)) (i : Fin N) : Fin (k + 1) :=
      ⟨(i.val + r.val) / (M : ℕ), (Nat.div_lt_iff_lt_mul M.pos).2 (by
        have hi := i.isLt
        have hr := r.isLt
        simp only [N] at hi
        rw [Nat.add_mul, one_mul]
        omega)⟩
    let decode : Fin (M : ℕ) × (Fin (k + 1) → range d.val) → Fin N → Fin (b : ℕ) :=
      fun z i => Q.val ((z.2 (blockIndex z.1 i)).val (blockPosition M z.1 (i.val : ℤ)))
    have hc : word N ∘ (symbolCoding Q.val ∘ Y) = decode ∘ (fun ω => (ω.2, B ω)) := by
      funext ω i
      change Q.val (offsetPhase M d ω.1 ω.2 (i.val : ℤ)) =
        Q.val ((B ω (blockIndex ω.2 i)).val (blockPosition M ω.2 (i.val : ℤ)))
      apply congrArg Q.val
      dsimp only [offsetPhase, B, rangeFactorization]
      apply congrArg (fun w => d.val w (blockPosition M ω.2 (i.val : ℤ)))
      funext t
      change ω.1 ((i.val : ℤ) - ((blockPosition M ω.2 (i.val : ℤ)).val : ℤ) + (t.val : ℤ)) =
        ω.1 ((t.val : ℤ) + ((blockIndex ω.2 i).val * (M : ℕ) - (ω.2.val : ℤ)))
      apply congrArg ω.1
      have h := Int.ediv_mul_add_emod ((i.val : ℤ) + (ω.2.val : ℤ)) (M : ℕ)
      rw [position_val]
      change (i.val : ℤ) - ((i.val : ℤ) + (ω.2.val : ℤ)) % (M : ℕ) + (t.val : ℤ) =
        (t.val : ℤ) + ((((i.val + ω.2.val) / (M : ℕ) : ℕ) : ℤ) * (M : ℕ) - (ω.2.val : ℤ))
      rw [Int.natCast_ediv, Int.natCast_add]
      omega
    rw [← letterEntropy_map hmap (measurable_word N), hc]
    calc
      _ ≤ letterEntropyBits (S : Measure _) (fun ω => (ω.2, B ω)) :=
        letterEntropy_comp_le _ (measurable_snd.prodMk hB) decode
      _ ≤ R + letterEntropyBits (S : Measure _) B := letterEntropy_pair_le _ measurable_snd hB
      _ ≤ R + ((k : ℝ) + 1) * H := by
        apply add_le_add_right
        refine (letterEntropy_tuple_le S hB).trans_eq ?_
        have hBterm (a : Fin (k + 1)) : letterEntropyBits (S : Measure _) (fun ω => B ω a) = H :=
          (letterEntropy_map (hlabel a.val) hC).trans (classEntropy_eq_labels W d)
        simp only [hBterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hl := (entropyRateTendsto ρ hρ).comp (show Tendsto (fun k : ℕ => k * (M : ℕ)) atTop atTop from
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k M.pos) tendsto_id)
  have hu : Tendsto (fun k : ℕ => (R + H) / ((k : ℝ) * ((M : ℕ) : ℝ)) + H / ((M : ℕ) : ℝ))
      atTop (𝓝 (H / ((M : ℕ) : ℝ))) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hM)).add_const
        (H / ((M : ℕ) : ℝ))
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  change letterEntropyBits (ρ : Measure (Path (Fin (b : ℕ)))) (word (k * (M : ℕ))) / ((k * (M : ℕ) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  calc
    _ ≤ (R + ((k : ℝ) + 1) * H) / ((k : ℝ) * ((M : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right (hbound k) (by positivity)
    _ = _ := by field_simp; ring

/-- Independent offset tilings of a stationary circle process give a single
stationary joining, with controlled phase entropy and the prescribed residual law. -/
theorem offsetJoining : offsetJoiningStatement := by
  intro μ hμ m c
  refine ⟨joint_stationary μ hμ m c, joint_first μ m c, fun j => ?_⟩
  exact ⟨joint_phase μ m c j, rate_offsetPhase μ hμ m c j, residualLaw_eq_pooled μ hμ m c j⟩


open private arcWordEntropy_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound

private def constantGrouping (n : ℕ) : WordGrouping n :=
  ⟨fun _ => 1, measurable_const, by simp⟩

private theorem constantGrouping_entropy {n : ℕ} (W : ProbabilityMeasure (CircleWord n)) :
    groupingClassEntropy (groupingJointLaw W (constantGrouping n)) = 0 := by
  let g : CircleWord n → CircleWord n × CircleWord n := fun w => (w, 1)
  have hg : Measurable g := measurable_id.prodMk measurable_const
  have hmass : ((groupingJointLaw W (constantGrouping n)).map Prod.snd :
      Measure (CircleWord n)) {1} = 1 := by
    change (Measure.map Prod.snd (Measure.map g (W : Measure (CircleWord n)))) {1} = 1
    rw [Measure.map_map measurable_snd hg, Measure.map_apply (measurable_snd.comp hg)
      (measurableSet_singleton _)]
    simp [g, Function.comp_def]
  rw [groupingClassEntropy_eq_sum _ {1} (by simpa using hmass)]
  rw [Finset.sum_singleton]
  have hr : ((groupingJointLaw W (constantGrouping n)).map Prod.snd :
      Measure (CircleWord n)).real {1} = 1 := by rw [measureReal_def, hmass, ENNReal.toReal_one]
  rw [hr, Real.negMulLog_one, zero_div]

private theorem select_groupings (α coefficient : ℝ) (hα : IsArcLength α)
    (hcoef : 1 < coefficient) (μ : ProcessLaw Circle)
    (hgap : liminf (fun n : ℕ+ => letI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
        groupingGap α coefficient (wordLaw (n : ℕ) μ) / ((n : ℕ) : ℝ)) atTop = 0) :
    ∃ (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ)),
      StrictMono m ∧ Tendsto m atTop atTop ∧
      Tendsto (fun j => letI : NeZero (m j : ℕ) := ⟨(m j).ne_zero⟩
        (groupingCost α coefficient (groupingJointLaw (wordLaw (m j : ℕ) μ) (c j)) -
          arcBlockEntropy α μ (m j : ℕ)) / ((m j : ℕ) : ℝ)) atTop (𝓝 0) := by
  let d (n : ℕ+) : ℝ := letI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    groupingGap α coefficient (wordLaw (n : ℕ) μ) / ((n : ℕ) : ℝ)
  have hd₀ (n : ℕ+) : 0 ≤ d n := by
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    exact div_nonneg (groupingGapBounds α coefficient hα hcoef _).1 (by positivity)
  have hd₁ (n : ℕ+) : d n ≤ 1 := by
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let W := wordLaw (n : ℕ) μ
    let Γ := groupingJointLaw W (constantGrouping (n : ℕ))
    have hF : arcEntropy α (pooledResidual Γ) ≤ 1 := by
      have h := (arcEntropyRate_bounds α hα (iid (pooledResidual Γ)) (stationary_iid _)).2.2
      change arcEntropy α (marginal 0 (iid (pooledResidual Γ))) ≤ 1 at h
      rwa [marginal_iid] at h
    have h := (groupingGapBounds α coefficient hα hcoef W).2
    change groupingInfimum α coefficient W ≤ groupingCost α coefficient Γ at h
    change groupingGap α coefficient W / _ ≤ _
    have hn : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    rw [div_le_iff₀ hn, one_mul]
    change groupingInfimum α coefficient W - arcWordEntropy α W ≤ _
    change _ ≤ coefficient * groupingClassEntropy Γ + ((n : ℕ) : ℝ) *
      arcEntropy α (pooledResidual Γ) at h
    rw [show groupingClassEntropy Γ = 0 from constantGrouping_entropy W, mul_zero, zero_add] at h
    linarith [arcWordEntropy_nonneg hα W, mul_le_mul_of_nonneg_left hF hn.le]
  obtain ⟨u, hu, huTop⟩ := exists_seq_tendsto_liminf (f := (atTop : Filter ℕ+)) (u := d)
    (isCoboundedUnder_ge_of_le atTop hd₁)
    (show IsBoundedUnder (· ≥ ·) atTop d from isBoundedUnder_of ⟨0, hd₀⟩)
  change liminf d atTop = 0 at hgap
  rw [hgap] at hu
  obtain ⟨φ, hφ, hmNat⟩ := strictMono_subseq_of_tendsto_atTop
    (tendsto_PNat_val_atTop_atTop.comp huTop)
  have hm : StrictMono (u ∘ φ) := fun a b hab => hmNat hab
  let m := u ∘ φ
  have hmTop : Tendsto m atTop atTop := huTop.comp hφ.tendsto_atTop
  have hdm : Tendsto (fun j => d (m j)) atTop (𝓝 0) := hu.comp hφ.tendsto_atTop
  have hchoose (j : ℕ) : ∃ c : WordGrouping (m j : ℕ),
      letI : NeZero (m j : ℕ) := ⟨(m j).ne_zero⟩
      groupingCost α coefficient (groupingJointLaw (wordLaw (m j : ℕ) μ) c) <
        groupingInfimum α coefficient (wordLaw (m j : ℕ) μ) + 1 := by
    let : NeZero (m j : ℕ) := ⟨(m j).ne_zero⟩
    let : Nonempty (WordGrouping (m j : ℕ)) := ⟨constantGrouping _⟩
    exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ zero_lt_one)
  choose c hc using hchoose
  refine ⟨m, c, hm, hmTop, ?_⟩
  have hinv : Tendsto (fun j => (1 : ℝ) / ((m j : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_PNat_val_atTop_atTop.comp hmTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ))
    (h := fun j => d (m j) + 1 / ((m j : ℕ) : ℝ)) tendsto_const_nhds
    (by simpa only [add_zero] using hdm.add hinv)
  all_goals
    intro j
    let : NeZero (m j : ℕ) := ⟨(m j).ne_zero⟩
    let W := wordLaw (m j : ℕ) μ
    let Γ : RandomizedGrouping W := ⟨_, groupingJointLaw_admissible W (c j)⟩
    have hcost := groupingCostSubWordEntropy α coefficient hα W Γ
    have hn : 0 < ((m j : ℕ) : ℝ) := by exact_mod_cast (m j).pos
  · exact div_nonneg ((mul_nonneg (sub_nonneg.mpr hcoef.le)
      (groupingClassEntropy_nonneg W Γ)).trans hcost) hn.le
  · have hh := hc j
    change _ ≤ (groupingInfimum α coefficient W - arcWordEntropy α W) / _ + _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hn.le
    change groupingCost α coefficient Γ.val - arcWordEntropy α W ≤ _
    linarith

/-- A vanishing lower limit of normalized word gaps yields near-optimal
groupings on one common stationary extension and a limiting residual law. -/
theorem offsetJoiningOfGap : offsetJoiningOfGapStatement := by
  classical
  intro α coefficient hα hcoef μ hμ hgap
  obtain ⟨m, c, hm, hmTop, hcost⟩ := select_groupings α coefficient hα hcoef μ hgap
  let (j : ℕ) : NeZero (m j : ℕ) := ⟨(m j).ne_zero⟩
  let Γ (j : ℕ) : RandomizedGrouping (wordLaw (m j : ℕ) μ) :=
    ⟨_, groupingJointLaw_admissible _ (c j)⟩
  let E (j : ℕ) := (groupingCost α coefficient (Γ j).val - arcBlockEntropy α μ (m j : ℕ)) /
    ((m j : ℕ) : ℝ)
  let H (j : ℕ) := groupingClassEntropy (Γ j).val / ((m j : ℕ) : ℝ)
  let νs (j : ℕ) := pooledResidual (Γ j).val
  have hH : Tendsto H atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ))
      (h := fun j => E j / (coefficient - 1)) tendsto_const_nhds
      (by simpa only [zero_div] using hcost.div_const (coefficient - 1))
    · intro j
      exact div_nonneg (groupingClassEntropy_nonneg _ (Γ j)) (by positivity)
    · intro j
      have hn : 0 < ((m j : ℕ) : ℝ) := by exact_mod_cast (m j).pos
      apply (le_div_iff₀ (sub_pos.mpr hcoef)).2
      change groupingClassEntropy (Γ j).val / _ * _ ≤ E j
      rw [div_mul_eq_mul_div, mul_comm (groupingClassEntropy (Γ j).val)]
      exact div_le_div_of_nonneg_right (groupingCostSubWordEntropy α coefficient hα _ (Γ j)) hn.le
  have hJ := (arcBlockEntropy_limit α hα μ hμ).comp (tendsto_PNat_val_atTop_atTop.comp hmTop)
  have hF : Tendsto (fun j => arcEntropy α (νs j)) atTop (𝓝 (arcEntropyRate α μ)) := by
    have ht := (hJ.add hcost).sub (hH.const_mul coefficient)
    simp only [add_zero, mul_zero, sub_zero] at ht
    refine ht.congr fun j => ?_
    have hn : ((m j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (m j).ne_zero
    change arcBlockEntropy α μ (m j : ℕ) / ((m j : ℕ) : ℝ) + E j - coefficient * H j = _
    dsimp only [E, H, νs, groupingCost, GroupingSpec.groupingCost]
    field_simp
    ring
  obtain ⟨ν, φ, hφ, hν⟩ := SeqCompactSpace.tendsto_subseq νs
  let m' := m ∘ φ
  let c' (j : ℕ) : WordGrouping (m' j : ℕ) := c (φ j)
  have hres : offsetResidualLaw μ m' c' = νs ∘ φ := by
    funext j
    let : NeZero (m' j : ℕ) := ⟨(m' j).ne_zero⟩
    exact residualLaw_eq_pooled μ hμ m' c' j
  refine ⟨m', c', ν, hm.comp hφ, hmTop.comp hφ.tendsto_atTop, hcost.comp hφ.tendsto_atTop,
    hH.comp hφ.tendsto_atTop, ?_, ?_, by rw [hres]; exact hν, ?_⟩
  · have ht : Tendsto (fun j => ENNReal.ofReal (H (φ j))) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp (hH.comp hφ.tendsto_atTop)
    rw [ENNReal.ofReal_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ≥0∞))
      (h := fun j => ENNReal.ofReal (H (φ j))) tendsto_const_nhds ht
    · exact fun _ => bot_le
    · exact rate_offsetPhase μ hμ m' c'
  · rw [hres]
    exact hF.comp hφ.tendsto_atTop
  · exact tendsto_nhds_unique
      (((continuous_arc_entropy α hα).tendsto ν).comp hν) (hF.comp hφ.tendsto_atTop)

end

end ShiftLimits
