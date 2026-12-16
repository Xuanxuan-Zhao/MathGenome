import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.EntropyEquality
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.IidJoining
import Mathlib.Probability.Independence.InfinitePi

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ShiftLimits

open IidJoiningSpec
open private stationary_map_of_semiconj from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Entropy
open private letterEntropy_map letterEntropy_pair_eq translate measurePreserving_translate
  entropyRate_symbolCoding_injective blockEntropy_nonneg from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

noncomputable section

private theorem mutualInformation_map {Ω Ξ A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    {m : Measure Ω} {n : Measure Ξ} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {f : Ω → Ξ} (hf : MeasurePreserving f m n) {X : Ξ → A} {Y : Ξ → B}
    (hX : Measurable X) (hY : Measurable Y) :
    mutualInformationBits m (X ∘ f) (Y ∘ f) = mutualInformationBits n X Y := by
  have h₁ := letterEntropy_pair_eq m (hY.comp hf.measurable) (hX.comp hf.measurable)
  have h₂ := letterEntropy_pair_eq n hY hX
  change letterEntropyBits m ((fun x => (Y x, X x)) ∘ f) = _ at h₁
  rw [letterEntropy_map hf (hY.prodMk hX), letterEntropy_map hf hY] at h₁
  unfold mutualInformationBits EntropySpec.mutualInformationBits
  change letterEntropyBits m (X ∘ f) - conditionalEntropyGivenBits m (X ∘ f) (Y ∘ f) =
    letterEntropyBits n X - conditionalEntropyGivenBits n X Y
  rw [letterEntropy_map hf hX]
  linarith

private def firstPath {E F : Type*} (x : Path (E × F)) : Path E := fun i => (x i).1

private def secondPath {E F : Type*} (x : Path (E × F)) : Path F := fun i => (x i).2

private theorem measurable_firstPath {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] :
    Measurable (firstPath : Path (E × F) → Path E) :=
  measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)

private theorem measurable_secondPath {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] :
    Measurable (secondPath : Path (E × F) → Path F) :=
  measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)

private def codedWindow {Ω E A : Type*} (P : Ω → Path E) (Q : E → A)
    (a : ℤ) (n : ℕ) (x : Ω) (i : Fin n) : A :=
  Q (P x (a + (i : ℕ)))

private theorem codedWindow_zero {Ω E A : Type*} (P : Ω → Path E) (Q : E → A) (n : ℕ) :
    codedWindow P Q 0 n = fun x (i : Fin n) => Q (P x (i : ℕ)) := by
  funext x i
  simp [codedWindow]

private theorem measurable_codedWindow {Ω E A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    {P : Ω → Path E} {Q : E → A} (hP : Measurable P) (hQ : Measurable Q)
    (a : ℤ) (n : ℕ) : Measurable (codedWindow P Q a n) :=
  measurable_pi_iff.mpr fun i => hQ.comp ((measurable_pi_apply (a + (i : ℕ))).comp hP)

private theorem codedWindow_translate_comp {E F A : Type*}
    (P : Path E → Path F) (hP : ∀ a x, P (translate a x) = translate a (P x))
    (Q : F → A) (a : ℤ) (n : ℕ) :
    codedWindow P Q a n = codedWindow P Q 0 n ∘ translate a := by
  funext x i
  change Q (P x (a + (i : ℕ))) = Q (P (translate a x) (0 + (i : ℕ)))
  rw [hP, zero_add]
  change Q (P x (a + (i : ℕ))) = Q (P x ((i : ℕ) + a))
  rw [add_comm a]

private theorem iid_codedBlocks {Ω E A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    {m : Measure Ω} [IsProbabilityMeasure m] {P : Ω → Path E} {ν : ProbabilityMeasure E}
    (hP : Measurable P) (hlaw : m.map P = ((iid ν : ProcessLaw E) : Measure (Path E)))
    {Q : E → A} (hQ : Measurable Q) (q ℓ : ℕ) :
    iIndepFun (fun b : Fin q => codedWindow P Q (↑(ℓ * (b : ℕ))) ℓ) m := by
  let index : Fin q × Fin ℓ → ℤ := fun p => ((finProdFinEquiv p : Fin (q * ℓ)) : ℕ)
  have hindex : Function.Injective index := fun _ _ h =>
    finProdFinEquiv.injective (Fin.ext (Int.ofNat.inj h))
  let η : Measure A := (ν : Measure E).map Q
  let : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).2 inferInstance
  have hf : Measurable (fun x : Ω => fun p => Q (P x (index p))) :=
    measurable_pi_iff.mpr fun _ => hQ.comp ((measurable_pi_apply _).comp hP)
  have hflat : m.map (fun x : Ω => fun p => Q (P x (index p))) =
      Measure.infinitePi (fun _ : Fin q × Fin ℓ => η) := by
    let select : Path E → (Fin q × Fin ℓ → E) := fun x p => x (index p)
    have hs : Measurable select := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    let code : (Fin q × Fin ℓ → E) → (Fin q × Fin ℓ → A) := fun w p => Q (w p)
    have hcode : Measurable code := measurable_pi_iff.mpr fun p => hQ.comp (measurable_pi_apply p)
    change m.map (code ∘ select ∘ P) = _
    rw [← Measure.map_map hcode (hs.comp hP), ← Measure.map_map hs hP, hlaw]
    change (Measure.map select (Measure.infinitePi (fun _ : ℤ => (ν : Measure E)))).map
      (fun w p => Q (w p)) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj hindex]
    exact Measure.infinitePi_map_pi _ (fun _ => hQ)
  let curry := MeasurableEquiv.curry (Fin q) (Fin ℓ) A
  have hcurry : (Measure.infinitePi (fun _ : Fin q × Fin ℓ => η)).map curry =
      Measure.infinitePi (fun _ : Fin q => Measure.infinitePi (fun _ : Fin ℓ => η)) :=
    Measure.infinitePi_map_curry (fun _ _ => η)
  let W := fun b : Fin q => codedWindow P Q (↑(ℓ * (b : ℕ))) ℓ
  have hW : ∀ b, Measurable (W b) := fun _ => measurable_codedWindow hP hQ _ _
  have hnested : m.map (fun x b => W b x) =
      Measure.infinitePi (fun _ : Fin q => Measure.infinitePi (fun _ : Fin ℓ => η)) := by
    rw [← hcurry, ← hflat, Measure.map_map curry.measurable hf]
    congr 1
    funext x b i
    change Q (P x ((↑(ℓ * (b : ℕ)) : ℤ) + (i : ℕ))) =
      Q (P x (↑((i : ℕ) + ℓ * (b : ℕ)) : ℤ))
    rw [Nat.cast_add, add_comm (↑(ℓ * (b : ℕ)) : ℤ)]
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hW).2
  rw [hnested]
  congr 1
  funext b
  have h := congrArg (Measure.map (fun w : Fin q → Fin ℓ → A => w b)) hnested
  rw [Measure.infinitePi_map_eval, Measure.map_map (measurable_pi_apply b)
    (measurable_pi_iff.mpr hW)] at h
  exact h.symm

/-- Repeating a block of the iid coordinate gives a linear lower bound on mutual information. -/
theorem blockInformationBounds : blockInformationBoundsStatement := by
  intro E F A B _ _ _ _ _ _ _ _ μ ν ρ hjoin Q R hQ hR q ℓ _ _
  dsimp
  let m := (μ : Measure (Path (E × F)))
  let X := fun b : Fin q => codedWindow (firstPath (E := E) (F := F)) Q (↑(ℓ * (b : ℕ))) ℓ
  let Y := fun b : Fin q => codedWindow (secondPath (E := E) (F := F)) R (↑(ℓ * (b : ℕ))) ℓ
  let X₀ := codedWindow (firstPath (E := E) (F := F)) Q 0 ℓ
  let Y₀ := codedWindow (secondPath (E := E) (F := F)) R 0 ℓ
  let U := codedWindow (firstPath (E := E) (F := F)) Q 0 (q * ℓ)
  let V := codedWindow (secondPath (E := E) (F := F)) R 0 (q * ℓ)
  have hmX : ∀ b, Measurable (X b) := fun _ => measurable_codedWindow measurable_firstPath hQ _ _
  have hmU : Measurable U := measurable_codedWindow measurable_firstPath hQ _ _
  have hmV : Measurable V := measurable_codedWindow measurable_secondPath hR _ _
  have hlaw : m.map firstPath = ((iid ν : ProcessLaw E) : Measure (Path E)) :=
    congrArg ProbabilityMeasure.toMeasure hjoin.2.1
  have hind := iid_codedBlocks measurable_firstPath hlaw hQ q ℓ
  have hbounds := mutualInformationWordBounds m hmX hmV hind
  let e : Fin q × Fin ℓ ≃ Fin (q * ℓ) := finProdFinEquiv
  have hx (b : Fin q) (x : Path (E × F)) (i : Fin ℓ) : X b x i = U x (e (b, i)) := by
    simp [X, U, codedWindow, e, finProdFinEquiv_apply_val, Nat.cast_add, add_comm]
  have hy (b : Fin q) (x : Path (E × F)) (i : Fin ℓ) : Y b x i = V x (e (b, i)) := by
    simp [Y, V, codedWindow, e, finProdFinEquiv_apply_val, Nat.cast_add, add_comm]
  have hsum (b : Fin q) :
      mutualInformationBits m X₀ Y₀ ≤ mutualInformationBits m (X b) V := by
    let a : ℤ := ↑(ℓ * (b : ℕ))
    have hShift := mutualInformation_map (measurePreserving_translate μ hjoin.1 a)
      (measurable_codedWindow measurable_firstPath hQ 0 ℓ)
      (measurable_codedWindow measurable_secondPath hR 0 ℓ)
    have heq : mutualInformationBits m (X b) (Y b) = mutualInformationBits m X₀ Y₀ := by
      change mutualInformationBits m (codedWindow firstPath Q a ℓ)
        (codedWindow secondPath R a ℓ) = _
      rw [codedWindow_translate_comp firstPath (fun _ _ => rfl),
        codedWindow_translate_comp secondPath (fun _ _ => rfl)]
      exact hShift
    rw [← heq]
    have h := mutualInformationDataProcessing m (hmX b) hmV
      measurable_id (measurable_of_finite (fun (w : Fin (q * ℓ) → B) (i : Fin ℓ) => w (e (b, i))))
    simpa only [Function.id_comp, Function.comp_def, id_eq, ← hy] using h
  have heq :
      mutualInformationBits m (fun x b => X b x) V = mutualInformationBits m U V := by
    let pack (w : Fin (q * ℓ) → A) (b : Fin q) (i : Fin ℓ) := w (e (b, i))
    let unpack (w : Fin q → Fin ℓ → A) (j : Fin (q * ℓ)) :=
      w (e.symm j).1 (e.symm j).2
    apply le_antisymm
    · have h := mutualInformationDataProcessing m hmU hmV (measurable_of_finite pack) measurable_id
      simpa only [Function.id_comp, Function.comp_def, id_eq, pack, ← hx] using h
    · have h := mutualInformationDataProcessing m (measurable_pi_iff.mpr hmX) hmV
        (measurable_of_finite unpack) measurable_id
      have hUnpack : unpack ∘ (fun x b => X b x) = U := by
        funext x j
        change X (e.symm j).1 x (e.symm j).2 = U x j
        rw [hx, Prod.eta, e.apply_symm_apply]
      rwa [hUnpack, Function.id_comp] at h
  change (∑ b, mutualInformationBits m (X b) V) ≤
    mutualInformationBits m (fun x b => X b x) V ∧
    mutualInformationBits m (fun x b => X b x) V ≤ letterEntropyBits m V at hbounds
  rw [heq] at hbounds
  have hlower : (q : ℝ) * mutualInformationBits m X₀ Y₀ ≤ mutualInformationBits m U V := calc
    (q : ℝ) * mutualInformationBits m X₀ Y₀ =
        ∑ _ : Fin q, mutualInformationBits m X₀ Y₀ := by simp
    _ ≤ ∑ b : Fin q, mutualInformationBits m (X b) V :=
      Finset.sum_le_sum fun b _ => hsum b
    _ ≤ _ := hbounds.1
  simpa only [X₀, Y₀, U, V, codedWindow_zero, firstPath, secondPath] using
    And.intro hlower hbounds.2

/-- A finite symbol coding of a zero-entropy process has sublinear block entropy. -/
theorem zeroEntropyBlockGrowth : zeroEntropyBlockGrowthStatement := by
  intro F B _ _ _ _ ρ hρ hzero R hR ℓ hℓ
  obtain ⟨b, encode, hencode, hinj⟩ := finiteRangeSymbolCoding (A := B)
    (s := Set.univ) Set.finite_univ
  have hencoded : ENNReal.ofReal (entropyRate (ρ.map (symbolCoding (encode ∘ R)))) ≤
      processEntropy ρ := by
    unfold processEntropy EntropySpec.processEntropy
    exact (le_iSup (fun Q : {Q : F → Fin (b : ℕ) // Measurable Q} =>
      ENNReal.ofReal (entropyRate (ρ.map (symbolCoding Q.val))))
      ⟨encode ∘ R, hencode.comp hR⟩).trans (le_iSup_of_le b le_rfl)
  let σ := ρ.map (symbolCoding R)
  have hmap : σ.map (symbolCoding encode) = ρ.map (symbolCoding (encode ∘ R)) := by
    apply Subtype.val_injective
    exact Measure.map_map (measurable_symbolCoding hencode) (measurable_symbolCoding hR)
  change EntropySpec.processEntropy ρ = 0 at hzero
  change _ ≤ EntropySpec.processEntropy ρ at hencoded
  rw [← hmap, entropyRate_symbolCoding_injective σ (by simpa using hinj), hzero] at hencoded
  have hrate : entropyRate σ = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hencoded bot_le)) <| by
      apply le_ciInf
      exact fun n => div_nonneg (blockEntropy_nonneg σ (n : ℕ)) (Nat.cast_nonneg _)
  have hσ := stationary_symbolCoding hρ hR
  have hlim := entropyRateTendsto σ hσ
  change EntropySpec.entropyRate σ = 0 at hrate
  rw [hrate] at hlim
  have hlength : Tendsto (fun q : ℕ => q * ℓ) atTop atTop :=
    tendsto_atTop_mono (fun q => by simpa using Nat.mul_le_mul_left q hℓ) tendsto_id
  have hgrowth := (hlim.comp hlength).mul_const (ℓ : ℝ)
  rw [zero_mul] at hgrowth
  apply hgrowth.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with q _
  have hm : MeasurePreserving (symbolCoding R) (ρ : Measure (Path F))
      (σ : Measure (Path B)) := ⟨measurable_symbolCoding hR, rfl⟩
  have heq := letterEntropy_map hm (measurable_word (q * ℓ))
  change letterEntropyBits (ρ : Measure (Path F))
    (fun (x : Path F) (i : Fin (q * ℓ)) => R (x (i : ℕ))) = _ at heq
  simp only [Function.comp_apply, Nat.cast_mul, heq]
  have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hℓ)
  rw [← div_div, div_mul_cancel₀ _ hℓ']

private theorem independent_codedWords {E F A B : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    {μ : ProcessLaw (E × F)} {ν : ProbabilityMeasure E} {ρ : ProcessLaw F}
    (hjoin : IsStationaryJoining₂ μ (iid ν) ρ) (hzero : processEntropy ρ = 0)
    {Q : E → A} {R : F → B} (hQ : Measurable Q) (hR : Measurable R)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (a : ℤ) :
    IndepFun (codedWindow firstPath Q a ℓ) (codedWindow secondPath R a ℓ)
      (μ : Measure (Path (E × F))) := by
  let m := (μ : Measure (Path (E × F)))
  let X := codedWindow (firstPath (E := E) (F := F)) Q 0 ℓ
  let Y := fun n => codedWindow (secondPath (E := E) (F := F)) R 0 n
  have hX : Measurable X := measurable_codedWindow measurable_firstPath hQ _ _
  have hY : ∀ n, Measurable (Y n) := fun _ => measurable_codedWindow measurable_secondPath hR _ _
  have hmp : MeasurePreserving secondPath m (ρ : Measure (Path F)) :=
    ⟨measurable_secondPath, congrArg ProbabilityMeasure.toMeasure hjoin.2.2⟩
  have hstat : Stationary ρ := by
    rw [← hjoin.2.2]
    exact stationary_map_of_semiconj hjoin.1 measurable_secondPath fun _ => rfl
  have hlim : Tendsto (fun q : ℕ => letterEntropyBits m (Y (q * ℓ)) / (q : ℝ)) atTop (𝓝 0) := by
    convert zeroEntropyBlockGrowth ρ hstat hzero R hR ℓ hℓ using 1
    funext q
    congr 1
    let C := codedWindow (id : Path F → Path F) R 0 (q * ℓ)
    have hC : Measurable C := measurable_codedWindow measurable_id hR _ _
    have heq := letterEntropy_map hmp hC
    simp only [C, Y, codedWindow_zero, Function.comp_def, id_eq] at heq ⊢
    exact heq
  have hle : mutualInformationBits m X (Y ℓ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
    obtain ⟨h₁, h₂⟩ := blockInformationBounds μ ν ρ hjoin Q R hQ hR q ℓ hq hℓ
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    apply (le_div_iff₀ hq').2
    simpa only [X, Y, codedWindow_zero, firstPath, secondPath, mul_comm] using h₁.trans h₂
  have hz := le_antisymm hle (mutualInformationNonneg m hX (hY ℓ))
  have hShift := mutualInformation_map (measurePreserving_translate μ hjoin.1 a) hX (hY ℓ)
  have ha : Measurable (codedWindow (firstPath (E := E) (F := F)) Q a ℓ) :=
    measurable_codedWindow measurable_firstPath hQ _ _
  have hb : Measurable (codedWindow (secondPath (E := E) (F := F)) R a ℓ) :=
    measurable_codedWindow measurable_secondPath hR _ _
  apply (indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable).2
  apply (mutualInformationZeroIff m ha hb).1
  change mutualInformationBits m (codedWindow firstPath Q a ℓ)
    (codedWindow secondPath R a ℓ) = 0
  rw [codedWindow_translate_comp firstPath (fun _ _ => rfl),
    codedWindow_translate_comp secondPath (fun _ _ => rfl)]
  exact hShift.trans hz


/-- Encode all of a square cylinder's coordinate tests with one finite alphabet. -/
private theorem squareCylinder_coding {Ω E : Type*} [MeasurableSpace E]
    (P : Ω → Path E) (I : Finset ℤ) (s : ℤ → Set E) (hs : ∀ i, MeasurableSet (s i))
    (a : ℤ) (n : ℕ) (hI : ∀ i ∈ I, a ≤ i ∧ i < a + (n : ℤ)) :
    ∃ (Q : E → (I → Bool)) (C : Set (Fin n → I → Bool)),
      Measurable Q ∧ MeasurableSet C ∧
        P ⁻¹' ((I : Set ℤ).pi s) = codedWindow P Q a n ⁻¹' C := by
  classical
  let Q (z : E) (i : I) : Bool := if z ∈ s i then true else false
  have hQ : Measurable Q :=
    measurable_pi_iff.mpr fun i => measurable_const.ite (hs i) measurable_const
  let j (i : I) : Fin n := ⟨((i : ℤ) - a).toNat, by
    have h := hI i i.property
    omega⟩
  have hj (i : I) : a + ((j i : Fin n) : ℕ) = i := by
    have h := (hI i i.property).1
    change a + (↑((i : ℤ) - a).toNat : ℤ) = i
    omega
  let C : Set (Fin n → I → Bool) := {w | ∀ i : I, w (j i) i = true}
  refine ⟨Q, C, hQ, Set.toFinite C |>.measurableSet, ?_⟩
  ext x
  change (∀ i ∈ (I : Set ℤ), P x i ∈ s i) ↔
    ∀ i : I, Q (P x (a + ((j i : Fin n) : ℕ))) i = true
  simp only [hj, Q]
  have htest (i : I) : (if P x i ∈ s i then true else false) = true ↔ P x i ∈ s i := by
    by_cases h : P x i ∈ s i <;> simp [h]
  simp only [htest]
  exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩

private def measurableSquareCylinders (G : Type*) [MeasurableSpace G] : Set (Set (Path G)) :=
  squareCylinders (fun _ : ℤ => {s : Set G | MeasurableSet s})

/-- The two full path marginals of a stationary joining of an iid process and a zero-entropy process are independent. -/
theorem iidZeroEntropyJoining : iidZeroEntropyJoiningStatement := by
  classical
  intro E F _ _ μ ν ρ hjoin hzero
  let m := (μ : Measure (Path (E × F)))
  let CX := {s | ∃ t ∈ measurableSquareCylinders E, firstPath (E := E) (F := F) ⁻¹' t = s}
  let CY := {s | ∃ t ∈ measurableSquareCylinders F, secondPath (E := E) (F := F) ⁻¹' t = s}
  have hfst : Measurable (firstPath : Path (E × F) → Path E) := measurable_firstPath
  have hsnd : Measurable (secondPath : Path (E × F) → Path F) := measurable_secondPath
  have hCX : IsPiSystem CX :=
    IsPiSystem.comap (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp)) _
  have hCY : IsPiSystem CY :=
    IsPiSystem.comap (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp)) _
  have hgenX : (MeasurableSpace.pi.comap (firstPath : Path (E × F) → Path E)) =
      MeasurableSpace.generateFrom CX := by
    rw [← generateFrom_squareCylinders, MeasurableSpace.comap_generateFrom]
    rfl
  have hgenY : (MeasurableSpace.pi.comap (secondPath : Path (E × F) → Path F)) =
      MeasurableSpace.generateFrom CY := by
    rw [← generateFrom_squareCylinders, MeasurableSpace.comap_generateFrom]
    rfl
  have hi : IndepSets CX CY m := by
    simp only [IndepSets, Kernel.IndepSets, ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
    rintro _ _ ⟨_, ⟨I, s, hs, rfl⟩, rfl⟩ ⟨_, ⟨J, t, ht, rfl⟩, rfl⟩
    let K := (I ∪ J).sup Int.natAbs
    let a : ℤ := -(K : ℤ)
    let n : ℕ := 2 * K + 1
    have hbound (i : ℤ) (hi : i ∈ I ∪ J) : a ≤ i ∧ i < a + (n : ℤ) := by
      have h := Finset.le_sup (f := Int.natAbs) hi
      dsimp [a, n, K]
      omega
    obtain ⟨Q, U, hQ, hU, hpreX⟩ := squareCylinder_coding firstPath I s
      (fun i => hs i (Set.mem_univ i)) a n
      (fun i hi => hbound i (Finset.mem_union_left _ hi))
    obtain ⟨R, V, hR, hV, hpreY⟩ := squareCylinder_coding secondPath J t
      (fun i => ht i (Set.mem_univ i)) a n
      (fun i hi => hbound i (Finset.mem_union_right _ hi))
    rw [hpreX, hpreY]
    exact (independent_codedWords hjoin hzero hQ hR n (by omega) a)
      |>.measure_inter_preimage_eq_mul U V hU hV
  have hpaths : IndepFun firstPath secondPath m :=
    IndepSets.indep hfst.comap_le hsnd.comap_le hCX hCY hgenX hgenY hi
  have h := hpaths.map_prod_eq_prod_map_map hfst.aemeasurable hsnd.aemeasurable
  change m.map (fun x => (firstPath x, secondPath x)) =
    (m.map firstPath).prod (m.map secondPath) at h
  rw [show m.map firstPath = ((iid ν : ProcessLaw E) : Measure (Path E)) from
        congrArg ProbabilityMeasure.toMeasure hjoin.2.1,
      show m.map secondPath = (ρ : Measure (Path F)) from
        congrArg ProbabilityMeasure.toMeasure hjoin.2.2] at h
  exact h

end

end ShiftLimits
