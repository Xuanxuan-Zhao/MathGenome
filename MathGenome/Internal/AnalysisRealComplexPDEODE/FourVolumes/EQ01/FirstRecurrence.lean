import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FirstRecurrence
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GermTransfer

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
open FourVolumes.EQ01.GermTransfer
open scoped Classical
namespace FourVolumes.EQ01.FirstRecurrence

variable {D I : Type} [Fintype D] [Fintype I]
abbrev S (D : Type) := MvPowerSeries (Option D) ℝ
abbrev SpaceTime (D K : Type) := MvPowerSeries (Option D) K
variable {K : Type} [RCLike K]

def Represents (a : MvPowerSeries D K) : Prop :=
  ∃ f, AnalyticAt K f 0 ∧ a = taylor 0 f

lemma ofSummable (a : MvPowerSeries D K)
    (h : ∀ᶠ z : D → K in 𝓝 0, Summable (fun α => ‖term (coeff α a) α z‖)) :
    Represents a := by
  refine ⟨fun z => ∑' α, term (coeff α a) α z, ofExpansion ?_⟩
  filter_upwards [h] with z hz
  exact ⟨hz, by simpa only [zero_add] using! hz.of_norm.hasSum⟩

def idx (k : ℕ) (α : D →₀ ℕ) : Option D →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Option D => i.elim k α)

@[simp] lemma idx_none (k : ℕ) (α : D →₀ ℕ) : idx k α none = k := rfl
@[simp] lemma idx_some (k : ℕ) (α : D →₀ ℕ) (j : D) : idx k α (some j) = α j := rfl

lemma repSlice {a : SpaceTime D K} (h : Represents a) (k : ℕ) : Represents (slice k a) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (analyticExpands hf)
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  apply ofSummable
  filter_upwards [Metric.ball_mem_nhds (0 : D → K) hε] with z hz
  let y : Option D → K := fun i => i.elim (t : K) z
  have hy : y ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] at hz
    rintro (_ | j)
    · change ‖(t : K)‖ < ε
      rw [RCLike.norm_ofReal, abs_of_pos ht]
      exact half_lt_self hε
    · exact hz j
  have hi : Function.Injective (idx (D := D) k) := by
    intro α β e
    ext i
    exact DFunLike.congr_fun e (some i)
  apply (summable_mul_left_iff (pow_ne_zero k ht.ne')).mp
  refine ((hb hy).1.comp_injective hi).congr ?_
  intro α
  simp only [Function.comp_apply, term, Fintype.prod_option, idx_none, idx_some, y,
    Option.elim_none, Option.elim_some, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos ht]
  change _ = t ^ k * (‖coeff (idx k α) (taylor 0 f)‖ * _)
  ring

def prim (a : SpaceTime D K) : SpaceTime D K := fun α => coeff α (a * X none) / (α none : K)

omit [Fintype D] in
lemma prim_zero (a : SpaceTime D K) (α : Option D →₀ ℕ) (h : α none = 0) :
    coeff α (prim a) = 0 := by simp [coeff_apply, prim, h]

omit [Fintype D] in
lemma prim_succ (a : SpaceTime D K) (α : Option D →₀ ℕ) :
    coeff (α + Finsupp.single none 1) (prim a) = coeff α a / (↑(α none) + 1) := by
  change coeff _ (a * X none) / _ = _
  rw [X, coeff_add_mul_monomial]
  simp

lemma repPrim {a : SpaceTime D K} (h : Represents a) : Represents (prim a) := by
  obtain ⟨f,hf,rfl⟩ := h
  have hp : AnalyticAt K (fun z : Option D → K => z none) 0 :=
    (ContinuousLinearMap.proj none : (Option D → K) →L[K] K).analyticAt _
  have he := analyticExpands (hf.mul hp)
  rw [taylorMul hf hp, taylorProj] at he
  apply ofSummable
  filter_upwards [he] with z hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hz.1
  intro α
  simp only [term, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases e : α none = 0
  · rw [prim_zero _ _ e, norm_zero]; exact norm_nonneg _
  change ‖coeff α (taylor 0 f * X none) / (α none : K)‖ ≤ _
  rw [norm_div, RCLike.norm_natCast]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e)


lemma repSubst {a : I → SpaceTime D K} (ha : ∀ j, Represents (a j))
    (hz : ∀ j, constantCoeff (a j) = 0) {g : (I → K) → K} (hg : AnalyticAt K g 0) :
    Represents (subst a (taylor 0 g)) := by
  unfold Represents at ha
  choose f hf he using ha
  let u := fun x j => f j x
  have hu : AnalyticAt K u 0 := AnalyticAt.pi hf
  have h0 : u 0 = 0 := by
    ext j
    change f j 0 = 0
    simpa only [he j, coeffTaylorZero] using hz j
  have hv : AnalyticAt K g (u 0) := h0.symm ▸ hg
  refine ⟨_, hv.comp hu, ?_⟩
  rw [taylorSubst hu hv, h0]
  have e : (fun j => taylor 0 (inc 0 u j)) = a := by
    funext j
    rw [he j]
    congr 1
    funext y
    simp only [inc, h0, Pi.zero_apply, sub_zero]
    rfl
  rw [e]

def Agree (n : ℕ) (a b : SpaceTime D K) :=
  ∀ α : Option D →₀ ℕ, α none < n → coeff α a = coeff α b

omit [Fintype D] in
lemma agreeMul {n : ℕ} {a b c e : SpaceTime D K} (h : Agree n a b) (k : Agree n c e) :
    Agree n (a*c) (b*e) := by
  intro α hα
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, Finsupp.add_apply] at hα
  rw [h p.1 (by omega), k p.2 (by omega)]

omit [Fintype D] [Fintype I] in
lemma agreeSubst {n : ℕ} {a b : I → SpaceTime D K} (ha : HasSubst a) (hb : HasSubst b)
    (h : ∀ j, Agree n (a j) (b j)) (f : MvPowerSeries I K) :
    Agree n (subst a f) (subst b f) := by
  intro α hα
  rw [coeff_subst ha, coeff_subst hb]
  apply finsum_congr
  intro m
  suffices Agree n (m.prod fun j l => a j ^ l) (m.prod fun j l => b j ^ l) by
    rw [this α hα]
  unfold Finsupp.prod
  induction m.support using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fun _ _ => rfl
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine agreeMul ?_ ih
    induction m j with
    | zero => simp only [pow_zero]; exact fun _ _ => rfl
    | succ l hl => dsimp only; rw [pow_succ, pow_succ]; exact agreeMul hl (h j)

omit [Fintype D] in
lemma predIndex (α : Option D →₀ ℕ) (h : α none ≠ 0) :
    ∃ β, α = β + Finsupp.single none 1 :=
  ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))).symm⟩

omit [Fintype D] in
lemma agreePrim {n : ℕ} {a b : SpaceTime D K} (h : Agree n a b) :
    Agree (n+1) (prim a) (prim b) := by
  intro α hα
  by_cases e : α none = 0
  · rw [prim_zero _ _ e, prim_zero _ _ e]
  obtain ⟨β,rfl⟩ := predIndex α e
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_lt_add_iff_right] at hα
  rw [prim_succ, prim_succ, h β hα]

variable {d N : ℕ}
abbrev Vect (d N : ℕ) := Fin N → S (Fin d)
abbrev Family (d N : ℕ) (K : Type) := Fin N → SpaceTime (Fin d) K
abbrev Args (d N : ℕ) := Option (Fin d) ⊕ FirstJet d N
def inputs (v : Family d N K) : Args d N → SpaceTime (Fin d) K :=
  Sum.elim X (Sum.elim v (fun p => diff (some p.2) (v p.1)))

def TraceZero (v : Family d N K) := ∀ i (α : Option (Fin d) →₀ ℕ), α none = 0 → coeff α (v i) = 0

lemma inputsZero {v : Family d N K} (h : TraceZero v) : ∀ j, constantCoeff (inputs v j) = 0 := by
  rintro (j | i | ⟨i,j⟩)
  · exact constantCoeff_X _
  · rw [← coeff_zero_eq_constantCoeff]; exact h i 0 rfl
  change constantCoeff (pderiv (some j) (v i)) = _
  rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, h i _ (by simp), zero_mul]

def step (G : FirstRhs d N K) (v : Family d N K) : Family d N K :=
  fun i => prim (subst (inputs v) (taylor 0 (fun y => G y i)))

lemma stepZero (G : FirstRhs d N K) (v : Family d N K) : TraceZero (step G v) :=
  fun _ _ e => prim_zero _ _ e

lemma stepAgree (G : FirstRhs d N K) {v w : Family d N K} (hv : TraceZero v) (hw : TraceZero w)
    {n : ℕ} (h : ∀ i, Agree n (v i) (w i)) : ∀ i, Agree (n+1) (step G v i) (step G w i) := by
  intro i
  apply agreePrim
  apply agreeSubst (hasSubst_of_constantCoeff_zero (inputsZero hv))
    (hasSubst_of_constantCoeff_zero (inputsZero hw))
  rintro (j | l | ⟨l,j⟩)
  · exact fun _ _ => rfl
  · exact h l
  intro α hα
  simp only [inputs, Sum.elim_inr, diff, coeff_pderiv]
  rw [h l _ (by simpa)]

lemma stepRep {G : FirstRhs d N K} (hg : AnalyticAt K G 0) {v : Family d N K}
    (hv : TraceZero v) (hr : ∀ i, Represents (v i)) : ∀ i, Represents (step G v i) := by
  intro i
  apply repPrim
  apply repSubst _ (inputsZero hv) (((ContinuousLinearMap.proj i :
    (Fin N → K) →L[K] K).analyticAt _).comp hg)
  rintro (j | l | ⟨l,j⟩)
  · exact ⟨_, (ContinuousLinearMap.proj j : (Option (Fin d) → K) →L[K] K).analyticAt _,
      (taylorProj j).symm⟩
  · exact hr l
  obtain ⟨f,hf,he⟩ := hr l
  exact ⟨_, analyticPartial hf (some j), by rw [taylorDiff hf, ← he]; rfl⟩


lemma initialZeroOver : firstInitial (0 : FirstData d N K) 0 = 0 := by
  funext j
  rcases j with i | ⟨i,j⟩
  · rfl
  simp [firstInitial, partialAt]

lemma initialZero : firstInitial (0 : FirstData d N ℝ) 0 = 0 := initialZeroOver

lemma traceEquiv (v : Family d N K) :
    (∀ i, slice 0 (v i) = 0) ↔ TraceZero v := by
  constructor
  · intro h i α e
    let β := Finsupp.equivFunOnFinite.symm (fun j => α (some j))
    have he : α = idx 0 β := by
      ext j
      cases j with
      | none => exact e
      | some => rfl
    rw [he]
    exact (congrArg (coeff β) (h i)).trans (map_zero _)
  · intro h i
    ext β
    rw [map_zero]
    exact h i (idx 0 β) rfl

omit [Fintype D] in
lemma primDiff (a : SpaceTime D K) : diff none (prim a) = a := by
  ext α
  rw [diff, coeff_pderiv, prim_succ, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero (α none))]

lemma formalIff (G : FirstRhs d N K) (v : Family d N K) :
    FirstFormal 0 G 0 v ↔ step G v = v := by
  have harg : arguments (0 : K) (0 : Fin d → K) (0 : FirstJet d N → K) = 0 := by
    funext j
    rcases j with (_ | _) | _ <;> rfl
  unfold FirstFormal
  dsimp only
  rw [initialZeroOver]
  simp only [Pi.zero_apply, show (fun _ : Fin d → K => (0 : K)) = 0 from rfl,
    taylorZero, traceEquiv, formalRhs, harg, map_zero, sub_zero]
  constructor
  · rintro ⟨hz, _, hd⟩
    funext i
    ext α
    by_cases e : α none = 0
    · rw [stepZero G v i α e, hz i α e]
    obtain ⟨β,rfl⟩ := predIndex α e
    apply coeffStep none
    unfold step
    rw [primDiff, hd]
    rfl
  · intro e
    have hz : TraceZero v := e ▸ stepZero G v
    refine ⟨hz, fun j => inputsZero hz (.inr j), ?_⟩
    intro i
    have hh := congrFun e i
    rw [← hh]
    unfold step
    rw [primDiff]
    rfl


/-- Each iteration gains one order in time. Take the coefficient of time
degree k from iterate k+1, where it has already stabilized. -/
lemma diagonal (T : Family d N K → Family d N K)
    (hz : ∀ v, TraceZero (T v))
    (hr : ∀ v, TraceZero v → (∀ i, Represents (v i)) → ∀ i, Represents (T v i))
    (ht : ∀ v w, TraceZero v → TraceZero w → ∀ n, (∀ i, Agree n (v i) (w i)) →
      ∀ i, Agree (n+1) (T v i) (T w i)) :
    ∃ v, T v = v ∧ AnalyticSlices 0 v ∧ ∀ w, T w = w → w = v := by
  let u : ℕ → Family d N K := Nat.rec 0 (fun _ x => T x)
  have uz (n : ℕ) : TraceZero (u n) := by
    cases n with
    | zero => exact fun _ _ _ => map_zero _
    | succ n => exact hz (u n)
  have ur (n : ℕ) : ∀ i, Represents (u n i) := by
    induction n with
    | zero => exact fun _ => ⟨0, analyticAt_const, (taylorZero _).symm⟩
    | succ n ih => exact hr _ (uz n) ih
  have stable (n m l : ℕ) (hm : n ≤ m) (hl : n ≤ l) :
      ∀ i, Agree n (u m i) (u l i) := by
    induction n generalizing m l with
    | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        cases l with
        | zero => omega
        | succ l => exact ht _ _ (uz m) (uz l) n (ih m l (by omega) (by omega))
  let v : Family d N K := fun i α => coeff α (u (α none + 1) i)
  have va (n : ℕ) : ∀ i, Agree n (v i) (u n i) := by
    intro i α h
    exact stable (α none + 1) (α none + 1) n le_rfl h i α (Nat.lt_succ_self _)
  have vz : TraceZero v := fun i α h => uz (α none + 1) i α h
  have fixed : T v = v := by
    funext i
    ext α
    exact ht _ _ vz (uz (α none)) _ (va (α none)) i α (Nat.lt_succ_self _)
  refine ⟨v, fixed, ?_, ?_⟩
  · intro i k
    have he : slice k (v i) = slice k (u (k+1) i) := by
      ext α
      exact va (k+1) i (idx k α) (Nat.lt_succ_self _)
    rw [he]
    exact repSlice (ur (k+1) i) k
  · intro w ew
    have hw0 : TraceZero w := ew ▸ hz w
    have ha (n : ℕ) : ∀ i, Agree n (w i) (v i) := by
      induction n with
      | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
      | succ n ih =>
        have h := ht _ _ hw0 vz n ih
        rwa [ew, fixed] at h
    funext i
    ext α
    exact ha (α none + 1) i α (Nat.lt_succ_self _)

theorem recurrenceOver (G : FirstRhs d N K) (hg : AnalyticAt K G 0) :
    ∃ V, FirstFormal 0 G 0 V ∧ AnalyticSlices 0 V ∧
      ∀ W, FirstFormal 0 G 0 W → W = V := by
  obtain ⟨v, hv, ha, hu⟩ := diagonal (step G) (stepZero G)
    (fun _ => stepRep hg) (fun _ _ h k _ => stepAgree G h k)
  exact ⟨v, (formalIff G v).mpr hv, ha, fun w hw => hu w ((formalIff G w).mp hw)⟩

theorem recurrence : Spec.recurrenceType := fun G hg => recurrenceOver G hg

theorem complexRecurrence : Spec.complexRecurrenceType := fun G hg => recurrenceOver G hg

end FourVolumes.EQ01.FirstRecurrence

