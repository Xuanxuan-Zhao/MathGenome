import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSecondPoissonRegroup
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSecondPoissonExpand
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.SecondPoissonRegroup

open CoeffSpec FixedSpec RowsSpec SecondPoissonSpec
open FirstPoissonSpec (BandlimitedMajorant dualScale columnScale inclusionDivisors outerPairs poissonFactor)
open SecondPoissonExpandSpec (CommonColumns RemainderColumns LocalFrequency extractedFactor
  columnTerm expandedSum)
open scoped BigOperators ContDiff

noncomputable section

open private product q_pos q_one_le q_mul qElement_mul norm_generator sup_mul_iff
  finite_columns finite_divisors finite_local_frequency
  good_factor good_mul divisorPair row_weight_bound normalize_substituted_columns
  multiplier_pair_extract finsum_swap finsum_sigma_finite finsum_filter_finite outerEmbedding
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSecondPoissonExpand
open private group_finite from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed

def rowWeight : SecondPoissonRegroupSpec.rowWeightType := @SecondPoissonRegroupSpec.rowWeight

def transformedSum : SecondPoissonRegroupSpec.transformedSumType :=
  @SecondPoissonRegroupSpec.transformedSum

private abbrev rowR (a : RowData) := product a.t a.s
private abbrev rowTwist (a : RowData) := product (product a.C a.e) a.w
private abbrev rowCommon (a : RowData) := product a.e a.s

private def finalRowTerm {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (cξ : Character M hm → ℂ) (a : RowData)
    (v cI T F H L : ℝ) (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) : ℂ :=
  ∑ᶠ ξ : Character M hm,
    let r := rowR a
    let f' := rowTwist a
    let k := a.frequency
    let X₀ := L / (q r * q f')
    let cols := columnIndices S (2 * v * X₀) (fun _ => True)
    ((cI * T * q r / L ^ 2 : ℝ) : ℂ) * rowWeight cξ a ξ *
      ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols,
        multiplier ξ r f' k n₁.val * star (multiplier ξ r f' k n₂.val) *
          kernel f U cI T F H L r k (q n₁.val / X₀) (q n₂.val / X₀)

private theorem final_column_sums {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (cξ : Character M hm → ℂ) (ξ : Character M hm) {a : RowData} {v H L F T cI : ℝ}
    (ha : a.admissible S v L) (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) (hT : 0 < T)
    (hI : 0 < cI) (U : ℝ → ℂ) (f : SchwartzMap ℂ ℂ) :
    let ℓ := columnScale L a.C a.t
    let Y := dualScale cI T H L F a.C a.d
    let A := poissonFactor H L F a.C a.d
    let g := rowCommon a
    let r := rowR a
    let f' := rowTwist a
    let X₀ := L / (q r * q f')
    let V := RemainderColumns S (product g (product a.C a.t)) a.w (2 * v * ℓ / q g)
    let cols := columnIndices S (2 * v * X₀) (fun _ => True)
    (∑ᶠ n₁ : V, ∑ᶠ n₂ : V, (idealMobius a.w : ℂ) *
      columnTerm cξ ξ a g (product a.w n₁.val) (product a.w n₂.val) A ℓ Y f U) =
    ((cI * T * q r / L ^ 2 : ℝ) : ℂ) * rowWeight cξ a ξ *
      ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols,
        multiplier ξ r f' a.frequency n₁.val * star (multiplier ξ r f' a.frequency n₂.val) *
          kernel f U cI T F H L r a.frequency (q n₁.val / X₀) (q n₂.val / X₀) := by
  classical
  dsimp only
  let ℓ := columnScale L a.C a.t
  let Y := dualScale cI T H L F a.C a.d
  let A := poissonFactor H L F a.C a.d
  let g := rowCommon a
  let r := rowR a
  let f' := rowTwist a
  let X₀ := L / (q r * q f')
  let V := RemainderColumns S (product g (product a.C a.t)) a.w (2 * v * ℓ / q g)
  let cols := columnIndices S (2 * v * X₀) (fun _ => True)
  let pred (n : NonzeroIdeal) : Prop := n.val ⊔ (a.C.val * a.t.val * g.val * a.w.val) = ⊤
  have hS : ∀ P ∈ S, P.IsPrime := fun P hP => (hv.2.2.1 P hP).2
  have hX : ℓ / (q g * q a.w) = X₀ :=
    (SecondPoissonExpand.reindex S a g r f' g g v H L F T cI hS ha rfl rfl rfl
      hH hL hF hT hI).2.2.2.1
  have hcols (n : NonzeroIdeal) : n ∈ V ↔ n ∈ cols ∧ pred n := by
    have hs : 2 * v * ℓ / q g / q a.w = 2 * v * X₀ := by rw [div_div, ← hX]; ring
    change (GoodSquarefree S n ∧ q n ≤ 2 * v * ℓ / q g / q a.w ∧
      n.val ⊔ a.w.val * (g.val * (a.C.val * a.t.val)) = ⊤) ↔
      (GoodSquarefree S n ∧ q n ≤ 2 * v * X₀ ∧ True) ∧ pred n
    rw [hs]
    simp only [pred, sup_mul_iff]
    tauto
  let E : V ≃ {n : cols // pred n.val} :=
    { toFun := fun n => ⟨⟨n.val, ((hcols _).mp n.property).1⟩, ((hcols _).mp n.property).2⟩
      invFun := fun n => ⟨n.val.val, (hcols _).mpr ⟨n.val.property,n.property⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let G (n m : NonzeroIdeal) := (idealMobius a.w : ℂ) *
    columnTerm cξ ξ a g (product a.w n) (product a.w m) A ℓ Y f U
  let K (n m : NonzeroIdeal) :=
    kernel f U cI T F H L r a.frequency (q n / X₀) (q m / X₀)
  let Z := ((cI * T * q r / L ^ 2 : ℝ) : ℂ) * rowWeight cξ a ξ
  let : Finite cols := finite_columns _ _ _
  let := Fintype.ofFinite cols
  change (∑ᶠ n : V, ∑ᶠ m : V, G n.val m.val) =
    Z * (∑ᶠ n : cols, ∑ᶠ m : cols,
      multiplier ξ r f' a.frequency n.val * star (multiplier ξ r f' a.frequency m.val) * K n.val m.val)
  simp_rw [← finsum_comp_equiv E.symm]
  change (∑ᶠ n : {n : cols // pred n.val}, ∑ᶠ m : {m : cols // pred m.val}, G n.val.val m.val.val) = _
  have hfilter (n : {n : cols // pred n.val}) :=
    finsum_filter_finite (fun m : cols => pred m.val) (fun m => G n.val.val m.val)
  simp_rw [hfilter]
  rw [finsum_filter_finite (fun n : cols => pred n.val)
    (fun n => ∑ᶠ m : cols, if pred m.val then G n.val m.val else 0)]
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hsum : (if pred n.val then ∑ m : cols, if pred m.val then G n.val m.val else 0 else 0) =
      ∑ m : cols, if pred n.val then (if pred m.val then G n.val m.val else 0) else 0 := by
    by_cases h : pred n.val <;> simp [h]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro m _
  have hm := multiplier_pair_extract hv hM ξ ha (g := g) (r := r) (f' := f')
    (b₁ := product a.w n.val) (b₂ := product a.w m.val) rfl rfl rfl rfl rfl n.property.1 m.property.1
  have hn := normalize_substituted_columns hS ha (g := g) (r := r) (f' := f')
    (b := product a.w n.val) (c := product a.w m.val)
    (x₁ := product g (product a.w n.val)) (x₂ := product g (product a.w m.val))
    rfl rfl rfl rfl rfl rfl rfl hH hL hF hT hI U f
  dsimp only at hn
  change ((A * (Y / (q a.e * Real.sqrt (q (product a.w n.val) * q (product a.w m.val)))) : ℝ) : ℂ) *
    (U (q (product g (product a.w n.val)) / ℓ) * star (U (q (product g (product a.w m.val)) / ℓ))) *
    RadialSpec.profile (fourier f)
      (Y * qElement a.h / (q (product a.w n.val) * q (product a.w m.val) * q a.e)) =
      ((cI * T * q r / L ^ 2 : ℝ) : ℂ) * K n.val m.val at hn
  change ((if pred n.val then _ else 0) * star (if pred m.val then _ else 0)) = _ at hm
  calc
    _ = (((cI * T * q r / L ^ 2 : ℝ) : ℂ) * K n.val m.val) *
        ((idealMobius a.w : ℂ) * (cξ ξ * (idealMobius a.e : ℂ))) *
        ((if pred n.val then extractedFactor ξ a (product a.w n.val) else 0) *
          star (if pred m.val then extractedFactor ξ a (product a.w m.val) else 0)) := by
      rw [← hn]
      by_cases hn' : pred n.val <;> by_cases hm' : pred m.val <;>
        simp only [hn', hm', ite_true, ite_false, mul_zero, zero_mul, star_zero, G, columnTerm]
      all_goals ring
    _ = _ := by rw [hm]; dsimp only [Z, rowWeight, SecondPoissonRegroupSpec.rowWeight]; ring

private structure Scales where
  v : ℝ
  cI : ℝ
  T : ℝ
  H : ℝ
  L : ℝ
  F : ℝ
  CΦ : ℝ

private def columnLimit (p : Scales) (Ct : NonzeroIdeal × NonzeroIdeal) : ℝ :=
  2 * p.v * columnScale p.L Ct.1 Ct.2

private def frequencyLimit (p : Scales) (Ct : NonzeroIdeal × NonzeroIdeal) (d : NonzeroIdeal) : ℝ :=
  max (p.CΦ * columnLimit p Ct ^ 3 / dualScale p.cI p.T p.H p.L p.F Ct.1 d)
    (p.H * p.L / (p.T * p.F))

private abbrev InputRow (S : Set (Ideal Integer)) (p : Scales) :=
  Σ Ct : outerPairs S p.v p.L, Σ d : inclusionDivisors Ct.val.1,
    Σ g : CommonColumns S (product Ct.val.1 Ct.val.2) (columnLimit p Ct.val),
      Σ _ : inclusionDivisors g.val, Σ _ : LocalFrequency (frequencyLimit p Ct.val d.val),
        RemainderColumns S (product Ct.val.1 Ct.val.2) g.val (columnLimit p Ct.val)

private def inputData {S : Set (Ideal Integer)} {p : Scales} (i : InputRow S p) : RowData :=
  let ⟨Ct, d, _g, e, h, w⟩ := i
  ⟨Ct.val.1, Ct.val.2, d.val, e.val, (divisorPair e.property).val.2, w.val, h.val.val⟩

private theorem input_common {S : Set (Ideal Integer)} {p : Scales} (i : InputRow S p) :
    rowCommon (inputData i) = i.2.2.1.val := by
  rcases i with ⟨Ct, d, g, e, h, w⟩
  exact (divisorPair e.property).property

private theorem input_admissible {S : Set (Ideal Integer)} {p : Scales}
    (i : InputRow S p) : (inputData i).admissible S p.v p.L := by
  have hg := congrArg Subtype.val (input_common i)
  rcases i with ⟨Ct, d, g, e, h, w⟩
  have factors := good_factor hg.symm g.property.1
  refine ⟨Ct.property, d.property, factors.1, factors.2.1, w.property.1, factors.2.2, ?_, ?_,
    h.val.property⟩
  · change (rowCommon (inputData ⟨Ct, d, g, e, h, w⟩)).val ⊔ _ = ⊤
    rw [hg]
    exact g.property.2.2
  · change w.val.val ⊔ (rowCommon (inputData ⟨Ct, d, g, e, h, w⟩)).val * _ * _ = ⊤
    rw [hg, mul_assoc]
    exact w.property.2.2

private theorem output_column_limit (p : Scales) (a : RowData) :
    q (rowCommon a) * q a.w ≤ columnLimit p (a.C, a.t) ↔
      q (rowR a) * q (rowTwist a) ≤ 2 * p.v * p.L := by
  have hC := q_pos a.C
  have ht := q_pos a.t
  change _ ≤ 2 * p.v * (p.L / (q a.C * q a.t)) ↔ _
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos hC ht)]
  rw [q_mul (a := a.e) (b := a.s) (c := rowCommon a) rfl,
    q_mul (a := a.t) (b := a.s) (c := rowR a) rfl,
    q_mul (a := product a.C a.e) (b := a.w) (c := rowTwist a) rfl,
    q_mul (a := a.C) (b := a.e) (c := product a.C a.e) rfl]
  ring_nf

private def OnOutputSupport (p : Scales) (a : RowData) : Prop :=
  q (rowR a) * q (rowTwist a) ≤ 2 * p.v * p.L ∧
    qElement a.frequency ∈ Set.Ioc 0 (p.H * p.L / (p.T * p.F * q (rowR a) ^ 2))

private theorem frequency_le_limit (p : Scales) (a : RowData)
    (hH : 0 < p.H) (hL : 0 < p.L) (hF : 0 < p.F) (hT : 0 < p.T)
    (ha : OnOutputSupport p a) : qElement a.h ≤ frequencyLimit p (a.C, a.t) a.d := by
  have hnorm : qElement a.frequency = q a.d * q a.e * qElement a.h := by
    simp only [RowData.frequency, qElement_mul, norm_generator]
  have hh : 0 ≤ qElement a.h := sq_nonneg _
  have hhr : qElement a.h ≤ qElement a.frequency := by
    rw [hnorm]
    exact le_mul_of_one_le_left hh (one_le_mul_of_one_le_of_one_le (q_one_le _) (q_one_le _))
  exact hhr.trans (ha.2.2.trans ((div_le_div_of_nonneg_left (mul_pos hH hL).le
    (mul_pos hT hF) (le_mul_of_one_le_right (mul_pos hT hF).le (one_le_pow₀ (q_one_le _)))).trans
      (le_max_right _ _)))

private def inputOfRow {S : Set (Ideal Integer)} {p : Scales} (a : RowData)
    (hprime : ∀ P ∈ S, P.IsPrime) (ha : a.admissible S p.v p.L) (hH : 0 < p.H) (hL : 0 < p.L)
    (hF : 0 < p.F) (hT : 0 < p.T) (h : OnOutputSupport p a) : InputRow S p := by
  have hS : q (rowCommon a) * q a.w ≤ columnLimit p (a.C, a.t) :=
    (output_column_limit p a).mpr h.1
  have hg : q (rowCommon a) ≤ columnLimit p (a.C, a.t) :=
    (le_mul_of_one_le_right (q_pos _).le (q_one_le _)).trans hS
  have hw : q a.w ≤ columnLimit p (a.C, a.t) / q (rowCommon a) :=
    (le_div_iff₀ (q_pos _)).mpr (by rwa [mul_comm])
  refine ⟨⟨(a.C, a.t), ha.1⟩, ⟨a.d, ha.2.1⟩, ⟨rowCommon a, ?_⟩, ⟨a.e, Ideal.mul_le_left⟩,
    ⟨⟨a.h, ha.2.2.2.2.2.2.2.2⟩, frequency_le_limit p a hH hL hF hT h⟩, ⟨a.w, ?_⟩⟩
  · exact ⟨good_mul hprime rfl ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.2.1,
      hg, ha.2.2.2.2.2.2.1⟩
  · refine ⟨ha.2.2.2.2.1, hw, ?_⟩
    change a.w.val ⊔ a.common * (a.C.val * a.t.val) = ⊤
    simpa only [mul_assoc] using ha.2.2.2.2.2.2.2.1


private theorem inputData_injective {S : Set (Ideal Integer)} {p : Scales} :
    Function.Injective (@inputData S p) := by
  intro i j h
  have hg := (input_common i).symm.trans ((congrArg rowCommon h).trans (input_common j))
  have hC := congrArg RowData.C h
  have ht := congrArg RowData.t h
  have hd := congrArg RowData.d h
  have he := congrArg RowData.e h
  have hw := congrArg RowData.w h
  have hh := congrArg RowData.h h
  rcases i with ⟨⟨⟨C, t⟩, hCt⟩, ⟨d, hd'⟩, ⟨g, hg'⟩, ⟨e, he'⟩, ⟨⟨k, hk⟩, hK⟩, ⟨w, hw'⟩⟩
  rcases j with
    ⟨⟨⟨C', t'⟩, hCt'⟩, ⟨d', hd''⟩, ⟨g', hg''⟩, ⟨e', he''⟩, ⟨⟨k', hk'⟩, hK'⟩, ⟨w', hw''⟩⟩
  change C = C' at hC
  change t = t' at ht
  change d = d' at hd
  change g = g' at hg
  change e = e' at he
  change k = k' at hh
  change w = w' at hw
  subst C' t' d' g' e' k' w'
  rfl

private theorem inputOfRow_data {S : Set (Ideal Integer)} {p : Scales} (a : RowData)
    (hprime : ∀ P ∈ S, P.IsPrime) (ha : a.admissible S p.v p.L)
    (hH : 0 < p.H) (hL : 0 < p.L) (hF : 0 < p.F) (hT : 0 < p.T)
    (h : OnOutputSupport p a) :
    inputData (inputOfRow a hprime ha hH hL hF hT h) = a := by
  let i := inputOfRow a hprime ha hH hL hF hT h
  have hc : (inputData i).e.val * (inputData i).s.val = a.e.val * a.s.val :=
    congrArg Subtype.val (input_common i)
  have hs : (inputData i).s = a.s :=
    Subtype.ext (mul_left_cancel₀ a.e.property hc)
  cases a with
  | mk C t d e s w k =>
    change RowData.mk C t d e (inputData i).s w k = RowData.mk C t d e s w k
    rw [hs]

private def toOutput {S : Set (Ideal Integer)} {p : Scales}
    (i : {i : InputRow S p // OnOutputSupport p (inputData i)}) :
    transformedRows S p.v p.H p.L p.F p.T :=
  ⟨(inputData i.val, rowR (inputData i.val), rowTwist (inputData i.val)),
    ⟨input_admissible i.val, rfl, rfl, rfl⟩, i.property.1, i.property.2⟩

private theorem toOutput_injective {S : Set (Ideal Integer)} {p : Scales} :
    Function.Injective (@toOutput S p) := by
  intro i j hij
  exact Subtype.ext (inputData_injective (congrArg (fun a => a.val.1) hij))

private theorem toOutput_surjective {S : Set (Ideal Integer)} {p : Scales}
    (hprime : ∀ P ∈ S, P.IsPrime)
    (hH : 0 < p.H) (hL : 0 < p.L) (hF : 0 < p.F) (hT : 0 < p.T) :
    Function.Surjective (@toOutput S p) := by
  intro a
  have hr : rowR a.val.1 = a.val.2.1 := Subtype.ext a.property.1.2.1.symm
  have hf : rowTwist a.val.1 = a.val.2.2 := Subtype.ext a.property.1.2.2.1.symm
  have h : OnOutputSupport p a.val.1 := by
    unfold OnOutputSupport
    rw [hr, hf]
    exact a.property.2
  let i := inputOfRow a.val.1 hprime a.property.1.1 hH hL hF hT h
  have hi : inputData i = a.val.1 := inputOfRow_data _ hprime _ hH hL hF hT h
  refine ⟨⟨i, hi.symm ▸ h⟩, Subtype.ext ?_⟩
  change (inputData i, rowR (inputData i), rowTwist (inputData i)) = a.val
  rw [hi, hr, hf]

private theorem off_support_zero {S : Set (Ideal Integer)} {p : Scales}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hprime : ∀ P ∈ S, P.IsPrime) (cξ : Character M hm → ℂ) (a : RowData)
    (ha : a.admissible S p.v p.L) (hH : 0 < p.H) (hL : 0 < p.L)
    (hF : 0 < p.F) (hT : 0 < p.T) (hcI : 0 < p.cI)
    {Φ : ℝ → ℝ} {f : SchwartzMap ℂ ℂ} (hΦ : BandlimitedMajorant Φ f p.CΦ)
    (hcΦ : 4 * p.CΦ * p.v ^ 2 ≤ p.cI) (U : ℝ → ℂ) (hout : ¬ OnOutputSupport p a) :
    finalRowTerm S cξ a p.v p.cI p.T p.F p.H p.L f U = 0 := by
  unfold finalRowTerm
  rw [← finsum_zero (α := Character M hm)]
  apply finsum_congr
  intro ξ
  let r := rowR a
  let f' := rowTwist a
  let X₀ := p.L / (q r * q f')
  let cols := columnIndices S (2 * p.v * X₀) (fun _ => True)
  have hX₀ : 0 < X₀ := div_pos hL (mul_pos (q_pos _) (q_pos _))
  have hz (n : cols) : q n.val / X₀ ≤ 2 * p.v :=
    (div_le_iff₀ hX₀).mpr n.property.2.1
  have hz' (n : cols) : q n.val / X₀ = q n.val * q r * q f' / p.L := by
    dsimp only [X₀]
    rw [div_div_eq_mul_div, mul_assoc]
  have hk (n m : cols) :
      kernel f U p.cI p.T p.F p.H p.L r a.frequency (q n.val / X₀) (q m.val / X₀) = 0 := by
    have hbound := (SecondPoissonExpand.reindex S a (rowCommon a) r f' n.val m.val
      p.v p.H p.L p.F p.T p.cI hprime ha rfl rfl rfl hH hL hF hT hcI).2.2.2.2.2.2
    have hn := hz n
    have hm := hz m
    rw [hz'] at hn hm
    unfold kernel
    rw [hz', hz']
    have hzero : RadialSpec.profile (fourier f)
        (p.cI * p.T * p.F * qElement a.frequency * q r ^ 2 /
          (p.H * p.L * (q n.val * q r * q f' / p.L) * (q m.val * q r * q f' / p.L))) = 0 := by
      by_contra hnonzero
      obtain ⟨hsize, hpos, hle⟩ := hbound Φ f p.CΦ hΦ hcΦ hn hm hnonzero
      exact hout ⟨hsize, hpos, hle⟩
    rw [hzero, mul_zero]
  change ((p.cI * p.T * q r / p.L ^ 2 : ℝ) : ℂ) * rowWeight cξ a ξ *
    (∑ᶠ n : cols, ∑ᶠ m : cols,
      multiplier ξ r f' a.frequency n.val * star (multiplier ξ r f' a.frequency m.val) *
        kernel f U p.cI p.T p.F p.H p.L r a.frequency (q n.val / X₀) (q m.val / X₀)) = 0
  simp only [hk, mul_zero, finsum_zero]

private instance finiteOuter (S : Set (Ideal Integer)) (v L : ℝ) :
    Finite (outerPairs S v L) := by
  let : Finite (idealsUpTo (2 * v * L)) := ZCount.ideals_up_to_finite _
  let E := outerEmbedding (S := S) (v := v) (L := L) le_rfl
  exact Finite.of_injective E E.injective

private instance finiteInclusion (x : NonzeroIdeal) : Finite (inclusionDivisors x) :=
  finite_divisors x

private instance finiteCommon (S : Set (Ideal Integer)) (Q : NonzeroIdeal) (X : ℝ) :
    Finite (CommonColumns S Q X) :=
  finite_columns _ _ _

private instance finiteRemainder (S : Set (Ideal Integer)) (Q g : NonzeroIdeal) (X : ℝ) :
    Finite (RemainderColumns S Q g X) :=
  finite_columns _ _ _

private instance finiteFrequency (K : ℝ) : Finite (LocalFrequency K) :=
  finite_local_frequency K

private theorem sum_over_input_rows {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hv : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (cξ : Character M hm → ℂ) (p : Scales)
    (hH : 0 < p.H) (hL : 0 < p.L) (hF : 0 < p.F) (hT : 0 < p.T) (hcI : 0 < p.cI)
    (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) :
    expandedSum S cξ f U p.CΦ p.v p.cI p.T p.H p.L p.F =
      ∑ᶠ i : InputRow S p, finalRowTerm S cξ (inputData i) p.v p.cI p.T p.F p.H p.L f U := by
  let : Finite (Additive (PrimaryResidues M hm)) := group_finite M hm
  let : Fintype (Additive (PrimaryResidues M hm)) := Fintype.ofFinite _
  let : Fintype (Character M hm) := AddChar.instFintype (Additive (PrimaryResidues M hm)) ℂ
  unfold expandedSum
  rw [finsum_sigma_finite]
  apply finsum_congr
  intro Ct
  rw [finsum_sigma_finite]
  apply finsum_congr
  intro d
  rw [finsum_sigma_finite]
  apply finsum_congr
  intro g
  rw [finsum_sigma_finite]
  apply finsum_congr
  intro e
  rw [finsum_sigma_finite]
  apply finsum_congr
  intro h
  rw [finsum_swap]
  apply finsum_congr
  intro w
  unfold finalRowTerm
  apply finsum_congr
  intro ξ
  let i : InputRow S p := ⟨Ct, d, g, e, h, w⟩
  let a := inputData i
  have hg : rowCommon a = g.val := input_common i
  have hcol := final_column_sums hv hM cξ ξ (a := a) (input_admissible i)
    hH hL hF hT hcI U f
  dsimp only at hcol
  rw [hg] at hcol
  exact hcol

theorem regroup : SecondPoissonRegroupSpec.regroupStatement := by
  classical
  intro I moduli S M hm hv hM Φ f CΦ cI hΦ hcI H L F T hH hL hF _ hLF cξ hcξ
  refine ⟨?_, ?_⟩
  · intro a ξ
    exact row_weight_bound hv hM ξ a.property.1.1 (cξ ξ) (hcξ ξ)
  · intro U _ _
    have hprime : ∀ P ∈ S, P.IsPrime := fun P hP => (hv.2.2.1 P hP).2
    have hH' := zero_lt_one.trans_le hH
    have hL' := zero_lt_one.trans_le hL
    have hF' := zero_lt_one.trans_le hF
    have hT' := (mul_pos hL' hF').trans_le hLF
    have hcI' := zero_lt_one.trans_le ((le_max_left _ _).trans hcI)
    have hcΦ := (le_max_right _ _).trans hcI
    let p : Scales := ⟨I.upper, cI, T, H, L, F, CΦ⟩
    let R (i : InputRow S p) := finalRowTerm S cξ (inputData i) p.v p.cI p.T p.F p.H p.L f U
    let keep (i : InputRow S p) := OnOutputSupport p (inputData i)
    let E : {i // keep i} ≃ transformedRows S p.v p.H p.L p.F p.T :=
      Equiv.ofBijective toOutput
        ⟨toOutput_injective, toOutput_surjective hprime hH' hL' hF' hT'⟩
    calc
      _ = ∑ᶠ i, R i := sum_over_input_rows hv hM cξ p hH' hL' hF' hT' hcI' f U
      _ = ∑ᶠ i, if keep i then R i else 0 := by
        apply finsum_congr
        intro i
        by_cases hi : keep i
        · rw [ite_eq_left hi]
        · rw [ite_eq_right hi]
          exact off_support_zero hprime cξ _ (input_admissible i) hH' hL' hF' hT' hcI' hΦ hcΦ U hi
      _ = ∑ᶠ i : {i // keep i}, R i.val := (finsum_filter_finite keep R).symm
      _ = _ := by
        unfold SecondPoissonRegroupSpec.transformedSum
        rw [← finsum_comp_equiv E]
        rfl

end
end LocalUniformity.Eisenstein.SecondPoissonRegroup
