import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Refinement
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RefinementReconstruct
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Vertical
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RefinementPrepare
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RefinementReconstruct
open Filter

namespace LocalUniformity.Refinement

open StateSpec FiberSpec InvSizeSpec RefinementSpec
open MiddleGluingSpec RefinementPrepareSpec
open RefinementReconstructSpec (Glued Reconstructed reconstructStatement)

universe u v

noncomputable section

open private log_h_ge_rpow log_h_le_exp log_log_P_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
open private power_mono Q_mono powers_add one_le_Q entry_mono smooth_mono denominator_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Vertical

/-- The local length and prime scale meet the two thresholds in the vertical factorization. -/
private theorem eventuallyVerticalScales {ι : Type} {𝓕 : Filter ι}
    {t h P V : ι → ℝ} {c : ℝ} {j : ℕ}
    (hc : 0 < c) (hj : 1 ≤ j) (hg : QuantSpec.GrowthRegime 𝓕 t h P)
    (hV : ∀ᶠ x in 𝓕, c * (h x * P x ^ j) ≤ V x) (b : ℕ) :
    ∀ᶠ x in 𝓕, 2 ≤ t x ∧ Q (t x) b ≤ P x ∧
      t x ^ b ≤ Real.log (V x / P x) := by
  have hb : ∀ᶠ x in 𝓕, t x ^ b ≤ Real.log (h x) := by
    simpa only [Real.rpow_natCast] using log_h_ge_rpow hg (b : ℝ)
  have hb₁ : ∀ᶠ x in 𝓕, t x ^ (b + 1) ≤ Real.log (h x) := by
    simpa only [Real.rpow_natCast] using
      log_h_ge_rpow hg ((b + 1 : ℕ) : ℝ)
  have ht : ∀ᶠ x in 𝓕, max 2 (1 - Real.log c) ≤ t x :=
    hg.1.eventually_ge_atTop _
  filter_upwards [hg.2.1, ht, hb, hb₁, hV, log_h_le_exp hg,
    log_log_P_bounds hg] with x hpos ht hb hb₁ hV hUpper hLogP
  have ht₂ : 2 ≤ t x := (le_max_left _ _).trans ht
  have hP₀ : 0 < P x := zero_lt_one.trans hpos.2
  have hPpow : P x ≤ P x ^ j := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hpos.2.le) hP₀.le
  have hLen : c * h x ≤ V x / P x := by
    apply (le_div_iff₀ hP₀).2
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hPpow (zero_lt_one.trans hpos.1).le) hc.le).trans hV
  have hL : 0 < c * h x := mul_pos hc (zero_lt_one.trans hpos.1)
  have hLogL := Real.log_le_log hL hLen
  rw [Real.log_mul hc.ne' (zero_lt_one.trans hpos.1).ne'] at hLogL
  have hDiff : 0 ≤ t x - 1 := by linarith
  have hMult : t x - 1 ≤ t x ^ b * (t x - 1) := by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : 1 ≤ t x)) hDiff
  have hLogC : 1 - Real.log c ≤ t x := (le_max_right _ _).trans ht
  rw [pow_succ] at hb₁
  refine ⟨ht₂, ?_, by linarith⟩
  have hLogP' : Real.exp (t x / 2) ≤ Real.log (P x) :=
    (Real.exp_le_exp.mpr hLogP.1).trans_eq (Real.exp_log (Real.log_pos hpos.2))
  unfold Q power
  rw [← Real.exp_log hP₀]
  apply Real.exp_le_exp.mpr
  exact hb.trans (hUpper.trans ((Real.exp_le_exp.mpr (by linarith)).trans hLogP'))

private theorem ceil_Q_le {τ : ℝ} (hτ : 2 ≤ τ) (a : ℕ) :
    (⌈Q τ a⌉₊ : ℝ) ≤ Q τ (a + 1) := by
  calc
    _ ≤ Q τ a + 1 := (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
    _ ≤ 2 * Q τ a := by linarith [one_le_Q (zero_le_two.trans hτ) a]
    _ ≤ Real.exp 1 * Q τ a :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    _ ≤ Q τ (a + 1) := by
      unfold Q power
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by simpa using powers_add hτ 0 a)

/-- Pointwise preparation data with a single exponent for the gluing inputs. -/
private structure PreparedInput {k l : ℕ} (I : Input.{u,v} k l) (τ : ℝ) (a : ℕ) where
  M : ℕ
  R : ℕ
  positiveM : 1 ≤ M
  positiveR : 0 < R
  old_bound : I.Q₀ ≤ M
  ambient_basis : ChartSpec.RationalBasis I.B.basis M
  vertical : VerticalData I.A I.L I.B' I.g' M
  prepared : Prepared vertical R
  dimension : ((I.d + I.f : ℕ) : ℝ) ≤ τ ^ a
  model_dimension : prepared.gluingModel.dim ≤ I.d + I.f
  input_bound : (M : ℝ) ≤ Q τ a
  prepared_bound : (R : ℝ) ≤ Q τ a
  count : I.T.P / (R : ℝ) ≤ ((vertical.labels.image Subtype.val).card : ℝ)

private theorem eventuallyPrepared (prepare : prepareStatement.{u,v})
    (k l a₀ j : ℕ) (hj : 1 ≤ j) (c : ℝ) (hc : 0 < c) :
    ∃ A : ℕ, 0 < A ∧ ∀ {ι : Type} (𝓕 : Filter ι) (t h : ι → ℝ) (I : ι → Input.{u,v} k l),
      QuantSpec.GrowthRegime 𝓕 t h (fun x => (I x).T.P) →
      (∀ᶠ x in 𝓕, c * (h x * (I x).T.P ^ j) ≤ (I x).T.V) →
      (∀ᶠ x in 𝓕, (I x).HasLargeResidual (t x) a₀) →
      ∀ᶠ x in 𝓕, Nonempty (PreparedInput (I x) (t x) A) := by
  classical
  obtain ⟨cv, lengthExponent, factor⟩ := Vertical.factorization.{u,v} k l a₀
  obtain ⟨prepDepth, prepare⟩ := prepare k l
  let dimExponent := a₀ + 1
  let inputExponent := max a₀ (cv + 1)
  obtain ⟨prepExponent, budgetBound⟩ := Grids.budget.2.2 prepDepth dimExponent inputExponent
  let A := max dimExponent (max inputExponent prepExponent)
  have hdimA : dimExponent ≤ A := le_max_left _ _
  have hinA : inputExponent ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hprepA : prepExponent ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, lt_of_lt_of_le (Nat.succ_pos a₀) hdimA, ?_⟩
  intro ι 𝓕 t h I hg hV hResidual
  filter_upwards [eventuallyVerticalScales hc hj hg hV lengthExponent, hResidual] with x hScale hRes
  obtain ⟨ht, hP, hLength⟩ := hScale
  obtain ⟨⟨M₀, hM₀, hQ₀, hM₀Q, hB, hB', hLip, hLip'⟩, hd, hf,
    hBound, hBound', hN, hSub, hLaw, hCard, hPeriod, hGrids, hμ, hPair⟩ := hRes
  obtain ⟨S, Z, e, D, U, hS, he, hZlattice, hZfiltration, J, hJinj, hJexp, hJheight,
    hStructure, hOmit, hLayers, hFactors⟩ :=
    factor (t x) ht (I x).B (I x).B' (I x).F (I x).Φ (I x).g' (I x).a
      hM₀ hQ₀ hd hf hM₀Q hB hB' hBound hLip hBound' hLip' hN hP hLength
      (I x).band (I x).ν hSub hLaw hCard (I x).A (I x).L hPeriod hGrids (I x).μ hμ hPair
  let M := max M₀ ⌈Q (t x) cv⌉₊
  have hM₀M : M₀ ≤ M := le_max_left _ _
  have hM : 1 ≤ M := hM₀.trans hM₀M
  have hcvM : Q (t x) cv ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right M₀ ⌈Q (t x) cv⌉₊))
  have hMbound : (M : ℝ) ≤ Q (t x) inputExponent := by
    rw [show M = max M₀ ⌈Q (t x) cv⌉₊ from rfl, Nat.cast_max]
    exact max_le (hM₀Q.trans (Q_mono ht (le_max_left _ _)))
      ((ceil_Q_le ht cv).trans (Q_mono ht (le_max_right _ _)))
  have hdim : (((I x).d + (I x).f : ℕ) : ℝ) ≤ t x ^ dimExponent := by
    rw [Nat.cast_add]
    exact (add_le_add hd hf).trans (by simpa only [power, dimExponent, max_self] using powers_add ht a₀ a₀)
  have hM₀M' : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₀M
  have hBnew : ChartSpec.RationalBasis (I x).B.basis M :=
    fun i j r => entry_mono hM₀M' (hB i j r)
  have hB'new : (I x).B'.structureConstantsHeightAtMost M :=
    fun i j r => entry_mono hM₀M' (hB' i j r)
  have hOnS (p : ↑S) := hFactors p.val p.property
  choose ε₁ u₁ ρ₁ ε₂ u₂ ρ₂ hOnS using hOnS
  let factors (p : ↑(I x).T.labels) : Factors (I x).A.model.H (I x).G' :=
    if hp : p ∈ S then
      ⟨ε₁ ⟨p, hp⟩, ε₂ ⟨p, hp⟩, u₁ ⟨p, hp⟩, u₂ ⟨p, hp⟩, ρ₁ ⟨p, hp⟩, ρ₂ ⟨p, hp⟩⟩
    else ⟨1, 1, 1, 1, 1, 1⟩
  let W : VerticalData (I x).A (I x).L (I x).B' (I x).g' M :=
    { labels := S
      Z := Z
      dim := e
      basis := D
      subgroup := U
      dim_le := he
      lattice_eq := hZlattice
      filtration_eq := hZfiltration
      inclusion := J
      inclusion_injective := hJinj
      inclusion_exp := hJexp
      inclusion_height := fun i j => entry_mono hcvM (hJheight i j)
      structure_height := fun i j r => entry_mono hcvM (hStructure i j r)
      omission := hOmit
      subgroup_layers := by
        intro i
        obtain ⟨hr, L, n, b, hb, h₁, h₂⟩ := hLayers i
        exact ⟨hr, L, n, b, hb, fun s j => entry_mono hcvM (h₁ s j),
          fun s j => entry_mono hcvM (h₂ s j)⟩
      factors := factors
      factors_spec := by
        intro p hp
        obtain ⟨he₁, he₂, hρ₁, hρ₂, hu₁, hu₂, hu, heq⟩ := hOnS ⟨p, hp⟩
        simp only [factors, dite_eq_left hp, Factors.left, Factors.middle, Factors.right]
        exact ⟨smooth_mono hcvM he₁, smooth_mono hcvM he₂,
          denominator_mono hcvM hρ₁, denominator_mono hcvM hρ₂, hu₁, hu₂, hu, heq⟩ }
  have hCount : (I x).T.P / (M : ℝ) ≤ (W.labels.card : ℝ) :=
    (div_le_div_of_nonneg_left (I x).T.positiveP.le (Real.exp_pos _) hcvM).trans hS
  obtain ⟨w, hwDim, hwCount⟩ := prepare (I x).A (I x).L (I x).B' (I x).g' W
    hM (hQ₀.trans hM₀M) hB'new hCount
  exact ⟨{ M := M
           R := GridsSpec.budget ((I x).d + (I x).f) M prepDepth
           positiveM := hM
           positiveR := lt_of_lt_of_le (show 0 < M from hM)
             (GridsInducedCoordinates.inputHeight_le_budget hM)
           old_bound := hQ₀.trans hM₀M
           ambient_basis := hBnew
           vertical := W
           prepared := w
           dimension := hdim.trans (power_mono ht hdimA)
           model_dimension := hwDim
           input_bound := hMbound.trans (Q_mono ht hinA)
           prepared_bound := (budgetBound (t x) _ M ht hM hdim hMbound).trans (Q_mono ht hprepA)
           count := hwCount }⟩

private def PreparedInput.core {k l a : ℕ} {I : Input.{u,v} k l} {τ : ℝ}
    (D : PreparedInput I τ a) : ℝ → D.prepared.gluingModel.group.G :=
  letI := I.A.normal
  fun t => (D.prepared.quotientEquiv.symm (I.A.β t), FilteredLieGroup.AdaptedPolynomial.eval I.g' t)

/-- The reconstructed polynomials and common denominator give a state on the
exact restriction of the old grids. -/
private theorem assembleRefinement {k l a R : ℕ} {I : Input.{u,v} k l} {τ : ℝ}
    {D : PreparedInput I τ a} {S : Finset ℕ} (Z : Reconstructed D.prepared S R)
    {C : ℕ} (hCount : I.T.P / Q τ C ≤ (Z.labels.card : ℝ))
    (hR : (R : ℝ) ≤ Q τ C) : I.HasRefinement τ C := by
  let liftLabel (p : ↑(restrictGrids I.T Z.labels).labels) : ↑Z.labels :=
    ⟨originalLabel p, by
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp p.property
      exact (Subtype.ext heq : q = originalLabel p) ▸ hq⟩
  let := Z.normal
  let A' : Family (restrictGrids I.T Z.labels) I.B I.F (fun p => I.a (originalLabel p)) R :=
    { model := Z.model
      K := Z.K
      normal := Z.normal
      rationalK := Z.rationalK
      heightK := Z.heightK
      c := fun p => I.A.c (originalLabel p)
      scalarBound := fun p => I.A.scalarBound (originalLabel p)
      E := fun p => Z.E (liftLabel p)
      γ := fun p => Z.γ (liftLabel p)
      h := fun p => Z.h (liftLabel p)
      β := fun t => QuotientGroup.mk' Z.K (FilteredLieGroup.AdaptedPolynomial.eval Z.β t)
      adaptedβ := ⟨Z.β, fun _ => rfl⟩
      projects := fun p m => Z.projects (liftLabel p) m
      smooth := fun p => Z.smooth (liftLabel p)
      denominator := Z.denominator
      denominator_pos := Z.denominator_pos
      denominator_bound := Z.denominator_le
      rationalγ := fun p => Z.rational (liftLabel p)
      represents := by
        intro p m hm
        rw [I.A.represents (originalLabel p) m hm, Z.product_eq (liftLabel p) m] }
  exact ⟨Z.labels, R, A', hCount, hR, Z.dimension_drop⟩

/-- Lemma 6.1 conditional on the frozen preparation and reconstruction statements. -/
theorem refinement_conditional.{a,b}
    (prepare : prepareStatement.{a,b}) (reconstruct : reconstructStatement.{a,b}) :
    refinementStatement.{a,b} := by
  classical
  intro k l a₀ j hj c d hc hcd
  obtain ⟨A, hA, hPrepared⟩ := eventuallyPrepared prepare k l a₀ j hj c hc
  obtain ⟨B, _, glue⟩ := MiddleGluing.preservingMiddle.{a,b}
    (max k l) j hj c d A hc hcd (by exact_mod_cast hA)
  obtain ⟨reconDepth, reconstruct⟩ := reconstruct k l
  let reconExponent := max A (⌈B⌉₊ + 1)
  obtain ⟨C, budgetBound⟩ := Grids.budget.2.2 reconDepth A reconExponent
  refine ⟨C, ?_⟩
  intro ι 𝓕 t h I hg hV hResidual
  have hExists := hPrepared 𝓕 t h I hg (hV.mono fun _ hx => hx.1) hResidual
  let Good : Set ι := {x | Nonempty (PreparedInput (I x) (t x) A)}
  let 𝓕' : Filter Good := comap Subtype.val 𝓕
  have hIncl : Tendsto (Subtype.val : Good → ι) 𝓕' 𝓕 := tendsto_comap
  have hg' : QuantSpec.GrowthRegime 𝓕' (fun x : Good => t x) (fun x => h x)
      (fun x => (I x).T.P) := by
    obtain ⟨ht, hpos, hlog, K, hK, hprime⟩ := hg
    exact ⟨ht.comp hIncl, hIncl.eventually hpos, hlog.comp hIncl, K, hK,
      hIncl.eventually hprime⟩
  let D (x : Good) : PreparedInput (I x) (t x) A := Classical.choice x.property
  have hOut := glue 𝓕' (fun x => t x) (fun x => h x) (fun x => (I x).T.P)
    (fun x => (I x).T.V) (fun x => (D x).prepared.gluingModel)
    (fun x => (D x).vertical.labels.image Subtype.val) (fun x => (D x).prepared.residues)
    (fun x => (D x).core) (fun x => (D x).prepared.left) (fun x => (D x).prepared.middle)
    (fun x => (D x).prepared.right) hg' (hIncl.eventually hV) (by
    refine Eventually.of_forall fun x => ?_
    simp only [Real.rpow_natCast]
    have hR := (D x).prepared_bound
    have hRpos : (0 : ℝ) < (D x).R := by exact_mod_cast (D x).positiveR
    have hDim : ((D x).prepared.gluingModel.dim : ℝ) ≤ ((I x).d + (I x).f : ℕ) := by
      exact_mod_cast (D x).model_dimension
    refine ⟨hDim.trans (D x).dimension,
      fun i j r => entry_mono hR ((D x).prepared.targetStructure i j r), ?_,
      (D x).prepared.adapted_core,
      (div_le_div_of_nonneg_left (I x).T.positiveP.le hRpos hR).trans (D x).count, ?_⟩
    · intro i
      obtain ⟨w, hw, hwHeight⟩ := (D x).prepared.targetMiddle_height i
      exact ⟨w, hw, fun j r => entry_mono hR (hwHeight j r)⟩
    · intro p hp
      obtain ⟨hprime, hlo, hhi, hres₁, hres₂, hsmooth, hmiddle, hden, heq⟩ :=
        (D x).prepared.gluing_inputs p hp
      exact ⟨hprime, hlo, hhi, hres₁, hres₂, smooth_mono hR hsmooth, hmiddle,
        denominator_mono hR hden, heq⟩)
  have hRefined : ∀ᶠ x : Good in 𝓕', (I x).HasRefinement (t x) C := by
    filter_upwards [hOut, hg'.1.eventually_ge_atTop (2 : ℝ)] with x hx ht
    obtain ⟨S, g₀, hSub, hCard, hg₀, hFactors⟩ := hx
    let Q₂ := Real.exp (t x ^ B)
    have hGlued : Glued (D x).prepared S Q₂ := ⟨hSub, hCard, g₀, hg₀, hFactors⟩
    let H := max (D x).M (max (D x).R ⌈Q₂⌉₊)
    have hMH : (D x).M ≤ H := le_max_left _ _
    have hRH : (D x).R ≤ H := (le_max_left _ _).trans (le_max_right _ _)
    have hH : 1 ≤ H := (D x).positiveM.trans hMH
    have hQH : Q₂ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (show ⌈Q₂⌉₊ ≤ H from (le_max_right _ _).trans (le_max_right _ _)))
    have hB : ChartSpec.RationalBasis (I x).B.basis H :=
      fun i j r => entry_mono (by exact_mod_cast hMH) ((D x).ambient_basis i j r)
    have hCount : (I x).T.P / (H : ℝ) ≤ (S.card : ℝ) :=
      (div_le_div_of_nonneg_left (I x).T.positiveP.le (Real.exp_pos _) hQH).trans hCard
    have hQ₂ : Q₂ ≤ Q (t x) ⌈B⌉₊ := by
      unfold Q₂ Q power
      exact Real.exp_le_exp.mpr (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil B))
    have hCeil : (⌈Q₂⌉₊ : ℝ) ≤ (⌈Q (t x) ⌈B⌉₊⌉₊ : ℝ) := by
      exact_mod_cast Nat.ceil_mono hQ₂
    have hHbound : (H : ℝ) ≤ Q (t x) reconExponent := by
      dsimp only [H]
      simp only [Nat.cast_max, max_le_iff]
      have hA' := Q_mono ht (le_max_left A (⌈B⌉₊ + 1))
      exact ⟨(D x).input_bound.trans hA', (D x).prepared_bound.trans hA',
        hCeil.trans ((ceil_Q_le ht _).trans (Q_mono ht (le_max_right _ _)))⟩
    obtain ⟨Z⟩ := reconstruct (D x).prepared S Q₂ hGlued hH ((D x).old_bound.trans hMH)
      hMH hRH hQH hB hCount
    have hR := budgetBound (t x) _ H ht hH (D x).dimension hHbound
    have hRpos : (0 : ℝ) < GridsSpec.budget ((I x).d + (I x).f) H reconDepth := by
      exact_mod_cast (lt_of_lt_of_le (show 0 < H from hH)
        (GridsInducedCoordinates.inputHeight_le_budget (d := (I x).d + (I x).f)
          (C := reconDepth) hH))
    exact assembleRefinement Z ((div_le_div_of_nonneg_left (I x).T.positiveP.le hRpos hR).trans Z.count) hR
  have hMap : map (Subtype.val : Good → ι) 𝓕' = 𝓕 := by
    apply map_comap_of_mem
    rw [Subtype.range_val]
    exact hExists
  rw [← hMap]
  exact eventually_map.mpr hRefined

end

end LocalUniformity.Refinement

universe v8_closure_7a7f0821ea654939_u0 v8_closure_7a7f0821ea654939_u1
theorem _root_.«LocalUniformity».«Refinement».«refinement» : _root_.«LocalUniformity».«RefinementSpec».«refinementStatement».{v8_closure_7a7f0821ea654939_u0, v8_closure_7a7f0821ea654939_u1} :=
  @_root_.«LocalUniformity».«Refinement».«refinement_conditional».{v8_closure_7a7f0821ea654939_u0, v8_closure_7a7f0821ea654939_u1} (@_root_.«LocalUniformity».«RefinementPrepare».«prepare».{v8_closure_7a7f0821ea654939_u0, v8_closure_7a7f0821ea654939_u1}) (@_root_.«LocalUniformity».«RefinementReconstruct».«reconstruct».{v8_closure_7a7f0821ea654939_u0, v8_closure_7a7f0821ea654939_u1})
