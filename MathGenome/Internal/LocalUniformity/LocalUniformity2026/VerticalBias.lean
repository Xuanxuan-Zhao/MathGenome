import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.VerticalBias
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fiber
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.State
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalModels
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

namespace LocalUniformity.VerticalBias

open scoped BigOperators Topology commutatorElement ENNReal
open Filter MeasureTheory StateSpec FiberSpec VerticalBiasSpec

universe u v

noncomputable section

/-- The finite enumeration gives precisely the integers in the prime grid. -/
theorem mem_gridSamples (T : TranslatedGrids) (p : ↑T.labels) (m : ℤ) :
    m ∈ gridSamples T p ↔ gridWindow T p m := by
  classical
  unfold gridSamples
  rw [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hm
  have hp : 1 ≤ (p.val : ℤ) := by exact_mod_cast (T.prime p).one_lt.le
  have hr : 1 ≤ (T.r p : ℤ) := by exact_mod_cast (T.residue p).1
  have hrp : (T.r p : ℤ) ≤ (p.val : ℤ) := by exact_mod_cast (T.residue p).2
  obtain ⟨hlo, hhi⟩ := hm
  constructor
  · by_contra! hneg
    have hm' : m ≤ -1 := by omega
    have hx := mul_le_mul_of_nonneg_left hm' (show 0 ≤ (p.val : ℤ) by omega)
    simp only [mul_neg, mul_one] at hx
    omega
  · have hm' : 0 ≤ m := by
      by_contra! hneg
      have hx := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega)
        (show 0 ≤ (p.val : ℤ) by omega)
      simp only [mul_neg, mul_one] at hx
      omega
    have hx := mul_le_mul_of_nonneg_right hp hm'
    simp only [one_mul] at hx
    omega

/-- At most one sample per step, with a single endpoint loss. -/
theorem gridSamples_card_mul (T : TranslatedGrids) (p : ↑T.labels) :
    (p.val : ℝ) * ((gridSamples T p).card : ℝ) ≤ (T.N : ℝ) + p.val := by
  classical
  let n : ℕ := T.N / p.val
  have hp : 0 < p.val := (T.prime p).pos
  have hcontain : gridSamples T p ⊆ Finset.Icc (0 : ℤ) (n : ℤ) := by
    intro m hm
    have hm₀ := ((Finset.mem_Icc.mp (Finset.mem_filter.mp
      (show m ∈ (Finset.Icc 0 (T.N : ℤ)).filter (gridWindow T p) from hm)).1).1)
    have hhi := ((mem_gridSamples T p m).mp hm).2
    have hr : 0 ≤ (T.r p : ℤ) := by positivity
    have hx : (p.val : ℤ) * m ≤ (T.N : ℤ) := by omega
    have hmnat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm₀
    have hnat : p.val * m.toNat ≤ T.N := by exact_mod_cast (hmnat.symm ▸ hx)
    have hdiv : m.toNat ≤ n := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hnat)
    refine Finset.mem_Icc.mpr ⟨hm₀, ?_⟩
    exact hmnat ▸ (by exact_mod_cast hdiv)
  have hc : (gridSamples T p).card ≤ n + 1 := by
    simpa [Int.card_Icc] using Finset.card_le_card hcontain
  have hmul : p.val * n ≤ T.N := by
    simpa only [n, Nat.mul_comm] using Nat.div_mul_le_self T.N p.val
  have hnat : p.val * (gridSamples T p).card ≤ T.N + p.val := by
    calc
      _ ≤ p.val * (n + 1) := Nat.mul_le_mul_left _ hc
      _ = p.val * n + p.val := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.add_le_add_right hmul _
  exact_mod_cast hnat

/-- A weighted mean of sizeable modulus supplies many labels with an
individual correlation of at least half the mean's lower bound. -/
theorem retain_labels {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    {W R δ : ℝ} (hW : 0 < W) (hR : 0 < R) (hδ : 0 < δ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ W) (hs : ∑ i, w i ≤ 1)
    (hz : ∀ i, ‖z i‖ ≤ R) (hmean : δ ≤ ‖∑ i, (w i : ℂ) * z i‖) :
    ∃ S : Finset ι, δ / (2 * W * R) ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, δ / 2 ≤ ‖z i‖ := by
  classical
  let S : Finset ι := Finset.univ.filter fun i => δ / 2 ≤ ‖z i‖
  have hS (i : ι) : i ∈ S ↔ δ / 2 ≤ ‖z i‖ := by simp [S]
  have hsum : ‖∑ i, (w i : ℂ) * z i‖ ≤ ∑ i, w i * ‖z i‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
      using norm_sum_le Finset.univ (fun i => (w i : ℂ) * z i)
  have hpt (i : ι) : w i * ‖z i‖ ≤ (δ / 2) * w i + if i ∈ S then W * R else 0 := by
    by_cases hm : i ∈ S
    · rw [ite_eq_left hm]
      have hh := mul_le_mul (hw' i) (hz i) (norm_nonneg _) hW.le
      linarith [mul_nonneg (show 0 ≤ δ / 2 by positivity) (hw i)]
    · rw [ite_eq_right hm, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge ((hS i).not.mp hm))) (hw i)
  have hb : δ ≤ δ / 2 + (S.card : ℝ) * (W * R) := by
    calc
      _ ≤ ∑ i, w i * ‖z i‖ := hmean.trans hsum
      _ ≤ ∑ i, ((δ / 2) * w i + if i ∈ S then W * R else 0) := Finset.sum_le_sum fun i _ => hpt i
      _ = (δ / 2) * (∑ i, w i) + (S.card : ℝ) * (W * R) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
        simp
      _ ≤ _ := add_le_add_left (mul_le_of_le_one_right (show 0 ≤ δ / 2 by positivity) hs) _
  refine ⟨S, (div_le_iff₀ (by positivity)).mpr ?_, fun i hi => (hS i).mp hi⟩
  nlinarith


section Residual

variable {G G' : NilpotentLieGroup.{u,v}} {k l d Q₀ : ℕ}
    {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
    (A : Family T B F a Q₀) (L : Cover A) (μ : @Measure (Fibre L) (borel _))

/-- The contribution of one label, normalized by the real grid length. -/
def labelCorrelation (Φ : X'.Quotient → ℂ) (g' : X'.AdaptedPolynomial)
    (p : ↑T.labels) : ℂ :=
  (((p.val : ℝ) / T.V : ℝ) : ℂ) *
    ∑ m ∈ gridSamples T p, (a p m - averagedAtom A L.star L.plus L.samples μ p m) *
      conjugate (Φ (QuotientGroup.mk
        (FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T p m))))

private theorem averagedAtom_norm_le_one (hF : ∀ x, ‖F x‖ ≤ 1)
    (hμ : FibreProbability (Intersection L) A.K μ) (p : ↑T.labels) (m : ℤ) :
    ‖averagedAtom A L.star L.plus L.samples μ p m‖ ≤ 1 := by
  let : MeasurableSpace (Fibre L) := borel _
  let : IsProbabilityMeasure μ := hμ.1.1
  unfold averagedAtom fibreAverage fibreIntegral
  rw [norm_mul]
  have hbound : ‖∫ z : Fibre L,
      ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F
        ((FilteredLieGroup.AdaptedPolynomial.eval (A.E p)) m)
        ((FilteredLieGroup.AdaptedPolynomial.eval (A.γ p)) m)
        (fibrePoint (Intersection L) A.K
          (QuotientGroup.mk (s := Intersection L)
            ((FilteredLieGroup.AdaptedPolynomial.eval (A.h p)) m)).out z) ∂μ‖ ≤ 1 := by
    simpa [ShiftedTestSpec.shiftedTest] using
      (norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
        (Filter.Eventually.of_forall fun z : Fibre L => hF (QuotientGroup.mk
          ((FilteredLieGroup.AdaptedPolynomial.eval (A.E p)) m *
            A.model.incl (fibrePoint (Intersection L) A.K
              (QuotientGroup.mk (s := Intersection L)
                ((FilteredLieGroup.AdaptedPolynomial.eval (A.h p)) m)).out z).out *
            ((FilteredLieGroup.AdaptedPolynomial.eval (A.γ p)) m)))))
  exact (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans
    (by simpa only [mul_one] using A.scalarBound p)

private theorem norm_labelCorrelation_le (Φ : X'.Quotient → ℂ) (g' : X'.AdaptedPolynomial)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hΦ : ∀ x, ‖Φ x‖ ≤ 1)
    (hμ : FibreProbability (Intersection L) A.K μ)
    (hV : 1 ≤ T.V) (hP : T.P ≤ T.V) (hN : (T.N : ℝ) ≤ T.V + 1) (p : ↑T.labels) :
    ‖labelCorrelation A L μ Φ g' p‖ ≤ 8 := by
  let z : ℤ → ℂ := fun m => (a p m - averagedAtom A L.star L.plus L.samples μ p m) *
    conjugate (Φ (QuotientGroup.mk
      (FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T p m))))
  have hz (m : ℤ) (hm : m ∈ gridSamples T p) : ‖z m‖ ≤ 2 := by
    have ha : ‖a p m‖ ≤ 1 := by
      rw [A.represents p m ((mem_gridSamples T p m).mp hm), norm_mul]
      exact (mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)).trans
        (by simpa only [mul_one] using A.scalarBound p)
    have hres := (norm_sub_le (a p m) _).trans
      (add_le_add ha (averagedAtom_norm_le_one A L μ hF hμ p m))
    change ‖(a p m - _) * conjugate (Φ _)‖ ≤ 2
    rw [norm_mul, show ∀ w : ℂ, ‖conjugate w‖ = ‖w‖ from Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (hΦ _) (norm_nonneg _)).trans (by norm_num at hres ⊢; exact hres)
  have hsum : ‖∑ m ∈ gridSamples T p, z m‖ ≤ 2 * ((gridSamples T p).card : ℝ) := by
    calc
      _ ≤ ∑ m ∈ gridSamples T p, ‖z m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ gridSamples T p, (2 : ℝ) := Finset.sum_le_sum hz
      _ = _ := by simp [mul_comm]
  have hp : (p.val : ℝ) ≤ 2 * T.P := (T.band p).2
  change ‖((↑((p.val : ℝ) / T.V)) : ℂ) * ∑ m ∈ gridSamples T p, z m‖ ≤ 8
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ T.positiveV]
  nlinarith [gridSamples_card_mul T p]

/-- Extract the labels with large individual unweighted grid correlations.
The full-band probability law controls the cardinality loss. -/
theorem retain_residual_labels
    (Φ : X'.Quotient → ℂ) (g' : X'.AdaptedPolynomial)
    (hF : ∀ x, ‖F x‖ ≤ 1) (hΦ : ∀ x, ‖Φ x‖ ≤ 1)
    (hμ : FibreProbability (Intersection L) A.K μ)
    (hV : 1 ≤ T.V) (hP : T.P ≤ T.V) (hN : (T.N : ℝ) ≤ T.V + 1)
    (band : Finset ℕ) (ν : ℕ → ℝ) (hsub : T.labels ⊆ band)
    (hν : QuantSpec.PrimeBandLaw T.P band ν)
    {δ : ℝ} (hδ : 0 < δ) (hmean : δ ≤ ‖residualPairing A L μ ν Φ g'‖) :
    ∃ S : Finset ↑T.labels, δ * (band.card : ℝ) / 32 ≤ (S.card : ℝ) ∧
      ∀ p ∈ S, δ / 2 ≤ ‖labelCorrelation A L μ Φ g' p‖ := by
  have hband : 0 < band.card := by
    by_contra! h
    have he : band = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simpa [he] using hν.1.2
  have hcard : (0 : ℝ) < band.card := by exact_mod_cast hband
  have hw (p : ↑T.labels) : 0 ≤ ν p.val := hν.1.1 _ (hsub p.property)
  have hw' (p : ↑T.labels) : ν p.val ≤ 2 / (band.card : ℝ) :=
    (hν.2 _ (hsub p.property)).2.2.2.2
  have hs : ∑ p : ↑T.labels, ν p.val ≤ 1 := by
    rw [← Finset.sum_subtype T.labels (fun _ => Iff.rfl) ν, ← hν.1.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hν.1.1 p hp
  have hp : (∑ p : ↑T.labels, (ν p.val : ℂ) * labelCorrelation A L μ Φ g' p) =
      residualPairing A L μ ν Φ g' := by
    unfold residualPairing labelCorrelation
    congr 1
    ext p
    rw [← mul_assoc]
    push_cast
    rw [mul_div_assoc]
  rw [← hp] at hmean
  obtain ⟨S, hS, hpoint⟩ := retain_labels (fun p : ↑T.labels => ν p.val)
    (labelCorrelation A L μ Φ g') (show 0 < 2 / (band.card : ℝ) by positivity)
      (by norm_num : 0 < (8 : ℝ)) hδ hw hw' hs
      (norm_labelCorrelation_le A L μ Φ g' hF hΦ hμ hV hP hN) hmean
  refine ⟨S, ?_, hpoint⟩
  convert hS using 1
  field_simp
  norm_num

end Residual

/-- Uniform freezing error on a finite set leaves a cell with a large
correlation. The conclusion controls its size even when the partition has
short boundary cells. -/
theorem retain_frozen_cell {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (cell : ι → κ) (f : ι → ℂ) (frozen : κ → ι → ℂ)
    {δ ε R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (herror : ∀ x ∈ s, ‖f x - frozen (cell x) x‖ ≤ ε)
    (hbound : ∀ x ∈ s, ‖frozen (cell x) x‖ ≤ R)
    (hmean : δ + (s.card : ℝ) * ε ≤ ‖∑ x ∈ s, f x‖) :
    ∃ c ∈ s.image cell,
      let S := s.filter (fun x => cell x = c)
      let L := δ / ((s.image cell).card : ℝ)
      L ≤ ‖∑ x ∈ S, frozen c x‖ ∧ L / R ≤ (S.card : ℝ) := by
  classical
  have happrox : ‖∑ x ∈ s, (f x - frozen (cell x) x)‖ ≤ (s.card : ℝ) * ε := by
    calc
      _ ≤ ∑ x ∈ s, ‖f x - frozen (cell x) x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ s, ε := Finset.sum_le_sum herror
      _ = _ := by simp
  rw [Finset.sum_sub_distrib] at happrox
  have hret : δ ≤ ‖∑ x ∈ s, frozen (cell x) x‖ := by
    have ht := norm_sub_le (∑ x ∈ s, f x - ∑ x ∈ s, frozen (cell x) x)
      (-(∑ x ∈ s, frozen (cell x) x))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
    linarith
  let cells := s.image cell
  have hn : cells.Nonempty := by
    by_contra h
    have h0 : cells = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hs : s = ∅ := Finset.image_eq_empty.mp h0
    simp [hs] at hret
    exact (not_le_of_gt hδ) hret
  let total (c : κ) := ∑ x ∈ s.filter (fun x => cell x = c), frozen c x
  have htotal : ∑ c ∈ cells, total c = ∑ x ∈ s, frozen (cell x) x := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem cell hx)]
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  have hpos : (0 : ℝ) < cells.card := by exact_mod_cast hn.card_pos
  have hsum : (cells.card : ℝ) * (δ / cells.card) ≤ ∑ c ∈ cells, ‖total c‖ := by
    rw [mul_div_cancel₀ _ hpos.ne']
    exact hret.trans (htotal ▸ norm_sum_le cells total)
  obtain ⟨c, hc, hbig⟩ := Finset.exists_le_of_sum_le (f := fun _ => δ / (cells.card : ℝ)) (g := fun c => ‖total c‖) hn (by
    simpa [nsmul_eq_mul] using hsum)
  refine ⟨c, hc, hbig, (div_le_iff₀ hR).mpr (hbig.trans ?_)⟩
  calc
    ‖total c‖ ≤ ∑ x ∈ s.filter (fun x => cell x = c), ‖frozen c x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ s.filter (fun x => cell x = c), R :=
      Finset.sum_le_sum fun x hx => by
        obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
        simpa only [he] using hbound x hx
    _ = _ := by simp

/-- A residue class in a closed integer interval, in the indexing convention
used by the progression mean in Result V. -/
theorem residue_interval (lo hi r : ℤ) (D : ℕ) (hD : 0 < D) :
    ∃ (a : ℤ) (n : ℕ) (emb : ℤ ↪ ℤ),
      (∀ j, emb j = a + (D : ℤ) * j) ∧
      (Finset.Icc lo hi).filter (fun m => m ≡ r [ZMOD (D : ℤ)]) =
        (Finset.Icc (1 : ℤ) (n : ℤ)).map emb := by
  classical
  have hD' : 0 < (D : ℤ) := by exact_mod_cast hD
  let v := (lo - 1 - r) / (D : ℤ)
  let w := (hi - r) / (D : ℤ)
  let a := r + (D : ℤ) * v
  let n := (w - v).toNat
  let emb : ℤ ↪ ℤ := ⟨fun j => a + (D : ℤ) * j, by
    intro x y h
    exact mul_left_cancel₀ hD'.ne' (add_left_cancel h)⟩
  refine ⟨a, n, emb, fun _ => rfl, ?_⟩
  ext m
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map]
  constructor
  · rintro ⟨⟨hmlo, hmhi⟩, hmr⟩
    obtain ⟨t, ht⟩ := hmr.symm.dvd
    have hm : m = r + (D : ℤ) * t := by linarith
    have hv : v < t := (Int.ediv_lt_iff_lt_mul hD').mpr (by rw [mul_comm]; linarith)
    have hw : t ≤ w := (Int.le_ediv_iff_mul_le hD').mpr (by rw [mul_comm]; linarith)
    refine ⟨t - v, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · change t - v ≤ ((w-v).toNat : ℤ)
      omega
    · change r + (D : ℤ) * v + (D : ℤ) * (t-v) = m
      rw [hm]
      ring
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    have hv : v < v+j := by omega
    have hw : v+j ≤ w := by
      change j ≤ ((w-v).toNat : ℤ) at hj₂
      omega
    have hlo := (Int.ediv_lt_iff_lt_mul hD').mp hv
    have hhi := (Int.le_ediv_iff_mul_le hD').mp hw
    change lo - 1 - r < (v+j) * (D : ℤ) at hlo
    change (v+j) * (D : ℤ) ≤ hi - r at hhi
    have eq : emb j = r + (v+j) * (D : ℤ) := by
      change r + (D : ℤ) * v + (D : ℤ) * j = _
      ring
    rw [eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    exact ⟨v+j, by ring⟩

/-- The full grid in the translated variable is a closed integer interval. -/
theorem gridSamples_eq_interval (T : TranslatedGrids) (p : ↑T.labels) :
    gridSamples T p = Finset.Icc 0 ((T.N - (T.r p : ℤ)) / (p.val : ℤ)) := by
  classical
  have hp : 0 < (p.val : ℤ) := by exact_mod_cast (T.prime p).pos
  have hr : 1 ≤ (T.r p : ℤ) := by exact_mod_cast (T.residue p).1
  ext m
  constructor
  · intro hm
    have hm₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (show m ∈ (Finset.Icc 0 (T.N : ℤ)).filter (gridWindow T p) from hm)).1).1
    have hhi := ((mem_gridSamples T p m).mp hm).2
    refine Finset.mem_Icc.mpr ⟨hm₀, (Int.le_ediv_iff_mul_le hp).mpr ?_⟩
    rw [mul_comm]
    omega
  · intro hm
    obtain ⟨hm₀, hhi⟩ := Finset.mem_Icc.mp hm
    apply (mem_gridSamples T p m).mpr
    have hp₀ : 0 ≤ (p.val : ℤ) * m := mul_nonneg hp.le hm₀
    have h := (Int.le_ediv_iff_mul_le hp).mp hhi
    rw [mul_comm] at h
    exact ⟨by omega, by omega⟩

/-- Cutting the translated grid by equal integer blocks and the rational
decoration period yields progressions usable by Result V. -/
theorem grid_cell_progression (T : TranslatedGrids) (p : ↑T.labels)
    (q : ℤ) (hq : 0 < q) (D : ℕ) (hD : 0 < D) (c : ℤ × ℤ)
    (hc : c.2 % (D : ℤ) = c.2) :
    ∃ (a : ℤ) (n : ℕ) (emb : ℤ ↪ ℤ),
      (∀ j, emb j = a + (D : ℤ) * j) ∧
      (gridSamples T p).filter (fun m => (m / q, m % (D : ℤ)) = c) =
        (Finset.Icc (1 : ℤ) (n : ℤ)).map emb := by
  classical
  let lo : ℤ := max 0 (c.1 * q)
  let hi : ℤ := min (((T.N : ℤ) - (T.r p : ℤ)) / p.val) ((c.1+1) * q - 1)
  have hS : (gridSamples T p).filter (fun m => (m / q, m % (D : ℤ)) = c) =
      (Finset.Icc lo hi).filter (fun m => m ≡ c.2 [ZMOD (D : ℤ)]) := by
    ext m
    simp only [gridSamples_eq_interval T p, Finset.mem_filter, Finset.mem_Icc, lo, hi,
      max_le_iff, le_min_iff, Int.ModEq, hc]
    have hq₁ : c.1 ≤ m / q ↔ c.1 * q ≤ m := Int.le_ediv_iff_mul_le hq
    have hq₂ : m / q < c.1 + 1 ↔ m < (c.1 + 1) * q := Int.ediv_lt_iff_lt_mul hq
    grind
  obtain ⟨a, n, emb, he, h⟩ := residue_interval lo hi c.2 D hD
  exact ⟨a, n, emb, he, hS.trans h⟩

/-- The number of occupied block and residue pairs is bounded by the
length of the mesh index interval times the period. -/
theorem block_residue_count (s : Finset ℤ) {U q : ℤ} (hs : s ⊆ Finset.Icc 0 U)
    (hq : 0 < q) (D : ℕ) (hD : 0 < D) :
    (s.image (fun m => (m / q, m % (D : ℤ)))).card ≤ (U / q + 1).toNat * D := by
  have hd : (0 : ℤ) < D := by exact_mod_cast hD
  have hsub : s.image (fun m => (m / q, m % (D : ℤ))) ⊆
      (Finset.Icc 0 (U / q)).product (Finset.Ico 0 (D : ℤ)) := by
    intro c hc
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hs hm)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.ediv_nonneg hlo hq.le,
      Int.ediv_le_ediv hq hhi⟩, Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hd.ne',
        Int.emod_lt_of_pos _ hd⟩⟩
  have h := Finset.card_le_card hsub
  change _ ≤ ((Finset.Icc (0 : ℤ) (U / q)) ×ˢ (Finset.Ico 0 (D : ℤ))).card at h
  simpa only [Finset.card_product, Int.card_Icc, Int.card_Ico, sub_zero, Int.toNat_natCast] using h

open private shiftedContinuous period_modEq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fiber
open private quotientDistance_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private continuous_of_quotientDistance_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.State

section Freeze

variable {G : NilpotentLieGroup.{u,v}} {k d Q₀ : ℕ}
    {X : FilteredNilmanifold G k} {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
    (A : Family T B F a Q₀) (L : Cover A) (μ : @Measure (Fibre L) (borel _))

/-- The residual test with both decorations sampled at a single point of the
progression. The trajectory and its fibre remain at the original index. -/
def frozenResidual (p : ↑T.labels) (m₀ m : ℤ) : ℂ :=
  let u := FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m₀
  let y : L.plus := ⟨FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m₀, L.samples p m₀⟩
  let x := QuotientGroup.mk (s := Intersection L)
    (FilteredLieGroup.AdaptedPolynomial.eval (A.h p) m)
  let F₀ := ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F u y
  A.c p * (F₀ x - fibreAverage (Intersection L) A.K μ F₀ x)

/-- Right decorations in one residue class agree on the shifted observable.
The error from freezing the left decoration is measured before applying any
of the right factors. -/
theorem freeze_residual_error (hμ : FibreProbability (Intersection L) A.K μ)
    (hF : ∀ x, ‖F x‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y)
    (p : ↑T.labels) {m₀ m : ℤ} (hm : gridWindow T p m)
    (hmod : m ≡ m₀ [ZMOD (L.period : ℤ)]) :
    ‖a p m - averagedAtom A L.star L.plus L.samples μ p m - frozenResidual A L μ p m₀ m‖ ≤
      2 * C * B.chainDistance (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m)
        (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m₀) := by
  let u := FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m
  let u₀ := FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m₀
  let y : L.plus := ⟨FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m, L.samples p m⟩
  let y₀ : L.plus := ⟨FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m₀, L.samples p m₀⟩
  let x := QuotientGroup.mk (s := Intersection L)
    (FilteredLieGroup.AdaptedPolynomial.eval (A.h p) m)
  let F₁ := ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F u y
  let F₀ := ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F u₀ y₀
  let E := C * B.chainDistance u u₀
  have hcos : QuotientGroup.mk (s := L.star.subgroupOf L.plus) y = QuotientGroup.mk y₀ := by
    have h := period_modEq (L.periodic p) hmod
    apply QuotientGroup.eq.mpr
    change (y : G.G)⁻¹ * (y₀ : G.G) ∈ L.star
    exact QuotientGroup.eq.mp h
  have hpoint (z : A.model.H.G ⧸ Intersection L) : ‖F₁ z - F₀ z‖ ≤ E := by
    unfold F₁ F₀
    rw [ShiftedTest.residue _ _ _ _ L.star_le _ _ _ _ _ hcos]
    unfold ShiftedTestSpec.shiftedTest
    refine (hLip _ _).trans (mul_le_mul_of_nonneg_left (quotientDistance_le B _ _) hC) |>.trans_eq ?_
    rw [mul_assoc, mul_assoc, ChainMetric.chainDistance_mul_right]
  let avg := fibreAverage (Intersection L) A.K μ
  have havg : ‖avg F₁ x - avg F₀ x‖ ≤ E := by
    let : MeasurableSpace (Fibre L) := borel _
    let : BorelSpace (Fibre L) := ⟨rfl⟩
    let : IsProbabilityMeasure μ := hμ.1.1
    have hFc := continuous_of_quotientDistance_bound B F C hC hLip
    have hI (v : G.G) (w : L.plus) : Integrable
        (fun z => ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F v w
          (fibrePoint (Intersection L) A.K x.out z)) μ := by
      apply Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1)
      · exact ((shiftedContinuous L hFc v w).comp
          (State.fibreContinuous (Intersection L) A.K x.out)).stronglyMeasurable.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun _ => hF _
    change ‖(∫ z : Fibre L, F₁ (fibrePoint (Intersection L) A.K x.out z) ∂μ) -
      (∫ z : Fibre L, F₀ (fibrePoint (Intersection L) A.K x.out z) ∂μ)‖ ≤ E
    rw [← integral_sub (hI u y) (hI u₀ y₀)]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun z : Fibre L => hpoint (fibrePoint (Intersection L) A.K x.out z)))
  have ha : a p m = A.c p * F₁ x := by
    unfold F₁ x
    rw [ShiftedTest.representative _ _ _ _ L.star_le L.le_plus L.normal _ le_rfl]
    exact A.represents p m hm
  have he : a p m - averagedAtom A L.star L.plus L.samples μ p m - frozenResidual A L μ p m₀ m =
      A.c p * ((F₁ x - F₀ x) - (avg F₁ x - avg F₀ x)) := by
    rw [ha]
    change A.c p * F₁ x - A.c p * avg F₁ x - A.c p * (F₀ x - avg F₀ x) = _
    ring
  rw [he, norm_mul]
  have hb : ‖(F₁ x - F₀ x) - (avg F₁ x - avg F₀ x)‖ ≤ E + E :=
    (norm_sub_le ..).trans (add_le_add (hpoint x) havg)
  calc
    _ ≤ 1 * (E + E) := mul_le_mul (A.scalarBound p) hb (norm_nonneg _) zero_le_one
    _ = _ := by dsimp [E, u, u₀]; ring

private theorem frozenResidual_norm (hμ : FibreProbability (Intersection L) A.K μ)
    (hF : ∀ x, ‖F x‖ ≤ 1) (p : ↑T.labels) (m₀ m : ℤ) :
    ‖frozenResidual A L μ p m₀ m‖ ≤ 2 := by
  unfold frozenResidual
  dsimp only
  rw [norm_mul]
  have hn : ‖fibreAverage (Intersection L) A.K μ
      (ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F
        (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m₀)
        (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m₀))
      (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval (A.h p) m))‖ ≤ 1 := by
    let : MeasurableSpace (Fibre L) := borel _
    let : IsProbabilityMeasure μ := hμ.1.1
    unfold fibreAverage fibreIntegral
    simp only [ShiftedTestSpec.shiftedTest]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (Filter.Eventually.of_forall fun _ => hF _))
  apply (mul_le_mul_of_nonneg_right (A.scalarBound p) (norm_nonneg _)).trans
  rw [one_mul]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (hF _) hn).trans (by norm_num)

/-- Retain a long progression after freezing the left-hand factors. The mesh
hypothesis bounds their variation inside each of the integer blocks. -/
theorem retain_frozen_progression (hμ : FibreProbability (Intersection L) A.K μ)
    (hF : ∀ x, ‖F x‖ ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y)
    (p : ↑T.labels) (q : ℤ) (hq : 0 < q) (w : ℤ → ℂ) (hw : ∀ m, ‖w m‖ ≤ 1)
    {δ ε : ℝ} (hδ : 0 < δ)
    (hmesh : ∀ m ∈ gridSamples T p, ∀ m₀ ∈ gridSamples T p, m / q = m₀ / q →
      2 * C * B.chainDistance (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m)
        (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m₀) ≤ ε)
    (hmean : δ + ((gridSamples T p).card : ℝ) * ε ≤
      ‖∑ m ∈ gridSamples T p, (a p m - averagedAtom A L.star L.plus L.samples μ p m) * w m‖) :
    let label (m : ℤ) := (m / q, m % (L.period : ℤ))
    let cells := (gridSamples T p).image label
    ∃ (m₀ a₀ : ℤ) (n : ℕ),
      m₀ ∈ gridSamples T p ∧
      (∀ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), a₀ + (L.period : ℤ) * j ∈ gridSamples T p) ∧
      δ / ((cells.card : ℝ) * 2) ≤ (n : ℝ) ∧
      δ / (cells.card : ℝ) ≤
        ‖∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          frozenResidual A L μ p m₀ (a₀ + (L.period : ℤ) * j) *
            w (a₀ + (L.period : ℤ) * j)‖ := by
  classical
  dsimp only
  let s := gridSamples T p
  let label (m : ℤ) := (m / q, m % (L.period : ℤ))
  let cells := s.image label
  have hrep (c : ℤ × ℤ) (hc : c ∈ cells) : ∃ m ∈ s, label m = c :=
    Finset.mem_image.mp hc
  let rep (c : ℤ × ℤ) : ℤ := if hc : c ∈ cells then (hrep c hc).choose else 0
  have hrep_spec (c : ℤ × ℤ) (hc : c ∈ cells) : rep c ∈ s ∧ label (rep c) = c := by
    change (if hc : c ∈ cells then (hrep c hc).choose else 0) ∈ s ∧
      label (if hc : c ∈ cells then (hrep c hc).choose else 0) = c
    simp only [dite_eq_left hc]
    exact (hrep c hc).choose_spec
  let f (m : ℤ) : ℂ := (a p m - averagedAtom A L.star L.plus L.samples μ p m) * w m
  let z (c : ℤ × ℤ) (m : ℤ) : ℂ := frozenResidual A L μ p (rep c) m * w m
  have hz (m : ℤ) : ‖z (label m) m‖ ≤ 2 := by
    calc
      _ = ‖frozenResidual A L μ p (rep (label m)) m‖ * ‖w m‖ := norm_mul ..
      _ ≤ ‖frozenResidual A L μ p (rep (label m)) m‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (hw m)
      _ ≤ 2 := frozenResidual_norm A L μ hμ hF _ _ _
  have herror (m : ℤ) (hm : m ∈ s) : ‖f m - z (label m) m‖ ≤ ε := by
    let m₀ := rep (label m)
    obtain ⟨hm₀, he⟩ := hrep_spec (label m) (Finset.mem_image_of_mem label hm)
    have hmod : m ≡ m₀ [ZMOD (L.period : ℤ)] := (congrArg Prod.snd he).symm
    have hdiv : m / q = m₀ / q := (congrArg Prod.fst he).symm
    change ‖(a p m - averagedAtom A L.star L.plus L.samples μ p m) * w m -
      frozenResidual A L μ p m₀ m * w m‖ ≤ ε
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw m)).trans
      ((freeze_residual_error A L μ hμ hF C hC hLip p ((mem_gridSamples T p m).mp hm)
        hmod).trans (hmesh m hm m₀ hm₀ hdiv))
  obtain ⟨c, hc, hbig, hsize⟩ := retain_frozen_cell s label f z
    hδ (by norm_num : 0 < (2 : ℝ)) herror (fun m _ => hz m) hmean
  obtain ⟨hm₀, he⟩ := hrep_spec c hc
  have hc' : c.2 % (L.period : ℤ) = c.2 := by
    rw [← he]
    exact Int.emod_emod ..
  obtain ⟨a₀, n, emb, hemb, hcell⟩ := grid_cell_progression T p q hq L.period L.period_pos c hc'
  have hcard : (s.filter (fun m => label m = c)).card = n := by
    change ((gridSamples T p).filter (fun m => (m / q, m % (L.period : ℤ)) = c)).card = n
    rw [hcell, Finset.card_map, Int.card_Icc]
    simp
  have hsum : (∑ m ∈ s.filter (fun m => label m = c), z c m) =
      ∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        frozenResidual A L μ p (rep c) (a₀ + (L.period : ℤ) * j) *
          w (a₀ + (L.period : ℤ) * j) := by
    change (∑ m ∈ (gridSamples T p).filter (fun m => (m / q, m % (L.period : ℤ)) = c),
      z c m) = _
    rw [hcell, Finset.sum_map]
    simp only [z, hemb]
  refine ⟨rep c, a₀, n, hm₀, ?_, ?_, hsum ▸ hbig⟩
  · intro j hj
    have hm : emb j ∈ (gridSamples T p).filter (fun m => (m / q, m % (L.period : ℤ)) = c) := by
      rw [hcell]
      exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
    rw [← hemb]
    exact (Finset.mem_filter.mp hm).1
  · change (δ / (cells.card : ℝ)) / 2 ≤ _ at hsize
    rwa [hcard, div_div] at hsize

end Freeze



/-- All translated samples lie inside the real interval on which the left
factor is smooth. The residue is at least one, absorbing the rounding of N. -/
theorem grid_sample_real_window (T : TranslatedGrids) (p : ↑T.labels)
    (hN : (T.N : ℝ) ≤ T.V + 1) {m : ℤ} (hm : m ∈ gridSamples T p) :
    (m : ℝ) ∈ Set.Icc 0 (T.V / T.P) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast (T.prime p).pos
  have hr : 1 ≤ (T.r p : ℝ) := by exact_mod_cast (T.residue p).1
  have hm₀ : 0 ≤ (m : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp ((gridSamples_eq_interval T p) ▸ hm)).1
  have hhi₀ := ((mem_gridSamples T p m).mp hm).2
  have hhi : (T.r p : ℝ) + (p.val : ℝ) * (m : ℝ) ≤ T.N := by exact_mod_cast hhi₀
  refine ⟨hm₀, (le_div_iff₀ T.positiveP).mpr ?_⟩
  have hp' := mul_le_mul_of_nonneg_right (T.band p).1 hm₀
  rw [mul_comm]
  linarith

/-- A mesh of integer width close to H/R has a controlled number of cells,
and points in a common block differ by at most H/R. -/
theorem mesh_on_integer_window (s : Finset ℤ) {H R : ℝ}
    (hs : ∀ m ∈ s, (m : ℝ) ∈ Set.Icc 0 H) (hR : 1 ≤ R) (hH : 2 * R ≤ H)
    (D : ℕ) (hD : 0 < D) :
    ∃ q : ℤ, 0 < q ∧
      ((s.image (fun m => (m / q, m % (D : ℤ)))).card : ℝ) ≤ (2 * R + 1) * D ∧
      ∀ m m₀ : ℤ, m / q = m₀ / q → |(m : ℝ) - (m₀ : ℝ)| ≤ H / R := by
  have hR' : 0 < R := by linarith
  have hb : 1 ≤ H/R := (le_div_iff₀ hR').mpr (by linarith)
  let q := ⌊H/R⌋
  have hq : 0 < q := by
    have hh : (1 : ℤ) ≤ ⌊H/R⌋ := Int.le_floor.mpr (by simpa only [Int.cast_one] using hb)
    exact hh
  have hqR : (q : ℝ) ≤ H/R := Int.floor_le _
  have hHq : H ≤ 2 * (q : ℝ) * R := by
    have hqr : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    have hlt := (div_lt_iff₀ hR').mp (Int.lt_floor_add_one (H/R))
    nlinarith
  let U := ⌊H⌋
  have hU : 0 ≤ U := Int.floor_nonneg.mpr (by linarith)
  have hsub : s ⊆ Finset.Icc 0 U := by
    intro m hm
    obtain ⟨h₀, h₁⟩ := hs m hm
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h₀, Int.le_floor.mpr h₁⟩
  have hcount := block_residue_count s hsub hq D hD
  have hdiv : ((U/q : ℤ) : ℝ) ≤ 2 * R := by
    have hm : ((U/q : ℤ) : ℝ) * (q : ℝ) ≤ U := by
      exact_mod_cast (Int.le_ediv_iff_mul_le hq).mp (show U/q ≤ U/q from le_rfl)
    have hU' : (U : ℝ) ≤ H := Int.floor_le H
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    apply le_of_mul_le_mul_right _ hq'
    linarith
  have hcast : ((((U / q + 1).toNat : ℕ) : ℝ)) = ((U / q : ℤ) : ℝ) + 1 := by
    have hz := Int.toNat_of_nonneg (show 0 ≤ U / q + 1 by
      have := Int.ediv_nonneg hU hq.le
      omega)
    exact_mod_cast hz
  have hcount' : ((s.image (fun m => (m / q, m % (D : ℤ)))).card : ℝ) ≤
      ((U / q + 1).toNat : ℝ) * D := by exact_mod_cast hcount
  refine ⟨q, hq, hcount'.trans (by
    rw [hcast]
    exact mul_le_mul_of_nonneg_right (add_le_add_left hdiv 1) (Nat.cast_nonneg _)), ?_⟩
  intro m m₀ he
  let i := m / q
  have hm : i * q ≤ m := (Int.le_ediv_iff_mul_le hq).mp le_rfl
  have hm' : m < (i+1) * q := (Int.ediv_lt_iff_lt_mul hq).mp (by change i < i+1; omega)
  have hn : i * q ≤ m₀ := (Int.le_ediv_iff_mul_le hq).mp he.le
  have hn' : m₀ < (i+1) * q := (Int.ediv_lt_iff_lt_mul hq).mp (by rw [← he]; change i < i+1; omega)
  rw [add_mul, one_mul] at hm' hn'
  have hh : |m-m₀| ≤ q := abs_le.mpr ⟨by omega, by omega⟩
  exact (show |(m : ℝ) - (m₀ : ℝ)| ≤ q by exact_mod_cast hh).trans hqR

private theorem boundedMap_box_lipschitz {ι : Type} [Fintype ι] {d M D C : ℕ}
    {f : (ι → ℝ) → Fin d → ℝ} (hf : ChartSpec.BoundedMap d M D C f)
    (x y : ι → ℝ) (hx : ‖x‖ ≤ (M : ℝ)) (hy : ‖y‖ ≤ (M : ℝ)) :
    ‖f x - f y‖ ≤ (GridsSpec.budget d M C : ℝ) * ‖x - y‖ := by
  obtain ⟨p, hp, hh, hden, he, hD⟩ := hf
  have hd (z : ι → ℝ) (hz : z ∈ Metric.closedBall 0 (M : ℝ)) :
      ∃ L : (ι → ℝ) →L[ℝ] (Fin d → ℝ),
        HasFDerivAt f L z ∧ ‖L‖ ≤ (GridsSpec.budget d M C : ℝ) :=
    (hD z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).2
  exact (convex_closedBall (0 : ι → ℝ) (M : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).choose_spec.1.differentiableAt)
    (fun z hz => by
      rw [(hd z hz).choose_spec.1.fderiv]
      exact (hd z hz).choose_spec.2)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

open private fromCoords_log exp_neg_eq_inv chainDistance_le_stepCost chainDistance_comm
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

/-- Close logarithmic coordinates in a bounded box control the right-invariant
chain distance with a bounded-depth loss. -/
theorem chainDistance_of_close_logs :
    ∀ s k : ℕ, ∃ C D : ℕ,
      ∀ {G : NilpotentLieGroup.{u,v}} {d M : ℕ} {X : FilteredNilmanifold G k}
        (B : AdaptedIntegralBasis X d), G.lowerCentral (s+1) = ⊥ →
        1 ≤ M → ChartSpec.RationalBasis B.basis M →
        ∀ g h : G.G,
        ‖ChartSpec.logCoords B.basis g‖ ≤ (M : ℝ) →
        ‖ChartSpec.logCoords B.basis h‖ ≤ (M : ℝ) →
        let Δ := ‖ChartSpec.logCoords B.basis g - ChartSpec.logCoords B.basis h‖
        let K := (GridsSpec.budget d M C : ℝ)
        K * Δ ≤ 1 → B.chainDistance g h ≤ (GridsSpec.budget d M D : ℝ) * (K * Δ) := by
  intro s k
  obtain ⟨E, C, hmul⟩ := Chart.multiplication.{u,v} s
  obtain ⟨D, hstep⟩ := ChainMetric.singleStep.{u,v} s k
  refine ⟨C, D, ?_⟩
  intro G d M X B hs hM hr g h hg hh Δ K hΔ
  let x := ChartSpec.logCoords B.basis g
  let y := ChartSpec.logCoords B.basis h
  let pair (z : Fin d → ℝ) (ij : Fin 2 × Fin d) : ℝ :=
    if ij.1 = 0 then z ij.2 else - y ij.2
  let f (z : Fin 2 × Fin d → ℝ) := ChartSpec.logCoords B.basis
    (G.exp (ChartSpec.fromCoords B.basis (fun i => z (0,i))) *
      G.exp (ChartSpec.fromCoords B.basis (fun i => z (1,i))))
  have hf : ChartSpec.BoundedMap d M E C f := (hmul G d M B.basis hs hM hr).1
  have hp (z : Fin d → ℝ) (hz : ‖z‖ ≤ (M : ℝ)) : ‖pair z‖ ≤ (M : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro ⟨i,j⟩
    by_cases hi : i = 0
    · simpa [pair, hi] using (pi_norm_le_iff_of_nonneg (by positivity)).mp hz j
    · simpa [pair, hi] using (pi_norm_le_iff_of_nonneg (by positivity)).mp hh j
  have hnorm : ‖pair x - pair y‖ ≤ Δ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    rintro ⟨i,j⟩
    by_cases hi : i = 0
    · simpa [pair, hi, Δ, x, y] using norm_le_pi_norm (x-y) j
    · simp [pair, hi]
  have hxcalc (g' : G.G) :
      f (pair (ChartSpec.logCoords B.basis g')) = ChartSpec.logCoords B.basis (g' * h⁻¹) := by
    have hneg : ChartSpec.fromCoords B.basis (- y) = - G.log h := by
      simp only [ChartSpec.fromCoords, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [← ChartSpec.fromCoords, show y = ChartSpec.logCoords B.basis h from rfl,
        fromCoords_log]
    change ChartSpec.logCoords B.basis
      (G.exp (ChartSpec.fromCoords B.basis (fun j => pair (ChartSpec.logCoords B.basis g') (0,j))) *
        G.exp (ChartSpec.fromCoords B.basis (fun j => pair (ChartSpec.logCoords B.basis g') (1,j)))) = _
    simp only [pair, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [fromCoords_log, (Bch.diffeomorphism G).2.1, show (fun j => - y j) = -y from rfl,
      hneg, exp_neg_eq_inv, (Bch.diffeomorphism G).2.1]
  have hzero : ChartSpec.logCoords B.basis (1 : G.G) = 0 := by
    have h : G.log (1 : G.G) = 0 := by
      simpa only [(ExpDerivative.exponential G).1.1] using (Bch.diffeomorphism G).1 (0 : G.Algebra)
    funext i
    change B.basis.repr (G.log 1) i = 0
    rw [h, map_zero, Finsupp.zero_apply]
  have hl := boundedMap_box_lipschitz hf (pair x) (pair y) (hp x hg) (hp y hh)
  have Hlog : ‖ChartSpec.logCoords B.basis (g * h⁻¹)‖ ≤ K * Δ := by
    change ‖f (pair (ChartSpec.logCoords B.basis g)) -
      f (pair (ChartSpec.logCoords B.basis h))‖ ≤ _ at hl
    rw [hxcalc, hxcalc, mul_inv_cancel, hzero, sub_zero] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  rw [← ChainMetric.chainDistance_mul_right B g h h⁻¹, mul_inv_cancel]
  have hdist : B.chainDistance (g * h⁻¹) 1 = B.chainDistance 1 (g * h⁻¹) := by
    exact chainDistance_comm B _ _
  rw [hdist]
  exact (chainDistance_le_stepCost B _ _).trans
    ((hstep G d M X B hs hM hr _ (Hlog.trans hΔ)).trans
      (mul_le_mul_of_nonneg_left Hlog (Nat.cast_nonneg _)))

/-- On its normalized window, a smooth adapted polynomial has bounded
logarithmic coordinates and a Lipschitz bound linear in the inverse length. -/
theorem smooth_log_variation {G : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
    (g : ℝ → G.G) {H R : ℝ} (hR : 0 ≤ R)
    (hg : B.smoothOn g ⟨0, H⟩ R) {t u : ℝ} (ht : t ∈ Set.Icc 0 H) (hu : u ∈ Set.Icc 0 H) :
    ‖ChartSpec.logCoords B.basis (g t)‖ ≤ (k+1 : ℕ) * R ∧
    ‖ChartSpec.logCoords B.basis (g t) - ChartSpec.logCoords B.basis (g u)‖ ≤
      ((k+1 : ℕ) : ℝ) * k * R * (|t-u| / H) := by
  obtain ⟨_, hH, c, hc, hlog⟩ := hg
  change 0 < H at hH
  let A (i : Fin (k+1)) := B.basis.equivFun (c i)
  have hA (i : Fin (k+1)) : ‖A i‖ ≤ R := hc i
  have he (x : ℝ) : ChartSpec.logCoords B.basis (g x) =
      ∑ i : Fin (k+1), (x/H) ^ (i : ℕ) • A i := by
    change B.basis.equivFun (G.log (g x)) = _
    rw [hlog x]
    simp [A]
  have ht₁ : |t/H| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ht.1 hH.le), div_le_iff₀ hH, one_mul]
    exact ht.2
  have hu₁ : |u/H| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hu.1 hH.le), div_le_iff₀ hH, one_mul]
    exact hu.2
  have hp (i : Fin (k+1)) : ‖(t/H) ^ (i : ℕ) • A i‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ht₁)).trans (hA i)
  have hdiff (i : Fin (k+1)) : ‖((t/H)^(i : ℕ) - (u/H)^(i : ℕ)) • A i‖ ≤
      (k : ℝ) * R * (|t-u|/H) := by
    have hpow := abs_pow_sub_pow_le (a := t/H) (b := u/H) (n := (i : ℕ))
    have hmax : max |t/H| |u/H| ^ ((i : ℕ)-1) ≤ 1 :=
      pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left ..)) (max_le ht₁ hu₁)
    have hi : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have ha : |t/H-u/H| = |t-u|/H := by rw [← sub_div, abs_div, abs_of_pos hH]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (|t/H-u/H| * (i.val : ℝ) * max |t/H| |u/H| ^ ((i : ℕ)-1)) * R :=
        mul_le_mul hpow (hA i) (norm_nonneg _) (by positivity)
      _ ≤ (|t/H-u/H| * (i.val : ℝ)) * R :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hmax) hR
      _ ≤ (|t/H-u/H| * (k : ℝ)) * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hR
      _ = _ := by rw [ha]; ring
  constructor
  · rw [he]
    refine (norm_sum_le _ _).trans ?_
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k+1)))) (fun i _ => hp i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  · rw [he, he, ← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    refine (norm_sum_le _ _).trans ?_
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k+1)))) (fun i _ => hdiff i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using hsum

/-- Quantitative freezing on the translated grid. The numerical hypotheses
on R are exactly the mesh size needed to make the pointwise error at most ε. -/
theorem freeze_on_progression :
    ∀ s k : ℕ, ∃ C₁ C₂ : ℕ,
      ∀ {G : NilpotentLieGroup.{u,v}} {d Q₀ M : ℕ}
        {X : FilteredNilmanifold G k} {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
        {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
        (A : Family T B F a Q₀) (L : Cover A) (μ : @Measure (Fibre L) (borel _)),
        G.lowerCentral (s+1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
        ((k+1 : ℕ) : ℝ) * Q₀ ≤ (M : ℝ) →
        (T.N : ℝ) ≤ T.V + 1 → FibreProbability (Intersection L) A.K μ →
        (∀ x, ‖F x‖ ≤ 1) →
        ∀ (C : ℝ), 0 ≤ C → (∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y) →
        ∀ (p : ↑T.labels) (w : ℤ → ℂ), (∀ m, ‖w m‖ ≤ 1) →
        ∀ {δ ε R : ℝ}, 0 < δ → 1 ≤ R → 2 * R ≤ T.V / T.P →
        let K₁ := (GridsSpec.budget d M C₁ : ℝ)
        let K₂ := (GridsSpec.budget d M C₂ : ℝ)
        let W := K₁ * (((k+1 : ℕ) : ℝ) * k * Q₀ / R)
        W ≤ 1 → 2 * C * (K₂ * W) ≤ ε →
        δ + ((gridSamples T p).card : ℝ) * ε ≤
          ‖∑ m ∈ gridSamples T p, (a p m - averagedAtom A L.star L.plus L.samples μ p m) * w m‖ →
        ∃ (m₀ a₀ : ℤ) (n : ℕ),
          m₀ ∈ gridSamples T p ∧
          (∀ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), a₀ + (L.period : ℤ) * j ∈ gridSamples T p) ∧
          δ / ((2*R+1) * L.period * 2) ≤ (n : ℝ) ∧
          δ / ((2*R+1) * L.period) ≤
            ‖∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ),
              frozenResidual A L μ p m₀ (a₀ + (L.period : ℤ) * j) *
                w (a₀ + (L.period : ℤ) * j)‖ := by
  intro s k
  obtain ⟨C₁, C₂, hdist⟩ := chainDistance_of_close_logs.{u,v} s k
  refine ⟨C₁, C₂, ?_⟩
  intro G d Q₀ M X T B F a A L μ hs hM hRat hQM hN hμ hF C hC hLip p w hw δ ε R hδ hR hH
    K₁ K₂ W hW hε hmean
  let H := T.V / T.P
  have hHpos : 0 < H := div_pos T.positiveV T.positiveP
  obtain ⟨q, hq, hcount, hmesh⟩ := mesh_on_integer_window (gridSamples T p)
    (fun m hm => grid_sample_real_window T p hN hm) hR hH L.period L.period_pos
  have hclose (m : ℤ) (hm : m ∈ gridSamples T p) (m₀ : ℤ) (hm₀ : m₀ ∈ gridSamples T p)
      (heq : m/q = m₀/q) :
      2 * C * B.chainDistance (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m)
        (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m₀) ≤ ε := by
    let g := FilteredLieGroup.AdaptedPolynomial.eval (A.E p)
    have ht := grid_sample_real_window T p hN hm
    have hu := grid_sample_real_window T p hN hm₀
    have h := smooth_log_variation B g (Nat.cast_nonneg Q₀) (A.smooth p) ht hu
    have h' := smooth_log_variation B g (Nat.cast_nonneg Q₀) (A.smooth p) hu ht
    have hd : ‖ChartSpec.logCoords B.basis (g m) - ChartSpec.logCoords B.basis (g m₀)‖ ≤
        ((k+1 : ℕ) : ℝ) * k * Q₀ / R := by
      have ha : |(m : ℝ) - m₀| / H ≤ 1 / R := by
        apply (div_le_iff₀ hHpos).mpr
        rw [show 1 / R * H = H / R by ring]
        exact hmesh m m₀ heq
      refine h.2.trans ?_
      simpa only [H, div_eq_mul_inv, one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left ha
          (show 0 ≤ ((k+1 : ℕ) : ℝ) * (k : ℝ) * (Q₀ : ℝ) by positivity)
    have hKD : K₁ * ‖ChartSpec.logCoords B.basis (g m) -
        ChartSpec.logCoords B.basis (g m₀)‖ ≤ W :=
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    have hc := hdist B hs hM hRat (g m) (g m₀) (h.1.trans hQM) (h'.1.trans hQM) (hKD.trans hW)
    exact (mul_le_mul_of_nonneg_left (hc.trans
      (mul_le_mul_of_nonneg_left hKD (Nat.cast_nonneg _)))
      (mul_nonneg (by norm_num) hC)).trans hε
  obtain ⟨m₀, a₀, n, hm₀, hmem, hlen, hbig⟩ :=
    retain_frozen_progression A L μ hμ hF C hC hLip p q hq w hw hδ hclose hmean
  let cells := (gridSamples T p).image (fun m : ℤ => (m / q, m % (L.period : ℤ)))
  have hp : (0 : ℝ) < cells.card := by exact_mod_cast
    (Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hm₀⟩ : 0 < cells.card)
  refine ⟨m₀, a₀, n, hm₀, hmem, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left hδ.le (by positivity)
      (mul_le_mul_of_nonneg_right hcount (by norm_num))).trans hlen
  · exact (div_le_div_of_nonneg_left hδ.le hp hcount).trans hbig



/-- The map of right coset spaces induced by a group homomorphism. -/
def map_rightCosets {V W : Type v} [Group V] [Group W]
    (Λ : Subgroup V) (Δ : Subgroup W) (f : V →* W) (hΛ : Λ ≤ Δ.comap f) :
    (V ⧸ Λ) → W ⧸ Δ :=
  Quotient.lift (fun x => QuotientGroup.mk (f x)) (by
    intro x y h
    have hx : x⁻¹ * y ∈ Λ :=
      QuotientGroup.eq.mp (Quotient.sound h : (QuotientGroup.mk x : V ⧸ Λ) = QuotientGroup.mk y)
    apply QuotientGroup.eq.mpr
    have hxy : f (x⁻¹ * y) ∈ Δ := hΛ hx
    simpa only [map_mul, map_inv] using hxy)

/-- The quotient image of an invariant probability under a surjective group
homomorphism is invariant for the target action. -/
theorem invariantProbability_map_quotient {V W : Type v} [Group V] [Group W]
    [TopologicalSpace V] [TopologicalSpace W] [IsTopologicalGroup V] [IsTopologicalGroup W]
    (Λ : Subgroup V) (Δ : Subgroup W) (f : V →* W)
    (hΛ : Λ ≤ Δ.comap f) (hf : Continuous f) (hsurj : Function.Surjective f)
    (μ : @Measure (V ⧸ Λ) (borel _)) :
    letI : MeasurableSpace (V ⧸ Λ) := borel _
    letI : MeasurableSpace (W ⧸ Δ) := borel _
    HaarBoxSpec.IsInvariantProbability Λ μ →
    HaarBoxSpec.IsInvariantProbability Δ (Measure.map (map_rightCosets Λ Δ f hΛ) μ) := by
  let : MeasurableSpace (V ⧸ Λ) := borel _
  let : MeasurableSpace (W ⧸ Δ) := borel _
  let : BorelSpace (V ⧸ Λ) := ⟨rfl⟩
  let : BorelSpace (W ⧸ Δ) := ⟨rfl⟩
  intro hμ
  let F := map_rightCosets Λ Δ f hΛ
  have hF : Continuous F := (QuotientGroup.isQuotientMap_mk Λ).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hf)
  have hFe (v : V) (x : V ⧸ Λ) : F (v • x) = f v • F x := by
    induction x using QuotientGroup.induction_on with
    | H x =>
      change QuotientGroup.mk (s := Δ) (f (v * x)) = QuotientGroup.mk (f v * f x)
      rw [map_mul]
  constructor
  · let : IsProbabilityMeasure μ := hμ.1
    exact (Measure.isProbabilityMeasure_map_iff hF.measurable.aemeasurable).mpr hμ.1
  · intro w
    obtain ⟨v, rfl⟩ := hsurj w
    change Measure.map (fun x : W ⧸ Δ => f v • x) (Measure.map F μ) = _
    rw [Measure.map_map (continuous_const_smul (f v)).measurable hF.measurable]
    have he : (fun x : W ⧸ Δ => f v • x) ∘ F = F ∘ (fun x : V ⧸ Λ => v • x) :=
      funext fun x => (hFe v x).symm
    rw [he, ← Measure.map_map hF.measurable (continuous_const_smul v).measurable, hμ.2 v]

section FibreStages

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

private theorem continuous_fibrePoint_prod (Λ J : Subgroup H) :
    Continuous (fun t : H × (J ⧸ Λ.subgroupOf J) => fibrePoint Λ J t.1 t.2) := by
  rw [← (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  have hc : Continuous (fun t : H × J => (QuotientGroup.mk (t.1 * (t.2 : H)) : H ⧸ Λ)) :=
    QuotientGroup.continuous_mk.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  exact hc.congr fun t => (State.fibreRepresentative Λ J t.1 t.2).symm

/-- Changing a representative by the right lattice preserves the measure
on its fibre. Normality of the fibre subgroup gives the conjugation on its
own coset space. -/
theorem fibreMeasure_right_lattice (Λ J : Subgroup H) [J.Normal]
    (ν : @Measure (J ⧸ Λ.subgroupOf J) (borel _)) (hν : FibreProbability Λ J ν)
    (x : H) (γ : Λ) :
    letI : MeasurableSpace (J ⧸ Λ.subgroupOf J) := borel _
    letI : MeasurableSpace (H ⧸ Λ) := borel _
    Measure.map (fibrePoint Λ J (x * γ)) ν = Measure.map (fibrePoint Λ J x) ν := by
  let : MeasurableSpace (J ⧸ Λ.subgroupOf J) := borel _
  let : MeasurableSpace (H ⧸ Λ) := borel _
  let : BorelSpace (J ⧸ Λ.subgroupOf J) := ⟨rfl⟩
  let : BorelSpace (H ⧸ Λ) := ⟨rfl⟩
  have hγ : (γ : H) ∈ Subgroup.normalizer J := by
    rw [Subgroup.normalizer_eq_top]
    trivial
  obtain ⟨g, hg, hmk, hpres⟩ :=
    HaarBox.subgroup_conjugation_preserves_probability Λ J γ hγ ν hν.1 hν.2
  have he : fibrePoint Λ J (x * γ) = fibrePoint Λ J x ∘ g := by
    funext z
    induction z using QuotientGroup.induction_on with
    | H z =>
      have hz := ‹J.Normal›.conj_mem z z.property γ
      change fibrePoint Λ J (x * γ) (QuotientGroup.mk z) =
        fibrePoint Λ J x (g (QuotientGroup.mk z))
      rw [hmk z hz, State.fibreRepresentative, State.fibreRepresentative]
      have hprod : x * ((γ : H) * z * (γ : H)⁻¹) * γ = x * γ * z := by group
      rw [← hprod, QuotientGroup.mk_mul_of_mem _ γ.property]
  rw [he, ← Measure.map_map (State.fibreContinuous Λ J x).measurable hg.measurable, hpres.map_eq]

omit [TopologicalSpace H] [IsTopologicalGroup H] in
private theorem fibrePoint_left (Λ J : Subgroup H) (g x : H)
    (z : J ⧸ Λ.subgroupOf J) :
    fibrePoint Λ J (g * x) z = g • fibrePoint Λ J x z := by
  change QuotientGroup.mk ((g * x) * (z.out : H)) = QuotientGroup.mk (g * (x * (z.out : H)))
  rw [mul_assoc]

/-- Averaging along a normal subgroup fibre preserves integration against
the invariant probability of the larger coset space. -/
theorem integral_fibreAverage [SecondCountableTopology H] (Λ J : Subgroup H) [J.Normal]
    (ν : @Measure (J ⧸ Λ.subgroupOf J) (borel _)) (hν : FibreProbability Λ J ν)
    (μ : @Measure (H ⧸ Λ) (borel _))
    (r : H ⧸ Λ → H) (hrq : ∀ q, QuotientGroup.mk (r q) = q)
    (hr : @Measurable _ _ (borel _) (borel H) r)
    (A : H ⧸ Λ → ℂ) (hA : Continuous A) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C) :
    letI : MeasurableSpace (H ⧸ Λ) := borel _
    HaarBoxSpec.IsInvariantProbability Λ μ →
    (∀ μ', HaarBoxSpec.IsInvariantProbability Λ μ' → μ' = μ) →
    (∫ q, fibreAverage Λ J ν A q ∂μ) = ∫ q, A q ∂μ := by
  let : MeasurableSpace H := borel _
  let : MeasurableSpace (J ⧸ Λ.subgroupOf J) := borel _
  let : MeasurableSpace (H ⧸ Λ) := borel _
  let : BorelSpace H := ⟨rfl⟩
  let : BorelSpace (J ⧸ Λ.subgroupOf J) := ⟨rfl⟩
  let : BorelSpace (H ⧸ Λ) := ⟨rfl⟩
  intro hμ huniq
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1.1
  let S : (H ⧸ Λ) × (J ⧸ Λ.subgroupOf J) → H ⧸ Λ :=
    fun t => fibrePoint Λ J (r t.1) t.2
  have hS : Measurable S := (continuous_fibrePoint_prod Λ J).measurable.comp
    ((hr.comp measurable_fst).prodMk measurable_snd)
  have hrep (g : H) (q : H ⧸ Λ) :
      Measure.map (fibrePoint Λ J (r (g • q))) ν =
        Measure.map (fibrePoint Λ J (g * r q)) ν := by
    have he : (QuotientGroup.mk (s := Λ) (g * r q)) = QuotientGroup.mk (r (g • q)) := by
      rw [hrq]
      change g • QuotientGroup.mk (r q) = g • q
      rw [hrq]
    let γ : Λ := ⟨(g * r q)⁻¹ * r (g • q), QuotientGroup.eq.mp he⟩
    have eq : r (g • q) = (g * r q) * γ :=
      (mul_inv_cancel_left (g * r q) (r (g • q))).symm
    rw [eq]
    exact fibreMeasure_right_lattice Λ J ν hν _ γ
  have hpush : (μ.prod ν).map S = μ := by
    apply huniq
    constructor
    · exact (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
    · intro g
      have hg : Measurable (fun q : H ⧸ Λ => g • q) := (continuous_const_smul g).measurable
      rw [Measure.map_map hg hS]
      ext B hB
      rw [Measure.map_apply (hg.comp hS) hB, Measure.map_apply hS hB]
      let χ : H ⧸ Λ → ℝ≥0∞ := B.indicator (fun _ => 1)
      have hχ : Measurable χ := measurable_const.indicator hB
      have hpre₁ : (μ.prod ν) (((fun q : H ⧸ Λ => g • q) ∘ S) ⁻¹' B) =
          ∫⁻ t, χ (g • S t) ∂(μ.prod ν) := by
        rw [← lintegral_indicator_one ((hg.comp hS) hB)]
        apply lintegral_congr
        intro t
        rfl
      have hpre₂ : (μ.prod ν) (S ⁻¹' B) = ∫⁻ t, χ (S t) ∂(μ.prod ν) := by
        rw [← lintegral_indicator_one (hS hB)]
        apply lintegral_congr
        intro t
        rfl
      rw [hpre₁, hpre₂]
      have h₁ := lintegral_prod (μ := μ) (ν := ν) (fun t => χ (g • S t))
        (hχ.comp (hg.comp hS)).aemeasurable
      have h₂ := lintegral_prod (μ := μ) (ν := ν) (fun t => χ (S t))
        (hχ.comp hS).aemeasurable
      rw [h₁, h₂]
      let f : (H ⧸ Λ) → ℝ≥0∞ := fun q => ∫⁻ z, χ (S (q,z)) ∂ν
      have hf : Measurable f := (hχ.comp hS).lintegral_prod_right'
      have hinner (q : H ⧸ Λ) : (∫⁻ z, χ (g • S (q,z)) ∂ν) = f (g • q) := by
        simp only [S, ← fibrePoint_left]
        unfold f
        rw [← lintegral_map hχ (State.fibreContinuous Λ J (g * r q)).measurable,
          ← lintegral_map hχ (State.fibreContinuous Λ J (r (g • q))).measurable, hrep]
      simp only [hinner]
      rw [← lintegral_map hf hg, hμ.2 g]
  have hmInt : Integrable (A ∘ S) (μ.prod ν) := by
    apply Integrable.of_bound ((hA.measurable.comp hS).aestronglyMeasurable) C
    exact Filter.Eventually.of_forall fun t => hC (S t)
  have houter : ∫ q, A q ∂μ = ∫ t, A (S t) ∂(μ.prod ν) := by
    conv_lhs => rw [← hpush]
    exact integral_map hS.aemeasurable hA.measurable.aestronglyMeasurable
  have hprod := integral_prod (fun t => A (S t)) hmInt
  rw [houter, hprod]
  apply integral_congr_ae
  filter_upwards with q
  have h := (State.quotientRepresentative Λ J ν hν A hA (r q)).1
  rw [hrq] at h
  exact h

end FibreStages

open private measurableSection from MathGenome.Internal.LocalUniformity.LocalUniformity2026.HaarBox

/-- Rational subgroup lattices have a Borel choice of representative in
their ordered fundamental box. -/
theorem rationalSubgroup_section {G : NilpotentLieGroup.{u,v}} {k : ℕ}
    (X : FilteredNilmanifold G k) (K : Subgroup G.G) (hK : IsRationalSubgroup X.lattice K) :
    ∃ r : (K ⧸ X.lattice.subgroupOf K) → K,
      @Measurable _ _ (borel _) (borel _) r ∧ ∀ q, QuotientGroup.mk (r q) = q := by
  obtain ⟨S, d, b, e, E, he⟩ := HaarBox.rationalSubgroupHaarBox X K hK
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : PolishSpace K := e.symm.isClosedEmbedding.polishSpace
  let : DiscreteTopology (X.lattice.subgroupOf K) := hK.2.1
  let : T1Space (K ⧸ X.lattice.subgroupOf K) :=
    QuotientGroup.t1Space_iff.mpr Subgroup.isClosed_of_discreteTopology
  obtain ⟨_, _, _, _, laws⟩ := he
  obtain ⟨r, hr, hrep⟩ := measurableSection (X.lattice.subgroupOf K) laws.2.2.1 laws.2.2.2.1
  exact ⟨r, hr, fun q => (hrep q).2⟩


/-- Invariant probability and its uniqueness on right cosets are transported
by an isomorphism identifying the lattices. -/
theorem invariantProbability_equiv {V W : Type v} [Group V] [Group W]
    [TopologicalSpace V] [TopologicalSpace W] [IsTopologicalGroup V] [IsTopologicalGroup W]
    (Λ : Subgroup V) (Δ : Subgroup W) (f : V ≃* W)
    (hΛ : ∀ v, v ∈ Λ ↔ f v ∈ Δ) (hf : Continuous f) (hf' : Continuous f.symm)
    (μ : @Measure (V ⧸ Λ) (borel _)) :
    letI : MeasurableSpace (V ⧸ Λ) := borel _
    letI : MeasurableSpace (W ⧸ Δ) := borel _
    let F := map_rightCosets Λ Δ f.toMonoidHom (fun _ hv => (hΛ _).mp hv)
    HaarBoxSpec.IsInvariantProbability Λ μ →
    (∀ μ', HaarBoxSpec.IsInvariantProbability Λ μ' → μ' = μ) →
    ∀ ν', HaarBoxSpec.IsInvariantProbability Δ ν' → ν' = Measure.map F μ := by
  let : MeasurableSpace (V ⧸ Λ) := borel _
  let : MeasurableSpace (W ⧸ Δ) := borel _
  let : BorelSpace (V ⧸ Λ) := ⟨rfl⟩
  let : BorelSpace (W ⧸ Δ) := ⟨rfl⟩
  dsimp only
  intro hμ hu ν' hν'
  let F := map_rightCosets Λ Δ f.toMonoidHom (fun _ hv => (hΛ _).mp hv)
  have hΛ' : Δ ≤ Λ.comap f.symm.toMonoidHom := by
    intro w hw
    change f.symm w ∈ Λ
    rw [hΛ, f.apply_symm_apply]
    exact hw
  let G := map_rightCosets Δ Λ f.symm.toMonoidHom hΛ'
  have h := invariantProbability_map_quotient Δ Λ f.symm.toMonoidHom hΛ' hf' f.symm.surjective ν' hν'
  have he : Measure.map G ν' = μ := hu _ h
  have hF : Continuous F := (QuotientGroup.isQuotientMap_mk Λ).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hf)
  have hG : Continuous G := (QuotientGroup.isQuotientMap_mk Δ).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hf')
  have hFG : F ∘ G = id := by
    funext z
    induction z using QuotientGroup.induction_on with
    | H z =>
      change QuotientGroup.mk (s := Δ) (f (f.symm z)) = QuotientGroup.mk z
      rw [f.apply_symm_apply]
  change ν' = Measure.map F μ
  rw [← he, Measure.map_map hF.measurable hG.measurable, hFG, Measure.map_id]


/-- Averaging first along the smaller normal subgroup and then along a
containing rational subgroup agrees with averaging along the latter. -/
theorem fibreIntegral_in_stages {G : NilpotentLieGroup.{u,v}} {k : ℕ}
    (X : FilteredNilmanifold G k) (K J : Subgroup G.G) (hK : IsRationalSubgroup X.lattice K)
    (hJK : J ≤ K) [J.Normal]
    (μ : @Measure (K ⧸ X.lattice.subgroupOf K) (borel _))
    (ν : @Measure (J ⧸ X.lattice.subgroupOf J) (borel _))
    (hμ : FibreProbability X.lattice K μ) (hν : FibreProbability X.lattice J ν)
    (A : X.Quotient → ℂ) (hA : Continuous A) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C)
    (x : G.G) :
    letI : MeasurableSpace (K ⧸ X.lattice.subgroupOf K) := borel _
    (∫ q, fibreAverage X.lattice J ν A (fibrePoint X.lattice K x q) ∂μ) =
      fibreIntegral X.lattice K μ A x := by
  let Λ := X.lattice
  let ΛK := Λ.subgroupOf K
  let P := J.subgroupOf K
  let f := (Subgroup.subgroupOfContinuousMulEquivOfLe hJK).symm
  have hΛ (z : J) : z ∈ Λ.subgroupOf J ↔ f z ∈ ΛK.subgroupOf P := Iff.rfl
  let e : (J ⧸ Λ.subgroupOf J) → P ⧸ ΛK.subgroupOf P :=
    map_rightCosets (Λ.subgroupOf J) (ΛK.subgroupOf P) f.toMonoidHom
      (fun _ hz => (hΛ _).mp hz)
  let : MeasurableSpace (J ⧸ Λ.subgroupOf J) := borel _
  let : MeasurableSpace (P ⧸ ΛK.subgroupOf P) := borel _
  let : MeasurableSpace (K ⧸ ΛK) := borel _
  let : BorelSpace (J ⧸ Λ.subgroupOf J) := ⟨rfl⟩
  let : BorelSpace (P ⧸ ΛK.subgroupOf P) := ⟨rfl⟩
  let : BorelSpace (K ⧸ ΛK) := ⟨rfl⟩
  let ν' := Measure.map e ν
  have hν' : FibreProbability ΛK P ν' := by
    refine ⟨?_, ?_⟩
    · exact invariantProbability_map_quotient (Λ.subgroupOf J) (ΛK.subgroupOf P)
        f.toMonoidHom (fun _ hz => (hΛ _).mp hz) f.continuous f.surjective ν hν.1
    · exact invariantProbability_equiv (Λ.subgroupOf J) (ΛK.subgroupOf P) f.toMulEquiv
        hΛ f.continuous f.symm.continuous ν hν.1 hν.2
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk (Λ.subgroupOf J)).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp f.continuous)
  let F := A ∘ fibrePoint Λ K x
  have hF : Continuous F := hA.comp (State.fibreContinuous Λ K x)
  obtain ⟨r, hr, hrq⟩ := rationalSubgroup_section X K hK
  let : SecondCountableTopology G.G := G.secondCountable
  let : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G.G))
  have hmain := integral_fibreAverage ΛK P ν' hν' μ r hrq hr F hF C
    (fun _ => hC _) hμ.1 hμ.2
  rw [← show ∫ q : K ⧸ ΛK, F q ∂μ = fibreIntegral Λ K μ A x from rfl, ← hmain]
  apply integral_congr_ae
  filter_upwards with q
  induction q using QuotientGroup.induction_on with
  | H y =>
    rw [State.fibreRepresentative Λ K x y,
      (State.quotientRepresentative Λ J ν hν A hA (x*y)).1,
      (State.quotientRepresentative ΛK P ν' hν' F hF y).1]
    unfold fibreIntegral
    change (∫ z : J ⧸ Λ.subgroupOf J, A (fibrePoint Λ J (x*y) z) ∂ν) =
      ∫ z : P ⧸ ΛK.subgroupOf P, F (fibrePoint ΛK P y z) ∂ν'
    rw [integral_map he.measurable.aemeasurable]
    · apply integral_congr_ae
      filter_upwards with z
      induction z using QuotientGroup.induction_on with
      | H z =>
        change A (fibrePoint Λ J (x*y) (QuotientGroup.mk z)) =
          A (fibrePoint Λ K x (fibrePoint ΛK P y (QuotientGroup.mk (f z))))
        rw [State.fibreRepresentative, State.fibreRepresentative, State.fibreRepresentative]
        congr 2
        change x * y * (z : G.G) = x * (y * (z : G.G))
        rw [mul_assoc]
    · exact (hF.comp (State.fibreContinuous ΛK P y)).measurable.aestronglyMeasurable


/-- Project a fibre integral to the image lattice. The pushed-forward measure
is invariant on the corresponding subgroup's coset space. -/
theorem quotient_fibre_integral {H R : Type v} [Group H] [Group R]
    [TopologicalSpace H] [TopologicalSpace R] [IsTopologicalGroup H] [IsTopologicalGroup R]
    (Λ : Subgroup H) (K : Subgroup H) (π : H →* R) (hπ : Continuous π)
    (μ : @Measure (K ⧸ Λ.subgroupOf K) (borel _))
    (hμ : FibreProbability Λ K μ) :
    ∃ ν : @Measure ((K.map π) ⧸ (Λ.map π).subgroupOf (K.map π)) (borel _),
      (letI : MeasurableSpace ((K.map π) ⧸ (Λ.map π).subgroupOf (K.map π)) := borel _
       HaarBoxSpec.IsInvariantProbability ((Λ.map π).subgroupOf (K.map π)) ν) ∧
      ∀ (A : R ⧸ Λ.map π → ℂ), Continuous A → ∀ x : H,
        fibreIntegral (Λ.map π) (K.map π) ν A (π x) =
          fibreIntegral Λ K μ
            (A ∘ map_rightCosets Λ (Λ.map π) π (fun a ha => ⟨a, ha, rfl⟩)) x := by
  let Δ := Λ.map π
  let V := K.map π
  let j : K →* V := π.subgroupMap K
  have hj : Continuous j := (hπ.comp continuous_subtype_val).subtype_mk _
  have hjΛ : Λ.subgroupOf K ≤ (Δ.subgroupOf V).comap j := by
    intro a ha
    exact ⟨a, ha, rfl⟩
  let f := map_rightCosets (Λ.subgroupOf K) (Δ.subgroupOf V) j hjΛ
  let g := map_rightCosets Λ Δ π (fun a ha => ⟨a, ha, rfl⟩)
  let : MeasurableSpace (K ⧸ Λ.subgroupOf K) := borel _
  let : MeasurableSpace (V ⧸ Δ.subgroupOf V) := borel _
  let : MeasurableSpace (R ⧸ Δ) := borel _
  let : BorelSpace (K ⧸ Λ.subgroupOf K) := ⟨rfl⟩
  let : BorelSpace (V ⧸ Δ.subgroupOf V) := ⟨rfl⟩
  let : BorelSpace (R ⧸ Δ) := ⟨rfl⟩
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hj)
  refine ⟨Measure.map f μ, invariantProbability_map_quotient _ _ j hjΛ hj
    (MonoidHom.subgroupMap_surjective π K) μ hμ.1, ?_⟩
  intro A hA x
  unfold fibreIntegral
  rw [integral_map hf.measurable.aemeasurable]
  · apply integral_congr_ae
    filter_upwards with q
    induction q using QuotientGroup.induction_on with
    | H q =>
      change A (fibrePoint Δ V (π x) (QuotientGroup.mk (j q))) =
        A (g (fibrePoint Λ K x (QuotientGroup.mk q)))
      rw [State.fibreRepresentative, State.fibreRepresentative]
      change A (QuotientGroup.mk (π x * π q)) = A (QuotientGroup.mk (π (x * q)))
      rw [map_mul]
  · exact (hA.comp (State.fibreContinuous Δ V (π x))).measurable.aestronglyMeasurable

/-- The difference of two successive averages has mean zero on each
fibre of the image subgroup in the smaller quotient. -/
theorem successive_average_zero {G : NilpotentLieGroup.{u,v}} {k : ℕ}
    {R : Type v} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    (X : FilteredNilmanifold G k) (K J : Subgroup G.G) (hK : IsRationalSubgroup X.lattice K)
    (hJK : J ≤ K) [J.Normal]
    (π : G.G →* R) (hπ : Continuous π)
    (μ : @Measure (K ⧸ X.lattice.subgroupOf K) (borel _))
    (ν : @Measure (J ⧸ X.lattice.subgroupOf J) (borel _))
    (hμ : FibreProbability X.lattice K μ) (hν : FibreProbability X.lattice J ν)
    (A : X.Quotient → ℂ) (hA : Continuous A) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C)
    (F : R ⧸ X.lattice.map π → ℂ) (hF : Continuous F)
    (he : ∀ g, F (QuotientGroup.mk (π g)) = fibreIntegral X.lattice J ν A g) :
    ∃ ω : @Measure ((K.map π) ⧸ (X.lattice.map π).subgroupOf (K.map π)) (borel _),
      (letI : MeasurableSpace ((K.map π) ⧸ (X.lattice.map π).subgroupOf (K.map π)) := borel _
       HaarBoxSpec.IsInvariantProbability ((X.lattice.map π).subgroupOf (K.map π)) ω) ∧
      ∀ x : G.G, fibreIntegral (X.lattice.map π) (K.map π) ω
        (fun q => F q - fibreIntegral X.lattice K μ A x) (π x) = 0 := by
  let Δ := X.lattice.map π
  let V := K.map π
  obtain ⟨ω, hω, hI⟩ := quotient_fibre_integral X.lattice K π hπ μ hμ
  refine ⟨ω, hω, fun x => ?_⟩
  have hFibre : fibreIntegral Δ V ω F (π x) = fibreIntegral X.lattice K μ A x := by
    rw [hI F hF x, ← fibreIntegral_in_stages X K J hK hJK μ ν hμ hν A hA C hC x]
    unfold fibreIntegral
    apply integral_congr_ae
    filter_upwards with q
    induction q using QuotientGroup.induction_on with
    | H y =>
      rw [State.fibreRepresentative X.lattice K x y,
        (State.quotientRepresentative X.lattice J ν hν A hA (x*y)).1]
      exact he _
  let : MeasurableSpace (V ⧸ Δ.subgroupOf V) := borel _
  let : MeasurableSpace (R ⧸ Δ) := borel _
  let : IsProbabilityMeasure ω := hω.1
  let : BorelSpace (V ⧸ Δ.subgroupOf V) := ⟨rfl⟩
  let : BorelSpace (R ⧸ Δ) := ⟨rfl⟩
  have hbound : ∀ q : V ⧸ Δ.subgroupOf V, ‖F (fibrePoint Δ V (π x) q)‖ ≤ C := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H q =>
      obtain ⟨z, hz, hzπ⟩ := q.property
      rw [State.fibreRepresentative, ← hzπ, ← map_mul, he]
      let : MeasurableSpace (J ⧸ X.lattice.subgroupOf J) := borel _
      let : IsProbabilityMeasure ν := hν.1.1
      unfold fibreIntegral
      simpa using (norm_integral_le_of_norm_le_const (μ := ν)
        (Filter.Eventually.of_forall fun t : J ⧸ X.lattice.subgroupOf J => hC (fibrePoint X.lattice J (x * z) t)))
  have hInt : Integrable (fun q : V ⧸ Δ.subgroupOf V => F (fibrePoint Δ V (π x) q)) ω :=
    Integrable.of_bound ((hF.comp (State.fibreContinuous Δ V (π x))).measurable.aestronglyMeasurable)
      C (Filter.Eventually.of_forall hbound)
  unfold fibreIntegral at hFibre ⊢
  rw [integral_sub hInt (integrable_const _), hFibre, integral_const]
  simp



open private integral_right_mul_subgroup from MathGenome.Internal.LocalUniformity.LocalUniformity2026.State

/-- A difference of two descending successive averages has zero central
fibre integral on every basepoint of the realized quotient. -/
theorem descended_difference_zero {G : NilpotentLieGroup.{u,v}} {k : ℕ}
    {R : Type v} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    (X : FilteredNilmanifold G k) (K J : Subgroup G.G) (hK : IsRationalSubgroup X.lattice K)
    (hJK : J ≤ K) [J.Normal]
    (π : G.G →* R) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (μ : @Measure (K ⧸ X.lattice.subgroupOf K) (borel _))
    (ν : @Measure (J ⧸ X.lattice.subgroupOf J) (borel _))
    (hμ : FibreProbability X.lattice K μ) (hν : FibreProbability X.lattice J ν)
    (A : X.Quotient → ℂ) (hA : Continuous A) (C : ℝ) (hC : ∀ x, ‖A x‖ ≤ C)
    (F B : R ⧸ X.lattice.map π → ℂ) (hF : Continuous F)
    (he : ∀ g, F (QuotientGroup.mk (π g)) = fibreIntegral X.lattice J ν A g)
    (hb : ∀ g, B (QuotientGroup.mk (π g)) = fibreIntegral X.lattice K μ A g) :
    ∃ ω : @Measure ((K.map π) ⧸ (X.lattice.map π).subgroupOf (K.map π)) (borel _),
      (letI : MeasurableSpace ((K.map π) ⧸ (X.lattice.map π).subgroupOf (K.map π)) := borel _
       HaarBoxSpec.IsInvariantProbability ((X.lattice.map π).subgroupOf (K.map π)) ω) ∧
      ∀ x : R, fibreIntegral (X.lattice.map π) (K.map π) ω (fun q => F q - B q) x = 0 := by
  obtain ⟨ω, hω, hzero⟩ := successive_average_zero X K J hK hJK π hπ μ ν hμ hν A hA C hC F hF he
  refine ⟨ω, hω, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := hsurj x
  have hB (q : K.map π ⧸ (X.lattice.map π).subgroupOf (K.map π)) :
      B (fibrePoint (X.lattice.map π) (K.map π) (π x) q) = fibreIntegral X.lattice K μ A x := by
    induction q using QuotientGroup.induction_on with
    | H q =>
      obtain ⟨z, hz, hzπ⟩ := q.property
      rw [State.fibreRepresentative, ← hzπ, ← map_mul, hb]
      exact integral_right_mul_subgroup X.lattice K μ hμ A hA x ⟨z, hz⟩
  have h := hzero x
  unfold fibreIntegral at h ⊢
  simp_rw [hB]
  exact h


section Fourier

open InvPolySpec InvVerticalSpec

open private additivePhase_eq_one central_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

/-- A nontrivial vertical frequency averages to zero over the subgroup
realizing the central space. -/
theorem nonzeroFrequency_fibre_zero {G : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {X : FilteredNilmanifold G k}
    (hs : G.lowerCentral (s+1) = ⊥)
    {T : Submodule ℝ G.Algebra} {η : T →ₗ[ℝ] ℝ} (hη : η ≠ 0)
    (V : Subgroup G.G) (hV : (T : Set G.Algebra) = G.exp ⁻¹' (V : Set G.G))
    (μ : @Measure (V ⧸ X.lattice.subgroupOf V) (borel _))
    (hμ : FibreProbability X.lattice V μ)
    {A : X.Quotient → ℂ} (hA : Continuous A) (hχ : HasVerticalFrequency X η A) :
    ∀ x, fibreIntegral X.lattice V μ A x = 0 := by
  classical
  have hn : ∃ y : T, η y ≠ 0 := by
    by_contra! h
    exact hη (LinearMap.ext h)
  obtain ⟨y, hy⟩ := hn
  let z : T := (1 / (2 * η y)) • y
  have hz : η z = 1/2 := by
    simp only [z, map_smul, smul_eq_mul]
    field_simp
  have hp : additivePhase (η z) ≠ 1 := by
    rw [hz, ne_eq, additivePhase_eq_one]
    rintro ⟨m, hm⟩
    have h : m + m = 1 := by exact_mod_cast (show (m : ℝ) + m = 1 by linarith)
    omega
  let g : V := ⟨G.exp z, by
    change (z : G.Algebra) ∈ G.exp ⁻¹' (V : Set G.G)
    rw [← hV]
    exact z.property⟩
  have hg (x : G.G) : Commute (g : G.G) x := central_exp G hs (hχ.1 z) x
  let : MeasurableSpace (V ⧸ X.lattice.subgroupOf V) := borel _
  let : BorelSpace (V ⧸ X.lattice.subgroupOf V) := ⟨rfl⟩
  intro x
  let a := fun q => A (fibrePoint X.lattice V x q)
  have ha : Continuous a := hA.comp (State.fibreContinuous X.lattice V x)
  have hact (q : V ⧸ X.lattice.subgroupOf V) : a (g • q) = additivePhase (η z) * a q := by
    induction q using QuotientGroup.induction_on with
    | H w =>
      change A (fibrePoint X.lattice V x (QuotientGroup.mk (g*w))) = _
      dsimp only [a]
      rw [State.fibreRepresentative, State.fibreRepresentative]
      have he : (QuotientGroup.mk (s := X.lattice) (x * ↑(g*w))) =
          G.exp (z : G.Algebra) • QuotientGroup.mk (x * (w : G.G)) := by
        change QuotientGroup.mk (s := X.lattice) (x * ((g : G.G) * (w : G.G))) =
          QuotientGroup.mk ((g : G.G) * (x * (w : G.G)))
        rw [← mul_assoc, ← mul_assoc, (hg x).eq]
      rw [he, hχ.2.2]
  have hm := integral_map (μ := μ) (f := a)
    ((continuous_const_smul g).measurable.aemeasurable)
    (by rw [hμ.1.2 g]; exact ha.measurable.aestronglyMeasurable)
  rw [hμ.1.2 g] at hm
  simp_rw [hact] at hm
  rw [integral_const_mul] at hm
  change (∫ q, a q ∂μ) = 0
  have hz : (1 - additivePhase (η z)) * (∫ q, a q ∂μ) = 0 := by
    rw [sub_mul, one_mul, ← hm, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hp.symm)

/-- A period basis supplies a primitive direction on which a specified
nonzero frequency is still nonzero. -/
theorem primitiveDirection_of_frequency {G : NilpotentLieGroup.{u,v}} {k e : ℕ}
    {X : FilteredNilmanifold G k} {T : Submodule ℝ G.Algebra}
    (b : Module.Basis (Fin e) ℝ T) (hb : IsPeriodBasis (X := X) b)
    {η : T →ₗ[ℝ] ℝ} {A : X.Quotient → ℂ}
    (hη : η ≠ 0) (hA : HasVerticalFrequency X η A) :
    ∃ (j : Fin e) (m : ℤ), m ≠ 0 ∧ η (b j) = m ∧
      HasCentralFrequency X (b j : G.Algebra) m A := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, η (b j) ≠ 0 := by
    by_contra! h
    apply hη
    apply b.ext
    intro j
    simpa using h j
  have hperiod (t : ℝ) : G.exp (t • (b j : G.Algebra)) ∈ X.lattice ↔ ∃ m : ℤ, t = (m : ℝ) := by
    change G.exp ((t • b j : T) : G.Algebra) ∈ X.lattice ↔ _
    rw [hb]
    constructor
    · intro h
      simpa using h j
    · rintro ⟨m, rfl⟩ i
      by_cases hi : i = j
      · subst i
        exact ⟨m, by simp⟩
      · exact ⟨0, by simp [Finsupp.single_eq_of_ne hi]⟩
  have hΛ := (hperiod 1).mpr ⟨1, by norm_num⟩
  rw [one_smul] at hΛ
  obtain ⟨m, hm⟩ := hA.2.1 (b j) hΛ
  refine ⟨j, m, ?_, hm, ⟨?_, hA.1 (b j), hperiod⟩, ?_⟩
  · rintro rfl
    exact hj (by simpa using hm)
  · intro h
    have hh : b j = 0 := Subtype.ext h
    exact b.ne_zero j hh
  · intro t x
    have h := hA.2.2 (t • b j) x
    simpa only [Submodule.coe_smul, map_smul, hm, smul_eq_mul, mul_comm t (m : ℝ)] using h

private theorem zeroFrequency_fibre_eq {G : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {X : FilteredNilmanifold G k}
    (hs : G.lowerCentral (s+1) = ⊥) {T : Submodule ℝ G.Algebra}
    (V : Subgroup G.G) (hV : (T : Set G.Algebra) = G.exp ⁻¹' (V : Set G.G))
    (μ : @Measure (V ⧸ X.lattice.subgroupOf V) (borel _))
    (hμ : FibreProbability X.lattice V μ)
    {A : X.Quotient → ℂ} (hA : HasVerticalFrequency X (0 : T →ₗ[ℝ] ℝ) A) (x : G.G) :
    fibreIntegral X.lattice V μ A x = A (QuotientGroup.mk x) := by
  let : MeasurableSpace (V ⧸ X.lattice.subgroupOf V) := borel _
  let : IsProbabilityMeasure μ := hμ.1.1
  have he (q : V ⧸ X.lattice.subgroupOf V) :
      A (fibrePoint X.lattice V x q) = A (QuotientGroup.mk x) := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hz : G.log g ∈ T := by
        change G.log (g : G.G) ∈ (T : Set G.Algebra)
        rw [hV]
        change G.exp (G.log g) ∈ V
        rw [(Bch.diffeomorphism G).2.1]
        exact g.property
      let z : T := ⟨G.log g, hz⟩
      have hzg : G.exp (z : G.Algebra) = g := (Bch.diffeomorphism G).2.1 g
      rw [State.fibreRepresentative]
      have he' : (QuotientGroup.mk (s := X.lattice) (x * (g : G.G))) =
          G.exp (z : G.Algebra) • QuotientGroup.mk x := by
        change QuotientGroup.mk (s := X.lattice) (x * (g : G.G)) =
          QuotientGroup.mk (G.exp (z : G.Algebra) * x)
        rw [← hzg, (central_exp G hs (hA.1 z) x).eq]
      rw [he', hA.2.2]
      simp [additivePhase]
  unfold fibreIntegral
  simp_rw [he]
  simp

open scoped Classical in
/-- Trim the zero frequencies from an approximation to a function whose
central fibre average vanishes. The uniform error grows by at most two. -/
theorem trim_zero_frequencies {G : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {X : FilteredNilmanifold G k} (hs : G.lowerCentral (s+1) = ⊥)
    {T : Submodule ℝ G.Algebra}
    (V : Subgroup G.G) (hV : (T : Set G.Algebra) = G.exp ⁻¹' (V : Set G.G))
    (μ : @Measure (V ⧸ X.lattice.subgroupOf V) (borel _))
    (hμ : FibreProbability X.lattice V μ)
    {A : X.Quotient → ℂ} (hA : Continuous A) (hzero : ∀ x, fibreIntegral X.lattice V μ A x = 0)
    {ι : Type*} (S : Finset ι) (η : ι → T →ₗ[ℝ] ℝ) (F : ι → X.Quotient → ℂ)
    (hF : ∀ i ∈ S, Continuous (F i))
    (hχ : ∀ i ∈ S, HasVerticalFrequency X (η i) (F i))
    (C : ℝ) (hC : ∀ i ∈ S, ∀ x, ‖F i x‖ ≤ C)
    (ε : ℝ) (hε : ∀ x, ‖A x - ∑ i ∈ S, F i x‖ ≤ ε) :
    ∀ x, ‖A x - ∑ i ∈ S with η i ≠ 0, F i x‖ ≤ 2 * ε := by
  classical
  let : MeasurableSpace (V ⧸ X.lattice.subgroupOf V) := borel _
  let : BorelSpace (V ⧸ X.lattice.subgroupOf V) := ⟨rfl⟩
  let : IsProbabilityMeasure μ := hμ.1.1
  intro q
  induction q using QuotientGroup.induction_on with
  | H x =>
    let f := fibrePoint X.lattice V x
    have hf : Continuous f := State.fibreContinuous X.lattice V x
    have hI (i : ι) (hi : i ∈ S) : Integrable (fun y => F i (f y)) μ :=
      Integrable.of_bound ((hF i hi).comp hf).measurable.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun z => hC i hi (f z))
    have hsum : Integrable (fun y => ∑ i ∈ S, F i (f y)) μ :=
      integrable_finsetSum S hI
    have hdiff : Integrable (fun y => A (f y) - ∑ i ∈ S, F i (f y)) μ :=
      Integrable.of_bound ((hA.comp hf).sub (continuous_finsetSum _ fun i hi =>
        (hF i hi).comp hf)).measurable.aestronglyMeasurable ε
        (Filter.Eventually.of_forall fun y => hε (f y))
    have hAi : Integrable (fun y => A (f y)) μ := by
      refine (hdiff.add hsum).congr ?_
      exact Filter.Eventually.of_forall fun y => sub_add_cancel _ _
    have hzeroTerm (i : ι) (hi : i ∈ S) :
        (∫ y, F i (f y) ∂μ) = if η i = 0 then F i (QuotientGroup.mk x) else 0 := by
      change fibreIntegral X.lattice V μ (F i) x = _
      by_cases h : η i = 0
      · rw [ite_eq_left h]
        exact zeroFrequency_fibre_eq hs V hV μ hμ (h ▸ hχ i hi) x
      · rw [ite_eq_right h]
        exact nonzeroFrequency_fibre_zero hs h V hV μ hμ (hF i hi) (hχ i hi) x
    have hbound : ‖∫ y, (A (f y) - ∑ i ∈ S, F i (f y)) ∂μ‖ ≤ ε := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall fun y => hε (f y))
    have hAi0 : (∫ y, A (f y) ∂μ) = 0 := hzero x
    rw [integral_sub hAi hsum, hAi0, zero_sub, norm_neg, integral_finsetSum S hI] at hbound
    have hb : ‖∑ i ∈ S with η i = 0, F i (QuotientGroup.mk x)‖ ≤ ε := by
      rw [Finset.sum_filter]
      simpa only [Finset.sum_congr rfl (fun i hi => hzeroTerm i hi)] using hbound
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun i => η i = 0)
      (fun i => F i (QuotientGroup.mk x))
    have he : A (QuotientGroup.mk x) - ∑ i ∈ S with η i ≠ 0, F i (QuotientGroup.mk x) =
        (A (QuotientGroup.mk x) - ∑ i ∈ S, F i (QuotientGroup.mk x)) +
          ∑ i ∈ S with η i = 0, F i (QuotientGroup.mk x) := by rw [← hsplit]; ring
    rw [he]
    linarith [(norm_add_le _ _).trans (add_le_add (hε (QuotientGroup.mk x)) hb)]


open private weightedMean_norm_le weightedMean_sub from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

/-- A biased weighted mean of a zero-fibre-average test is detected by a
nonzero character in any sufficiently accurate vertical expansion. -/
theorem retain_nonzero_frequency {G : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {X : FilteredNilmanifold G k} (hs : G.lowerCentral (s+1) = ⊥)
    {T : Submodule ℝ G.Algebra}
    (V : Subgroup G.G) (hV : (T : Set G.Algebra) = G.exp ⁻¹' (V : Set G.G))
    (μ : @Measure (V ⧸ X.lattice.subgroupOf V) (borel _))
    (hμ : FibreProbability X.lattice V μ)
    {A : X.Quotient → ℂ} (hA : Continuous A) (hzero : ∀ x, fibreIntegral X.lattice V μ A x = 0)
    {ι : Type*} (S : Finset ι) (η : ι → T →ₗ[ℝ] ℝ) (F : ι → X.Quotient → ℂ)
    (hF : ∀ i ∈ S, Continuous (F i))
    (hχ : ∀ i ∈ S, HasVerticalFrequency X (η i) (F i))
    (C : ℝ) (hC : ∀ i ∈ S, ∀ x, ‖F i x‖ ≤ C)
    {ε δ : ℝ} (hε : ∀ x, ‖A x - ∑ i ∈ S, F i x‖ ≤ ε)
    (he : 0 ≤ ε) (hδ : 0 < δ) (hsmall : 4 * ε ≤ δ)
    {n : ℕ} (x : Fin n → X.Quotient) (w : Fin n → ℂ) (hw : ∀ j, ‖w j‖ ≤ 1)
    (hmean : δ ≤ ‖weightedMean x w A‖) :
    ∃ i ∈ S, η i ≠ 0 ∧ δ / (2 * (S.card : ℝ)) ≤ ‖weightedMean x w (F i)‖ := by
  classical
  let U := S.filter (fun i => η i ≠ 0)
  let P := fun q => ∑ i ∈ U, F i q
  have htrim : ∀ q, ‖A q - P q‖ ≤ 2 * ε :=
    trim_zero_frequencies hs V hV μ hμ hA hzero S η F hF hχ C hC ε hε
  have he' := weightedMean_norm_le (x := x) (w := w) (F := fun q => A q - P q)
    zero_le_one (show 0 ≤ 2 * ε by positivity) hw (fun j => htrim (x j))
  rw [weightedMean_sub, one_mul] at he'
  have hf : δ / 2 ≤ ‖weightedMean x w P‖ := by
    have ht := norm_sub_le (weightedMean x w A - weightedMean x w P) (-(weightedMean x w P))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
    linarith
  have hn : U.Nonempty := by
    by_contra h
    have hz : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hp : weightedMean x w P = 0 := by simp [weightedMean, P, hz]
    rw [hp, norm_zero] at hf
    linarith
  have hsum : weightedMean x w P = ∑ i ∈ U, weightedMean x w (F i) := by
    simp only [weightedMean, P, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
  have hcard : (0 : ℝ) < U.card := by exact_mod_cast hn.card_pos
  have hbig : (U.card : ℝ) * ((δ / 2) / U.card) ≤ ∑ i ∈ U, ‖weightedMean x w (F i)‖ := by
    rw [mul_div_cancel₀ _ hcard.ne']
    rw [hsum] at hf
    exact hf.trans (norm_sum_le _ _)
  obtain ⟨i, hi, hI⟩ := Finset.exists_le_of_sum_le
    (f := fun _ => (δ/2) / (U.card : ℝ)) (g := fun i => ‖weightedMean x w (F i)‖)
    hn (by simpa [nsmul_eq_mul] using hbig)
  refine ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2, ?_⟩
  rw [← div_div]
  exact (div_le_div_of_nonneg_left (by positivity) hcard
    (by exact_mod_cast Finset.card_filter_le S (fun i => η i ≠ 0))).trans hI


open InvSizeSpec
open private height_abs height_mono Q_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

/-- Extract a biased nontrivial central character at controlled height
from a test whose central fibre averages vanish. -/
theorem controlled_nonzero_frequency :
    ∀ s k C P : ℕ, ∃ E : ℕ,
      ∀ (A : ℝ) {G : NilpotentLieGroup.{u,v}} {d e : ℕ}
        {X : FilteredNilmanifold G k} (B : AdaptedIntegralBasis X d)
        {T : Submodule ℝ G.Algebra} (a : Module.Basis (Fin e) ℝ T) (F : X.Quotient → ℂ),
      2 ≤ A → G.lowerCentral (s+1) = ⊥ →
      (∀ (z : T) (y : G.Algebra), ⁅(z : G.Algebra), y⁆ = 0) →
      CentralBasisBounds B a A C → ObservableBounds B (Q A C) (Q A C) F →
      ∀ (V : Subgroup G.G), IsRationalSubgroup X.lattice V →
      (T : Set G.Algebra) = G.exp ⁻¹' (V : Set G.G) →
      ∀ (μ : @Measure (V ⧸ X.lattice.subgroupOf V) (borel _)),
        FibreProbability X.lattice V μ → (∀ x, fibreIntegral X.lattice V μ F x = 0) →
      ∀ {n : ℕ} (x : Fin n → X.Quotient) (w : Fin n → ℂ) (δ : ℝ),
        4 * precision A P ≤ δ → (∀ i, ‖w i‖ ≤ 1) → δ ≤ ‖weightedMean x w F‖ →
        ∃ (z : T) (m : ℤ) (F₁ : X.Quotient → ℂ),
          m ≠ 0 ∧ |(m : ℝ)| ≤ Q A E ∧
          HasCentralFrequency X (z : G.Algebra) m F₁ ∧
          (∀ i, RationalEntryHeightAtMost (B.basis.repr (z : G.Algebra) i) (Q A E)) ∧
          ObservableBounds B (Q A E) (Q A E) F₁ ∧
          δ / (2 * Q A E) ≤ ‖weightedMean x w F₁‖ := by
  intro s k C P
  obtain ⟨D, hlattice⟩ := InvVertical.periodBasis.{u,v} s k C
  let C₁ := max C D
  obtain ⟨E₀, hexpansion⟩ := InvVertical.expansion.{u,v} s k C₁ P
  let E := max C₁ E₀
  refine ⟨E, ?_⟩
  intro A G d e X B T a F hA hs hc ha hF V hV hVT μ hμ hzero n x w δ hδ hw hmean
  have hT : IsRationalCentralSpace X T := ⟨hc, V, hV, hVT⟩
  obtain ⟨b, hb, _, _, hbh⟩ := hlattice A G d e X B T a hA hs hT ha
  have hC : Q A C ≤ Q A C₁ := Q_mono hA (le_max_left _ _)
  have hD : Q A D ≤ Q A C₁ := Q_mono hA (le_max_right _ _)
  have hbb : CentralBasisBounds B b A C₁ := by
    refine ⟨?_, fun i j l => height_mono (ha.2.1 i j l) hC,
      fun i j => height_mono (hbh i j) hD⟩
    exact ha.1.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
  have hdist (y z : X.Quotient) : 0 ≤ B.quotientDistance y z := by
    obtain ⟨⟨_, _, hd⟩, _⟩ := ChainMetric.quotientMetric G k d X B
    rw [← hd]
    exact dist_nonneg
  have hFb : ObservableBounds B (Q A C₁) (Q A C₁) F :=
    ⟨fun y => (hF.1 y).trans hC,
      fun y z => (hF.2 y z).trans (mul_le_mul_of_nonneg_right hC (hdist y z))⟩
  obtain ⟨p, η, U, hp, hApprox, hFreq, _⟩ := hexpansion A G d e X B T b F hA hs hT hbb hFb
  have hFc := continuous_of_quotientDistance_bound B F (Q A C₁) (Real.exp_pos _).le hFb.2
  have hUc (i : Fin p) : Continuous (U i) :=
    continuous_of_quotientDistance_bound B (U i) (Q A C₁) (Real.exp_pos _).le (hFreq i).2.2.2
  have hε : 0 < precision A P := one_div_pos.mpr (Real.exp_pos _)
  have hδpos : 0 < δ := lt_of_lt_of_le (mul_pos (by norm_num) hε) hδ
  obtain ⟨i, _, hine, hlarge⟩ := retain_nonzero_frequency hs V hVT μ hμ hFc hzero
    Finset.univ η U (fun i _ => hUc i) (fun i _ => (hFreq i).1) _ (fun i _ => (hFreq i).2.2.1)
    (by simpa using hApprox) hε.le hδpos hδ x w hw hmean
  obtain ⟨j, m, hm, hmi, hcentral⟩ := primitiveDirection_of_frequency b hb hine (hFreq i).1
  have hEE := Q_mono hA (le_max_right C₁ E₀)
  have hCE := Q_mono hA (le_max_left C₁ E₀)
  refine ⟨b j, m, U i, hm, ?_, hcentral, ?_, ?_, ?_⟩
  · rw [← hmi]
    exact (height_abs ((hFreq i).2.1 j)).trans hEE
  · exact fun l => height_mono (hbh j l) (hD.trans hCE)
  · exact ⟨fun y => ((hFreq i).2.2.1 y).trans hCE, fun y z =>
      ((hFreq i).2.2.2 y z).trans (mul_le_mul_of_nonneg_right hCE (hdist y z))⟩
  · have hp₀ : 0 < p := Fin.pos i
    have hden : (0 : ℝ) < 2 * (p : ℝ) := mul_pos (by norm_num) (by exact_mod_cast hp₀)
    exact (div_le_div_of_nonneg_left hδpos.le hden
      (mul_le_mul_of_nonneg_left (hp.trans hEE) (by norm_num))).trans (by simpa using hlarge)


end Fourier

open VerticalModelsSpec InvSizeSpec InvVerticalSpec InvPolySpec
open private weightedMean_sub height_mono Q_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical

open private coordinatesOfLinearMap coordinatesOfLinearMap_norm rationalBasis_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ShiftedTest
open private integral_right_mul_lattice from MathGenome.Internal.LocalUniformity.LocalUniformity2026.State

private theorem descend_fibreAverage
    {H R : NilpotentLieGroup.{u,v}} {k l : ℕ}
    (Y : FilteredNilmanifold H k) (Z : FilteredNilmanifold R l)
    (π : H.G →* R.G) (hπ : Function.Surjective π) (hlat : Z.lattice = Y.lattice.map π)
    (J : Subgroup H.G) [J.Normal] (hker : π.ker ≤ J)
    (μ : @Measure (J ⧸ Y.lattice.subgroupOf J) (borel _))
    (hμ : FibreProbability Y.lattice J μ)
    (F : Y.Quotient → ℂ) (hF : Continuous F) :
    ∃ P : Z.Quotient → ℂ, ∀ x, P (QuotientGroup.mk (π x)) =
      fibreIntegral Y.lattice J μ F x := by
  classical
  have heq (x y : H.G) (h : (QuotientGroup.mk (π x) : Z.Quotient) =
      QuotientGroup.mk (π y)) :
      fibreIntegral Y.lattice J μ F x = fibreIntegral Y.lattice J μ F y := by
    have hz := QuotientGroup.eq.mp h
    rw [← map_inv, ← map_mul, hlat] at hz
    obtain ⟨z, hz, he⟩ := hz
    have hw : (x * z)⁻¹ * y ∈ J := hker (by
      change π ((x * z)⁻¹ * y) = 1
      simp only [map_inv, map_mul, he]
      group)
    let w : J := ⟨_, hw⟩
    have hy : y = (x * z) * (w : H.G) := by
      change y = (x * z) * ((x * z)⁻¹ * y)
      rw [mul_inv_cancel_left]
    rw [hy, integral_right_mul_subgroup Y.lattice J μ hμ F hF,
      integral_right_mul_lattice Y.lattice J μ hμ F hF x ⟨z, hz⟩]
  let f : H.G → Z.Quotient := fun x => QuotientGroup.mk (π x)
  have hf : Function.Surjective f := QuotientGroup.mk_surjective.comp hπ
  exact ⟨fun q => fibreIntegral Y.lattice J μ F (hf.hasRightInverse.choose q),
    fun x => heq _ _ (hf.hasRightInverse.choose_spec (f x))⟩

private theorem fibreAverage_bot
    {H : NilpotentLieGroup.{u,v}} {k : ℕ} (Y : FilteredNilmanifold H k)
    (U : Subgroup H.G) (he : U = ⊥)
    (μ : @Measure (U ⧸ Y.lattice.subgroupOf U) (borel _))
    (hμ : FibreProbability Y.lattice U μ) (F : Y.Quotient → ℂ) (x : H.G) :
    fibreIntegral Y.lattice U μ F x = F (QuotientGroup.mk x) := by
  subst U
  letI : MeasurableSpace ((⊥ : Subgroup H.G) ⧸ Y.lattice.subgroupOf ⊥) := borel _
  letI : IsProbabilityMeasure μ := hμ.1.1
  have h (q : (⊥ : Subgroup H.G) ⧸ Y.lattice.subgroupOf ⊥) :
      fibrePoint Y.lattice ⊥ x q = QuotientGroup.mk x := by
    induction q using QuotientGroup.induction_on with
    | H q => rw [State.fibreRepresentative, Subgroup.mem_bot.mp q.property, mul_one]
  simp [fibreIntegral, h]

private theorem exists_large_difference {k : ℕ} (z : ℕ → ℂ) (δ : ℝ)
    (h : δ ≤ ‖z k - z 0‖) (hp : 0 < δ) :
    ∃ i : Fin k, δ / (k : ℝ) ≤ ‖z (i + 1) - z i‖ := by
  classical
  have hk : k ≠ 0 := by rintro rfl; simp at h; linarith
  have hs (j : ℕ) :
      (∑ i ∈ Finset.range j, (z (i + 1) - z i)) = z j - z 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; abel
  have hsum : δ ≤ ∑ i : Fin k, ‖z (i + 1) - z i‖ := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖z (i + 1) - z i‖)]
    exact h.trans (by rw [← hs k]; exact norm_sum_le _ _)
  by_contra! hsmall
  have hlt : (∑ i : Fin k, ‖z (i + 1) - z i‖) < k * (δ / k) := by
    rw [← show (∑ _ : Fin k, δ / (k : ℝ)) = (k : ℝ) * (δ / k) by simp [nsmul_eq_mul]]
    exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩) (fun i _ => hsmall i)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_comm, div_mul_cancel₀ _ hk'] at hlt
  linarith


private theorem quotient_average_bounds (k : ℕ) :
    ∃ C D b : ℕ,
    ∀ {H : NilpotentLieGroup.{u,v}} {d Q₁ M : ℕ} {Y : FilteredNilmanifold H k}
      {B : AdaptedIntegralBasis Y d} {U V : Subgroup H.G}
      (W : QuotientModel B U V Q₁),
      H.lowerCentral (k+1) = ⊥ → 1 ≤ M → Q₁ ≤ M → W.dim * Q₁ ≤ M →
      ChartSpec.RationalBasis B.basis M →
      ∀ (P : Y.Quotient → ℂ) (P₀ : W.Z.Quotient → ℂ) (L : ℝ), 0 ≤ L →
      ObservableBounds B 1 L P →
      (∀ x, P₀ (QuotientGroup.mk (W.proj x)) = P (QuotientGroup.mk x)) →
      ObservableBounds W.basis 1
        ((2 + L * ChainMetricSpec.budget d M C) *
          (1 + (M : ℝ) * ChainMetricSpec.budget W.dim M D * (2 : ℝ)^b)) P₀ := by
  obtain ⟨C,D,b,h⟩ := State.quotientLipschitz.{u,v} k k k k
  refine ⟨C,D,b,?_⟩
  intro H d Q₁ M Y B U V W hn hM hQM hdim hB P P₀ L hL hP hrep
  let J := coordinatesOfLinearMap W.basis.basis B.basis W.sectionLie
  let σ : W.R.G → H.G := fun x => H.exp (W.sectionLie (W.R.log x))
  have hJ : ‖J‖ ≤ (M : ℝ) :=
    (coordinatesOfLinearMap_norm _ _ _ W.section_height).trans (by exact_mod_cast hdim)
  have hσ : Function.RightInverse σ W.proj := by
    intro g
    change W.proj (H.exp (W.sectionLie (W.R.log g))) = g
    rw [W.proj_exp, W.rightInverse]
    exact (Bch.diffeomorphism W.R).2.1 g
  have hlog (x : W.R.G) : ChartSpec.logCoords B.basis (σ x) =
      J (ChartSpec.logCoords W.basis.basis x) := by
    have he : ChartSpec.logCoords W.basis.basis x = W.basis.basis.equivFun (W.R.log x) := rfl
    rw [he]
    simp [J, coordinatesOfLinearMap]
    funext i
    change B.basis.repr (H.log (H.exp (W.sectionLie (W.R.log x)))) i = _
    rw [(Bch.diffeomorphism H).1]
  refine ⟨?_, h H W.R d W.dim M Y W.Z B W.basis hn W.nilpotence hM hB
      (rationalBasis_mono W.rationalBasis hQM) W.proj J σ hJ hσ hlog W.lattice_eq.symm
      P P₀ L hL hP.1 hP.2 hrep⟩
  intro q
  induction q using QuotientGroup.induction_on with
  | H q => rw [← hσ q, hrep]; exact hP.1 _

/-- Every large sampled residual has a contributing difference of successive
averages. The difference is defined on the corresponding image-lattice
quotient and has zero average on its central fibre. -/
private theorem contributing_difference
    {H : NilpotentLieGroup.{u,v}} {k d Q₁ : ℕ} {Y : FilteredNilmanifold H k}
    {B : AdaptedIntegralBasis Y d} {K : Subgroup H.G}
    (C : CentralTower B K Q₁) (F : Y.Quotient → ℂ) (hF : Continuous F)
    (hF₁ : ∀ y, ‖F y‖ ≤ 1)
    (μ : @Measure (K ⧸ Y.lattice.subgroupOf K) (borel _))
    (hμ : FibreProbability Y.lattice K μ) (n : ℕ)
    (x : Fin n → H.G) (w : Fin n → ℂ) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (havg : ∀ j ≤ k, ∀ (ν : @Measure ((C.group j) ⧸ Y.lattice.subgroupOf (C.group j)) (borel _)),
      FibreProbability Y.lattice (C.group j) ν →
      ObservableBounds B 1 L (fibreAverage Y.lattice (C.group j) ν F))
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (hdesc : ∀ (i : Fin k) P P₀, ObservableBounds B 1 L P →
      (∀ x, P₀ (QuotientGroup.mk ((C.quotient i).proj x)) = P (QuotientGroup.mk x)) →
      ObservableBounds (C.quotient i).basis 1 L₀ P₀)
    (hmean : δ ≤ ‖weightedMean (fun j => QuotientGroup.mk (x j)) w
      (fun y => F y - fibreAverage Y.lattice K μ F y)‖) :
    ∃ (i : Fin k), let W := C.quotient i
      ∃ (A : W.Z.Quotient → ℂ)
        (ν : @Measure ((C.group i).map W.proj ⧸
          W.Z.lattice.subgroupOf ((C.group i).map W.proj)) (borel _)),
      FibreProbability W.Z.lattice ((C.group i).map W.proj) ν ∧
      (∀ g, fibreIntegral W.Z.lattice ((C.group i).map W.proj) ν A g = 0) ∧
      ObservableBounds W.basis 2 (2 * L₀) A ∧
      δ / (k : ℝ) ≤ ‖weightedMean (fun j => QuotientGroup.mk (W.proj (x j))) w A‖ := by
  classical
  let prob := fun j : ℕ => {ν : @Measure ((C.group j) ⧸ Y.lattice.subgroupOf (C.group j)) (borel _) //
    FibreProbability Y.lattice (C.group j) ν}
  have hrat j : IsRationalSubgroup Y.lattice (C.group j) := by
    by_cases hj : j ≤ k
    · exact C.rational j hj
    · have hb : C.group j = ⊥ := le_bot_iff.mp
        ((C.decreasing (by omega : k ≤ j)).trans_eq C.last)
      rw [hb, ← C.last]
      exact C.rational k le_rfl
  have hex (j : ℕ) : Nonempty (prob j) := by
    obtain ⟨ν, hν⟩ := State.fibreProbability_exists Y (C.group j) (hrat j)
    exact ⟨⟨ν,hν⟩⟩
  let castProb {U V : Subgroup H.G} (h : U = V) :
      {ν : @Measure (V ⧸ Y.lattice.subgroupOf V) (borel _) // FibreProbability Y.lattice V ν} →
      {ν : @Measure (U ⧸ Y.lattice.subgroupOf U) (borel _) // FibreProbability Y.lattice U ν} :=
    fun p => h.symm ▸ p
  let ν (j : ℕ) : prob j := if hj : j = 0 then
    hj.symm ▸ castProb C.initial ⟨μ,hμ⟩ else Classical.choice (hex j)
  let a (j : ℕ) := fibreAverage Y.lattice (C.group j) (ν j).val F
  let z (j : ℕ) := weightedMean (fun i => QuotientGroup.mk (x i)) w (a j)
  have hz₀ : a 0 = fibreAverage Y.lattice K μ F := by
    simp only [a, ν, dite_true]
    generalize C.initial = h
    generalize C.group 0 = U at h ⊢
    cases h
    rfl
  have hzₖ (x : H.G) : a k (QuotientGroup.mk x) = F (QuotientGroup.mk x) := by
    letI := C.normal k
    dsimp only [a]
    rw [(State.quotientRepresentative Y.lattice (C.group k) _ (ν k).property F hF x).1]
    exact fibreAverage_bot Y _ C.last _ (ν k).property F x
  have htel : δ ≤ ‖z k - z 0‖ := by
    rw [← weightedMean_sub]
    convert hmean using 2
    unfold weightedMean
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [hz₀, hzₖ]
  obtain ⟨i, hi⟩ := exists_large_difference z δ htel hδ
  let W := C.quotient i
  letI := C.normal i
  letI := C.normal (i + 1)
  have hle : C.group (i + 1) ≤ C.group i := C.decreasing (Nat.le_succ _)
  obtain ⟨A₁, hA₁⟩ := descend_fibreAverage Y W.Z W.proj W.surjective_proj W.lattice_eq
    (C.group (i + 1)) W.ker_proj.le _ (ν (i + 1)).property F hF
  obtain ⟨A₀, hA₀⟩ := descend_fibreAverage Y W.Z W.proj W.surjective_proj W.lattice_eq
    (C.group i) (W.ker_proj.le.trans hle) _ (ν i).property F hF
  have hrep (j : ℕ) (x : H.G) :
      a j (QuotientGroup.mk x) = fibreIntegral Y.lattice (C.group j) (ν j).val F x := by
    letI := C.normal j
    exact (State.quotientRepresentative Y.lattice (C.group j) _ (ν j).property F hF x).1
  have hA₁' := hdesc i (a (i + 1)) A₁
    (havg (i + 1) i.isLt _ (ν (i + 1)).property) (fun x => (hA₁ x).trans (hrep _ x).symm)
  have hA₀' := hdesc i (a i) A₀
    (havg i i.isLt.le _ (ν i).property) (fun x => (hA₀ x).trans (hrep _ x).symm)
  have hAc := continuous_of_quotientDistance_bound W.basis A₁ L₀ hL₀ hA₁'.2
  have hzero := descended_difference_zero Y (C.group i) (C.group (i+1))
    (hrat i) hle W.proj W.continuous_proj W.surjective_proj _ _
    (ν i).property (ν (i+1)).property F hF 1 hF₁
  rw [← W.lattice_eq] at hzero
  obtain ⟨ω, hω, hωzero⟩ := hzero A₁ A₀ hAc hA₁ hA₀
  let A := fun q => A₁ q - A₀ q
  have hω' : FibreProbability W.Z.lattice ((C.group i).map W.proj) ω := by
    obtain ⟨ω', hω'⟩ := State.fibreProbability_exists W.Z _ W.rationalCentral
    have he := hω'.2 _ hω
    simpa [he] using hω'
  refine ⟨i, A, ω, hω', hωzero, ⟨fun y => (norm_sub_le _ _).trans
    (by linarith [hA₁'.1 y, hA₀'.1 y]), ?_⟩, ?_⟩
  · intro y z
    rw [show A y - A z = (A₁ y - A₁ z) - (A₀ y - A₀ z) by dsimp [A]; abel]
    exact (norm_sub_le _ _).trans (by linarith [hA₁'.2 y z, hA₀'.2 y z])
  · rw [weightedMean_sub]
    have hfun₁ := fun j : Fin n => (hA₁ (x j)).trans (hrep _ _).symm
    have hfun₀ := fun j : Fin n => (hA₀ (x j)).trans (hrep _ _).symm
    change _ ≤ ‖weightedMean (fun j => QuotientGroup.mk (W.proj (x j))) w A₁ -
      weightedMean (fun j => QuotientGroup.mk (W.proj (x j))) w A₀‖
    simp only [weightedMean, hfun₁, hfun₀]
    exact hi

private theorem sum_int_progression {n : ℕ} (f : ℤ → ℂ) :
    (∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), f j) =
      ∑ j : Fin n, f ((j.val : ℤ) + 1) := by
  classical
  symm
  refine Finset.sum_bij (fun j _ => (j.val : ℤ) + 1) ?_ ?_ ?_ (by simp)
  · intro j _
    simp only [Finset.mem_Icc]
    omega
  · intro j _ j' _ h
    apply Fin.ext
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨⟨(j - 1).toNat, by omega⟩, Finset.mem_univ _, by
      change ((j - 1).toNat : ℤ) + 1 = j
      omega⟩

private theorem progression_bounds (T : TranslatedGrids) (p : ↑T.labels)
    (hN : (T.N : ℝ) ≤ T.V + 1) {a : ℤ} {s n : ℕ}
    (hs : 0 < s) (hn : 0 < n) (hH : 1 ≤ T.V / T.P)
    (h : ∀ j : Fin n, progressionIndex a s j ∈ gridSamples T p) :
    (n : ℝ) ≤ 2 * (T.V / T.P) ∧ |(a : ℝ)| ≤ T.V / T.P + s := by
  have hfirst := grid_sample_real_window T p hN (h ⟨0, hn⟩)
  have hlast := grid_sample_real_window T p hN (h ⟨n - 1, by omega⟩)
  have hn' : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
  simp only [progressionIndex, Nat.cast_zero, zero_add, mul_one, hn',
    Int.cast_add, Int.cast_mul, Int.cast_natCast] at hfirst hlast
  have hsn : (n : ℝ) - 1 ≤ (s : ℝ) * ((n : ℝ) - 1) :=
    le_mul_of_one_le_left (sub_nonneg.mpr (by exact_mod_cast hn))
      (by exact_mod_cast hs)
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hfirst.1, hlast.2]
  · linarith [hfirst.1]
  · linarith [hfirst.2, Nat.cast_nonneg (α := ℝ) s]

private theorem frozen_mean
    {G : NilpotentLieGroup.{u,v}} {k d Q₀ : ℕ}
    {X : FilteredNilmanifold G k} {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
    (A : Family T B F a Q₀) (L : Cover A) (μ : @Measure (Fibre L) (borel _))
    (p : ↑T.labels) (m₀ offset : ℤ) (n : ℕ) (hn : 0 < n) (w : ℤ → ℂ) :
    ‖∑ j ∈ Finset.Icc (1 : ℤ) (n : ℤ),
      frozenResidual A L μ p m₀ (offset + (L.period : ℤ) * j) *
        w (offset + (L.period : ℤ) * j)‖ ≤
    (n : ℝ) * ‖weightedMean
      (fun j : Fin n => QuotientGroup.mk (s := Intersection L)
        (FilteredLieGroup.AdaptedPolynomial.eval (A.h p) (progressionIndex offset L.period j)))
      (fun j => w (progressionIndex offset L.period j))
      (let F₀ := ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F
          (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m₀) (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m₀)
       fun q => F₀ q - fibreAverage (Intersection L) A.K μ F₀ q)‖ := by
  rw [sum_int_progression]
  simp only [frozenResidual, weightedMean, norm_div, Complex.norm_natCast]
  rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  simp only [progressionIndex]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, norm_mul]
  refine (mul_le_mul_of_nonneg_right (A.scalarBound p) (norm_nonneg _)).trans ?_
  rw [one_mul]
  apply le_of_eq
  congr 1
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem shifted_average_identification
    {H G : NilpotentLieGroup.{u,v}} {k : ℕ} {X : FilteredNilmanifold G k}
    (j : H.G →* G.G) (Λ Λ' : Subgroup H.G) (h : Λ = Λ')
    (K : Subgroup H.G)
    (μ : @Measure (K ⧸ Λ.subgroupOf K) (borel _)) (hμ : FibreProbability Λ K μ)
    (F : X.Quotient → ℂ) (u y : G.G) :
    ∃ μ' : @Measure (K ⧸ Λ'.subgroupOf K) (borel _),
      FibreProbability Λ' K μ' ∧ ∀ x : H.G,
      (let A := ShiftedTestSpec.shiftedTest Λ X.lattice j F u y
       A (QuotientGroup.mk x) - fibreAverage Λ K μ A (QuotientGroup.mk x)) =
      (let A := ShiftedTestSpec.shiftedTest Λ' X.lattice j F u y
       A (QuotientGroup.mk x) - fibreAverage Λ' K μ' A (QuotientGroup.mk x)) := by
  subst Λ'
  exact ⟨μ,hμ,fun _ => rfl⟩

open private budget_le_Q one_le_Q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvVertical
open private budget_mono_input from MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormalSublattice

private theorem Q_pow_bound {τ : ℝ} (hτ : 2 ≤ τ) (A k : ℕ) (hk : k ≤ 2 ^ k) :
    Q τ A ^ k ≤ Q τ (A + k) := by
  rw [Q, ← Real.exp_nat_mul, Q, power, power, pow_add]
  apply Real.exp_le_exp.mpr
  have h : (k : ℝ) ≤ τ ^ k := (by exact_mod_cast hk : (k : ℝ) ≤ (2 : ℝ) ^ k).trans
    (pow_le_pow_left₀ (by norm_num) hτ _)
  rw [mul_comm]
  gcongr

private theorem constant_le_Q {τ : ℝ} (hτ : 2 ≤ τ) (k : ℕ) :
    (k : ℝ) ≤ Q τ k := by
  have h : (k : ℝ) ≤ τ ^ k := by
    have hn : k ≤ 2 ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hp : 0 < 2 ^ k := by positivity
        omega
    exact (by exact_mod_cast hn : (k : ℝ) ≤ (2 : ℝ) ^ k).trans
      (pow_le_pow_left₀ (by norm_num) hτ _)
  exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

set_option maxHeartbeats 600000 in
private theorem freeze_controlled (k : ℕ) :
    ∃ C₁ C₂ : ℕ,
    ∀ {G : NilpotentLieGroup.{u,v}} {d Q₀ M : ℕ}
      {X : FilteredNilmanifold G k} {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
      {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
      (A : Family T B F a Q₀) (L : Cover A) (μ : @Measure (Fibre L) (borel _)),
      G.lowerCentral (k+1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      ((k+1 : ℕ) : ℝ) * Q₀ ≤ M → (T.N : ℝ) ≤ T.V + 1 →
      FibreProbability (Intersection L) A.K μ → (∀ x, ‖F x‖ ≤ 1) →
      (∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y) →
      ∀ (J : ℝ), 128 ≤ J → 2 * J^8 ≤ T.V / T.P → 1 ≤ T.P →
      (M : ℝ) ≤ J → (k : ℝ) ≤ J → (L.period : ℝ) ≤ J →
      (GridsSpec.budget d M C₁ : ℝ) ≤ J → (GridsSpec.budget d M C₂ : ℝ) ≤ J →
      ∀ (p : ↑T.labels) (w : ℤ → ℂ), (∀ m, ‖w m‖ ≤ 1) →
      (T.V / T.P) / (4 * J) ≤
        ‖∑ m ∈ gridSamples T p, (a p m - averagedAtom A L.star L.plus L.samples μ p m) * w m‖ →
      ∃ (m₀ offset : ℤ) (n : ℕ),
        m₀ ∈ gridSamples T p ∧ 0 < n ∧
        (∀ j : Fin n, progressionIndex offset L.period j ∈ gridSamples T p) ∧
        (T.V / T.P) / J^12 ≤ (n : ℝ) ∧ |(offset : ℝ)| ≤ (2 * J) * (T.V / T.P) ∧
        1 / J^13 ≤ ‖weightedMean
          (fun j : Fin n => QuotientGroup.mk (s := Intersection L)
            (FilteredLieGroup.AdaptedPolynomial.eval (A.h p) (progressionIndex offset L.period j)))
          (fun j => w (progressionIndex offset L.period j))
          (let F₀ := ShiftedTestSpec.shiftedTest (Intersection L) X.lattice A.model.incl F
              (FilteredLieGroup.AdaptedPolynomial.eval (A.E p) m₀) (FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) m₀)
           fun q => F₀ q - fibreAverage (Intersection L) A.K μ F₀ q)‖ := by
  obtain ⟨C₁,C₂,hfreeze⟩ := freeze_on_progression.{u,v} k k
  refine ⟨C₁,C₂,?_⟩
  intro G d Q₀ M X T B F a A L μ hnil hM hRat hQM hN hμ hF hLip
    J hJ hH hP hMJ hk hperiod hbudget₁ hbudget₂ p w hw hmean
  let H := T.V / T.P
  have hH₁ : 1 ≤ H := by
    have h : 1 ≤ J^8 := one_le_pow₀ (by linarith)
    linarith
  have hJ₀ : 0 < J := by linarith
  have hW : (GridsSpec.budget d M C₁ : ℝ) *
      (((k+1 : ℕ) : ℝ) * (k : ℝ) * Q₀ / J^8) ≤ 1 / J^5 := by
    have hprod : ((k+1 : ℕ) : ℝ) * (k : ℝ) * Q₀ ≤ J^2 := by
      rw [mul_right_comm, sq]
      gcongr
      exact hQM.trans hMJ
    calc
      _ ≤ J * (J^2 / J^8) := by gcongr
      _ = _ := by field_simp <;> ring
  have hW₁ : 1 / J^5 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  have hε : 2 * (M : ℝ) * ((GridsSpec.budget d M C₂ : ℝ) *
      ((GridsSpec.budget d M C₁ : ℝ) * (((k+1 : ℕ) : ℝ) * (k : ℝ) * Q₀ / J^8))) ≤
      1 / (32 * J) := by
    calc
      _ ≤ 2 * J * (J * (1 / J^5)) := by gcongr
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity)).mpr
        have hJ2 : 64 ≤ J^2 := by nlinarith
        calc
          _ = 64 / J^2 := by field_simp <;> ring
          _ ≤ 1 := div_le_one_of_le₀ hJ2 (by positivity)
  have hcard : ((gridSamples T p).card : ℝ) ≤ 4 * H := by
    have hp := (T.band p).1
    have hp₁ : (1 : ℝ) ≤ p.val := hP.trans hp
    have hHV : H * T.P = T.V := div_mul_cancel₀ _ T.positiveP.ne'
    have hHpp : T.V ≤ H * (p.val : ℝ) := hHV ▸
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ H)
    have hc := gridSamples_card_mul T p
    apply le_of_mul_le_mul_left (a := (p.val : ℝ)) _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hH₁ (show 0 ≤ (p.val : ℝ) by positivity)]
  have hraw : H / (8 * J) + ((gridSamples T p).card : ℝ) * (1 / (32 * J)) ≤
      ‖∑ m ∈ gridSamples T p, (a p m - averagedAtom A L.star L.plus L.samples μ p m) * w m‖ := by
    refine le_trans ?_ hmean
    calc
      _ ≤ H / (8 * J) + (4 * H) * (1 / (32 * J)) := by gcongr
      _ = _ := by ring
  obtain ⟨m₀,o,n,hm₀,hgrid,hlen,hsum⟩ :=
    hfreeze A L μ hnil hM hRat hQM hN hμ hF M (by positivity) hLip p w hw
      (δ := H/(8*J)) (ε := 1/(32*J)) (R := J^8) (by positivity)
      (one_le_pow₀ (by linarith)) hH (hW.trans hW₁) hε hraw
  have hperiod₀ : (0 : ℝ) < L.period := by exact_mod_cast L.period_pos
  have hv : (2 * J^8 + 1) * (L.period : ℝ) ≤ 3 * J^9 := by
    have : 1 ≤ J^8 := one_le_pow₀ (by linarith)
    calc
      _ ≤ (3 * J^8) * J := by gcongr; linarith
      _ = _ := by ring
  have hh : H / J^12 ≤ (n : ℝ) := by
    refine le_trans ?_ hlen
    rw [div_div H]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hJ2 : 48 ≤ J^2 := by nlinarith
    calc
      _ ≤ 48 * J^10 := by nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 16 * J by positivity)]
      _ ≤ _ := by
        rw [show J^12 = J^2 * J^10 by ring]
        exact mul_le_mul_of_nonneg_right hJ2 (by positivity)
  have hn : 0 < n := by exact_mod_cast lt_of_lt_of_le (show 0 < H / J^12 by positivity) hh
  have hgrid' (j : Fin n) : progressionIndex o L.period j ∈ gridSamples T p := by
    apply hgrid
    simp only [Finset.mem_Icc]
    omega
  obtain ⟨hnH,ho⟩ := progression_bounds T p hN L.period_pos hn hH₁ hgrid'
  refine ⟨m₀,o,n,hm₀,hn,hgrid',hh,?_,?_⟩
  · refine ho.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hH₁ hJ₀.le]
  · have hsum' := hsum.trans (frozen_mean A L μ p m₀ o n hn w)
    apply le_of_mul_le_mul_left (a := (n : ℝ)) _ (by positivity)
    refine le_trans ?_ hsum'
    calc
      _ ≤ 2 * H * (1 / J^13) := by gcongr
      _ = H / (J^13 / 2) := by ring
      _ ≤ _ := by
        rw [div_div H]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hJ3 : 48 ≤ J^3 := by nlinarith [sq_nonneg (J - 128)]
        calc
          _ ≤ 24 * J^10 := by nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 8 * J by positivity)]
          _ ≤ _ := by
            rw [show J^13 = J^3 * J^10 by ring]
            linarith [mul_le_mul_of_nonneg_right hJ3 (show 0 ≤ J^10 by positivity)]

private theorem quotientDistance_nonneg
    {H : NilpotentLieGroup.{u,v}} {k d : ℕ} {Y : FilteredNilmanifold H k}
    (B : AdaptedIntegralBasis Y d) (x y : Y.Quotient) : 0 ≤ B.quotientDistance x y := by
  obtain ⟨⟨_,_,h⟩,_⟩ := ChainMetric.quotientMetric H k d Y B
  rw [← h]
  exact dist_nonneg

private theorem scale_character
    {H : NilpotentLieGroup.{u,v}} {k d n : ℕ} {Y : FilteredNilmanifold H k}
    (B : AdaptedIntegralBasis Y d) {Z : H.Algebra} {m : ℤ} {F : Y.Quotient → ℂ}
    (hf : HasCentralFrequency Y Z m F) {R : ℝ} (hR : 0 < R)
    (hF : ObservableBounds B R R F) (x : Fin n → Y.Quotient) (w : Fin n → ℂ) :
    ∃ U, HasCentralFrequency Y Z m U ∧ ObservableBounds B 1 1 U ∧
      ‖weightedMean x w U‖ = ‖weightedMean x w F‖ / R := by
  let U := fun q => F q / (R : ℂ)
  have hnorm : ‖(R : ℂ)‖ = R := by simp [Complex.norm_real, abs_of_pos hR]
  refine ⟨U, ⟨hf.1,?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro t q
    dsimp [U]
    rw [hf.2, mul_div_assoc]
  · intro q
    dsimp [U]
    rw [norm_div, hnorm, div_le_one hR]
    exact hF.1 q
  · intro q r
    dsimp [U]
    rw [← sub_div, norm_div, hnorm]
    rw [div_le_iff₀ hR, one_mul, mul_comm]
    exact hF.2 q r
  · unfold weightedMean U
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_right_comm, norm_div, hnorm]

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private budget_mono_dim from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsSubgroup

set_option maxHeartbeats 1200000 in
/-- The biased progression extraction in the refinement argument. -/
theorem bias : biasStatement.{u,v} := by
  intro k l a₀
  obtain ⟨F₁,F₂,hfreeze⟩ := freeze_controlled.{u,v} k
  obtain ⟨C₁,C₂,havg⟩ := State.averagedLipschitz.{u,v} k k k k
  obtain ⟨C₃,C₄,g,hdesc⟩ := quotient_average_bounds.{u,v} k
  let A₀ := a₀ + k + 129 + 2^g
  let A₁ := A₀ + 4
  let C := F₁ + F₂ + C₁ + C₂ + C₃ + C₄
  let A₂ := (A₁+3)*(3*C+1) + A₁
  let E := A₂ + 10
  obtain ⟨V,hvert⟩ := controlled_nonzero_frequency.{u,v} k k E (E+16)
  let c := max E V + 18
  let b := E + 10
  refine ⟨c,b,?_⟩
  intro τ hτ G G' d f M Q₀ Q₁ X X' T B B' F Φ g' a hM hQ₀ hd hf hMτ hQ₁ hB hB'
    hF hFL hΦ hΦL hNV hP hH band ν hsub hν hband A L hperiod D Tower μ hμ hres
  let H := T.V / T.P
  let N := (k+1)*(d+1)*(M+Q₁+1)
  let J₀ := Q τ A₀
  let K := Q τ A₂
  let J := Q τ E
  let R := Q τ (max E V)
  have Hpos : 0 < H := div_pos T.positiveV T.positiveP
  have hmono {a b : ℕ} (h : a ≤ b) := Q_mono hτ h
  have hsmallA₀ : a₀ + k + 129 ≤ A₀ := Nat.le_add_right _ _
  have hJ₀ : 128 ≤ J₀ := (constant_le_Q hτ 128).trans (hmono ((by omega : 128 ≤ a₀ + k + 129).trans hsmallA₀))
  have hA₀A₂ : A₀ ≤ A₂ := (Nat.le_add_right A₀ 4).trans (Nat.le_add_left A₁ _)
  have hJ₀K : J₀ ≤ K := hmono hA₀A₂
  have hKJ : K ≤ J := hmono (by dsimp [E]; omega)
  have hJR : J ≤ R := hmono (le_max_left _ _)
  have hRV : Q τ V ≤ R := hmono (le_max_right _ _)
  have hJ128 : 128 ≤ J := hJ₀.trans (hJ₀K.trans hKJ)
  have hJpos : 0 < J := by linarith
  have hKpos : 0 < K := by linarith
  have hRpos : 0 < R := by linarith
  have hA₀ : a₀ ≤ A₀ := (by omega : a₀ ≤ a₀ + k + 129).trans hsmallA₀
  have hMa : (M : ℝ) ≤ J₀ := hMτ.trans (hmono hA₀)
  have hQa : (Q₁ : ℝ) ≤ J₀ := hQ₁.trans (hmono hA₀)
  have hk : (k : ℝ) + 1 ≤ J₀ := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (constant_le_Q hτ (k+1)).trans (hmono ((by omega : k+1 ≤ a₀ + k + 129).trans hsmallA₀) : Q τ (k+1) ≤ J₀)
  have hd₀ : (d : ℝ) ≤ J₀ := (hd.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))).trans (hmono hA₀)
  have hN : (N : ℝ) ≤ Q τ A₁ := by
    refine le_trans ?_ (Q_pow_bound hτ A₀ 4 (by norm_num))
    change (N : ℝ) ≤ J₀^4
    have hj : 1 ≤ J₀ := by linarith
    have hd' : (d : ℝ) + 1 ≤ 2 * J₀ := by linarith
    have hm' : (M : ℝ) + Q₁ + 1 ≤ 3 * J₀ := by linarith
    calc
      _ ≤ J₀ * (2*J₀) * (3*J₀) := by dsimp [N]; push_cast; gcongr
      _ = 6*J₀^3 := by ring
      _ ≤ _ := by
        rw [show J₀^4 = J₀ * J₀^3 by ring]
        gcongr
        linarith
  have hNM : M ≤ N := by
    dsimp [N]
    exact Nat.le_trans (by omega : M ≤ M+Q₁+1) (Nat.le_mul_of_pos_left _ (by positivity))
  have hNQ : Q₁ ≤ N := by
    dsimp [N]
    exact Nat.le_trans (by omega : Q₁ ≤ M+Q₁+1) (Nat.le_mul_of_pos_left _ (by positivity))
  have hN₁ : 1 ≤ N := hM.trans hNM
  have hNk : (k+1)*Q₀ ≤ N := by
    dsimp [N]
    calc
      _ ≤ (k+1)*(M+Q₁+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact Nat.le_mul_of_pos_left _ (by omega)
  have hNd : d*Q₁ ≤ N := by
    dsimp [N]
    calc
      _ ≤ (d+1)*(M+Q₁+1) := by gcongr <;> omega
      _ ≤ _ := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hbudget (e t : ℕ) (he : e ≤ 2*d) (ht : t ≤ C) :
      (GridsSpec.budget e N t : ℝ) ≤ K := by
    have hsize : (e : ℝ) ≤ τ ^ A₁ := by
      have hh : τ ^ a₀ ≤ τ ^ A₀ := pow_le_pow_right₀ (by linarith) hA₀
      have he₀ : (e : ℝ) ≤ 2 * d := by exact_mod_cast he
      have he' : (e : ℝ) ≤ 2 * τ ^ A₀ :=
        he₀.trans (mul_le_mul_of_nonneg_left (hd.trans hh) (by norm_num))
      have hpow : 2 ≤ τ^4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hτ 4]
      refine he'.trans ?_
      change 2 * τ ^ A₀ ≤ τ ^ (A₀ + 4)
      rw [pow_add τ A₀ 4, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hceil : N ≤ ⌈Q τ A₁⌉₊ := by exact_mod_cast hN.trans (Nat.le_ceil _)
    refine (by exact_mod_cast (budget_mono_input (d := e) (C := t) hceil) :
      (GridsSpec.budget e N t : ℝ) ≤ GridsSpec.budget e ⌈Q τ A₁⌉₊ t).trans
      ((budget_le_Q A₁ t hτ hsize).trans (hmono ?_))
    dsimp only [A₂]
    exact (Nat.mul_le_mul_left _ (by omega : 3*t+1 ≤ 3*C+1)).trans (Nat.le_add_right ..)
  have hNK : (N : ℝ) ≤ K := hN.trans (hmono (by dsimp [A₂]; omega))
  have hJb : 2 * J^8 ≤ Q τ b := by
    refine le_trans ?_ (Q_pow_bound hτ E 10 (by norm_num))
    rw [show J^10 = J^2 * J^8 by ring]
    gcongr
    nlinarith
  have hlength : 2 * J^8 ≤ H := hJb.trans ((Real.le_log_iff_exp_le Hpos).mp hH)
  have hH₁ : 1 ≤ H := by
    have h : 1 ≤ J^8 := one_le_pow₀ (by linarith)
    linarith
  have hP₁ : 1 ≤ T.P := (one_le_Q hτ b).trans hP
  have hPV : T.P ≤ T.V := by
    simpa [H] using (le_div_iff₀ T.positiveP).mp hH₁
  have hV₁ := hP₁.trans hPV
  have hNupper : (T.N : ℝ) ≤ T.V + 1 := by linarith only [(abs_le.mp hNV).2]
  obtain ⟨LF,_⟩ := Bch.logarithmFiltration G k X.toFilteredLieGroup
  have hn := lowerCentral_trivial LF
  have hRpow : R^18 ≤ Q τ c := Q_pow_bound hτ (max E V) 18 (by norm_num)
  have hJprec : 1 / J ≤ precision τ a₀ :=
    one_div_le_one_div_of_le (Real.exp_pos _)
      ((hmono hA₀).trans (hJ₀K.trans hKJ))
  obtain ⟨S,hS,hgood⟩ := retain_residual_labels A L μ Φ g' hF hΦ hμ hV₁ hPV hNupper
    band ν hsub hν (show 0 < 1 / J by positivity) (hJprec.trans hres)
  refine ⟨S, ?_, ?_⟩
  · refine le_trans ?_ hS
    have hq : 32 * J * Q τ a₀ ≤ Q τ c := by
      refine le_trans ?_ hRpow
      have hh : (32 : ℝ) ≤ R^16 := by
        have : (128 : ℝ) ≤ R := hJ128.trans hJR
        exact (by norm_num : (32 : ℝ) ≤ 128^16).trans (pow_le_pow_left₀ (by norm_num) this _)
      rw [show R^18 = R^16 * R * R by ring]
      have hQaR := ((hmono hA₀).trans (hJ₀K.trans hKJ)).trans hJR
      exact mul_le_mul (mul_le_mul hh hJR hJpos.le (by positivity)) hQaR
        (Real.exp_pos _).le (by positivity)
    calc
      _ ≤ T.P / (32 * J * Q τ a₀) := div_le_div_of_nonneg_left T.positiveP.le (mul_pos (by positivity) (Real.exp_pos _)) hq
      _ = (1/J) * (T.P / Q τ a₀) / 32 := by ring
      _ ≤ _ := by gcongr
  intro p hp
  let w : ℤ → ℂ := fun m => conjugate (Φ (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T p m))))
  have hw (m : ℤ) : ‖w m‖ ≤ 1 := by
    dsimp only [w]
    rw [show ∀ z : ℂ, ‖conjugate z‖ = ‖z‖ from Complex.norm_conj]
    exact hΦ _
  have hraw : H / (4 * J) ≤
      ‖∑ m ∈ gridSamples T p, (a p m - averagedAtom A L.star L.plus L.samples μ p m) * w m‖ := by
    have hh := hgood p hp
    unfold labelCorrelation at hh
    have hpp : 0 < (p.val : ℝ) := lt_of_lt_of_le T.positiveP (T.band p).1
    have hpV := div_pos hpp T.positiveV
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpV] at hh
    have hv : H * (p.val : ℝ) ≤ 2 * T.V := by
      rw [show 2*T.V = H*(2*T.P) by dsimp [H]; field_simp <;> ring]
      exact mul_le_mul_of_nonneg_left (T.band p).2 Hpos.le
    apply le_of_mul_le_mul_left (a := (p.val : ℝ) / T.V) _ hpV
    refine le_trans ?_ hh
    have := (div_le_div_iff_of_pos_right
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hJpos) T.positiveV)).mpr hv
    convert this using 1 <;> field_simp [T.positiveV.ne', hJpos.ne'] <;> ring
  have hNKJ := hNK.trans hKJ
  obtain ⟨m₀,o,n,hm₀,hnpos,hgrid,hlen,hoff,hmean⟩ :=
    hfreeze A L μ hn hN₁ (rationalBasis_mono hB hNM) (by exact_mod_cast hNk)
      hNupper hμ hF (fun x y => (hFL x y).trans (by gcongr; exact quotientDistance_nonneg B x y))
      J hJ128 hlength hP₁ hNKJ ((le_add_of_nonneg_right zero_le_one : (k : ℝ) ≤ (k : ℝ)+1).trans
        (hk.trans (hJ₀K.trans hKJ)))
      (hperiod.trans ((hmono hA₀).trans (hJ₀K.trans hKJ)))
      ((hbudget d F₁ (by omega) (by dsimp [C]; omega)).trans hKJ)
      ((hbudget d F₂ (by omega) (by dsimp [C]; omega)).trans hKJ) p w hw hraw
  let u := FilteredLieGroup.AdaptedPolynomial.eval (A.E p) (m₀ : ℝ)
  let y : L.plus := ⟨FilteredLieGroup.AdaptedPolynomial.eval (A.γ p) (m₀ : ℝ), L.samples p m₀⟩
  let F₀ := ShiftedTestSpec.shiftedTest D.Y.lattice X.lattice A.model.incl F u y
  let x (j : Fin n) := FilteredLieGroup.AdaptedPolynomial.eval (A.h p) (progressionIndex o L.period j)
  let w' (j : Fin n) := w (progressionIndex o L.period j)
  obtain ⟨μ',hμ',hmue⟩ := shifted_average_identification A.model.incl (Intersection L) D.Y.lattice
    D.lattice_eq.symm A.K μ hμ F u y
  have hmean' : 1 / J^13 ≤ ‖weightedMean (fun j => QuotientGroup.mk (x j)) w'
      (fun q => F₀ q - fibreAverage D.Y.lattice A.K μ' F₀ q)‖ := by
    convert hmean using 2
    unfold weightedMean
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (w' j * ·) (hmue (x j)).symm
  have hlat : D.Y.lattice ≤ L.star.comap A.model.incl := D.lattice_eq.le
  have hreps := ShiftedTest.representative D.Y.lattice L.star X.lattice L.plus
    L.star_le L.le_plus L.normal A.model.incl hlat F u y
  have hFc := continuous_of_quotientDistance_bound B F M (by positivity) hFL
  have hF₀c : Continuous F₀ := by
    apply (QuotientGroup.isQuotientMap_mk D.Y.lattice).continuous_iff.mpr
    rw [show F₀ ∘ QuotientGroup.mk = _ from funext hreps]
    exact hFc.comp (QuotientGroup.continuous_mk.comp
      ((continuous_mul_const (y : G.G)).comp
        ((continuous_const_mul u).comp A.model.embedding.continuous)))
  have hF₀₁ (q : D.Y.Quotient) : ‖F₀ q‖ ≤ 1 := by
    induction q using QuotientGroup.induction_on with
    | H q => dsimp only [F₀]; rw [hreps]; exact hF _
  let I := coordinatesOfLinearMap D.basis.basis B.basis D.inclLie.toLinearMap
  have hI : ‖I‖ ≤ (N : ℝ) := (coordinatesOfLinearMap_norm _ _ _ D.incl_height).trans (by
    exact_mod_cast (Nat.mul_le_mul_right Q₁ D.dim_le).trans hNd)
  have hlog (x : A.model.H.G) : ChartSpec.logCoords B.basis (A.model.incl x) =
      I (ChartSpec.logCoords D.basis.basis x) := by
    have he : A.model.incl x = G.exp (D.inclLie (A.model.H.log x)) := by
      rw [D.incl_exp, (Bch.diffeomorphism A.model.H).2.1]
    have he' : ChartSpec.logCoords D.basis.basis x = D.basis.basis.equivFun (A.model.H.log x) := rfl
    rw [he,he']
    simp [I, coordinatesOfLinearMap]
    funext i
    change B.basis.repr (G.log (G.exp (D.inclLie (A.model.H.log x)))) i = _
    rw [(Bch.diffeomorphism G).1]
  have hu : ‖ChartSpec.logCoords B.basis u‖ ≤ (N : ℝ) := by
    have hm := grid_sample_real_window T p hNupper hm₀
    exact (smooth_log_variation B _ (by positivity) (A.smooth p) hm hm).1.trans (by exact_mod_cast hNk)
  have hAvg j (hj : j ≤ k) (ω) (hω : FibreProbability D.Y.lattice (Tower.group j) ω) :
      ObservableBounds D.basis 1 (K^3) (fibreAverage D.Y.lattice (Tower.group j) ω F₀) := by
    letI := Tower.normal j
    obtain ⟨h₁,h₂⟩ := havg G A.model.H d D.dim N X D.Y B D.basis hn D.nilpotence hN₁
      (rationalBasis_mono hB hNM) (rationalBasis_mono D.rationalBasis hNQ)
      L.star L.plus L.star_le L.le_plus L.normal A.model.incl I hI hlog hlat
      (Tower.group j) ω hω u hu F N (by positivity) hF
      (fun x y => (hFL x y).trans (by gcongr; exact quotientDistance_nonneg B x y)) y
    refine ⟨h₁, fun s t => (h₂ s t).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (quotientDistance_nonneg D.basis s t)
    have hb₁ : ChainMetricSpec.budget d N C₁ ≤ K :=
      hbudget d C₁ (by omega) (by dsimp [C]; omega)
    have hb₂ : ChainMetricSpec.budget (D.dim+d) N C₂ ≤ K :=
      hbudget (D.dim+d) C₂ (by have := D.dim_le; omega) (by dsimp [C]; omega)
    calc
      _ ≤ K * (K * K) := mul_le_mul hNK
        (mul_le_mul hb₁ hb₂ (Nat.cast_nonneg _) hKpos.le) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hKpos.le
      _ = _ := by ring
  have hDesc (i : Fin k) (P P₀) (hP : ObservableBounds D.basis 1 (K^3) P)
      (hrep : ∀ x, P₀ (QuotientGroup.mk ((Tower.quotient i).proj x)) = P (QuotientGroup.mk x)) :
      ObservableBounds (Tower.quotient i).basis 1 (K^8) P₀ := by
    let W := Tower.quotient i
    have hdW : W.dim ≤ d := W.dim_le.trans D.dim_le
    have hmul : W.dim * Q₁ ≤ N := (Nat.mul_le_mul_right _ hdW).trans hNd
    obtain ⟨h₁,h₂⟩ := hdesc W D.nilpotence hN₁ hNQ hmul
      (rationalBasis_mono D.rationalBasis hNQ) P P₀ (K^3) (by positivity) hP hrep
    have h₃ : ChainMetricSpec.budget D.dim N C₃ ≤ K := hbudget D.dim C₃ (by have := D.dim_le; omega) (by dsimp [C]; omega)
    have h₄ : ChainMetricSpec.budget W.dim N C₄ ≤ K := hbudget W.dim C₄ (by omega) (by dsimp [C]; omega)
    have hg : (2 : ℝ)^g ≤ K := by
      have hg' : (2 : ℝ)^g ≤ Q τ (2^g) := by exact_mod_cast constant_le_Q hτ (2^g)
      exact hg'.trans ((hmono (Nat.le_add_left (2^g) (a₀+k+129))).trans hJ₀K)
    refine ⟨h₁, fun s t => (h₂ s t).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (quotientDistance_nonneg W.basis s t)
    have hK₄ : 2 ≤ K^4 := (by norm_num : (2 : ℝ) ≤ 128^4).trans
      (pow_le_pow_left₀ (by norm_num) (hJ₀.trans hJ₀K) _)
    have hK₃ : 1 ≤ K^3 := one_le_pow₀ (by linarith)
    calc
      _ ≤ (2 + K^3 * K) * (1 + K * K * K) := by
        have h₃' : 0 ≤ ChainMetricSpec.budget D.dim N C₃ := Nat.cast_nonneg _
        have h₄' : 0 ≤ ChainMetricSpec.budget W.dim N C₄ := Nat.cast_nonneg _
        gcongr
      _ ≤ (2 * K^4) * (2 * K^3) := by
        rw [show K^3*K = K^4 by ring, show K*K*K = K^3 by ring]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 4 * K^7 := by ring
      _ ≤ _ := by
        rw [show K^8 = K * K^7 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith [hJ₀.trans hJ₀K]) (by positivity)
  obtain ⟨i,U,ω,hω,hzero,hU,hlarge⟩ :=
    contributing_difference Tower F₀ hF₀c hF₀₁ μ' hμ' n x w' (1/J^13)
      (K^3) (by positivity) (by positivity) hAvg (K^8) (by positivity) hDesc hmean'
  let W := Tower.quotient i
  have hWcount : ControlledCount τ E W.dim := by
    have hd' : (W.dim : ℝ) ≤ d := by exact_mod_cast W.dim_le.trans D.dim_le
    exact hd'.trans (hd.trans (pow_le_pow_right₀ (by linarith)
      (hA₀.trans (hA₀A₂.trans (Nat.le_add_right A₂ 10)))))
  have hWE : (Q₁ : ℝ) ≤ J := hQa.trans (hJ₀K.trans hKJ)
  have hWB : W.basis.structureConstantsHeightAtMost J :=
    fun i j l => height_mono (W.rationalBasis i j l) hWE
  have hU' : ObservableBounds W.basis J J U := by
    refine ⟨fun x => (hU.1 x).trans (by linarith),
      fun x y => (hU.2 x y).trans
        (mul_le_mul_of_nonneg_right ?_ (quotientDistance_nonneg W.basis x y))⟩
    refine le_trans ?_ ((Q_pow_bound hτ A₂ 10 (by norm_num)))
    calc
      _ ≤ K^2 * K^8 := by gcongr; nlinarith [hJ₀.trans hJ₀K]
      _ = _ := by ring
  have hkJ : (k : ℝ) ≤ J := by
    exact (le_add_of_nonneg_right zero_le_one : (k : ℝ) ≤ (k : ℝ)+1).trans
      (hk.trans (hJ₀K.trans hKJ))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Fin.pos i
  let δ := 1 / J^13 / (k : ℝ)
  have hδ : 4 * precision τ (E+16) ≤ δ := by
    have hq : J^16 ≤ Q τ (E+16) := Q_pow_bound hτ E 16 (by norm_num)
    calc
      _ ≤ 4 * (1 / J^16) := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (pow_pos hJpos _) hq) (by norm_num)
      _ ≤ _ := by
        dsimp [δ]
        rw [div_div, mul_one_div]
        apply (div_le_div_iff₀ (pow_pos hJpos _) (mul_pos (pow_pos hJpos _) hkpos)).mpr
        have h₁ : 4 * (k : ℝ) ≤ J^3 := by
          calc
            _ ≤ 4*J := by gcongr
            _ ≤ J^2 * J := by gcongr; nlinarith
            _ = _ := by ring
        rw [show J^16 = J^3 * J^13 by ring]
        nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ J^13 by positivity)]
  obtain ⟨z,m,F₁,hm,hmB,hfreq,hz,hF₁,hret⟩ := hvert τ W.basis W.centralBasis U hτ W.nilpotence
    W.central_lie ⟨hWcount,hWB,fun i j => height_mono (W.central_height i j) hWE⟩
    hU' _ W.rationalCentral W.centralSpace_eq ω hω hzero
    (fun j => QuotientGroup.mk (W.proj (x j))) w' δ hδ (fun j => hw _) hlarge
  obtain ⟨U₁,hU₁,hU₁b,hU₁m⟩ := scale_character W.basis hfreq (Real.exp_pos _) hF₁
    (fun j => QuotientGroup.mk (W.proj (x j))) w'
  have hrpow (q : ℕ) (hq : q ≤ 18) : R^q ≤ Q τ c :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ R) hq).trans hRpow
  have hRc : R ≤ Q τ c := by simpa using hrpow 1 (by omega)
  refine ⟨i,o,L.period,n,L.period_pos,
    (hperiod.trans ((hmono hA₀).trans (hJ₀K.trans (hKJ.trans hJR)))).trans hRc,
    hnpos, ?_, hoff.trans ?_, hgrid, ?_, ?_,
    z,m,U₁,hm,hmB.trans (hRV.trans hRc),hU₁,
    (fun j => height_mono (hz j) (hRV.trans hRc)), ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left Hpos.le (by positivity)
      ((pow_le_pow_left₀ hJpos.le hJR 12).trans (hrpow 12 (by omega)))).trans hlen
  · apply mul_le_mul_of_nonneg_right _ Hpos.le
    refine le_trans ?_ (hrpow 2 (by omega))
    exact (mul_le_mul_of_nonneg_left hJR (by norm_num)).trans (by nlinarith)
  · exact hWcount.trans (pow_le_pow_right₀ (by linarith) (by dsimp [c]; omega))
  · exact fun a b j => height_mono (hWB a b j) (hJR.trans hRc)
  · exact ⟨hU₁b.1, fun x y => (hU₁b.2 x y).trans
      (mul_le_mul_of_nonneg_right (one_le_Q hτ c) (quotientDistance_nonneg W.basis x y))⟩
  · change precision τ c ≤ ‖weightedMean (fun j => QuotientGroup.mk (W.proj (x j))) w' U₁‖
    rw [hU₁m]
    refine le_trans ?_ (div_le_div_of_nonneg_right hret (Real.exp_pos _).le)
    have hQV : 0 < Q τ V := Real.exp_pos _
    have hden : J^13 * (k : ℝ) * (2 * Q τ V) * Q τ V ≤ Q τ c := by
      refine le_trans ?_ hRpow
      calc
        _ ≤ R^13 * R * (2 * R) * R := by
          have h₁ := pow_le_pow_left₀ hJpos.le hJR 13
          have h₂ := hkJ.trans hJR
          have h₃ := mul_le_mul_of_nonneg_left hRV (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul
            (mul_le_mul (mul_le_mul h₁ h₂ hkpos.le (by positivity)) h₃ (by positivity) (by positivity))
            hRV hQV.le (by positivity)
        _ = 2 * R^16 := by ring
        _ ≤ _ := by rw [show R^18 = R^2 * R^16 by ring]; gcongr; nlinarith
    have hpos : 0 < J^13 * (k : ℝ) * (2 * Q τ V) * Q τ V := by positivity
    simp only [precision, δ, div_div]
    change 1 / Q τ c ≤ 1 / (J^13 * (k : ℝ) * (2 * Q τ V) * Q τ V)
    exact one_div_le_one_div_of_le hpos hden

end
end LocalUniformity.VerticalBias
