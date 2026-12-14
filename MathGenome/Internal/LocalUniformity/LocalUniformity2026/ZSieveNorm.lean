import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveNorm
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.Monotone
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace LocalUniformity.Eisenstein.ZSieveNorm

open SieveNormSpec
open scoped BigOperators
noncomputable section

private theorem generator_eq (I : NonzeroIdeal) :
    principal (normalizedGenerator I) = I.val :=
  (Eis.normalized_generator_spec I).1.1

private theorem generator_ne_zero (I : NonzeroIdeal) : normalizedGenerator I ≠ 0 := by
  intro h
  exact I.property (by simpa [h, principal] using (generator_eq I).symm)

theorem finite_band (S : Set (Ideal Integer)) (X : ℝ) : Finite (Band S X) := by
  let K : ℤ := ⌈4 * X + 1⌉
  have coordBound (I : Band S X) :
      (normalizedGenerator I.val).re ∈ Finset.Icc (-K) K ∧
      (normalizedGenerator I.val).im ∈ Finset.Icc (-K) K := by
    let x := normalizedGenerator I.val
    have hn : (idealNorm I.val : ℝ) = normSquared (embedding x) := by
      simpa only [generator_eq, idealNorm, x] using Eis.norm_index x (generator_ne_zero I.val)
    have hpoly : (idealNorm I.val : ℝ) =
        (x.re : ℝ)^2 - (x.re : ℝ) * (x.im : ℝ) + (x.im : ℝ)^2 :=
      hn.trans ((embedding_norm x).1.trans (embedding_norm x).2)
    have hu : (idealNorm I.val : ℝ) < 2 * X := I.property.2.2.2
    have hk : 4 * X + 1 ≤ (K : ℝ) := Int.le_ceil _
    have hq := sq_nonneg ((x.re : ℝ) - (x.im : ℝ))
    have hbr : -(K : ℝ) ≤ (x.re : ℝ) ∧ (x.re : ℝ) ≤ K := by
      constructor
      · nlinarith [sq_nonneg ((x.re : ℝ) + 1)]
      · nlinarith [sq_nonneg ((x.re : ℝ) - 1)]
    have hbi : -(K : ℝ) ≤ (x.im : ℝ) ∧ (x.im : ℝ) ≤ K := by
      constructor
      · nlinarith [sq_nonneg ((x.im : ℝ) + 1)]
      · nlinarith [sq_nonneg ((x.im : ℝ) - 1)]
    exact ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hbr.1, by exact_mod_cast hbr.2⟩,
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hbi.1, by exact_mod_cast hbi.2⟩⟩
  let f (I : Band S X) : (Finset.Icc (-K) K : Finset ℤ) × (Finset.Icc (-K) K : Finset ℤ) :=
    (⟨(normalizedGenerator I.val).re, (coordBound I).1⟩,
      ⟨(normalizedGenerator I.val).im, (coordBound I).2⟩)
  apply Finite.of_injective f
  intro I J h
  have he : normalizedGenerator I.val = normalizedGenerator J.val :=
    QuadraticAlgebra.ext
      (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)
  exact Subtype.ext (Subtype.ext ((generator_eq I.val).symm.trans
    ((congrArg principal he).trans (generator_eq J.val))))

def sieveBound : sieveBoundType := sieveBoundValue

private theorem finite_matrix_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℂ) (z : κ → ℂ) :
    ∑ i, ‖∑ j, z j * A i j‖ ^ 2 ≤
      (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := norm_sum_le Finset.univ (fun j => z j * A i j)
  simp only [norm_mul] at h
  calc
    _ ≤ (∑ j, ‖z j‖ * ‖A i j‖) ^ 2 := by gcongr
    _ ≤ _ := by
      rw [mul_comm]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

theorem least_bound : leastBoundStatement := by
  intro S M N _ _
  let := finite_band S M
  let := finite_band S N
  let := Fintype.ofFinite (Band S M)
  let := Fintype.ofFinite (Band S N)
  let T := {b | IsBound S M N b}
  have hclosed : IsClosed T := by
    have hrepr : T = Set.Ici 0 ∩ ⋂ z : Band S N → ℂ,
        {b : ℝ | outputMass (M := M) z ≤ b * mass z} := by
      ext b
      simp [T, IsBound]
    rw [hrepr]
    exact isClosed_Ici.inter (isClosed_iInter fun z =>
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  have hnonempty : T.Nonempty := by
    refine ⟨∑ m : Band S M, ∑ n : Band S N, ‖entry m n‖ ^ 2, ?_, ?_⟩
    · positivity
    · intro z
      simpa only [outputMass, mass, finsum_eq_sum_of_fintype] using finite_matrix_bound entry z
  have hbelow : BddBelow T := ⟨0, fun _ h => h.1⟩
  exact ⟨hclosed.csInf_mem hnonempty hbelow, fun _ h => csInf_le hbelow h⟩

/-- The squared Euclidean bound for a finite complex matrix also bounds its transpose. -/
private theorem transpose_bound {ι κ : Type} [Fintype ι] [Fintype κ]
    {B : κ → ι → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b)
    (hb : ∀ y : ι → ℂ, ∑ j, ‖∑ i, y i * B j i‖ ^ 2 ≤ b * ∑ i, ‖y i‖ ^ 2)
    (z : κ → ℂ) :
    ∑ i, ‖∑ j, z j * B j i‖ ^ 2 ≤ b * ∑ j, ‖z j‖ ^ 2 := by
  let x (i : ι) := ∑ j, z j * B j i
  let y (i : ι) := star (x i)
  let w (j : κ) := ∑ i, y i * B j i
  let e : ℝ := ∑ i, ‖x i‖ ^ 2
  have he : (e : ℂ) = ∑ j, z j * w j := by
    simp only [e, Complex.ofReal_sum, Complex.sq_norm,
      ← Complex.mul_conj, ← Complex.star_def, w, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [show x i = ∑ j, z j * B j i from rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change z j * B j i * star (x i) = z j * (star (x i) * B j i)
    ring
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  by_cases hezero : e = 0
  · change e ≤ _
    rw [hezero]
    exact mul_nonneg hb0 (by positivity)
  · have hepos := lt_of_le_of_ne he0 (Ne.symm hezero)
    have h1 : e ≤ ∑ j, ‖z j‖ * ‖w j‖ := by
      simpa only [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he0, norm_mul]
        using norm_sum_le Finset.univ (fun j => z j * w j)
    have h2 : e ^ 2 ≤ (∑ j, ‖z j‖ ^ 2) * ∑ j, ‖w j‖ ^ 2 :=
      (by gcongr : e ^ 2 ≤ (∑ j, ‖z j‖ * ‖w j‖) ^ 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    have h3 : ∑ j, ‖w j‖ ^ 2 ≤ b * e := by
      simpa only [w, y, norm_star, e] using hb y
    change e ≤ _
    apply le_of_mul_le_mul_right _ hepos
    calc
      e * e = e ^ 2 := by ring
      _ ≤ _ := h2
      _ ≤ (b * ∑ j, ‖z j‖ ^ 2) * e := by
        rw [mul_comm b, mul_assoc]
        gcongr

private theorem matrix_bound_by_classes {ι κ γ : Type}
    [Fintype ι] [Fintype κ] [Fintype γ]
    {A : ι → κ → ℂ} {B : κ → ι → ℂ} {b : ℝ}
    (c : κ → γ) (r : ι → γ → ℂ)
    (hr : ∀ i g, ‖r i g‖ ≤ 1) (hAB : ∀ i j, A i j = r i (c j) * B j i)
    (hb : 0 ≤ b)
    (hB : ∀ y : ι → ℂ, ∑ j, ‖∑ i, y i * B j i‖ ^ 2 ≤ b * ∑ i, ‖y i‖ ^ 2)
    (z : κ → ℂ) :
    ∑ i, ‖∑ j, z j * A i j‖ ^ 2 ≤ (Fintype.card γ : ℝ) * b * ∑ j, ‖z j‖ ^ 2 := by
  classical
  let zc (g : γ) (j : κ) : ℂ := if c j = g then z j else 0
  let T (i : ι) (g : γ) := r i g * ∑ j, zc g j * B j i
  have hdecomp (i : ι) : ∑ j, z j * A i j = ∑ g, T i g := by
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [zc, hAB, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    ring
  have hrow (i : ι) : ‖∑ j, z j * A i j‖ ^ 2 ≤
      (Fintype.card γ : ℝ) * ∑ g, ‖∑ j, zc g j * B j i‖ ^ 2 := by
    rw [hdecomp]
    have htriangle := norm_sum_le Finset.univ (T i)
    calc
      _ ≤ (∑ g, ‖T i g‖) ^ 2 := by gcongr
      _ ≤ (Fintype.card γ : ℝ) * ∑ g, ‖T i g‖ ^ 2 := by
        simpa using
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : γ => (1 : ℝ)) (fun g => ‖T i g‖))
      _ ≤ _ := by
        gcongr with g
        dsimp only [T]
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_right (hr i g) (norm_nonneg _)
  have hmass : ∑ g : γ, ∑ j, ‖zc g j‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [zc, apply_ite, Finset.sum_ite_eq]
  calc
    _ ≤ ∑ i : ι, (Fintype.card γ : ℝ) * ∑ g : γ, ‖∑ j, zc g j * B j i‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = (Fintype.card γ : ℝ) * ∑ g : γ, ∑ i : ι, ‖∑ j, zc g j * B j i‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card γ : ℝ) * ∑ g : γ, b * ∑ j, ‖zc g j‖ ^ 2 := by
      gcongr with g
      exact transpose_bound hb hB (zc g)
    _ = _ := by rw [← Finset.mul_sum, hmass, mul_assoc]

open private principal_mem principal_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private not_unit_residue finite_symbol_support val_pos_prime val_pos_iff residue_root_spec
  phase_add phase_integral
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem excludes_two {S : Set (Ideal Integer)} {ms : Finset (Ideal Integer)}
    (hs : ValidExclusions ms S) {I : NonzeroIdeal} (hi : IsGood S I.val)
    (P : NonzeroIdeal) (hp : P.val.IsPrime) (hle : I.val ≤ P.val) :
    (2 : Integer) ∉ P.val :=
  fun h => hi P.val (hs.2.2.2 P.val P.property hp (Or.inl h)) hle

private theorem ideal_odd {S : Set (Ideal Integer)} {ms : Finset (Ideal Integer)}
    (hs : ValidExclusions ms S) {I : NonzeroIdeal} (hi : IsGood S I.val) :
    QuadraticGaussSpec.oddIdeal I := by
  by_contra h
  obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ h
  have hiP : I.val ≤ P := le_sup_left.trans hle
  have hp0 : P ≠ ⊥ := fun he => I.property (le_bot_iff.mp (he ▸ hiP))
  exact excludes_two hs hi ⟨P, hp0⟩ hp.isPrime hiP
    ((le_sup_right.trans hle) (Ideal.mem_span_singleton_self 2))

private theorem lift_odd {S : Set (Ideal Integer)} {ms : Finset (Ideal Integer)}
    (hs : ValidExclusions ms S) {I : NonzeroIdeal} (hi : IsGood S I.val) :
    QuadraticSpec.odd (normalizedGenerator I) := by
  let J : NonzeroIdeal := ⟨principal 2, (principal_nonzero _).2 (by decide)⟩
  by_contra h
  obtain ⟨P, hp, hJP, hm⟩ := (not_unit_residue J _).mp h
  have hiP : I.val ≤ P.val := by
    rw [← generator_eq I]
    exact (Ideal.span_singleton_le_iff_mem (I := P.val)).mpr hm
  exact excludes_two hs hi P hp hiP (hJP (Ideal.mem_span_singleton_self 2))

private theorem quadratic_sq_on_unit {S : Set (Ideal Integer)} {ms : Finset (Ideal Integer)}
    (hs : ValidExclusions ms S) {I : NonzeroIdeal} (hi : IsGood S I.val) (a : Integer)
    (ha : IsUnit (Ideal.Quotient.mk I.val a)) :
    quadraticSymbol I a ^ 2 = 1 := by
  rw [quadraticSymbol, residueSymbolPower, finprod_eq_prod _ (finite_symbol_support 2 I 1 a),
    ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro P _
  by_cases hv : idealValuation P.val I = 0
  · simp [hv]
  have hp := val_pos_prime P I (Nat.pos_of_ne_zero hv)
  have hle := (val_pos_iff P I hp).mp (Nat.pos_of_ne_zero hv)
  have hn : a ∉ P.val := fun h => (not_unit_residue I a).mpr ⟨P, hp, hle, h⟩ ha
  have hx : Ideal.Quotient.mk P.val a ≠ 0 := fun h => hn (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hr := (residue_root_spec (Or.inl rfl) hp (excludes_two hs hi P hp hle) hx).1
  have h2 := congrArg embedding hr
  rw [map_pow, map_one] at h2
  simp only [localSymbolPower, ite_eq_right hn, zpow_one, residueSymbol]
  rw [pow_right_comm, h2, one_pow]

private theorem entry_zero_of_common_prime
    {S : Set (Ideal Integer)} {ms : Finset (Ideal Integer)}
    (hs : ValidExclusions ms S) {I J : NonzeroIdeal} (hI : IsGood S I.val)
    (h : I.val ⊔ J.val ≠ ⊤) :
    quadraticSymbol I (normalizedGenerator J) = 0 := by
  obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ h
  have hiP : I.val ≤ P := le_sup_left.trans hle
  have hp0 : P ≠ ⊥ := fun he => I.property (le_bot_iff.mp (he ▸ hiP))
  apply (Symbols.symbol_nonunit 2 I 1 _ (Or.inl rfl) (excludes_two hs hI)).mpr
  apply (not_unit_residue I _).mpr
  refine ⟨⟨P, hp0⟩, hp.isPrime, hiP, le_sup_right.trans hle ?_⟩
  rw [← generator_eq J]
  exact Ideal.mem_span_singleton_self _

private theorem unit_of_coprime {I J : NonzeroIdeal} (h : I.val ⊔ J.val = ⊤) :
    IsUnit (Ideal.Quotient.mk I.val (normalizedGenerator J)) := by
  by_contra hn
  obtain ⟨P, hp, hle, hm⟩ := (not_unit_residue I _).mp hn
  have hj : J.val ≤ P.val := by
    rw [← generator_eq J]
    exact (Ideal.span_singleton_le_iff_mem (I := P.val)).mpr hm
  exact hp.ne_top (top_le_iff.mp (h ▸ sup_le hle hj))

private theorem phase_eq_of_sub_eq_integral {z w : ℂ} (a : Integer)
    (h : z - w = embedding a) : phase z = phase w := by
  rw [show z = (z - w) + w by ring, phase_add, h, phase_integral, one_mul]

private theorem dualSum_congr_mod_four {a b : Integer}
    (h : QuadraticSpec.residue 4 a = QuadraticSpec.residue 4 b) :
    QuadraticSpec.dualSum a = QuadraticSpec.dualSum b := by
  obtain ⟨r, hr⟩ := (principal_mem _ 4).mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).mp h)
  have he : embedding a - embedding b = 4 * embedding r := by
    simpa only [map_sub, map_mul, map_ofNat] using congrArg embedding hr
  unfold QuadraticSpec.dualSum
  congr 1
  apply finsum_congr
  intro y
  apply phase_eq_of_sub_eq_integral (-(r * (Quotient.out y) ^ 2))
  simp only [map_neg, map_mul, map_pow]
  linear_combination -(embedding (Quotient.out y) ^ 2) / 4 * he

private theorem gamma_mod_four_of_finite_identity
    (h : QuadraticSpec.finiteIdentityStatement)
    {a b : Integer} (ha : a ≠ 0) (hb : b ≠ 0)
    (hoa : QuadraticSpec.odd a) (hob : QuadraticSpec.odd b)
    (he : QuadraticSpec.residue 4 a = QuadraticSpec.residue 4 b) :
    QuadraticSpec.gammaValue a = QuadraticSpec.gammaValue b := by
  rw [h a ha hoa, h b hb hob, dualSum_congr_mod_four he]

/-- The reciprocity sign is constant on a column class, for each fixed row. -/
private theorem reciprocity_residue
    (hΓ : ∀ a b : Integer, a ≠ 0 → b ≠ 0 → QuadraticSpec.odd a → QuadraticSpec.odd b →
      QuadraticSpec.residue 4 a = QuadraticSpec.residue 4 b →
      QuadraticSpec.gammaValue a = QuadraticSpec.gammaValue b)
    {a b c : Integer} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hoa : QuadraticSpec.odd a) (hob : QuadraticSpec.odd b) (hoc : QuadraticSpec.odd c)
    (he : QuadraticSpec.residue 4 b = QuadraticSpec.residue 4 c) :
    QuadraticSpec.reciprocityValue a b = QuadraticSpec.reciprocityValue a c := by
  unfold QuadraticSpec.reciprocityValue
  rw [hΓ b c hb hc hob hoc he]
  congr 1
  apply hΓ (a * b) (a * c) (mul_ne_zero ha hb) (mul_ne_zero ha hc)
  · simpa only [QuadraticSpec.odd, map_mul] using hoa.mul hob
  · simpa only [QuadraticSpec.odd, map_mul] using hoa.mul hoc
  · simp only [map_mul, he]

/-- The matrix comparison from the mod-four descent of the Gauss sum and reciprocity. -/
private theorem symmetry_of_gauss_mod_four
    (hΓ : ∀ a b : Integer, a ≠ 0 → b ≠ 0 → QuadraticSpec.odd a → QuadraticSpec.odd b →
      QuadraticSpec.residue 4 a = QuadraticSpec.residue 4 b →
      QuadraticSpec.gammaValue a = QuadraticSpec.gammaValue b)
    (hrec : QuadraticGaussSpec.reciprocityStatement) : symmetryStatement := by
  classical
  intro ms S hs
  let J : NonzeroIdeal := ⟨principal 4, (principal_nonzero _).2 (by decide)⟩
  let := Symbols.finite_residue J
  let := Fintype.ofFinite (Integer ⧸ J.val)
  refine ⟨(Fintype.card (Integer ⧸ J.val) : ℝ) + 1, by positivity, ?_⟩
  intro M N hM hN
  let := finite_band S M
  let := finite_band S N
  let := Fintype.ofFinite (Band S M)
  let := Fintype.ofFinite (Band S N)
  let c (n : Band S N) : Integer ⧸ J.val := QuadraticSpec.residue 4 (normalizedGenerator n.val)
  let R (m : Band S M) (g : Integer ⧸ J.val) : ℂ :=
    if h : ∃ n, c n = g then
      QuadraticSpec.reciprocityValue (normalizedGenerator m.val)
        (normalizedGenerator (Classical.choose h).val)
    else 0
  let r (m : Band S M) (g : Integer ⧸ J.val) : ℂ :=
    if ‖R m g‖ ≤ 1 then R m g else 0
  have hr m g : ‖r m g‖ ≤ 1 := by
    by_cases h : ‖R m g‖ ≤ 1 <;> simp [r, h]
  have hR (m : Band S M) (n : Band S N) :
      R m (c n) = QuadraticSpec.reciprocityValue (normalizedGenerator m.val)
        (normalizedGenerator n.val) := by
    have h : ∃ k, c k = c n := ⟨n, rfl⟩
    dsimp only [R]
    rw [dite_eq_left h]
    exact reciprocity_residue hΓ (generator_ne_zero _) (generator_ne_zero _)
      (generator_ne_zero _) (lift_odd hs m.property.1) (lift_odd hs (Classical.choose h).property.1)
      (lift_odd hs n.property.1) (Classical.choose_spec h)
  have hAB (m : Band S M) (n : Band S N) : entry m n = r m (c n) * entry n m := by
    by_cases hcop : m.val.val ⊔ n.val.val = ⊤
    · have hm := quadratic_sq_on_unit hs m.property.1 _
        (unit_of_coprime hcop)
      have hn := quadratic_sq_on_unit hs n.property.1 _
        (unit_of_coprime (I := n.val) (J := m.val) (by rwa [sup_comm]))
      have hre := hrec m.val n.val (ideal_odd hs m.property.1) (ideal_odd hs n.property.1) hcop
      have hnr {a : ℂ} (h : a ^ 2 = 1) : ‖a‖ = 1 := by
        have he : ‖a‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_one]
        nlinarith [norm_nonneg a]
      have hnorm : ‖R m (c n)‖ ≤ 1 := by rw [hR, ← hre, norm_mul, hnr hm, hnr hn, one_mul]
      dsimp only [r, entry]
      rw [ite_eq_left hnorm, hR, ← hre]
      rw [mul_comm _ (quadraticSymbol n.val (normalizedGenerator m.val)),
        mul_assoc, ← pow_two, hm, mul_one]
    · have hcop' : n.val.val ⊔ m.val.val ≠ ⊤ := by simpa only [sup_comm] using hcop
      simp only [entry, entry_zero_of_common_prime hs n.property.1 hcop',
        entry_zero_of_common_prime hs m.property.1 hcop, mul_zero]
  obtain ⟨hB, _⟩ := least_bound S N M hN hM
  apply (least_bound S M N hM hN).2
  refine ⟨mul_nonneg (by positivity) hB.1, fun z => ?_⟩
  simp only [outputMass, mass, finsum_eq_sum_of_fintype]
  have hBT (y : Band S M → ℂ) :
      ∑ n : Band S N, ‖∑ m : Band S M, y m * entry n m‖ ^ 2 ≤
        sieveBoundValue S N M * ∑ m, ‖y m‖ ^ 2 := by
    simpa only [outputMass, mass, finsum_eq_sum_of_fintype] using hB.2 y
  apply (matrix_bound_by_classes c r hr hAB hB.1 hBT z).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB.1) (by positivity)

theorem symmetry_of_gauss_invariance
    (hΓ : QuadraticSpec.invarianceStatement)
    (hrec : QuadraticGaussSpec.reciprocityStatement) : symmetryStatement :=
  symmetry_of_gauss_mod_four hΓ.1 hrec

/-- The finite Gaussian identity is sufficient for the mod-four comparison. -/
theorem symmetry_of_finite_gauss_identity
    (hΓ : QuadraticSpec.finiteIdentityStatement)
    (hrec : QuadraticGaussSpec.reciprocityStatement) : symmetryStatement :=
  symmetry_of_gauss_mod_four (fun _ _ => gamma_mod_four_of_finite_identity hΓ) hrec

theorem symmetry : symmetryStatement :=
  symmetry_of_gauss_invariance QuadraticFormula.invariance ZQuadratic.reciprocity

end
end LocalUniformity.Eisenstein.ZSieveNorm
