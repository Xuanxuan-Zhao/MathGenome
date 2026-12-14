import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ResultV
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Substitute
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CentralFactorization
open scoped BigOperators

namespace LocalUniformity.ResultV

noncomputable section

universe u v

open InvPolySpec InvSizeSpec InvVerticalSpec ResultVSpec

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
open private quotientDistance_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private height_divInt_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}

private theorem height_mono {x S R : ℝ} (h : RationalEntryHeightAtMost x S) (hSR : S ≤ R) :
    RationalEntryHeightAtMost x R :=
  let ⟨z, hz, hh⟩ := h
  ⟨z, hz, hh.trans hSR⟩

private theorem height_floor {x M : ℝ} (h : RationalEntryHeightAtMost x M) :
    RationalEntryHeightAtMost x (⌊M⌋₊ : ℕ) := by
  obtain ⟨z, hz, hh⟩ := h
  exact ⟨z, hz, by exact_mod_cast Nat.le_floor hh⟩

private theorem q_mono (hA : 2 ≤ A) {C D : ℕ} (h : C ≤ D) : Q A C ≤ Q A D := by
  apply Real.exp_le_exp.mpr
  exact pow_le_pow_right₀ (by linarith) h

private theorem product_bound {A : ℝ} (hA : 2 ≤ A) (E : ℕ) :
    Q A 1 * (Q A E) ^ 2 ≤ Q A (max 1 E + 2) := by
  let J := max 1 E
  have h1 : A ^ 1 ≤ A ^ J := pow_le_pow_right₀ (by linarith) (le_max_left ..)
  have hE : A ^ E ≤ A ^ J := pow_le_pow_right₀ (by linarith) (le_max_right ..)
  unfold Q power
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change A ^ 1 + (A ^ E + A ^ E) ≤ A ^ (J + 2)
  rw [pow_add]
  calc
    _ ≤ 3 * A ^ J := by linarith
    _ ≤ _ := by
      have h : 3 ≤ A ^ 2 := by nlinarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A ^ J)

private theorem basis_scalar {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : Module.Basis (Fin 1) ℝ V) (z : V) :
    a.repr z 0 • a 0 = z := by
  simpa using a.sum_repr z

private theorem line_inputs (B : AdaptedIntegralBasis X d) {T : Submodule ℝ N.Algebra}
    (a : Module.Basis (Fin 1) ℝ T) (Z : T) (m : ℤ) (F : X.Quotient → ℂ)
    {M H : ℝ} (hdata : LineData B T a Z m F M)
    {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hbc : (b : ℝ) * c * M ≤ H)
    (hbm : (b : ℝ) ≤ H)
    (hInner : N.exp (((b : ℝ) • a 0 : T) : N.Algebra) ∈ X.lattice)
    (hOuter : ∀ z : T, N.exp (z : N.Algebra) ∈ X.lattice →
      ∃ w : ℤ, (c : ℝ) * a.repr z 0 = (w : ℝ)) :
    ∃ ξ : T →ₗ[ℝ] ℝ, HasVerticalFrequency X ξ F ∧ FrequencyHeight a H ξ ∧
      ∀ z : T, ξ z = 0 → z = 0 := by
  obtain ⟨⟨⟨hne, hcentral, hperiod⟩, hchar⟩, hm, hmb, _⟩ := hdata
  let s := a.repr Z 0
  have hZ : s • a 0 = Z := basis_scalar a Z
  have hs : s ≠ 0 := by
    intro hs
    apply hne
    have hz : Z = 0 := by simpa [hs] using hZ.symm
    exact congrArg Subtype.val hz
  have hscale (z : T) : (a.repr z 0 / s) • Z = z := by
    rw [← hZ, smul_smul, div_mul_cancel₀ _ hs, basis_scalar]
  let ξ : T →ₗ[ℝ] ℝ :=
    ((m : ℝ) / s) • ((Finsupp.lapply 0).comp a.repr.toLinearMap)
  have hξ (z : T) : ξ z = (m : ℝ) * (a.repr z 0 / s) := by
    change ((m : ℝ) / s) * a.repr z 0 = _
    ring
  have hcentralT (z : T) (Y : N.Algebra) : ⁅(z : N.Algebra), Y⁆ = 0 := by
    conv_lhs => rw [← hscale z]
    change ⁅(a.repr z 0 / s) • (Z : N.Algebra), Y⁆ = 0
    rw [smul_lie, hcentral, smul_zero]
  have hperiodT (z : T) : N.exp (z : N.Algebra) ∈ X.lattice ↔
      ∃ l : ℤ, a.repr z 0 / s = (l : ℝ) := by
    rw [← hperiod]
    rw [show (a.repr z 0 / s) • (Z : N.Algebra) = (z : N.Algebra) from
      congrArg Subtype.val (hscale z)]
  have hreprb : a.repr ((b : ℝ) • a 0) 0 = b := by simp
  obtain ⟨l, hl⟩ := (hperiodT _).mp hInner
  rw [hreprb] at hl
  have hbp : (0 : ℝ) < b := by exact_mod_cast hb
  have hcp : (0 : ℝ) < c := by exact_mod_cast hc
  have hlatZ : N.exp (Z : N.Algebra) ∈ X.lattice := by
    simpa using (hperiod 1).mpr ⟨1, by norm_num⟩
  obtain ⟨w, hw⟩ := hOuter Z hlatZ
  change (c : ℝ) * s = (w : ℝ) at hw
  have hwne : w ≠ 0 := by exact_mod_cast (hw ▸ mul_ne_zero hcp.ne' hs)
  have hmul : (b : ℝ) * c = (l : ℝ) * (w : ℝ) := by
    rw [← hl, ← hw]
    field_simp
  have hwabs : (1 : ℝ) ≤ |(w : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hwne
  have hlabs : |(l : ℝ)| ≤ (b : ℝ) * c := calc
    _ ≤ |(l : ℝ)| * |(w : ℝ)| := by simpa using mul_le_mul_of_nonneg_left hwabs (abs_nonneg (l : ℝ))
    _ = _ := by rw [← abs_mul, ← hmul, abs_of_nonneg (by positivity)]
  refine ⟨ξ, ⟨hcentralT, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := (hperiodT z).mp hz
    exact ⟨m * i, by rw [hξ, hi, Int.cast_mul]⟩
  · intro z x
    rw [hξ, ← hchar]
    exact congrArg (fun Y : N.Algebra => F (N.exp Y • x)) (congrArg Subtype.val (hscale z).symm)
  · intro i
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    refine ⟨Rat.divInt (m * l) (b : ℤ), ?_, ?_⟩
    · rw [Rat.cast_divInt, Int.cast_mul, Int.cast_natCast, hξ, a.repr_self]
      simp only [Finsupp.single_eq_same]
      rw [← hl]
      field_simp
    · have hr : rationalHeight (Rat.divInt (m * l) (b : ℤ)) ≤ max (m * l).natAbs b := by
        simpa [rationalHeight, RationalOpsSpec.height] using
          (height_divInt_le (a := m * l) (b := (b : ℤ)) (by exact_mod_cast hb.ne'))
      refine (Nat.cast_le.mpr hr).trans ?_
      rw [Nat.cast_max, max_le_iff]
      constructor
      · rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
        calc
          _ ≤ M * ((b : ℝ) * c) := mul_le_mul hmb hlabs (abs_nonneg _) ((abs_nonneg _).trans hmb)
          _ ≤ H := by simpa [mul_comm M] using hbc
      · simpa using hbm
  · intro z hz
    rw [hξ] at hz
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hz' : a.repr z 0 = 0 := (div_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hm')).resolve_right hs
    simpa [hz'] using (basis_scalar a z).symm

private theorem observable_bounds (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    {M H : ℝ} (hdiam : ∀ x y, B.quotientDistance x y ≤ H)
    (hlip : B.LipschitzObservable F) (hnorm : B.lipschitzNorm F ≤ M) :
    ObservableBounds B M M F := by
  let D := {c : ℝ | 0 ≤ c ∧ ∀ x y, ‖F x - F y‖ ≤ c * B.quotientDistance x y}
  obtain ⟨L, hL, hF⟩ := hlip
  have hne : D.Nonempty := ⟨L, hL, hF⟩
  have hnonneg : 0 ≤ sInf D := le_csInf hne (fun _ hx => hx.1)
  let x₀ : X.Quotient := QuotientGroup.mk (1 : N.G)
  have hupper : BddAbove (Set.range (fun x => ‖F x‖)) := by
    refine ⟨L * H + ‖F x₀‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h := (norm_add_le (F x - F x₀) (F x₀)).trans
      (add_le_add_left ((hF x x₀).trans (mul_le_mul_of_nonneg_left (hdiam x x₀) hL)) _)
    simpa only [sub_add_cancel] using h
  have hsup (x) : ‖F x‖ ≤ ⨆ y, ‖F y‖ := le_ciSup hupper x
  have hsup0 : 0 ≤ ⨆ y, ‖F y‖ := (norm_nonneg _).trans (hsup x₀)
  change (⨆ y, ‖F y‖) + sInf D ≤ M at hnorm
  refine ⟨fun x => (hsup x).trans (by linarith), fun x y => ?_⟩
  have hd0 := quotientDistance_nonneg B x y
  rcases hd0.eq_or_lt with hzero | hpos
  · simpa [← hzero] using hF x y
  · apply (div_le_iff₀ hpos).mp
    calc
      _ ≤ sInf D := le_csInf hne (fun c hc => (div_le_iff₀ hpos).mpr (hc.2 x y))
      _ ≤ M := by linarith

private theorem degree_one (β : Fin 1 → ℕ) : totalDegree β = β 0 := by
  simp [totalDegree]

private def oneIndex (k : ℕ) : Fin (k + 1) ≃ MultiIndex 1 k where
  toFun i := ⟨fun _ => i.val, by rw [degree_one]; omega⟩
  invFun β := ⟨β.val 0, by have h := β.property; rw [degree_one] at h; omega⟩
  left_inv _ := rfl
  right_inv β := Subtype.ext (funext fun i => by
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    rfl)

private def multi (p : X.AdaptedPolynomial) : AdaptedPolynomial X.toFilteredLieGroup 1 :=
  ⟨fun β => p.coefficient ((oneIndex k).symm β), fun β => by
    rw [degree_one]
    exact p.mem_layer ((oneIndex k).symm β)⟩

private def single (p : AdaptedPolynomial X.toFilteredLieGroup 1) : X.AdaptedPolynomial :=
  ⟨fun i => p.coefficient (oneIndex k i), fun i => by
    have h := p.mem_layer (oneIndex k i)
    rwa [degree_one] at h⟩

private theorem single_eval (p : AdaptedPolynomial X.toFilteredLieGroup 1) (x : Fin 1 → ℝ) :
    FilteredNilmanifold.AdaptedPolynomial.eval X (single p) (x 0) = p.eval x := by
  change N.exp (∑ i : Fin (k + 1), x 0 ^ i.val • p.coefficient (oneIndex k i)) =
    N.exp (∑ β : MultiIndex 1 k, monomial β.val x • p.coefficient β)
  congr 1
  rw [← (oneIndex k).sum_comp (fun β => monomial β.val x • p.coefficient β)]
  simp only [monomial, Fin.prod_univ_one]
  rfl

private theorem multi_eval (p : X.AdaptedPolynomial) (x : Fin 1 → ℝ) :
    (multi p).eval x = FilteredNilmanifold.AdaptedPolynomial.eval X p (x 0) := by
  rw [← single_eval]
  rfl

private theorem single_smooth (B : AdaptedIntegralBasis X d) {A : ℝ} {C n : ℕ}
    (p : AdaptedPolynomial X.toFilteredLieGroup 1) (hp : SmoothAtScale B A C n p) :
    B.smoothOn (FilteredNilmanifold.AdaptedPolynomial.eval X (single p)) ⟨0, n⟩ (Q A C) := by
  obtain ⟨hn, hcoef⟩ := hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨single p, rfl⟩, hn', fun i => (n : ℝ) ^ i.val • (single p).coefficient i, ?_, ?_⟩
  · intro i
    apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    intro j
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ i.val), mul_comm]
    have h := hcoef (oneIndex k i) j
    rw [degree_one] at h
    exact (le_div_iff₀ (pow_pos hn' _)).mp h
  · intro t
    change N.log (N.exp (∑ i : Fin (k + 1), t ^ i.val • (single p).coefficient i)) = _
    rw [(Bch.diffeomorphism N).1]
    simp only [sub_zero, div_pow, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn'.ne')]

private theorem single_rational (B : AdaptedIntegralBasis X d) {A : ℝ} {C : ℕ}
    (p : AdaptedPolynomial X.toFilteredLieGroup 1) (hp : RationalPolynomial B A C p) :
    B.denominatorAtMost (FilteredNilmanifold.AdaptedPolynomial.eval X (single p)) (Q A C) := by
  obtain ⟨q, hq, hq', h⟩ := hp
  refine ⟨⟨single p, rfl⟩, q, hq, hq', (single p).coefficient, fun i j => h (oneIndex k i) j, ?_⟩
  intro t
  exact (Bch.diffeomorphism N).1 _

private theorem factorization_at_origin
    (central : CentralFactorizationSpec.factorizationStatement.{u,v}) (k : ℕ) :
    ∃ D L : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d n : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d) (T : Submodule ℝ N.Algebra)
      (a : Module.Basis (Fin 1) ℝ T) (Z : T) (m : ℤ) (F : X.Quotient → ℂ)
      (p : X.AdaptedPolynomial) (M δ : ℝ),
      let A := 2 + (d : ℝ) + Real.log (M / δ)
      2 ≤ M → 0 < δ → δ < 1 / 10 →
      B.structureConstantsHeightAtMost M → B.LipschitzObservable F → B.lipschitzNorm F ≤ M →
      LineData B T a Z m F M → LongEnough A L n →
      δ ≤ ‖progressionMean F (FilteredNilmanifold.AdaptedPolynomial.eval X p) 0 1 n‖ →
      Factorization B T (FilteredNilmanifold.AdaptedPolynomial.eval X p) ⟨0, n⟩ (Q A D) (Q A D) := by
  obtain ⟨R, hgrids⟩ := Grids.subgroupGrids.{u,v} k k
  obtain ⟨E, hbudget⟩ := Grids.budget.2.2 R 1 1
  obtain ⟨R', hbox⟩ := Grids.fundamentalBox.{u,v} k k
  let C := max 1 E + 2
  obtain ⟨D, L, hfactor⟩ := central k 1 C
  refine ⟨D, L, ?_⟩
  intro N d n X B T a Z m F p M δ A hM hδ hδ' hB hlip hLipNorm hline hlen hmean
  have hrat : 1 ≤ M / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hlog := Real.log_nonneg hrat
  have hA : 2 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd : (d : ℝ) ≤ A ^ 1 := by simp [A]; linarith
  have hQ : M / δ ≤ Q A 1 := by
    apply Real.le_exp_of_log_le
    unfold power
    simp [A]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hMQ : M ≤ Q A 1 := (le_div_self (by linarith : 0 ≤ M) hδ (by linarith)).trans hQ
  have h1C : 1 ≤ C := by dsimp [C]; omega
  have hEC : E ≤ C := (le_max_right 1 E).trans (Nat.le_add_right ..)
  have hMQC := hMQ.trans (q_mono hA h1C)
  let M₀ := ⌊M⌋₊
  have hM₀ : 1 ≤ M₀ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ M by simp; linarith)
  have hB₀ : ChartSpec.RationalBasis B.basis M₀ :=
    fun i j l => height_floor (hB i j l)
  have ha₀ (i : Fin 1) (j : Fin d) : RationalEntryHeightAtMost
      (B.basis.repr (a i : N.Algebra) j) M₀ := by
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    exact height_floor (hline.2.2.2 j)
  obtain ⟨Lfil, _⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have hclass := lowerCentral_trivial Lfil
  have hZscalar (z : T) : ∃ s : ℝ, s • Z = z := by
    let b := a.repr Z 0
    have hb : b ≠ 0 := by
      intro hz
      have hh : Z = 0 := by simpa [b, hz] using (basis_scalar a Z).symm
      exact hline.1.1.1 (congrArg Subtype.val hh)
    refine ⟨a.repr z 0 / b, ?_⟩
    rw [← basis_scalar a Z, smul_smul]
    change (a.repr z 0 / b * b) • a 0 = z
    rw [div_mul_cancel₀ _ hb, basis_scalar]
  have hcentralT (z : T) (Y : N.Algebra) : ⁅(z : N.Algebra), Y⁆ = 0 := by
    obtain ⟨s, hs⟩ := hZscalar z
    rw [← hs]
    change ⁅s • (Z : N.Algebra), Y⁆ = 0
    rw [smul_lie, hline.1.1.2.1, smul_zero]
  let S : LieSubalgebra ℝ N.Algebra :=
    { toSubmodule := T
      lie_mem' := fun {x y} hx _ => by
        change ⁅x, y⁆ ∈ T
        rw [hcentralT ⟨x, hx⟩ y]
        exact T.zero_mem }
  obtain ⟨H, hH, hratH, _, ⟨b, c, hb, hc, hb', hc', hi, ho⟩, _⟩ :=
    hgrids N d M₀ X B S 1 a hclass hM₀ hB₀ ha₀
  have hT : IsRationalCentralSpace X T := by
    refine ⟨hcentralT, H, hratH, ?_⟩
    rw [hH]
    exact ((Bch.diffeomorphism N).1.injective.preimage_image _).symm
  have hbudget' : (GridsSpec.budget d M₀ R : ℝ) ≤ Q A E :=
    hbudget A d M₀ hA hM₀ hd ((Nat.floor_le (by linarith : 0 ≤ M)).trans hMQ)
  have hbQ : (b : ℝ) ≤ Q A E := (show (b : ℝ) ≤ GridsSpec.budget d M₀ R by exact_mod_cast hb').trans hbudget'
  have hcQ : (c : ℝ) ≤ Q A E := (show (c : ℝ) ≤ GridsSpec.budget d M₀ R by exact_mod_cast hc').trans hbudget'
  have hprod : (b : ℝ) * c * M ≤ Q A C := calc
    _ ≤ Q A E * Q A E * Q A 1 :=
      mul_le_mul (mul_le_mul hbQ hcQ (Nat.cast_nonneg _) (Real.exp_pos _).le) hMQ
        (by linarith) (by unfold Q; positivity)
    _ ≤ Q A C := by rw [← pow_two, mul_comm]; exact product_bound hA E
  obtain ⟨ξ, hξ, hξb, hker⟩ := line_inputs B a Z m F hline hb hc hprod
    (hbQ.trans (q_mono hA hEC)) (by
      have hh := hi (fun _ => (b : ℝ)) ⟨fun _ => 1, by ext; simp⟩
      have heq : a.equivFun.symm (fun _ => (b : ℝ)) = (b : ℝ) • a 0 := by
        apply a.equivFun.injective
        ext i
        have hi : i = 0 := Subsingleton.elim ..
        subst i
        simp [Module.Basis.equivFun_apply]
      simpa [heq] using hh) (by
      intro z hz
      exact ho (a.equivFun z) (by simpa only [LinearEquiv.symm_apply_apply] using hz) 0)
  have hbounds : CentralBasisBounds B a A C :=
    ⟨hd.trans (pow_le_pow_right₀ (by linarith) h1C),
      fun i j l => height_mono (hB i j l) hMQC,
      fun i j => height_mono (by
        have hi : i = 0 := Subsingleton.elim ..
        subst i
        exact hline.2.2.2 j) hMQC⟩
  have hobs := observable_bounds B F (hbox N d M₀ X B hclass hM₀ hB₀).2.2 hlip hLipNorm
  have hcontrolled : InvPairSpec.ControlledObservable B A C F :=
    ⟨fun x => (hobs.1 x).trans hMQC, fun x y => (hobs.2 x y).trans
      (mul_le_mul_of_nonneg_right hMQC (quotientDistance_nonneg B x y))⟩
  have hlarge : LargeMean A C (InvPairSpec.mean (InvPairSpec.cube 0 n)
      (fun x => F (QuotientGroup.mk ((multi p).eval (InvPairSpec.realPoint x))))) := by
    have hprec : precision A C ≤ δ := by
      unfold precision
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have h := (div_le_iff₀ hδ).mp (hQ.trans (q_mono hA h1C))
      change 1 ≤ δ * Q A C
      linarith
    refine hprec.trans ?_
    simpa only [progressionMean, Nat.cast_one, Int.cast_zero, one_mul, add_zero,
      multi_eval, InvPairSpec.realPoint] using hmean
  obtain ⟨J, ε, w, γ, hJ, he, hg, hfac, hw, hmiss, hstart⟩ :=
    hfactor A n N d 1 X B T a ξ F (multi p) hA hlen hT hbounds hξb hξ hcontrolled hlarge
  let ev (p : AdaptedPolynomial X.toFilteredLieGroup 1) :=
    FilteredNilmanifold.AdaptedPolynomial.eval X (single p)
  refine ⟨J, ev ε, ev w, ev γ, hJ, single_smooth B ε he, ⟨single w, rfl⟩,
    single_rational B γ hg, ?_, ?_, ?_, ?_⟩
  · intro t
    have h := hfac (fun _ => t)
    rw [multi_eval] at h
    change _ = ev ε t * ev w t * ev γ t
    unfold ev
    rwa [single_eval ε (fun _ => t), single_eval w (fun _ => t), single_eval γ (fun _ => t)]
  · intro t
    unfold ev
    rw [single_eval w (fun _ => t)]
    exact hw _
  · intro z hz
    have := hker z (hmiss z hz)
    rw [this]
    exact (ExpDerivative.exponential N).1.1
  · intro hp
    change ev ε 0 = 1 ∧ ev w 0 = 1 ∧ ev γ 0 = 1
    unfold ev
    change FilteredNilmanifold.AdaptedPolynomial.eval X (single ε) ((0 : Fin 1 → ℝ) 0) = 1 ∧
      FilteredNilmanifold.AdaptedPolynomial.eval X (single w) ((0 : Fin 1 → ℝ) 0) = 1 ∧
      FilteredNilmanifold.AdaptedPolynomial.eval X (single γ) ((0 : Fin 1 → ℝ) 0) = 1
    simp only [single_eval]
    exact hstart (by rw [multi_eval]; exact hp)

private theorem reverse_smooth (B : AdaptedIntegralBasis X d) {g : ℝ → N.G}
    {Q₀ : ℝ} {n q : ℕ} {r : ℤ} (hq : 0 < q) (h : B.smoothOn g ⟨0, n⟩ Q₀) :
    B.smoothOn (fun t => g ((t - (r : ℝ)) / q)) ⟨r, (q : ℝ) * n⟩ Q₀ := by
  obtain ⟨ha, hn, c, hc, hlog⟩ := h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨?_, mul_pos hq' hn, c, hc, ?_⟩
  · simpa only [sub_div, one_div, div_eq_inv_mul, neg_div, sub_eq_add_neg, mul_add] using
      Word.affine N k X.toFilteredLieGroup ((q : ℝ)⁻¹) (-(r : ℝ) / q) g ha
  · intro t
    rw [hlog]
    simp only [sub_zero, div_div]

private theorem parameter_ge_two {M δ : ℝ} (d : ℕ)
    (hM : 2 ≤ M) (hδ : 0 < δ) (hδ' : δ < 1 / 10) :
    2 ≤ 2 + (d : ℝ) + Real.log (M / δ) := by
  have hrat : 1 ≤ M / δ := (le_div_iff₀ hδ).mpr (by linarith)
  linarith [Real.log_nonneg hrat, Nat.cast_nonneg (α := ℝ) d]

theorem progression_conditional
    (central : CentralFactorizationSpec.factorizationStatement.{u,v}) :
    progressionStatement.{u,v} := by
  intro k
  obtain ⟨D, L, horigin⟩ := factorization_at_origin central k
  refine ⟨max D L, ?_⟩
  intro N d n X B T a Z m F p M δ r q A hM hδ hδ' hq hB hLip hNorm hLine hlog hmean
  have hA : 2 ≤ A := parameter_ge_two d hM hδ hδ'
  have hn : 0 < n := by
    by_contra! hn
    have hz : n = 0 := Nat.eq_zero_of_le_zero hn
    rw [hz, Nat.cast_zero, Real.log_zero] at hlog
    exact (not_le_of_gt (pow_pos (by linarith) _)) hlog
  have hlen : LongEnough A L n :=
    ⟨hn, (pow_le_pow_right₀ (by linarith) (le_max_right D L)).trans hlog⟩
  let g := FilteredNilmanifold.AdaptedPolynomial.eval X p
  obtain ⟨f, hf⟩ := Word.affine N k X.toFilteredLieGroup (q : ℝ) (r : ℝ) g ⟨p, rfl⟩
  change FilteredNilmanifold.AdaptedPolynomial.eval X f = _ at hf
  have hmean' : δ ≤ ‖progressionMean F (FilteredNilmanifold.AdaptedPolynomial.eval X f) 0 1 n‖ := by
    rw [hf]
    simpa only [progressionMean, Nat.cast_one, Int.cast_zero, one_mul, add_zero] using hmean
  obtain ⟨J, ε, w, γ, hJ, he, hw, hg, hfac, hwJ, hmiss, hstart⟩ :=
    horigin N d n X B T a Z m F f M δ hM hδ hδ' hB hLip hNorm hLine hlen hmean'
  have hQ := q_mono hA (le_max_left D L)
  let rev (t : ℝ) : ℝ := (t - (r : ℝ)) / q
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hrev (t : ℝ) : (q : ℝ) * rev t + (r : ℝ) = t := by
    dsimp [rev]
    rw [mul_comm, div_mul_cancel₀ _ hq', sub_add_cancel]
  have hrev0 : rev (r : ℝ) = 0 := by simp [rev]
  refine ⟨J, ε ∘ rev, w ∘ rev, γ ∘ rev, ?_, ?_, ?_, ?_, ?_, fun t => hwJ _, hmiss, ?_⟩
  · obtain ⟨hj, V, e, b, hV, hb⟩ := hJ
    exact ⟨hj, V, e, b, hV, fun i l => height_mono (hb i l) hQ⟩
  · obtain ⟨heA, heN, c, hc, hce⟩ := reverse_smooth B hq he
    exact ⟨heA, heN, c, fun i => (hc i).trans hQ, hce⟩
  · change X.IsAdapted (fun t => w ((t - (r : ℝ)) / q))
    simpa only [sub_div, one_div, div_eq_inv_mul, neg_div, sub_eq_add_neg, mul_add] using
      Word.affine N k X.toFilteredLieGroup ((q : ℝ)⁻¹) (-(r : ℝ) / q) w hw
  · obtain ⟨ha, s, hs, hsQ, c, hrat, hce⟩ := Substitute.rational_reverse B γ _ q r hg hq
    exact ⟨ha, s, hs, hsQ.trans (mul_le_mul_of_nonneg_right hQ (by positivity)), c, hrat, hce⟩
  · intro t
    have h := hfac (rev t)
    rw [hf] at h
    change g ((q : ℝ) * rev t + (r : ℝ)) = _ at h
    rwa [hrev] at h
  · intro ht
    have hf0 : FilteredNilmanifold.AdaptedPolynomial.eval X f 0 = 1 := by
      rw [hf]
      change g ((q : ℝ) * 0 + (r : ℝ)) = 1
      simpa only [mul_zero, zero_add] using ht
    simpa only [Function.comp_apply, hrev0] using hstart hf0

theorem factorization_conditional
    (central : CentralFactorizationSpec.factorizationStatement.{u,v}) : statement.{u,v} := by
  intro k
  obtain ⟨C, h⟩ := progression_conditional central k
  refine ⟨C, ?_⟩
  intro N d n X B T a Z m F p M δ A hM hδ hδ' hB hLip hNorm hLine hlog _ hmean
  simpa only [Int.cast_zero, Nat.cast_one, one_mul, one_pow, mul_one] using
    h N d n X B T a Z m F p M δ 0 1 hM hδ hδ' Nat.one_pos hB hLip hNorm hLine hlog hmean


/-- Evaluation at the unique coordinate identifies the cube mean with the
ordinary average over the integers from 1 to n. -/
theorem progressionMean_eq_sum (F : X.Quotient → ℂ) (g : ℝ → N.G) (r : ℤ) (q n : ℕ) :
    progressionMean F g r q n =
      (∑ j ∈ Finset.Icc (1 : ℤ) n,
        F (QuotientGroup.mk (g ((q : ℝ) * (j : ℝ) + (r : ℝ))))) / (n : ℂ) := by
  let e : ℤ ↪ InvPairSpec.Point 1 :=
    ⟨fun j _ => j, fun _ _ h => congrFun h 0⟩
  have hcube : InvPairSpec.cube (0 : InvPairSpec.Point 1) n = (Finset.Icc (1 : ℤ) n).map e := by
    ext x
    simp only [InvPairSpec.cube, InvPairSpec.box, Fintype.mem_piFinset, Pi.zero_apply, zero_add,
      Finset.mem_map]
    constructor
    · intro hx
      exact ⟨x 0, hx 0, funext fun i => by
        have hi : i = 0 := Subsingleton.elim ..
        subst i
        rfl⟩
    · rintro ⟨j, hj, rfl⟩ i
      exact hj
  simp only [progressionMean, InvPairSpec.mean, hcube, Finset.sum_map, Finset.card_map,
    Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast, e]
  rfl

/-- Constant complex scalars preserve the vertical law and multiply the
progression mean. For a one-bounded observable use the scalar M⁻¹. -/
theorem scale_observable (F : X.Quotient → ℂ) {T : Submodule ℝ N.Algebra} {ξ : T →ₗ[ℝ] ℝ}
    (hF : HasVerticalFrequency X ξ F) (c : ℂ) (g : ℝ → N.G) (r : ℤ) (q n : ℕ) :
    HasVerticalFrequency X ξ (fun x => c * F x) ∧
      progressionMean (fun x => c * F x) g r q n = c * progressionMean F g r q n := by
  refine ⟨⟨hF.1, hF.2.1, fun z x => ?_⟩, ?_⟩
  · change c * F (N.exp (z : N.Algebra) • x) = _
    rw [hF.2.2, mul_left_comm]
  · simp only [progressionMean, InvPairSpec.mean, ← mul_div_assoc, Finset.mul_sum]

open Filter

private theorem power_add_le (a b C : ℕ) {A t : ℝ} (ht : 2 ≤ t)
    (hA : 0 ≤ A) (hAt : A ≤ t ^ a) :
    A ^ C + t ^ b ≤ t ^ (max (a * C) b + 1) := by
  let K := max (a * C) b
  have h₁ : A ^ C ≤ t ^ K := by
    calc
      _ ≤ (t ^ a) ^ C := pow_le_pow_left₀ hA hAt _
      _ = t ^ (a * C) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (le_max_left ..)
  have h₂ : t ^ b ≤ t ^ K := pow_le_pow_right₀ (by linarith) (le_max_right ..)
  have hK : 0 ≤ t ^ K := by positivity
  rw [pow_succ]
  calc
    _ ≤ 2 * t ^ K := by linarith
    _ ≤ t ^ K * t := by simpa [mul_comm] using mul_le_mul_of_nonneg_right ht hK

/-- Length check for the local extension. The loss t^b is on the logarithmic
scale and may absorb the constant implicit in the retained progression length. -/
theorem local_length_bound (a b C : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ A h : ℝ, ∀ n : ℕ,
      0 ≤ A → A ≤ t ^ a → 0 < Real.log h → (Real.log t) ^ 2 / 2 ≤ Real.log (Real.log h) →
      Real.log h - t ^ b ≤ Real.log (n : ℝ) → A ^ C ≤ Real.log (n : ℝ) := by
  let K := max (a * C) b + 1
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.exp (2 * K))] with t ht hK
  intro A h n hA hAt hh hscale hlen
  have htpos : 0 < t := by linarith
  have hlog : 2 * (K : ℝ) ≤ Real.log t := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hK
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hpow : t ^ K ≤ Real.log h := by
    apply (Real.log_le_log_iff (pow_pos htpos _) hh).mp
    rw [Real.log_pow]
    refine le_trans ?_ hscale
    nlinarith [mul_le_mul_of_nonneg_right hlog hlog0]
  have hsum := (power_add_le a b C ht hA hAt).trans hpow
  linarith

/-- Length check for the divided windows, with t = log log L. The lower
bound on log n from h/(T·b) implies the displayed hypothesis. -/
theorem divided_length_bound (a b C : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ A : ℝ, ∀ n : ℕ,
      0 ≤ A → A ≤ t ^ a → Real.exp t - t ^ b ≤ Real.log (n : ℝ) →
      A ^ C ≤ Real.log (n : ℝ) := by
  let K := max (a * C) b + 1
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (Real.isLittleO_pow_exp_atTop (n := K)).bound zero_lt_one] with t ht hK
  intro A n hA hAt hlen
  have hpow : t ^ K ≤ Real.exp t := by
    have ht0 : 0 ≤ t := by linarith
    simpa [Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_pos (Real.exp_pos t)] using hK
  have hsum := (power_add_le a b C ht hA hAt).trans hpow
  linarith

end
end LocalUniformity.ResultV

universe v8_closure_a8095976ce6f9adb_u0 v8_closure_a8095976ce6f9adb_u1
theorem _root_.«LocalUniformity».«ResultV».«factorization» : _root_.«LocalUniformity».«ResultVSpec».«statement».{v8_closure_a8095976ce6f9adb_u0, v8_closure_a8095976ce6f9adb_u1} :=
  @_root_.«LocalUniformity».«ResultV».«factorization_conditional».{v8_closure_a8095976ce6f9adb_u0, v8_closure_a8095976ce6f9adb_u1} (@_root_.«LocalUniformity».«CentralFactorization».«factorization».{v8_closure_a8095976ce6f9adb_u0, v8_closure_a8095976ce6f9adb_u1})
theorem _root_.«LocalUniformity».«ResultV».«progression» : _root_.«LocalUniformity».«ResultVSpec».«progressionStatement».{v8_closure_a8095976ce6f9adb_u0, v8_closure_a8095976ce6f9adb_u1} :=
  @_root_.«LocalUniformity».«ResultV».«progression_conditional».{v8_closure_a8095976ce6f9adb_u0, v8_closure_a8095976ce6f9adb_u1} (@_root_.«LocalUniformity».«CentralFactorization».«factorization».{v8_closure_a8095976ce6f9adb_u0, v8_closure_a8095976ce6f9adb_u1})
