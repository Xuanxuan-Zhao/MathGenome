import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Obstr
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpTests
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridD
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.NormalSublattice
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ShiftedTest
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace LocalUniformity.Obstr

open ObstrSpec SpecdefSpec GridDSpec NewtonGridSpec Polynomial Module
open scoped BigOperators NNReal

universe u v

noncomputable section

open private scalarPolynomial scalarPolynomial_eval scalarPolynomial_degree scalarPolynomial_coeff
  scalar_coefficient_denominator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.NewtonGrids

private theorem evalEqCoefficients (p : ℝ[X]) {j : ℕ} (h : p.natDegree ≤ j) (t : ℝ) :
    p.eval t = evalCoefficients j p.coeff t := by
  rw [eval_eq_sum_range, evalCoefficients]
  simp_rw [smul_eq_mul, mul_comm (t ^ _)]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro i hi hn
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]

private theorem polynomialEqOfEval {p q : ℝ[X]} (h : ∀ t, p.eval t = q.eval t) : p = q :=
  eq_of_infinite_eval_eq p q (Set.infinite_univ.mono fun t _ => h t)

theorem scalarDegrees : scalarDegreesStatement := by
  intro k j x h R S E P hj hR hh hS hE hP hB hg hsum
  obtain ⟨s, hs⟩ := hS
  obtain ⟨e, he⟩ := hE
  obtain ⟨p, hp⟩ := hP
  obtain ⟨en, hen, hb⟩ := hB
  let s₀ := scalarPolynomial j s
  let e₀ := scalarPolynomial k e
  let p₀ := scalarPolynomial k p
  let a := C x + C h * X
  have he₀ : e₀.eval = E := funext fun t => (scalarPolynomial_eval ..).trans (he t).symm
  have hp₀ : p₀.eval = P := funext fun t => (scalarPolynomial_eval ..).trans (hp t).symm
  have hsp : e₀ = s₀ - p₀ := by
    apply polynomialEqOfEval
    intro t
    rw [eval_sub, congrFun he₀ t, congrFun hp₀ t]
    simp only [s₀, scalarPolynomial_eval, ← hs]
    linarith [hsum t]
  have ha : e₀.comp a = scalarPolynomial k en := by
    apply polynomialEqOfEval
    intro t
    simpa [a, scalarPolynomial_eval, congrFun he₀] using hen t
  have hsdeg : s₀.natDegree ≤ j := scalarPolynomial_degree .. 
  suffices hpd : p₀.natDegree ≤ j by
    have hed : e₀.natDegree ≤ j := by rw [hsp]; simpa using natDegree_sub_le_of_le hsdeg hpd
    exact ⟨⟨e₀.coeff, fun t => he₀ ▸ evalEqCoefficients e₀ hed t⟩,
      ⟨p₀.coeff, fun t => hp₀ ▸ evalEqCoefficients p₀ hpd t⟩⟩
  by_contra! hpd
  let d := p₀.natDegree
  have hd : d ≤ k := scalarPolynomial_degree ..
  have hdpos : 0 < d := Nat.zero_le j |>.trans_lt hpd
  have hstage : ((d : ℝ) + 3) * R ≤ h := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hh
    exact (show (d : ℝ) + 3 ≤ (k : ℝ) + 3 by exact add_le_add (by exact_mod_cast hd) le_rfl).trans
      (le_max_right ..)
  have hhr : (d : ℝ) * R < h := by linarith
  have hrd : (d : ℝ) ≤ h := by
    refine le_of_lt (lt_of_le_of_lt ?_ hhr)
    exact le_mul_of_one_le_right (by positivity) hR
  have hhpos : 0 < h := lt_of_lt_of_le (by exact_mod_cast hdpos) hrd
  have hpn : p₀.coeff d ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro hzero
    simp [d, hzero] at hdpos
  have hes : e₀.coeff d = -p₀.coeff d := by
    rw [hsp, coeff_sub, coeff_eq_zero_of_natDegree_lt (hsdeg.trans_lt hpd), zero_sub]
  have hed : e₀.natDegree = d := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hes]; exact neg_ne_zero.mpr hpn))
    rw [hsp]
    exact (natDegree_sub_le ..).trans (max_le (hsdeg.trans hpd.le) le_rfl)
  have had : a.natDegree = 1 := by
    rw [show a = C h * X + C x by simp [a, add_comm], natDegree_add_C,
      natDegree_C_mul_X _ hhpos.ne']
  have hac : a.leadingCoeff = h := by simp [leadingCoeff, had, a]
  have htop : en d = -p₀.coeff d * h ^ d := by
    have h := coeff_comp_degree_mul_degree (p := e₀) (q := a) (by rw [had]; decide)
    rw [had, mul_one, hed, ha, scalarPolynomial_coeff, ite_eq_left hd, hac,
      leadingCoeff, hed, hes] at h
    exact h
  have hi : (d.factorial : ℝ) * p₀.coeff d ∈ integerLattice := by
    have hg₀ : GridValued integerLattice (1 : ℕ) (evalCoefficients d p₀.coeff) := by
      intro z
      rw [← evalEqCoefficients p₀ (le_refl d), congrFun hp₀]
      simpa using hg z
    simpa using scalar_coefficient_denominator d 1 p₀.coeff (by decide) hg₀ d le_rfl
  obtain ⟨z, hz⟩ := hi
  change (z : ℝ) = (d.factorial : ℝ) * p₀.coeff d at hz
  have hz0 : z ≠ 0 := by
    intro hez
    have hf : (d.factorial : ℝ) ≠ 0 := by positivity
    exact (mul_ne_zero hf hpn) (by simpa [hez] using hz.symm)
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  have hlow : (1 : ℝ) ≤ (d.factorial : ℝ) * |p₀.coeff d| := by
    simpa [hz, abs_mul, abs_of_nonneg (show 0 ≤ (d.factorial : ℝ) by positivity)] using hz1
  have hhigh := hb d hd
  rw [htop, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hhpos.le _)] at hhigh
  have hf : (d.factorial : ℝ) * R < h ^ d := by
    calc
      _ ≤ (d : ℝ) ^ d * R := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast d.factorial_le_pow) (by linarith)
      _ = (d : ℝ) * R * (d : ℝ) ^ (d - 1) := by
        calc
          _ = (d : ℝ) ^ ((d - 1) + 1) * R := by rw [Nat.sub_add_cancel hdpos]
          _ = _ := by rw [pow_succ]; ring
      _ < h * (d : ℝ) ^ (d - 1) := by gcongr
      _ ≤ h * h ^ (d - 1) := by gcongr
      _ = h ^ d := by rw [← pow_succ', Nat.sub_add_cancel hdpos]
  have hpos : 0 < |p₀.coeff d| := abs_pos.mpr hpn
  apply (not_lt_of_ge _ hf)
  calc
    h ^ d ≤ ((d.factorial : ℝ) * |p₀.coeff d|) * h ^ d := by
      simpa using mul_le_mul_of_nonneg_right hlow (pow_nonneg hhpos.le d)
    _ = (d.factorial : ℝ) * (|p₀.coeff d| * h ^ d) := by ring
    _ ≤ (d.factorial : ℝ) * R := mul_le_mul_of_nonneg_left hhigh (by positivity)

private theorem expScalarAdapted {N : NilpotentLieGroup.{u,v}} {k j : ℕ}
    (M : FilteredNilmanifold N k) (hj : j ≤ k) (Z : N.Algebra)
    (hZ : Z ∈ M.lieLayer j) {P : ℝ → ℝ} (hP : HasDegreeAtMost j P) :
    M.IsAdapted (fun t => N.exp (P t • Z)) := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k M.toFilteredLieGroup
  have hmem : ∀ i ≤ j, Z ∈ L.layer i := by
    intro i hi
    rw [← SetLike.mem_coe, (hL i).1]
    exact M.decreasing hi hZ
  let a : Fin (k + 1) → N.Algebra := fun i => if i.val ≤ j then c i • Z else 0
  refine ⟨⟨a, fun i => ?_⟩, funext fun t => congrArg N.exp ?_⟩
  · rw [← (hL i).1]
    by_cases hi : i.val ≤ j
    · simpa [a, hi] using (L.layer i).smul_mem (c i) (hmem i hi)
    · simp [a, hi]
  change (∑ i : Fin (k + 1), t ^ i.val • a i) = P t • Z
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => t ^ i • (if i ≤ j then c i • Z else 0))]
  rw [hc, evalCoefficients, Finset.sum_smul]
  symm
  calc
    _ = ∑ i ∈ Finset.range (j + 1), t ^ i • (if i ≤ j then c i • Z else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), smul_smul, smul_eq_mul]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj))
      intro i _ hi
      simp [show ¬ i ≤ j by simpa using hi]

theorem factor : factorStatement.{u,v} := by
  intro N k j M χ g Z E P hχ hg hZ hχZ hE hP hsum
  have hlog (Y : N.Algebra) : N.log (N.exp Y) = Y := (Bch.diffeomorphism N).1 Y
  have hz : N.exp 0 = 1 := by
    simpa [NilpotentLieGroup.realPower] using Bch.integerPower N (1 : N.G) 0
  have hj : j ≤ k := by
    by_contra! h
    change N.exp Z ∈ M.layer j at hZ
    rw [M.trivial _ h, Subgroup.mem_bot, ← hz] at hZ
    have hz0 := (Bch.diffeomorphism N).1.injective hZ
    rw [hz0, map_zero] at hχZ
    norm_num at hχZ
  let a := fun t => N.exp (E t • Z)
  let c := fun t => N.exp (P t • Z)
  have hA : M.IsAdapted a := expScalarAdapted M hj Z hZ hE
  have hC : M.IsAdapted c := expScalarAdapted M hj Z hZ hP
  let g₀ := a⁻¹ * g * c⁻¹
  obtain ⟨_, hmul, hinv⟩ := Word.adaptedGroup N k M.toFilteredLieGroup
  have hadd := GridD.horizontalAdditive χ hχ
  have hvalexp (s : ℝ) : characterValue χ (N.exp (s • Z)) = s := by
    simp [characterValue, hlog, hχZ]
  have hinvχ (x : N.G) : characterValue χ x⁻¹ = -characterValue χ x := by
    have h := hadd x x⁻¹
    rw [mul_inv_cancel, ← hz, characterValue, hlog, map_zero] at h
    linarith
  refine ⟨g₀, hA, hC, hmul _ _ (hmul _ _ (hinv _ hA) hg) (hinv _ hC), ?_, ?_⟩
  · intro t
    change characterValue χ ((a t)⁻¹ * g t * (c t)⁻¹) = 0
    rw [hadd, hadd, hinvχ, hinvχ, hsum, hvalexp, hvalexp]
    ring
  · intro t
    change g t = a t * ((a t)⁻¹ * g t * (c t)⁻¹) * c t
    group

private def horizontalHom {N : NilpotentLieGroup.{u,v}}
    (χ : N.Algebra →ₗ[ℝ] ℝ) (hχ : IsHorizontal χ) : N.G →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (characterValue χ x)
  map_one' := by
    have h := GridD.horizontalAdditive χ hχ (1 : N.G) 1
    simp only [mul_one] at h
    change characterValue χ 1 = 0
    linarith
  map_mul' x y := GridD.horizontalAdditive χ hχ x y

private theorem characteristicScalarDegree {N : NilpotentLieGroup.{u,v}}
    {D k r : ℕ} (M : FilteredNilmanifold N (r * filtrationStretch D k r))
    (hM : ∀ i, M.layer i = characteristicLayer N D k r i)
    (he : 0 < filtrationStretch D k r) (hr : 0 < r)
    (χ : N.Algebra →ₗ[ℝ] ℝ) (hχ : IsHorizontal χ) {g : ℝ → N.G}
    (hg : M.IsAdapted g) :
    HasDegreeAtMost (filtrationStretch D k r) (fun t => characterValue χ (g t)) := by
  let K := r * filtrationStretch D k r
  let e := filtrationStretch D k r
  let f := horizontalHom χ hχ
  have hvanish (i : ℕ) (hi : e < i) : M.layer i ≤ f.ker := by
    have hquot : 1 < i ⌈/⌉ e := by
      rw [← not_le, ceilDiv_le_iff_le_mul he, mul_one]
      omega
    have hle : (⊤ : Subgroup N.G).lowerCentralSeries 1 ≤ f.ker := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
      apply Subgroup.commutator_le.mpr
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    rw [hM, characteristicLayer]
    exact ((⊤ : Subgroup N.G).lowerCentralSeries_antitone (show 1 ≤ i ⌈/⌉ e - 1 by omega)).trans hle
  obtain ⟨c, rfl⟩ := hg
  let a := fun i : ℕ => if h : i < K + 1 then χ (c.coefficient ⟨i, h⟩) else 0
  have hzero (i : ℕ) (hi : e < i) : a i = 0 := by
    by_cases hik : i < K + 1
    · dsimp only [a]
      rw [dite_eq_left hik]
      have h := hvanish i hi (c.mem_layer ⟨i, hik⟩)
      change χ (N.log (N.exp (c.coefficient ⟨i, hik⟩))) = 0 at h
      rwa [(Bch.diffeomorphism N).1] at h
    · exact dite_eq_right hik
  refine ⟨a, fun t => ?_⟩
  change χ (N.log (N.exp (∑ i : Fin (K + 1), t ^ i.val • c.coefficient i))) = _
  rw [(Bch.diffeomorphism N).1, map_sum]
  simp_rw [map_smul]
  have hh (i : Fin (K + 1)) : χ (c.coefficient i) = a i := by
    dsimp only [a]
    rw [dite_eq_left i.isLt]
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range (fun i => t ^ i • a i)]
  symm
  apply Finset.sum_subset
  · exact Finset.range_mono (Nat.succ_le_succ (Nat.le_mul_of_pos_left _ hr))
  · intro i _ hi
    simp [hzero i (by simpa using hi)]

private def horizontalKernel {N : NilpotentLieGroup.{u,v}}
    (χ : N.Algebra →ₗ[ℝ] ℝ) (hχ : IsHorizontal χ) : LieSubalgebra ℝ N.Algebra where
  toSubmodule := LinearMap.ker χ
  lie_mem' {_ _} _ _ := LinearMap.mem_ker.mpr (hχ _ _)

open private integer_single_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private height_divInt_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps

private theorem rationalKernelBasis {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X (r + 1))
    (χ : N.Algebra →ₗ[ℝ] ℝ) (hχ : IsHorizontal χ) (hnz : χ ≠ 0)
    (hχΓ : IntegralOn χ X.lattice) (M : ℕ) (hM : 1 ≤ M)
    (hheight : CharacterHeightAtMost B.basis χ M) :
    ∃ (p : Fin (r + 1)) (Z : N.Algebra) (b : ℕ),
      Z = (χ (B.basis p))⁻¹ • B.basis p ∧
      |(χ (B.basis p))⁻¹| ≤ 1 ∧ 0 < b ∧ b ≤ M ∧ χ Z = 1 ∧
      B.basis.equivFun Z ∈ GridsSpec.DenominatorGrid (r + 1) b ∧
      ‖B.basis.equivFun Z‖ ≤ 1 ∧
      ∃ a : Module.Basis (Fin r) ℝ (horizontalKernel χ hχ),
        ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M := by
  classical
  have hint (i : Fin (r + 1)) : ∃ z : ℤ, (z : ℝ) = χ (B.basis i) := by
    have hm := hχΓ _ (integer_single_exp B Bch.integerPower i 1)
    have hm' : characterValue χ (N.exp (B.basis i)) ∈ integerLattice := by simpa using hm
    change χ (N.log (N.exp (B.basis i))) ∈ integerLattice at hm'
    rw [(Bch.diffeomorphism N).1] at hm'
    exact hm'
  choose z hz using hint
  have hzheight (i : Fin (r + 1)) : (z i).natAbs ≤ M := by
    obtain ⟨q, hq, hh⟩ := hheight i
    have hq' : q = (z i : ℚ) := by exact_mod_cast hq.trans (hz i).symm
    rw [hq'] at hh
    have := (show ((z i).natAbs : ℝ) ≤ (rationalHeight (z i : ℚ) : ℝ) by
      simp [rationalHeight])
    exact_mod_cast this.trans hh
  have hp : ∃ i, χ (B.basis i) ≠ 0 := by
    by_contra! h
    apply hnz
    exact B.basis.ext (by simpa using h)
  obtain ⟨p, hp⟩ := hp
  have hzp : z p ≠ 0 := by
    intro he
    exact hp (by rw [← hz, he, Int.cast_zero])
  let Z := (χ (B.basis p))⁻¹ • B.basis p
  have hZ : χ Z = 1 := by simp [Z, hp]
  have hcoord (j : Fin (r + 1)) :
      B.basis.equivFun Z j = if j = p then (χ (B.basis p))⁻¹ else 0 := by
    simp [Z, Basis.equivFun_apply, Finsupp.single_apply, eq_comm,
      mul_ite]
  have hzabs : |(χ (B.basis p))⁻¹| ≤ 1 := by
    rw [← hz, abs_inv]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Int.one_le_abs hzp
  refine ⟨p, Z, (z p).natAbs, rfl, hzabs, Int.natAbs_pos.mpr hzp, hzheight p, hZ, ?_, ?_, ?_⟩
  · intro j
    change ∃ i : ℤ, ((z p).natAbs : ℝ) * B.basis.equivFun Z j = (i : ℝ)
    rw [hcoord]
    split_ifs with hj
    · rw [← hz]
      by_cases hpos : 0 ≤ z p
      · refine ⟨1, ?_⟩
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hpos)]
        exact_mod_cast mul_inv_cancel₀ (show (z p : ℝ) ≠ 0 by exact_mod_cast hzp)
      · refine ⟨-1, ?_⟩
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast lt_of_not_ge hpos), neg_mul,
          mul_inv_cancel₀ (by exact_mod_cast hzp)]
        norm_num
    · exact ⟨0, by simp⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    rw [hcoord]
    split_ifs with hj
    · exact hzabs
    · simp
  let S := horizontalKernel χ hχ
  let v (i : Fin r) : S := ⟨B.basis (p.succAbove i) -
    χ (B.basis (p.succAbove i)) • Z, by change χ (_ - _ • Z) = 0; simp [hZ]⟩
  have hv (i l : Fin r) :
      B.basis.repr (v i : N.Algebra) (p.succAbove l) = if i = l then 1 else 0 := by
    have h := hcoord (p.succAbove l)
    rw [ite_eq_right (Fin.succAbove_ne p l)] at h
    change B.basis.repr Z (p.succAbove l) = 0 at h
    simp [v, h, Finsupp.single_apply]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have h := congrArg (fun x : S => B.basis.repr (x : N.Algebra) (p.succAbove i)) hf
    simpa [map_sum, hv, Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finset.sum_ite_eq', eq_comm] using h
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    let f := fun i : Fin r => B.basis.repr (x : N.Algebra) (p.succAbove i)
    have hx : (∑ i, f i • v i) = x := by
      apply Subtype.ext
      change S.toSubmodule.subtype (∑ i, f i • v i) = (x : N.Algebra)
      rw [map_sum]
      simp_rw [map_smul]
      change (∑ i, f i • (B.basis (p.succAbove i) -
        χ (B.basis (p.succAbove i)) • Z)) = (x : N.Algebra)
      let T : N.Algebra →ₗ[ℝ] N.Algebra := LinearMap.id - χ.smulRight Z
      have heq : ∑ i, B.basis.repr (x : N.Algebra) i • B.basis i = (x : N.Algebra) :=
        B.basis.sum_repr _
      have h := congrArg T heq
      rw [map_sum, Fin.sum_univ_succAbove _ p] at h
      have hz' : T (B.basis p) = 0 := by
        simp [T, Z, smul_smul, hp]
      have hx' : T (x : N.Algebra) = x := by
        have hp' : χ (x : N.Algebra) = 0 := x.property
        simp [T, hp']
      simpa [map_smul, hz', hx', T, f] using h
    rw [← hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk hli hsp, fun i j => ?_⟩
  rw [Module.Basis.mk_apply]
  by_cases hj : j = p
  · subst j
    have hvp : B.basis.repr (v i : N.Algebra) p =
        - (z (p.succAbove i) : ℝ) * (z p : ℝ)⁻¹ := by
      have h := hcoord p
      rw [ite_eq_left rfl, ← hz] at h
      change B.basis.repr Z p = _ at h
      simp [v, h, Fin.ne_succAbove p i, ← hz, neg_mul]
    let a := Rat.divInt (-z (p.succAbove i)) (z p)
    have ha : (a : ℝ) = B.basis.repr (v i : N.Algebra) p := by
      rw [hvp]
      simp [a, Rat.cast_divInt, div_eq_mul_inv, neg_mul]
    have hh' : RationalOpsSpec.height a ≤ M :=
      (height_divInt_le (a := -z (p.succAbove i)) hzp).trans
        (max_le (by simpa using hzheight (p.succAbove i)) (hzheight p))
    exact ⟨a, ha, by exact_mod_cast hh'⟩
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [hv]
    split_ifs
    · exact ⟨1, by norm_num, by simpa [rationalHeight] using hM⟩
    · exact ⟨0, by norm_num, by simpa [rationalHeight] using hM⟩

private def ramp (t : ℝ) : ℝ := max 0 (min 1 t)

private def tent (m j : ℕ) (t : ℝ) : ℝ :=
  ramp ((m : ℝ) * t - j + 1) - ramp ((m : ℝ) * t - j)

private theorem tentBounds (m j : ℕ) (t : ℝ) :
    0 ≤ tent m j t ∧ tent m j t ≤ 1 := by
  have hm : Monotone ramp :=
    fun a b h => max_le_max le_rfl (min_le_min le_rfl h)
  refine ⟨sub_nonneg.mpr (hm (by linarith)), ?_⟩
  unfold tent ramp
  have ha : max 0 (min 1 ((m : ℝ) * t - j + 1)) ≤ 1 :=
    max_le (by norm_num) (min_le_left ..)
  have hb : 0 ≤ max 0 (min 1 ((m : ℝ) * t - j)) := le_max_left ..
  linarith

private theorem tentSum (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∑ j ∈ Finset.range (m + 1), tent m j t = 1 := by
  have htelescope (s : ℕ) :
      ∑ j ∈ Finset.range (s + 1), tent m j t =
        ramp ((m : ℝ) * t + 1) - ramp ((m : ℝ) * t - s) := by
    induction s with
    | zero => simp [tent]
    | succ s ih =>
        rw [Finset.sum_range_succ, ih, tent, Nat.cast_succ,
          show (m : ℝ) * t - (s + 1 : ℝ) + 1 = (m : ℝ) * t - s by ring]
        abel
  have h₀ : 0 ≤ (m : ℝ) * t := mul_nonneg (by positivity) ht.1
  have h₁ : (m : ℝ) * t ≤ m := mul_le_of_le_one_right (by positivity) ht.2
  rw [htelescope, ramp, ramp, min_eq_left (by linarith : 1 ≤ (m : ℝ) * t + 1),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
    min_eq_right (by linarith : (m : ℝ) * t - m ≤ 1),
    max_eq_left (sub_nonpos.mpr h₁), sub_zero]

private theorem tentSupport {m j : ℕ} {t : ℝ} (hm : 0 < m) (ht : tent m j t ≠ 0) :
    |t - (j : ℝ) / m| ≤ (m : ℝ)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : |(m : ℝ) * t - j| ≤ 1 := by
    by_contra! hn
    rw [lt_abs] at hn
    apply ht
    unfold tent ramp
    rcases hn with h | h
    · rw [min_eq_left (by linarith : 1 ≤ (m : ℝ) * t - j + 1),
        min_eq_left h.le, sub_self]
    · rw [min_eq_right (by linarith : (m : ℝ) * t - j + 1 ≤ 1),
        min_eq_right (by linarith : (m : ℝ) * t - j ≤ 1),
        max_eq_left (by linarith : (m : ℝ) * t - j + 1 ≤ 0),
        max_eq_left (by linarith : (m : ℝ) * t - j ≤ 0), sub_self]
  rw [← one_div]
  apply (le_div_iff₀ hm').mpr
  have he : |t - (j : ℝ) / m| * m = |(m : ℝ) * t - j| := by
    calc
      _ = |(t - (j : ℝ) / m) * m| := by rw [abs_mul, abs_of_pos hm']
      _ = _ := by congr 1; field_simp
  rwa [he]

private theorem tentLip (m j : ℕ) : LipschitzWith (2 * (m : ℝ≥0)) (tent m j) := by
  have h₁ : LipschitzWith (m : ℝ≥0) (fun t : ℝ => (m : ℝ) * t - j + 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_natCast]
    rw [show (m : ℝ) * x - j + 1 - ((m : ℝ) * y - j + 1) = (m : ℝ) * (x-y) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
  have h₂ : LipschitzWith (m : ℝ≥0) (fun t : ℝ => (m : ℝ) * t - j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_add_right] using h₁.dist_le_mul x y
  rw [two_mul]
  exact ((h₁.const_min 1).const_max 0).sub ((h₂.const_min 1).const_max 0)

private theorem smoothMaskTent {Q : ℝ} {b : ℝ → ℂ} (hb : IsSmoothMask Q b)
    (m j : ℕ) : IsSmoothMask (1 + Q + 2 * m) (fun t => b t * (tent m j t : ℂ)) := by
  obtain ⟨hb, K, hK, hQ⟩ := hb
  have hnorm (t : ℝ) : ‖(tent m j t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (tentBounds m j t).1]
    exact (tentBounds m j t).2
  have hsup (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ‖b t * (tent m j t : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖(tent m j t : ℂ)‖ := mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _)
      _ ≤ 1 := by simpa using hnorm t
  refine ⟨hsup, K + 2 * (m : ℝ≥0), ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (b x * (tent m j x : ℂ)) (b y * (tent m j y : ℂ)) ≤ _
    rw [dist_eq_norm, show b x * (tent m j x : ℂ) - b y * (tent m j y : ℂ) =
      (b x - b y) * (tent m j x : ℂ) +
        b y * ((tent m j x : ℂ) - (tent m j y : ℂ)) by ring]
    have h1 := hK.dist_le_mul x hx y hy
    have h2 := (tentLip m j).dist_le_mul x y
    rw [dist_eq_norm] at h1 h2
    have ht : ‖(tent m j x : ℂ) - (tent m j y : ℂ)‖ ≤ (2 * (m : ℝ≥0) : ℝ≥0) * dist x y := by
      simpa only [← Complex.ofReal_sub, Complex.norm_real] using h2
    calc
      _ ≤ ‖(b x - b y) * (tent m j x : ℂ)‖ +
          ‖b y * ((tent m j x : ℂ) - (tent m j y : ℂ))‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * dist x y + ((2 * (m : ℝ≥0) : ℝ≥0) : ℝ) * dist x y := by
        simp only [norm_mul]
        exact add_le_add
          ((mul_le_mul_of_nonneg_left (hnorm x) (norm_nonneg _)).trans (by simpa using h1))
          ((mul_le_mul_of_nonneg_right (hb y hy) (norm_nonneg _)).trans (by simpa using ht))
      _ = _ := by push_cast; ring
  · have hNonneg : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) 1, ‖b t‖ := by
      have H : BddAbove (Set.range (fun t : Set.Icc (0 : ℝ) 1 => ‖b t‖)) :=
        ⟨1, fun x ⟨t, ht⟩ => ht ▸ hb t t.property⟩
      have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      exact (norm_nonneg (b 0)).trans (le_ciSup H ⟨0, hz⟩)
    have h1 : (⨆ t : Set.Icc (0 : ℝ) 1, ‖b t * (tent m j t : ℂ)‖) ≤ 1 :=
      ciSup_le fun t => hsup t t.property
    push_cast
    linarith

private theorem normalizedPolynomialBounds (K : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (a : ℕ → ℝ) (ha : ∀ j ≤ K, |a j| ≤ R) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, |evalCoefficients K a s| ≤ ((K : ℝ) + 1) * R) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |evalCoefficients K a s - evalCoefficients K a t| ≤
        ((K : ℝ) + 1) * K * R * |s - t|) := by
  constructor
  · intro s hs
    have hS : |s| ≤ 1 := by simpa [abs_of_nonneg hs.1] using hs.2
    simp only [evalCoefficients, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (j : ℕ) (hj : j ∈ Finset.range (K + 1)) : |s ^ j * a j| ≤ R := by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) hS) (ha j (by simpa using hj))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa using Finset.sum_le_sum h
  · intro s hs t ht
    have hst : max |s| |t| ≤ 1 :=
      max_le (by simpa [abs_of_nonneg hs.1] using hs.2)
        (by simpa [abs_of_nonneg ht.1] using ht.2)
    simp only [evalCoefficients, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
        |(s ^ j - t ^ j) * a j| ≤ (K : ℝ) * R * |s - t| := by
      have hjK : j ≤ K := by simpa using hj
      rw [abs_mul]
      calc
        _ ≤ (|s - t| * j * max |s| |t| ^ (j - 1)) * R :=
          mul_le_mul (abs_pow_sub_pow_le s t j) (ha j hjK) (abs_nonneg _) (by positivity)
        _ ≤ (|s - t| * K * 1) * R := by gcongr; exact pow_le_one₀ (by positivity) hst
        _ = _ := by ring
    calc
      _ ≤ ∑ j ∈ Finset.range (K + 1), (K : ℝ) * R * |s - t| := Finset.sum_le_sum h
      _ = _ := by simp; ring

open private prod_ofFn_eq_at_index from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private chainDistance_le_stepCost quotientDistance_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem shiftedRayLipschitz {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X r)
    (p : Fin r) (c : ℝ) (hc : |c| ≤ 1) (F : X.Quotient → ℂ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y) (a : N.G) (s t : ℝ) :
    ‖F (QuotientGroup.mk (N.exp (s • (c • B.basis p)) * a)) -
      F (QuotientGroup.mk (N.exp (t • (c • B.basis p)) * a))‖ ≤ L * |s - t| := by
  classical
  let Z := c • B.basis p
  let f := fun x : ℝ => N.exp (x • Z)
  let w := fun i : Fin r => if i = p then (s - t) * c else 0
  have hzero : N.exp 0 = 1 := by simpa [NilpotentLieGroup.realPower] using Bch.integerPower N (1 : N.G) 0
  have hparam := (ExpDerivative.oneParameter N Z).2
  have htrans : f s * (f t)⁻¹ = f (s - t) := by
    apply mul_inv_eq_iff_eq_mul.mpr
    exact (congrArg f (by ring : s = s - t + t)).trans (hparam (s - t) t)
  have hw : orderedExponential (fun i => B.basis i) w = f (s - t) := by
    unfold orderedExponential
    rw [prod_ofFn_eq_at_index _ p]
    · simp [f, Z, w, smul_smul]
    · intro i hi
      simp [w, hi, hzero]
  have hchart : B.orderedChart (f (s - t)) = w := hw ▸ B.orderedChart.apply_symm_apply w
  calc
    _ ≤ L * B.quotientDistance (QuotientGroup.mk (f s * a)) (QuotientGroup.mk (f t * a)) :=
      hF _ _
    _ ≤ L * B.chainDistance (f s * a) (f t * a) :=
      mul_le_mul_of_nonneg_left (quotientDistance_le B _ _) hL
    _ ≤ L * |s - t| := by
      rw [ChainMetric.chainDistance_mul_right]
      apply mul_le_mul_of_nonneg_left _ hL
      refine (chainDistance_le_stepCost B _ _).trans ?_
      unfold AdaptedIntegralBasis.stepCost
      rw [htrans, hchart]
      refine (min_le_left _ _).trans ?_
      apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro i
      by_cases hi : i = p
      · simp [w, hi, Real.norm_eq_abs,
          mul_le_of_le_one_right (abs_nonneg (s - t)) hc]
      · simp [w, hi]

private theorem boundedLipschitzConstant {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X r)
    (F : X.Quotient → ℂ) (Q : ℝ) (hF : B.LipschitzObservable F)
    (hQ : B.lipschitzNorm F ≤ Q) (hunit : ∀ x, ‖F x‖ ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ Q + 1 ∧
      ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y := by
  let S := {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.quotientDistance x y}
  have hS : S.Nonempty := hF
  have hsup : 0 ≤ ⨆ x, ‖F x‖ := by
    have hB : BddAbove (Set.range fun x => ‖F x‖) := ⟨1, Set.forall_mem_range.mpr hunit⟩
    exact (norm_nonneg (F (QuotientGroup.mk 1))).trans (le_ciSup hB (QuotientGroup.mk 1))
  have hinf : sInf S < Q + 1 := by
    change (⨆ x, ‖F x‖) + sInf S ≤ Q at hQ
    linarith
  obtain ⟨L, hL, hL'⟩ := exists_lt_of_csInf_lt hS hinf
  exact ⟨L, hL.1, hL'.le, hL.2⟩

private theorem observableNormBound {N : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X r)
    (F : X.Quotient → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y)
    (hunit : ∀ x, ‖F x‖ ≤ 1) :
    B.lipschitzNorm F ≤ 1 + L := by
  unfold AdaptedIntegralBasis.lipschitzNorm
  exact add_le_add (ciSup_le hunit) (csInf_le ⟨0, fun _ h => h.1⟩ ⟨hL, hLip⟩)

private def correlation (I : ShortInterval) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
    (A : IntegerSequence) : ℂ :=
  I.average (fun n => zeroExtend ρ n * conjugate (A n)) (intervalWeight W)

private theorem correlationSub (I : ShortInterval) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
    (A B : IntegerSequence) :
    correlation I W ρ (A - B) = correlation I W ρ A - correlation I W ρ B := by
  simp only [correlation, ShortInterval.average, Pi.sub_apply, conjugate, star_sub,
    mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem correlationApprox (I : ShortInterval) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
    (A B : IntegerSequence) (ε : ℝ) (hI : 0 < I.length)
    (hρ : OneBounded ρ) (hW : ∀ n, 0 ≤ W n)
    (hmass : (I.average (fun _ => 1) (intervalWeight W)).re ≤ 2)
    (hε : 0 ≤ ε) (hAB : ∀ n ∈ I.integers, ‖A n - B n‖ ≤ ε) :
    ‖correlation I W ρ A - correlation I W ρ B‖ ≤ 2 * ε := by
  rw [← correlationSub, correlation, ShortInterval.average, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hI.le]
  have hw (n : ℤ) : 0 ≤ intervalWeight W n := by unfold intervalWeight; split <;> simp [hW]
  have hz (n : ℤ) : ‖zeroExtend ρ n‖ ≤ 1 := by
    unfold zeroExtend
    split
    · exact hρ _ (by omega)
    · simp
  have hmass' : (∑ n ∈ I.integers, intervalWeight W n) / I.length ≤ 2 := by
    simpa [ShortInterval.average, ← Complex.ofReal_sum, ← Complex.ofReal_div] using hmass
  calc
    _ ≤ (∑ n ∈ I.integers, ‖(intervalWeight W n : ℂ) *
        (zeroExtend ρ n * conjugate ((A - B) n))‖) / I.length :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hI.le
    _ ≤ (∑ n ∈ I.integers, intervalWeight W n * ε) / I.length := by
      apply div_le_div_of_nonneg_right _ hI.le
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n)]
      apply mul_le_mul_of_nonneg_left _ (hw n)
      simpa only [Pi.sub_apply, conjugate, norm_star, one_mul] using
        mul_le_mul (hz n) (hAB n hn) (norm_nonneg _) zero_le_one
    _ = (∑ n ∈ I.integers, intervalWeight W n) / I.length * ε := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass' hε

private theorem correlationSum {ι : Type} (J : Finset ι)
    (I : ShortInterval) (W : ℕ → ℝ) (ρ : ArithmeticSequence) (A : ι → IntegerSequence) :
    correlation I W ρ (∑ i ∈ J, A i) = ∑ i ∈ J, correlation I W ρ (A i) := by
  unfold correlation ShortInterval.average conjugate
  simp only [Finset.sum_apply, star_sum, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem selectBiasedSummand {ι : Type} (J : Finset ι)
    (I : ShortInterval) (W : ℕ → ℝ) (ρ : ArithmeticSequence) (A : IntegerSequence)
    (terms : ι → IntegerSequence) (Q V : ℝ)
    (hI : 0 < I.length) (hQ : 0 < Q) (hV : 0 < V) (hN : 2 * Q * J.card ≤ V)
    (hρ : OneBounded ρ) (hW : ∀ n, 0 ≤ W n) (hA : HasTerminalBias Q I W ρ A)
    (happrox : ∀ n ∈ I.integers, ‖A n - (∑ i ∈ J, terms i) n‖ ≤ (4 * Q)⁻¹) :
    ∃ i ∈ J, HasTerminalBias V I W ρ (terms i) := by
  classical
  obtain ⟨hmass, hbias⟩ := hA
  change Q⁻¹ ≤ ‖correlation I W ρ A‖ at hbias
  have hclose := correlationApprox I W ρ A (∑ i ∈ J, terms i) _ hI hρ hW hmass
    (by positivity) happrox
  rw [correlationSum] at hclose
  have hlower : (2 * Q)⁻¹ ≤ ‖∑ i ∈ J, correlation I W ρ (terms i)‖ := by
    have htri := norm_add_le
      (correlation I W ρ A - ∑ i ∈ J, correlation I W ρ (terms i))
      (∑ i ∈ J, correlation I W ρ (terms i))
    rw [sub_add_cancel] at htri
    have hfour : 2 * (4 * Q)⁻¹ = (2 * Q)⁻¹ := by field_simp; ring
    have htwo : Q⁻¹ = 2 * (2 * Q)⁻¹ := by field_simp
    rw [hfour] at hclose
    linarith
  have hJ : J.Nonempty := by
    by_contra! he
    rw [he, Finset.sum_empty, norm_zero] at hlower
    exact (not_le_of_gt (by positivity : 0 < (2 * Q)⁻¹)) hlower
  by_contra! hnone
  have hs : (∑ i ∈ J, ‖correlation I W ρ (terms i)‖) < (J.card : ℝ) * V⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty hJ fun i hi =>
      lt_of_not_ge fun h => hnone i hi ⟨hmass, h⟩
  have hbound : (J.card : ℝ) * V⁻¹ ≤ (2 * Q)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hV (by positivity)]
    simpa [mul_comm] using hN
  linarith [norm_sum_le J (fun i => correlation I W ρ (terms i))]

private def residueIndex {q : ℕ} (hq : 0 < q) (n : ℤ) : Fin q :=
  ⟨(n % (q : ℤ)).toNat, by
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have hn := Int.emod_nonneg n hq'.ne'
    have hb := Int.emod_lt_of_pos n hq'
    omega⟩

private theorem periodicResidueMask {q : ℕ} (hq : 0 < q) (i : Fin q)
    (v : IntegerSequence) (Q : ℝ) (hv : IsPeriodicMask Q v) (V : ℝ)
    (hV : (q : ℝ) * Q ≤ V) :
    IsPeriodicMask V (fun n => if residueIndex hq n = i then v n else 0) := by
  obtain ⟨hv1, d, hd, hdQ, hper⟩ := hv
  have hperiod : Function.Periodic v ((q * d : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul] using hper.nat_mul q
  refine ⟨fun n => ?_, q * d, Nat.mul_pos hq hd, ?_, ?_⟩
  · dsimp only
    split
    · exact hv1 n
    · simp
  · push_cast
    exact (mul_le_mul_of_nonneg_left hdQ (by positivity)).trans hV
  · intro n
    have hr : residueIndex hq (n + ((q * d : ℕ) : ℤ)) = residueIndex hq n := by
      apply Fin.ext
      change ((n + ((q * d : ℕ) : ℤ)) % (q : ℤ)).toNat = (n % (q : ℤ)).toNat
      simp [Int.add_emod]
    dsimp only
    rw [hr, hperiod]

private theorem smoothMaskMono {Q V : ℝ} {b : ℝ → ℂ}
    (hb : IsSmoothMask Q b) (h : Q ≤ V) : IsSmoothMask V b := by
  obtain ⟨hb, K, hK, hnorm⟩ := hb
  exact ⟨hb, K, hK, hnorm.trans h⟩

/-- Freezing and selection once the kernel nilsequences for the frozen samples
and right residues have been realized with the stated complexity. -/
private theorem frozenReducedTest
    (D k r : ℕ) (I : ShortInterval) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
    (Q V : ℝ) (hI : 0 < I.length) (hQ : 0 < Q) (hV : 0 < V)
    (hW : ∀ n, 0 ≤ W n) (hρ : OneBounded ρ)
    (A : IntegerSequence) (hA : HasTerminalBias Q I W ρ A)
    (b : ℝ → ℂ) (v : IntegerSequence) (hb : IsSmoothMask Q b) (hv : IsPeriodicMask Q v)
    (m q : ℕ) (_hm : 0 < m) (hq : 0 < q)
    (hV₁ : 1 + Q + 2 * (m : ℝ) ≤ V) (hV₂ : (q : ℝ) * Q ≤ V)
    (hV₃ : 2 * Q * ((m + 1 : ℕ) * q : ℕ) ≤ V)
    (f : Fin (m + 1) → Fin q → IntegerSequence)
    (hmodels : ∀ j a, IsTerminalNilsequence.{u,v} D k r V (f j a))
    (hf : ∀ n ∈ I.integers, ∀ j : Fin (m + 1),
      tent m j (((n : ℝ) - I.v) / I.length) ≠ 0 →
      ‖A n - b (((n : ℝ) - I.v) / I.length) * v n * f j (residueIndex hq n) n‖ ≤
        (4 * Q)⁻¹) :
    ∃ A' : IntegerSequence, IsTerminalAtom.{u,v} D k r V I A' ∧ HasTerminalBias V I W ρ A' := by
  classical
  let J : Finset (Fin (m + 1) × Fin q) := Finset.univ
  let b' (j : Fin (m + 1)) (t : ℝ) := b t * (tent m j t : ℂ)
  let v' (i : Fin q) (n : ℤ) := if residueIndex hq n = i then v n else 0
  let terms (p : Fin (m + 1) × Fin q) : IntegerSequence :=
    terminalAtomValue I (b' p.1) (v' p.2) (f p.1 p.2)
  have hnorm : ∀ n ∈ I.integers, ‖A n - (∑ p ∈ J, terms p) n‖ ≤ (4 * Q)⁻¹ := by
    intro n hn
    let t := ((n : ℝ) - I.v) / I.length
    have ht : t ∈ Set.Icc 0 1 := by
      have hn' := mem_integers I n |>.mp hn
      exact ⟨div_nonneg (by linarith [hn'.1]) hI.le,
        (div_le_iff₀ hI).mpr (by linarith [hn'.2])⟩
    have hsum : ∑ j : Fin (m + 1), tent m j t = 1 := by
      simpa only [Fin.sum_univ_eq_sum_range (fun j => tent m j t)] using tentSum m ht
    have hsumC : (∑ j : Fin (m + 1), (tent m j t : ℂ)) = 1 := by
      exact_mod_cast hsum
    have hterms : (∑ p ∈ J, terms p) n =
        ∑ j : Fin (m + 1), (tent m j t : ℂ) *
          (b t * v n * f j (residueIndex hq n) n) := by
      rw [Finset.sum_apply]
      change (∑ p : Fin (m + 1) × Fin q, terms p n) = _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      simp only [terms, b', v', terminalAtomValue]
      rw [show ((n : ℝ) - I.v) / I.length = t from rfl]
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
      ring
    rw [hterms, ← one_mul (A n), ← hsumC, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j : Fin (m + 1), tent m j t * (4 * Q)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : tent m j t = 0
        · simp [hj]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentBounds m j t).1]
          exact mul_le_mul_of_nonneg_left (hf n hn j hj) (tentBounds m j t).1
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  obtain ⟨p, _, hp⟩ := selectBiasedSummand J I W ρ A terms Q V hI hQ hV
    (by simpa [J] using hV₃) hρ hW hA hnorm
  exact ⟨terms p, ⟨hI, b' p.1, v' p.2, f p.1 p.2,
    smoothMaskMono (smoothMaskTent hb m p.1) hV₁,
    periodicResidueMask hq p.2 v Q hv V hV₂, hmodels p.1 p.2, fun _ _ => rfl⟩, hp⟩

private theorem rightFactorPeriod {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) (Z : N.Algebra)
    {b : ℕ} (hZ : B.basis.equivFun Z ∈ GridsSpec.DenominatorGrid d b)
    (U : Subgroup N.G)
    (hU : ∀ x ∈ GridsSpec.DenominatorGrid d b, GridsSpec.expCoords B.basis x ∈ U)
    (P : ℝ → ℝ) (hP : GridValued integerLattice 1 P)
    (ha : X.IsAdapted (fun t => N.exp (P t • Z))) :
    X.OnGrid 1 U (fun t => N.exp (P t • Z)) := by
  refine ⟨ha, fun n => ?_⟩
  simp only [one_mul]
  have hn : P n ∈ integerLattice := by simpa using hP n
  obtain ⟨z, hz⟩ := hn
  have hz' : (z : ℝ) = P n := hz
  have he : N.exp (P n • Z) = GridsSpec.expCoords B.basis (B.basis.equivFun (P n • Z)) := by
    simp [GridsSpec.expCoords]
  rw [he]
  apply hU
  intro i
  obtain ⟨v, hv⟩ := hZ i
  refine ⟨z * v, ?_⟩
  rw [map_smul, ← hz']
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [mul_left_comm, hv]

private theorem periodicIntMod {α : Type*} {f : ℤ → α} {q : ℤ}
    (h : Function.Periodic f q) (n : ℤ) : f (n % q) = f n := by
  rw [show n % q = n - (n / q) * q by linarith [Int.emod_add_ediv_mul n q]]
  exact h.sub_int_mul_eq (n / q)

private theorem periodLift {G : Type v} [Group G] (L U : Subgroup G)
    (f : ℤ → G) (hf : ∀ n, f n ∈ U) (q : ℕ)
    (h : NormalSublatticeSpec.HasPeriod L q f) :
    Function.Periodic
      (fun n : ℤ => QuotientGroup.mk (s := L.subgroupOf U) (⟨f n, hf n⟩ : U)) (q : ℤ) := by
  intro n
  apply QuotientGroup.eq.mpr
  change (f (n + (q : ℤ)))⁻¹ * f n ∈ L
  exact QuotientGroup.eq.mp (h n)

private theorem adaptedKernelCoefficients {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    {X : FilteredNilmanifold N k} (χ : N.Algebra →ₗ[ℝ] ℝ) (hχ : IsHorizontal χ)
    (L : P.Algebra ≃ₗ⁅ℝ⁆ horizontalKernel χ hχ)
    (g : ℝ → N.G) (hg : X.IsAdapted g) (hker : ∀ t, characterValue χ (g t) = 0) :
    ∃ c : Fin (k + 1) → P.Algebra,
      ∀ t, g t = N.exp (L (∑ i : Fin (k + 1), t ^ i.val • c i) : N.Algebra) := by
  obtain ⟨p, rfl⟩ := hg
  let a := fun i : ℕ => if h : i < k + 1 then χ (p.coefficient ⟨i,h⟩) else 0
  have ha (i : Fin (k + 1)) : a i = χ (p.coefficient i) := by
    dsimp only [a]
    rw [dite_eq_left i.isLt]
  have hzero : scalarPolynomial k a = 0 := by
    apply polynomialEqOfEval
    intro t
    have ht := hker t
    change χ (N.log (N.exp (∑ i : Fin (k + 1), t ^ i.val • p.coefficient i))) = 0 at ht
    rw [(Bch.diffeomorphism N).1, map_sum] at ht
    simp_rw [map_smul, ← ha] at ht
    rw [Fin.sum_univ_eq_sum_range (fun i => t ^ i • a i)] at ht
    simpa [scalarPolynomial_eval, evalCoefficients] using ht
  have hzero' (i : Fin (k + 1)) : χ (p.coefficient i) = 0 := by
    have h := congrArg (fun q : ℝ[X] => q.coeff i.val) hzero
    simpa [scalarPolynomial_coeff, show i.val ≤ k by omega, ha] using h
  let a₀ (i : Fin (k + 1)) : horizontalKernel χ hχ := ⟨p.coefficient i, hzero' i⟩
  let c := fun i => L.symm (a₀ i)
  let j := (horizontalKernel χ hχ).toSubmodule.subtype.comp L.toLinearEquiv.toLinearMap
  refine ⟨c, fun t => congrArg N.exp ?_⟩
  change (∑ i, t ^ i.val • p.coefficient i) = j (∑ i, t ^ i.val • c i)
  rw [map_sum]
  simp only [map_smul]
  congr 1
  funext i
  simp [j, c]
  rfl

open private rationalBasis_mono coordinatesOfLinearMap coordinatesOfLinearMap_norm
  repr_map_eq_sum height_sum_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ShiftedTest
open private chartLog_exponential from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private lowerCentral_eq_bot from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis

private abbrev kernelHeight (d M C : ℕ) :=
  GridsSpec.budget d (max M (RationalOpsSpec.sumBound d (M * M))) C

private abbrev shiftHeight (d e M C : ℕ) :=
  max M (max (kernelHeight d M C)
    (e * RationalOpsSpec.sumBound d
      (RationalOpsSpec.sumBound e (kernelHeight d M C ^ 2) * M)))

/-- Coordinates and metric of the actual intersection with the normal
sublattice, with an exponential intertwiner for transporting the trajectory. -/
private theorem kernelModel (s k : ℕ) : ∃ c c₂ c₃ : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d e M : ℕ)
    (X Xstar : FilteredNilmanifold N k)
    (B : AdaptedIntegralBasis X d) (Bstar : AdaptedIntegralBasis Xstar d)
    (S : LieSubalgebra ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ S)
    (U : Subgroup N.G),
    N.lowerCentral (s + 1) = ⊥ → 1 ≤ M →
    ChartSpec.RationalBasis B.basis M → ChartSpec.RationalBasis Bstar.basis M →
    GridsSpec.BoundedChange B.basis Bstar.basis M →
    (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) M) →
    Xstar.toFilteredLieGroup = X.toFilteredLieGroup →
    Xstar.lattice ≤ X.lattice → X.lattice ≤ U → (Xstar.lattice.subgroupOf U).Normal →
    ∃ (H : Subgroup N.G) (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
      (f : P.G ≃* H) (L : P.Algebra ≃ₗ⁅ℝ⁆ S) (E : AdaptedIntegralBasis Y e),
      (H : Set N.G) = N.exp '' (S : Set N.Algebra) ∧
      (∀ z, (f (P.exp z) : N.G) = N.exp (L z : S)) ∧
      Y.lattice.map f.toMonoidHom = Xstar.lattice.subgroupOf H ∧
      (∀ i, (Y.layer i).map f.toMonoidHom = (X.layer i).subgroupOf H) ∧
      (Xstar.lattice.subgroupOf H).relIndex (X.lattice.subgroupOf H) ≤
        Xstar.lattice.relIndex X.lattice ∧
      ChartSpec.RationalBasis E.basis (kernelHeight d M c) ∧
      let K := shiftHeight d e M c
      let j := H.subtype.comp f.toMonoidHom
      ∀ (u : N.G), ‖ChartSpec.logCoords B.basis u‖ ≤ (M : ℝ) →
      ∀ (F : X.Quotient → ℂ) (A : ℝ), 0 ≤ A →
      (∀ x z, ‖F x - F z‖ ≤ A * B.quotientDistance x z) →
      ∀ (y : U) (x z : Y.Quotient),
        ‖ShiftedTestSpec.shiftedTest Y.lattice X.lattice j F u y x -
          ShiftedTestSpec.shiftedTest Y.lattice X.lattice j F u y z‖ ≤
          A * (ChainMetricSpec.budget d K c₂ * ChainMetricSpec.budget (e + d) K c₃) *
            E.quotientDistance x z := by
  obtain ⟨c, hSub⟩ := GridsSubgroup.subgroupGrids.{u,v} s k
  obtain ⟨c₂, c₃, hLip⟩ := ShiftedTest.lipschitz.{u,v} s s k k
  refine ⟨c, c₂, c₃, ?_⟩
  intro N d e M X Xstar B Bstar S a U hs hM hB hBs hChange ha hstarF hstar hplus hn
  let M₁ := max M (RationalOpsSpec.sumBound d (M * M))
  let T := kernelHeight d M c
  let K := shiftHeight d e M c
  have hMM₁ : M ≤ M₁ := le_max_left ..
  have hM₁ : 1 ≤ M₁ := hM.trans hMM₁
  have ha' (i : Fin e) (j : Fin d) :
      RationalEntryHeightAtMost (Bstar.basis.repr (a i : N.Algebra) j) M₁ := by
    have h := height_sum_mul hM hM (fun l => B.basis.repr (a i : N.Algebra) l)
      (fun l => Bstar.basis.repr (B.basis l) j) (ha i) (fun l => hChange.2 l j)
    have he := repr_map_eq_sum B.basis Bstar.basis LinearMap.id (a i : N.Algebra) j
    simp only [LinearMap.id_apply] at he
    rw [he]
    obtain ⟨q, hq, hh⟩ := h
    exact ⟨q, hq, hh.trans (by exact_mod_cast (le_max_right M _) : _)⟩
  obtain ⟨H, hH, _, _, _, P, Y, f, L, b, _, _, _, hsP, _, hExp, hLat, hLayer,
      _, _, hIncl, _, _, _, _, _, E, _, hChangeE, hE, _⟩ :=
    hSub N d M₁ Xstar Bstar S e a hs hM₁ (rationalBasis_mono hBs hMM₁) ha'
  have hLayers (i : ℕ) : (Y.layer i).map f.toMonoidHom = (X.layer i).subgroupOf H := by
    rw [hLayer i]
    exact congrArg (fun F : FilteredLieGroup N k => (F.layer i).subgroupOf H) hstarF
  have hIndex := (ShiftedTest.latticeIndex H Xstar.lattice X.lattice hstar
    Xstar.isLattice X.isLattice).2
  refine ⟨H, P, Y, f, L, E, hH, hExp, hLat, hLayers, hIndex, hE, ?_⟩
  dsimp only
  let j : P.G →* N.G := H.subtype.comp f.toMonoidHom
  let incl := S.toSubmodule.subtype.comp L.toLinearEquiv.toLinearMap
  have hT : 1 ≤ T := hM₁.trans (GridsInducedCoordinates.inputHeight_le_budget hM₁)
  let Z := RationalOpsSpec.sumBound e (T ^ 2)
  have hZ : 1 ≤ Z := by
    unfold Z RationalOpsSpec.sumBound
    exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      (pow_pos (pow_pos (lt_of_lt_of_le Nat.zero_lt_one hT) 2) _)
  have hz (i : Fin e) (l : Fin d) :
      RationalEntryHeightAtMost (Bstar.basis.repr (incl (E.basis i)) l) Z := by
    rw [repr_map_eq_sum b Bstar.basis incl]
    simpa only [Z, pow_two] using
      height_sum_mul hT hT (fun p => b.repr (E.basis i) p)
        (fun p => Bstar.basis.repr (incl (b p)) l)
        (fun p => hChangeE.1 i p) (fun p => hIncl p l)
  have hz' (i : Fin e) (l : Fin d) :
      RationalEntryHeightAtMost (B.basis.repr (incl (E.basis i)) l)
        (RationalOpsSpec.sumBound d (Z * M)) := by
    have he := repr_map_eq_sum Bstar.basis B.basis LinearMap.id (incl (E.basis i)) l
    simp only [LinearMap.id_apply] at he
    rw [he]
    exact height_sum_mul hZ hM _ _ (hz i) (fun p => hChange.1 p l)
  let A := coordinatesOfLinearMap E.basis B.basis incl
  have hA : ‖A‖ ≤ (K : ℝ) :=
    (coordinatesOfLinearMap_norm _ _ _ hz').trans (by
      exact_mod_cast (le_max_right T (e * RationalOpsSpec.sumBound d (Z * M))).trans
        (le_max_right M _))
  have hAlog (x : P.G) :
      ChartSpec.logCoords B.basis (j x) = A (ChartSpec.logCoords E.basis x) := by
    obtain ⟨z, rfl⟩ := (Bch.diffeomorphism P).2.1.surjective x
    change ChartSpec.logCoords B.basis (f (P.exp z) : N.G) = _
    rw [hExp, chartLog_exponential B (Bch.diffeomorphism N).1.injective,
      chartLog_exponential E (Bch.diffeomorphism P).1.injective]
    simp [A, coordinatesOfLinearMap, incl]
    rfl
  have hLat' : Y.lattice ≤ Xstar.lattice.comap j := by
    intro x hx
    have hx' : f x ∈ Y.lattice.map f.toMonoidHom := ⟨x, hx, rfl⟩
    rw [hLat] at hx'
    exact hx'
  have hMK : M ≤ K := le_max_left ..
  have hTK : T ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  intro u hu F A' hA' hF y x z
  exact hLip N P d e K X Y B E hs hsP (hM.trans hMK) (rationalBasis_mono hB hMK)
    (rationalBasis_mono hE hTK) _ U hstar hplus hn j A hA hAlog hLat'
    u (hu.trans (by exact_mod_cast hMK)) F A' hA' hF y x z

private def PowerBound (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ, ∀ U : ℝ, 2 ≤ U → 0 ≤ f U ∧ f U ≤ (2 * U) ^ c

private theorem powerBound_const (a : ℝ) (ha : 0 ≤ a) :
    PowerBound (fun _ => a) := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt a (by norm_num : (1 : ℝ) < 2)
  exact ⟨c, fun U hU => ⟨ha, hc.le.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)⟩⟩

private theorem powerBound_id : PowerBound id :=
  ⟨1, fun U hU => ⟨by dsimp; linarith, by dsimp; rw [pow_one]; linarith⟩⟩

private theorem powerBound_ceil : PowerBound (fun U => (⌈U⌉₊ : ℝ)) :=
  ⟨1, fun U hU => ⟨by positivity, by
    rw [pow_one]
    have := Nat.ceil_lt_add_one (show 0 ≤ U by linarith)
    linarith⟩⟩

private theorem PowerBound.mul {f g : ℝ → ℝ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun U => f U * g U) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun U hU => ⟨mul_nonneg (ha U hU).1 (hb U hU).1, ?_⟩⟩
  rw [pow_add]
  exact mul_le_mul (ha U hU).2 (hb U hU).2 (hb U hU).1 (by positivity)

private theorem PowerBound.add {f g : ℝ → ℝ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun U => f U + g U) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun U hU => ⟨add_nonneg (ha U hU).1 (hb U hU).1, ?_⟩⟩
  have h₀ : 1 ≤ 2 * U := by linarith
  have h₁ := (ha U hU).2.trans (pow_le_pow_right₀ h₀ (le_max_left a b))
  have h₂ := (hb U hU).2.trans (pow_le_pow_right₀ h₀ (le_max_right a b))
  rw [pow_succ]
  calc
    _ ≤ (2 * U) ^ max a b * 2 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem PowerBound.maximum {f g : ℝ → ℝ} (hf : PowerBound f) (hg : PowerBound g) :
    PowerBound (fun U => max (f U) (g U)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b, fun U hU => ⟨(ha U hU).1.trans (le_max_left _ _), ?_⟩⟩
  exact max_le ((ha U hU).2.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _)))
    ((hb U hU).2.trans (pow_le_pow_right₀ (by linarith) (le_max_right _ _)))

private theorem PowerBound.pow {f : ℝ → ℝ} (hf : PowerBound f) (n : ℕ) :
    PowerBound (fun U => f U ^ n) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * n, fun U hU => ⟨pow_nonneg (ha U hU).1 _, ?_⟩⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (ha U hU).1 (ha U hU).2 _

private theorem powerBound_budget (d c : ℕ) {M : ℝ → ℕ}
    (h : PowerBound (fun U => (M U : ℝ))) :
    PowerBound (fun U => (GridsSpec.budget d (M U) c : ℝ)) := by
  simpa [RationalOpsSpec.iteratedBudget, Nat.cast_pow, Nat.cast_mul] using
    ((powerBound_const ((d : ℝ) + 2) (by positivity)).mul h).pow ((d + 2) ^ (3 * c))

private theorem powerBound_sum (d : ℕ) {M : ℝ → ℕ}
    (h : PowerBound (fun U => (M U : ℝ))) :
    PowerBound (fun U => (RationalOpsSpec.sumBound d (M U) : ℝ)) := by
  simpa [RationalOpsSpec.sumBound, Nat.cast_pow, Nat.cast_mul] using
    (powerBound_const ((max 1 d : ℕ) : ℝ) (by positivity)).mul (h.pow d)

private theorem nilsequenceMono {D k r : ℕ} {S V : ℝ} {f : IntegerSequence}
    (h : IsTerminalNilsequence.{u,v} D k r S f) (hSV : S ≤ V) :
    IsTerminalNilsequence.{u,v} D k r V f := by
  unfold IsTerminalNilsequence at *
  by_cases hzero : r = 0 <;> simp only [hzero, ite_true, ite_false] at h ⊢
  · obtain ⟨c, hc, hc', hf⟩ := h
    exact ⟨c, hc, hc'.trans hSV, hf⟩
  · obtain ⟨hr, N, X, B, g, F, hm, hb, hg, hLip, hnorm, hu, hf⟩ := h
    exact ⟨hr, N, X, B, g, F, hm, fun i j l => by
      obtain ⟨z, hz, h⟩ := hb i j l
      exact ⟨z, hz, h.trans hSV⟩, hg, hLip, hnorm.trans hSV, hu, hf⟩

private theorem listReductionOfWindows (hwin : windowReductionStatement.{u,v}) :
    listReductionStatement.{u,v} := by
  classical
  intro D k r hk hr hrD
  obtain ⟨C, hC, hwindow⟩ := hwin D k r hk hr hrD
  refine ⟨C, hC, ?_⟩
  intro Y h Q R U lo hi lengthLo lengthHi h' W ρ m I A hQ hQU hR hRU hρ hW hb hlen
    N M B g F b v hM hB hdata
  let bad (i : Fin m) := UnitGridObstruction M B.basis (g i) (I i) R
  let J := Finset.univ.filter bad
  let Jgood := Finset.univ.filter (fun i => ¬ bad i)
  have hcard : J.card + Jgood.card = m := by
    simpa [J, Jgood] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) bad
  by_cases hgood : m ≤ 2 * Jgood.card
  · exact Or.inl ⟨Jgood, hgood, fun i hi => (Finset.mem_filter.mp hi).2⟩
  right
  let eJ := J.equivFin.symm
  let e : Fin J.card ↪ Fin m := eJ.toEmbedding.trans (Function.Embedding.subtype _)
  have hbad (i : Fin J.card) : bad (e i) := (Finset.mem_filter.mp (eJ i).property).2
  let V := (2 * U) ^ C
  obtain ⟨hh, hY, hQ0, hlo, hlohi, hLL, hLH, hHL, hdens, hdisj, hv⟩ := hb
  have hV : 2 * Q ≤ V := by
    calc
      2 * Q ≤ 2 * U := by linarith
      _ = (2 * U) ^ 1 := by rw [pow_one]
      _ ≤ V := pow_le_pow_right₀ (by linarith) hC
  have hm' : m ≤ 2 * J.card := by omega
  have hnew (i : Fin J.card) :
      ∃ A' : IntegerSequence,
        IsTerminalAtom.{u,v} D k (r - 1) V (I (e i)) A' ∧
        HasTerminalBias V (I (e i)) W ρ A' := by
    obtain ⟨_, hF, hFL, hF1, hb, hv', hA⟩ := hdata (e i)
    obtain ⟨_, _, hl, _, hbias⟩ := hv (e i)
    exact hwindow Q R U hQ hQU hR hRU N M B (I (e i)) W ρ (A (e i))
      (b (e i)) (v (e i)) (g (e i)) (F (e i)) hρ hW hM (hl.symm ▸ hlen)
      hB hF hFL hF1 hb hv' hA hbias (hbad i)
  choose A' ha' hba' using hnew
  refine ⟨J.card, e, A', hm', hbad, ?_, ha'⟩
  refine ⟨hh, hY, by linarith, hlo, hlohi, hLL, hLH, hHL, ?_, ?_, ?_⟩
  · have hmR : (m : ℝ) ≤ 2 * (J.card : ℝ) := by exact_mod_cast hm'
    calc
      (Y / h) / V ≤ (Y / h) / (2 * Q) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hV
      _ = ((Y / h) / Q) / 2 := by ring
      _ ≤ (m : ℝ) / 2 := by linarith
      _ ≤ (J.card : ℝ) := by linarith
  · intro i j hij
    exact hdisj (e.injective.ne hij)
  · intro i
    obtain ⟨hl, hu, hlength, _, _⟩ := hv (e i)
    exact ⟨hl, hu, hlength, ⟨r - 1, ha' i⟩, hba' i⟩

set_option maxHeartbeats 1600000 in
theorem windowReduction : windowReductionStatement.{u,v} := by
  classical
  intro D k d hk hd hdD
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let d := e + 1
  let l := filtrationStretch D k d
  let K := d * l
  obtain ⟨c₀, hcover⟩ := NormalSublattice.cover.{u,v} K K
  obtain ⟨c₁, c₂, c₃, hkernel⟩ := kernelModel.{u,v} K K
  obtain ⟨c₄, hreduce⟩ := SpTests.reducedTests.{u,v} D k
  let ceiling := fun U : ℝ => ⌈U⌉₊
  let T := fun U => GridsSpec.budget d (ceiling U * ceiling U) c₀
  let M := fun U => max (T U) ((K + 1) * ceiling U)
  let H := fun U => kernelHeight d (M U) c₁
  let J := fun U => shiftHeight d e (M U) c₁
  let A := fun U => (1 : ℝ) + (U + 1) *
    (ChainMetricSpec.budget d (J U) c₂ * ChainMetricSpec.budget (e + d) (J U) c₃)
  let S := fun U => max (H U : ℝ) (A U)
  let m := fun U => (8 * (K + 1) * K + 1) * (ceiling U) ^ 3
  have hnB : PowerBound (fun U => (ceiling U : ℝ)) := powerBound_ceil
  have hTB : PowerBound (fun U => (T U : ℝ)) :=
    powerBound_budget d c₀ (by simpa only [Nat.cast_mul] using hnB.mul hnB)
  have hMB : PowerBound (fun U => (M U : ℝ)) := by
    simpa only [M, Nat.cast_max, Nat.cast_mul] using hTB.maximum
      ((powerBound_const ((K + 1 : ℕ) : ℝ) (by positivity)).mul hnB)
  have hHB : PowerBound (fun U => (H U : ℝ)) := by
    apply powerBound_budget d c₁
    simpa only [Nat.cast_max] using hMB.maximum (powerBound_sum d (M := fun U => M U * M U)
      (by simpa only [Nat.cast_mul] using hMB.mul hMB))
  have hJB : PowerBound (fun U => (J U : ℝ)) := by
    have h := powerBound_sum e (M := fun U => H U ^ 2)
      (by simpa only [Nat.cast_pow] using hHB.pow 2)
    have h' := powerBound_sum d
      (M := fun U => RationalOpsSpec.sumBound e (H U ^ 2) * M U)
      (by simpa only [Nat.cast_mul] using h.mul hMB)
    simpa only [J, shiftHeight, Nat.cast_max, Nat.cast_mul] using
      hMB.maximum (hHB.maximum ((powerBound_const (e : ℝ) (by positivity)).mul h'))
  have hAB : PowerBound A := by
    exact (powerBound_const 1 zero_le_one).add
      ((powerBound_id.add (powerBound_const 1 zero_le_one)).mul
        ((powerBound_budget d c₂ hJB).mul (powerBound_budget (e + d) c₃ hJB)))
  have hSB : PowerBound S := hHB.maximum hAB
  have hmB : PowerBound (fun U => (m U : ℝ)) := by
    simpa only [m, Nat.cast_mul, Nat.cast_pow] using
      (powerBound_const ((8 * (K + 1) * K + 1 : ℕ) : ℝ) (by positivity)).mul (hnB.pow 3)
  have hone := powerBound_const 1 zero_le_one
  have htwo := powerBound_const 2 (by norm_num)
  have hcost : PowerBound (fun U => max (2 * U)
      (max (1 + U + 2 * (m U : ℝ))
        (max (2 * U * ((m U : ℝ) + 1) * T U) ((2 * S U) ^ c₄)))) :=
    (htwo.mul powerBound_id).maximum
      ((hone.add powerBound_id |>.add (htwo.mul hmB)).maximum
        ((((htwo.mul powerBound_id).mul (hmB.add hone)).mul hTB).maximum
          ((htwo.mul hSB).pow c₄)))
  obtain ⟨C, hC⟩ := hcost
  refine ⟨C + 1, by omega, ?_⟩
  intro Q R U hQ hQU hR hRU N X B I W ρ test b v g F hρ hW hX hlen
    hB hFL hFN hF1 hb hv htest hbias hobstr
  have hU : 2 ≤ U := hQ.trans hQU
  let V := (2 * U) ^ (C + 1)
  have hcost' := (hC U hU).2.trans (pow_le_pow_right₀ (show 1 ≤ 2 * U by linarith)
    (Nat.le_succ C))
  have h₂U : 2 * U ≤ V := (le_max_left _ _).trans hcost'
  have hsmooth : 1 + U + 2 * (m U : ℝ) ≤ V :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hcost')
  have hperiod : 2 * U * ((m U : ℝ) + 1) * T U ≤ V :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hcost'))
  have hmodel : (2 * S U) ^ c₄ ≤ V :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hcost'))
  obtain ⟨χ, _, hI, _, hg, hχne, hχ, hχΓ, hχht, u, P₀, hu, hP₀, hnorm, hint, hχg⟩ := hobstr
  have hnU : U ≤ ceiling U := Nat.le_ceil _
  have hn : 1 ≤ ceiling U := by
    apply Nat.one_le_ceil_iff.mpr
    linarith
  have hB' : ChartSpec.RationalBasis B.basis (ceiling U) := rationalBasis_mono
    (M := ceiling U) (fun i j l => by
      obtain ⟨q, hq, h⟩ := hB i j l
      exact ⟨q, hq, h.trans (hQU.trans hnU)⟩) le_rfl
  have hχht' : CharacterHeightAtMost B.basis χ (ceiling U) := fun i => by
    obtain ⟨q, hq, h⟩ := hχht i
    exact ⟨q, hq, h.trans (hRU.trans hnU)⟩
  obtain ⟨p, Z, den, hZeq, hZc, hden, hdenN, hχZ, hZgrid, hZnorm, a, ha⟩ :=
    rationalKernelBasis B χ hχ hχne hχΓ (ceiling U) hn hχht'
  have hl : 0 < l := hk.trans_le (SpTests.fullLayers D k d hk hd hdD).1
  have hlK : l ≤ K := Nat.le_mul_of_pos_left _ hd
  have hZ : Z ∈ X.lieLayer l := by
    change N.exp Z ∈ X.layer l
    have h : l ⌈/⌉ l ≤ 1 := (ceilDiv_le_iff_le_mul hl).mpr (by simp)
    rw [hX, characteristicLayer, Nat.sub_eq_zero_of_le h, Subgroup.lowerCentralSeries_zero]
    trivial
  have hint' : GridValued integerLattice 1 P₀ := by simpa only [Nat.cast_one] using hint
  obtain ⟨hu', hP₀'⟩ := scalarDegrees K l I.v I.length R _ u P₀ hlK hR hlen
    (characteristicScalarDegree X hX hl hd χ hχ hg) hu hP₀ hnorm hint' hχg
  obtain ⟨g₀, _, hright, hg₀, hg₀χ, hfact⟩ :=
    factor X χ g Z u P₀ hχ hg hZ hχZ hu' hP₀' hχg
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N K X.toFilteredLieGroup
  have hs := lowerCentral_eq_bot L
  obtain ⟨Xstar, Xplus, Bstar, Bplus, hstarF, _, hstar, hplus, hnormal, hfinite,
    hgrid, hChange, _, _, _, hBstar, _, hindex, hperiodBound, hper, _⟩ :=
    hcover N d (ceiling U) X B B.basis hs hn hB' (fun i j => by
      rw [Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, by norm_num, by simpa [rationalHeight] using hn⟩
      · exact ⟨0, by norm_num, by simpa [rationalHeight] using hn⟩) den hden
  let Gplus := Xplus.lattice
  let q := K.factorial * (Xstar.lattice.subgroupOf Gplus).index
  let right := fun t => N.exp (P₀ t • Z)
  have hrightGrid := rightFactorPeriod B Z hZgrid Gplus (fun x hx => (hgrid x hx).1)
    P₀ hint' hright
  have hrightSample (n : ℤ) : right (n : ℝ) ∈ Gplus := by
    simpa only [one_mul] using hrightGrid.2 n
  have hq : 0 < q := by
    let := hfinite
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  have hTmono : GridsSpec.budget d (ceiling U * den) c₀ ≤ T U := by
    unfold T GridsSpec.budget RationalOpsSpec.iteratedBudget
    gcongr
  have hqT : q ≤ T U := hperiodBound.trans hTmono
  have hTM : T U ≤ M U := le_max_left ..
  have hnM : ceiling U ≤ M U :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < K + 1)).trans (le_max_right _ _)
  have hM : 1 ≤ M U := hn.trans hnM
  obtain ⟨H₀, N₀, Y, f, L₀, B₀, _hH₀, hExp, hLat, _hLayers, _hIndex, hB₀, hLip⟩ :=
    hkernel N d e (M U) X Xstar B Bstar (horizontalKernel χ hχ) a Gplus hs hM
      (rationalBasis_mono hB' hnM) (rationalBasis_mono hBstar (hTmono.trans hTM))
      (by
        have hh : (GridsSpec.budget d (ceiling U * den) c₀ : ℝ) ≤ M U := by
          exact_mod_cast hTmono.trans hTM
        exact ⟨fun i j => let ⟨x, hx, h⟩ := hChange.1 i j; ⟨x, hx, h.trans hh⟩,
          fun i j => let ⟨x, hx, h⟩ := hChange.2 i j; ⟨x, hx, h.trans hh⟩⟩)
      (fun i j => by
        obtain ⟨x, hx, h⟩ := ha i j
        exact ⟨x, hx, h.trans (by exact_mod_cast hnM)⟩) hstarF hstar hplus hnormal
  let incl := H₀.subtype.comp f.toMonoidHom
  have hLat' : Y.lattice ≤ Xstar.lattice.comap incl := by
    intro x hx
    have hx' : f x ∈ Y.lattice.map f.toMonoidHom := ⟨x, hx, rfl⟩
    rw [hLat] at hx'
    exact hx'
  obtain ⟨coeff, hcoeff⟩ := adaptedKernelCoefficients χ hχ L₀ g₀ hg₀ hg₀χ
  let g₁ := fun t : ℝ => N₀.exp (∑ i : Fin (K + 1), t ^ i.val • coeff i)
  have hg₁ (t : ℝ) : incl (g₁ t) = g₀ t := (hExp _).trans (hcoeff t).symm
  obtain ⟨L_F, hLF, hLFQ, hFLip⟩ := boundedLipschitzConstant B F Q hFL hFN hF1
  obtain ⟨aNorm, hau, haNorm⟩ := hnorm
  let us := fun t => u (I.v + I.length * t)
  have hpoly := normalizedPolynomialBounds K R (by linarith) aNorm haNorm
  have hus (t : ℝ) (ht : t ∈ Set.Icc 0 1) : |us t| ≤ ((K : ℝ) + 1) * R := by
    simpa only [us, hau] using hpoly.1 t ht
  have huslip (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |us s - us t| ≤ ((K : ℝ) + 1) * K * R * |s - t| := by
    dsimp [us]
    rw [hau, hau]
    exact hpoly.2 s hs t ht
  let mesh := m U
  have hm : 0 < mesh := Nat.mul_pos (by omega) (pow_pos hn 3)
  let left := fun j : Fin (mesh + 1) => N.exp (us ((j : ℕ) / (mesh : ℝ)) • Z)
  have hnode (j : Fin (mesh + 1)) : ((j : ℕ) : ℝ) / mesh ∈ Set.Icc 0 1 := by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  have hleft (j : Fin (mesh + 1)) :
      ‖ChartSpec.logCoords B.basis (left j)‖ ≤ (M U : ℝ) := by
    dsimp only [left]
    rw [chartLog_exponential B (Bch.diffeomorphism N).1.injective, map_smul, norm_smul,
      Real.norm_eq_abs]
    calc
      _ ≤ |us ((j : ℕ) / (mesh : ℝ))| := mul_le_of_le_one_right (abs_nonneg _) hZnorm
      _ ≤ ((K : ℝ) + 1) * R := hus _ (hnode j)
      _ ≤ (M U : ℝ) := by
        have h := show ((K + 1) * ceiling U : ℕ) ≤ M U from le_max_right _ _
        push_cast at *
        exact (mul_le_mul_of_nonneg_left (hRU.trans hnU) (by positivity)).trans (by exact_mod_cast h)
  let aRight (i : Fin q) : Gplus := ⟨right (i.val : ℝ), by simpa only [Int.cast_natCast] using hrightSample (i.val : ℤ)⟩
  let F₀ (j : Fin (mesh + 1)) (i : Fin q) :=
    ShiftedTestSpec.shiftedTest Y.lattice X.lattice incl F (left j) (aRight i)
  let tests (j : Fin (mesh + 1)) (i : Fin q) : IntegerSequence :=
    fun n => F₀ j i (QuotientGroup.mk (g₁ (n : ℝ)))
  have hF₀ j i : ∀ x, ‖F₀ j i x‖ ≤ 1 := ShiftedTest.sup _ _ _ _ _ _ _ hF1
  have hmodels j i : IsTerminalNilsequence.{u,v} D k e V (tests j i) := by
    by_cases he : e = 0
    · have hV1 : 1 ≤ V := by linarith
      unfold IsTerminalNilsequence
      rw [ite_eq_left he]
      refine ⟨F₀ j i (QuotientGroup.mk 1), hF₀ j i _, (hF₀ j i _).trans hV1, ?_⟩
      have hzero := SpTests.zeroDimension.{u,v} N₀ K Y ⟨he ▸ B₀⟩
      exact hzero (fun n => g₁ (n : ℝ)) (F₀ j i)
    · have hpos : 0 < e := Nat.pos_of_ne_zero he
      let lip := L_F * (ChainMetricSpec.budget d (J U) c₂ *
        ChainMetricSpec.budget (e + d) (J U) c₃)
      have hlip0 : 0 ≤ lip := by unfold lip ChainMetricSpec.budget; positivity
      have hFL₀ := hLip (left j) (hleft j) F L_F hLF hFLip (aRight i)
      have hS : 1 ≤ S U := by
        have h : 1 ≤ A U := by
          apply le_add_of_nonneg_right
          unfold ChainMetricSpec.budget
          positivity
        exact h.trans (le_max_right _ _)
      have hN₀ : B₀.lipschitzNorm (F₀ j i) ≤ S U := by
        apply (observableNormBound B₀ _ lip hlip0 hFL₀ (hF₀ j i)).trans
        apply le_trans _ (le_max_right _ _)
        change 1 + lip ≤ A U
        have hcoef : 0 ≤ ChainMetricSpec.budget d (J U) c₂ *
            ChainMetricSpec.budget (e + d) (J U) c₃ := by
          unfold ChainMetricSpec.budget
          positivity
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (hLFQ.trans (by linarith : Q + 1 ≤ U + 1)) hcoef) 1
      have hh : B₀.structureConstantsHeightAtMost (S U) := fun i j l => by
        obtain ⟨q, hq, hb⟩ := hB₀ i j l
        exact ⟨q, hq, hb.trans (le_max_left _ _)⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, htests⟩ :=
        hreduce d e hk hpos (by omega) hdD (S U) hS N₀ Y B₀ (F₀ j i)
          hh ⟨lip, hlip0, hFL₀⟩ hN₀ (hF₀ j i)
      exact nilsequenceMono (htests coeff).2 hmodel
  have hper' := periodLift Xstar.lattice Gplus (fun n => right (n : ℝ)) hrightSample q
    (hper right hrightGrid)
  have hres (n : ℤ) :
      (QuotientGroup.mk (aRight (residueIndex hq n)) :
        Gplus ⧸ Xstar.lattice.subgroupOf Gplus) =
        QuotientGroup.mk (⟨right (n : ℝ), hrightSample n⟩ : Gplus) := by
    have hz : (0 : ℤ) ≤ n % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have hcast : ((n % (q : ℤ)).toNat : ℝ) = ((n % (q : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    exact (congrArg QuotientGroup.mk (Subtype.ext (congrArg right hcast))).trans
      (periodicIntMod hper' n)
  refine frozenReducedTest D k e I W ρ Q V hI (by linarith) (by linarith)
    hW hρ test hbias b v hb hv mesh q hm hq ?_ ?_ ?_ tests hmodels ?_
  · exact (by dsimp [mesh]; linarith : 1 + Q + 2 * (mesh : ℝ) ≤
      1 + U + 2 * (m U : ℝ)) |>.trans hsmooth
  · apply le_trans _ hperiod
    have hq' : (q : ℝ) ≤ T U := by exact_mod_cast hqT
    have hT0 : 0 ≤ (T U : ℝ) := by positivity
    have hm1 : 1 ≤ (m U : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ U * T U := by
        rw [mul_comm (q : ℝ) Q]
        exact mul_le_mul hQU hq' (by positivity) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show U ≤ 2 * U by linarith).trans
          (le_mul_of_one_le_right (by linarith) hm1)) hT0
  · apply le_trans _ hperiod
    have hq' : (q : ℝ) ≤ T U := by exact_mod_cast hqT
    push_cast
    change (2 * Q) * (((m U : ℝ) + 1) * (q : ℝ)) ≤ _
    rw [mul_assoc (2 * U)]
    exact mul_le_mul (by linarith)
      (mul_le_mul_of_nonneg_left hq' (by positivity)) (by positivity) (by linarith)
  · intro n hn j hj
    let t := ((n : ℝ) - I.v) / I.length
    have ht : t ∈ Set.Icc 0 1 := by
      have hh := (mem_integers I n).mp hn
      exact ⟨div_nonneg (sub_nonneg.mpr hh.1.le) hI.le,
        (div_le_one hI).mpr (by linarith [hh.2])⟩
    have htu : u (n : ℝ) = us t := by
      dsimp [us, t]
      congr 1
      field_simp
      <;> ring
    have heval : tests j (residueIndex hq n) n =
        F (QuotientGroup.mk (left j * g₀ n * right n)) := by
      dsimp only [tests, F₀]
      rw [ShiftedTest.residue _ _ _ _ hstar incl F (left j) _ _ (hres n)]
      rw [ShiftedTest.representative _ _ _ _ hstar hplus hnormal incl hLat' _ _ _,
        hg₁, Subtype.coe_mk]
    rw [htest n hn, heval, terminalAtomValue, ← mul_sub, norm_mul, norm_mul]
    change ‖b t‖ * ‖v n‖ * ‖F _ - F _‖ ≤ _
    have hbv : ‖b t‖ * ‖v n‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (hb.1 t ht)).trans (hv.1 n)
    apply (mul_le_of_le_one_left (norm_nonneg _) hbv).trans
    dsimp only [left, right]
    rw [hfact n, htu, mul_assoc, mul_assoc, hZeq]
    apply (shiftedRayLipschitz B p _ hZc F L_F hLF hFLip _ _ _).trans
    have hmesh : 4 * Q * (L_F * (((K : ℝ) + 1) * K * R)) ≤ (mesh : ℝ) := by
      have hLF' : L_F ≤ 2 * (ceiling U : ℝ) := by linarith
      have hQ' : Q ≤ ceiling U := hQU.trans hnU
      have hR' : R ≤ ceiling U := hRU.trans hnU
      calc
        _ ≤ 4 * (ceiling U : ℝ) * ((2 * (ceiling U : ℝ)) * (((K : ℝ) + 1) * K * (ceiling U : ℝ))) := by
          gcongr
        _ ≤ _ := by
          dsimp [mesh, m]
          push_cast
          nlinarith [show 0 ≤ (ceiling U : ℝ) ^ 3 by positivity]
    have hclose := tentSupport hm hj
    have happrox := huslip t ((j : ℕ) / (mesh : ℝ)) ht (hnode j)
    have hmeshR : 0 < (mesh : ℝ) := by positivity
    calc
      _ ≤ L_F * ((((K : ℝ) + 1) * K * R) * (mesh : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (happrox.trans
          (mul_le_mul_of_nonneg_left hclose (by positivity))) hLF
      _ = L_F * (((K : ℝ) + 1) * K * R) / (mesh : ℝ) := by
        simp only [div_eq_mul_inv, mul_assoc]
      _ ≤ 1 / (4 * Q) := (div_le_div_iff₀ hmeshR (by linarith : 0 < 4 * Q)).mpr (by
        rw [one_mul, mul_comm]
        exact hmesh)
      _ = _ := one_div _

theorem listReduction : listReductionStatement.{u,v} :=
  listReductionOfWindows windowReduction


end

end LocalUniformity.Obstr
