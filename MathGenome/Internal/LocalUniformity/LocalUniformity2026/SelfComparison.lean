import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SelfComparison
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Batteries.Tactic.OpenPrivate

/-!
# Self-comparison of adapted polynomials

After normalizing the trajectory at zero, quotient rigidity makes each layer's
comparison additive. Dividing logarithmic coefficients by the dilation gaps
gives the two corrections. Only the correction on the lattice side needs an
enlarged sampling integer.
-/

open scoped BigOperators commutatorElement

namespace LocalUniformity.SelfComparison

open CoefSpec BchSpec Polynomial

universe u v

noncomputable section

open private polynomialOf_eq coeffHeight_le logPolynomial_spec coeff_scale log_inv
  nat_le_base_pow repr_zero_outside log_mul_truncate ambientOuter projectedGrid
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef
open private lowerCentral_trivial layer_normal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ}

private theorem log_one : N.log 1 = 0 := by
  exact (congrArg N.log (ExpDerivative.exponential N).1.1).symm.trans ((Bch.diffeomorphism N).1 0)

private theorem log_mem_layer (F : FilteredLieGroup N k) (L : LieFiltration N k)
    (hL : ∀ j, (L.layer j : Set N.Algebra) = F.lieLayer j) (j : ℕ) (x : N.G) :
    N.log x ∈ L.layer j ↔ x ∈ F.layer j := by
  change N.log x ∈ (L.layer j : Set N.Algebra) ↔ _
  rw [hL]
  change N.exp (N.log x) ∈ F.layer j ↔ _
  rw [(Bch.diffeomorphism N).2.1]

private theorem log_coords_sum (basis : Module.Basis (Fin d) ℝ N.Algebra)
    (F : FilteredLieGroup N k) (p : F.AdaptedPolynomial) (l : Fin d) :
    logPolynomial basis LinearMap.id p.eval l =
      ∑ i : Fin (k + 1), monomial (i : ℕ) (basis.repr (p.coefficient i) l) := by
  apply polynomialOf_eq
  intro t
  rw [FilteredLieGroup.AdaptedPolynomial.eval, (Bch.diffeomorphism N).1, LinearMap.id_apply]
  simp [map_sum, map_smul, smul_eq_mul, eval_finsetSum, eval_monomial, mul_comm]

private theorem log_coords_coeff (basis : Module.Basis (Fin d) ℝ N.Algebra)
    (F : FilteredLieGroup N k) (p : F.AdaptedPolynomial) (i : Fin (k + 1)) (l : Fin d) :
    (logPolynomial basis LinearMap.id p.eval l).coeff i = basis.repr (p.coefficient i) l := by
  rw [log_coords_sum, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_monomial, ite_eq_right (fun h => hji (Fin.ext h))]
  · simp

private theorem coefficients_mem_layer (basis : Module.Basis (Fin d) ℝ N.Algebra)
    (F : FilteredLieGroup N k) (L : LieFiltration N k)
    (hL : ∀ j, (L.layer j : Set N.Algebra) = F.lieLayer j)
    (hb : ChartSpec.RespectsFiltration basis F) (j : ℕ)
    (p : F.AdaptedPolynomial) (hp : ∀ t, p.eval t ∈ F.layer j) (i : Fin (k + 1)) :
    p.coefficient i ∈ L.layer j := by
  classical
  rw [← basis.sum_repr (p.coefficient i)]
  apply (L.layer j).toSubmodule.sum_mem
  intro l _
  by_cases hl : basis l ∈ L.layer j
  · exact (L.layer j).smul_mem _ hl
  · have hz : logPolynomial basis LinearMap.id p.eval l = 0 := by
      apply polynomialOf_eq
      intro t
      simp only [eval_zero, LinearMap.id_apply]
      symm
      exact repr_zero_outside F L basis hL hb
        ((log_mem_layer F L hL _ _).2 (hp t)) hl
    have hc := log_coords_coeff basis F p i l
    rw [hz, coeff_zero] at hc
    rw [← hc, zero_smul]
    exact (L.layer j).zero_mem

private theorem const_adapted (F : FilteredLieGroup N k) (x : N.G) :
    F.IsAdapted (fun _ => x) := by
  let p : F.AdaptedPolynomial :=
    ⟨fun i => if i = 0 then N.log x else 0, fun i => by
      split
      next he =>
        subst i
        change N.exp (N.log x) ∈ F.layer 0
        rw [F.layer_zero]
        trivial
      next =>
        change N.exp 0 ∈ F.layer i
        rw [(ExpDerivative.exponential N).1.1]
        exact Subgroup.one_mem _⟩
  refine ⟨p, funext fun t => ?_⟩
  simpa [FilteredLieGroup.AdaptedPolynomial.eval, p, smul_ite] using
    (Bch.diffeomorphism N).2.1 x

private theorem const_height (basis : Module.Basis (Fin d) ℝ N.Algebra) (H B : ℝ)
    (x : N.G) (hB : 1 ≤ B) (hx : ∀ l, |basis.repr (N.log x) l| ≤ B) :
    height k basis H (fun _ => x) ≤ B := by
  apply coeffHeight_le.mpr
  refine ⟨hB, fun j _ l => ?_⟩
  have hp : logPolynomial basis LinearMap.id (fun _ => x) l =
      C (basis.repr (N.log x) l) := by
    apply polynomialOf_eq
    intro t
    simp
  rw [hp, coeff_C]
  split
  · subst j
    simpa using hx l
  · simp [hB.trans' zero_le_one]

private theorem base_factorization (k d : ℕ) :
    ∃ P : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (basis : Module.Basis (Fin d) ℝ N.Algebra) (A U : ℝ),
      GridDSpec.ControlledModel X Λ basis A → A ≤ U →
      ∀ x : N.G, ∃ e z : N.G, z ∈ Λ ∧ x = e * z ∧
        ∀ l, |basis.repr (N.log e) l| ≤ U ^ P := by
  obtain ⟨B₀, hBox⟩ := Grids.fundamentalBox.{u,v} k k
  refine ⟨(d + 4) * ((d + 2) ^ (3 * B₀)) + d + 1, ?_⟩
  intro N X Λ basis A U hmodel hAU x
  have hU : 2 ≤ U := hmodel.1.trans hAU
  have hU₁ : 1 ≤ U := by linarith
  obtain ⟨B, hChange, _, hB⟩ := hmodel.2.2.2.2.2.1
  obtain ⟨L, _⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  let M := ⌈U⌉₊
  have hM : 1 ≤ M := by
    have h := Nat.le_ceil U
    by_contra! hn
    have : M = 0 := by omega
    have hh : U ≤ (M : ℝ) := h
    rw [this] at hh
    norm_num at hh
    linarith
  have hMle : (M : ℝ) ≤ U ^ 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ U by linarith)
    dsimp [M]
    nlinarith
  have hMbound : A ≤ (M : ℝ) := hAU.trans (Nat.le_ceil U)
  obtain ⟨_, hsize, _⟩ := hBox N d M X B (lowerCentral_trivial L) hM (fun i j l => by
    obtain ⟨q, hq, hr⟩ := hB i j l
    exact ⟨q, hq, hr.trans hMbound⟩)
  obtain ⟨e, ⟨he, hex⟩, _⟩ := HaarBox.uniqueRepresentatives B
    (QuotientGroup.mk x : X.Quotient)
  have hz : e⁻¹ * x ∈ X.lattice := QuotientGroup.eq.mp hex
  refine ⟨e, e⁻¹ * x, hmodel.2.2.1 hz, by group, ?_⟩
  have hbudget : (GridsSpec.budget d M B₀ : ℝ) ≤ U ^ ((d + 4) * ((d + 2) ^ (3 * B₀))) := by
    unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
    push_cast
    rw [pow_mul U (d + 4), show ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) by push_cast; rfl]
    apply pow_le_pow_left₀ (by positivity)
    rw [show d + 4 = (d + 2) + 2 by omega, pow_add]
    gcongr
    exact nat_le_base_pow hU (d + 2)
  have he' := (hsize e he).1.trans hbudget
  intro l
  conv_lhs => rw [← B.basis.sum_repr (N.log e)]
  simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : Fin d, |B.basis.repr (N.log e) i * basis.repr (B.basis i) l|
      ≤ ∑ _i : Fin d, U ^ ((d + 4) * ((d + 2) ^ (3 * B₀))) * U := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        gcongr
        · have hcoord : |B.basis.repr (N.log e) i| ≤ ‖ChartSpec.logCoords B.basis e‖ := by
            simpa [ChartSpec.logCoords, Real.norm_eq_abs] using
              norm_le_pi_norm (ChartSpec.logCoords B.basis e) i
          exact hcoord.trans he'
        · obtain ⟨q, hq, hqh⟩ := hChange i l
          rw [← hq]
          have hq₁ : |(q : ℝ)| ≤ |(q.num : ℝ)| := by
            rw [Rat.cast_def, abs_div, abs_of_nonneg (by positivity : 0 ≤ (q.den : ℝ))]
            apply div_le_self (abs_nonneg _)
            exact_mod_cast q.den_pos
          refine hq₁.trans ?_
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact ((show (q.num.natAbs : ℝ) ≤ rationalHeight q by
            exact_mod_cast (le_max_left q.num.natAbs q.den)).trans hqh).trans hAU
    _ ≤ U ^ ((d + 4) * ((d + 2) ^ (3 * B₀)) + d + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (d + 4) * ((d + 2) ^ (3 * B₀)) + d + 1 =
        d + ((d + 4) * ((d + 2) ^ (3 * B₀))) + 1 by omega, pow_succ, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_right (nat_le_base_pow hU d) (by positivity)

private theorem quotient_log (F : FilteredLieGroup N k) (j : ℕ)
    (I : LieIdeal ℝ N.Algebra) (hI : (I : Set N.Algebra) = F.lieLayer j) :
    letI : (F.layer j).Normal := layer_normal F j
    ∀ x y : N.G, QuotientGroup.mk' (F.layer j) x = QuotientGroup.mk' (F.layer j) y ↔
      I.mkQ (N.log x) = I.mkQ (N.log y) := by
  let : (F.layer j).Normal := layer_normal F j
  have himage : (F.layer j : Set N.G) = N.exp '' (I : Set N.Algebra) := by
    ext x
    rw [hI]
    change x ∈ F.layer j ↔ ∃ z, N.exp z ∈ F.layer j ∧ N.exp z = x
    exact ⟨fun hx => ⟨N.log x, by rwa [(Bch.diffeomorphism N).2.1],
      (Bch.diffeomorphism N).2.1 x⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩
  obtain ⟨e, he, _⟩ := Bch.quotient N I (F.layer j) himage
  intro x y
  change (QuotientGroup.mk x : N.G ⧸ F.layer j) = QuotientGroup.mk y ↔ _
  let : TopologicalSpace (N.Algebra ⧸ I) :=
    inferInstanceAs (TopologicalSpace (N.Algebra ⧸ I.toSubmodule))
  rw [← he x, ← he y]
  exact e.injective.eq_iff.symm

private theorem projected_height (F : FilteredLieGroup N k)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (I : LieIdeal ℝ N.Algebra)
    {e : ℕ} (c : Module.Basis (Fin e) ℝ (N.Algebra ⧸ I)) (ι : Fin e ↪ Fin d)
    (hc : ∀ x l, c.repr (I.mkQ x) l = basis.repr x (ι l))
    (E R : ℝ → N.G) (hE : F.IsAdapted E)
    (hq : ∀ t, I.mkQ (N.log (R t)) = I.mkQ (N.log (E t)⁻¹))
    (H M : ℝ) (hM : height k basis H E ≤ M) :
    coefficientHeight k H (logPolynomial c I.mkQ R) ≤ M := by
  have hp (l : Fin e) :
      logPolynomial c I.mkQ R l = -(logPolynomial basis LinearMap.id E (ι l)) := by
    apply polynomialOf_eq
    intro t
    rw [eval_neg, (logPolynomial_spec F basis LinearMap.id E hE (ι l)).2,
      LinearMap.id_apply, hq t, hc, log_inv, map_neg, Finsupp.neg_apply]
  obtain ⟨hM₁, hMc⟩ := coeffHeight_le.mp hM
  apply coeffHeight_le.mpr
  refine ⟨hM₁, fun j hj l => ?_⟩
  simpa only [hp, coeff_neg, neg_mul, abs_neg] using hMc j hj (ι l)

private theorem comparison_constants (X : FilteredNilmanifold N k) (Λ : Subgroup N.G)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (A : ℝ)
    (hmodel : GridDSpec.ControlledModel X Λ basis A) (j m : ℕ) (hm : 0 < m)
    (E R f : ℝ → N.G) (a b H M : ℝ)
    (hE : X.IsAdapted E) (hR : X.OnGrid (m : ℝ) Λ R)
    (hM : height k basis H E ≤ M)
    (hH : A * (k.factorial : ℝ) * (m : ℝ) * M < H)
    (hf : ∀ t, f t ∈ X.layer j) (hf₀ : f 0 = 1)
    (heq : ∀ t, f (a * t) = E t * f (b * t) * R t) :
    ∃ lambda₀ : N.G, lambda₀ ∈ Λ ∧ E 0 * lambda₀ = 1 ∧ lambda₀⁻¹ * R 0 = 1 ∧
      (∀ t, E t * lambda₀ ∈ X.layer j) ∧ (∀ t, lambda₀⁻¹ * R t ∈ X.layer j) := by
  let F := X.toFilteredLieGroup
  obtain ⟨b₀, _, hb₀, _, hGrid⟩ := Coef.filtrationGrid X Λ basis A hmodel
  obtain ⟨I, e, c, ι, hI, hc, hGrid⟩ := hGrid j
  let : (F.layer j).Normal := layer_normal F j
  let q := QuotientGroup.mk' (F.layer j)
  have he (t : ℝ) : q (R t) = q ((E t)⁻¹) := by
    have ha : q (f (a * t)) = 1 := (QuotientGroup.eq_one_iff _).2 (hf _)
    have hb : q (f (b * t)) = 1 := (QuotientGroup.eq_one_iff _).2 (hf _)
    rw [heq t, map_mul, map_mul, hb, mul_one] at ha
    rw [map_inv]
    calc
      q (R t) = (q (E t))⁻¹ * (q (E t) * q (R t)) := by group
      _ = (q (E t))⁻¹ := by rw [ha, mul_one]
  have hproj := projected_height F basis I c ι hc E R hE
    (fun t => (quotient_log F j I hI _ _).1 (he t)) H M hM
  have hMpos : 0 ≤ M := zero_le_one.trans (coeffHeight_le.mp hM).1
  have hthreshold : ((b₀ * k.factorial * m : ℕ) : ℝ) * M < H := by
    push_cast
    exact lt_of_le_of_lt (by gcongr) hH
  have hconst (t : ℝ) : q (R t) = q (R 0) :=
    (quotient_log F j I hI _ _).2 ((hGrid m R hm hR).2 H M hproj hthreshold t)
  have hz : R 0 ∈ Λ := by simpa using hR.2 0
  have hzero : E 0 * R 0 = 1 := by simpa [hf₀] using (heq 0).symm
  refine ⟨R 0, hz, hzero, inv_mul_cancel _, fun t => ?_, fun t => ?_⟩
  · apply (QuotientGroup.eq_one_iff (N := F.layer j) _).1
    change q (E t * R 0) = 1
    rw [map_mul, ← hconst t, he t, map_inv, mul_inv_cancel]
  · apply (QuotientGroup.eq_one_iff (N := F.layer j) _).1
    change q ((R 0)⁻¹ * R t) = 1
    rw [map_mul, map_inv, hconst t, inv_mul_cancel]

private theorem layer_addition (F : FilteredLieGroup N k) (L : LieFiltration N k)
    (hL : ∀ j, (L.layer j : Set N.Algebra) = F.lieLayer j)
    (j : ℕ) (x y : N.G) (hy : y ∈ F.layer j) :
    N.log (x * y) - (N.log x + N.log y) ∈ L.layer (j + 1) := by
  have h := log_mul_truncate L j x y 0 (by
    simpa using (log_mem_layer F L hL j y).2 hy)
  simpa [(ExpDerivative.exponential N).1.1] using h

private theorem layer_conjugation (F : FilteredLieGroup N k) (L : LieFiltration N k)
    (hL : ∀ j, (L.layer j : Set N.Algebra) = F.lieLayer j)
    (j : ℕ) (lambda₀ x : N.G) (hx : x ∈ F.layer j) :
    (lambda₀ * x * lambda₀⁻¹ ∈ F.layer j) ∧
      N.log (lambda₀ * x * lambda₀⁻¹) - N.log x ∈ L.layer (j + 1) := by
  let : (F.layer j).Normal := layer_normal F j
  have hct : (lambda₀ * x * lambda₀⁻¹) * x⁻¹ ∈ F.layer (j + 1) := by
    change ⁅lambda₀, x⁆ ∈ _
    have htop : lambda₀ ∈ F.layer 1 := by rw [F.layer_one]; trivial
    simpa [Nat.add_comm 1 j] using F.commutator_le 1 j
      (Subgroup.commutator_mem_commutator htop hx)
  let I : LieIdeal ℝ N.Algebra :=
    { (L.layer (j + 1)).toSubmodule with
      lie_mem := fun {x y} hy => by
        have hx : x ∈ L.layer 0 := L.layer_zero.symm ▸ LieSubalgebra.mem_top x
        simpa using L.bracket_mem 0 (j + 1) hx hy }
  let : (F.layer (j + 1)).Normal := layer_normal F (j + 1)
  refine ⟨Subgroup.Normal.conj_mem ‹(F.layer j).Normal› x hx lambda₀, ?_⟩
  change N.log (lambda₀ * x * lambda₀⁻¹) - N.log x ∈ I.toSubmodule
  apply (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp
  change I.mkQ (N.log (lambda₀ * x * lambda₀⁻¹) - N.log x) = 0
  rw [map_sub, sub_eq_zero]
  apply (quotient_log F (j + 1) I (hL _) _ _).mp
  exact QuotientGroup.eq_iff_div_mem.mpr (by simpa [div_eq_mul_inv] using hct)

private def dilationGap (a b i : ℕ) : ℤ :=
  if i = 0 then 1 else (a : ℤ) ^ i - (b : ℤ) ^ i

private theorem dilationGap_ne (a b : ℕ) (hab : a ≠ b) (i : ℕ) :
    dilationGap a b i ≠ 0 := by
  by_cases hi : i = 0
  · simp [dilationGap, hi]
  · rw [dilationGap, ite_eq_right hi, sub_ne_zero]
    intro h
    have hab' : a ^ i = b ^ i := by exact_mod_cast h
    exact hab ((Nat.pow_left_injective hi) hab')

private def splitPolynomial (F : FilteredLieGroup N k) (a b : ℕ)
    (p : F.AdaptedPolynomial) : F.AdaptedPolynomial :=
  ⟨fun i => ((dilationGap a b i : ℝ)⁻¹) • p.coefficient i,
    fun i => by
      classical
      obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
      rw [← (hL i).1]
      apply (L.layer i).smul_mem
      rw [show (p.coefficient i ∈ L.layer i) ↔ p.coefficient i ∈ F.lieLayer i from
        Set.ext_iff.mp (hL i).1 _]
      exact p.mem_layer i⟩

private theorem split_coeff (F : FilteredLieGroup N k) (a b : ℕ)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (p : F.AdaptedPolynomial)
    (i : Fin (k + 1)) (l : Fin d) :
    (logPolynomial basis LinearMap.id (splitPolynomial F a b p).eval l).coeff i =
      (logPolynomial basis LinearMap.id p.eval l).coeff i / (dilationGap a b i : ℝ) := by
  rw [log_coords_coeff, log_coords_coeff]
  simp [splitPolynomial, div_eq_mul_inv, mul_comm]

private theorem split_height (F : FilteredLieGroup N k) (a b : ℕ) (hab : a ≠ b)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (p : F.AdaptedPolynomial) (H B : ℝ)
    (hp : height k basis H p.eval ≤ B) :
    height k basis H (splitPolynomial F a b p).eval ≤ B := by
  obtain ⟨hB, hc⟩ := coeffHeight_le.mp hp
  apply coeffHeight_le.mpr
  refine ⟨hB, fun i hi l => ?_⟩
  let j : Fin (k + 1) := ⟨i, by omega⟩
  change |(logPolynomial basis LinearMap.id (splitPolynomial F a b p).eval l).coeff j *
    H ^ i| ≤ B
  rw [split_coeff, div_mul_eq_mul_div, abs_div]
  refine (div_le_self (abs_nonneg _) ?_).trans (hc i hi l)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (dilationGap_ne a b hab i)

private theorem split_at_zero (F : FilteredLieGroup N k) (a b : ℕ)
    (p : F.AdaptedPolynomial) (hp : p.eval 0 = 1) :
    (splitPolynomial F a b p).eval 0 = 1 := by
  have h (q : F.AdaptedPolynomial) : q.eval 0 = N.exp (q.coefficient 0) := by
    unfold FilteredLieGroup.AdaptedPolynomial.eval
    congr 1
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp
    · intro i _ hi
      simp [zero_pow (show (i : ℕ) ≠ 0 from fun he => hi (Fin.ext he))]
    · simp
  rw [h] at hp ⊢
  simpa [splitPolynomial, dilationGap] using hp

private theorem split_in_layer (F : FilteredLieGroup N k)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (hb : ChartSpec.RespectsFiltration basis F)
    (L : LieFiltration N k) (hL : ∀ j, (L.layer j : Set N.Algebra) = F.lieLayer j)
    (a b j : ℕ) (p : F.AdaptedPolynomial) (hp : ∀ t, p.eval t ∈ F.layer j) :
    ∀ t, (splitPolynomial F a b p).eval t ∈ F.layer j := by
  intro t
  change ∑ i : Fin (k + 1), t ^ (i : ℕ) • (splitPolynomial F a b p).coefficient i ∈
    F.lieLayer j
  rw [← hL]
  apply (L.layer j).toSubmodule.sum_mem
  intro i _
  exact (L.layer j).smul_mem _ ((L.layer j).smul_mem _
    (coefficients_mem_layer basis F L hL hb j p hp i))

private theorem split_grid (F : FilteredLieGroup N k)
    (Λ : Subgroup N.G) (basis : Module.Basis (Fin d) ℝ N.Algebra)
    (a b m outer inner : ℕ) (hab : a ≠ b) (hm : 0 < m)
    (hg : GridsSpec.HasLogarithmicGrids basis Λ outer inner)
    (p : F.AdaptedPolynomial) (hp : p.eval 0 = 1)
    (hcoef : GridCoefficientBounds k outer m (logPolynomial basis LinearMap.id p.eval)) :
    let P := ∏ i : Fin (k + 1), (dilationGap a b i).natAbs
    let m' := inner * outer * k.factorial * m * P
    0 < m' ∧ m ∣ m' ∧ F.OnGrid (m' : ℝ) Λ (splitPolynomial F a b p).eval := by
  classical
  dsimp only
  let P := ∏ i : Fin (k + 1), (dilationGap a b i).natAbs
  let m' := inner * outer * k.factorial * m * P
  have hdvd (i : Fin (k + 1)) : dilationGap a b i ∣ (P : ℤ) :=
    Int.dvd_natCast.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hP : 0 < P := Finset.prod_pos fun i _ =>
    Int.natAbs_pos.mpr (dilationGap_ne a b hab i)
  change 0 < m' ∧ m ∣ m' ∧ F.OnGrid (m' : ℝ) Λ _
  have hiPos := hg.2.1
  have hoPos := hg.1
  refine ⟨by dsimp [m']; positivity, ⟨inner * outer * k.factorial * P, by dsimp [m']; ring⟩,
    ⟨⟨_, rfl⟩, ?_⟩⟩
  intro n
  let t : ℝ := (m' : ℝ) * (n : ℝ)
  let s := splitPolynomial F a b p
  have hlog (l : Fin d) : ∃ z : ℤ, basis.repr (N.log (s.eval t)) l = (inner : ℝ) * (z : ℝ) := by
    have he := (logPolynomial_spec F basis LinearMap.id s.eval ⟨s, rfl⟩ l).2 t
    rw [LinearMap.id_apply] at he
    rw [← he]
    rw [log_coords_sum, eval_finsetSum]
    simp only [eval_monomial]
    have hterm (i : Fin (k + 1)) : ∃ z : ℤ,
        basis.repr (s.coefficient i) l * t ^ (i : ℕ) = (inner : ℝ) * (z : ℝ) := by
      obtain ⟨z, hz⟩ := hcoef.1 i (Nat.le_of_lt_succ i.isLt) l
      rw [log_coords_coeff] at hz
      by_cases hi : i = 0
      · refine ⟨0, ?_⟩
        have h0 := split_at_zero F a b p hp
        have h0' := congrArg (fun x => basis.repr (N.log x) l) h0
        simp only [log_one, map_zero, Finsupp.zero_apply] at h0'
        subst i
        have hs0 : N.log (s.eval 0) = s.coefficient 0 := by
          rw [FilteredLieGroup.AdaptedPolynomial.eval, (Bch.diffeomorphism N).1]
          rw [Finset.sum_eq_single (0 : Fin (k + 1))]
          · simp
          · intro j _ hj
            simp [zero_pow (show (j : ℕ) ≠ 0 from fun he => hj (Fin.ext he))]
          · simp
        simpa [← hs0] using h0'
      · obtain ⟨r, hr⟩ := hdvd i
        have hi' : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun he => hi (Fin.ext he)
        let w : ℤ := (inner : ℤ) * outer * k.factorial * (P : ℤ) * n
        refine ⟨z * (r * n * w ^ ((i : ℕ) - 1)), ?_⟩
        have hG : (dilationGap a b i : ℝ) ≠ 0 := by
          exact_mod_cast dilationGap_ne a b hab i
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        have hoR : (outer : ℝ) ≠ 0 := by exact_mod_cast hg.1.ne'
        have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
        have hw : t = (m : ℝ) * (w : ℝ) := by
          dsimp [t, m', w]
          push_cast
          ring
        have hw' : (w : ℝ) = (inner : ℝ) * outer * k.factorial *
            ((dilationGap a b i : ℝ) * (r : ℝ)) * (n : ℝ) := by
          dsimp [w]
          rw [hr]
          push_cast
          ring
        have hz' : basis.repr (p.coefficient i) l =
            (z : ℝ) / ((outer : ℝ) * k.factorial * (m : ℝ) ^ (i : ℕ)) := by
          apply (eq_div_iff (by positivity)).2
          push_cast at hz
          rw [mul_comm]
          exact hz
        change basis.repr (((dilationGap a b i : ℝ)⁻¹) • p.coefficient i) l * _ = _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hz', hw, mul_pow,
          show (w : ℝ) ^ (i : ℕ) = (w : ℝ) ^ ((i : ℕ) - 1) * (w : ℝ) by
            rw [← pow_succ, Nat.sub_add_cancel hi']]
        nth_rw 2 [hw']
        push_cast
        field_simp
    choose z hz using hterm
    exact ⟨∑ i, z i, by simp only [hz, Int.cast_sum, Finset.mul_sum]⟩
  choose z hz using hlog
  have hcoords : N.log (s.eval t) =
      ChartSpec.fromCoords basis (fun l => (inner : ℝ) * (z l : ℝ)) := by
    apply basis.equivFun.injective
    ext l
    rw [show ChartSpec.fromCoords basis (fun l => (inner : ℝ) * (z l : ℝ)) =
      basis.equivFun.symm (fun l => (inner : ℝ) * (z l : ℝ)) by
        rw [Module.Basis.equivFun_symm_apply]
        rfl, LinearEquiv.apply_symm_apply]
    exact hz l
  rw [show (m' : ℝ) * (n : ℝ) = t from rfl, ← (Bch.diffeomorphism N).2.1 (s.eval t), hcoords]
  exact hg.2.2.1 z

private theorem raise_layer (F : FilteredLieGroup N k)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (hb : ChartSpec.RespectsFiltration basis F)
    (L : LieFiltration N k) (hL : ∀ j, (L.layer j : Set N.Algebra) = F.lieLayer j)
    (a b j : ℕ) (hab : a ≠ b) (lambda₀ : N.G)
    (f E R : F.AdaptedPolynomial)
    (hf : ∀ t, f.eval t ∈ F.layer j)
    (hR : ∀ t, R.eval t ∈ F.layer j)
    (hf₀ : f.eval 0 = 1) (hE₀ : E.eval 0 = 1) (hR₀ : R.eval 0 = 1)
    (heq : ∀ t, f.eval ((a : ℝ) * t) =
      E.eval t * (lambda₀ * f.eval ((b : ℝ) * t) * lambda₀⁻¹) * R.eval t) :
    ∀ t, ((splitPolynomial F a b E).eval t)⁻¹ * f.eval t *
      ((splitPolynomial F a b R).eval t)⁻¹ ∈ F.layer (j + 1) := by
  classical
  let A := splitPolynomial F a b E
  let B := splitPolynomial F a b R
  intro t
  apply (log_mem_layer F L hL _ _).1
  rw [← basis.sum_repr (N.log ((A.eval t)⁻¹ * f.eval t * (B.eval t)⁻¹))]
  apply (L.layer (j + 1)).toSubmodule.sum_mem
  intro l _
  by_cases hl : basis l ∈ L.layer (j + 1)
  · exact (L.layer (j + 1)).smul_mem _ hl
  · have hzero {x : N.Algebra} (hx : x ∈ L.layer (j + 1)) : basis.repr x l = 0 :=
      repr_zero_outside F L basis hL hb hx hl
    let D (x : N.G) := basis.repr (N.log x) l
    have hadd (x y : N.G) (hy : y ∈ F.layer j) : D (x * y) = D x + D y := by
      have hz := hzero (layer_addition F L hL j x y hy)
      simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at hz
      exact sub_eq_zero.mp hz
    have hinv (x : N.G) : D x⁻¹ = -D x := by
      simp [D, log_inv]
    have he (s : ℝ) : D (f.eval ((a : ℝ) * s)) - D (f.eval ((b : ℝ) * s)) =
        D (E.eval s) + D (R.eval s) := by
      obtain ⟨hcm, hcl⟩ := layer_conjugation F L hL j lambda₀ _ (hf _)
      have hz := hzero hcl
      simp only [map_sub, Finsupp.sub_apply] at hz
      rw [heq s, hadd _ _ (hR s), hadd _ _ hcm]
      change basis.repr (N.log (lambda₀ * f.eval ((b : ℝ) * s) * lambda₀⁻¹)) l -
        D (f.eval ((b : ℝ) * s)) = 0 at hz
      change D (lambda₀ * f.eval ((b : ℝ) * s) * lambda₀⁻¹) - D (f.eval ((b : ℝ) * s)) = 0 at hz
      linarith
    let p (x : F.AdaptedPolynomial) := logPolynomial basis LinearMap.id x.eval l
    have hEval (x : F.AdaptedPolynomial) (s : ℝ) : (p x).eval s = D (x.eval s) :=
      (logPolynomial_spec F basis LinearMap.id x.eval ⟨x, rfl⟩ l).2 s
    have hp : (p f).comp (C (a : ℝ) * X) - (p f).comp (C (b : ℝ) * X) = p E + p R := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.infinite_univ.mono
      intro s _
      simp only [eval_sub, eval_add, eval_comp, eval_mul, eval_C, eval_X, hEval]
      exact he s
    have hc (i : ℕ) :
        (p f).coeff i * (a : ℝ) ^ i - (p f).coeff i * (b : ℝ) ^ i =
          (p E).coeff i + (p R).coeff i := by
      simpa only [coeff_sub, coeff_add, coeff_scale] using
        congrArg (fun q : ℝ[X] => q.coeff i) hp
    have hs : p f = p A + p B := by
      ext i
      rw [coeff_add]
      by_cases hii : i ≤ k
      · let ii : Fin (k + 1) := ⟨i, by omega⟩
        change (p f).coeff ii = (p A).coeff ii + (p B).coeff ii
        have hsplit (q : F.AdaptedPolynomial) :
            (p (splitPolynomial F a b q)).coeff ii =
              (p q).coeff ii / (dilationGap a b i : ℝ) :=
          split_coeff F a b basis q ii l
        rw [hsplit E, hsplit R]
        by_cases hi : i = 0
        · subst i
          change (p f).coeff 0 = (p E).coeff 0 / _ + (p R).coeff 0 / _
          simp only [coeff_zero_eq_eval_zero, hEval, hf₀, hE₀, hR₀, D, log_one,
            map_zero, Finsupp.zero_apply, zero_div, add_zero]
        · have hG : (dilationGap a b i : ℝ) ≠ 0 := by
            exact_mod_cast dilationGap_ne a b hab i
          rw [← add_div, eq_div_iff hG]
          simpa [dilationGap, hi, mul_sub] using hc i
      · have hz (q : F.AdaptedPolynomial) : (p q).coeff i = 0 :=
          coeff_eq_zero_of_natDegree_lt
            ((logPolynomial_spec F basis LinearMap.id q.eval ⟨q, rfl⟩ l).1.trans_lt
              (Nat.lt_of_not_ge hii))
        simp only [hz, add_zero]
    have heval := congrArg (fun q : ℝ[X] => q.eval t) hs
    simp only [eval_add, hEval] at heval
    have hB := split_in_layer F basis hb L hL a b j R hR t
    have hfinal : D ((A.eval t)⁻¹ * f.eval t * (B.eval t)⁻¹) = 0 := by
      rw [hadd _ _ ((F.layer j).inv_mem hB), hadd _ _ (hf t), hinv, hinv]
      linarith
    change D ((A.eval t)⁻¹ * f.eval t * (B.eval t)⁻¹) • basis l ∈ _
    rw [hfinal, zero_smul]
    exact (L.layer (j + 1)).zero_mem

private theorem pow_bound {U : ℝ} (hU : 2 ≤ U) {r s : ℕ} (hrs : r ≤ s) :
    U ^ r ≤ U ^ s := pow_le_pow_right₀ (by linarith) hrs

private theorem height_mul (k d : ℕ) :
    ∃ Q : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (basis : Module.Basis (Fin d) ℝ N.Algebra)
      (A U H : ℝ), GridDSpec.ControlledModel X Λ basis A → A ≤ U → 0 < H →
      ∀ (f g : ℝ → N.G) (r s : ℕ), X.IsAdapted f → X.IsAdapted g →
        height k basis H f ≤ U ^ r → height k basis H g ≤ U ^ s →
        height k basis H (f * g) ≤ U ^ ((r + s + 3) * Q) := by
  obtain ⟨Q, hQ⟩ := Coef.product.{u,v} k d
  refine ⟨Q, ?_⟩
  intro N X Λ basis A U H hmodel hAU hH f g r s hf hg hfr hgs
  have hU := hmodel.1.trans hAU
  let fs : Fin 2 → ℝ → N.G := ![f, g]
  have hs₀ (i : Fin 2) : X.IsAdapted (fs i) := by
    fin_cases i
    · exact hf
    · exact hg
  let hsup := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(0 : Fin 2)⟩)
    (fun i => height k basis H (fs i))
  have hsup' : hsup ≤ U ^ (r + s) := by
    apply Finset.sup'_le
    intro i _
    fin_cases i
    · exact hfr.trans (pow_bound hU (Nat.le_add_right r s))
    · exact hgs.trans (pow_bound hU (Nat.le_add_left s r))
  have h := hQ X Λ basis A H hmodel hH 2 (by decide) fs hs₀
  have he : (fun t => (List.ofFn fun i => fs i t).prod) = f * g := by
    funext t
    simp [fs, List.ofFn_succ]
  rw [he] at h
  change height k basis H (f * g) ≤ (2 * A * (2 : ℕ) * hsup) ^ Q at h
  have hsup₀ : 0 ≤ hsup := by
    dsimp [hsup]
    exact zero_le_one.trans
      (((coeffHeight_le.mp (le_refl (height k basis H (fs 0)))).1).trans
        (Finset.le_sup' (fun i : Fin 2 => height k basis H (fs i)) (Finset.mem_univ (0 : Fin 2))))
  have hA₀ : 0 ≤ A := by linarith [hmodel.1]
  refine h.trans ?_
  rw [pow_mul, pow_add, show U ^ (3 : ℕ) = U * U * U by ring]
  apply pow_le_pow_left₀
  · positivity
  · have h4 : (2 : ℝ) * A * 2 ≤ U * U * U := by
      nlinarith [mul_nonneg (show 0 ≤ U by linarith) (show 0 ≤ U * U - 4 by nlinarith)]
    push_cast
    rw [mul_comm (U ^ (r + s))]
    exact mul_le_mul h4 hsup' hsup₀ (by positivity)

private theorem zero_height (F : FilteredLieGroup N k)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (E : ℝ → N.G)
    (hE : F.IsAdapted E) (H M : ℝ) (hM : height k basis H E ≤ M) :
    height k basis H (fun _ => (E 0)⁻¹) ≤ M := by
  obtain ⟨hM₁, hc⟩ := coeffHeight_le.mp hM
  apply const_height basis H M _ hM₁
  intro l
  have h := hc 0 (Nat.zero_le _) l
  rw [coeff_zero_eq_eval_zero, (logPolynomial_spec F basis LinearMap.id E hE l).2,
    LinearMap.id_apply, pow_zero, mul_one] at h
  simpa [log_inv] using h

private theorem grid_growth (k : ℕ) (U : ℝ) (hU : 2 ≤ U) (a b m outer inner : ℕ)
    (ha : (a : ℝ) ≤ U) (hb : (b : ℝ) ≤ U)
    (ho : (outer : ℝ) ≤ U) (hi : (inner : ℝ) ≤ U) (s : ℕ) (hm : (m : ℝ) ≤ U ^ s) :
    ((inner * outer * k.factorial * m * ∏ i : Fin (k + 1), (dilationGap a b i).natAbs : ℕ) : ℝ)
      ≤ U ^ (2 + k.factorial + s + (k + 1) * (k + 1)) := by
  have hP : (∏ i : Fin (k + 1), ((dilationGap a b i).natAbs : ℝ)) ≤
      U ^ ((k + 1) * (k + 1)) := by
    calc
      _ ≤ ∏ _i : Fin (k + 1), U ^ (k + 1) := ?_
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    rw [Nat.cast_natAbs, Int.cast_abs]
    by_cases hz : (i : ℕ) = 0
    · simp [dilationGap, hz]
      exact one_le_pow₀ (by linarith)
    · have h₁ : (a : ℝ) ^ (i : ℕ) ≤ U ^ k :=
        (pow_le_pow_left₀ (by positivity) ha _).trans
          (pow_bound hU (Nat.le_of_lt_succ i.isLt))
      have h₂ : (b : ℝ) ^ (i : ℕ) ≤ U ^ k :=
        (pow_le_pow_left₀ (by positivity) hb _).trans
          (pow_bound hU (Nat.le_of_lt_succ i.isLt))
      simp only [dilationGap, ite_eq_right hz, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ (a : ℝ) ^ (i : ℕ)),
        abs_of_nonneg (by positivity : 0 ≤ (b : ℝ) ^ (i : ℕ)), pow_succ]
      nlinarith [mul_nonneg (show 0 ≤ U ^ k by positivity) (show 0 ≤ U - 2 by linarith)]
  push_cast
  rw [pow_add, pow_add, pow_add, pow_two]
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hi ho (by positivity) (by linarith))
    (nat_le_base_pow hU k.factorial) (by positivity) (by positivity)) hm (by positivity)
      (by positivity)) hP (by positivity) (by positivity)

private theorem grid_multiple (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (m s : ℕ) (hms : m ∣ s) (f : ℝ → N.G) (hf : F.OnGrid (m : ℝ) Λ f) :
    F.OnGrid (s : ℝ) Λ f := by
  obtain ⟨q, rfl⟩ := hms
  refine ⟨hf.1, fun n => ?_⟩
  simpa [mul_assoc] using hf.2 ((q : ℤ) * n)

private theorem grid_dilate (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (m a : ℕ) (f : ℝ → N.G) (hf : F.OnGrid (m : ℝ) Λ f) :
    F.OnGrid (m : ℝ) Λ (fun t => f ((a : ℝ) * t)) := by
  refine ⟨by simpa using Word.affine N k F (a : ℝ) 0 f hf.1, fun n => ?_⟩
  convert hf.2 ((a : ℤ) * n) using 2
  push_cast
  ring

private structure ComparisonStage (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (U H : ℝ)
    (a b : ℕ) (g : ℝ → N.G) (j r : ℕ) where
  T : ℝ → N.G
  f : ℝ → N.G
  Z : ℝ → N.G
  E : ℝ → N.G
  R : ℝ → N.G
  m : ℕ
  T_adapted : F.IsAdapted T
  f_adapted : F.IsAdapted f
  Z_grid : F.OnGrid (m : ℝ) Λ Z
  E_adapted : F.IsAdapted E
  R_grid : F.OnGrid (m : ℝ) Λ R
  m_pos : 0 < m
  m_bound : (m : ℝ) ≤ U ^ r
  T_bound : height k basis H T ≤ U ^ r
  E_bound : height k basis H E ≤ U ^ r
  f_mem : ∀ t, f t ∈ F.layer j
  f_zero : f 0 = 1
  factor : ∀ t, g t = T t * f t * Z t
  compare : ∀ t, f ((a : ℝ) * t) = E t * f ((b : ℝ) * t) * R t

private theorem grid_mul (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (m : ℕ) (x y : ℝ → N.G) (hx : F.OnGrid (m : ℝ) Λ x) (hy : F.OnGrid (m : ℝ) Λ y) :
    F.OnGrid (m : ℝ) Λ (x * y) :=
  ⟨(Word.adaptedGroup N k F).2.1 _ _ hx.1 hy.1, fun n => Λ.mul_mem (hx.2 n) (hy.2 n)⟩

private theorem grid_inv (F : FilteredLieGroup N k) (Λ : Subgroup N.G)
    (m : ℕ) (x : ℝ → N.G) (hx : F.OnGrid (m : ℝ) Λ x) :
    F.OnGrid (m : ℝ) Λ x⁻¹ :=
  ⟨(Word.adaptedGroup N k F).2.2 _ hx.1, fun n => Λ.inv_mem (hx.2 n)⟩

private theorem height_dilate {U H : ℝ} (F : FilteredLieGroup N k)
    (basis : Module.Basis (Fin d) ℝ N.Algebra) (hU : 2 ≤ U) (hH : 0 < H)
    (a r : ℕ) (ha : (a : ℝ) ≤ U) (f : ℝ → N.G) (hf : F.IsAdapted f)
    (h : height k basis H f ≤ U ^ r) :
    height k basis H (fun t => f ((a : ℝ) * t)) ≤ U ^ (k + r) := by
  refine (Coef.dilation F basis H (a : ℝ) f hH hf).trans ?_
  rw [pow_add, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ))]
  have hmax : max 1 (a : ℝ) ≤ U := max_le (by linarith) ha
  exact mul_le_mul (pow_le_pow_left₀ (le_max_left 1 (a : ℝ) |>.trans' zero_le_one)
    hmax k) h (zero_le_one.trans (coeffHeight_le.mp (le_refl _)).1) (by positivity)

private theorem initial_stage (k d : ℕ) :
    ∃ r : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (basis : Module.Basis (Fin d) ℝ N.Algebra) (A U H : ℝ)
      (a b m : ℕ) (g E R : ℝ → N.G),
      GridDSpec.ControlledModel X Λ basis A → A ≤ U → 0 < H →
      X.IsAdapted g → X.IsAdapted E → height k basis H E ≤ U →
      0 < m → (m : ℝ) ≤ U → X.OnGrid (m : ℝ) Λ R →
      (∀ t : ℝ, g ((a : ℝ) * t) = E t * g ((b : ℝ) * t) * R t) →
      Nonempty (ComparisonStage X.toFilteredLieGroup Λ basis U H a b g 1 r) := by
  obtain ⟨P, hP⟩ := base_factorization.{u,v} k d
  obtain ⟨Q, hQ⟩ := height_mul.{u,v} k d
  let rE := ((P + 1 + 3) * Q + P + 3) * Q
  refine ⟨max (max P 1) rE, ?_⟩
  intro N X Λ basis A U H a b m g E R hmodel hAU hH hg hE hEm hm hmb hR heq
  let F := X.toFilteredLieGroup
  have hU := hmodel.1.trans hAU
  have mul_ad := (Word.adaptedGroup N k F).2.1
  obtain ⟨e, z, hz, hzero, he⟩ := hP X Λ basis A U hmodel hAU (g 0)
  let T : ℝ → N.G := fun _ => e
  let Z : ℝ → N.G := fun _ => z
  let f : ℝ → N.G := T⁻¹ * g * Z⁻¹
  let E' : ℝ → N.G := T⁻¹ * E * T
  let R' : ℝ → N.G := Z * R * Z⁻¹
  have hTa : F.IsAdapted T := const_adapted F e
  have hTi : F.IsAdapted T⁻¹ := const_adapted F e⁻¹
  have hTb : height k basis H T ≤ U ^ P :=
    const_height basis H _ _ (one_le_pow₀ (by linarith)) he
  have hTib : height k basis H T⁻¹ ≤ U ^ P := by
    rw [Coef.inverse F basis H T hH hTa]
    exact hTb
  have hZ : F.OnGrid (m : ℝ) Λ Z := ⟨const_adapted F z, fun _ => hz⟩
  have hZi := grid_inv F Λ m Z hZ
  have hE'm : height k basis H E' ≤ U ^ rE :=
    hQ X Λ basis A U H hmodel hAU hH _ _ _ _ (mul_ad _ _ hTi hE) hTa
      (hQ X Λ basis A U H hmodel hAU hH _ _ P 1 hTi hE hTib (by simpa using hEm)) hTb
  refine ⟨⟨T, f, Z, E', R', m, hTa, mul_ad _ _ (mul_ad _ _ hTi hg) hZi.1, hZ,
    mul_ad _ _ (mul_ad _ _ hTi hE) hTa, grid_mul F Λ m _ _ (grid_mul F Λ m _ _ hZ hR) hZi,
    hm, hmb.trans (by simpa using pow_bound hU (show 1 ≤ max (max P 1) rE by omega)),
    hTb.trans (pow_bound hU (by omega)), hE'm.trans (pow_bound hU (by omega)),
    fun t => ?_, ?_, ?_, ?_⟩⟩
  · rw [F.layer_one]
    trivial
  · change e⁻¹ * g 0 * z⁻¹ = 1
    rw [hzero]
    group
  · intro t
    change g t = e * (e⁻¹ * g t * z⁻¹) * z
    group
  · intro t
    change e⁻¹ * g ((a : ℝ) * t) * z⁻¹ =
      (e⁻¹ * E t * e) * (e⁻¹ * g ((b : ℝ) * t) * z⁻¹) * (z * R t * z⁻¹)
    rw [heq]
    group

/-- Keep the comparison for the new residual by dilating the two corrections.
The same power bound controls both heights and the sampling integer. -/
private theorem advance_stage (k d r : ℕ) :
    ∃ C s : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (basis : Module.Basis (Fin d) ℝ N.Algebra) (A U H : ℝ)
      (a b : ℕ) (g : ℝ → N.G) (j : ℕ),
      GridDSpec.ControlledModel X Λ basis A → A ≤ U → U ^ C ≤ H →
      a ≠ b → (a : ℝ) ≤ U → (b : ℝ) ≤ U →
      ComparisonStage X.toFilteredLieGroup Λ basis U H a b g j r →
      Nonempty (ComparisonStage X.toFilteredLieGroup Λ basis U H a b g (j + 1) s) := by
  obtain ⟨Q, hQ⟩ := height_mul.{u,v} k d
  let c := 1 + k.factorial + r + r
  let p := (r + r + 3) * Q
  let t := (r + p + 3) * Q
  let e := (((k + p + r + 3) * Q) + (k + p) + 3) * Q
  let w := 2 + k.factorial + r + (k + 1) * (k + 1)
  refine ⟨c + 1, max w (max t e), ?_⟩
  intro N X Λ basis A U H a b g j hmodel hAU hH hab ha hb S
  let F := X.toFilteredLieGroup
  have hU := hmodel.1.trans hAU
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH
  have mul_ad := (Word.adaptedGroup N k F).2.1
  have inv_ad := (Word.adaptedGroup N k F).2.2
  have dil_ad (a : ℕ) (f : ℝ → N.G) (hf : F.IsAdapted f) :
      F.IsAdapted (fun t => f ((a : ℝ) * t)) := by
    simpa using Word.affine N k F (a : ℝ) 0 f hf
  have hthreshold : A * (k.factorial : ℝ) * (S.m : ℝ) * U ^ r < H := by
    apply lt_of_lt_of_le _ hH
    have hle : A * (k.factorial : ℝ) * (S.m : ℝ) * U ^ r ≤ U ^ c := by
      dsimp [c]
      rw [pow_add, pow_add, pow_add, pow_one]
      gcongr
      · exact nat_le_base_pow hU k.factorial
      · exact S.m_bound
    exact hle.trans_lt (by rw [pow_succ]; nlinarith [show 0 < U ^ c by positivity])
  obtain ⟨lambda₀, hl, he0, hr0, _, hr⟩ := comparison_constants X Λ basis A hmodel j
    S.m S.m_pos S.E S.R S.f (a : ℝ) (b : ℝ) H (U ^ r) S.E_adapted S.R_grid S.E_bound
      hthreshold S.f_mem S.f_zero S.compare
  let l : ℝ → N.G := fun _ => lambda₀
  have hlA : F.IsAdapted l := const_adapted F lambda₀
  have hlG : F.OnGrid (S.m : ℝ) Λ l := ⟨hlA, fun _ => hl⟩
  have hliG := grid_inv F Λ S.m l hlG
  have hlB : height k basis H l ≤ U ^ r := by
    have heqi : lambda₀ = (S.E 0)⁻¹ := eq_inv_of_mul_eq_one_right he0
    simpa only [l, heqi] using zero_height F basis S.E S.E_adapted H _ S.E_bound
  obtain ⟨f, hf⟩ := S.f_adapted
  obtain ⟨E, hE⟩ := mul_ad _ _ S.E_adapted hlA
  have hEr : height k basis H (S.E * l) ≤ U ^ p :=
    hQ X Λ basis A U H hmodel hAU hHpos _ _ r r S.E_adapted hlA S.E_bound hlB
  have hRgrid := grid_mul F Λ S.m _ _ hliG S.R_grid
  obtain ⟨R, hR⟩ := hRgrid.1
  let a₁ := (splitPolynomial F a b E).eval
  let b₁ := (splitPolynomial F a b R).eval
  have ha₁ : F.IsAdapted a₁ := ⟨_, rfl⟩
  have hb₁ : F.IsAdapted b₁ := ⟨_, rfl⟩
  have hEr' : height k basis H E.eval ≤ U ^ p := hE.symm ▸ hEr
  have ha₁b : height k basis H a₁ ≤ U ^ p := split_height F a b hab basis E H _ hEr'
  have hf0 : f.eval 0 = 1 := by rw [hf]; exact S.f_zero
  have hE0 : E.eval 0 = 1 := by rw [hE]; exact he0
  have hR0 : R.eval 0 = 1 := by rw [hR]; exact hr0
  obtain ⟨outer, inner, ho, hi, hgrid⟩ := hmodel.2.2.2.2.2.2.2.1
  have hcoef : GridCoefficientBounds k outer S.m (logPolynomial basis LinearMap.id R.eval) := by
    exact (projectedGrid F Λ basis LinearMap.id hgrid.1 (ambientOuter hgrid)
      S.m R.eval S.m_pos (hR.symm ▸ hRgrid)).1
  let m' := inner * outer * k.factorial * S.m * ∏ i : Fin (k + 1), (dilationGap a b i).natAbs
  obtain ⟨hm', hdiv, hbg⟩ := split_grid F Λ basis a b S.m outer inner hab S.m_pos hgrid R hR0 hcoef
  have hm'b : (m' : ℝ) ≤ U ^ w :=
    grid_growth k U hU a b S.m outer inner ha hb (ho.trans hAU) (hi.trans hAU) r S.m_bound
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N k F
  have hraise := raise_layer F basis hmodel.2.2.2.1 L (fun i => (hL i).1) a b j hab lambda₀⁻¹
    f E R (fun t => by rw [hf]; exact S.f_mem t)
    (fun t => by rw [hR]; exact hr t) hf0 hE0 hR0 (by
      intro t
      rw [hf, hE, hR, S.compare]
      simp only [Pi.mul_apply, Pi.inv_apply, l, inv_inv]
      group)
  let aD (n : ℕ) := fun t => a₁ ((n : ℝ) * t)
  let bD (n : ℕ) := fun t => b₁ ((n : ℝ) * t)
  let T' := S.T * a₁
  let f' := a₁⁻¹ * S.f * b₁⁻¹
  let Z' := b₁ * S.Z
  let E' := (aD a)⁻¹ * S.E * aD b
  let R' := bD b * S.R * (bD a)⁻¹
  have hT'b : height k basis H T' ≤ U ^ t :=
    hQ X Λ basis A U H hmodel hAU hHpos _ _ r p S.T_adapted ha₁ S.T_bound ha₁b
  have haDb (n : ℕ) (hn : (n : ℝ) ≤ U) : height k basis H (aD n) ≤ U ^ (k + p) :=
    height_dilate F basis hU hHpos n p hn a₁ ha₁ ha₁b
  have haDib : height k basis H (aD a)⁻¹ ≤ U ^ (k + p) := by
    rw [Coef.inverse F basis H _ hHpos (dil_ad a a₁ ha₁)]
    exact haDb a ha
  have hE'a : F.IsAdapted ((aD a)⁻¹ * S.E) :=
    mul_ad _ _ (inv_ad _ (dil_ad a a₁ ha₁)) S.E_adapted
  have hE'b : height k basis H E' ≤ U ^ e :=
    hQ X Λ basis A U H hmodel hAU hHpos _ _ _ _ hE'a (dil_ad b a₁ ha₁)
      (hQ X Λ basis A U H hmodel hAU hHpos _ _ _ _ (inv_ad _ (dil_ad a a₁ ha₁))
        S.E_adapted haDib S.E_bound) (haDb b hb)
  refine ⟨⟨T', f', Z', E', R', m', mul_ad _ _ S.T_adapted ha₁,
    mul_ad _ _ (mul_ad _ _ (inv_ad _ ha₁) S.f_adapted) (inv_ad _ hb₁),
    grid_mul F Λ m' _ _ hbg (grid_multiple F Λ S.m m' hdiv _ S.Z_grid),
    mul_ad _ _ hE'a (dil_ad b a₁ ha₁),
    grid_mul F Λ m' _ _ (grid_mul F Λ m' _ _ (grid_dilate F Λ m' b b₁ hbg)
      (grid_multiple F Λ S.m m' hdiv _ S.R_grid))
      (grid_inv F Λ m' _ (grid_dilate F Λ m' a b₁ hbg)),
    hm', hm'b.trans (pow_bound hU (by omega)), hT'b.trans (pow_bound hU (by omega)),
    hE'b.trans (pow_bound hU (by omega)), ?_, ?_, ?_, ?_⟩⟩
  · intro t
    change (a₁ t)⁻¹ * S.f t * (b₁ t)⁻¹ ∈ F.layer (j + 1)
    rw [← hf]
    exact hraise t
  · change (a₁ 0)⁻¹ * S.f 0 * (b₁ 0)⁻¹ = 1
    have ha0 : a₁ 0 = 1 := split_at_zero F a b E hE0
    have hb0 : b₁ 0 = 1 := split_at_zero F a b R hR0
    simp [S.f_zero, ha0, hb0]
  · intro t
    rw [S.factor t]
    change _ = (S.T t * a₁ t) * ((a₁ t)⁻¹ * S.f t * (b₁ t)⁻¹) * (b₁ t * S.Z t)
    group
  · intro t
    change (aD a t)⁻¹ * S.f ((a : ℝ) * t) * (bD a t)⁻¹ =
      ((aD a t)⁻¹ * S.E t * aD b t) *
        ((aD b t)⁻¹ * S.f ((b : ℝ) * t) * (bD b t)⁻¹) *
        (bD b t * S.R t * (bD a t)⁻¹)
    rw [S.compare]
    group

private theorem stage_bounds (k d j : ℕ) :
    ∃ C r : ℕ, ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (basis : Module.Basis (Fin d) ℝ N.Algebra) (A U H : ℝ)
      (a b m : ℕ) (g E R : ℝ → N.G),
      GridDSpec.ControlledModel X Λ basis A → A ≤ U → U ^ C ≤ H →
      a ≠ b → (a : ℝ) ≤ U → (b : ℝ) ≤ U →
      X.IsAdapted g → X.IsAdapted E → height k basis H E ≤ U →
      0 < m → (m : ℝ) ≤ U → X.OnGrid (m : ℝ) Λ R →
      (∀ t : ℝ, g ((a : ℝ) * t) = E t * g ((b : ℝ) * t) * R t) →
      Nonempty (ComparisonStage X.toFilteredLieGroup Λ basis U H a b g (j + 1) r) := by
  induction j with
  | zero =>
    obtain ⟨r, h⟩ := initial_stage.{u,v} k d
    refine ⟨0, r, ?_⟩
    intro N X Λ basis A U H a b m g E R hmodel hAU hH _ _ _ hg hE hEm hm hmb hR heq
    rw [pow_zero] at hH
    exact h X Λ basis A U H a b m g E R hmodel hAU (zero_lt_one.trans_le hH)
      hg hE hEm hm hmb hR heq
  | succ j ih =>
    obtain ⟨C, r, h⟩ := ih
    obtain ⟨C', s, h'⟩ := advance_stage.{u,v} k d r
    refine ⟨max C C', s, ?_⟩
    intro N X Λ basis A U H a b m g E R hmodel hAU hH hab ha hb hg hE hEm hm hmb hR heq
    have hU := hmodel.1.trans hAU
    obtain ⟨S⟩ := h X Λ basis A U H a b m g E R hmodel hAU
      ((pow_bound hU (le_max_left C C')).trans hH) hab ha hb hg hE hEm hm hmb hR heq
    exact h' X Λ basis A U H a b g (j + 1) hmodel hAU
      ((pow_bound hU (le_max_right C C')).trans hH) hab ha hb S

theorem selfComparison : SelfComparisonSpec.statement.{u,v} := by
  intro k d
  obtain ⟨C, r, h⟩ := stage_bounds.{u,v} k d k
  refine ⟨C, r, ?_⟩
  intro N X Λ basis A U H a b m g E R hmodel _ hAU hH _ _ hab ha hb hm hmb hg hE hEm hR heq
  obtain ⟨S⟩ := h X Λ basis A U H a b m g E R hmodel hAU hH hab ha hb hg hE hEm hm hmb hR heq
  refine ⟨S.T, S.Z, S.m, S.T_adapted, S.T_bound, S.m_pos, S.m_bound, S.Z_grid, fun t => ?_⟩
  have hf := S.f_mem t
  rw [X.toFilteredLieGroup.trivial (k + 1) (by omega), Subgroup.mem_bot] at hf
  rw [S.factor t, hf, mul_one]

end

end LocalUniformity.SelfComparison
