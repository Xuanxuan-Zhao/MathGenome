import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComplexClosed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCFFactors
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SignTests
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TraceBlocks
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open Polynomial
open Specs.JointGeometry.GEO13_RCF (imaginaryPolynomial)
open scoped BigOperators

noncomputable section

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

local notation "J" => algebraMap R (AdjoinI R)

open private imaginaryPolynomial_monic imaginaryPolynomial_natDegree
  adjoinI_exists_coordinates adjoinI_coordinates_zero
  shiftedSquare_monic shiftedSquare_natDegree irreducible_linear_or_quadratic
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCFFactors

theorem adjoinI_trace_coordinates (c d : R) :
    Algebra.trace R (AdjoinI R) (J c + J d * i R) = 2 * c := by
  let p := imaginaryPolynomial R
  have hm : p.Monic := imaginaryPolynomial_monic
  have hi : Algebra.trace R (AdjoinI R) (i R) = 0 := by
    change Algebra.trace R (AdjoinRoot p) (AdjoinRoot.powerBasis hm.ne_zero).gen = 0
    rw [PowerBasis.trace_gen_eq_nextCoeff_minpoly,
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]
    simp [p, imaginaryPolynomial, Polynomial.nextCoeff, coeff_add, coeff_one]
  rw [map_add, ← Algebra.smul_def, map_smul, hi, smul_zero, add_zero,
    Algebra.trace_algebraMap]
  change Module.finrank R (R[X] ⧸ Ideal.span {p}) • c = _
  rw [finrank_quotient_span_eq_natDegree, imaginaryPolynomial_natDegree, two_nsmul, two_mul]

theorem adjoinI_trace_block (c d : R) :
    let w := J c + J d * i R
    Algebra.trace R (AdjoinI R) w = 2 * c ∧
    Algebra.trace R (AdjoinI R) (w * i R) = -2 * d ∧
    Algebra.trace R (AdjoinI R) (w * i R * i R) = -2 * c := by
  dsimp only
  have h : (J c + J d * i R) * i R = J (-d) + J c * i R := by
    rw [add_mul, mul_assoc, ← pow_two, i_sq, mul_neg_one, map_neg, add_comm]
  have h₂ : (J (-d) + J c * i R) * i R = J (-c) + J (-d) * i R := by
    simp only [add_mul, mul_assoc, ← pow_two, i_sq, mul_neg_one, map_neg]
    rw [add_comm]
  refine ⟨adjoinI_trace_coordinates c d, ?_, ?_⟩
  · rw [h, adjoinI_trace_coordinates]
    ring
  · rw [h, h₂, adjoinI_trace_coordinates]
    ring

private def quadratic (a b : R) : R[X] := (X - C a) ^ 2 + C (b ^ 2)

private theorem quadratic_irreducible (a b : R) (hb : b ≠ 0) :
    Irreducible (quadratic a b) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · change ((X - C a) ^ 2 + C (b ^ 2)).natDegree ∈ Finset.Icc 1 3
    rw [shiftedSquare_natDegree]
    decide
  · intro x hx
    have h : 0 < (x - a) ^ 2 + b ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
    exact h.ne' (by simpa [IsRoot, quadratic] using hx)

private theorem quadratic_eval₂ (a b : R) (z : AdjoinI R) :
    (quadratic a b).eval₂ J z =
      (z - (J a + J b * i R)) * (z - (J a - J b * i R)) := by
  simp only [quadratic, eval₂_add, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_pow]
  linear_combination (J b) ^ 2 * i_sq R

private theorem quadratic_dvd_iff (P : R[X]) (a b : R) (hb : b ≠ 0) :
    quadratic a b ∣ P ↔ P.eval₂ J (J a + J b * i R) = 0 := by
  have hz : (quadratic a b).aeval (J a + J b * i R) = 0 := by
    rw [aeval_def, quadratic_eval₂, sub_self, zero_mul]
  exact ((quadratic_irreducible a b hb).dvd_iff_aeval_eq_zero hz).symm

private theorem adjoinI_coordinates_injective :
    Function.Injective (fun z : R × R => J z.1 + J z.2 * i R) := by
  intro ⟨a, b⟩ ⟨c, d⟩ h
  change J a + J b * i R = J c + J d * i R at h
  have h₀ : J (a - c) + J (b - d) * i R = 0 := by
    rw [map_sub, map_sub]
    linear_combination h
  obtain ⟨ha, hb⟩ := adjoinI_coordinates_zero h₀
  exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)

private theorem quadratic_injective_positive {a b c d : R} (hb : 0 < b) (hd : 0 < d)
    (h : quadratic a b = quadratic c d) : (a, b) = (c, d) := by
  have hz : (quadratic c d).eval₂ J (J a + J b * i R) = 0 := by
    rw [← h, quadratic_eval₂, sub_self, zero_mul]
  rw [quadratic_eval₂, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_add_neg,
    ← neg_mul, ← map_neg] at hz
  rcases hz with hz | hz
  · exact adjoinI_coordinates_injective hz
  · have hp : (a, b) = (c, -d) := adjoinI_coordinates_injective hz
    have hn := congrArg Prod.snd hp
    change b = -d at hn
    linarith

private theorem trace_function_algebra {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [Fintype ι] (f : ι → A) :
    Algebra.trace K (ι → A) f = ∑ j, Algebra.trace K A (f j) := by
  classical
  let M : ι → Type _ := fun _ => A
  let ins (j : ι) := LinearMap.single K M j
  let proj (j : ι) := LinearMap.proj (R := K) (φ := M) j
  let mul (j : ι) := Algebra.lmul K A (f j)
  -- Multiplication is the sum of the endomorphisms supported on one coordinate.
  have hl : Algebra.lmul K (ι → A) f =
      ∑ j, (ins j).comp ((mul j).comp (proj j)) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    change (fun j => f j * x j) = ∑ j, Pi.single j (f j * x j)
    exact (LinearMap.sum_single_apply M (fun j => f j * x j)).symm
  simp only [Algebra.trace_apply, hl, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  dsimp only [ins, proj]
  rw [LinearMap.proj_comp_single_same, LinearMap.comp_id]

open scoped Function in
private theorem interpolate_polynomial {K ι : Type*} [Field K] [Fintype ι]
    (q : ι → K[X]) (hc : Pairwise (IsCoprime on q)) (F : ι → K[X]) :
    ∃ G : K[X], ∀ j, q j ∣ G - F j := by
  let I : ι → Ideal K[X] := fun j => Ideal.span {q j}
  have hI : Pairwise (IsCoprime on I) :=
    fun j k h => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc h)
  obtain ⟨G₀, hG₀⟩ := Ideal.quotientInfToPiQuotient_surj hI
    (fun j => Ideal.Quotient.mk (I j) (F j))
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective G₀
  refine ⟨G, fun j => ?_⟩
  have h := congrFun hG₀ j
  rw [Ideal.quotientInfToPiQuotient_mk', Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    Ideal.mem_span_singleton] at h
  exact h

open scoped Function in
theorem weightedTraceForm_blocks :
    Specs.JointGeometry.GEO13_TraceBlocks.traceBlocksStatement := by
  intro R _ _ _ _ P hP hsf _
  classical
  let jR := algebraMap R (AdjoinI R)
  let : IsAlgClosed (AdjoinI R) := algClosedAdjoinIOfRealClosed R
  let s := P.roots.toFinset
  have hs (a : R) : a ∈ s ↔ P.IsRoot a := Multiset.mem_toFinset.trans (mem_roots hP.ne_zero)
  let t₀ : Set (R × R) := {z | 0 < z.2 ∧ P.eval₂ jR (jR z.1 + jR z.2 * i R) = 0}
  have ht₀ : t₀.Finite := by
    let T : Finset (AdjoinI R) := P.aroots (AdjoinI R) |>.toFinset
    apply (T.finite_toSet).of_injOn (f := fun z : R × R => jR z.1 + jR z.2 * i R) _
      adjoinI_coordinates_injective.injOn
    intro z hz
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hP.ne_zero, by simpa only [aeval_def] using hz.2⟩)
  let t := ht₀.toFinset
  have ht (a b : R) : (a, b) ∈ t ↔ 0 < b ∧ P.eval₂ jR (jR a + jR b * i R) = 0 :=
    Set.Finite.mem_toFinset ht₀
  let q : (s ⊕ t) → R[X] := Sum.elim (fun a => X - C a.val)
    (fun z => quadratic z.val.1 z.val.2)
  let nf := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  have hn {p : R[X]} : p ∈ nf ↔ Irreducible p ∧ p.Monic ∧ p ∣ P :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hP.ne_zero)
  have lin_dvd (a : R) (F : R[X]) : X - C a ∣ F ↔ F.eval a = 0 := dvd_iff_isRoot
  have htdvd (z : t) : quadratic z.val.1 z.val.2 ∣ P := by
    have hz := (ht _ _).mp z.property
    exact (quadratic_dvd_iff P _ _ hz.1.ne').mpr hz.2
  -- Label each normalized factor by its real root or its upper-half-plane root.
  have hqMem (j : s ⊕ t) : q j ∈ nf := by
    cases j with
    | inl a =>
      exact hn.mpr ⟨irreducible_X_sub_C _, monic_X_sub_C _,
        (lin_dvd _ _).mpr ((hs _).mp a.property)⟩
    | inr z =>
      exact hn.mpr ⟨quadratic_irreducible _ _ ((ht _ _).mp z.property).1.ne',
        shiftedSquare_monic _ _, htdvd z⟩
  have hqInj : Function.Injective q := by
    intro j k h
    cases j with
    | inl a =>
      cases k with
      | inl b =>
        have h₀ := congrArg (fun F : R[X] => F.coeff 0) h
        change (X - C a.val : R[X]).coeff 0 = (X - C b.val : R[X]).coeff 0 at h₀
        simp at h₀
        exact congrArg Sum.inl h₀
      | inr z =>
        have h₀ := congrArg natDegree h
        change (X - C a.val : R[X]).natDegree = (quadratic z.val.1 z.val.2).natDegree at h₀
        rw [natDegree_X_sub_C, quadratic, shiftedSquare_natDegree] at h₀
        omega
    | inr z =>
      cases k with
      | inl a =>
        have h₀ := congrArg natDegree h.symm
        change (X - C a.val : R[X]).natDegree = (quadratic z.val.1 z.val.2).natDegree at h₀
        rw [natDegree_X_sub_C, quadratic, shiftedSquare_natDegree] at h₀
        omega
      | inr w =>
        exact congrArg Sum.inr (Subtype.ext (quadratic_injective_positive
          ((ht _ _).mp z.property).1 ((ht _ _).mp w.property).1 h))
  have hqSurj (p : nf) : ∃ j, q j = p.val := by
    obtain ⟨hi, hm, hd⟩ := hn.mp p.property
    rcases irreducible_linear_or_quadratic hm hi with h | h
    · obtain ⟨a, ha⟩ := h
      exact ⟨Sum.inl ⟨a, (hs _).mpr ((lin_dvd _ _).mp (ha ▸ hd))⟩, ha.symm⟩
    · obtain ⟨a, b, hb, he⟩ := h
      have he' : p.val = quadratic a |b| := by rwa [quadratic, sq_abs]
      have hb' : 0 < |b| := abs_pos.mpr hb
      have hz := (quadratic_dvd_iff P a |b| hb'.ne').mp (he' ▸ hd)
      exact ⟨Sum.inr ⟨(a, |b|), (ht _ _).mpr ⟨hb', hz⟩⟩, he'.symm⟩
  let eqv : (s ⊕ t) ≃ nf := Equiv.ofBijective (fun j => ⟨q j, hqMem j⟩)
    ⟨fun _ _ h => hqInj (congrArg Subtype.val h), fun p => by
      obtain ⟨j, hj⟩ := hqSurj p
      exact ⟨j, Subtype.ext hj⟩⟩
  have hprod : (∏ j, q j) = P := by
    calc
      (∏ j, q j) = ∏ p : nf, p.val := Fintype.prod_equiv eqv _ _ (fun _ => rfl)
      _ = (UniqueFactorizationMonoid.normalizedFactors P).prod := by
        refine (Finset.prod_coe_sort (s := nf) (f := id)).trans ?_
        have hnodup :=
          (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP.ne_zero).mp hsf
        rw [← Finset.prod_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
      _ = P := by
        simpa [hP.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors P
  have hcop : Pairwise (IsCoprime on q) := by
    intro j k hjk
    obtain ⟨hj, hmj, _⟩ := hn.mp (hqMem j)
    obtain ⟨hk, hmk, _⟩ := hn.mp (hqMem k)
    refine (hj.isCoprime_or_dvd (q k)).resolve_right fun h => hjk (hqInj ?_)
    exact eq_of_monic_of_associated hmj hmk (associated_of_dvd_dvd h (hj.dvd_symm hk h))
  have hReal (a : s) : P.eval₂ (Algebra.ofId R R) a.val = 0 := by
    simpa using (hs _).mp a.property
  have hComplex (z : t) : P.eval₂ (Algebra.ofId R (AdjoinI R))
      (jR z.val.1 + jR z.val.2 * i R) = 0 := ((ht _ _).mp z.property).2
  let f := (AlgHom.pi fun a : s => AdjoinRoot.liftAlgHom P (Algebra.ofId R R) a.val (hReal a)).prod
    (AlgHom.pi fun z : t => AdjoinRoot.liftAlgHom P (Algebra.ofId R (AdjoinI R))
      (jR z.val.1 + jR z.val.2 * i R) (hComplex z))
  have hf₁ (F : R[X]) (a : s) : (f (AdjoinRoot.mk P F)).1 a = F.eval a.val := by
    change F.eval₂ (Algebra.ofId R R) a.val = _
    simp
  have hf₂ (F : R[X]) (z : t) : (f (AdjoinRoot.mk P F)).2 z =
      F.eval₂ jR (jR z.val.1 + jR z.val.2 * i R) := rfl
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨G, rfl⟩ := AdjoinRoot.mk_surjective y
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [Ideal.mem_span_singleton, ← hprod]
    refine Fintype.prod_dvd_of_coprime hcop fun j => ?_
    cases j with
    | inl a =>
      have h := congrFun (congrArg Prod.fst hxy) a
      rw [hf₁, hf₁] at h
      exact (lin_dvd _ _).mpr (by rw [eval_sub, h, sub_self])
    | inr z =>
      have h := congrFun (congrArg Prod.snd hxy) z
      rw [hf₂, hf₂] at h
      exact (quadratic_dvd_iff _ _ _ ((ht _ _).mp z.property).1.ne').mpr
        (by rw [eval₂_sub, h, sub_self])
  -- Choose one polynomial for each desired coordinate and interpolate all of them.
  have hf_surj : Function.Surjective f := by
    intro y
    have heval (z : t) : ∃ F : R[X], F.eval₂ jR (jR z.val.1 + jR z.val.2 * i R) = y.2 z := by
      obtain ⟨a, b, hb⟩ := adjoinI_exists_coordinates (y.2 z)
      have hv := ((ht _ _).mp z.property).1.ne'
      let d := b / z.val.2
      have hd : d * z.val.2 = b := div_mul_cancel₀ _ hv
      refine ⟨C (a - d * z.val.1) + C d * X, ?_⟩
      simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, hb]
      rw [jR.map_sub, jR.map_mul, mul_add, ← mul_assoc (jR d) (jR z.val.2),
        ← jR.map_mul d z.val.2, hd]
      ring
    choose F hF using heval
    obtain ⟨G, hG⟩ := interpolate_polynomial q hcop (Sum.elim (fun a => C (y.1 a)) F)
    refine ⟨AdjoinRoot.mk P G, Prod.ext (funext fun a => ?_) (funext fun z => ?_)⟩
    · have hh := (lin_dvd a.val _).mp (hG (Sum.inl a))
      change (G - C (y.1 a)).eval a.val = 0 at hh
      rw [eval_sub, eval_C, sub_eq_zero] at hh
      exact (hf₁ _ _).trans hh
    · have hh := (quadratic_dvd_iff _ _ _ ((ht _ _).mp z.property).1.ne').mp (hG (Sum.inr z))
      change (G - F z).eval₂ jR (jR z.val.1 + jR z.val.2 * i R) = 0 at hh
      rw [eval₂_sub, sub_eq_zero] at hh
      exact (hf₂ _ _).trans (hh.trans (hF z))
  let e := AlgEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨s, t, e, hs, ht, ?_, hf₁, hf₂, ?_⟩
  · intro a b hab
    apply eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (htdvd ⟨(a, b), hab⟩)
    rw [quadratic_eval₂, sub_self, mul_zero]
  · intro H x y
    let : FiniteDimensional R (AdjoinI R) :=
      (imaginaryPolynomial_monic (R := R)).finite_adjoinRoot
    rw [weightedTraceForm_apply, ← Algebra.trace_apply,
      ← Algebra.trace_eq_of_algEquiv e (AdjoinRoot.mk P H * x * y),
      map_mul e, map_mul e]
    simp only [Algebra.trace_prod_apply, trace_function_algebra, Prod.fst_mul, Prod.snd_mul,
      Pi.mul_apply, Algebra.trace_self_apply]
    rfl

end

end JointGeometry.GEO13
