import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PrimitiveForms
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs

open scoped BigOperators

namespace OrdinaryV89

noncomputable section

namespace PrimitiveForms

abbrev AffineForm.content := OrdinaryV89.AffineForm.content
abbrev AffineForm.IsPrimitive := OrdinaryV89.AffineForm.IsPrimitive
abbrev AffineForm.primitivePart := OrdinaryV89.AffineForm.primitivePart
abbrev AffineForm.scale := OrdinaryV89.AffineForm.scale
abbrev primitiveGroups := @OrdinaryV89.primitiveGroups
abbrev ClassicalFactor := OrdinaryV89.ClassicalFactor
abbrev ClassicalFactor.sequence := OrdinaryV89.ClassicalFactor.sequence
abbrev groupedExponent := @OrdinaryV89.groupedExponent
abbrev moebiusGroups := @OrdinaryV89.moebiusGroups
abbrev contentCoefficient := @OrdinaryV89.contentCoefficient
abbrev contentWeight := @OrdinaryV89.contentWeight

end PrimitiveForms

theorem AffineForm.content_pos : PrimitiveFormsSpec.contentPosStatement := by
  intro L
  exact Int.gcd_pos_of_ne_zero_left _ (Int.ofNat_ne_zero.mpr L.a_pos.ne')

theorem AffineForm.scale_eval : PrimitiveFormsSpec.scaleEvalStatement := by
  intro P d hd n
  simp only [AffineForm.scale, AffineForm.eval, Nat.cast_mul]
  ring

private theorem affineForm_eq {L M : AffineForm} (ha : L.a = M.a) (hc : L.c = M.c) :
    L = M := by
  cases L
  cases M
  cases ha
  cases hc
  rfl

theorem AffineForm.primitive_decomposition : PrimitiveFormsSpec.primitiveDecompositionStatement := by
  intro L
  constructor
  · change Int.gcd (↑(L.a / L.content)) (L.c / (L.content : ℤ)) = 1
    rw [Int.natCast_ediv]
    exact Int.gcd_ediv_gcd_ediv_gcd (AffineForm.content_pos L)
  · refine ⟨AffineForm.content_pos L, affineForm_eq ?_ ?_⟩
    · change L.content * (L.a / L.content) = L.a
      exact Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _))
    · change (L.content : ℤ) * (L.c / (L.content : ℤ)) = L.c
      exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

theorem AffineForm.primitive_decomposition_unique :
    PrimitiveFormsSpec.primitiveDecompositionUniqueStatement := by
  intro L P d hd hp he
  have hd' : d = L.content := by
    rw [← he]
    change d = Int.gcd (↑(d * P.a)) ((d : ℤ) * P.c)
    rw [Int.natCast_mul, Int.gcd_mul_left, Int.natAbs_natCast]
    change d = d * P.content
    simp [show P.content = 1 from hp]
  refine ⟨hd', affineForm_eq ?_ ?_⟩
  · change P.a = L.a / L.content
    have ha : d * P.a = L.a := congrArg AffineForm.a he
    rw [← ha, ← hd', Nat.mul_div_cancel_left _ hd]
  · change P.c = L.c / (L.content : ℤ)
    have hc : (d : ℤ) * P.c = L.c := congrArg AffineForm.c he
    rw [← hc, ← hd', Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr hd.ne')]

private theorem ratio_scale (P : AffineForm) (d : ℕ) (hd : 0 < d) :
    (P.scale d hd).ratio = P.ratio := by
  have h : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [AffineForm.ratio, AffineForm.scale, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  exact mul_div_mul_left _ _ h

private theorem ratio_primitivePart (L : AffineForm) : L.primitivePart.ratio = L.ratio := by
  obtain ⟨hd, he⟩ := (AffineForm.primitive_decomposition L).2
  exact (ratio_scale _ _ hd).symm.trans (congrArg AffineForm.ratio he)

private theorem primitive_eq_of_ratio_eq {P Q : AffineForm} (hp : P.IsPrimitive)
    (hq : Q.IsPrimitive) (h : P.ratio = Q.ratio) : P = Q := by
  have hpq : P.c * (Q.a : ℤ) = Q.c * (P.a : ℤ) := by
    have hnP : (P.a : ℚ) ≠ 0 := by exact_mod_cast P.a_pos.ne'
    have hnQ : (Q.a : ℚ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
    exact_mod_cast (div_eq_div_iff hnP hnQ).mp h
  have hc := congrArg₂ Int.gcd (mul_comm (P.a : ℤ) (Q.a : ℤ)) hpq
  rw [Int.gcd_mul_right, Int.gcd_mul_right, Int.natAbs_natCast, Int.natAbs_natCast] at hc
  change P.content * Q.a = Q.content * P.a at hc
  have ha : P.a = Q.a := by
    simpa [show P.content = 1 from hp, show Q.content = 1 from hq] using hc.symm
  refine affineForm_eq ha ?_
  rw [← ha] at hpq
  exact mul_right_cancel₀ (Int.ofNat_ne_zero.mpr P.a_pos.ne') hpq

theorem AffineForm.same_primitivePart_iff : PrimitiveFormsSpec.samePrimitivePartIffStatement := by
  intro L M
  rw [← ratio_primitivePart L, ← ratio_primitivePart M]
  exact ⟨congrArg AffineForm.ratio,
    primitive_eq_of_ratio_eq (AffineForm.primitive_decomposition L).1
      (AffineForm.primitive_decomposition M).1⟩

theorem primitiveGroups_properties : PrimitiveFormsSpec.primitiveGroupsStatement := by
  classical
  intro k L
  have hprim : ∀ P ∈ primitiveGroups L, P.IsPrimitive := by
    intro P hP
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    exact (AffineForm.primitive_decomposition (L i)).1
  refine ⟨fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hprim, ?_⟩
  intro P hP Q hQ he
  exact primitive_eq_of_ratio_eq (hprim P hP) (hprim Q hQ) he

theorem positive_affine_arguments : PrimitiveFormsSpec.positiveAffineArgumentsStatement := by
  intro k L n hn i
  have hsup : (L i).c.natAbs ≤ Finset.univ.sup (fun j => (L j).c.natAbs) :=
    Finset.le_sup (f := fun j => (L j).c.natAbs) (Finset.mem_univ i)
  have habs : (L i).c.natAbs < n := by omega
  have hbound : -(↑(L i).c.natAbs : ℤ) ≤ (L i).c := by
    have h := Int.le_natAbs (a := -(L i).c)
    rw [Int.natAbs_neg] at h
    omega
  have ha : (1 : ℤ) ≤ ((L i).a : ℤ) := by exact_mod_cast (L i).a_pos
  have hmul : (n : ℤ) ≤ ((L i).a : ℤ) * n := by
    simpa using mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg n)
  unfold AffineForm.eval
  omega

theorem moebius_mul_indicator : PrimitiveFormsSpec.moebiusMulIndicatorStatement := by
  intro d m hd hm
  by_cases h : d.Coprime m
  · simp [h, moebius_multiplicative.2 d m hd hm h]
  · have hs : ¬ Squarefree (d * m) := fun hs => h (Nat.coprime_of_squarefree_mul hs)
    simp [h, moebius_piecewise (d * m) (Nat.mul_pos hd hm), hs]

theorem contentWeight_period : PrimitiveFormsSpec.contentWeightPeriodStatement := by
  intro k L f D hD n
  unfold contentWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  let P := (L i).primitivePart
  have hd : ((L i).content : ℤ) ∣ (P.a : ℤ) * (D : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hD i)) _
  have he : P.eval (n + (D : ℤ)) = P.eval n + (P.a : ℤ) * (D : ℤ) := by
    unfold AffineForm.eval
    ring
  change (if Int.gcd ((L i).content : ℤ) (P.eval (n + (D : ℤ))) = 1 then (1 : ℂ) else 0) =
    (if Int.gcd ((L i).content : ℤ) (P.eval n) = 1 then 1 else 0)
  rw [he, Int.gcd_add_right_right_of_dvd _ hd]

theorem contentWeight_boundedPeriodic : PrimitiveFormsSpec.contentWeightBoundedPeriodicStatement := by
  intro k L f
  constructor
  · refine ⟨1, zero_le_one, fun n _ => ?_⟩
    unfold contentWeight
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    split <;> simp
  · let D : ℕ := ∏ i, (L i).content
    refine ⟨D, Finset.prod_pos (fun i _ => AffineForm.content_pos (L i)), fun n _ => ?_⟩
    have hD : ∀ i, (L i).content ∣ D :=
      fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    simpa only [Nat.cast_add] using contentWeight_period L f D hD (n : ℤ)

private theorem classicalFactor_pow_scaled (f : ClassicalFactor) (d : ℕ) (m : ℤ)
    (e : ℕ) (hd : 0 < d) (hm : 0 < m) (he : 0 < e) :
    zeroExtend f.sequence ((d : ℤ) * m) ^ e =
      f.sequence d ^ e *
        (if f = .moebius then (if Int.gcd (d : ℤ) m = 1 then 1 else 0) else 1) *
        (if f = .moebius then zeroExtend moebius m ^ 2 else 1) *
        zeroExtend liouville m ^ e := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hm' : 0 < m.toNat := by omega
  rw [zeroExtend_positive _ _ (mul_pos hd' hm)]
  simp only [Int.toNat_mul hd'.le hm.le, Int.toNat_natCast]
  cases f with
  | liouville =>
      simp [ClassicalFactor.sequence, liouville_completelyMultiplicative.2 d m.toNat hd hm',
        zeroExtend_positive _ _ hm, mul_pow]
  | moebius =>
      have hg : Int.gcd (d : ℤ) m = 1 ↔ d.Coprime m.toNat := by
        conv_lhs => rw [← Int.toNat_of_nonneg hm.le]
        exact (congrArg (· = 1) (Int.gcd_natCast_natCast d m.toNat)).to_iff
      simp only [ClassicalFactor.sequence, zeroExtend_positive _ _ hm]
      rw [moebius_mul_indicator d m.toNat hd hm', mul_pow, mul_pow,
        LocalUniformity.Arith.moebius_pow m.toNat hm' e he]
      by_cases h : d.Coprime m.toNat
      · have hcop := hg.mpr h
        simp only [ite_true, ite_eq_left h, ite_eq_left hcop, one_pow, mul_one]
        change moebius d ^ e * (moebius m.toNat ^ 2 * liouville m.toNat ^ e) =
          moebius d ^ e * moebius m.toNat ^ 2 * liouville m.toNat ^ e
        exact (mul_assoc _ _ _).symm
      · have hcop := mt hg.mp h
        simp only [ite_true, ite_eq_right h, ite_eq_right hcop, zero_pow he.ne', mul_zero, zero_mul]

theorem remove_content : PrimitiveFormsSpec.removeContentStatement := by
  classical
  intro k L f e n he hn
  let g : Fin k → AffineForm := fun i => (L i).primitivePart
  let μsq : AffineForm → ℂ := fun P => zeroExtend moebius (P.eval n) ^ 2
  let liouvilleValue : AffineForm → ℂ := fun P => zeroExtend liouville (P.eval n)
  let μindices := Finset.univ.filter (fun i => f i = .moebius)
  have hscale (i : Fin k) : (L i).eval n = ((L i).content : ℤ) * (g i).eval n := by
    obtain ⟨hd, h⟩ := (AffineForm.primitive_decomposition (L i)).2
    exact (congrArg (fun P : AffineForm => P.eval n) h).symm.trans
      (AffineForm.scale_eval (g i) (L i).content hd n)
  have hpos (i : Fin k) : 0 < (g i).eval n := by
    have hd : (0 : ℤ) < (L i).content := by exact_mod_cast AffineForm.content_pos (L i)
    have h := hn i
    rw [hscale] at h
    exact pos_of_mul_pos_right h hd.le
  have hMoebius : (∏ i ∈ μindices, μsq (g i)) = ∏ P ∈ moebiusGroups L f, μsq P := by
    change _ = ∏ P ∈ μindices.image g, μsq P
    symm
    apply Finset.prod_image' (fun i => μsq (g i))
    intro i hi
    have hconst : (∏ j ∈ μindices.filter (fun j => g j = g i), μsq (g j)) =
        ∏ _j ∈ μindices.filter (fun j => g j = g i), μsq (g i) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.prod_const]
    have hcount : (μindices.filter (fun j => g j = g i)).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    have hm : 0 < ((g i).eval n).toNat := by have := hpos i; omega
    dsimp [μsq]
    rw [zeroExtend_positive _ _ (hpos i), LocalUniformity.Arith.moebius_sq _ hm]
    split <;> simp [hcount]
  have hLiouville : (∏ i, liouvilleValue (g i) ^ e i) =
      ∏ P ∈ (primitiveGroups L).filter (fun P => Odd (groupedExponent L e P)), liouvilleValue P := by
    calc
      (∏ i, liouvilleValue (g i) ^ e i) =
          ∏ P ∈ primitiveGroups L, ∏ i ∈ Finset.univ.filter (fun i => g i = P),
            liouvilleValue (g i) ^ e i := by
        symm
        exact Finset.prod_fiberwise_of_maps_to
          (fun i _ => (primitiveGroups_properties L).1 i) _
      _ = ∏ P ∈ primitiveGroups L, liouvilleValue P ^ groupedExponent L e P := by
        refine Finset.prod_congr rfl fun P _ => ?_
        rw [groupedExponent, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i hi => ?_
        exact congrArg (fun Q => liouvilleValue Q ^ e i) (Finset.mem_filter.mp hi).2
      _ = ∏ P ∈ (primitiveGroups L).filter (fun P => Odd (groupedExponent L e P)), liouvilleValue P := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun P hP => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
        have hm : 0 < ((g i).eval n).toNat := by have := hpos i; omega
        dsimp [liouvilleValue]
        rw [zeroExtend_positive _ _ (hpos i)]
        exact LocalUniformity.Arith.liouville_pow _ hm _
  calc
    (∏ i, zeroExtend (f i).sequence ((L i).eval n) ^ e i) =
        ∏ i, (f i).sequence (L i).content ^ e i *
          (if f i = .moebius then
            (if Int.gcd ((L i).content : ℤ) ((g i).eval n) = 1 then 1 else 0) else 1) *
          (if f i = .moebius then μsq (g i) else 1) * liouvilleValue (g i) ^ e i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hscale i]
      exact classicalFactor_pow_scaled (f i) (L i).content _ (e i)
        (AffineForm.content_pos (L i)) (hpos i) (he i)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, ← Finset.prod_filter, hMoebius, hLiouville,
        μindices, contentCoefficient, contentWeight]
      rfl

end
end OrdinaryV89
