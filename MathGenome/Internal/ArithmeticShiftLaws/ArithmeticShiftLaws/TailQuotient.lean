import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.StableIdeal
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Germs
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailQuotient

namespace ArithmeticShiftLaws

noncomputable section

abbrev tailGermMap := @TailQuotientSpec.tailGermMap
abbrev TailIdentification := @TailQuotientSpec.TailIdentification

theorem tailGermMap_extension : TailQuotientSpec.tailGermMap_extensionStatement := by
  intro A _ _ V L Q W hW hQ φ g hg
  exact (germOf_eq_iff _ _).mpr ⟨Q, hQ, hg⟩

theorem tailQuotientMap_one : TailQuotientSpec.tailQuotientMap_oneStatement := by
  intro A _ _ V L Q W hW hQ hV
  change stableQuotientMap V L Q W hW 1 = 1
  rw [stableQuotientMap_of_avoids V L Q W hW 1 Nat.one_pos
    (fun p hp => (hQ p hp).not_dvd_one) 1 hV.1.symm, map_one]

private theorem avoids_mul_of_avoids {Q : Finset ℕ} (hQ : IsPrimeSet Q) {u v : ℕ}
    (hu : Avoids u Q) (hv : Avoids v Q) : Avoids (u * v) Q :=
  fun p hp hd => ((hQ p hp).dvd_mul.mp hd).elim (hu p hp) (hv p hp)

private theorem stableValue_mem {A : Type} [CommRing A] [Algebra ℂ A]
    {V : ℕ → A} {Q : Finset ℕ} {W : Subalgebra ℂ A}
    (hW : W.toSubmodule = primeAvoidingSpan V Q) {u : ℕ}
    (hu : 0 < u) (hua : Avoids u Q) : V u ∈ W := by
  apply W.mem_toSubmodule.mp
  rw [hW]
  exact Submodule.subset_span ⟨u, hu, hua, rfl⟩

theorem tailQuotientMap_mul : TailQuotientSpec.tailQuotientMap_mulStatement := by
  intro A _ _ V L Q W hW hQ hV u v hu hv hua hva huv
  let x : W := ⟨V u, stableValue_mem hW hu hua⟩
  let y : W := ⟨V v, stableValue_mem hW hv hva⟩
  change stableQuotientMap V L Q W hW (u * v) =
    stableQuotientMap V L Q W hW u * stableQuotientMap V L Q W hW v
  rw [stableQuotientMap_of_avoids V L Q W hW (u * v) (Nat.mul_pos hu hv)
      (avoids_mul_of_avoids hQ hua hva) (x * y) (hV.2 u v hu hv huv).symm,
    stableQuotientMap_of_avoids V L Q W hW u hu hua x rfl,
    stableQuotientMap_of_avoids V L Q W hW v hv hva y rfl, map_mul]

section

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} {Q : Finset ℕ} {W : Subalgebra ℂ A}
variable {hW : W.toSubmodule = primeAvoidingSpan V Q}

local notation "Wq" => W ⧸ stableIdeal V L Q W
local notation "Gq" => stableQuotientMap V L Q W hW
local notation "Γ" => tailGermMap (L := L) hW

private theorem tailGermMap_row (hQ : IsPrimeSet Q) (hrep : IsRepresentation F V L)
    (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q)
    (u : ℕ) (hu : 0 < u) (hua : Avoids u Q) :
    Γ (stableQuotientRow V L Q W hW s hs hsa u) = germRow F ⟨s * u, Nat.mul_pos hs hu⟩ := by
  apply (germOf_eq_iff _ _).mpr
  refine ⟨Q ∪ u.primeFactors, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hQ p hp
    · exact Nat.prime_of_mem_primeFactors hp
  · intro v h
    have hva : Avoids (v : ℕ) Q := fun p hp => h p (Finset.mem_union_left _ hp)
    have huv : u.Coprime (v : ℕ) := by
      by_contra hn
      obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact h p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu.ne'⟩)) hpv
    change stableQuotientForm V L Q W s hs hsa (Gq u * Gq v) = F ((s * u) * (v : ℕ))
    rw [← tailQuotientMap_mul hW hQ hrep.1 u v hu v.pos hua hva huv,
      stableQuotientForm_apply V L Q W hW hrep.1 s hs hsa _ (Nat.mul_pos hu v.pos)
        (avoids_mul_of_avoids hQ hua hva),
      Nat.mul_assoc, hrep.2 _ (Nat.mul_pos hs (Nat.mul_pos hu v.pos))]
    rfl

private theorem tailGermMap_injective (hQ : IsStablePrimeSet V Q) :
    Function.Injective (Γ : Module.Dual ℂ Wq →ₗ[ℂ] Germ) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro φ hφ
  have hzero : germOf (fun v : ℕ+ => φ (Gq v)) = germOf 0 :=
    (LinearMap.mem_ker.mp hφ).trans germOf.map_zero.symm
  obtain ⟨S, hS, hvanish⟩ := (germOf_eq_iff _ _).mp hzero
  have hP : IsPrimeSet (Q ∪ S) := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hQ.1 p) (hS p)
  have hle : primeAvoidingSpan Gq (Q ∪ S) ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hva, rfl⟩
    exact LinearMap.mem_ker.mpr (hvanish ⟨v, hv⟩ (fun p hp => hva p (Finset.mem_union_right _ hp)))
  rw [stableQuotientMap_span V L Q W hW hQ _ hP (Finset.subset_union_left)] at hle
  exact LinearMap.ker_eq_top.mp (top_unique hle)

variable [FiniteDimensional ℂ A]

private def tailRowEquiv (hQ : IsStablePrimeSet V Q) (hrep : IsRepresentation F V L) :
    Module.Dual ℂ Wq ≃ₗ[ℂ] rowSpace F := by
  have hle : (Γ : Module.Dual ℂ Wq →ₗ[ℂ] Germ).range ≤ rowSpace F := by
    rw [← Submodule.map_top, ← stableQuotientRow_span V L Q W hW hQ Q hQ.1 (Finset.Subset.refl Q),
      Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨φ, ⟨s, hs, hsa, u, hu, hua, rfl⟩, rfl⟩
    rw [tailGermMap_row hQ.1 hrep s hs hsa u hu hua]
    exact (row F ⟨s * u, Nat.mul_pos hs hu⟩).property
  let E := (Γ : Module.Dual ℂ Wq →ₗ[ℂ] Germ).codRestrict (rowSpace F) fun φ =>
    hle (LinearMap.mem_range_self _ φ)
  refine LinearEquiv.ofBijective E ⟨?_, ?_⟩
  · intro φ ψ h
    exact tailGermMap_injective (L := L) (hW := hW) hQ (congrArg Subtype.val h)
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    intro x _
    have hrange : rowSpace F ≤ (LinearMap.range E).map (rowSpace F).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      obtain ⟨hs, hu, hsa, hua, _, hsplit⟩ := primeParts_spec Q n hQ.1 n.pos
      let φ := stableQuotientRow V L Q W hW (primePart Q n) hs hsa (primeFreePart Q n)
      refine ⟨E φ, LinearMap.mem_range_self E φ, ?_⟩
      change Γ φ = germRow F n
      rw [tailGermMap_row hQ.1 hrep _ hs hsa _ hu hua,
        show (⟨primePart Q n * primeFreePart Q n, Nat.mul_pos hs hu⟩ : ℕ+) = n from Subtype.ext hsplit]
    obtain ⟨y, hy, heq⟩ := hrange x.property
    exact (Subtype.ext heq : y = x) ▸ hy

private theorem tailRowEquiv_row (hQ : IsStablePrimeSet V Q) (hrep : IsRepresentation F V L)
    (s : ℕ) (hs : 0 < s) (hsa : SupportedOnPrimes s Q)
    (u : ℕ) (hu : 0 < u) (hua : Avoids u Q) :
    tailRowEquiv (L := L) (hW := hW) hQ hrep (stableQuotientRow V L Q W hW s hs hsa u) =
      row F ⟨s * u, Nat.mul_pos hs hu⟩ :=
  Subtype.ext (tailGermMap_row hQ.1 hrep s hs hsa u hu hua)

include hW L in
private theorem tailRows_span_avoiding (hQ : IsStablePrimeSet V Q)
    (hrep : IsRepresentation F V L) (p : ℕ) (hp : p.Prime) (hpQ : p ∉ Q) :
    Submodule.span ℂ (Set.range (primeAvoidingRow F p)) = ⊤ := by
  let E := tailRowEquiv (L := L) (hW := hW) hQ hrep
  let U := Submodule.span ℂ (Set.range (primeAvoidingRow F p))
  have hspan := stableQuotientRow_span V L Q W hW hQ (insert p Q)
    (fun q hq => (Finset.mem_insert.mp hq).elim (fun h => h ▸ hp) (hQ.1 q))
    (Finset.subset_insert p Q)
  have hle : (⊤ : Submodule ℂ (Module.Dual ℂ Wq)) ≤ U.comap E.toLinearMap := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, hsa, u, hu, hua, rfl⟩
    have hn : ¬ p ∣ s * u := fun hd =>
      (hp.dvd_mul.mp hd).elim (fun hps => hpQ (hsa p hp hps)) (hua p (Finset.mem_insert_self p Q))
    change E (stableQuotientRow V L Q W hW s hs hsa u) ∈ U
    rw [tailRowEquiv_row hQ hrep s hs hsa u hu (fun q hq => hua q (Finset.mem_insert_of_mem hq))]
    exact Submodule.subset_span (Set.mem_range_self
      (⟨⟨s * u, Nat.mul_pos hs hu⟩, hn⟩ : PrimeAvoidingIndex p))
  apply top_unique
  intro r _
  obtain ⟨φ, rfl⟩ := E.surjective r
  exact hle Submodule.mem_top

private def tailShift (E : Module.Dual ℂ Wq ≃ₗ[ℂ] rowSpace F) (a : Wq) :
    rowSpace F →ₗ[ℂ] rowSpace F :=
  E.toLinearMap.comp ((LinearMap.mulLeft ℂ a).dualMap.comp E.symm.toLinearMap)

private theorem tailShift_apply (hQ : IsStablePrimeSet V Q) (hrep : IsRepresentation F V L)
    (p : ℕ) (hp : p.Prime) (hpQ : p ∉ Q) (ν : ℕ) (n : PrimeAvoidingIndex p) :
    tailShift (tailRowEquiv (L := L) (hW := hW) hQ hrep) (Gq (p ^ ν))
      (primeAvoidingRow F p n) = shiftedRow F p hp ν n := by
  obtain ⟨hs, hu, hsa, hua, _, hsplit⟩ := primeParts_spec Q (n.1 : ℕ) hQ.1 n.1.pos
  let s := primePart Q (n.1 : ℕ)
  let u := primeFreePart Q (n.1 : ℕ)
  have hu_p : ¬ p ∣ u := fun hd => n.2 (hsplit ▸ dvd_mul_of_dvd_right hd s)
  have hpa : Avoids (p ^ ν) Q := fun q hq hd =>
    hpQ ((Nat.prime_dvd_prime_iff_eq (hQ.1 q hq) hp).mp ((hQ.1 q hq).dvd_of_dvd_pow hd) ▸ hq)
  let E := tailRowEquiv (L := L) (hW := hW) hQ hrep
  have hrow : E (stableQuotientRow V L Q W hW s hs hsa u) = primeAvoidingRow F p n :=
    (tailRowEquiv_row hQ hrep s hs hsa u hu hua).trans (congrArg (row F) (Subtype.ext hsplit))
  have hform : (LinearMap.mulLeft ℂ (Gq (p ^ ν))).dualMap
      (stableQuotientRow V L Q W hW s hs hsa u) =
      stableQuotientRow V L Q W hW s hs hsa (u * p ^ ν) := by
    apply LinearMap.ext
    intro x
    change stableQuotientForm V L Q W s hs hsa (Gq u * (Gq (p ^ ν) * x)) =
      stableQuotientForm V L Q W s hs hsa (Gq (u * p ^ ν) * x)
    have hmul : Gq (u * p ^ ν) = Gq u * Gq (p ^ ν) :=
      tailQuotientMap_mul (L := L) hW hQ.1 hrep.1 u _ hu (pow_pos hp.pos _) hua hpa
        (hp.coprime_pow_of_not_dvd hu_p)
    rw [hmul, mul_assoc]
  rw [← hrow]
  change E ((LinearMap.mulLeft ℂ (Gq (p ^ ν))).dualMap
    (E.symm (E (stableQuotientRow V L Q W hW s hs hsa u)))) = _
  rw [E.symm_apply_apply, hform,
    tailRowEquiv_row hQ hrep s hs hsa _ (Nat.mul_pos hu (pow_pos hp.pos _))
      (avoids_mul_of_avoids hQ.1 hua hpa)]
  exact congrArg (row F) (Subtype.ext (show s * (u * p ^ ν) = (n.1 : ℕ) * p ^ ν by
    rw [← Nat.mul_assoc, hsplit]))

include hW L in
private theorem tail_regular (hQ : IsStablePrimeSet V Q) (hrep : IsRepresentation F V L)
    (p : ℕ) (hp : p.Prime) (hpQ : p ∉ Q) : IsRegularPrime F p :=
  (isRegularPrime_iff F p hp).mpr ⟨tailRows_span_avoiding (L := L) (hW := hW) hQ hrep p hp hpQ,
    fun ν _ => ⟨_, tailShift_apply (L := L) (hW := hW) hQ hrep p hp hpQ ν⟩⟩

private def transportTailAlgebra
    (T : Wq ≃ₗ[ℂ] RowDual F) (hunit : T 1 = rowEvalOne F) : GermAlgebra F where
  mul :=
    { toFun := fun x =>
        { toFun := fun y => T (T.symm x * T.symm y)
          map_add' := fun y z => by rw [map_add, mul_add, map_add]
          map_smul' := fun c y => by
            rw [map_smul, mul_smul_comm, map_smul]
            rfl }
      map_add' := fun x y => by
        apply LinearMap.ext
        intro z
        change T (T.symm (x + y) * T.symm z) = T (T.symm x * T.symm z) + T (T.symm y * T.symm z)
        rw [map_add, add_mul, map_add]
      map_smul' := fun c x => by
        apply LinearMap.ext
        intro z
        change T (T.symm (c • x) * T.symm z) = c • T (T.symm x * T.symm z)
        rw [map_smul, smul_mul_assoc, map_smul] }
  mul_assoc := fun x y z => by
    change T (T.symm (T (T.symm x * T.symm y)) * T.symm z) =
      T (T.symm x * T.symm (T (T.symm y * T.symm z)))
    rw [T.symm_apply_apply, T.symm_apply_apply, mul_assoc]
  mul_comm := fun x y => congrArg T (mul_comm (T.symm x) (T.symm y))
  one_mul := fun x => by
    change T (T.symm (rowEvalOne F) * T.symm x) = x
    rw [← hunit, T.symm_apply_apply, one_mul, T.apply_symm_apply]

end

theorem exists_tailIdentification : TailQuotientSpec.exists_tailIdentificationStatement := by
  intro A _ _ _ F V L Q W hW hrep hQ
  let E := tailRowEquiv (L := L) (hW := hW) hQ hrep
  let π := Ideal.Quotient.mkₐ ℂ (stableIdeal V L Q W)
  let G := stableQuotientMap V L Q W hW
  let B := W ⧸ stableIdeal V L Q W
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective W.val.toLinearMap Subtype.val_injective
  have : FiniteDimensional ℂ B :=
    FiniteDimensional.of_surjective π.toLinearMap (Ideal.Quotient.mkₐ_surjective ℂ _)
  let T : B ≃ₗ[ℂ] RowDual F := (Module.evalEquiv ℂ B).trans E.symm.dualMap
  have hpair (x : B) (φ : Module.Dual ℂ B) : T x (E φ) = φ x := by
    change (E.symm (E φ)) x = φ x
    rw [E.symm_apply_apply]
  have hunit : T 1 = rowEvalOne F := by
    apply LinearMap.ext
    intro r
    obtain ⟨φ, rfl⟩ := E.surjective r
    rw [hpair]
    change φ 1 = germEvalOne (germOf (fun v : ℕ+ => φ (G v)))
    rw [germEvalOne_germOf]
    exact congrArg φ (tailQuotientMap_one (L := L) hW hQ.1 hrep.1).symm
  refine ⟨{
    rowEquiv := E
    rowEquiv_apply := fun _ => rfl
    rowEquiv_row := tailRowEquiv_row hQ hrep
    dualEquiv := T
    pairing := hpair
    algebra := transportTailAlgebra T hunit
    unit_eq := hunit
    mul_eq := ?_
    row_apply := ?_
    regular := tail_regular (L := L) (hW := hW) hQ hrep
    regular_action := ?_ }⟩
  · intro x y
    change T (x * y) = T (T.symm (T x) * T.symm (T y))
    rw [T.symm_apply_apply, T.symm_apply_apply]
  · intro s hs hsa u hu hua w
    obtain ⟨x, rfl⟩ := T.surjective w
    let φ := stableQuotientRow V L Q W hW s hs hsa u
    change T x (row F ⟨s * u, Nat.mul_pos hs hu⟩) =
      stableQuotientForm V L Q W s hs hsa (G u * T.symm (T x))
    have hr : E φ = row F ⟨s * u, Nat.mul_pos hs hu⟩ :=
      tailRowEquiv_row hQ hrep s hs hsa u hu hua
    rw [← hr, hpair, T.symm_apply_apply]
    rfl
  · intro p hpQ h ν hν x
    let D := tailShift E (G (p ^ ν))
    have hD : D = regularOperator F p h ν hν := by
      obtain ⟨op, hop, hu⟩ := existsUnique_regularOperator F p h ν hν
      exact (hu D (tailShift_apply hQ hrep p h.choose hpQ ν)).trans
        (hu _ (regularOperator_apply F p h ν hν)).symm
    change (regularOperator F p h ν hν).dualMap (T x) = T (G (p ^ ν) * x)
    rw [← hD]
    apply LinearMap.ext
    intro r
    obtain ⟨φ, rfl⟩ := E.surjective r
    change T x (E ((LinearMap.mulLeft ℂ (G (p ^ ν))).dualMap (E.symm (E φ)))) =
      T (G (p ^ ν) * x) (E φ)
    rw [E.symm_apply_apply, hpair, hpair]
    rfl

end
end ArithmeticShiftLaws
