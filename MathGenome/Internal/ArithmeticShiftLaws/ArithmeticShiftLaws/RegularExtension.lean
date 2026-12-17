import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailQuotient
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RegularExtension

namespace ArithmeticShiftLaws

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
set_option linter.style.haveILetI false

abbrev regularTailMap := RegularExtensionSpec.regularTailMap

private theorem avoids_mul_factors {Q : Finset ℕ} {a b : ℕ}
    (h : Avoids (a * b) Q) : Avoids a Q ∧ Avoids b Q :=
  ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b),
   fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a)⟩

section Presentation

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {F : ℕ → ℂ} {V : ℕ → A} {L : A →ₗ[ℂ] ℂ}
variable {Q : Finset ℕ} {W : Subalgebra ℂ A}
variable {hW : W.toSubmodule = primeAvoidingSpan V Q}

local notation "Wq" => W ⧸ StableIdealSpec.stableIdeal V L Q W
local notation "Gq" => StableIdealSpec.stableQuotientMap V L Q W hW

private def translatedForm {B : Type} [CommRing B] [Algebra ℂ B]
    (φ : Module.Dual ℂ B) : B →ₗ[ℂ] Module.Dual ℂ B where
  toFun x := φ.comp (LinearMap.mulLeft ℂ x)
  map_add' x y := by
    apply LinearMap.ext
    intro w
    change φ ((x + y) * w) = φ (x * w) + φ (y * w)
    rw [add_mul, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro w
    change φ ((c • x) * w) = c • φ (x * w)
    rw [Algebra.smul_mul_assoc, map_smul]

theorem jointlyAvoidingRows_span :
    RegularExtensionSpec.jointlyAvoidingRows_spanStatement := by
  intro A _ _ F V L Q W hW T hQ p q hp hq hqQ
  let G := StableIdealSpec.stableQuotientMap V L Q W hW
  let P := insert p (insert q Q)
  have hQP : Q ⊆ P := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hP : IsPrimeSet P := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hp.choose
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hq
    exact hQ.1 _ ht
  let U : Submodule ℂ (rowSpace F) :=
    Submodule.span ℂ {r | ∃ n : ℕ+, ¬ p ∣ (n : ℕ) ∧ ¬ q ∣ (n : ℕ) ∧ row F n = r}
  apply top_unique
  rw [← hp.choose_spec.1]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n, hnp⟩, rfl⟩
  obtain ⟨hs, hu, hsQ, huQ, _, he⟩ := primeParts_spec Q n hQ.1 n.pos
  let s := primePart Q n
  let u := primeFreePart Q n
  have hsp : ¬ p ∣ s := fun hd => hnp (he ▸ dvd_mul_of_dvd_left hd u)
  have hsq : ¬ q ∣ s := fun hd => hqQ (hsQ q hq hd)
  let f := T.rowEquiv.toLinearMap.comp (translatedForm (stableQuotientForm V L Q W s hs hsQ))
  have hle : primeAvoidingSpan G P ≤ U.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hva, rfl⟩
    change T.rowEquiv (stableQuotientRow V L Q W hW s hs hsQ v) ∈ U
    rw [T.rowEquiv_row s hs hsQ v hv (fun t ht => hva t (hQP ht))]
    have hvp := hva p (Finset.mem_insert_self p (insert q Q))
    have hvq := hva q (Finset.mem_insert_of_mem (Finset.mem_insert_self q Q))
    exact Submodule.subset_span
      ⟨⟨s * v, Nat.mul_pos hs hv⟩,
       fun hd => (hp.choose.dvd_mul.mp hd).elim hsp hvp,
       fun hd => (hq.dvd_mul.mp hd).elim hsq hvq, rfl⟩
  rw [stableQuotientMap_span V L Q W hW hQ P hP hQP] at hle
  have hmem : f (G u) ∈ U := hle Submodule.mem_top
  change T.rowEquiv (stableQuotientRow V L Q W hW s hs hsQ u) ∈ U at hmem
  rw [T.rowEquiv_row s hs hsQ u hu huQ] at hmem
  have hidx : (⟨s * u, Nat.mul_pos hs hu⟩ : ℕ+) = n := Subtype.ext he
  rw [hidx] at hmem
  exact hmem

private theorem regularOperator_on_row (p : ℕ) (hp : IsRegularPrime F p)
    (k : ℕ) (hk : 0 < k) (n : ℕ+) (hn : ¬ p ∣ (n : ℕ)) :
    regularOperator F p hp k hk (row F n) =
      row F ⟨(n : ℕ) * p ^ k, Nat.mul_pos n.pos (pow_pos hp.choose.pos _)⟩ :=
  regularOperator_apply F p hp k hk ⟨n, hn⟩

private theorem regularOperators_commute (T : TailIdentification (L := L) F hW)
    (hQ : IsStablePrimeSet V Q) (p q : ℕ) (hp : IsRegularPrime F p)
    (hq : IsRegularPrime F q) (hqQ : q ∉ Q) (hne : p ≠ q)
    (k j : ℕ) (hk : 0 < k) (hj : 0 < j) :
    (regularOperator F p hp k hk).comp (regularOperator F q hq j hj) =
      (regularOperator F q hq j hj).comp (regularOperator F p hp k hk) := by
  apply LinearMap.ext_on (jointlyAvoidingRows_span T hQ p q hp hq.choose hqQ)
  rintro _ ⟨n, hnp, hnq, rfl⟩
  have hpq : ¬ p ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp.choose hq.choose).mp hd)
  have hqp : ¬ q ∣ p := fun hd => hne (((Nat.prime_dvd_prime_iff_eq hq.choose hp.choose).mp hd).symm)
  have hnp' : ¬ p ∣ (n : ℕ) * q ^ j := fun hd =>
    (hp.choose.dvd_mul.mp hd).elim hnp (fun h => hpq (hp.choose.dvd_of_dvd_pow h))
  have hnq' : ¬ q ∣ (n : ℕ) * p ^ k := fun hd =>
    (hq.choose.dvd_mul.mp hd).elim hnq (fun h => hqp (hq.choose.dvd_of_dvd_pow h))
  simp only [LinearMap.comp_apply]
  let nq : ℕ+ := ⟨(n : ℕ) * q ^ j, Nat.mul_pos n.pos (pow_pos hq.choose.pos _)⟩
  let np : ℕ+ := ⟨(n : ℕ) * p ^ k, Nat.mul_pos n.pos (pow_pos hp.choose.pos _)⟩
  rw [regularOperator_on_row q hq j hj n hnq, regularOperator_on_row p hp k hk nq hnp',
    regularOperator_on_row p hp k hk n hnp, regularOperator_on_row q hq j hj np hnq']
  exact congrArg (row F) (Subtype.ext (mul_right_comm (n : ℕ) (q ^ j) (p ^ k)))

/-- A submodule closed under products containing the unit and the prime-power
tail values contains the entire quotient. -/
private theorem stableQuotient_induction (hQ : IsStablePrimeSet V Q) (hV : IsMultiplicative V)
    (U : Submodule ℂ Wq) (h1 : 1 ∈ U)
    (hmul : ∀ x y : Wq, x ∈ U → y ∈ U → x * y ∈ U)
    (hpow : ∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → Gq (p ^ k) ∈ U) :
    U = ⊤ := by
  apply top_unique
  rw [← stableQuotientMap_span V L Q W hW hQ Q hQ.1 (Finset.Subset.refl Q)]
  apply Submodule.span_le.mpr
  rintro _ ⟨n, hn, ha, rfl⟩
  revert hn ha
  refine Nat.recOnPosPrimePosCoprime (motive := fun n => 0 < n → Avoids n Q → Gq n ∈ U)
    ?_ (by simp) ?_ ?_ n
  · intro p k hp hk _ ha
    exact hpow p k hp (fun h => ha p h (dvd_pow_self _ hk.ne')) hk
  · intro _ _
    rwa [tailQuotientMap_one (L := L) hW hQ.1 hV]
  · intro a b ha hb hab iha ihb _ hav
    have ha' := Nat.zero_lt_one.trans ha
    have hb' := Nat.zero_lt_one.trans hb
    obtain ⟨hqa, hqb⟩ := avoids_mul_factors hav
    rw [tailQuotientMap_mul (L := L) hW hQ.1 hV a b ha' hb' hqa hqb hab]
    exact hmul _ _ (iha ha' hqa) (ihb hb' hqb)

private theorem offQ_action (T : TailIdentification (L := L) F hW)
    {p : ℕ} (hpQ : p ∉ Q) (hp : IsRegularPrime F p) (k : ℕ) (hk : 0 < k)
    (w : RowDual F) :
    (regularOperator F p hp k hk).dualMap w = T.algebra.mul (T.dualEquiv (Gq (p ^ k))) w := by
  obtain ⟨x, rfl⟩ := T.dualEquiv.surjective w
  rw [T.regular_action p hpQ hp k hk x, T.mul_eq]

private theorem offQ_label (T : TailIdentification (L := L) F hW)
    {p : ℕ} (hpQ : p ∉ Q) (hp : IsRegularPrime F p) (k : ℕ) (hk : 0 < k) :
    regularLabel F p hp k hk = T.dualEquiv (Gq (p ^ k)) := by
  change (GermsSpec.regularOperator F p hp k hk).dualMap (GermsSpec.rowEvalOne F) = _
  rw [← T.unit_eq, T.regular_action p hpQ hp k hk, mul_one]

theorem tailAlgebra_regular_mul :
    RegularExtensionSpec.tailAlgebra_regular_mulStatement := by
  intro A _ _ F V L Q W hW T hQ hV p hp k hk w
  let G := StableIdealSpec.stableQuotientMap V L Q W hW
  let B := W ⧸ StableIdealSpec.stableIdeal V L Q W
  by_cases hpQ : p ∈ Q
  swap
  · exact (offQ_action T hpQ hp k hk w).trans
      (congrArg (fun x => T.algebra.mul x w) (offQ_label T hpQ hp k hk).symm)
  let D := (regularOperator F p hp k hk).dualMap
  let E : B →ₗ[ℂ] B :=
    T.dualEquiv.symm.toLinearMap.comp (D.comp T.dualEquiv.toLinearMap)
  have hE (x : B) : T.dualEquiv (E x) = D (T.dualEquiv x) :=
    T.dualEquiv.apply_symm_apply _
  let U : Submodule ℂ B :=
    { carrier := {x | ∀ y, E (x * y) = x * E y}
      zero_mem' := by simp
      add_mem' := by
        intro x z hx hz y
        simp only [Set.mem_ofPred_eq] at hx hz
        simp [add_mul, hx y, hz y]
      smul_mem' := by
        intro c x hx y
        simp only [Set.mem_ofPred_eq] at hx
        change E ((c • x) * y) = (c • x) * E y
        calc
          E ((c • x) * y) = E (c • (x * y)) := congrArg E (Algebra.smul_mul_assoc c x y)
          _ = c • (x * E y) := (E.map_smul c (x * y)).trans (congrArg (c • ·) (hx y))
          _ = (c • x) * E y := (Algebra.smul_mul_assoc c x (E y)).symm }
  have hU : U = ⊤ := by
    apply stableQuotient_induction hQ hV U
    · intro y
      simp
    · intro x z hx hz y
      change ∀ y, E (x * y) = x * E y at hx
      change ∀ y, E (z * y) = z * E y at hz
      rw [mul_assoc, hx, hz, mul_assoc]
    · intro q j hq hqQ hj x
      let hqr := T.regular q hq hqQ
      let Dq := (regularOperator F q hqr j hj).dualMap
      have hcomm := regularOperators_commute T hQ p q hp hqr hqQ
        (fun h => hqQ (h ▸ hpQ)) k j hk hj
      have hc (z : RowDual F) : D (Dq z) = Dq (D z) := by
        ext r
        exact congrArg z (LinearMap.congr_fun hcomm r).symm
      change E (G (q ^ j) * x) = G (q ^ j) * E x
      apply T.dualEquiv.injective
      rw [hE, ← T.regular_action q hqQ hqr j hj x,
        ← T.regular_action q hqQ hqr j hj (E x), hE]
      exact hc _
  obtain ⟨x, rfl⟩ := T.dualEquiv.surjective w
  have hx : x ∈ U := by rw [hU]; exact Submodule.mem_top
  have he : E x = x * E 1 := by
    change ∀ y, E (x * y) = x * E y at hx
    simpa using hx 1
  change D (T.dualEquiv x) = T.algebra.mul (D (GermsSpec.rowEvalOne F)) (T.dualEquiv x)
  rw [← hE x, he, mul_comm x, T.mul_eq, hE, T.unit_eq]

private theorem germAlgebra_ext {U V : GermsSpec.GermAlgebra F} (h : U.mul = V.mul) : U = V := by
  cases U
  cases V
  cases h
  rfl

theorem tailAlgebra_unique :
    RegularExtensionSpec.tailAlgebra_uniqueStatement := by
  intro A _ _ F V L Q W hW T hQ hV I
  let G := StableIdealSpec.stableQuotientMap V L Q W hW
  let B := W ⧸ StableIdealSpec.stableIdeal V L Q W
  let U : Submodule ℂ B :=
    { carrier := {x | ∀ y, I.mul (T.dualEquiv x) y = T.algebra.mul (T.dualEquiv x) y}
      zero_mem' := by
        intro y
        have hz : T.dualEquiv (0 : B) = 0 := T.dualEquiv.toLinearMap.map_zero
        change I.mul (T.dualEquiv 0) y = T.algebra.mul (T.dualEquiv 0) y
        rw [hz, map_zero, map_zero]
      add_mem' := by
        intro x z hx hz y
        change ∀ y, I.mul (T.dualEquiv x) y = T.algebra.mul (T.dualEquiv x) y at hx
        change ∀ y, I.mul (T.dualEquiv z) y = T.algebra.mul (T.dualEquiv z) y at hz
        change I.mul (T.dualEquiv (x + z)) y = T.algebra.mul (T.dualEquiv (x + z)) y
        rw [T.dualEquiv.map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
          hx y, hz y]
      smul_mem' := by
        intro c x hx y
        change ∀ y, I.mul (T.dualEquiv x) y = T.algebra.mul (T.dualEquiv x) y at hx
        change I.mul (T.dualEquiv (c • x)) y = T.algebra.mul (T.dualEquiv (c • x)) y
        rw [T.dualEquiv.map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
          hx y] }
  have hU : U = ⊤ := by
    apply stableQuotient_induction hQ hV U
    · intro y
      rw [T.unit_eq, I.one_mul, T.algebra.one_mul]
    · intro x z hx hz y
      change ∀ y, I.mul (T.dualEquiv x) y = T.algebra.mul (T.dualEquiv x) y at hx
      change ∀ y, I.mul (T.dualEquiv z) y = T.algebra.mul (T.dualEquiv z) y at hz
      rw [T.mul_eq, T.algebra.mul_assoc, ← hx (T.dualEquiv z), I.mul_assoc, hz, hx]
    · intro p k hp hpQ hk y
      have h := T.regular p hp hpQ
      change I.mul (T.dualEquiv (G (p ^ k))) y = T.algebra.mul (T.dualEquiv (G (p ^ k))) y
      exact (congrArg (fun x => I.mul x y) (offQ_label T hpQ h k hk).symm).trans
        ((I.regular_mul p h k hk y).symm.trans (offQ_action T hpQ h k hk y))
  have he : I.mul = T.algebra.mul := by
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := T.dualEquiv.surjective w
    have hx : x ∈ U := by rw [hU]; exact Submodule.mem_top
    exact hx y
  exact germAlgebra_ext he

theorem regularTailMap_spec : RegularExtensionSpec.regularTailMap_specStatement := by
  intro F I Q₀
  classical
  letI := I.toGermAlgebra.toCommRing
  let label : ℕ → ℕ → RowDual F := fun p k =>
    if h : IsRegularPrime F p ∧ 0 < k then regularLabel F p h.1 k h.2 else 1
  obtain ⟨hm, hpow⟩ := primePowerProduct_spec Q₀ label
  refine ⟨hm, ?_⟩
  intro p hp k hk hpQ
  change primePowerProduct Q₀ label (p ^ k) = _
  rw [hpow p k hp.choose hpQ hk]
  simp [label, hp, hk]

private theorem exceptional_subset (T : TailIdentification (L := L) F hW) {Q₀ : Finset ℕ}
    (h₀ : (Q₀ : Set ℕ) = exceptionalPrimes F) : Q₀ ⊆ Q := by
  intro p hp
  by_contra hpQ
  have he : p ∈ exceptionalPrimes F := h₀ ▸ (show p ∈ (Q₀ : Set ℕ) from hp)
  exact he.2 (T.regular p he.1 hpQ)

theorem regularTailMap_agrees :
    RegularExtensionSpec.regularTailMap_agreesStatement := by
  intro A _ _ F V L Q W hW T hQ hV I Q₀ h₀
  let G := StableIdealSpec.stableQuotientMap V L Q W hW
  letI := I.toGermAlgebra.toCommRing
  have hAlg := tailAlgebra_unique T hQ hV I
  have hsub := exceptional_subset T h₀
  let label : ℕ → ℕ → RowDual F := fun p k => T.dualEquiv (G (p ^ k))
  have hg := (regularTailMap_spec F I Q₀).1
  have hfirst := primePowerProduct_unique Q label (regularTailMap F I Q₀) hg.1
    (fun a b ha hb _ _ hab => hg.2 a b ha hb hab) (by
      intro p k hp hpQ hk
      have hr := T.regular p hp hpQ
      exact ((regularTailMap_spec F I Q₀).2 p hr k hk (fun h => hpQ (hsub h))).trans
        (offQ_label T hpQ hr k hk))
  have hsecond := primePowerProduct_unique Q label (fun n => T.dualEquiv (G n))
    (by
      have hG : G 1 = 1 := tailQuotientMap_one (L := L) hW hQ.1 hV
      rw [hG]
      exact T.unit_eq)
    (by
      intro a b ha hb hva hvb hab
      have hG : G (a * b) = G a * G b :=
        tailQuotientMap_mul (L := L) hW hQ.1 hV a b ha hb hva hvb hab
      rw [hG, T.mul_eq]
      change _ = I.mul _ _
      rw [hAlg]) (fun _ _ _ _ _ => rfl)
  intro v hv hva
  exact (hfirst v hv hva).trans (hsecond v hv hva).symm

theorem regularTailMap_span :
    RegularExtensionSpec.regularTailMap_spanStatement := by
  intro A _ _ F V L Q W hW T hQ hV I Q₀ S h₀ hS _
  let G := StableIdealSpec.stableQuotientMap V L Q W hW
  let P := Q ∪ S
  have hQP : Q ⊆ P := fun _ h => Finset.mem_union_left _ h
  have hSP : S ⊆ P := fun _ h => Finset.mem_union_right _ h
  have hP : IsPrimeSet P := fun p hp => (Finset.mem_union.mp hp).elim (hQ.1 p) (hS p)
  let U := Submodule.span ℂ {w | ∃ v : ℕ, 0 < v ∧ Avoids v S ∧ regularTailMap F I Q₀ v = w}
  have hle : primeAvoidingSpan G P ≤ U.comap T.dualEquiv.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hva, rfl⟩
    exact Submodule.subset_span ⟨v, hv, fun p hp => hva p (hSP hp),
      regularTailMap_agrees T hQ hV I Q₀ h₀ v hv (fun p hp => hva p (hQP hp))⟩
  rw [stableQuotientMap_span V L Q W hW hQ P hP hQP] at hle
  apply top_unique
  rintro w -
  obtain ⟨x, rfl⟩ := T.dualEquiv.surjective w
  exact hle Submodule.mem_top

end Presentation

theorem regularTailMap_row : RegularExtensionSpec.regularTailMap_rowStatement := by
  intro F I Q₀ h₀ a v hv hva hac w
  let G := regularTailMap F I Q₀
  obtain ⟨⟨h1, hm⟩, hpow⟩ := regularTailMap_spec F I Q₀
  change w (row F ⟨(a : ℕ) * v, Nat.mul_pos a.pos hv⟩) = I.mul (G v) w (row F a)
  revert a hv hva hac w
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun v => ∀ (a : ℕ+) (hv : 0 < v), Avoids v Q₀ → (a : ℕ).Coprime v →
      ∀ w : RowDual F, w (row F ⟨(a : ℕ) * v, Nat.mul_pos a.pos hv⟩) =
        I.mul (G v) w (row F a)) ?_ (by simp) ?_ ?_ v
  · intro p k hp hk a _ ha hc w
    have hpQ : p ∉ Q₀ := fun h => ha p h (dvd_pow_self _ hk.ne')
    have hr : IsRegularPrime F p := by
      by_contra hn
      apply hpQ
      change p ∈ (Q₀ : Set ℕ)
      rw [h₀]
      exact ⟨hp, hn⟩
    have hpa : ¬ p ∣ (a : ℕ) := by
      intro hd
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd (dvd_pow_self p hk.ne') hc
    calc
      _ = (GermsSpec.regularOperator F p hr k hk).dualMap w (row F a) :=
        congrArg w (regularOperator_on_row p hr k hk a hpa).symm
      _ = I.mul (GermsSpec.regularLabel F p hr k hk) w (row F a) :=
        congrArg (fun f : RowDual F => f (row F a)) (I.regular_mul p hr k hk w)
      _ = _ := congrArg (fun x => I.mul x w (row F a)) (hpow p hr k hk hpQ).symm
  · intro a hv _ _ w
    have hi : (⟨(a : ℕ) * 1, Nat.mul_pos a.pos hv⟩ : ℕ+) = a := Subtype.ext (Nat.mul_one _)
    have he : G 1 = rowEvalOne F := h1
    rw [hi, he, I.one_mul]
  · intro m n hm' hn' hmn ihm ihn a hv hmnQ hac w
    have hmpos := Nat.zero_lt_one.trans hm'
    have hnpos := Nat.zero_lt_one.trans hn'
    obtain ⟨hmQ, hnQ⟩ := avoids_mul_factors hmnQ
    obtain ⟨ham, han⟩ := Nat.coprime_mul_iff_right.mp hac
    have hamn : ((a : ℕ) * m).Coprime n := Nat.coprime_mul_iff_left.mpr ⟨han, hmn⟩
    let b : ℕ+ := ⟨(a : ℕ) * m, Nat.mul_pos a.pos hmpos⟩
    have he : (⟨(a : ℕ) * (m * n), Nat.mul_pos a.pos hv⟩ : ℕ+) =
        ⟨(b : ℕ) * n, Nat.mul_pos b.pos hnpos⟩ := Subtype.ext (mul_assoc _ _ _).symm
    have hG : G (m * n) = I.mul (G m) (G n) := hm m n hmpos hnpos hmn
    rw [he, ihn b hnpos hnQ hamn w, ihm a hmpos hmQ ham, ← I.mul_assoc, hG]

theorem regularTailMap_normal : RegularExtensionSpec.regularTailMap_normalStatement := by
  intro F I Q₀ h₀ s v hs hsQ hv hvQ
  have hc : s.Coprime v := Nat.coprime_of_dvd fun p hp hps hpv => hvQ p (hsQ p hp hps) hpv
  have h := regularTailMap_row F I Q₀ h₀ ⟨s, hs⟩ v hv hvQ hc (rowEvalOne F)
  change rowEvalOne F (row F ⟨s * v, Nat.mul_pos hs hv⟩) =
    I.mul (regularTailMap F I Q₀ v) (rowEvalOne F) (row F ⟨s, hs⟩) at h
  rw [I.mul_comm (regularTailMap F I Q₀ v), I.one_mul] at h
  exact (rowEvalOne_row F (⟨s * v, Nat.mul_pos hs hv⟩ : ℕ+)).symm.trans h

end
end ArithmeticShiftLaws
