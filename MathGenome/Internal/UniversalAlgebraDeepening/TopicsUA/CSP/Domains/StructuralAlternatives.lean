import Mathlib.Data.Fin.Embedding
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Domains.MultipleFiber
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Domains.PolynomialObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Domains.SingletonFibers

/-! The four alternatives for finite special WNU algebras (DU04). -/

namespace TopicsUA.CSP

open UniversalAlgebra
open scoped BigOperators

universe u v s

private theorem map_oneException {A : Type u} {B : Type v} {m : Nat}
    (f : A → B) (i : Fin m) (x y : A) :
    (fun j => f (oneException i x y j)) = oneException i (f x) (f y) := by
  funext j
  by_cases h : j = i <;> simp [oneException, h]

private theorem specialWNU_of_surjective {A : Type u} {B : Type v} {m : Nat}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B}
    (f : Hom (oneOperationAlgebra w) (oneOperationAlgebra v))
    (hf : Function.Surjective f) (hw : IsSpecialWNU w) :
    IsSpecialWNU v := by
  have hop (x : Fin m → A) : f (w x) = v (fun i => f (x i)) := f.map_op () x
  have hexc (i : Fin m) (x y : A) :
      f (w (oneException i x y)) = v (oneException i (f x) (f y)) := by
    rw [hop, map_oneException]
  refine ⟨⟨hw.1.1, ⟨hw.1.2.1.1, ?_⟩, ?_⟩, ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := hf b
    rw [← hop, hw.1.2.1.2]
  · intro x y i j
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [← hexc, ← hexc, hw.1.2.2 a b i j]
  · intro i x y
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [← hexc, ← hexc, hw.2 i a b]

private theorem preimage_ne_univ {A : Type u} {B : Type v} {f : A → B}
    (hf : Function.Surjective f) {U : Set B} (hU : U ≠ Set.univ) :
    f ⁻¹' U ≠ Set.univ := by
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp hU
  obtain ⟨a, rfl⟩ := hf b
  exact (Set.ne_univ_iff_exists_notMem _).mpr ⟨a, hb⟩

private theorem binaryAbsorber_preimage {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (f : Hom M N) (hf : Function.Surjective f)
    {U : Set B} (hU : IsBinaryAbsorber N U) : IsBinaryAbsorber M (f ⁻¹' U) := by
  obtain ⟨hclosed, hne, t, hpos, ht⟩ := hU
  refine ⟨?_, hne.preimage hf, t, hpos, ?_⟩
  · intro σ a ha
    change f (M.op σ a) ∈ U
    rw [f.map_op]
    exact hclosed σ _ ha
  · intro i a ha
    change f (t.eval M a) ∈ U
    rw [f.map_eval]
    exact ht i _ ha

private theorem center_preimage {A B : Type u} [Finite A] [Finite B] {m : Nat}
    {w : (Fin m → A) → A} {v : (Fin m → B) → B}
    (f : Hom (oneOperationAlgebra w) (oneOperationAlgebra v))
    (hf : Function.Surjective f) (hw : IsSpecialWNU w)
    {C : Set B} (hC : IsOneOperationCenter v C) :
    IsOneOperationCenter w (f ⁻¹' C) := by
  obtain ⟨_, D, hfin, hne, z, R, hz, hba, hR, hsub, rfl⟩ :=
    (isOneOperationCenter_iff v C).mp hC
  let R' : Set (A × D) := {ad | (f ad.1, ad.2) ∈ R}
  refine (isOneOperationCenter_iff w _).mpr
    ⟨hw, D, hfin, hne, z, R', hz, hba, ?_, ?_, rfl⟩
  · intro σ a ha
    have hmem := hR σ (fun i => (f (a i).1, (a i).2)) ha
    change (f ((oneOperationAlgebra w).op σ (fun i => (a i).1)),
      (oneOperationAlgebra z).op σ (fun i => (a i).2)) ∈ R
    rw [f.map_op]
    exact hmem
  · obtain ⟨hl, hr⟩ := (isSubdirect_iff R).mp hsub
    apply (isSubdirect_iff R').mpr
    refine ⟨fun a => hl (f a), ?_⟩
    intro d
    obtain ⟨b, hb⟩ := hr d
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, hb⟩

private theorem polynomiallyComplete_of_iso {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (e : AlgIso M N)
    (h : IsPolynomiallyComplete N) : IsPolynomiallyComplete M := by
  intro k hk g
  let g' (x : Fin k → B) := e (g (fun i => e.symm (x i)))
  obtain ⟨l, t, p, hp⟩ := h k hk g'
  refine ⟨l, t, fun j => e.symm (p j), fun x => ?_⟩
  apply e.toEquiv.injective
  have hassignment :
      (fun j => e (Sum.elim x (fun i => e.symm (p i)) j)) =
        Sum.elim (fun i => e (x i)) p := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact e.toEquiv.apply_symm_apply (p i)
  calc
    e (g x) = g' (fun i => e (x i)) := by
      unfold g'
      congr 2
      exact funext fun i => (e.toEquiv.symm_apply_apply (x i)).symm
    _ = t.eval N (Sum.elim (fun i => e (x i)) p) := hp _
    _ = e (t.eval M (Sum.elim x (fun j => e.symm (p j)))) := by
      rw [← hassignment]
      exact (e.toHom.map_eval _ _).symm

private theorem sum_of_equalSums {A : Type u} [AddCommGroup A] {m : Nat}
    {w : (Fin m → A) → A} (hw : IsSpecialWNU w)
    (hR : IsSubuniverse (Algebra.pi fun _ : Fin 4 => oneOperationAlgebra w)
      {t | t 0 + t 1 = t 2 + t 3}) :
    ∀ x, w x = ∑ i, x i := by
  classical
  -- Use (xᵢ, yᵢ, xᵢ + yᵢ, 0) as the input rows to obtain additivity.
  let W : (Fin m → A) →+ A :=
    { toFun := w
      map_zero' := hw.1.2.1.2 0
      map_add' := fun x y => by
        let rows : Fin m → Fin 4 → A := fun i => ![x i, y i, (x + y) i, 0]
        have h := hR () rows (fun i => by
          change x i + y i = (x + y) i + 0
          exact (add_zero _).symm)
        change w x + w y = w (x + y) + w (fun _ => 0) at h
        rw [hw.1.2.1.2, add_zero] at h
        exact h.symm }
  let i₀ : Fin m := ⟨0, hw.1.2.1.1⟩
  let ψ (a : A) := w (oneException i₀ 0 a)
  have hsingle (i : Fin m) (a : A) : Pi.single i a = oneException i 0 a := by
    funext j
    by_cases h : j = i <;> simp [oneException, h]
  have hsum (x : Fin m → A) : w x = ∑ i, ψ (x i) := by
    change W x = _
    nth_rw 1 [← Finset.univ_sum_single x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w (Pi.single i (x i)) = ψ (x i)
    rw [hsingle]
    exact hw.1.2.2 0 (x i) i i₀
  -- The common summand is injective by evaluating on constant tuples.
  have hinj : Function.Injective ψ := by
    intro a b h
    calc
      a = w (fun _ => a) := (hw.1.2.1.2 a).symm
      _ = ∑ _i : Fin m, ψ a := hsum _
      _ = ∑ _i : Fin m, ψ b := by rw [h]
      _ = w (fun _ => b) := (hsum _).symm
      _ = b := hw.1.2.1.2 b
  have hid (a : A) : ψ a = a := hinj (hw.2 i₀ 0 a)
  intro x
  simpa only [hid] using hsum x


private theorem primeSum_of_simple {A : Type u} [Finite A] [Nontrivial A]
    [AddCommGroup A] {m : Nat} {w : (Fin m → A) → A}
    (hw : IsSpecialWNU w) (hsum : ∀ x, w x = ∑ i, x i)
    (hsimple : ¬ ∃ θ : Congruence (oneOperationAlgebra w), ⊥ < θ ∧ θ < ⊤) :
    ∃ p : Nat, p.Prime ∧ p ∣ m - 1 ∧
      Nonempty (AlgIso (oneOperationAlgebra w)
        (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i))) := by
  -- Each additive subgroup gives a congruence of the summation algebra.
  have : IsSimpleAddGroup A := by
    refine ⟨fun H _ => ?_⟩
    let θ : Congruence (oneOperationAlgebra w) :=
      { r := fun a b => a - b ∈ H
        iseqv := ⟨fun a => by simp, fun {_ _} h => by
          simpa only [neg_sub] using H.neg_mem h, fun {_ _ _} h₁ h₂ => by
          simpa only [sub_add_sub_cancel] using H.add_mem h₁ h₂⟩
        compatible := fun _ a b h => by
          let x : Fin m → A := a
          let y : Fin m → A := b
          change w x - w y ∈ H
          have heq : w x - w y = ∑ i, (x i - y i) := by
            rw [hsum x, hsum y, Finset.sum_sub_distrib]
          exact heq.symm ▸ H.sum_mem (fun i _ => h i) }
    have ht : θ = ⊥ ∨ θ = ⊤ := by
      by_cases hbot : θ = ⊥
      · exact Or.inl hbot
      by_cases htop : θ = ⊤
      · exact Or.inr htop
      exact False.elim (hsimple ⟨θ, bot_lt_iff_ne_bot.mpr hbot, lt_top_iff_ne_top.mpr htop⟩)
    rcases ht with h | h
    · left
      ext a
      have ha : a ∈ H ↔ θ a 0 := by
        change a ∈ H ↔ a - 0 ∈ H
        rw [sub_zero]
      rw [h, Congruence.bot_rel_iff] at ha
      simpa only [AddSubgroup.mem_bot] using ha
    · right
      ext a
      have ha : θ a 0 := h ▸ Congruence.top_rel a 0
      change a - 0 ∈ H at ha
      simpa using ha
  let p := Nat.card A
  have hp : p.Prime := IsSimpleAddGroup.prime_card
  let e : A ≃+ ZMod p := (zmodAddCyclicAddEquiv (G := A) inferInstance).symm
  have hop (x : Fin m → A) : e (w x) = ∑ i, e (x i) := by
    rw [hsum, map_sum]
  obtain ⟨a, ha⟩ := e.surjective (1 : ZMod p)
  have hm₁ : (m : ZMod p) = 1 := calc
    (m : ZMod p) = ∑ _i : Fin m, (1 : ZMod p) := by simp [nsmul_eq_mul]
    _ = ∑ _i : Fin m, e a := by rw [ha]
    _ = e (w (fun _ => a)) := (hop _).symm
    _ = 1 := by rw [hw.1.2.1.2, ha]
  have hdiv : p ∣ m - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.succ_le_of_lt hw.1.2.1.1), hm₁, Nat.cast_one, sub_self]
  exact ⟨p, hp, hdiv, ⟨{ toEquiv := e.toEquiv, map_op' := fun _ => hop }⟩⟩

private theorem fullRows_ne_univ {A : Type u} {B : Type v} {R : Set (A × B)}
    (hR : R ≠ Set.univ) : fullRows R ≠ Set.univ := by
  intro h
  apply hR
  apply Set.eq_univ_of_forall
  intro z
  have hz : z.1 ∈ fullRows R := h ▸ Set.mem_univ _
  exact hz z.2

private theorem omitCoordinate {A : Type u} {n : Nat} {R : Set (Fin n → A)}
    (hproj : ∀ r < n, ∀ e : Fin r ↪ Fin n, coordinateProjection e R = Set.univ)
    (i : Fin n) (x : Fin n → A) : ∃ y ∈ R, ∀ j ≠ i, y j = x j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hx : x ∘ i.succAboveEmb ∈ coordinateProjection i.succAboveEmb R := by
      rw [hproj n (Nat.lt_succ_self n)]
      exact Set.mem_univ _
    obtain ⟨y, hy, heq⟩ := hx
    refine ⟨y, hy, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun heq k

private theorem preserves_of_binary_singletons {A : Type u} {R : Set (Fin 2 → A)}
    (hconst : ∀ a : A, (fun _ => a) ∈ R)
    (hsingle : ∀ (i : Fin 2) (x : Fin 2 → A), ∃! y, y ∈ R ∧ ∀ j ≠ i, y j = x j)
    {k : Nat} (f : (Fin k → A) → A) : preservesRelation f R := by
  have hdiag (x : Fin 2 → A) (hx : x ∈ R) : x 0 = x 1 := by
    obtain ⟨y, _, huniq⟩ := hsingle 0 x
    have h₁ : x = y := huniq x ⟨hx, fun _ _ => rfl⟩
    have h₂ : (fun _ => x 1) = y := huniq _ ⟨hconst (x 1), by
      rw [Fin.forall_fin_two]
      simp⟩
    exact congrFun (h₁.trans h₂.symm) 0
  intro rows hrows
  have heq : (fun j => f (fun i => rows i j)) = fun _ => f (fun i => rows i 1) := by
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨congrArg f (funext fun i => hdiag (rows i) (hrows i)), rfl⟩
  exact heq.symm ▸ hconst _

private theorem simpleAlternatives {A : Type u} [Finite A] [Nontrivial A]
    {m : Nat} {w : (Fin m → A) → A} (hm : 3 ≤ m) (hw : IsSpecialWNU w)
    (hsimple : ¬ ∃ θ : Congruence (oneOperationAlgebra w), ⊥ < θ ∧ θ < ⊤) :
    (∃ U : Set A, U ≠ Set.univ ∧ IsBinaryAbsorber (oneOperationAlgebra w) U) ∨
    (∃ C : Set A, C ≠ Set.univ ∧ C.Nonempty ∧ IsOneOperationCenter w C) ∨
    IsPolynomiallyComplete (oneOperationAlgebra w) ∨
    (∃ p : Nat, p.Prime ∧ p ∣ m - 1 ∧
      Nonempty (AlgIso (oneOperationAlgebra w)
        (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)))) := by
  classical
  by_cases hba : ∃ U : Set A, U ≠ Set.univ ∧ IsBinaryAbsorber (oneOperationAlgebra w) U
  · exact Or.inl hba
  right
  have hnoba : HasNoProperBinaryAbsorber (oneOperationAlgebra w) :=
    fun U hU => by_contra fun hproper => hba ⟨U, hproper, hU⟩
  have hcenter (B : Set (A × A)) (hproper : B ≠ Set.univ)
      (hB : IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra w) B)
      (hsub : IsSubdirect B) (hfull : (fullRows B).Nonempty) :
      ∃ C : Set A, C ≠ Set.univ ∧ C.Nonempty ∧ IsOneOperationCenter w C := by
    refine ⟨fullRows B, fullRows_ne_univ hproper, hfull, ?_⟩
    exact (isOneOperationCenter_iff w _).mpr
      ⟨hw, A, inferInstance, inferInstance, w, B, hw, hnoba, hB, hsub, rfl⟩
  by_cases hpc : IsPolynomiallyComplete (oneOperationAlgebra w)
  · exact Or.inr (Or.inl hpc)
  obtain ⟨n, R, hn, _, hRproper, hpw, _, hconst, hproj, k, f, _, hf⟩ :=
    existsPolynomialObstruction w hm hw.1.2.1 hpc
  have hid : ∀ a, w (fun _ => a) = a := hw.1.2.1.2
  have hR : IsSubuniverse (Algebra.pi fun _ : Fin n => oneOperationAlgebra w) R :=
    fun _ => hpw
  have homit (i : Fin n) (x : Fin n → A) := omitCoordinate hproj i x
  by_cases hmultiple : ∃ (i : Fin n) (x y : Fin n → A), x ∈ R ∧ y ∈ R ∧
    x i ≠ y i ∧ ∀ j ≠ i, x j = y j
  · rcases multipleFiber w R hm hn hid hR hRproper homit hmultiple with hc | hB
    · exact False.elim (hsimple hc)
    · obtain ⟨B, hproper, hB, hsub, hfull⟩ := hB
      exact Or.inl (hcenter B hproper hB hsub hfull)
  have hsingle (i : Fin n) (x : Fin n → A) : ∃! y, y ∈ R ∧ ∀ j ≠ i, y j = x j := by
    obtain ⟨y, hy, hyx⟩ := homit i x
    refine ⟨y, ⟨hy, hyx⟩, fun z ⟨hz, hzx⟩ => ?_⟩
    have hagree : ∀ j ≠ i, z j = y j := fun j hj => (hzx j hj).trans (hyx j hj).symm
    funext j
    by_cases hj : j = i
    · subst j
      exact not_not.mp fun hne => hmultiple ⟨i, z, y, hz, hy, hne, hagree⟩
    · exact hagree j hj
  -- At arity two the constant tuples exhaust a relation with unique completions.
  have hn₃ : 3 ≤ n := by
    by_contra! h
    have heq : n = 2 := by omega
    subst n
    exact hf (preserves_of_binary_singletons hconst hsingle f)
  have hproj' (I : Set (Fin n)) (hI : I ≠ Set.univ) (x : Fin n → A) :
      ∃ y ∈ R, ∀ j ∈ I, y j = x j := by
    obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem I).mp hI
    obtain ⟨y, hy, hyx⟩ := homit i x
    exact ⟨y, hy, fun j hj => hyx j (fun h => hi (h ▸ hj))⟩
  rcases singletonFibersAlternatives w R hm hid hn₃ hR hRproper hproj' hsingle with hB | hG
  · obtain ⟨B, hproper, hB, hsub, hfull⟩ := hB
    exact Or.inl (hcenter B hproper hB hsub hfull)
  · obtain ⟨G, hG⟩ := hG
    let _ := G
    exact Or.inr (Or.inr (primeSum_of_simple hw (sum_of_equalSums hw hG) hsimple))


private theorem nontrivial_quotient {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    {θ : Congruence M} (hθ : θ < ⊤) : Nontrivial (Quotient θ.toSetoid) := by
  classical
  by_contra! h
  apply hθ.ne
  apply Congruence.ext
  intro a b
  refine ⟨fun _ => Congruence.top_rel a b, fun _ => ?_⟩
  exact (θ.quotientMap_eq_iff a b).mp (Subsingleton.elim _ _)

private theorem card_quotient_lt {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A}
    {θ : Congruence M} (hθ : ⊥ < θ) : Nat.card (Quotient θ.toSetoid) < Nat.card A := by
  have hinj : ¬ Function.Injective θ.quotientMap := by
    intro h
    apply hθ.ne'
    apply Congruence.ext
    intro a b
    rw [Congruence.bot_rel_iff, ← θ.quotientMap_eq_iff]
    exact ⟨fun hab => h hab, congrArg θ.quotientMap⟩
  apply lt_of_le_of_ne (Nat.card_le_card_of_surjective _ θ.quotientMap_surjective)
  intro heq
  exact hinj ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨θ.quotientMap_surjective, heq.symm⟩).1

private theorem pcQuotient_of_surjective {S : Signature.{s}} {A : Type u} {B : Type v}
    [Nontrivial B] {M : Algebra S A} {N : Algebra S B} (f : Hom M N)
    (hf : Function.Surjective f) (hpc : IsPolynomiallyComplete N) :
    ∃ θ : Congruence M, Nontrivial (Quotient θ.toSetoid) ∧
      IsPolynomiallyComplete θ.quotientAlgebra := by
  let e := f.quotientKerIsoOfSurjective hf
  exact ⟨f.ker, e.toEquiv.symm.injective.nontrivial, polynomiallyComplete_of_iso e hpc⟩

/-- A nonsingleton finite special WNU algebra has a proper binary absorber, a
proper nonempty center, a nontrivial polynomially complete quotient, or a
nontrivial quotient given by summation over a prime field. -/
theorem structuralAlternatives {A : Type u} [Finite A] [Nontrivial A] {m : Nat}
    (w : (Fin m → A) → A) (hm : 3 ≤ m) (hw : IsSpecialWNU w) :
    (∃ U : Set A, U ≠ Set.univ ∧ IsBinaryAbsorber (oneOperationAlgebra w) U) ∨
    (∃ C : Set A, C ≠ Set.univ ∧ C.Nonempty ∧ IsOneOperationCenter w C) ∨
    (∃ θ : Congruence (oneOperationAlgebra w),
      Nontrivial (Quotient θ.toSetoid) ∧ IsPolynomiallyComplete θ.quotientAlgebra) ∨
    (∃ θ : Congruence (oneOperationAlgebra w),
      Nontrivial (Quotient θ.toSetoid) ∧
      ∃ p : Nat, p.Prime ∧ p ∣ m - 1 ∧ Nonempty
        (AlgIso θ.quotientAlgebra
          (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)))) := by
  classical
  induction hcard : Nat.card A using Nat.strong_induction_on generalizing A with
  | h d ih =>
    have primeQuotient {p : Nat} (hp : p.Prime) (hdvd : p ∣ m - 1)
        (f : Hom (oneOperationAlgebra w)
          (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i)))
        (hf : Function.Surjective f) :
        ∃ θ : Congruence (oneOperationAlgebra w),
          Nontrivial (Quotient θ.toSetoid) ∧ ∃ p : Nat, p.Prime ∧ p ∣ m - 1 ∧ Nonempty
            (AlgIso θ.quotientAlgebra
              (oneOperationAlgebra (fun x : Fin m → ZMod p => ∑ i, x i))) := by
      have : Fact p.Prime := ⟨hp⟩
      let e := f.quotientKerIsoOfSurjective hf
      exact ⟨f.ker, e.toEquiv.symm.injective.nontrivial, p, hp, hdvd, ⟨e⟩⟩
    by_cases hex : ∃ θ : Congruence (oneOperationAlgebra w), ⊥ < θ ∧ θ < ⊤
    · obtain ⟨θ, hbot, htop⟩ := hex
      have hlt : Nat.card (Quotient θ.toSetoid) < d := hcard ▸ card_quotient_lt hbot
      have : Nontrivial (Quotient θ.toSetoid) := nontrivial_quotient htop
      let v := θ.quotientAlgebra.op ()
      let q : Hom (oneOperationAlgebra w) (oneOperationAlgebra v) :=
        { toFun := θ.quotientMap
          map_op' := fun σ x => by
            cases σ
            exact θ.quotientMap.map_op () x }
      have hq : Function.Surjective q := θ.quotientMap_surjective
      have hv := specialWNU_of_surjective q hq hw
      rcases ih (Nat.card (Quotient θ.toSetoid)) hlt v hv rfl with hba | hc | hpc | hp
      · obtain ⟨U, hproper, hU⟩ := hba
        exact Or.inl ⟨q ⁻¹' U, preimage_ne_univ hq hproper, binaryAbsorber_preimage q hq hU⟩
      · obtain ⟨C, hproper, hne, hC⟩ := hc
        exact Or.inr (Or.inl ⟨q ⁻¹' C, preimage_ne_univ hq hproper, hne.preimage hq,
          center_preimage q hq hw hC⟩)
      · obtain ⟨ψ, hnt, hψ⟩ := hpc
        exact Or.inr (Or.inr (Or.inl (pcQuotient_of_surjective
          (ψ.quotientMap.comp q) (ψ.quotientMap_surjective.comp hq) hψ)))
      · obtain ⟨ψ, _, p, hp, hdvd, ⟨e⟩⟩ := hp
        exact Or.inr (Or.inr (Or.inr (primeQuotient hp hdvd
          (e.toHom.comp (ψ.quotientMap.comp q))
          (e.toEquiv.surjective.comp (ψ.quotientMap_surjective.comp hq)))))
    · rcases simpleAlternatives hm hw hex with hba | hc | hpc | hp
      · exact Or.inl hba
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (Or.inl (pcQuotient_of_surjective
          (Hom.id _) Function.surjective_id hpc)))
      · obtain ⟨p, hp, hdvd, ⟨e⟩⟩ := hp
        exact Or.inr (Or.inr (Or.inr (primeQuotient hp hdvd e.toHom e.toEquiv.surjective)))

end TopicsUA.CSP
