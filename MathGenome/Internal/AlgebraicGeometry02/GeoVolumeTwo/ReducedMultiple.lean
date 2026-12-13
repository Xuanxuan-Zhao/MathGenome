import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ReducedMultiple
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

open IsLocalRing AdvCommAlg.Normality GeoVolumeTwo.RegDepth
universe u
namespace GeoVolumeTwo.ReducedMultiple
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A]
private abbrev pr (x : A) := Ideal.span {x}

private lemma one {x : A} (hx : x ≠ 0) {P : Ideal A}
    (hp : P ∈ (pr x).minimalPrimes) : P.height = 1 := by
  have := hp.1.1
  refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp) ?_
  have h : (⊥ : Ideal A) < P := bot_lt_iff_ne_bot.mpr fun e =>
    hx (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp (hp.1.2.trans e.le)))
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime h

omit [IsNoetherianRing A] [IsDomain A] in
private lemma maxHeight (hd : ringKrullDim A = 2) : (maximalIdeal A).height = 2 := by
  apply WithBot.coe_injective
  rw [maximalIdeal_height_eq_ringKrullDim, hd]
  rfl

private lemma parameters (hd : ringKrullDim A = 2) {a : A} (ha : a ≠ 0)
    (hu : ¬ IsUnit a) : ∃ g ∈ maximalIdeal A,
      maximalIdeal A ∈ (pr a ⊔ pr g).minimalPrimes := by
  have h : ¬ (↑(maximalIdeal A) : Set A) ⊆
      ⋃ P ∈ (pr a).minimalPrimes, (P : Set A) := by
    intro H
    obtain ⟨P,hP,hle⟩ := (Ideal.subset_union_prime_finite
      (Ideal.finite_minimalPrimes_of_isNoetherianRing A (pr a)) (f := id) ⊥ ⊥
        (fun _ hp _ _ => hp.1.1)).mp H
    have e : maximalIdeal A = P := le_antisymm hle (le_maximalIdeal hP.1.1.ne_top)
    have := one ha hP
    rw [← e, maxHeight hd] at this
    exact absurd this (by decide)
  obtain ⟨g,hg,hn⟩ := Set.not_subset.mp h
  refine ⟨g,hg,⟨inferInstance, sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hu)
    ((Ideal.span_singleton_le_iff_mem _).mpr hg)⟩, ?_⟩
  rintro Q ⟨hq,hq'⟩ hle
  obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hq' : pr a ≤ Q)
  have := hP.1.1
  have hlt : P < Q := lt_of_le_of_ne hPQ fun e => hn (Set.mem_iUnion₂.mpr
    ⟨P,hP,e.symm ▸ (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans hq' : pr g ≤ Q)⟩)
  by_contra he
  have H := (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime hlt) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge hle he))
  rw [one ha hP, maxHeight hd] at H
  exact absurd H (by decide)

omit [IsDomain A] in
private lemma avoids (hd : ringKrullDim A = 2) {b g : A}
    (hm : maximalIdeal A ∈ (pr b ⊔ pr g).minimalPrimes) :
    b ≠ 0 ∧ ∀ P ∈ (pr b).minimalPrimes, g ∉ P := by
  have hne : ∀ x : A, maximalIdeal A ∉ (pr x).minimalPrimes := by
    intro x hx
    have H := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hx
    rw [maxHeight hd] at H
    exact absurd H (by decide)
  constructor
  · rintro rfl
    exact hne g (by simpa [pr] using hm)
  · intro P hp hg
    have e : maximalIdeal A = P := le_antisymm (hm.2 ⟨hp.1.1, sup_le hp.1.2 ((Ideal.span_singleton_le_iff_mem _).mpr hg)⟩
      (le_maximalIdeal hp.1.1.ne_top)) (le_maximalIdeal hp.1.1.ne_top)
    exact hne b (by rwa [e])

/- Minimize the image of the radical in the fixed Artinian quotient.
Since g avoids the minimal primes of b, a multiple g*t in the radical
forces t into it as well. Nakayama then lifts minimality to A. -/
omit [IsDomain A] in
private lemma minimize (hd : ringKrullDim A = 2) {a g : A} (hg : g ∈ maximalIdeal A)
    (hm : maximalIdeal A ∈ (pr a ⊔ pr g).minimalPrimes) :
    ∃ b : A, pr b ⊔ pr g = pr a ⊔ pr g ∧ (pr b).radical ≤ (pr a).radical ∧
      ∀ c : A, pr c ⊔ pr g = pr b ⊔ pr g → (pr c).radical ≤ (pr b).radical →
        (pr b).radical ≤ (pr c).radical := by
  let I := pr a ⊔ pr g
  have := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hm
  let f := Ideal.Quotient.mk I
  let S : Set (Ideal (A ⧸ I)) := {J | ∃ b : A, pr b ⊔ pr g = I ∧
    (pr b).radical ≤ (pr a).radical ∧ (pr b).radical.map f = J}
  obtain ⟨_, ⟨b,hb,hle,rfl⟩, hmin⟩ := IsArtinian.set_has_minimal S
    ⟨_,a,rfl,le_rfl,rfl⟩
  refine ⟨b,hb,hle,?_⟩
  intro c hc hcb
  have he := eq_of_le_of_not_lt (Ideal.map_mono (f := f) hcb)
    (hmin _ ⟨c,hc.trans hb,hcb.trans hle,rfl⟩)
  have H : (pr b).radical ≤ (pr c).radical ⊔ pr g := by
    have H' : (pr b).radical ≤ ((pr c).radical.map f).comap f :=
      Ideal.map_le_iff_le_comap.mp he.ge
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, ← hb, ← hc, ← sup_assoc,
      sup_eq_left.mpr Ideal.le_radical] at H'
    exact H'
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := pr g)
    (IsNoetherian.noetherian _)
  · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hg
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (H hx)
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hz
  refine Submodule.mem_sup.mpr ⟨y,hy,_,?_,rfl⟩
  rw [smul_eq_mul]
  apply Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
  have hgt := ((pr b).radical.add_mem_iff_right (hcb hy)).mp hx
  rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf] at hgt ⊢
  intro P hp
  exact (hp.1.1.mem_or_mem (hgt hp)).resolve_left
    ((avoids hd (by rw [hb]; exact hm)).2 P hp)

omit [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] in
private lemma separate {b : A} {P : Ideal A} (hp : P ∈ (pr b).minimalPrimes)
    (S : Set (Ideal A)) (hs : S.Finite) (h : S ⊆ (pr b).minimalPrimes) (hn : P ∉ S) :
    ∃ r : A, r ∉ P ∧ ∀ Q ∈ S, r ∈ Q := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, fun e => hp.1.1.ne_top (P.eq_top_of_isUnit_mem e isUnit_one), by simp⟩
  | @insert Q S hQ hs ih =>
    have hq := h (Set.mem_insert Q S)
    obtain ⟨r,hr,hr'⟩ := ih ((Set.subset_insert _ _).trans h) (fun e => hn (Set.mem_insert_of_mem _ e))
    have hle : ¬ Q ≤ P := fun e => hn (Set.mem_insert_iff.mpr
      (Or.inl (le_antisymm (hp.2 hq.1 e) e)))
    obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp (show ¬ (Q : Set A) ⊆ P from hle)
    refine ⟨r*t,fun e => (hp.1.1.mem_or_mem e).elim hr ht',?_⟩
    intro J hJ
    rcases Set.mem_insert_iff.mp hJ with rfl|hj
    · exact J.mul_mem_left _ ht
    · exact J.mul_mem_right _ (hr' J hj)

private def second (P : Ideal A) (hp : P.IsPrime) : Ideal A :=
  letI := hp
  let B := Localization.AtPrime P
  ((maximalIdeal B)^2).comap (algebraMap A B)

variable [IsIntegrallyClosed A]

private lemma tangent {b : A} (hb : b ≠ 0) {P : Ideal A} (hp : P ∈ (pr b).minimalPrimes) :
    ∃ x ∈ P, x ∉ second P hp.1.1 := by
  have := hp.1.1
  let B := Localization.AtPrime P
  have hD : IsDiscreteValuationRing B := heightOne_dvr A
    ((normal_iff_integrallyClosed A).mpr inferInstance) ⟨P,hp.1.1⟩ (one hb hp)
  by_contra! h
  have H : P.map (algebraMap A B) ≤ (maximalIdeal B)^2 :=
    Ideal.map_le_iff_le_comap.mpr (fun x hx => h x hx)
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal, sq] at H
  apply IsDiscreteValuationRing.not_a_field B
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal B) _
    (IsNoetherian.noetherian _)
  · rwa [smul_eq_mul]
  · rw [jacobson_eq_maximalIdeal _ bot_ne_top]

/-- Adjust the linear term at P by adding g*r²*x. The separator r vanishes
at the other minimal primes, so their linear terms are unchanged. -/
private lemma perturb {b g : A} (hb : b ≠ 0)
    (hg : ∀ P ∈ (pr b).minimalPrimes, g ∉ P)
    (S : Set (Ideal A)) (hs : S.Finite) (h : S ⊆ (pr b).minimalPrimes) :
    ∃ c : A, c - b ∈ pr g ∧ c ∈ (pr b).radical ∧
      ∀ P (hp : P ∈ S), c ∉ second P (h hp).1.1 := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨b, by simp, Ideal.le_radical (Ideal.subset_span (by simp)), by simp⟩
  | @insert P S hn hs ih =>
    have hp := h (Set.mem_insert P S)
    have := hp.1.1
    obtain ⟨c,hc,hc',good⟩ := ih ((Set.subset_insert _ _).trans h)
    by_cases e : c ∈ second P hp.1.1
    · obtain ⟨x,hx,hx'⟩ := tangent hb hp
      let T := (pr b).minimalPrimes \ {P}
      obtain ⟨r,hr,hr'⟩ := separate hp T
        ((Ideal.finite_minimalPrimes_of_isNoetherianRing A _).sdiff) Set.sdiff_subset (by simp [T])
      let t := g * r^2
      have ht : t ∉ P := fun H => (hp.1.1.mem_or_mem H).elim (hg P hp)
        (fun H' => hr (hp.1.1.mem_of_pow_mem 2 H'))
      refine ⟨c + t*x, ?_, (pr b).radical.add_mem hc' ?_, ?_⟩
      · rw [add_sub_right_comm]
        exact (pr g).add_mem hc (Ideal.mem_span_singleton.mpr
          ((dvd_mul_right g (r^2)).trans (dvd_mul_right t x)))
      · rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
        intro Q hQ
        by_cases eq : Q = P
        · subst Q; exact P.mul_mem_left _ hx
        exact Q.mul_mem_right _ (Q.mul_mem_left _ (Q.pow_mem_of_mem
          (hr' Q ⟨hQ,eq⟩) 2 (by decide)))
      intro Q hQ H
      rcases Set.mem_insert_iff.mp hQ with rfl|hq
      · have H' := ((second Q hp.1.1).add_mem_iff_right e).mp H
        let B := Localization.AtPrime Q
        have u := (IsLocalization.AtPrime.isUnit_to_map_iff B Q t).mpr ht
        change algebraMap A B (t*x) ∈ (maximalIdeal B)^2 at H'
        rw [map_mul] at H'
        exact hx' ((Ideal.unit_mul_mem_iff_mem _ u).mp H')
      · apply good Q hq
        apply (Ideal.add_mem_iff_left _ ?_).mp H
        have hqp := h (Set.mem_insert_of_mem _ hq)
        have := hqp.1.1
        let B := Localization.AtPrime Q
        change algebraMap A B (t*x) ∈ (maximalIdeal B)^2
        unfold t
        rw [map_mul,map_mul,map_pow,sq,pow_two]
        have hrq := (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q r).mpr
          (hr' Q ⟨hqp, fun eq => hn (eq ▸ hq)⟩)
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hrq hrq))
    · refine ⟨c,hc,hc',?_⟩
      intro Q hQ
      rcases Set.mem_insert_iff.mp hQ with rfl|hq
      · exact e
      exact good Q hq

omit [IsIntegrallyClosed A] in
private lemma minimal_of_height {b : A} (hb : b ≠ 0) {P : Ideal A}
    [P.IsPrime] (hP : P.height = 1) (hle : pr b ≤ P) : P ∈ (pr b).minimalPrimes := by
  obtain ⟨Q,hQ,hqp⟩ := Ideal.exists_minimalPrimes_le hle
  have := hQ.1.1
  rcases hqp.eq_or_lt with eq|lt
  · rwa [← eq]
  have H := Ideal.height_add_one_le_of_lt_of_isPrime lt
  rw [one hb hQ,hP] at H
  exact absurd H (by decide)

/-- If a power of x is divisible by c, then x/c belongs to each height-one
localization, since c there is either a unit or a uniformizer. -/
private lemma reduced (hd : ringKrullDim A = 2) {b c : A} (hb : b ≠ 0) (hc : c ≠ 0)
    (he : (pr b).radical ≤ (pr c).radical)
    (good : ∀ P (hp : P ∈ (pr b).minimalPrimes), c ∉ second P hp.1.1) :
    IsReduced (A ⧸ pr c) := by
  have hn := (normal_iff_integrallyClosed A).mpr inferInstance
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  intro x hx
  let K := FractionRing A
  let f := algebraMap A K
  have hnz : f c ≠ 0 := fun e => hc (IsFractionRing.injective A K (e.trans (map_zero f).symm))
  suffices f x / f c ∈ (algebraMap A K).range by
    obtain ⟨t,ht⟩ := this
    exact Ideal.mem_span_singleton'.mpr ⟨t, IsFractionRing.injective A K
      (by rw [map_mul]; exact (eq_div_iff hnz).mp ht)⟩
  rw [heightOne_intersection_eq A K hn (by rw [hd]; exact zero_lt_two)]
  refine Subring.mem_iInf.mpr fun p => Subring.mem_iInf.mpr fun hp => ?_
  let P := p.asIdeal
  let B := Localization.AtPrime P
  let j := algebraMap A B
  have hdiv : j c ∣ j x := by
    by_cases h : c ∈ P
    · have hl : pr c ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr h
      have hrl := p.isPrime.radical_le_iff.mpr hl
      have hpb := minimal_of_height hb hp (Ideal.le_radical.trans (he.trans hrl))
      have hD : IsDiscreteValuationRing B := heightOne_dvr A hn p hp
      have hi : Irreducible (j c) := by
        refine ⟨(show j c ∈ maximalIdeal B from
          (IsLocalization.AtPrime.to_map_mem_maximal_iff B P c).mpr h), ?_⟩
        intro y z hyz
        by_contra! H
        apply good P hpb
        change j c ∈ (maximalIdeal B)^2
        rw [hyz,sq]
        exact Ideal.mul_mem_mul H.1 H.2
      rw [← Ideal.mem_span_singleton, ← hi.maximalIdeal_eq]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B P x).mpr (hrl hx)
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff B P c).mpr h).dvd
  obtain ⟨t,ht⟩ := hdiv
  refine ⟨t,(eq_div_iff hnz).mpr ?_⟩
  have H := congrArg (atPrimeToFractionField A K p) ht
  rw [map_mul, atPrimeToFractionField_algebraMap, atPrimeToFractionField_algebraMap] at H
  exact (mul_comm _ _).trans H.symm

omit [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A] in
private lemma sameIdeal {b c g : A} (h : c - b ∈ pr g) : pr c ⊔ pr g = pr b ⊔ pr g := by
  apply le_antisymm
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    exact Submodule.mem_sup.mpr ⟨b,Ideal.mem_span_singleton_self _,_,h,add_sub_cancel _ _⟩
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
    exact Submodule.mem_sup.mpr ⟨c,Ideal.mem_span_singleton_self _,_,(pr g).neg_mem h,
      by simp⟩

theorem exists_reduced_multiple (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A] (hd : ringKrullDim A = 2)
    (a : A) (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ c : A, c ≠ 0 ∧ IsReduced (A ⧸ Ideal.span {c}) ∧ ∃ n : ℕ, 0 < n ∧ a ∣ c ^ n := by
  obtain ⟨g,hg,hm⟩ := parameters hd ha hu
  obtain ⟨b,he,hle,hmin⟩ := minimize hd hg hm
  rw [← he] at hm
  obtain ⟨hb,avoid⟩ := avoids hd hm
  obtain ⟨c,hcg,hcb,good⟩ := perturb hb avoid _
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A (pr b)) (Set.Subset.refl _)
  have eq := sameIdeal hcg
  have hc := (avoids hd (b := c) (g := g) (by rwa [eq])).1
  have hrad := hmin c eq (Ideal.radical_le_radical_iff.mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr hcb))
  refine ⟨c,hc,reduced hd hb hc hrad good,?_⟩
  obtain ⟨n,hn⟩ := hle hcb
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  rw [pow_succ]
  exact dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp hn) _

end GeoVolumeTwo.ReducedMultiple
