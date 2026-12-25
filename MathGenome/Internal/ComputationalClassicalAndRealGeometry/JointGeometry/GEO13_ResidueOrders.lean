import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ResidueOrders
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13

abbrev ResidueOrder := Specs.JointGeometry.GEO13.ResidueOrder
abbrev nonnegativePullback := @Specs.JointGeometry.GEO13.nonnegativePullback
abbrev residueEvaluation := @Specs.JointGeometry.GEO13.residueEvaluation
abbrev residuePullback := @Specs.JointGeometry.GEO13.residuePullback

variable {A : Type*} [CommRing A]

theorem nonnegativePullback_prime_and_support {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (f : A →+* K) :
    IsPrimeCone (nonnegativePullback f) ∧
      (RingHom.ker f : Set A) = coneSupport (nonnegativePullback f) := by
  have hs : (RingHom.ker f : Set A) = coneSupport (nonnegativePullback f) := by
    ext a
    change f a = 0 ↔ (0 ≤ f a ∧ 0 ≤ f (-a))
    rw [map_neg, neg_nonneg]
    exact ⟨fun h => h ▸ ⟨le_rfl, le_rfl⟩, fun h => le_antisymm h.2 h.1⟩
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, RingHom.ker f, RingHom.ker_isPrime f, hs⟩, hs⟩
  · intro a
    change 0 ≤ f (a ^ 2)
    rw [map_pow]
    exact sq_nonneg _
  · intro a b ha hb
    change 0 ≤ f (a + b)
    rw [map_add]
    exact add_nonneg ha hb
  · intro a b ha hb
    change 0 ≤ f (a * b)
    rw [map_mul]
    exact mul_nonneg ha hb
  · change ¬ 0 ≤ f (-1)
    simp
  · intro a
    change 0 ≤ f a ∨ 0 ≤ f (-a)
    rw [map_neg, neg_nonneg]
    exact le_total _ _

private theorem residueEvaluation_eq_zero {p : Ideal A} [p.IsPrime] {a : A} :
    residueEvaluation p a = 0 ↔ a ∈ p := by
  change algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) (Ideal.Quotient.mk p a) = 0 ↔ a ∈ p
  rw [← map_zero (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))),
    (IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p))).eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

theorem residuePullback_support (o : ResidueOrder A) :
    (o.ideal : Set A) = coneSupport (residuePullback o) := by
  let _ := o.isPrime
  let _ := o.order
  let _ := o.ordered
  calc
    (o.ideal : Set A) = (RingHom.ker (residueEvaluation o.ideal) : Set A) :=
      Set.ext fun _ => residueEvaluation_eq_zero.symm
    _ = coneSupport (residuePullback o) :=
      (nonnegativePullback_prime_and_support (residueEvaluation o.ideal)).2

theorem residueQuotient_nonnegative (o : ResidueOrder A) :
    let _ := o.order
    (Ideal.Quotient.mk o.ideal) '' residuePullback o =
      {q : A ⧸ o.ideal | 0 ≤ algebraMap _ (FractionRing (A ⧸ o.ideal)) q} := by
  let _ := o.order
  ext q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  constructor
  · rintro ⟨b, hb, he⟩
    change 0 ≤ algebraMap (A ⧸ o.ideal) (FractionRing (A ⧸ o.ideal))
      (Ideal.Quotient.mk o.ideal b) at hb
    rwa [he] at hb
  · intro h
    exact ⟨a, h, rfl⟩

private theorem div_nonneg_iff_mul_nonneg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x y : K} (hy : y ≠ 0) :
    0 ≤ x / y ↔ 0 ≤ x * y := by
  have he : x / y * y ^ 2 = x * y := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hy]
  rw [← he, mul_nonneg_iff_of_pos_right (sq_pos_of_ne_zero hy)]

theorem residueFraction_sign (o : ResidueOrder A) (a b : A) (hb : b ∉ o.ideal) :
    let _ := o.isPrime
    let _ := o.order
    let f := residueEvaluation o.ideal
    let P := residuePullback o
    (0 ≤ f a / f b ↔ a * b ∈ P) ∧
    (0 < f a / f b ↔ a * b ∈ P ∧ -(a * b) ∉ P) ∧
    (f a / f b = 0 ↔ a ∈ o.ideal) ∧
    (f a / f b < 0 ↔ -(a * b) ∈ P ∧ a * b ∉ P) := by
  let _ := o.isPrime
  let _ := o.order
  let _ := o.ordered
  let f := residueEvaluation o.ideal
  have hb' : f b ≠ 0 := mt residueEvaluation_eq_zero.mp hb
  have hp : 0 ≤ f a / f b ↔ a * b ∈ residuePullback o := by
    change 0 ≤ f a / f b ↔ 0 ≤ f (a * b)
    rw [map_mul, div_nonneg_iff_mul_nonneg hb']
  have hn : f a / f b ≤ 0 ↔ -(a * b) ∈ residuePullback o := by
    change f a / f b ≤ 0 ↔ 0 ≤ f (-(a * b))
    rw [map_neg, neg_nonneg, map_mul, ← neg_nonneg, ← neg_div,
      div_nonneg_iff_mul_nonneg hb', neg_mul, neg_nonneg]
  refine ⟨hp, ?_, ?_, ?_⟩
  · rw [lt_iff_le_not_ge, hp, hn]
  · rw [div_eq_zero_iff, or_iff_left hb', residueEvaluation_eq_zero]
  · rw [lt_iff_le_not_ge, hp, hn]

section Quotient

variable {P : Set A} {p : Ideal A}
variable (hs : (p : Set A) = coneSupport P)

include hs in
private theorem mem_cone_of_same_coset (h : IsPreordering P) {a b : A}
    (he : Ideal.Quotient.mk p a = Ideal.Quotient.mk p b) (hb : b ∈ P) : a ∈ P := by
  have hp : a - b ∈ (p : Set A) := (Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).mp he
  rw [hs] at hp
  have ha : a - b ∈ P := hp.1
  simpa using h.2.1 ha hb

include hs in
private theorem mem_quotientCone_iff (h : IsPreordering P) (a : A) :
    Ideal.Quotient.mk p a ∈ Ideal.Quotient.mk p '' P ↔ a ∈ P :=
  ⟨fun ⟨_, hb, he⟩ => mem_cone_of_same_coset hs h he.symm hb, fun ha => ⟨a, ha, rfl⟩⟩

private def quotientCone (hs : (p : Set A) = coneSupport P) (h : IsPrimeCone P) : RingPreordering (A ⧸ p) :=
  RingPreordering.mk' (Ideal.Quotient.mk p '' P)
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, h.1.1.2.1 ha hb, map_add _ _ _⟩)
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, h.1.1.2.2 ha hb, map_mul _ _ _⟩)
    (by
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨a * a, by simpa only [pow_two] using h.1.1.1 a, map_mul _ _ _⟩)
    (by
      rw [← map_one (Ideal.Quotient.mk p), ← map_neg, mem_quotientCone_iff hs h.1.1]
      exact h.1.2)

private theorem quotientCone_total (hs : (p : Set A) = coneSupport P) (h : IsPrimeCone P) (q : A ⧸ p) :
    q ∈ quotientCone hs h ∨ -q ∈ quotientCone hs h := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [quotientCone, RingPreordering.mem_mk', ← map_neg, mem_quotientCone_iff hs h.1.1]
  exact h.2.1 a

private theorem quotientCone_support_zero (hs : (p : Set A) = coneSupport P) (h : IsPrimeCone P) {q : A ⧸ p}
    (hq : q ∈ quotientCone hs h) (hnq : -q ∈ quotientCone hs h) : q = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [quotientCone, RingPreordering.mem_mk', ← map_neg,
    mem_quotientCone_iff hs h.1.1] at hq hnq
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Set.ext_iff.mp hs a |>.mpr ⟨hq, hnq⟩

end Quotient

section FractionCone

variable {D : Type*} [CommRing D] [IsDomain D]
local notation "F" => FractionRing D
local notation "ι" => algebraMap D (FractionRing D)

private def squareDenominatorCone (T : RingPreordering D) : Set F :=
  {x | ∃ c : D, c ≠ 0 ∧ ∃ t ∈ T, x * ι c ^ 2 = ι t}

private def fractionCone (T : RingPreordering D)
    (hzero : ∀ {x : D}, x ∈ T → -x ∈ T → x = 0) : RingPreordering F :=
  RingPreordering.mk' (squareDenominatorCone T)
    (by
      rintro x y ⟨c, hc, t, ht, he⟩ ⟨d, hd, s, hs, hf⟩
      refine ⟨c * d, mul_ne_zero hc hd, t * d ^ 2 + s * c ^ 2,
        add_mem (mul_mem ht (T.pow_two_mem _)) (mul_mem hs (T.pow_two_mem _)), ?_⟩
      calc
        (x + y) * ι (c * d) ^ 2 = (x * ι c ^ 2) * ι d ^ 2 + (y * ι d ^ 2) * ι c ^ 2 := by
          rw [map_mul]
          ring
        _ = _ := by rw [he, hf]; simp only [map_add, map_mul, map_pow])
    (by
      rintro x y ⟨c, hc, t, ht, he⟩ ⟨d, hd, s, hs, hf⟩
      refine ⟨c * d, mul_ne_zero hc hd, t * s, mul_mem ht hs, ?_⟩
      calc
        (x * y) * ι (c * d) ^ 2 = (x * ι c ^ 2) * (y * ι d ^ 2) := by
          rw [map_mul]
          ring
        _ = _ := by rw [he, hf, map_mul])
    (by
      intro x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective D x
      have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := F) hb
      refine ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp hb, a ^ 2, T.pow_two_mem _, ?_⟩
      rw [← pow_two, ← mul_pow, div_mul_cancel₀ _ hb', map_pow])
    (by
      rintro ⟨c, hc, t, ht, he⟩
      have ht' : -(c ^ 2) = t := (IsFractionRing.injective D F) (by
        simpa only [map_neg, map_pow, neg_one_mul] using he)
      exact (pow_ne_zero 2 hc) (hzero (T.pow_two_mem c) (ht'.symm ▸ ht)))

private theorem div_mem_fractionCone (T : RingPreordering D)
    (htotal : ∀ x : D, x ∈ T ∨ -x ∈ T)
    (hzero : ∀ {x : D}, x ∈ T → -x ∈ T → x = 0) (a b : D) (hb : b ≠ 0) :
    ι a / ι b ∈ fractionCone T hzero ↔ a * b ∈ T := by
  have hinj := IsFractionRing.injective D F
  have hb' : ι b ≠ 0 := (map_ne_zero_iff ι hinj).2 hb
  have he : ι a / ι b * ι b ^ 2 = ι (a * b) := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hb', map_mul]
  change (∃ c : D, c ≠ 0 ∧ ∃ t ∈ T, ι a / ι b * ι c ^ 2 = ι t) ↔ a * b ∈ T
  refine ⟨?_, fun h => ⟨b, hb, a * b, h, he⟩⟩
  rintro ⟨c, hc, t, ht, hf⟩
  have hcross : (a * b) * c ^ 2 = t * b ^ 2 := hinj (by
    simp only [map_mul, map_pow, ← he, ← hf]
    ring)
  have hmem : (a * b) * c ^ 2 ∈ T := hcross ▸ mul_mem ht (T.pow_two_mem _)
  rcases htotal (a * b) with h | h
  · exact h
  · have hn : -((a * b) * c ^ 2) ∈ T := by
      rw [← neg_mul]
      exact mul_mem h (T.pow_two_mem c)
    have hab := (mul_eq_zero.mp (hzero hmem hn)).resolve_right (pow_ne_zero 2 hc)
    rw [hab]
    exact zero_mem _

private theorem fractionCone_total (T : RingPreordering D)
    (htotal : ∀ x : D, x ∈ T ∨ -x ∈ T)
    (hzero : ∀ {x : D}, x ∈ T → -x ∈ T → x = 0) (x : F) :
    x ∈ fractionCone T hzero ∨ -x ∈ fractionCone T hzero := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective D x
  rw [← neg_div, ← map_neg, div_mem_fractionCone T htotal hzero a b
    (mem_nonZeroDivisors_iff_ne_zero.mp hb),
    div_mem_fractionCone T htotal hzero (-a) b (mem_nonZeroDivisors_iff_ne_zero.mp hb), neg_mul]
  exact htotal _

end FractionCone

section FieldOrder

variable {K : Type*} [Field K]

@[instance_reducible]
private noncomputable def orderOfCone (T : RingPreordering K)
    (htotal : ∀ x : K, x ∈ T ∨ -x ∈ T) : LinearOrder K := by
  classical
  exact
    { le := fun x y => y - x ∈ T
      le_refl := fun x => by simp
      le_trans := by
        intro x y z hxy hyz
        have he : z - x = y - x + (z - y) := by abel
        rw [he]
        exact add_mem hxy hyz
      le_antisymm := by
        intro x y hxy hyx
        apply (sub_eq_zero.mp ?_).symm
        apply T.eq_zero_of_mem_of_neg_mem hxy
        simpa only [neg_sub] using hyx
      le_total := fun x y => by simpa only [neg_sub] using htotal (y - x)
      toDecidableLE := Classical.decRel _ }

private theorem orderOfCone_nonnegative (T : RingPreordering K)
    (htotal : ∀ x : K, x ∈ T ∨ -x ∈ T) (x : K) :
    letI := orderOfCone T htotal
    0 ≤ x ↔ x ∈ T := by
  change x - 0 ∈ T ↔ x ∈ T
  rw [sub_zero]

private theorem orderOfCone_ordered (T : RingPreordering K)
    (htotal : ∀ x : K, x ∈ T ∨ -x ∈ T) :
    letI := orderOfCone T htotal
    IsStrictOrderedRing K := by
  let _ := orderOfCone T htotal
  let _ : IsOrderedAddMonoid K :=
    { add_le_add_left := by
        intro a b h c
        change b - a ∈ T at h
        change b + c - (a + c) ∈ T
        rwa [show b + c - (a + c) = b - a by abel] }
  let _ : ZeroLEOneClass K := ⟨(orderOfCone_nonnegative T htotal 1).2 (one_mem T)⟩
  let _ : IsOrderedRing K := IsOrderedRing.of_mul_nonneg fun a b ha hb =>
    (orderOfCone_nonnegative T htotal (a * b)).2
      (mul_mem ((orderOfCone_nonnegative T htotal a).1 ha)
        ((orderOfCone_nonnegative T htotal b).1 hb))
  infer_instance

end FieldOrder

private theorem residueEvaluation_div_surjective (p : Ideal A) [p.IsPrime]
    (x : FractionRing (A ⧸ p)) :
    ∃ a b : A, b ∉ p ∧ residueEvaluation p a / residueEvaluation p b = x := by
  obtain ⟨u, v, hv, he⟩ := IsFractionRing.div_surjective (A ⧸ p) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨a, b, mt Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hv), he⟩

private theorem residuePullback_injective : Function.Injective (residuePullback (A := A)) := by
  intro o₁ o₂ he
  have hi : o₁.ideal = o₂.ideal := SetLike.coe_injective
    ((residuePullback_support o₁).trans
      ((congrArg coneSupport he).trans (residuePullback_support o₂).symm))
  rcases o₁ with ⟨p, hp, O₁, h₁⟩
  rcases o₂ with ⟨q, hq, O₂, h₂⟩
  change p = q at hi
  subst q
  suffices hO : O₁ = O₂ by
    subst O₂
    rfl
  let _ := hp
  have nonneg (x : FractionRing (A ⧸ p)) : O₁.le 0 x ↔ O₂.le 0 x := by
    obtain ⟨a, b, hb, rfl⟩ := residueEvaluation_div_surjective p x
    exact ((residueFraction_sign ⟨p, hp, O₁, h₁⟩ a b hb).1).trans
      (he ▸ ((residueFraction_sign ⟨p, hq, O₂, h₂⟩ a b hb).1).symm)
  have compare (O : LinearOrder (FractionRing (A ⧸ p)))
      (hO : letI := O; IsStrictOrderedRing (FractionRing (A ⧸ p)))
      (x y : FractionRing (A ⧸ p)) : O.le x y ↔ O.le 0 (y - x) := by
    let _ := O
    let _ := hO
    exact sub_nonneg.symm
  exact LinearOrder.ext fun x y =>
    (compare O₁ h₁ x y).trans ((nonneg (y - x)).trans (compare O₂ h₂ x y).symm)

private theorem residuePullback_surj {P : Set A} (h : IsPrimeCone P) :
    ∃ o : ResidueOrder A, residuePullback o = P := by
  obtain ⟨p, hp, hs⟩ := h.2.2
  let _ := hp
  let T := quotientCone hs h
  let S := fractionCone T (quotientCone_support_zero hs h)
  let total : ∀ x : FractionRing (A ⧸ p), x ∈ S ∨ -x ∈ S :=
    fractionCone_total T (quotientCone_total hs h) (quotientCone_support_zero hs h)
  let o : ResidueOrder A := ⟨p, hp, orderOfCone S total, orderOfCone_ordered S total⟩
  refine ⟨o, Set.ext fun a => ?_⟩
  refine (orderOfCone_nonnegative S total (residueEvaluation p a)).trans ?_
  let f := algebraMap (A ⧸ p) (FractionRing (A ⧸ p))
  have hdiv := div_mem_fractionCone T (quotientCone_total hs h)
    (quotientCone_support_zero hs h) (Ideal.Quotient.mk p a) 1 one_ne_zero
  have hm : residueEvaluation p a ∈ S ↔ Ideal.Quotient.mk p a ∈ T := by
    change f (Ideal.Quotient.mk p a) ∈ fractionCone T (quotientCone_support_zero hs h) ↔ _
    simpa only [map_one, div_one, mul_one] using hdiv
  exact hm.trans (mem_quotientCone_iff hs h.1.1 a)

theorem residuePullback_bijOn :
    Set.BijOn (residuePullback (A := A)) Set.univ {P | IsPrimeCone P} := by
  refine ⟨?_, residuePullback_injective.injOn, ?_⟩
  · intro o _
    let _ := o.isPrime
    let _ := o.order
    let _ := o.ordered
    exact (nonnegativePullback_prime_and_support (residueEvaluation o.ideal)).1
  · intro P h
    obtain ⟨o, ho⟩ := residuePullback_surj h
    exact ⟨o, Set.mem_univ _, ho⟩

end JointGeometry.GEO13
