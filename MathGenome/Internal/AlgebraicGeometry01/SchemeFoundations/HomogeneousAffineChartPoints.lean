import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HomogeneousAffineChartPoints
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Tactic.LinearCombination

/-! The localization grading and the points of a standard projective chart. -/

namespace SchemeFoundations.HomogeneousAffineChartPoints

open scoped DirectSum BigOperators
open Specs.SchemeFoundations.HomogeneousAffineChartPoints (fraction fractions)

variable {B σ : Type*} [CommRing B] [SetLike σ B]

/-- The degree-`r` piece of the ordinary localization. -/
abbrev piece (𝒜 : ℕ → σ) (f : B) (d : ℕ) (r : ℤ) :=
  Specs.SchemeFoundations.HomogeneousAffineChartPoints.piece 𝒜 f d r

/-- The degree-zero subring of the ordinary localization. -/
abbrev zeroPart (𝒜 : ℕ → σ) (f : B) (d : ℕ) :=
  Specs.SchemeFoundations.HomogeneousAffineChartPoints.zeroPart 𝒜 f d

private theorem fraction_zero (f : B) (m : ℕ) : fraction f 0 m = 0 :=
  Localization.mk_zero _

private theorem fraction_one (f : B) : fraction f 1 0 = 1 := by
  rw [fraction, show (⟨f ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers f) = 1 by
    ext; simp]
  exact Localization.mk_one

private theorem fraction_mul (f a b : B) (m n : ℕ) :
    fraction f a m * fraction f b n = fraction f (a * b) (m + n) := by
  rw [fraction, fraction, Localization.mk_mul, fraction]
  exact congrArg (Localization.mk (a * b)) (Subtype.ext (pow_add f m n).symm)

private theorem fraction_add (f a b : B) (m n : ℕ) :
    fraction f a m + fraction f b n = fraction f (f ^ n * a + f ^ m * b) (m + n) := by
  rw [fraction, fraction, Localization.add_mk, fraction]
  change Localization.mk (f ^ m * b + f ^ n * a) _ = _
  rw [add_comm]
  exact congrArg (Localization.mk (f ^ n * a + f ^ m * b))
    (Subtype.ext (pow_add f m n).symm)

private theorem fraction_neg (f a : B) (m : ℕ) : -fraction f a m = fraction f (-a) m :=
  Localization.neg_mk _ _

private theorem fraction_cancel_power (f b : B) (m n : ℕ) :
    fraction f (b * f ^ n) (m + n) = fraction f b m := by
  rw [← fraction_mul, show fraction f (f ^ n) n = 1 from Localization.mk_self (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f), mul_one]

private def fractionAddHom (f : B) (m : ℕ) : B →+ Localization.Away f where
  toFun b := fraction f b m
  map_zero' := fraction_zero f m
  map_add' a b := (Localization.add_mk_self a _ b).symm

private theorem fraction_sum {ι : Type*} (f : B) (m : ℕ) (s : Finset ι) (b : ι → B) :
    fraction f (∑ i ∈ s, b i) m = ∑ i ∈ s, fraction f (b i) m :=
  map_sum (fractionAddHom f m) b s

variable [AddSubgroupClass σ B] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {f : B} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)

include hf hd

/-- A fraction in the degree-`r` piece has a homogeneous numerator of degree `r + m * d`. -/
theorem mem_piece (r : ℤ) (x : Localization.Away f) :
    x ∈ piece 𝒜 f d r ↔ x ∈ fractions 𝒜 f d r := by
  let P : AddSubgroup (Localization.Away f) :=
    { carrier := fractions 𝒜 f d r
      zero_mem' := by
        let m := (-r).toNat
        have hm : -r ≤ (m : ℤ) := by dsimp [m]; omega
        have hdm : (m : ℤ) ≤ (m : ℤ) * (d : ℤ) :=
          le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)
        refine ⟨(r + (m : ℤ) * (d : ℤ)).toNat, m, 0, zero_mem _, ?_, ?_⟩
        · rw [Int.toNat_of_nonneg (by omega)]
          omega
        · exact (fraction_zero f m).symm
      add_mem' := by
        rintro _ _ ⟨k, m, a, ha, ham, rfl⟩ ⟨l, n, b, hb, hbn, rfl⟩
        have h₁ : ((n * d + k : ℕ) : ℤ) - ((m + n : ℕ) : ℤ) * (d : ℤ) = r := by
          push_cast
          linear_combination ham
        have hkl : n * d + k = m * d + l := by
          exact_mod_cast (show ((n * d + k : ℕ) : ℤ) = ((m * d + l : ℕ) : ℤ) by
            push_cast
            linear_combination ham - hbn)
        have h₂ := SetLike.mul_mem_graded (SetLike.pow_mem_graded n hf) ha
        have h₃ := SetLike.mul_mem_graded (SetLike.pow_mem_graded m hf) hb
        change f ^ n * a ∈ 𝒜 (n * d + k) at h₂
        change f ^ m * b ∈ 𝒜 (m * d + l) at h₃
        rw [← hkl] at h₃
        exact ⟨_, _, _, add_mem h₂ h₃, h₁, fraction_add f a b m n⟩
      neg_mem' := by
        rintro _ ⟨k, m, b, hb, hdeg, rfl⟩
        exact ⟨k, m, -b, neg_mem hb, hdeg, fraction_neg f b m⟩ }
  exact ⟨fun hx => (AddSubgroup.closure_le (K := P)).mpr (fun _ h => h) hx,
    fun hx => AddSubgroup.subset_closure hx⟩

/-- The integer-indexed pieces of the ordinary localization contain one in degree zero
and multiply by addition of degrees. -/
theorem isGradedMonoid : SetLike.GradedMonoid (piece 𝒜 f d) where
  one_mem := AddSubgroup.subset_closure
    ⟨0, 0, 1, SetLike.one_mem_graded 𝒜, by simp, (fraction_one f).symm⟩
  mul_mem := by
    intro r s x y hx hy
    obtain ⟨k, m, a, ha, ham, rfl⟩ := (mem_piece 𝒜 hf hd r x).mp hx
    obtain ⟨l, n, b, hb, hbn, rfl⟩ := (mem_piece 𝒜 hf hd s y).mp hy
    refine AddSubgroup.subset_closure
      ⟨k + l, m + n, a * b, SetLike.mul_mem_graded ha hb, ?_, fraction_mul f a b m n⟩
    push_cast
    linear_combination ham + hbn

/-- The degree-zero subring has exactly the elements of the zero graded piece. -/
theorem mem_zeroPart (x : Localization.Away f) :
    x ∈ zeroPart 𝒜 f d ↔ x ∈ piece 𝒜 f d 0 := by
  have := isGradedMonoid 𝒜 hf hd
  let S : Subring (Localization.Away f) :=
    { piece 𝒜 f d 0 with
      one_mem' := SetLike.one_mem_graded (piece 𝒜 f d)
      mul_mem' := by
        intro a b ha hb
        change a * b ∈ piece 𝒜 f d 0
        simpa only [add_zero] using SetLike.mul_mem_graded (A := piece 𝒜 f d) ha hb }
  exact ⟨fun hx => (Subring.closure_le (t := S)).mpr AddSubgroup.subset_closure hx,
    fun hx => Subring.subset_closure ((mem_piece 𝒜 hf hd 0 x).mp hx)⟩

/-- Summation of the homogeneous pieces is a bijection onto the ordinary localization. -/
theorem isInternal : DirectSum.IsInternal (piece 𝒜 f d) := by
  classical
  let C := piece 𝒜 f d
  change Function.Bijective (DirectSum.coeAddMonoidHom C)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    choose k m b hb hdeg hrep using
      fun r => (mem_piece 𝒜 hf hd r (a r)).mp (a r).property
    let N := a.support.sup m
    have hm (r : ℤ) (hr : r ∈ a.support) : m r ≤ N := Finset.le_sup hr
    -- Clear the denominators of the finite sum using a single power of f.
    let c (r : ℤ) := b r * f ^ (N - m r)
    have hclear (r : ℤ) (hr : r ∈ a.support) :
        (a r : Localization.Away f) = fraction f (c r) N := by
      rw [hrep r, ← Nat.add_sub_of_le (hm r hr), fraction_cancel_power]
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at ha
    have hsum : fraction f (∑ r ∈ a.support, c r) N = 0 := by
      rw [fraction_sum, ← Finset.sum_congr rfl hclear]
      exact ha
    -- A further power kills the cleared numerator in the original ring.
    rw [fraction, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hsum
    obtain ⟨⟨_, q, rfl⟩, hq⟩ := hsum
    change f ^ q * (∑ r ∈ a.support, c r) = 0 at hq
    rw [Finset.mul_sum] at hq
    let j (r : ℤ) := q * d + (k r + (N - m r) * d)
    have hj (r : ℤ) : f ^ q * c r ∈ 𝒜 (j r) :=
      SetLike.mul_mem_graded (SetLike.pow_mem_graded q hf)
        (SetLike.mul_mem_graded (hb r) (SetLike.pow_mem_graded (N - m r) hf))
    have hjdeg (r : ℤ) (hr : r ∈ a.support) :
        (j r : ℤ) = r + (q : ℤ) * d + (N : ℤ) * d := by
      dsimp [j]
      push_cast [Nat.cast_sub (hm r hr)]
      linear_combination hdeg r
    -- The resulting summands lie in distinct original degrees.
    ext r
    by_cases hr : r ∈ a.support
    · have hproj := congrArg (GradedRing.proj 𝒜 (j r)) hq
      rw [map_sum, map_zero] at hproj
      rw [Finset.sum_eq_single_of_mem r hr] at hproj
      · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ (hj r)] at hproj
        change (a r : Localization.Away f) = 0
        rw [hclear r hr, fraction, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
        exact ⟨⟨f ^ q, q, rfl⟩, hproj⟩
      · intro t ht htr
        have hne : j t ≠ j r := by
          intro heq
          have hcast := congrArg (fun n : ℕ => (n : ℤ)) heq
          rw [hjdeg t ht, hjdeg r hr] at hcast
          exact htr (by omega)
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ (hj t) hne]
    · simpa [DFinsupp.mem_support_iff] using hr
  · intro x
    induction x using Localization.induction_on with
    | H p =>
      obtain ⟨b, ⟨_, m, rfl⟩⟩ := p
      change ∃ a, DirectSum.coeAddMonoidHom C a = fraction f b m
      let r (k : ℕ) : ℤ := (k : ℤ) - (m : ℤ) * d
      let v (k : ℕ) : C (r k) :=
        ⟨fraction f (DirectSum.decompose 𝒜 b k) m,
          AddSubgroup.subset_closure ⟨k, m, _, (DirectSum.decompose 𝒜 b k).property, rfl, rfl⟩⟩
      refine ⟨∑ k ∈ (DirectSum.decompose 𝒜 b).support, DirectSum.of (fun i => C i) (r k) (v k),
        ?_⟩
      simp only [map_sum, DirectSum.coeAddMonoidHom_of]
      change ∑ k ∈ (DirectSum.decompose 𝒜 b).support,
        fraction f (DirectSum.decompose 𝒜 b k) m = fraction f b m
      rw [← fraction_sum, DirectSum.sum_support_decompose]

/-- Homogeneous localization is the degree-zero subring via the ordinary fraction map. -/
theorem awayEquiv :
    ∃ E : HomogeneousLocalization.Away 𝒜 f ≃+* zeroPart 𝒜 f d,
      ∀ x, (E x : Localization.Away f) = HomogeneousLocalization.val x := by
  let val := algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f)
  have hval : ∀ x, val x ∈ zeroPart 𝒜 f d := by
    intro x
    obtain ⟨m, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf x
    rw [show val (HomogeneousLocalization.Away.mk 𝒜 hf m b hb) =
      fraction f b m from HomogeneousLocalization.Away.val_mk 𝒜 m hf b hb]
    apply Subring.subset_closure
    exact ⟨m * d, m, b, hb, by simp, rfl⟩
  let F := val.codRestrict (zeroPart 𝒜 f d) hval
  have hF : Function.Bijective F := by
    constructor
    · exact RingHom.injective_codRestrict.mpr (HomogeneousLocalization.val_injective _)
    · intro x
      obtain ⟨k, m, b, hb, hdeg, hfrac⟩ :=
        (mem_piece 𝒜 hf hd 0 x.val).mp ((mem_zeroPart 𝒜 hf hd x.val).mp x.property)
      have hk : k = m * d := by
        exact_mod_cast (show (k : ℤ) = (m : ℤ) * (d : ℤ) from sub_eq_zero.mp hdeg)
      subst k
      refine ⟨HomogeneousLocalization.Away.mk 𝒜 hf m b hb, Subtype.ext ?_⟩
      exact (HomogeneousLocalization.Away.val_mk 𝒜 m hf b hb).trans hfrac.symm
  exact ⟨RingEquiv.ofBijective F hF, fun _ => rfl⟩

open AlgebraicGeometry in
/-- Extension followed by contraction gives the chart homeomorphism and sends the overlap
with the `g` chart onto the principal open of `g ^ d / f ^ e`. -/
theorem chart :
    ∃ H : (ProjectiveSpectrum.basicOpen 𝒜 f) ≃ₜ PrimeSpectrum (zeroPart 𝒜 f d),
      (∀ p, (H p).asIdeal = Ideal.comap (zeroPart 𝒜 f d).subtype
        (p.val.asHomogeneousIdeal.toIdeal.map (algebraMap B (Localization.Away f)))) ∧
      (∀ {g : B} {e : ℕ}, g ∈ 𝒜 e → 0 < e →
        ∃ z : zeroPart 𝒜 f d, (z : Localization.Away f) = fraction f (g ^ d) e ∧
          H '' {p | p.val ∈ ProjectiveSpectrum.basicOpen 𝒜 g} =
            (PrimeSpectrum.basicOpen z : Set (PrimeSpectrum (zeroPart 𝒜 f d)))) := by
  obtain ⟨E, hE⟩ := awayEquiv 𝒜 hf hd
  let T : (ProjectiveSpectrum.basicOpen 𝒜 f) ≃ₜ
      PrimeSpectrum (HomogeneousLocalization.Away 𝒜 f) :=
    TopCat.homeoOfIso (projIsoSpecTopComponent hf hd)
  let H := T.trans (PrimeSpectrum.homeomorphOfRingEquiv E)
  refine ⟨H, ?_, ?_⟩
  · intro p
    ext z
    change E.symm z ∈ ProjIsoSpecTopComponent.ToSpec.carrier p ↔
      (z : Localization.Away f) ∈ Ideal.map (algebraMap B (Localization.Away f))
        p.val.asHomogeneousIdeal.toIdeal
    change HomogeneousLocalization.val (E.symm z) ∈ Ideal.map
      (algebraMap B (Localization.Away f)) p.val.asHomogeneousIdeal.toIdeal ↔
        (z : Localization.Away f) ∈ Ideal.map
          (algebraMap B (Localization.Away f)) p.val.asHomogeneousIdeal.toIdeal
    rw [← hE, E.apply_symm_apply]
  · intro g e hg _
    have hpow : g ^ d ∈ 𝒜 (e • d) := by
      simpa only [smul_eq_mul, Nat.mul_comm d e] using SetLike.pow_mem_graded d hg
    let w := HomogeneousLocalization.Away.mk 𝒜 hf e (g ^ d) hpow
    refine ⟨E w, (hE w).trans (HomogeneousLocalization.Away.val_mk 𝒜 e hf _ hpow), ?_⟩
    apply Set.preimage_injective.mpr H.surjective
    rw [Set.preimage_image_eq _ H.injective]
    ext p
    change g ∉ p.val.asHomogeneousIdeal ↔ E.symm (E w) ∉ ProjIsoSpecTopComponent.ToSpec.carrier p
    rw [E.symm_apply_apply]
    let z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f) :=
      ⟨e • d, ⟨g ^ d, hpow⟩, ⟨f ^ e, SetLike.pow_mem_graded e hf⟩, ⟨e, rfl⟩⟩
    exact ((ProjIsoSpecTopComponent.ToSpec.mk_mem_carrier p z).trans
      (p.val.isPrime.pow_mem_iff_mem d hd)).not.symm

end SchemeFoundations.HomogeneousAffineChartPoints
