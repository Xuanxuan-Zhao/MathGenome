import Mathlib.Topology.MetricSpace.Contracting
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TateDivision
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TateRings
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
namespace GeoVolumeTwo.TateDivision
open Gauss UniformSpace
universe u

/-- The images of the first d powers of the last variable span the quotient. -/
theorem finite_of_divide (h : TateDivisionTypes.divide.{u}) :
    TateDivisionTypes.finite.{u} := by
  intro K _ _ _ n ι hi f d hf
  let I := Ideal.span ({f} : Set (Tate K (n+1)))
  let π := Ideal.Quotient.mk I
  let : Algebra (Tate K n) (Tate K (n+1) ⧸ I) := (π.comp ι.toRingHom).toAlgebra
  let v : Fin d → Tate K (n+1) ⧸ I := fun i => π (X K (Fin.last n) ^ (i : ℕ))
  change Module.Finite (Tate K n) (Tate K (n+1) ⧸ I)
  refine ⟨(Submodule.fg_def.mpr ⟨Set.range v, Set.finite_range v, ?_⟩)⟩
  apply top_unique
  intro y _
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨q,r,he,-⟩ := h K n ι hi f d hf g
  have hz : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  change π g ∈ _
  rw [he, map_add, map_mul, hz, mul_zero, zero_add, poly, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_mul]
  exact Submodule.smul_mem _ (r i) (Submodule.subset_span (Set.mem_range_self (f := v) i))

def appendZero (n : ℕ) : (Fin n → ℕ) →+ (Fin (n+1) → ℕ) where
  toFun m := Fin.snoc m 0
  map_zero' := by funext i; cases i using Fin.lastCases <;> simp
  map_add' m l := by funext i; cases i using Fin.lastCases <;> simp [Pi.add_apply]

lemma appendZero_injective (n : ℕ) : Function.Injective (appendZero n) := by
  intro m l h
  funext i
  change (Fin.snoc m 0 : Fin (n+1) → ℕ) = (Fin.snoc l 0 : Fin (n+1) → ℕ) at h
  simpa using congrFun h i.castSucc

theorem inclusion : TateDivisionTypes.inclusion.{u} := by
  intro K _ _ _ n
  let e := AddMonoidAlgebra.mapDomainAlgHom K K (appendZero n)
  have he : Isometry e := by
    apply AddMonoidHomClass.isometry_of_norm
    intro p
    have H (m : Fin n → ℕ) : (e p).coeff (appendZero n m) = p.coeff m :=
      Finsupp.mapDomain_apply_of_injective (appendZero_injective n) p.coeff m
    apply le_antisymm
    · apply gauss_le
      intro i
      by_cases hi : i ∈ Set.range (appendZero n)
      · obtain ⟨m,rfl⟩ := hi
        rw [H]
        exact bound p _
      · change ‖Finsupp.mapDomain (appendZero n) p.coeff i‖ ≤ _
        rw [Finsupp.mapDomain_of_notMem_range _ _ hi, norm_zero]
        exact norm_nonneg _
    · apply gauss_le
      intro i
      rw [← H]
      exact bound (e p) _
  let E := Completion.mapRingHom e.toRingHom he.continuous
  have E_coe (p : AddMonoidAlgebra K (Fin n → ℕ)) :
      E (p : Tate K n) = (e p : Tate K (n+1)) :=
    Completion.mapRingHom_coe (f := e.toRingHom) he.continuous p
  let φ : Tate K n →ₐ[K] Tate K (n+1) :=
    { E with
      commutes' := by
        intro a
        change E (↑(algebraMap K (AddMonoidAlgebra K (Fin n → ℕ)) a)) = _
        rw [E_coe, e.commutes]
        rfl }
  refine ⟨φ, he.completion_map, fun m => ?_⟩
  change E (↑(AddMonoidAlgebra.single m (1 : K))) = _
  rw [E_coe]
  exact congrArg (fun p : AddMonoidAlgebra K (Fin (n+1) → ℕ) => (p : Tate K (n+1)))
    (AddMonoidAlgebra.mapDomain_single (f := appendZero n) (a := m) (r := (1 : K)))

open IsUltrametricDist
section
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  {n d : ℕ} (ι : Tate K n →ₐ[K] Tate K (n+1))

def combine (d : ℕ) (f : Tate K (n+1))
    (z : Tate K (n+1) × (Fin d → Tate K n)) := z.1 * f + poly ι z.2

/-- Given inverse division by p, solve x = g - q(x)t by contraction on dividends. -/
lemma perturb (p t : Tate K (n+1)) (ht : ‖t‖ < 1)
    (hi : Isometry (combine ι d p)) (hs : Function.Surjective (combine ι d p)) :
    Isometry (combine ι d (p+t)) ∧ Function.Surjective (combine ι d (p+t)) := by
  let e := Equiv.ofBijective (combine ι d p) ⟨hi.injective, hs⟩
  have he (x y) : dist (e.symm x) (e.symm y) = dist x y := by
    rw [← hi.dist_eq]
    exact congrArg₂ dist (e.apply_symm_apply x) (e.apply_symm_apply y)
  constructor
  · apply Isometry.of_dist_eq
    intro x y
    by_cases h : x = y
    · simp [h]
    rw [← hi.dist_eq x y, dist_eq_norm, dist_eq_norm]
    apply same_norm
    have H : combine ι d p x - combine ι d p y -
        (combine ι d (p+t) x - combine ι d (p+t) y) = (y.1-x.1)*t := by
      unfold combine
      ring
    rw [H, ← dist_eq_norm, hi.dist_eq]
    refine (norm_mul_le _ _).trans_lt ?_
    have hle : ‖y.1 - x.1‖ ≤ dist x y := by
      rw [← dist_eq_norm, dist_comm]
      exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (dist_pos.mpr h) ht)
  · intro g
    let F := fun x => g - (e.symm x).1 * t
    have hc : ContractingWith ‖t‖₊ F := by
      refine ⟨ht, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      unfold F
      rw [dist_sub_left, dist_eq_norm, ← sub_mul, mul_comm (↑‖t‖₊ : ℝ)]
      apply (norm_mul_le _ _).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← dist_eq_norm, ← he x y]
      exact le_max_left _ _
    let x := ContractingWith.fixedPoint F hc
    have hx : g - (e.symm x).1 * t = x := hc.fixedPoint_isFixedPt
    refine ⟨e.symm x, ?_⟩
    calc
      _ = combine ι d p (e.symm x) + (e.symm x).1 * t := by unfold combine; ring
      _ = x + (e.symm x).1 * t := by rw [show combine ι d p (e.symm x) = x from e.apply_symm_apply x]
      _ = g := (sub_eq_iff_eq_add.mp hx).symm
end

def MonicDivision : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (n : ℕ) (ι : Tate K n →ₐ[K] Tate K (n+1)), Inclusion ι →
    ∀ (d : ℕ) (a : Fin d → Tate K n), (∀ i, ‖a i‖ ≤ 1) →
      let P := X K (Fin.last n) ^ d + poly ι a
      Isometry (combine ι d P) ∧ Function.Surjective (combine ι d P)

theorem divide_of_monic (h : MonicDivision.{u}) : TateDivisionTypes.divide.{u} := by
  intro K _ _ _ n ι hi f d hf g
  obtain ⟨a,t,ha,ht,-,rfl⟩ := hf
  obtain ⟨hm,hs⟩ := h K n ι hi d a ha
  obtain ⟨he,hsurj⟩ := perturb ι _ t ht hm hs
  obtain ⟨⟨q,r⟩,hg⟩ := hsurj g
  let F := X K (Fin.last n) ^ d + poly ι a + t
  have hn : ‖(q,r)‖ = ‖g‖ := by
    rw [← dist_zero_right, ← he.dist_eq, hg]
    simp [combine, poly]
  have hq : ‖q‖ ≤ ‖g‖ := hn ▸ (show ‖q‖ ≤ ‖(q,r)‖ from le_max_left _ _)
  have hF : ‖F‖ = 1 := by
    have H := he.dist_eq (1,0) 0
    simpa [combine, poly, F, Prod.norm_def] using H
  refine ⟨q,r,hg.symm,hq,?_,?_⟩
  · have hgr : g = q * F + poly ι r := hg.symm
    rw [← sub_eq_iff_eq_add'.mpr hgr, sub_eq_add_neg]
    apply (norm_add_le_max ..).trans
    rw [norm_neg]
    exact max_le le_rfl ((norm_mul_le _ _).trans (by rwa [hF,mul_one]))
  · intro q' r' hg'
    have hpair : (q',r') = (q,r) := he.injective (hg'.symm.trans hg.symm)
    exact Prod.mk.inj hpair

section
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  {n d : ℕ} {ι : Tate K n →ₐ[K] Tate K (n+1)}

lemma mon_mul (m l : Fin n → ℕ) :
    mon K m * mon K l = mon K (m+l) := by
  unfold mon
  rw [← Completion.coe_mul, AddMonoidAlgebra.single_mul_single, one_mul]

lemma mon_split (hi : Inclusion ι) (m : Fin n → ℕ) (k : ℕ) :
    ι (mon K m) * X K (Fin.last n) ^ k = mon K (Fin.snoc m k) := by
  induction k with
  | zero => rw [pow_zero, mul_one, hi.2]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, X, mon_mul]
    congr 1
    funext i
    cases i using Fin.lastCases <;> simp

def combineLinear (ι : Tate K n →ₐ[K] Tate K (n+1)) (d : ℕ) (f : Tate K (n+1)) :
    (Tate K (n+1) × (Fin d → Tate K n)) →ₗ[K] Tate K (n+1) where
  toFun := combine ι d f
  map_add' x y := by
    simp only [combine, poly, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    exact add_add_add_comm ..
  map_smul' c x := by
    simp [combine, poly, smul_add, Finset.smul_sum]

/-- Reduce powers by strong induction. The isometry makes the range closed, so density suffices. -/
lemma monic_surj (hi : Inclusion ι) (a : Fin d → Tate K n)
    (he : Isometry (combine ι d (X K (Fin.last n)^d + poly ι a))) :
    Function.Surjective (combine ι d (X K (Fin.last n)^d + poly ι a)) := by
  let x := X K (Fin.last n)
  let P := x^d + poly ι a
  let S := LinearMap.range (combineLinear ι d P)
  have term (k : ℕ) (b : Tate K n) : ι b * x^k ∈ S := by
    induction k using Nat.strong_induction_on generalizing b with
    | h k ih =>
      by_cases hk : k < d
      · let j : Fin d := ⟨k,hk⟩
        refine ⟨(0,Pi.single j b), ?_⟩
        change combine ι d P _ = _
        simp [combine, poly, Pi.single_apply, apply_ite ι, ite_mul, j, x]
      · have lead : (ι b * x^(k-d)) * P ∈ S := by
          refine ⟨(ι b * x^(k-d),0), ?_⟩
          change combine ι d P _ = _
          simp [combine,poly]
        have low : (ι b * x^(k-d)) * poly ι a ∈ S := by
          unfold poly
          rw [Finset.mul_sum]
          apply Submodule.sum_mem
          intro i _
          convert ih (k-d+i.val) (by omega) (b * a i) using 1
          rw [map_mul, pow_add]
          dsimp [x]
          ring
        unfold P at lead
        rw [mul_add, mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_not_gt hk)] at lead
        exact (S.add_mem_iff_left low).mp lead
  intro g
  change g ∈ S
  induction g using Completion.induction_on with
  | hp => exact he.isClosedEmbedding.isClosed_range
  | ih p =>
    induction p using AddMonoidAlgebra.induction_on with
    | of m =>
      change mon K m ∈ S
      have h := term (m (Fin.last n)) (mon K (Fin.init m))
      unfold x at h
      rwa [mon_split hi, Fin.snoc_init_self] at h
    | add p q hp hq => rw [Completion.coe_add]; exact S.add_mem hp hq
    | smul c p hp => rw [Completion.coe_smul]; exact S.smul_mem c hp
end

section Slices
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {n d : ℕ} {ι : Tate K n →ₐ[K] Tate K (n+1)}

def idx (m : Fin n → ℕ) (k : ℕ) : Fin (n+1) → ℕ := Fin.snoc m k

lemma idx_inj (m l : Fin n → ℕ) (i j : ℕ) :
    idx m i = idx l j ↔ m = l ∧ i = j := by
  refine ⟨fun h => ⟨?_,?_⟩, by rintro ⟨rfl,rfl⟩; rfl⟩
  · funext a
    simpa [idx] using congrFun h a.castSucc
  · simpa [idx] using congrFun h (Fin.last n)

lemma slice_exists (q : Tate K (n+1)) (k : ℕ) :
    ∃ b : Tate K n, coeff b = fun m => coeff q (idx m k) := by
  apply ExistsUnique.exists
  apply (TateRings.expansion K _).2
  have hi : Function.Injective (fun m : Fin n → ℕ => idx m k) :=
    fun m l h => ((idx_inj m l k k).mp h).1
  exact ((TateRings.expansion K _).1 q).comp hi.tendsto_cofinite

/-- Coefficient of the given power of the last variable, as a smaller Tate series. -/
def slice (k : ℕ) (q : Tate K (n+1)) := (slice_exists q k).choose

lemma slice_coeff (q : Tate K (n+1)) (k : ℕ) (m : Fin n → ℕ) :
    coeff (slice k q) m = coeff q (idx m k) :=
  congrFun (slice_exists q k).choose_spec m

def sliceAdd (k : ℕ) : Tate K (n+1) →+ Tate K n :=
  AddMonoidHom.mk' (slice k) (by
    intro x y
    apply coeff_ext
    funext m
    have add (M : Type) [AddCommMonoid M] (a b : Series K M) (i : M) :
        coeff (a+b) i = coeff a i + coeff b i := map_add (projection i) _ _
    rw [slice_coeff, add, add, slice_coeff, slice_coeff])

lemma slice_le (k : ℕ) (q : Tate K (n+1)) : ‖slice k q‖ ≤ ‖q‖ := by
  obtain ⟨m,hm⟩ := attained (slice k q)
  rw [← hm, slice_coeff]
  exact coeff_le _ _

@[fun_prop] lemma slice_continuous (k : ℕ) :
    Continuous (slice k : Tate K (n+1) → Tate K n) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  change ‖sliceAdd k x - sliceAdd k y‖ ≤ _
  rw [← map_sub]
  exact slice_le _ _

lemma slice_plus (k : ℕ) (q r : Tate K (n+1)) :
    slice k (q+r) = slice k q + slice k r := map_add (sliceAdd k) _ _

@[simp] lemma slice_zero (k : ℕ) : slice k (0 : Tate K (n+1)) = 0 := map_zero (sliceAdd k)

omit [CompleteSpace K] in
lemma single_term (hi : Inclusion ι) (m : Fin n → ℕ) (k : ℕ) (c : K) :
    (↑(AddMonoidAlgebra.single (idx m k) c) : Tate K (n+1)) =
      ι (↑(AddMonoidAlgebra.single m c)) * X K (Fin.last n)^k := by
  have h (s : ℕ) (l : Fin s → ℕ) :
      (↑(AddMonoidAlgebra.single l c) : Tate K s) = c • mon K l := by
    simp [mon, ← Completion.coe_smul, AddMonoidAlgebra.smul_single]
  rw [h,h,map_smul,smul_mul_assoc,mon_split hi]
  rfl

lemma slice_term (hi : Inclusion ι) (b : Tate K n) (j k : ℕ) :
    slice j (ι b * X K (Fin.last n)^k) = if j = k then b else 0 := by
  induction b using Completion.induction_on with
  | hp =>
    have hc := hi.1.continuous
    split <;> apply isClosed_eq _ _ <;> fun_prop
  | ih p =>
    induction p using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add m c p _ _ ih =>
      rw [Completion.coe_add, map_add,add_mul,slice_plus, ih, ← single_term hi]
      have hs : slice j (↑(AddMonoidAlgebra.single (idx m k) c) : Tate K (n+1)) =
          if j = k then (↑(AddMonoidAlgebra.single m c) : Tate K n) else 0 := by
        apply coeff_ext
        funext l
        rw [slice_coeff,coeff_coe,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
        by_cases hj : j = k
        · subst j; simp [idx_inj,coeff_coe,Finsupp.single_apply]
        · simp only [idx_inj,Ne.symm hj,and_false, ite_false, hj]
          exact (map_zero (projection l)).symm
      rw [hs]
      split <;> simp

lemma slice_product (hi : Inclusion ι) (q : Tate K (n+1)) (b : Tate K n) (j k : ℕ) :
    slice (j+k) (q * (ι b * X K (Fin.last n)^k)) = slice j q * b := by
  induction q using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p =>
    induction p using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add m c p _ _ ih =>
      rw [Completion.coe_add,add_mul,slice_plus,slice_plus,add_mul,ih]
      congr 1
      let l := Fin.init m
      let i := m (Fin.last n)
      have hm : m = idx l i := (Fin.snoc_init_self m).symm
      rw [hm, single_term hi, slice_term hi]
      generalize (↑(AddMonoidAlgebra.single l c) : Tate K n) = a
      rw [mul_mul_mul_comm, ← map_mul, ← pow_add, slice_term hi]
      simp [ite_mul]

/-- The largest last-variable degree at which the Gauss norm is attained. -/
lemma last_peak (q : Tate K (n+1)) (hq : q ≠ 0) :
    ∃ j, ‖slice j q‖ = ‖q‖ ∧ ∀ i, j < i → ‖slice i q‖ < ‖q‖ := by
  classical
  obtain ⟨p,hp⟩ := approx q (norm_pos_iff.mpr hq)
  let s := p.coeff.support.filter fun m => ‖coeff q m‖ = ‖q‖
  have mem (m) (hm : ‖coeff q m‖ = ‖q‖) : m ∈ s := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,hm⟩
    by_contra h
    have hl := (coeff_le _ m).trans_lt hp
    rw [coeff_sub,coeff_coe,Finsupp.notMem_support_iff.mp h,sub_zero,hm] at hl
    exact lt_irrefl _ hl
  obtain ⟨m,hm⟩ := attained q
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image s (fun m => m (Fin.last n)) ⟨m,mem m hm⟩
  refine ⟨l (Fin.last n),le_antisymm (slice_le ..) ?_,?_⟩
  · have h := coeff_le (slice (l (Fin.last n)) q) (Fin.init l)
    rw [slice_coeff,idx,Fin.snoc_init_self,(Finset.mem_filter.mp hl).2] at h
    exact h
  · intro i hi
    apply lt_of_le_of_ne (slice_le ..)
    intro he
    obtain ⟨a,ha⟩ := attained (slice i q)
    rw [slice_coeff,he] at ha
    exact hi.not_ge (by simpa [idx] using hmax _ (mem _ ha))

lemma slice_poly (hi : Inclusion ι) (r : Fin d → Tate K n) (j : ℕ) :
    slice j (poly ι r) = ∑ i : Fin d, if j = i.val then r i else 0 := by
  change sliceAdd j (∑ i, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => slice_term hi _ _ _

omit [CompleteSpace K] in
lemma norm_term (hi : Inclusion ι) (b : Tate K n) (k : ℕ) :
    ‖ι b * X K (Fin.last n)^k‖ ≤ ‖b‖ := by
  have hx : ‖X K (Fin.last n)‖ = 1 := by
    rw [X,mon,Completion.norm_coe,norm_single,norm_one]
  have hb : ‖ι b‖ = ‖b‖ := by
    simpa [dist_eq_norm] using hi.1.dist_eq b 0
  apply (norm_mul_le ..).trans
  rw [hb]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact (_root_.norm_pow_le _ _).trans (by simp [hx])

lemma norm_poly (hi : Inclusion ι) (r : Fin d → Tate K n) :
    ‖poly ι r‖ = ‖r‖ := by
  apply le_antisymm
  · exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
      (norm_term hi _ _).trans (norm_le_pi_norm r i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h := slice_le i.val (poly ι r)
    rw [slice_poly hi, Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj
      exact ite_eq_right (fun e => hj (Fin.ext e.symm))
    · simp

/-- At the last peak shifted by d, all lower terms contribute strictly less than the peak. -/
lemma q_bound (hi : Inclusion ι) (a : Fin d → Tate K n) (ha : ∀ i, ‖a i‖ ≤ 1)
    (q : Tate K (n+1)) (r : Fin d → Tate K n) :
    ‖q‖ ≤ ‖q * (X K (Fin.last n)^d + poly ι a) + poly ι r‖ := by
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨j,hj,hlt⟩ := last_peak q hq
  have hr : slice (j+d) (poly ι r) = 0 := by
    rw [slice_poly hi]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  have htop : slice (j+d) (q * X K (Fin.last n)^d) = slice j q := by
    simpa using slice_product hi q 1 j d
  have hlow : ‖slice (j+d) (q * poly ι a)‖ < ‖q‖ := by
    unfold poly
    rw [Finset.mul_sum]
    suffices ∀ s : Finset (Fin d),
        ‖slice (j+d) (∑ i ∈ s, q * (ι (a i) * X K (Fin.last n)^i.val))‖ < ‖q‖ from
      this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using norm_pos_iff.mpr hq
    | @insert i s his ih =>
      rw [Finset.sum_insert his,slice_plus]
      apply (norm_add_le_max ..).trans_lt
      refine max_lt ?_ ih
      rw [show j+d = j+d-i.val+i.val by omega, slice_product hi]
      exact (norm_mul_le ..).trans_lt
        ((mul_le_of_le_one_right (norm_nonneg _) (ha i)).trans_lt (hlt _ (by omega)))
  refine le_trans ?_ (slice_le (j+d) _)
  rw [slice_plus,hr,add_zero,mul_add,slice_plus,htop,
    norm_add_eq_max_of_norm_ne_norm (by rw [hj]; exact hlow.ne'),hj]
  exact le_max_left _ _

end Slices

theorem monic : MonicDivision.{u} := by
  intro K _ _ _ n ι hi d a ha P
  suffices he : Isometry (combine ι d P) from ⟨he,monic_surj hi a he⟩
  change Isometry (combineLinear ι d P)
  apply AddMonoidHomClass.isometry_of_norm
  rintro ⟨q,r⟩
  change ‖q * P + poly ι r‖ = max ‖q‖ ‖r‖
  have hP : ‖P‖ ≤ 1 := by
    apply (norm_add_le_max ..).trans
    rw [norm_poly hi]
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ha)
    simpa using norm_term hi 1 d
  have hu := (norm_mul_le q P).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
  have hl : ‖q‖ ≤ ‖q * P + poly ι r‖ := q_bound hi a ha q r
  apply le_antisymm
  · exact (norm_add_le_max ..).trans (max_le_max hu (norm_poly hi r).le)
  · refine max_le hl ?_
    have h := norm_add_le_max (-(q * P)) (q * P + poly ι r)
    rw [neg_add_cancel_left,norm_neg,norm_poly hi,max_eq_right (hu.trans hl)] at h
    exact h

theorem divide : TateDivisionTypes.divide.{u} := divide_of_monic monic

theorem finite : TateDivisionTypes.finite.{u} := finite_of_divide divide

section Substitution
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

lemma exp_induct (p : (Fin n → ℕ) → Prop) (m : Fin n → ℕ)
    (h0 : p 0) (hs : ∀ m i, p m → p (m + Pi.single i 1)) : p m := by
  suffices h : ∀ l : Fin n → ℕ, ∀ r, p r → p (r+l) by simpa using h m 0 h0
  intro l
  induction l using Pi.single_induction with
  | zero => simp
  | add a b ha hb =>
    intro r hr
    rw [← add_assoc]
    exact hb _ (ha _ hr)
  | single i k =>
    intro r hr
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Pi.single_add, ← add_assoc]
      exact hs _ _ ih

@[simp] lemma mon_zero : mon K (0 : Fin n → ℕ) = 1 := Completion.coe_one (AddMonoidAlgebra K (Fin n → ℕ))

lemma x_norm (i : Fin n) : ‖X K i‖ = 1 := by
  rw [X,mon,Completion.norm_coe,norm_single,norm_one]

lemma substitution (y : Fin n → Tate K n) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ∃ φ : Tate K n →ₐ[K] Tate K n, LipschitzWith 1 φ ∧ ∀ i, φ (X K i) = y i := by
  let F : Multiplicative (Fin n → ℕ) →* Tate K n :=
    { toFun := fun m => ∏ i, y i ^ m.toAdd i
      map_one' := by simp
      map_mul' := by intro m l; simp [pow_add, Finset.prod_mul_distrib] }
  let e := AddMonoidAlgebra.lift K _ _ F
  have hb (p : AddMonoidAlgebra K (Fin n → ℕ)) : ‖e p‖ ≤ ‖p‖ := by
    unfold e
    rw [AddMonoidAlgebra.lift_apply,Finsupp.sum]
    apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro m _
    rw [norm_smul]
    apply le_trans _ (bound p m)
    apply mul_le_of_le_one_right (norm_nonneg _)
    change ‖∏ i, y i ^ m i‖ ≤ 1
    apply Finset.prod_induction _ (fun a => ‖a‖ ≤ 1)
    · intro a b ha hb
      exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)
    · exact norm_one.le
    · exact fun i _ => (_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (hy i))
  have he : LipschitzWith 1 e := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
    exact hb _
  let E := Completion.extensionHom e.toRingHom he.continuous
  have co (p : AddMonoidAlgebra K (Fin n → ℕ)) : E p = e p :=
    Completion.extensionHom_coe e.toRingHom he.continuous p
  let φ : Tate K n →ₐ[K] Tate K n :=
    { E with
      commutes' := by
        intro a
        change E (↑(algebraMap K (AddMonoidAlgebra K (Fin n → ℕ)) a)) = _
        rw [co,e.commutes] }
  refine ⟨φ, ?_, ?_⟩
  · have hc : Continuous E := Completion.continuous_extension
    apply LipschitzWith.of_dist_le_mul
    intro x z
    change dist (E x) (E z) ≤ _
    induction x,z using Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih p q => rw [co,co,Completion.dist_eq]; exact he.dist_le_mul p q
  · intro i
    change E (↑(AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℕ) (1 : K))) = _
    rw [co,AddMonoidAlgebra.lift_single,one_smul]
    change (∏ j, y j ^ (Pi.single i 1 : Fin n → ℕ) j) = y i
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp

lemma subst_id (φ : Tate K n →ₐ[K] Tate K n) (hc : Continuous φ)
    (h : ∀ i, φ (X K i) = X K i) : φ = AlgHom.id K _ := by
  apply AlgHom.ext
  intro x
  change φ x = x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq hc continuous_id
  | ih p =>
    induction p using AddMonoidAlgebra.induction_on with
    | of m =>
      change φ (mon K m) = mon K m
      induction m using exp_induct with
      | h0 => simp
      | hs m i ih => rw [← mon_mul,map_mul,ih,show φ (mon K (Pi.single i 1)) = _ from h i]; rfl
    | add p q hp hq => rw [Completion.coe_add,map_add,hp,hq]
    | smul c p hp => rw [Completion.coe_smul,map_smul,hp]

lemma triangular_subst (w : Fin (n+1) → ℕ) :
    ∃ σ : Tate K (n+1) ≃ₐ[K] Tate K (n+1), Isometry σ ∧
      σ (X K (Fin.last n)) = X K (Fin.last n) ∧
      ∀ i : Fin n, σ (X K i.castSucc) = X K i.castSucc + X K (Fin.last n)^w i.castSucc := by
  let x := X K (Fin.last n)
  let t : Fin (n+1) → Tate K (n+1) := fun i => if i = Fin.last n then 0 else x ^ w i
  have ht (i) : ‖t i‖ ≤ 1 := by
    unfold t
    split
    · simp
    · exact (_root_.norm_pow_le _ _).trans (by simp [x,x_norm])
  obtain ⟨φ,hφ,eφ⟩ := substitution (fun i => X K i + t i) fun i =>
    (norm_add_le_max ..).trans (max_le (x_norm i).le (ht i))
  obtain ⟨ψ,hψ,eψ⟩ := substitution (fun i => X K i + -t i) fun i =>
    (norm_add_le_max ..).trans (max_le (x_norm i).le (by rw [norm_neg]; exact ht i))
  have hx : φ x = x := by simp [x,eφ,t]
  have hy : ψ x = x := by simp [x,eψ,t]
  have h1 : φ.comp ψ = AlgHom.id K _ := by
    apply subst_id (φ.comp ψ) (hφ.continuous.comp hψ.continuous)
    intro i
    rw [AlgHom.comp_apply,eψ,map_add,map_neg,eφ]
    simp [t,apply_ite φ,hx]
  have h2 : ψ.comp φ = AlgHom.id K _ := by
    apply subst_id (ψ.comp φ) (hψ.continuous.comp hφ.continuous)
    intro i
    rw [AlgHom.comp_apply,eφ,map_add,eψ]
    simp [t,apply_ite ψ,hy]
  refine ⟨AlgEquiv.ofAlgHom φ ψ h1 h2,?_,hx,fun i => ?_⟩
  · apply Isometry.of_dist_eq
    intro a b
    change dist (φ a) (φ b) = _
    apply le_antisymm (by simpa using hφ.dist_le_mul a b)
    have he (z) : ψ (φ z) = z := DFunLike.congr_fun h2 z
    simpa only [he,NNReal.coe_one,one_mul] using hψ.dist_le_mul (φ a) (φ b)
  · simpa [t,x] using eφ i.castSucc
end Substitution

def weight {n : ℕ} (w m : Fin n → ℕ) := ∑ i, m i * w i

/-- Choose weights recursively, making the new first weight exceed every previous tail weight. -/
lemma separate {n : ℕ} (s : Finset (Fin (n+1) → ℕ)) :
    ∃ w : Fin (n+1) → ℕ, w (Fin.last n) = 1 ∧ (∀ i, 0 < w i) ∧
      Set.InjOn (weight w) ↑s := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 1,rfl,fun _ => Nat.one_pos,?_⟩
    intro a _ b _ h
    funext i
    fin_cases i
    simpa [weight] using h
  | succ n ih =>
    let tail := fun a : Fin (n+2) → ℕ => fun i : Fin (n+1) => a i.succ
    obtain ⟨v,hv,hpos,hinj⟩ := ih (s.image tail)
    let B := s.sup (fun a => weight v (tail a)) + 1
    let w : Fin (n+2) → ℕ := Fin.cons B v
    have hw (a) : weight w a = a 0 * B + weight v (tail a) := by
      unfold weight
      rw [Fin.sum_univ_succ]
      simp [w,tail]
    have lt (a) (ha : a ∈ s) : weight v (tail a) < B :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun a => weight v (tail a)) ha)
    have cmp (a b) (ha : a ∈ s) (h : a 0 < b 0) : weight w a < weight w b := by
      rw [hw,hw]
      have H := Nat.mul_le_mul_right B (show a 0 + 1 ≤ b 0 from h)
      rw [Nat.add_mul,one_mul] at H
      have := lt a ha
      omega
    refine ⟨w,?_,?_,?_⟩
    · change w (Fin.last n).succ = _
      simp [w,hv]
    · intro i
      cases i using Fin.cases <;> simp [w,B,hpos]
    · intro a ha b hb he
      have h0 : a 0 = b 0 := le_antisymm
        (le_of_not_gt fun h => he.symm.not_lt (cmp b a hb h))
        (le_of_not_gt fun h => he.not_lt (cmp a b ha h))
      rw [hw,hw,h0] at he
      have ht := hinj (Finset.mem_image_of_mem tail ha) (Finset.mem_image_of_mem tail hb)
        (Nat.add_left_cancel he)
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ i => exact congrFun ht i

lemma weight_step {n : ℕ} (w m : Fin n → ℕ) (i : Fin n) :
    weight w (m + Pi.single i 1) = weight w m + w i := by
  simp [weight,Pi.single_apply,add_mul,ite_mul,Finset.sum_add_distrib]

section Leading
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {n : ℕ} {ι : Tate K n →ₐ[K] Tate K (n+1)}

lemma slice_constant_mul (hi : Inclusion ι) (q : Tate K (n+1)) (b : Tate K n) (j : ℕ) :
    slice j (q * ι b) = slice j q * b := by
  simpa using slice_product hi q b j 0

lemma slice_shift (hi : Inclusion ι) (q : Tate K (n+1)) (j k : ℕ) (hk : k ≤ j) :
    slice j (q * X K (Fin.last n)^k) = slice (j-k) q := by
  simpa [Nat.sub_add_cancel hk] using slice_product hi q 1 (j-k) k

omit [CompleteSpace K] in
lemma inc_X (hi : Inclusion ι) (i : Fin n) : ι (X K i) = X K i.castSucc := by
  rw [X,hi.2,X]
  congr 1
  funext a
  cases a using Fin.lastCases <;> simp [Pi.single_apply]

lemma leading (hi : Inclusion ι) (w : Fin (n+1) → ℕ) (hw : w (Fin.last n) = 1)
    (hp : ∀ i, 0 < w i) (σ : Tate K (n+1) ≃ₐ[K] Tate K (n+1))
    (hx : σ (X K (Fin.last n)) = X K (Fin.last n))
    (hs : ∀ i : Fin n, σ (X K i.castSucc) = X K i.castSucc + X K (Fin.last n)^w i.castSucc)
    (m : Fin (n+1) → ℕ) (j : ℕ) (hj : weight w m ≤ j) :
    slice j (σ (mon K m)) = if j = weight w m then 1 else 0 := by
  induction m using exp_induct generalizing j with
  | h0 =>
    simp only [mon_zero,map_one,show weight w 0 = 0 by simp [weight]]
    simpa using slice_term hi 1 j 0
  | hs m i ih =>
    rw [weight_step] at hj ⊢
    rw [← mon_mul,map_mul]
    change slice j (σ (mon K m) * σ (X K i)) = _
    have hshift : slice j (σ (mon K m) * X K (Fin.last n)^w i) =
        if j = weight w m + w i then 1 else 0 := by
      rw [slice_shift hi _ _ _ (by omega), ih _ (by omega)]
      split_ifs <;> first | rfl | omega
    cases i using Fin.lastCases with
    | last => rw [hx]; simpa [hw] using hshift
    | cast i =>
      have hl := hp i.castSucc
      rw [hs,mul_add,slice_plus,← inc_X hi,slice_constant_mul hi,ih _ (by omega),
        ite_eq_right (by omega),zero_mul,zero_add]
      exact hshift

lemma slice_smul (hi : Inclusion ι) (q : Tate K (n+1)) (c : K) (j : ℕ) :
    slice j (c • q) = c • slice j q := by
  simpa [Algebra.smul_def,mul_comm] using slice_constant_mul hi q (algebraMap K _ c) j

/-- Keeping just the coefficients of maximal norm gives a finite representative modulo the open ball. -/
lemma peak_sum (f : Tate K (n+1)) (hf : ‖f‖ = 1) :
    ∃ s : Finset (Fin (n+1) → ℕ), s.Nonempty ∧ (∀ m ∈ s, ‖coeff f m‖ = 1) ∧
      ‖f - ∑ m ∈ s, coeff f m • mon K m‖ < 1 := by
  classical
  obtain ⟨p,hp⟩ := approx f zero_lt_one
  let s := p.coeff.support.filter fun m => ‖coeff f m‖ = 1
  have mem (m) : m ∈ s ↔ ‖coeff f m‖ = 1 := by
    rw [Finset.mem_filter,and_iff_right_iff_imp]
    intro h
    by_contra H
    have hl := (coeff_le _ m).trans_lt hp
    rw [coeff_sub,coeff_coe,Finsupp.notMem_support_iff.mp H,sub_zero,h] at hl
    exact lt_irrefl _ hl
  obtain ⟨m,hm⟩ := attained f
  refine ⟨s,⟨m,(mem m).mpr (hm.trans hf)⟩,fun i => (mem i).mp,?_⟩
  obtain ⟨l,hl⟩ := attained (f - ∑ m ∈ s, coeff f m • mon K m)
  rw [← hl,coeff_sub]
  have he (a) : projection l (coeff f a • mon K a) = if a = l then coeff f a else 0 := by
    change coeff _ _ = _
    rw [mon,← Completion.coe_smul,coeff_coe,AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,smul_eq_mul,mul_one]
  change ‖coeff f l - projection l _‖ < _
  rw [map_sum]
  simp only [he,Finset.sum_ite_eq']
  split
  · simp
  next hn =>
    rw [sub_zero]
    exact lt_of_le_of_ne ((coeff_le f l).trans hf.le) (mt (mem l).mpr hn)

lemma normalized_of_slices (hi : Inclusion ι) (g : Tate K (n+1)) (hg : ‖g‖ ≤ 1) (d : ℕ)
    (hd : slice d g = 1) (ht : ∀ j, d < j → ‖slice j g‖ < 1) :
    Normalized ι g d := by
  let a : Fin d → Tate K n := fun i => slice i.val g
  let P := X K (Fin.last n)^d + poly ι a
  let t := g - P
  have H (j : ℕ) : slice j t = if j ≤ d then 0 else slice j g := by
    have hpow : slice j (X K (Fin.last n)^d) = if j = d then 1 else 0 := by
      simpa using slice_term hi 1 j d
    have hsub : slice j t = slice j g - slice j P := map_sub (sliceAdd j) _ _
    rw [hsub]
    unfold P
    rw [slice_plus,hpow,slice_poly hi]
    by_cases hj : j < d
    · let i : Fin d := ⟨j,hj⟩
      rw [Finset.sum_eq_single i]
      · simp [a,i,hj.ne,hj.le]
      · intro l _ hl
        exact ite_eq_right (fun h => hl (Fin.ext h.symm))
      · simp
    · rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (by omega)),add_zero]
      rcases eq_or_lt_of_le (le_of_not_gt hj) with rfl|hlt
      · simp [hd]
      · simp [hlt.ne',hlt.not_ge]
  have hcoeff (m : Fin (n+1) → ℕ) :
      coeff t m = coeff (slice (m (Fin.last n)) t) (Fin.init m) := by
    rw [slice_coeff,idx,Fin.snoc_init_self]
  refine ⟨a,t,fun i => (slice_le _ _).trans hg,?_,?_,(add_sub_cancel ..).symm⟩
  · obtain ⟨m,hm⟩ := attained t
    rw [← hm,hcoeff]
    apply (coeff_le ..).trans_lt
    rw [H]
    split
    · simp
    next h => exact ht _ (lt_of_not_ge h)
  · intro m hm
    rw [hcoeff,H,ite_eq_left hm]
    exact map_zero (projection _)

lemma normalize_unit (hi : Inclusion ι) (g : Tate K (n+1)) (hg : ‖g‖ = 1) (d : ℕ)
    (c : K) (hc : ‖c‖ = 1)
    (hd : ‖slice d g - algebraMap K _ c‖ < 1)
    (ht : ∀ j, d < j → ‖slice j g‖ < 1) :
    ∃ b : (Tate K n)ˣ, ‖(b : Tate K n)‖ = 1 ∧ Normalized ι (ι b * g) d := by
  have hunit := unit_near_constant (slice d g) c (hd.trans_eq hc.symm)
  obtain ⟨a,ha⟩ := hunit
  have hnorm : ‖algebraMap K (Tate K n) c‖ = 1 := by rw [norm_algebraMap',hc]
  have hna : ‖(a : Tate K n)‖ = 1 := by
    rw [ha]
    rw [norm_sub_rev] at hd
    exact (same_norm (hd.trans_eq hnorm.symm)).trans hnorm
  let b : (Tate K n)ˣ := a⁻¹
  have hb : ‖(b : Tate K n)‖ = 1 := by
    have h := TateRings.multiplicative K _ (a : Tate K n) (b : Tate K n)
    rw [hna,one_mul,show (a : Tate K n) * b = 1 from a.val_inv,norm_one] at h
    exact h.symm
  refine ⟨b,hb,normalized_of_slices hi _ ?_ d ?_ ?_⟩
  · have hι : ‖ι b‖ = 1 := by simpa [dist_eq_norm,hb] using hi.1.dist_eq (b : Tate K n) 0
    exact (norm_mul_le ..).trans (by simp [hι,hg])
  · rw [mul_comm,slice_constant_mul hi,← ha]
    exact a.val_inv
  · intro j hj
    rw [mul_comm,slice_constant_mul hi]
    exact (norm_mul_le ..).trans_lt (by simpa [hb] using ht j hj)

/-- After substitution, the unique maximal weight gives a constant leading coefficient modulo the open ball. -/
lemma distinguish (hi : Inclusion ι) (f : Tate K (n+1)) (hf : ‖f‖ = 1) :
    ∃ (σ : Tate K (n+1) ≃ₐ[K] Tate K (n+1)) (b : (Tate K n)ˣ) (d : ℕ),
      Triangular σ ∧ ‖(b : Tate K n)‖ = 1 ∧ Normalized ι (ι b * σ f) d := by
  classical
  obtain ⟨s,hs,hcoeff,happrox⟩ := peak_sum f hf
  obtain ⟨w,hw,hpos,hinj⟩ := separate s
  obtain ⟨σ,hσ,hx,hsig⟩ := triangular_subst (K := K) w
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image s (weight w) hs
  let d := weight w m
  let p := ∑ l ∈ s, coeff f l • mon K l
  have hlead (j) (hj : d ≤ j) :
      slice j (σ p) = if j = d then algebraMap K _ (coeff f m) else 0 := by
    change sliceAdd j (σ (∑ l ∈ s, coeff f l • mon K l)) = _
    rw [map_sum,map_sum,Finset.sum_eq_single m]
    · change slice j _ = _
      rw [map_smul,slice_smul hi,leading hi w hw hpos σ hx hsig m j hj]
      simp [d,Algebra.smul_def]
    · intro l hl hne
      have hlt : weight w l < d := lt_of_le_of_ne (hmax _ hl)
        (fun h => hne (hinj hl hm h))
      change slice j _ = _
      rw [map_smul,slice_smul hi,leading hi w hw hpos σ hx hsig l j (hlt.le.trans hj),
        ite_eq_right (hlt.trans_le hj).ne',smul_zero]
    · exact fun h => (h hm).elim
  have hsmall (j) : ‖slice j (σ f) - slice j (σ p)‖ < 1 := by
    have H : ‖σ f - σ p‖ < 1 := by
      rw [← dist_eq_norm,hσ.dist_eq,dist_eq_norm]
      exact happrox
    change ‖sliceAdd j (σ f) - sliceAdd j (σ p)‖ < _
    rw [← map_sub]
    exact (slice_le ..).trans_lt H
  have hnorm : ‖σ f‖ = 1 := by simpa [dist_eq_norm,hf] using hσ.dist_eq f 0
  have hd := hsmall d
  rw [hlead d le_rfl,ite_eq_left rfl] at hd
  have ht (j) (hj : d < j) : ‖slice j (σ f)‖ < 1 := by
    simpa [hlead j hj.le,hj.ne'] using hsmall j
  obtain ⟨b,hb,hb'⟩ := normalize_unit hi _ hnorm d _ (hcoeff m hm) hd ht
  exact ⟨σ,b,d,⟨hσ,hx,fun i => w i.castSucc,hsig⟩,hb,hb'⟩

end Leading

theorem normalize : TateDivisionTypes.normalize.{u} := by
  intro K _ _ _ n ι hi f hf
  obtain ⟨m,hm⟩ := attained f
  let c := (coeff f m)⁻¹
  have hc : ‖c • f‖ = 1 := by
    rw [norm_smul,show ‖c‖ = ‖f‖⁻¹ by rw [← hm]; exact norm_inv _,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
  obtain ⟨σ,b,d,hσ,hb,hd⟩ := distinguish hi _ hc
  exact ⟨c,σ,b,d,hc,hσ,hb,hd⟩

end GeoVolumeTwo.TateDivision
