import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TateRings

noncomputable section
namespace GeoVolumeTwo.TateRings
universe u
abbrev Tate := @Gauss.Tate.{u}
abbrev RestrictedLaurent := @Gauss.RestrictedLaurent.{u}
abbrev coeff := @Gauss.coeff.{u}
abbrev Restricted := @Gauss.Restricted.{u}
abbrev gauss := @Gauss.gauss.{u}
end GeoVolumeTwo.TateRings

namespace GeoVolumeTwo
universe u
open Gauss UniformSpace IsUltrametricDist Filter Topology
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {M : Type} [AddCommMonoid M]

namespace Gauss

private lemma topTerms (p : AddMonoidAlgebra K M) (hp : p ≠ 0) :
    ∃ s : Finset M, s.Nonempty ∧ ∀ i, i ∈ s ↔ ‖p.coeff i‖ = ‖p‖ := by
  classical
  let s := p.coeff.support.filter fun i => ‖p.coeff i‖ = ‖p‖
  have hs (i : M) : i ∈ s ↔ ‖p.coeff i‖ = ‖p‖ := by
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro hi
    exact Finsupp.mem_support_iff.mpr (norm_pos_iff.mp (hi.symm ▸ norm_pos_iff.mpr hp))
  exact ⟨s, ⟨_, (hs (exists_max p).choose).mpr rfl⟩, hs⟩

private lemma dominant {ι : Type} (s : Finset ι) (f : ι → K) (i : ι) (hi : i ∈ s)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) : ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  rw [← Finset.sum_erase_add s f hi]
  rcases (s.erase i).eq_empty_or_nonempty with he | he
  · simp [he]
  obtain ⟨j,hj,hj'⟩ := exists_norm_finsetSum_le_of_nonempty he f
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
  have hl := hj'.trans_lt (h j hmem hne)
  rw [norm_add_eq_max_of_norm_ne_norm hl.ne, max_eq_right hl.le]

theorem poly_mul [UniqueSums M] (p q : AddMonoidAlgebra K M) :
    ‖p*q‖ = ‖p‖ * ‖q‖ := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨s,hs,es⟩ := topTerms p hp
  obtain ⟨t,ht,et⟩ := topTerms q hq
  obtain ⟨a,ha,b,hb,hu⟩ := UniqueSums.uniqueAdd_of_nonempty hs ht
  have ea := (es a).mp ha
  have eb := (et b).mp hb
  have pp := norm_pos_iff.mpr hp
  have pq := norm_pos_iff.mpr hq
  let u := p.coeff.support ×ˢ q.coeff.support
  let f := fun z : M × M => if z.1 + z.2 = a+b then p.coeff z.1 * q.coeff z.2 else 0
  have hm : (a,b) ∈ u := Finset.mem_product.mpr
    ⟨Finsupp.mem_support_iff.mpr (norm_pos_iff.mp (ea.trans_gt pp)),
      Finsupp.mem_support_iff.mpr (norm_pos_iff.mp (eb.trans_gt pq))⟩
  have hf : ‖f (a,b)‖ = ‖p‖ * ‖q‖ := by simp [f, norm_mul, ea, eb]
  refine le_antisymm (norm_mul_le ..) (le_trans ?_ (bound (p*q) (a+b)))
  have eq : (p*q).coeff (a+b) = ∑ z ∈ u, f z := by
    rw [AddMonoidAlgebra.coeff_mul, Finset.sum_product]
    rfl
  rw [eq, dominant u f (a,b) hm, hf]
  rintro ⟨i,j⟩ _ hne
  rw [hf]
  change ‖if i+j = a+b then p.coeff i * q.coeff j else 0‖ < _
  split
  next hij =>
    rw [norm_mul]
    rcases (show ‖p.coeff i‖ ≤ ‖p‖ from bound p i).eq_or_lt with ei | li
    · rw [ei]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (bound q j) fun ej =>
        hne (Prod.ext (hu ((es i).mpr ei) ((et j).mpr ej) hij).1
          (hu ((es i).mpr ei) ((et j).mpr ej) hij).2)) pp
    · exact (mul_le_mul_of_nonneg_left (bound q j) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right li pq)
  next => simpa using mul_pos pp pq

end Gauss

theorem TateRings.multiplicative (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [UniqueSums M] : GaussTypes.multiplicative K M := by
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b => rw [← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe,
      Completion.norm_coe, poly_mul]

variable [CompleteSpace K]

theorem TateRings.finiteCoeffs (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K] : GaussTypes.finiteCoeffs K M := by
  intro p
  funext i
  refine Completion.extension_coe (LipschitzWith.uniformContinuous (K := 1) ?_) p
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact bound (a-b) i

namespace Gauss

lemma coeff_coe (p : AddMonoidAlgebra K M) (i : M) :
    coeff (p : Series K M) i = p.coeff i := congrFun (TateRings.finiteCoeffs K M p) i

@[fun_prop] lemma continuous_coeff (i : M) : Continuous (fun x : Series K M => coeff x i) :=
  Completion.continuous_extension

def projection (i : M) : Series K M →+ K :=
  AddMonoidHom.mk' (fun x => coeff x i) (by
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b => rw [← Completion.coe_add, coeff_coe, coeff_coe, coeff_coe]; rfl)

lemma coeff_sub (x y : Series K M) (i : M) :
    coeff (x-y) i = coeff x i - coeff y i := map_sub (projection i) x y

lemma coeff_le (x : Series K M) (i : M) : ‖coeff x i‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) continuous_norm
  | ih a => rw [coeff_coe, Completion.norm_coe]; exact bound a i

omit [CompleteSpace K] in
lemma approx (x : Series K M) {r : ℝ} (hr : 0 < r) :
    ∃ p : AddMonoidAlgebra K M, ‖x - (p : Series K M)‖ < r := by
  obtain ⟨p,h⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x r hr
  exact ⟨p, by rwa [← dist_eq_norm]⟩

lemma same_norm {A : Type*} [NormedAddCommGroup A] [IsUltrametricDist A] {x y : A}
    (h : ‖x-y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have e := norm_add_eq_max_of_norm_ne_norm (x := -(x-y)) (y := x)
    (by rw [norm_neg]; exact h.ne)
  rwa [norm_neg, max_eq_right h.le, neg_sub, sub_add_cancel] at e

lemma attained (x : Series K M) : ∃ i, ‖coeff x i‖ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, le_antisymm (coeff_le x 0) (by simp [hx])⟩
  obtain ⟨p,hp⟩ := approx x (norm_pos_iff.mpr hx)
  let i := (exists_max p).choose
  have he : ‖coeff (p : Series K M) i‖ = ‖x‖ := by
    rw [coeff_coe, ← same_norm hp, Completion.norm_coe]; rfl
  have hl := (coeff_le _ i).trans_lt hp
  rw [coeff_sub, norm_sub_rev, ← he] at hl
  exact ⟨i, (same_norm hl).trans he⟩

lemma coeff_ext {x y : Series K M} (h : coeff x = coeff y) : x = y := by
  obtain ⟨i,hi⟩ := attained (x-y)
  rw [coeff_sub, h, sub_self, norm_zero] at hi
  exact sub_eq_zero.mp (norm_eq_zero.mp hi.symm)

end Gauss

theorem TateRings.maximum (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K] : GaussTypes.maximum K M := by
  intro x
  exact ⟨attained x, by rintro _ ⟨i,rfl⟩; exact coeff_le x i⟩

theorem TateRings.expansion (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K] : GaussTypes.expansion K M := by
  classical
  constructor
  · intro x
    apply Metric.tendsto_nhds.mpr
    intro r hr
    obtain ⟨p,hp⟩ := approx x hr
    filter_upwards [p.coeff.support.finite_toSet.eventually_cofinite_notMem] with i hi
    have hl := (coeff_le _ i).trans_lt hp
    rw [coeff_sub, coeff_coe, Finsupp.notMem_support_iff.mp hi] at hl
    rwa [dist_eq_norm]
  · intro a ha
    let f := fun i => (AddMonoidAlgebra.single i (a i) : Series K M)
    have hs : Summable f := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
        tendsto_zero_iff_norm_tendsto_zero]
      simpa only [f, Completion.norm_coe, norm_single] using
        (tendsto_zero_iff_norm_tendsto_zero.mp ha)
    have he : coeff (∑' i, f i) = a := by
      funext i
      change projection i _ = _
      rw [hs.map_tsum (projection i) (continuous_coeff i)]
      change ∑' j, coeff (f j) i = _
      simp only [f, coeff_coe, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact tsum_ite_eq i a
    exact ⟨_, he, fun _ hy => coeff_ext (hy.trans he.symm)⟩

theorem TateRings.units (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K] : GaussTypes.units K M := by
  refine ⟨fun _ => isUnit_one_sub_of_norm_lt_one, ?_⟩
  intro x a h
  have ha := (norm_nonneg x).trans_lt h
  have hu : IsUnit (1 - a⁻¹ • x) := isUnit_one_sub_of_norm_lt_one (by
    rw [norm_smul, norm_inv, inv_mul_lt_iff₀ ha, mul_one]
    exact h)
  have he := (((isUnit_iff_ne_zero.mpr (norm_pos_iff.mp ha)).map
    (algebraMap K (Series K M))).mul hu).neg
  rw [mul_sub, mul_one, ← Algebra.smul_def, smul_inv_smul₀ (norm_pos_iff.mp ha), neg_sub] at he
  exact he

namespace Gauss
open AddMonoidAlgebra

omit [CompleteSpace K] in
lemma integral_bound (p : AddMonoidAlgebra (ball K) M) :
    ‖(mapRingHom M (ball K).subtype p : AddMonoidAlgebra K M)‖ ≤ 1 := by
  apply gauss_le
  intro i
  rw [coeff_mapRingHom]
  exact (p.coeff i).property

def integralMap : AddMonoidAlgebra (ball K) M →+* ball (Series K M) :=
  (Completion.coeRingHom.comp (mapRingHom M (ball K).subtype)).codRestrict
    (ball (Series K M)) (fun p => by
      change ‖(↑(mapRingHom M (ball K).subtype p) : Series K M)‖ ≤ 1
      rw [Completion.norm_coe]
      exact integral_bound p)

def residueMap : AddMonoidAlgebra (ball K) M →+* AddMonoidAlgebra (Residue K) M :=
  mapRingHom M (Ideal.Quotient.mk (small K))

def modSmall := Ideal.Quotient.mk (small (Series K M))

omit [CompleteSpace K] in
lemma representative (x : ball (Series K M)) :
    ∃ p : AddMonoidAlgebra (ball K) M, modSmall x = modSmall (integralMap p) := by
  obtain ⟨p,h⟩ := approx (x : Series K M) zero_lt_one
  have hp : ‖p‖ ≤ 1 := by
    rw [← Completion.norm_coe]
    have hb := (norm_add_le_max ((p : Series K M) - x) (x : Series K M)).trans
      (max_le (by rw [norm_sub_rev]; exact h.le) (show ‖(x : Series K M)‖ ≤ 1 from x.property))
    rwa [sub_add_cancel] at hb
  let a : M → ball K := fun i => ⟨p.coeff i, (bound p i).trans hp⟩
  have hf : (Function.support a).Finite := by
    refine p.coeff.support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.mpr ?_
    exact fun he => hi (Subtype.ext he)
  let q : AddMonoidAlgebra (ball K) M := ofCoeff (Finsupp.ofSupportFinite a hf)
  have he : mapRingHom M (ball K).subtype q = p := by
    apply AddMonoidAlgebra.ext
    ext i
    rw [coeff_mapRingHom]
    rfl
  refine ⟨q, Ideal.Quotient.eq.mpr ?_⟩
  change ‖(x : Series K M) - ↑(mapRingHom M (ball K).subtype q)‖ < 1
  rwa [he]

lemma reduce_coeff {x : ball (Series K M)} {p : AddMonoidAlgebra (ball K) M}
    (h : modSmall x = modSmall (integralMap p)) (i : M) :
    (residueMap p).coeff i = Ideal.Quotient.mk (small K)
      ⟨coeff (x : Series K M) i, (coeff_le _ i).trans x.property⟩ := by
  have hl : ‖(x : Series K M) - ↑(mapRingHom M (ball K).subtype p)‖ < 1 :=
    Ideal.Quotient.eq.mp h
  have hb := (coeff_le _ i).trans_lt hl
  rw [Gauss.coeff_sub, coeff_coe, coeff_mapRingHom] at hb
  rw [residueMap, coeff_mapRingHom]
  exact (Ideal.Quotient.eq.mpr hb).symm

def reduce (x : ball (Series K M)) := residueMap (representative x).choose

lemma reduce_eq {x : ball (Series K M)} {p : AddMonoidAlgebra (ball K) M}
    (h : modSmall x = modSmall (integralMap p)) : reduce x = residueMap p := by
  apply AddMonoidAlgebra.ext
  ext i
  rw [reduce, reduce_coeff (representative x).choose_spec, reduce_coeff h]

def reductionHom : ball (Series K M) →+* AddMonoidAlgebra (Residue K) M where
  toFun := reduce
  map_zero' := (reduce_eq (p := 0) (by simp)).trans (map_zero _)
  map_one' := (reduce_eq (p := 1) (by simp)).trans (map_one _)
  map_add' x y := by
    obtain ⟨p,hp⟩ := representative x
    obtain ⟨q,hq⟩ := representative y
    rw [reduce_eq hp, reduce_eq hq, ← map_add]
    apply reduce_eq
    rw [map_add, hp, hq, map_add, map_add]
  map_mul' x y := by
    obtain ⟨p,hp⟩ := representative x
    obtain ⟨q,hq⟩ := representative y
    rw [reduce_eq hp, reduce_eq hq, ← map_mul]
    apply reduce_eq
    rw [map_mul, hp, hq, map_mul, map_mul]

lemma reduction_surjective :
    Function.Surjective (reductionHom (K := K) (M := M)) := by
  classical
  intro p
  let r := Ideal.Quotient.mk (small K)
  have hs : Function.Surjective r := Ideal.Quotient.mk_surjective
  let lift := fun a : Residue K => if a = 0 then (0 : ball K) else Function.surjInv hs a
  have hz : lift 0 = 0 := by simp [lift]
  have he (a : Residue K) : r (lift a) = a := by
    unfold lift
    split
    · next ha => rw [map_zero, ha]
    · exact Function.surjInv_eq hs a
  let q : AddMonoidAlgebra (ball K) M := ofCoeff (p.coeff.mapRange lift hz)
  refine ⟨integralMap q, (reduce_eq (p := q) rfl).trans ?_⟩
  apply AddMonoidAlgebra.ext
  ext i
  rw [residueMap, coeff_mapRingHom]
  exact he (p.coeff i)

lemma reduction_kernel : RingHom.ker (reductionHom (K := K) (M := M)) =
    small (Series K M) := by
  ext x
  rw [RingHom.mem_ker]
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := attained (x : Series K M)
    have he := reduce_coeff (representative x).choose_spec i
    change (reductionHom x).coeff i = _ at he
    rw [hx, coeff_zero, Finsupp.zero_apply] at he
    have hl : ‖coeff (x : Series K M) i‖ < 1 := Ideal.Quotient.eq_zero_iff_mem.mp he.symm
    rwa [hi] at hl
  · intro hx
    have he : modSmall x = modSmall (integralMap (0 : AddMonoidAlgebra (ball K) M)) := by
      rw [map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    exact (reduce_eq he).trans (map_zero _)

end Gauss

theorem TateRings.reduction (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (M : Type) [AddCommMonoid M] [CompleteSpace K] : GaussTypes.reduction K M := by
  exact ⟨reductionHom, reduction_surjective, reduction_kernel, fun x i =>
    ⟨(coeff_le _ i).trans x.property, reduce_coeff (representative x).choose_spec i⟩⟩

namespace Gauss

omit [CompleteSpace K] in
instance small_maximal : (small K).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  constructor
  · change ¬ ‖(1 : K)‖ < 1
    simp
  · intro J x _ hx hJ
    have he : ‖(x : K)‖ = 1 := le_antisymm x.property (le_of_not_gt hx)
    let y : ball K := ⟨(x : K)⁻¹, by
      change ‖(x : K)⁻¹‖ ≤ 1
      rw [norm_inv, he, inv_one]⟩
    have hy : y * x = 1 := Subtype.ext (inv_mul_cancel₀
      (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)))
    exact hy ▸ J.mul_mem_left y hJ

scoped instance residueField : Field (Residue K) := Ideal.Quotient.field _

omit [CompleteSpace K] in
theorem densePolynomials : DenseRange (Completion.coeRingHom :
    AddMonoidAlgebra K M →+* Series K M) := Completion.denseRange_coe

theorem unit_near_constant (x : Series K M) (a : K)
    (h : ‖x - algebraMap K _ a‖ < ‖a‖) : IsUnit x := by
  have hu := (TateRings.units K M).2 (x - algebraMap K _ a) (-a) (by rwa [norm_neg])
  rwa [map_neg, sub_neg_eq_add, sub_add_cancel] at hu

end Gauss
end GeoVolumeTwo
