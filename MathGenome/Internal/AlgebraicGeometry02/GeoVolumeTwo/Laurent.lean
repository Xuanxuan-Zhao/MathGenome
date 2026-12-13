import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Characters
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.Algebra.Order.GroupWithZero.Canonical

noncomputable section
namespace GeoVolumeTwo.Laurent
open Toric AddMonoidAlgebra
universe u v t
variable {k : Type u} [Field k] {M : Type v} [AddCommGroup M]

theorem inverse : LaurentTypes.inverse.{u,v} := by
  intro k _ M _ m
  exact ⟨chi_isUnit k m, by rw [← chi_add, add_neg_cancel, chi_zero],
    by rw [← chi_add, neg_add_cancel, chi_zero]⟩

theorem chart : LaurentTypes.chart.{u,v} := by
  intro k _ M _ S
  refine ⟨inclusion_injective k S, le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
  · rintro _ ⟨f, rfl⟩
    change inclusion k S f ∈ _
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single m r =>
      rw [inclusion_single, show single (m : M) r = r • chi k (m : M) by simp [chi]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · rintro _ ⟨m, rfl⟩
    exact ⟨single m 1, inclusion_single k S m 1⟩

private theorem two (h : IsLattice M) : TwoUniqueSums M := by
  let := h.2
  exact (Module.Free.chooseBasis ℤ M).repr.toAddEquiv.twoUniqueSums_iff.mpr inferInstance

private theorem supp {f : Laurent k M} (hf : f ≠ 0) : f.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun e => hf (AddMonoidAlgebra.ext e)

private theorem oneIndex {m : M} (h : (1 : Laurent k M).coeff m ≠ 0) : m = 0 := by
  classical
  by_contra hm
  simp [one_def, Ne.symm hm] at h

theorem units : LaurentTypes.units.{u,v} := by
  classical
  intro k _ M _ h f
  let := two h
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hu
    have hpos := Finset.card_pos.mpr (supp hu.ne_zero)
    have gpos := Finset.card_pos.mpr (supp (show g ≠ 0 by
      intro e; simp [e] at hg))
    have uniq (p : M × M) (hp : p ∈ f.coeff.support ×ˢ g.coeff.support)
        (u : UniqueAdd f.coeff.support g.coeff.support p.1 p.2) : p.1 + p.2 = 0 := by
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
      apply oneIndex (k := k)
      rw [← hg, coeff_mul_add_of_uniqueAdd u]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    have hc : f.coeff.support.card = 1 := by
      by_contra hn
      obtain ⟨p,hp,q,hq,ne,up,uq⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card
        (A := f.coeff.support) (B := g.coeff.support)
        (Nat.one_lt_mul_iff.mpr ⟨hpos,gpos,Or.inl (by omega)⟩)
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
      obtain ⟨ea,eb⟩ := uq ha hb ((uniq p hp up).trans (uniq q hq uq).symm)
      exact ne (Prod.ext ea eb)
    obtain ⟨m,hm⟩ := Finset.card_eq_one.mp hc
    refine ⟨Units.mk0 (f.coeff m) (Finsupp.mem_support_iff.mp (by simp [hm])), m, ?_⟩
    ext x
    by_cases e : m = x
    · subst x; simp [chi]
    · have hx : f.coeff x = 0 := Finsupp.notMem_support_iff.mp (by simp [hm, Ne.symm e])
      simp [chi, e, hx]
  · rintro ⟨c,m,rfl⟩
    rw [Algebra.smul_def]
    exact (c.isUnit.map _).mul (chi_isUnit k m)

private theorem ufd (k : Type u) [Field k] {ι : Type v}
    (e : (ι →₀ ℤ) ≃+ M) : UniqueFactorizationMonoid (Laurent k M) := by
  let j : (ι →₀ ℕ) →+ (ι →₀ ℤ) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  let d := e.toAddMonoidHom.comp j
  have hd : Function.Injective d := by
    intro x y h
    have eq : j x = j y := e.injective h
    ext i
    exact Nat.cast_injective (R := ℤ) (congrArg (fun z : ι →₀ ℤ => z i) eq)
  have diff (m : M) : ∃ x y, m + d y = d x := by
    let z := e.symm m
    refine ⟨z.mapRange Int.toNat rfl, z.mapRange (fun n => (-n).toNat) rfl, ?_⟩
    apply e.symm.injective
    simp only [map_add, d, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    ext i
    change z i + ↑((-z i).toNat) = ↑((z i).toNat)
    omega
  let F : MvPolynomial ι k →ₐ[k] Laurent k M := mapDomainAlgHom k k d
  let : Algebra (MvPolynomial ι k) (Laurent k M) := F.toRingHom.toAlgebra
  let S : Submonoid (MvPolynomial ι k) := (IsUnit.submonoid _).comap F.toMonoidHom
  have loc : IsLocalization S (Laurent k M) := by
    constructor
    constructor
    · exact fun s => s.property
    · intro f
      change ∃ p : MvPolynomial ι k × S, f * F p.2 = F p.1
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨(0,1), by simp⟩
      | add f g hf hg =>
        obtain ⟨⟨a,s⟩,ha⟩ := hf
        obtain ⟨⟨b,t⟩,hb⟩ := hg
        refine ⟨(a*t.val+b*s.val,s*t), ?_⟩
        dsimp only at ha hb ⊢
        rw [Submonoid.coe_mul, map_mul, add_mul, ← mul_assoc, ha, mul_comm (F s.val),
          ← mul_assoc g, hb, map_add, map_mul, map_mul]
      | single m c =>
        obtain ⟨x,y,he⟩ := diff m
        have hs : single y (1:k) ∈ S := by
          change IsUnit (mapDomain d (single y (1:k)))
          rw [mapDomain_single]
          exact chi_isUnit k _
        refine ⟨(single x c, ⟨_,hs⟩), ?_⟩
        change single m c * mapDomain d (single y (1:k)) = mapDomain d (single x c)
        rw [mapDomain_single, mapDomain_single, single_mul_single, he, mul_one]
    · intro x y h
      exact ⟨1, congrArg ((1 : S).val * ·) (mapDomain_injective (R := k) hd h)⟩
  exact UniqueFactorizationMonoid.of_isLocalization S _

theorem factorial : LaurentTypes.factorial.{u,v} := by
  intro k _ M _ h
  let := two h
  let := h.2
  exact ⟨inferInstance, ufd k (Module.Free.chooseBasis ℤ M).repr.toAddEquiv.symm⟩


private theorem partCoeff (w : M →+ ℤ) (f : Laurent k M) (a : ℤ) (m : M) :
    (weightPart w f a).coeff m = if w m = a then f.coeff m else 0 :=
  Finsupp.filter_apply (fun i => w i = a) f.coeff m

private theorem convolution [DecidableEq M] (x y : Laurent k M) (m : M)
    (s t : Finset M) (hx : x.coeff.support ⊆ s) (hy : y.coeff.support ⊆ t) :
    (x*y).coeff m = ∑ i ∈ s, ∑ j ∈ t,
      if i+j = m then x.coeff i * y.coeff j else 0 := by
  rw [coeff_mul, Finsupp.sum_of_support_subset _ hx _ (by simp)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finsupp.sum_of_support_subset _ hy _ (by simp)

private theorem partSub (w : M →+ ℤ) (f : Laurent k M) (a : ℤ) :
    (weightPart w f a).coeff.support ⊆ f.coeff.support := Finset.filter_subset _ _

private theorem partMul {w : M →+ ℤ} {f g : Laurent k M} {a b : ℤ}
    (hf : HasWeightOrder w f a) (hg : HasWeightOrder w g b) :
    weightPart w (f*g) (a+b) = weightPart w f a * weightPart w g b := by
  classical
  ext m
  rw [partCoeff, convolution f g m _ _ (Finset.Subset.refl _) (Finset.Subset.refl _),
    convolution _ _ m _ _ (partSub ..) (partSub ..)]
  by_cases hm : w m = a+b
  · rw [ite_eq_left hm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases e : i+j = m
    · have hi' := hf.2 i (Finsupp.mem_support_iff.mp hi)
      have hj' := hg.2 j (Finsupp.mem_support_iff.mp hj)
      rw [← e, map_add] at hm
      simp [partCoeff, show w i = a by omega, show w j = b by omega]
    · simp [e]
  · rw [ite_eq_right hm, eq_comm]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [partCoeff, partCoeff]
    split_ifs with e ei ej <;> try simp
    exact (hm (by rw [← e, map_add, ei, ej])).elim

private theorem partNe {w : M →+ ℤ} {f : Laurent k M} {a : ℤ}
    (hf : HasWeightOrder w f a) : weightPart w f a ≠ 0 := by
  obtain ⟨m,hm,e⟩ := hf.1
  intro hz
  have := partCoeff w f a m
  simp [hz,e,hm.symm] at this

theorem orderMul : LaurentTypes.orderMul.{u,v} := by
  classical
  intro k _ M _ h w f g a b hf hg
  let := two h
  refine ⟨partMul hf hg, ?_, ?_⟩
  · have hn : weightPart w (f*g) (a+b) ≠ 0 := by
      rw [partMul hf hg]
      exact mul_ne_zero (partNe hf) (partNe hg)
    obtain ⟨m,hm⟩ := supp hn
    rw [Finsupp.mem_support_iff, partCoeff] at hm
    split at hm
    · exact ⟨m,hm,by assumption⟩
    · contradiction
  · intro m hm
    by_contra! hl
    apply hm
    rw [coeff_mul, Finsupp.sum, Finset.sum_eq_zero]
    intro i hi
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j hj
    apply ite_eq_right
    intro e
    rw [← e, map_add] at hl
    exact (not_le.mpr hl) (add_le_add (hf.2 i (Finsupp.mem_support_iff.mp hi))
      (hg.2 j (Finsupp.mem_support_iff.mp hj)))

theorem existsOrder (w : M →+ ℤ) {f : Laurent k M} (hf : f ≠ 0) :
    ∃ a, HasWeightOrder w f a := by
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image _ w (supp hf)
  exact ⟨w m, ⟨m, Finsupp.mem_support_iff.mp hm, rfl⟩,
    fun i hi => hmin i (Finsupp.mem_support_iff.mpr hi)⟩

theorem orderUnique {w : M →+ ℤ} {f : Laurent k M} {a b : ℤ}
    (ha : HasWeightOrder w f a) (hb : HasWeightOrder w f b) : a = b := by
  obtain ⟨i,hi,rfl⟩ := ha.1
  obtain ⟨j,hj,rfl⟩ := hb.1
  exact le_antisymm (ha.2 j hj) (hb.2 i hi)

theorem valuation : LaurentTypes.valuation.{u,v,t} := by
  classical
  intro k _ M _ h w K _ _ _
  let := two h
  have aux (f : Laurent k M) : ∃ v : WithZero (Multiplicative ℤ),
      (f = 0 → v = 0) ∧ ∀ a, HasWeightOrder w f a → v = WithZero.exp (-a) := by
    by_cases hf : f = 0
    · subst f
      refine ⟨0, fun _ => rfl, fun a ha => ?_⟩
      obtain ⟨m,hm,_⟩ := ha.1
      simp at hm
    obtain ⟨a,ha⟩ := existsOrder w hf
    exact ⟨WithZero.exp (-a), fun e => (hf e).elim, fun b hb => by rw [orderUnique ha hb]⟩
  choose v hv using aux
  have vz := (hv 0).1 rfl
  have bound (f : Laurent k M) (m : M) (hm : f.coeff m ≠ 0) :
      WithZero.exp (-w m) ≤ v f := by
    obtain ⟨a,ha⟩ := existsOrder w (show f ≠ 0 by intro e; simp [e] at hm)
    rw [(hv f).2 a ha, WithZero.exp_le_exp]
    exact neg_le_neg (ha.2 m hm)
  let V : Valuation (Laurent k M) (WithZero (Multiplicative ℤ)) := {
    toFun := v
    map_zero' := vz
    map_one' := by
      have ho : HasWeightOrder w (1 : Laurent k M) 0 :=
        ⟨⟨0,by simp,map_zero w⟩, fun m hm => by rw [oneIndex hm, map_zero]⟩
      rw [(hv 1).2 0 ho, neg_zero, WithZero.exp_zero]
    map_mul' := by
      intro f g
      by_cases hf : f = 0
      · simp [hf,vz]
      by_cases hg : g = 0
      · simp [hg,vz]
      obtain ⟨a,ha⟩ := existsOrder w hf
      obtain ⟨b,hb⟩ := existsOrder w hg
      rw [(hv (f*g)).2 _ (orderMul h w f g a b ha hb).2,
        (hv f).2 a ha, (hv g).2 b hb, neg_add, WithZero.exp_add]
    map_add_le_max' := by
      intro f g
      by_cases he : f+g = 0
      · rw [he,vz]; exact zero_le
      obtain ⟨a,ha⟩ := existsOrder w he
      rw [(hv _).2 a ha]
      obtain ⟨m,hm,rfl⟩ := ha.1
      by_cases hf : f.coeff m = 0
      · exact le_max_of_le_right (bound g m (by simpa [hf] using hm))
      · exact le_max_of_le_left (bound f m hf)
  }
  let S := nonZeroDivisors (Laurent k M)
  have hs : S ≤ V.supp.primeCompl := by
    intro f hf
    obtain ⟨a,ha⟩ := existsOrder w (nonZeroDivisors.ne_zero hf)
    change v f ≠ 0
    rw [(hv _).2 _ ha]
    exact WithZero.exp_ne_zero
  refine ⟨V.extendToLocalization hs K, ?_⟩
  intro f hf
  obtain ⟨a,ha⟩ := existsOrder w hf
  refine ⟨a,ha,?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply]
  exact (hv f).2 a ha

/-- The lattice hypotheses above apply to the exponent group in the fan construction. -/
theorem characterLattice (h : IsLattice M) : IsLattice (Character M) := by
  obtain ⟨hf, hb⟩ := h
  exact ⟨inferInstance, inferInstance⟩

/-- The extended valuation computes the difference of orders on fractions. -/
theorem fractionOrder {K : Type t} [Field K] [Algebra (Laurent k M) K]
    {w : M →+ ℤ} (V : Valuation K (WithZero (Multiplicative ℤ)))
    (hv : ∀ f : Laurent k M, f ≠ 0 → ∃ a, HasWeightOrder w f a ∧
      V (algebraMap _ K f) = WithZero.exp (-a))
    {f g : Laurent k M} {a b : ℤ} (hf : HasWeightOrder w f a) (hg : HasWeightOrder w g b) :
    V (algebraMap _ K f / algebraMap _ K g) = WithZero.exp (-(a-b)) := by
  have eqv {x : Laurent k M} {i : ℤ} (hi : HasWeightOrder w x i) :
      V (algebraMap _ K x) = WithZero.exp (-i) := by
    obtain ⟨m,hm,_⟩ := hi.1
    obtain ⟨j,hj,he⟩ := hv x (by intro e; simp [e] at hm)
    rw [orderUnique hi hj, he]
  rw [map_div₀, eqv hf, eqv hg, neg_sub, sub_eq_add_neg, WithZero.exp_add,
    div_eq_mul_inv, ← WithZero.exp_neg, neg_neg, mul_comm]

end GeoVolumeTwo.Laurent
