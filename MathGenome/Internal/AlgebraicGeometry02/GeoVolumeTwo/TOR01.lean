import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Gordan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Laurent
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section
namespace GeoVolumeTwo.TOR01
open Toric AddMonoidAlgebra
open scoped nonZeroDivisors
universe u v t

theorem monoid : TOR01Spec.monoid.{u} := by
  intro N _ h σ hs
  obtain ⟨r,w,_,hb⟩ := Gordan.finiteGeneration h hs.1
  exact ⟨⟨_, (Set.finite_range w).union hb.1, hb.2⟩, Gordan.saturated, Gordan.differences h hs⟩

private lemma clearDenoms {A : Type*} [CommRing A] {k : Type*} [Field k]
    {B : Type*} [AddCommMonoid B] (F : A →+* AddMonoidAlgebra k B) (S : Submonoid A)
    (h : ∀ (m : B) (c : k), ∃ p : A × S, single m c * F p.2 = F p.1)
    (f : AddMonoidAlgebra k B) : ∃ p : A × S, f * F p.2 = F p.1 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨(0,1), by simp⟩
  | single m c => exact h m c
  | add f g hf hg =>
    obtain ⟨⟨a,s⟩,ha⟩ := hf
    obtain ⟨⟨b,t⟩,hb⟩ := hg
    refine ⟨(a*t.val+b*s.val,s*t), ?_⟩
    dsimp only at ha hb ⊢
    rw [Submonoid.coe_mul, map_mul, add_mul, ← mul_assoc, ha, mul_comm (F s.val),
      ← mul_assoc g, hb, map_add, map_mul, map_mul]

set_option maxHeartbeats 800000 in
theorem fractions : TOR01Spec.fractions.{u,v,t} := by
  intro N _ h σ hs k _ K _ _ _
  let A := MonoidRing k (chartMonoid σ)
  let B := Laurent k (Character N)
  let F := (inclusion k (chartMonoid σ)).toRingHom
  let G := algebraMap B K
  let := (G.comp F).toAlgebra
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective B K).comp (inclusion_injective k (chartMonoid σ)))
  let S := (IsUnit.submonoid B).comap F.toMonoidHom
  have clear (f : B) : ∃ a b : A, G f = G (F a) / G (F b) := by
    have aux (m : Character N) (c : k) : ∃ p : A × S, single m c * F p.2 = F p.1 := by
      obtain ⟨a,ha,b,hb,rfl⟩ := Gordan.differences h hs m
      refine ⟨(single ⟨a,ha⟩ c, ⟨single ⟨b,hb⟩ 1, ?_⟩), ?_⟩
      · change IsUnit (inclusion k _ (single ⟨b,hb⟩ 1))
        rw [inclusion_single]
        exact chi_isUnit k b
      · change single (a-b) c * inclusion k _ (single ⟨b,hb⟩ 1) =
          inclusion k _ (single ⟨a,ha⟩ c)
        rw [inclusion_single, inclusion_single, single_mul_single, mul_one, sub_add_cancel]
    obtain ⟨⟨a,b⟩,e⟩ := clearDenoms F S aux f
    have hu : IsUnit (F b) := b.property
    exact ⟨a,b,(eq_div_iff (hu.map G).ne_zero).mpr (by rw [← map_mul]; exact congrArg G e)⟩
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective B z
  obtain ⟨a,b,ha⟩ := clear x
  obtain ⟨c,d,hc⟩ := clear y
  refine ⟨a*d,b*c,?_⟩
  change G x / G y = G (F (a*d)) / G (F (b*c))
  rw [ha,hc,map_mul,map_mul,map_mul,map_mul]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, ← div_mul_eq_div_div]

theorem face : TOR01Spec.face.{u,v} := by
  intro N _ h σ τ hs ht
  obtain ⟨e,he,hz,_,shift⟩ := Gordan.faceLocalization h hs.1 ht
  have le : chartMonoid σ ≤ chartMonoid τ := fun _ hm x hx =>
    hm x (ConeDual.faceSub ht hx)
  let E : chartMonoid σ := ⟨e,he⟩
  refine ⟨le,E,?_⟩
  intro k _
  let j := AddSubmonoid.inclusion le
  let F := (mapDomainAlgHom k k j).toRingHom
  let S := Submonoid.powers (single E (1:k))
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (congrArg (fun m : chartMonoid τ => m.val) e)
  have hu : IsUnit (F (single E 1)) := by
    have hn : -e ∈ chartMonoid τ := by
      intro x hx
      change 0 ≤ extendCharacter N (-e) x
      rw [map_neg,LinearMap.neg_apply,hz x hx,neg_zero]
    let b : chartMonoid τ := ⟨-e,hn⟩
    refine isUnit_iff_exists_inv.mpr ⟨single b 1,?_⟩
    change mapDomain j (single E (1:k)) * single b 1 = 1
    rw [mapDomain_single,single_mul_single,show j E + b = 0 from Subtype.ext (add_neg_cancel e),
      mul_one]
    rfl
  let := F.toAlgebra
  change IsLocalization S (MonoidRing k (chartMonoid τ))
  constructor
  constructor
  · rintro ⟨s,n,rfl⟩
    change IsUnit (F (single E 1 ^ n))
    rw [map_pow]
    exact hu.pow n
  · apply clearDenoms F S
    intro m c
    obtain ⟨a,ha,n,eq⟩ := (shift m).mp m.property
    let A : chartMonoid σ := ⟨a,ha⟩
    refine ⟨(single A c, ⟨single E 1 ^ n, n,rfl⟩),?_⟩
    change single m c * mapDomain j (single E (1:k) ^ n) = mapDomain j (single A c)
    rw [single_pow,one_pow,mapDomain_single,mapDomain_single,single_mul_single,mul_one]
    have me : m + j (n • E) = j A := by
      apply Subtype.ext
      change (m : Character N) + n • e = a
      rw [eq,smul_neg,neg_add_cancel_right]
    rw [me]
  · intro x y eq
    exact ⟨1,congrArg ((1 : S).val * ·) (mapDomain_injective (R := k) hj eq)⟩

private lemma weightCriterion {M : Type*} [AddCommGroup M] (h : IsLattice M)
    (k : Type*) [Field k] (K : Type*) [Field K] [Algebra (Laurent k M) K]
    [IsFractionRing (Laurent k M) K] (w : M →+ ℤ) :
    ∃ V : Valuation K (WithZero (Multiplicative ℤ)), ∀ f : Laurent k M,
      V (algebraMap _ K f) ≤ 1 ↔ ∀ m, f.coeff m ≠ 0 → 0 ≤ w m := by
  obtain ⟨V,hv⟩ := Laurent.valuation k M h w K
  refine ⟨V,fun f => ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨a,ha,eq⟩ := hv f hf
  rw [eq, WithZero.exp_le_one_iff, neg_nonpos]
  obtain ⟨m,hm,rfl⟩ := ha.1
  exact ⟨fun h i hi => h.trans (ha.2 i hi),fun h => h m hm⟩

private lemma integralBound {A : Type*} [CommRing A] {K : Type*} [Field K]
    [Algebra A K] (V : Valuation K (WithZero (Multiplicative ℤ)))
    (h : ∀ a, V (algebraMap A K a) ≤ 1) {x : K} (hx : IsIntegral A x) : V x ≤ 1 := by
  let φ := (algebraMap A K).codRestrict V.integer h
  apply (Valuation.integer.integers V).isIntegral_iff_v_le_one.mp
  exact hx.map_of_comp_eq φ (RingHom.id K) rfl

private lemma supportInChart {M : Type*} [AddCommGroup M] {k : Type*} [Field k]
    (S : AddSubmonoid M) (f : MonoidRing k S) (m : M)
    (hm : (inclusion k S f).coeff m ≠ 0) : m ∈ S := by
  classical
  change (mapDomain S.subtype f).coeff m ≠ 0 at hm
  rw [coeff_mapDomain] at hm
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.mpr hm))
  exact a.property

private lemma testGenerators {N : Type*} [AddCommGroup N] {r : ℕ}
    (w : Fin r → N) (m : Character N) :
    m ∈ chartMonoid (positiveSpan w) ↔ ∀ i, 0 ≤ m (w i) := by
  change extendCharacter N m ∈ dualCone (ConeDual.Comb (toReal N ∘ w)) ↔ _
  rw [ConeDual.dualComb]
  apply forall_congr'
  intro i
  change 0 ≤ pairing (extendCharacter N m) (toReal N (w i)) ↔ _
  rw [pairing_lattice]
  norm_cast

set_option maxHeartbeats 1000000 in
theorem normal : TOR01Spec.normal.{u,v} := by
  intro N _ h σ hs k _
  obtain ⟨r,w,rfl⟩ := hs.1
  let S := chartMonoid (positiveSpan w)
  let A := MonoidRing k S
  let B := Laurent k (Character N)
  have hl := Laurent.characterLattice h
  obtain ⟨hd,hu⟩ := Laurent.factorial k (Character N) hl
  refine ⟨(inclusion_injective k S).isDomain (inclusion k S),?_⟩
  let K := FractionRing B
  let G := algebraMap B K
  let F := (inclusion k S).toRingHom
  let := (G.comp F).toAlgebra
  have : IsFractionRing A K := fractions h hs k K
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  have hi : IsIntegral B x := hx.map_of_comp_eq F (RingHom.id K) rfl
  have hn : IsIntegrallyClosed B := inferInstance
  obtain ⟨f,rfl⟩ := (isIntegrallyClosed_iff K).mp hn hi
  have supp : ↑f.coeff.support ⊆ Set.range S.subtype := by
    intro m hm
    suffices m ∈ S from ⟨⟨m,this⟩,rfl⟩
    apply (testGenerators w m).mpr
    intro i
    let W : Character N →+ ℤ := {
      toFun := fun a => a (w i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    obtain ⟨V,hv⟩ := weightCriterion hl k K W
    have bound (a : A) : V (algebraMap A K a) ≤ 1 := by
      apply (hv (inclusion k S a)).mpr
      intro b hb
      exact (testGenerators w b).mp (supportInChart S a b hb) i
    exact (hv f).mp (integralBound V bound hx) m (Finsupp.mem_support_iff.mp hm)
  refine ⟨comapDomain S.subtype Subtype.val_injective f,?_⟩
  exact congrArg G (mapDomain_comapDomain supp Subtype.val_injective)

end GeoVolumeTwo.TOR01
