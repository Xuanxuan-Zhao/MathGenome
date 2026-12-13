import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ValuePoints
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace GeoVolumeTwo.ValuePoints
open Trop Toric Polynomial Filter Topology
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K)

theorem divisible : ∀ a ∈ valueGroup v, ∀ d : ℕ, 0 < d → ∃ b ∈ valueGroup v, d • b = a := by
  rintro _ ⟨x,rfl⟩ d hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) hd
  have h : z ≠ 0 := fun h => x.ne_zero (hz.symm.trans (by rw [h, zero_pow hd.ne']))
  refine ⟨unitValue v (Units.mk0 z h), ⟨_,rfl⟩, ?_⟩
  simp only [unitValue, Units.val_mk0, ← hz, map_pow, WithZero.log_pow, smul_neg]

theorem residue : IsAlgClosed (residueField v) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  let r := IsLocalRing.residue (integers v)
  have hl : p ∈ lifts r :=
    (p.lifts_iff_coeff_lifts).2 fun i => IsLocalRing.residue_surjective _
  obtain ⟨q,hq,hd,hm⟩ := lifts_and_degree_eq_and_monic hl hp
  let j := algebraMap (integers v) K
  have hdeg : (q.map j).degree ≠ 0 := by
    rw [hm.degree_map, hd]
    exact (degree_pos_of_irreducible hi).ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral (integers v) x :=
    ⟨q,hm,by rw [← eval_map]; exact hx⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have ha : q.eval a = 0 := by
    apply IsFractionRing.injective (integers v) K
    rw [map_zero, ← eval_map_apply]
    exact hx
  exact ⟨r a, by rw [← hq, eval_map_apply, ha, map_zero]⟩

private def values : Submodule ℚ ℝ where
  carrier := valueGroup v
  zero_mem' := ⟨1, by simp [unitValue]⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨x*y, ?_⟩
    simp only [unitValue, Units.val_mul, map_mul]
    rw [WithZero.log_mul (by simp) (by simp), neg_add]
  smul_mem' := by
    intro q a ha
    obtain ⟨b,⟨x,hx⟩,hb⟩ := divisible v a ha q.den q.den_pos
    refine ⟨x ^ q.num, ?_⟩
    have he : unitValue v (x ^ q.num) = q.num • unitValue v x := by
      simp [unitValue, Units.val_zpow_eq_zpow_val, map_zpow₀]
    rw [he, hx, ← hb, Rat.smul_def, Rat.cast_def, zsmul_eq_mul, nsmul_eq_mul]
    have h : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp

theorem dense (hv : ∃ x : Kˣ, unitValue v x ≠ 0) : Dense (valueGroup v) := by
  obtain ⟨x,hx⟩ := hv
  intro a
  let g : ℝ → ℝ := fun t => t * unitValue v x
  have hc : Continuous g := continuous_id.mul continuous_const
  have h := mem_closure_image hc.continuousAt (Rat.denseRange_cast (a / unitValue v x))
  change a ∈ closure (valueGroup v)
  rw [show g (a / unitValue v x) = a from div_mul_cancel₀ _ hx] at h
  refine closure_mono ?_ h
  rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
  exact (values v).smul_mem q (show unitValue v x ∈ values v from ⟨x,rfl⟩)

/-- A rational projection fixes the constants in G. On the remaining summand
we can vary the images of a basis independently, as each evaluation uses
only finitely many basis coefficients. -/
private theorem approximate (G : Submodule ℚ ℝ) (hG : Dense (G : Set ℝ))
    {n : ℕ} (w : Fin n → ℝ) :
    w ∈ closure {y : Fin n → ℝ | ∃ L : ℝ →ₗ[ℚ] ℝ, (∀ x ∈ G, L x = x) ∧
      (∀ x, L x ∈ G) ∧ ∀ i, y i = L (w i)} := by
  obtain ⟨p,hp⟩ := G.subtype.exists_leftInverse_of_injective G.ker_subtype
  let P := G.subtype.comp p
  let B := Module.Free.chooseBasis ℚ ℝ
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let L (t : I → ℝ) := P + (B.constr ℚ t).comp (LinearMap.id - P)
  let F (t : I → ℝ) (i : Fin n) := L t (w i)
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    change Continuous fun t : I → ℝ => P (w i) + B.constr ℚ t (w i - P (w i))
    simp only [Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j))
  have hd : Dense (Set.pi (Set.univ : Set I) fun _ => (G : Set ℝ)) :=
    dense_pi _ (fun _ _ => hG)
  have hB : F B = w := by
    have hid : B.constr ℚ (⇑B) = LinearMap.id := B.constr_self ℚ LinearMap.id
    funext i
    simp [F,L,hid]
  have h := mem_closure_image hc.continuousAt (hd B)
  rw [hB] at h
  refine closure_mono ?_ h
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨L t, ?_, ?_, fun _ => rfl⟩
  · intro x hx
    have he : P x = x := congrArg G.subtype (LinearMap.congr_fun hp (⟨x,hx⟩ : G))
    simp [L, he]
  · intro x
    change P x + B.constr ℚ t (x - P x) ∈ G
    rw [Module.Basis.constr_apply, Finsupp.sum]
    exact G.add_mem (p x).property (G.sum_mem fun i _ => G.smul_mem _ (ht i (Set.mem_univ _)))

theorem activeClosure (hv : ∃ x : Kˣ, unitValue v x ≠ 0)
    {n : ℕ} (f : CoordLaurent K n) (_hf : f ≠ 0) (w : Fin n → ℝ) :
    w ∈ closure {y | (∀ i, y i ∈ valueGroup v) ∧ active v f y = active v f w} := by
  classical
  let c (m : Exponents n) := -WithZero.log (v (f.coeff m))
  let W (m : Exponents n) (y : Fin n → ℝ) := c m + Trop.pairing y m
  have hw (m) (hm : m ∈ f.coeff.support) (y : Fin n → ℝ) :
      weight v f y m = ↑(W m y) := by
    simp only [weight, nu, ite_eq_right (Finsupp.mem_support_iff.mp hm), W, c, WithTop.coe_add]
  have hc (m) : Continuous (W m) := by
    unfold W Trop.pairing
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const)
  have hs : ∀ᶠ y in 𝓝 w, ∀ m ∈ f.coeff.support, ∀ j ∈ f.coeff.support,
      W m w < W j w → W m y < W j y := by
    refine (eventually_all_finset _).2 fun m _ => (eventually_all_finset _).2 fun j _ => ?_
    by_cases h : W m w < W j w
    · exact ((hc m).continuousAt.tendsto.eventually_lt (hc j).continuousAt.tendsto h).mono
        fun _ hy _ => hy
    · exact Eventually.of_forall fun _ he => (h he).elim
  have ha := mem_closure_iff_frequently.mp (approximate (values v) (dense v hv) w)
  apply mem_closure_iff_frequently.mpr
  refine (ha.and_eventually hs).mono ?_
  rintro y ⟨⟨L,hfix,hr,hy⟩,hlt⟩
  have hmap (m) (hm : m ∈ f.coeff.support) : W m y = L (W m w) := by
    have hm' := Finsupp.mem_support_iff.mp hm
    have hcm : c m ∈ values v := ⟨Units.mk0 _ hm',rfl⟩
    unfold W Trop.pairing
    rw [map_add, hfix _ hcm, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hy, mul_comm, ← zsmul_eq_mul, mul_comm (w i), ← zsmul_eq_mul, map_zsmul]
  have hle (m) (hm : m ∈ f.coeff.support) (j) (hj : j ∈ f.coeff.support) :
      weight v f y m ≤ weight v f y j ↔ weight v f w m ≤ weight v f w j := by
    rw [hw m hm, hw j hj, hw m hm, hw j hj, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor
    · exact fun h => le_of_not_gt fun he => (hlt j hj m hm he).not_ge h
    intro h
    rcases h.eq_or_lt with he|he
    · rw [hmap m hm, hmap j hj, he]
    · exact (hlt m hm j hj he).le
  refine ⟨fun i => hy i ▸ hr (w i), ?_⟩
  ext m
  exact and_congr_right fun hm => forall_congr' fun j => forall_congr' fun hj => hle m hm j hj

end GeoVolumeTwo.ValuePoints
