import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MatrixStates
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Gns

noncomputable section
namespace IndexGeometry.AN10.MatrixStates
open C03.States.Spec Star.Spec Matrix C03
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace MatrixOrder
set_option maxHeartbeats 800000
variable {n : ℕ}
local notation "I" => Fin n
local notation "M" => Mat n
local notation "E" => Vec n
local notation "T" => (toEuclideanCLM (n := Fin n) (𝕜 := ℂ))

private lemma valueOne {f : M →L[ℂ] ℂ} (hf : IsState _ f) : f 1 = 1 := by
  rw [← PositiveExtension.normOneValue _ f hf.1, hf.2, Complex.ofReal_one]

private lemma stateOfTrace {r : M} {f : M →L[ℂ] ℂ} (hr : r.PosSemidef)
    (ht : r.trace = 1) (he : ∀ a, f a = trace (r * a)) : IsState _ f := by
  have hp : IsPositiveFunctional _ f := by
    intro a
    rw [he, ← mul_assoc, trace_mul_cycle]
    exact (hr.mul_mul_conjTranspose_same a).trace_nonneg
  refine ⟨hp, Complex.ofReal_injective ?_⟩
  rw [PositiveExtension.normOneValue _ f hp, he, mul_one, ht, Complex.ofReal_one]

theorem realization : Spec.realization := by
  intro n r hr ht
  let f := ((traceLinearMap (Fin n) ℂ ℂ).comp (LinearMap.mul ℂ _ r)).toContinuousLinearMap
  exact ⟨f, stateOfTrace hr ht (fun _ => rfl), fun _ => rfl⟩

theorem classification : Spec.classification := by
  intro n f
  constructor
  · intro hf
    let r : Mat n := of fun i j => f (single j i 1)
    have he (a : Mat n) : f a = trace (r * a) := by
      rw [matrix_eq_sum_single a]
      simp only [map_sum, Finset.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [trace_mul_single]
      have h : single i j (a i j) = a i j • single i j (1 : ℂ) := by simp [smul_single]
      rw [h, map_smul]
      simp [r, mul_comm]
    have ht := valueOne hf
    rw [he, mul_one] at ht
    refine ⟨r, ⟨?_, ht, he⟩, fun s hs => ext_iff_trace_mul_right.mpr fun x =>
      (hs.2.2 x).symm.trans (he x)⟩
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simpa [r, star_eq_conjTranspose] using
        ((PositiveExtension.schwarz _ f hf.1).1 (single i j 1)).symm
    · intro x
      obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
        (posSemidef_vecMulVec_self_star x).nonneg
      have h := hf.1 a
      rw [← ha, he, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h
      exact h
  · rintro ⟨r, ⟨hr, ht, he⟩, _⟩
    exact stateOfTrace hr ht he

private def proj (v : E) : M := vecMulVec v.ofLp (star v.ofLp)

private lemma dotUnit {v : E} (hv : ‖v‖ = 1) :
    star v.ofLp ⬝ᵥ v.ofLp = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hv]
  simp

private lemma projTrace {v : E} (hv : ‖v‖ = 1) : (proj v).trace = 1 := by
  rw [proj, trace_vecMulVec, dotProduct_comm, dotUnit hv]

private lemma projSq {v : E} (hv : ‖v‖ = 1) : proj v * proj v = proj v := by
  rw [proj, vecMulVec_mul_vecMulVec, dotUnit hv, one_smul]

private lemma projStar (v : E) : star (proj v) = proj v :=
  (posSemidef_vecMulVec_self_star v.ofLp).1.eq

private lemma projEval (v : E) (a : M) : trace (proj v * a) = ⟪v, T a v⟫_ℂ := by
  rw [trace_mul_comm, proj, mul_vecMulVec, trace_vecMulVec,
    EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM]

private lemma corner (v : E) (a : M) :
    proj v * a * proj v = trace (proj v * a) • proj v := by
  rw [proj, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    trace_vecMulVec, dotProduct_comm]

private lemma eigen {r : M} (hr : r.PosSemidef) (ht : r.trace = 1) :
    ∃ v : E, ‖v‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧
      (r - t • proj v).PosSemidef ∧ (r.rank = 1 → t = 1) ∧ 0 < r.rank := by
  have hs := hr.1.trace_eq_sum_eigenvalues
  rw [ht] at hs
  obtain ⟨i, hi⟩ : ∃ i, hr.1.eigenvalues i ≠ 0 := by
    by_contra! h
    simp [h] at hs
  let v := hr.1.eigenvectorBasis i
  let t := hr.1.eigenvalues i
  have hv : ‖v‖ = 1 := hr.1.eigenvectorBasis.orthonormal.1 i
  refine ⟨v, hv, t, lt_of_le_of_ne (hr.eigenvalues_nonneg i) (Ne.symm hi), ?_, ?_, ?_⟩
  · have h : r * proj v = t • proj v := by
      rw [proj, mul_vecMulVec, show r *ᵥ v.ofLp = t • v.ofLp from
        hr.1.mulVec_eigenvectorBasis i, smul_vecMulVec]
    have k := congrArg star h
    rw [star_mul, projStar, show star r = r from hr.1.eq, star_smul,
      star_trivial, projStar] at k
    have hp := hr.mul_mul_conjTranspose_same (1 - proj v)
    rw [← star_eq_conjTranspose, star_sub, star_one, projStar, sub_mul, one_mul, k,
      mul_sub, mul_one, sub_mul, h, smul_mul_assoc, projSq hv, sub_self, sub_zero] at hp
    exact hp
  · rw [hr.1.rank_eq_card_non_zero_eigs]
    intro hc
    have := Fintype.card_le_one_iff_subsingleton.mp hc.le
    rw [Finset.sum_eq_single i] at hs
    · exact Complex.ofReal_injective (hs.symm.trans Complex.ofReal_one.symm)
    · intro j _ hj
      by_cases hz : hr.1.eigenvalues j = 0
      · simp [hz]
      exact (hj (congrArg Subtype.val (Subsingleton.elim
        (⟨j, hz⟩ : {k // hr.1.eigenvalues k ≠ 0}) ⟨i, hi⟩))).elim
    · simp
  · rw [hr.1.rank_eq_card_non_zero_eigs]
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩

private lemma ofRank {r : M} (hr : r.PosSemidef) (ht : r.trace = 1)
    (hk : r.rank = 1) : ∃ v : E, ‖v‖ = 1 ∧ r = proj v := by
  obtain ⟨v,hv,t,_,hp,h,_⟩ := eigen hr ht
  rw [h hk, one_smul] at hp
  exact ⟨v,hv,sub_eq_zero.mp (hp.trace_eq_zero_iff.mp (by rw [trace_sub, ht, projTrace hv, sub_self]))⟩

private lemma rankOfPure {r : M} {f : M →L[ℂ] ℂ} (hr : r.PosSemidef)
    (ht : r.trace = 1) (he : ∀ a, f a = trace (r * a)) (hf : IsPureState _ f) :
    r.rank = 1 := by
  obtain ⟨v,hv,t,htp,hp,_,hk⟩ := eigen hr ht
  suffices h : r = proj v by
    exact Nat.le_antisymm (h ▸ (rank_vecMulVec_le v.ofLp (star v.ofLp)) : r.rank ≤ 1) hk
  have htr : trace (r - t • proj v) = ((1 - t : ℝ) : ℂ) := by
    rw [trace_sub, ht, trace_smul, projTrace hv, Complex.real_smul, mul_one,
      Complex.ofReal_sub, Complex.ofReal_one]
  by_cases hz : r - t • proj v = 0
  · rw [hz, trace_zero] at htr
    have h := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp htr.symm)
    rw [← h, one_smul] at hz
    exact sub_eq_zero.mp hz
  have hs : 0 < 1 - t := by
    have h := hp.trace_nonneg
    rw [htr] at h
    have h := (Complex.nonneg_iff.mp h).1
    exact lt_of_le_of_ne h fun e => hz (hp.trace_eq_zero_iff.mp (by rw [htr, ← e]; simp))
  let b := (1 - t)⁻¹ • (r - t • proj v)
  have hb : b.PosSemidef := by
    apply nonneg_iff_posSemidef.mp
    exact smul_nonneg (inv_nonneg.mpr hs.le) hp.nonneg
  have hbt : trace b = 1 := by
    rw [show b = _ from rfl, trace_smul, htr, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')]
  obtain ⟨g,hg,eg⟩ := realization n (proj v) (posSemidef_vecMulVec_self_star _) (projTrace hv)
  obtain ⟨k,hk',ek⟩ := realization n b hb hbt
  have hd : t • proj v + (1-t) • b = r := by
    unfold b
    rw [smul_inv_smul₀ hs.ne', add_sub_cancel]
  have eq : g = f := by
    apply hf.2 hg hk'
    refine ⟨t, 1-t, htp, hs, by ring, ?_⟩
    apply ContinuousLinearMap.ext
    intro a
    simp only [_root_.add_apply, _root_.smul_apply, eg, ek, he]
    conv_rhs => rw [← hd, add_mul, smul_mul_assoc, smul_mul_assoc, trace_add,
      trace_smul, trace_smul]
  exact ext_iff_trace_mul_right.mpr fun a => (he a).symm.trans (eq ▸ eg a)

private lemma vanish {g : M →L[ℂ] ℂ} (hg : IsState _ g) {q : M}
    (hq : g (star q * q) = 0) (a : M) : g (star q * a) = 0 ∧ g (a * q) = 0 := by
  have h := (PositiveExtension.schwarz _ g hg.1).2 q a
  have k := (PositiveExtension.schwarz _ g hg.1).2 (star a) q
  rw [hq, Complex.zero_re, zero_mul] at h
  rw [hq, Complex.zero_re, mul_zero, star_star] at k
  exact ⟨norm_eq_zero.mp (by nlinarith), norm_eq_zero.mp (by nlinarith)⟩

private lemma complement {v : E} (hv : ‖v‖ = 1) :
    star (1 - proj v) * (1 - proj v) = 1 - proj v := by
  rw [star_sub, star_one, projStar, sub_mul, one_mul, mul_sub, mul_one,
    projSq hv, sub_self, sub_zero]

private lemma pureProj {v : E} (hv : ‖v‖ = 1) {f : M →L[ℂ] ℂ}
    (he : ∀ a, f a = trace (proj v * a)) : IsPureState _ f := by
  refine ⟨stateOfTrace (posSemidef_vecMulVec_self_star _) (projTrace hv) he, ?_⟩
  intro g hg k hk hseg
  obtain ⟨s,t,hs,ht,_,eq⟩ := hseg
  let q := 1 - proj v
  have hz : f (star q * q) = 0 := by
    unfold q
    rw [complement hv, he, mul_sub, mul_one, projSq hv, sub_self, trace_zero]
  have hz' : g (star q * q) = 0 := by
    rw [← eq, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply] at hz
    have ha := Complex.nonneg_iff.mp (hg.1 q)
    have hb := Complex.nonneg_iff.mp (hk.1 q)
    have h := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h
    apply Complex.ext
    · rw [Complex.zero_re]
      nlinarith [mul_nonneg ht.le hb.1]
    · exact ha.2.symm
  have gp : g (proj v) = 1 := by
    unfold q at hz'
    rw [complement hv, map_sub, valueOne hg] at hz'
    exact (sub_eq_zero.mp hz').symm
  apply ContinuousLinearMap.ext
  intro a
  have l := (vanish hg hz' a).1
  have m := (vanish hg hz' (proj v * a)).2
  unfold q at l m
  rw [star_sub, star_one, projStar, sub_mul, one_mul, map_sub] at l
  rw [mul_sub, mul_one, corner, map_sub, map_smul, gp, smul_eq_mul, mul_one] at m
  rw [sub_eq_zero.mp l, sub_eq_zero.mp m, he]

theorem purity : Spec.purity := by
  intro n r f hr ht he
  refine ⟨rankOfPure hr ht he, fun hk => ?_⟩
  obtain ⟨v,hv,rfl⟩ := ofRank hr ht hk
  exact pureProj hv he

private lemma cyclicVector {v : E} (hv : ‖v‖ = 1) :
    Function.Surjective (fun a : M => T a v) := by
  intro y
  refine ⟨vecMulVec y.ofLp (star v.ofLp), ?_⟩
  apply PiLp.ext
  intro i
  change ((vecMulVec y.ofLp (star v.ofLp)) *ᵥ v.ofLp) i = y.ofLp i
  rw [vecMulVec_mulVec, dotUnit hv, MulOpposite.op_one, one_smul]

theorem model : Spec.model := by
  intro n hn r f hr ht he hk
  obtain ⟨v,hv,rfl⟩ := ofRank hr ht hk
  constructor
  · intro hf
    have hz : f (star (1 - proj v) * (1 - proj v)) = 0 := by
      rw [complement hv, he, mul_sub, mul_one, projSq hv, sub_self, trace_zero]
    have h := sub_eq_zero.mp (hf.2 _ hz)
    rw [← h, rank_one, Fintype.card_fin] at hk
    exact hn.ne hk.symm
  have hvec (a : Mat n) : f a = ⟪v, toEuclideanCLM (n := Fin n) (𝕜 := ℂ) a v⟫_ℂ :=
    (he a).trans (projEval v a)
  have hs := cyclicVector hv
  refine ⟨v,hv,hvec,hs,?_⟩
  intro H _ _ _ π ξ hc hπ
  let e := toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  let ρ : Representation (Mat n) (Vec n) := e.toStarAlgHom.toNonUnitalStarAlgHom
  have hu := Gns.uniqueness _ f H (Vec n) π ρ ξ v hc hs.denseRange hπ hvec
  refine ⟨?_,hu⟩
  obtain ⟨U,⟨_,hint⟩,_⟩ := hu
  intro a b hab
  apply e.injective
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := U.surjective y
  change ρ a (U x) = ρ b (U x)
  rw [← hint, ← hint, hab]

end IndexGeometry.AN10.MatrixStates
