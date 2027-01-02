import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.LocalCoefficient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.PositiveExtension
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
namespace IndexGeometry.AN10.LocalCoefficient
open IndexGeometry.AN10.Star IndexGeometry.AN10.C05 Filter Topology
open scoped ComplexOrder InnerProductSpace
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)}

set_option maxHeartbeats 1200000

/-- Descend along the orbit map, extend from its range and apply Riesz representation. -/
private lemma factor {E : Type u} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] H) (f : E →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ x, ‖f x‖ ^ 2 ≤ C * ‖T x‖ ^ 2) :
    ∃ η : H, ∀ x, f x = ⟪η, T x⟫_ℂ := by
  have bound (x : E) : ‖f x‖ ≤ Real.sqrt C * ‖T x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (h x).trans (mul_le_mul_of_nonneg_right (show C ≤ Real.sqrt C ^ 2 by rw [Real.sq_sqrt']; exact le_max_left _ _) (sq_nonneg _))
  have hk : LinearMap.ker T.rangeRestrict ≤ LinearMap.ker f := by
    intro x hx
    have he : T x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp (by simpa [he] using bound x))
  let g := LinearMap.liftOfSurjective T.surjective_rangeRestrict ⟨f, hk⟩
  have hg (x) : g (T.rangeRestrict x) = f x := LinearMap.equivOfSurjective_apply _ hk
  have hb : ∀ y, ‖g y‖ ≤ Real.sqrt C * ‖y‖ := by
    intro y
    obtain ⟨x, rfl⟩ := T.surjective_rangeRestrict y
    rw [hg]
    exact bound x
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq T.range (g.mkContinuous _ hb)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm G, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hg x).symm.trans (hG (T.rangeRestrict x)).symm

private lemma closed (hM : isVonNeumann H M) : IsClosed (M : Set (Operator H)) := by
  rw [(isVonNeumann_iff_bicommutant H M).mp hM]
  exact Set.isClosed_centralizer _

private lemma largeVector (p : Operator H) (hp : IsStarProjection p) (hne : p ≠ 0)
    (c : ℝ) : ∃ ξ : H, c < (⟪ξ, p ξ⟫_ℂ).re := by
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨r, hr⟩ := exists_gt (Real.sqrt c / ‖p x‖)
  have hr' := (div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hr
  have hr0 : 0 < r := pos_of_mul_pos_left ((Real.sqrt_nonneg _).trans_lt hr') (norm_nonneg _)
  refine ⟨r • p x, ?_⟩
  have hpp : p (p x) = p x := DFunLike.congr_fun hp.isIdempotentElem.eq x
  change c < RCLike.re (⟪r • p x, p (r • p x)⟫_ℂ)
  rw [← Complex.coe_smul, map_smul, hpp, inner_self_eq_norm_sq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  exact (show c ≤ Real.sqrt c ^ 2 by rw [Real.sq_sqrt']; exact le_max_left _ _).trans_lt (pow_lt_pow_left₀ hr' (Real.sqrt_nonneg _) (by decide))


/-- A chain has a strong limit. Only the vector functional needs to pass to the limit. -/
private lemma maximal (hM : isVonNeumann H M) (p : M) (hp : 0 ≤ p)
    (ξ : H) (φ : M →L[ℂ] ℂ) (hφ : Monotone fun x => (φ x).re) :
    ∃ b : M, Maximal (fun b => 0 ≤ b ∧ b ≤ p ∧
      (⟪ξ, b.val ξ⟫_ℂ).re ≤ (φ b).re) b := by
  let S : Set M := {b | 0 ≤ b ∧ b ≤ p ∧ (⟪ξ, b.val ξ⟫_ℂ).re ≤ (φ b).re}
  have hz : (0 : M) ∈ S := by
    refine ⟨le_rfl, hp, ?_⟩
    change (⟪ξ, (0 : Operator H) ξ⟫_ℂ).re ≤ _
    simp
  suffices ∃ b, (0 : M) ≤ b ∧ Maximal (· ∈ S) b from
    this.imp fun _ h => h.2
  apply zorn_le_nonempty₀ S _ 0 hz
  intro c hcs hc y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  let : IsDirectedOrder c := ⟨hc.directedOn.directed_val⟩
  let A : c → Operator H := fun i => i.val.val
  have hn (i : c) : 0 ≤ A i := (hcs i.property).1
  have hb (i : c) : A i ≤ p.val := (hcs i.property).2.1
  obtain ⟨L, hl, h0, lub, ht⟩ := MonotoneNets.vonNeumannSupremum H M hM c A
    (fun i => i.val.property) hn (fun _ _ h => h)
    ⟨‖p.val‖, fun i => CStarAlgebra.norm_le_norm_of_le_of_nonneg (hb i) (hn i)⟩
  have hu (i : c) : i.val ≤ (⟨L,hl⟩ : M) := lub.1 (Set.mem_range_self i)
  refine ⟨⟨L,hl⟩, ⟨h0, lub.2 (Set.forall_mem_range.mpr hb), ?_⟩, fun z hz => hu ⟨z,hz⟩⟩
  change Tendsto A atTop (@nhds _ (C05.Spec.sot H) L) at ht
  unfold C05.Spec.sot at ht
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at ht
  have ht' : Tendsto (fun i => A i ξ) atTop (𝓝 (L ξ)) := ht ξ
  exact le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_const_nhds.inner ht')) (Eventually.of_forall fun i =>
      (hcs i.property).2.2.trans (hφ (hu i)))

/-- The closed range projection of the positive part lies in the double commutant. -/
private lemma support (hM : isVonNeumann H M) (t : Operator H)
    (ht : IsSelfAdjoint t) (hcomm : ∀ T ∈ Set.centralizer (M : Set (Operator H)), Commute t T)
    (hne : t⁺ ≠ 0) :
    ∃ q : Operator H, q ∈ M ∧ IsStarProjection q ∧ q ≠ 0 ∧ t * q = t⁺ := by
  let K := t⁺.toLinearMap.range.topologicalClosure
  let q := K.starProjection
  have hq : IsStarProjection q := isStarProjection_starProjection
  have hfix : q * t⁺ = t⁺ := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))
  have hinv (T : Operator H) (h : Commute t T) : ∀ x ∈ K, T x ∈ K := by
    have h' : Commute t⁺ T := h.cfcₙ_real (·⁺ : ℝ → ℝ)
    have hi : K ≤ K.comap T.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · rintro _ ⟨x, rfl⟩
        apply Submodule.le_topologicalClosure
        exact ⟨T x, DFunLike.congr_fun h'.eq x⟩
      · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
    exact fun _ hx => hi hx
  have hm : q ∈ M := by
    change q ∈ (M : Set (Operator H))
    rw [(isVonNeumann_iff_bicommutant H M).mp hM, Set.mem_centralizer_iff]
    intro T hT
    have hs' : star T ∈ Set.centralizer (M : Set (Operator H)) := by
      apply Set.mem_centralizer_iff.mpr
      intro g hg
      simpa using congrArg star (Set.mem_centralizer_iff.mp hT (star g) (star_mem hg)).symm
    exact (ExpandedFA.OperatorTopology.DoubleCommutantProof.starProjection_commutes_of_invariant
      K T (hinv T (hcomm T hT)) (hinv _ (hcomm _ hs'))).symm
  refine ⟨q, hm, hq, fun he => hne (by rw [← hfix, he, zero_mul]), ?_⟩
  have hk : K ≤ t⁻.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (CFC.negPart_mul_posPart t) x)
    · exact t⁻.isClosed_ker
  have hzero : t⁻ * q = 0 := by
    ext x
    exact LinearMap.mem_ker.mp (hk (K.starProjection_apply_mem x))
  have hr : t⁺ * q = t⁺ := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq,
      (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg t)).star_eq] using congrArg star hfix
  nth_rw 1 [← CFC.posPart_sub_negPart t ht]
  rw [sub_mul, hr, hzero, sub_zero]

/-- Cut at half the norm. The complementary compression of the operator is positive. -/
private lemma cut (hM : isVonNeumann H M) (a : Operator H) (ha : a ∈ M)
    (hp : 0 ≤ a) (hne : a ≠ 0) :
    ∃ q : Operator H, q ∈ M ∧ IsStarProjection q ∧ q ≠ 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ ε • q ≤ a := by
  let ε := ‖a‖ / 2
  have he : 0 < ε := half_pos (norm_pos_iff.mpr hne)
  let t := a - ε • (1 : Operator H)
  have hs := IsSelfAdjoint.of_nonneg hp
  have ht : IsSelfAdjoint t := hs.sub (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (by exact star_one _))
  have hn : t⁺ ≠ 0 := by
    intro h
    have hle : a ≤ ε • (1 : Operator H) := sub_nonpos.mp ((CFC.posPart_eq_zero_iff t ht).mp h)
    have hb := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hp
    rw [norm_smul, Real.norm_of_nonneg he.le] at hb
    exact (half_lt_self (norm_pos_iff.mpr hne)).not_ge (hb.trans
      (mul_le_of_le_one_right he.le (by let : Nontrivial (Operator H) := ⟨a, 0, hne⟩; exact (norm_one (α := Operator H)).le)))
  have hc : ∀ T ∈ Set.centralizer (M : Set (Operator H)), Commute t T := by
    intro T hT
    change (a - ε • 1) * T = T * (a - ε • 1)
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      Set.mem_centralizer_iff.mp hT a ha]
  obtain ⟨q, hm, hq, hne', h⟩ := support hM t ht hc hn
  refine ⟨q, hm, hq, hne', ε, he, ?_⟩
  change (a - ε • 1) * q = t⁺ at h
  rw [sub_mul, smul_mul_assoc, one_mul] at h
  have h' : q * a - ε • q = t⁺ := by
    simpa only [star_sub, star_mul, star_smul, star_trivial, hs.star_eq, hq.isSelfAdjoint.star_eq,
      (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg t)).star_eq] using congrArg star h
  have comm : q * a = a * q := sub_left_injective (h'.trans h.symm)
  have hb := star_left_conjugate_nonneg hp (1 - q)
  rw [star_sub, star_one, hq.isSelfAdjoint.star_eq, sub_mul, one_mul, mul_sub, mul_one,
    sub_mul, comm, mul_assoc, hq.isIdempotentElem.eq, sub_self, sub_zero] at hb
  exact (sub_nonneg.mp ((CFC.posPart_nonneg t).trans h.ge)).trans (sub_nonneg.mp hb)


/-- A strict excess on a small positive increment would contradict maximality. -/
private lemma domination (ξ : H) (φ : M →L[ℂ] ℂ) (p b : M)
    (hb : Maximal (fun b : M => 0 ≤ b ∧ b ≤ p ∧
      (⟪ξ, b.val ξ⟫_ℂ).re ≤ (φ b).re) b)
    (c : M) (hc : 0 ≤ c.val) (r : ℝ) (hr : 0 < r) (hl : r • c.val ≤ p.val - b.val) :
    (φ c).re ≤ (⟪ξ, c.val ξ⟫_ℂ).re := by
  let d := (r : ℂ) • c
  have hd : d.val = r • c.val := Complex.coe_smul r c.val
  have h0 : 0 ≤ d := show 0 ≤ d.val from hd.symm ▸ smul_nonneg hr.le hc
  have hle : b + d ≤ p := by
    rw [add_comm, ← le_sub_iff_add_le]
    exact show d.val ≤ p.val - b.val by rw [hd]; exact hl
  by_contra! h
  have hlt : (⟪ξ, d.val ξ⟫_ℂ).re < (φ d).re := by
    rw [hd, ← Complex.coe_smul, smul_apply, inner_smul_right]
    simp only [d, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_lt_mul_of_pos_left h hr
  have hge : b + d ≤ b := by
    apply hb.2 _ (le_add_of_nonneg_right h0)
    refine ⟨hb.1.1.trans (le_add_of_nonneg_right h0), hle, ?_⟩
    change (⟪ξ, b.val ξ + d.val ξ⟫_ℂ).re ≤ _
    rw [inner_add_right, map_add, Complex.add_re, Complex.add_re]
    exact add_le_add hb.1.2.2 hlt.le
  have hz : d = 0 := le_antisymm (by simpa using hge) h0
  rw [hz, map_zero] at hlt
  change (⟪ξ, (0 : Operator H) ξ⟫_ℂ).re < (0 : ℂ).re at hlt
  simp at hlt

/-- Rescale a corner square into the order interval below the cut. -/
private lemma scaleCorner (q x : Operator H) (hq : IsStarProjection q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r • (star (x * q) * (x * q)) ≤ ε • q := by
  let C := ‖star x * x‖
  have hc : 0 ≤ C := norm_nonneg _
  have hc' : 0 < C + 1 := by positivity
  have h := CStarAlgebra.star_left_conjugate_le_norm_smul q (star x * x)
  rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] at h
  refine ⟨ε / (C + 1), div_pos he hc', ?_⟩
  rw [star_mul, hq.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc q (star x) x]
  refine (smul_le_smul_of_nonneg_left h (div_pos he hc').le).trans ?_
  rw [smul_smul]
  apply smul_le_smul_of_nonneg_right _ hq.nonneg
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : C ≤ C + 1)
    (div_pos he hc').le).trans_eq (div_mul_cancel₀ _ hc'.ne')

theorem localCoefficient : Spec.localCoefficient.{u} := by
  intro H _ _ _ M hM φ hφ p hp hne
  let hclosed : IsClosed (M : Set (Operator H)) := closed hM
  let : CStarAlgebra M := {}
  have hp' : IsStarProjection p.val := hp.map M.subtype
  obtain ⟨ξ, hξ⟩ := largeVector p.val hp' (fun h => hne (Subtype.ext h)) (φ p).re
  have hmono : Monotone fun x => (φ x).re := by
    intro x y h
    obtain ⟨z, hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
    have hh := hφ z
    rw [← hz, map_sub] at hh
    exact sub_nonneg.mp (Complex.nonneg_iff.mp hh).1
  obtain ⟨b, hb⟩ := maximal hM p hp.nonneg ξ φ hmono
  have hd : p.val - b.val ≠ 0 := by
    intro h
    have he : p = b := Subtype.ext (sub_eq_zero.mp h)
    rw [he] at hξ
    exact hξ.not_ge hb.1.2.2
  obtain ⟨Q, hQ, hproj, hn, ε, he, hle⟩ := cut hM (p.val - b.val)
    (M.sub_mem p.property b.property) (sub_nonneg.mpr hb.1.2.1) hd
  let q : M := ⟨Q,hQ⟩
  have hq : IsStarProjection q :=
    ⟨show q * q = q from Subtype.ext hproj.isIdempotentElem.eq,
      show star q = q from Subtype.ext hproj.isSelfAdjoint.star_eq⟩
  have hqp : Q ≤ p.val := by
    have hl : ε • Q ≤ p.val := hle.trans (sub_le_self _ hb.1.1)
    have hh := (hp'.mul_right_and_mul_left_of_nonneg_of_le
      (smul_nonneg he.le hproj.nonneg) hl).2
    rw [mul_smul_comm] at hh
    exact (hproj.le_iff_mul_eq_right hp').mpr (smul_right_injective _ he.ne' hh)
  refine ⟨q, hq, fun h => hn (congrArg Subtype.val h), hqp, Q ξ, ?_⟩
  let T : M →ₗ[ℂ] H :=
    { toFun := fun x => x.val (Q ξ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f := φ.toLinearMap.comp (LinearMap.mulRight ℂ q)
  apply factor T f (φ 1).re
  intro x
  have hs := (C03.PositiveExtension.schwarz M φ hφ).2 1 (x * q)
  rw [star_one, one_mul, one_mul] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (hmono (show 0 ≤ (1 : M) from zero_le_one)
    |>.trans' (by simp)))
  obtain ⟨r, hr, hscale⟩ := scaleCorner Q x.val hproj he
  refine (domination ξ φ p b hb (star (x * q) * (x * q))
    (star_mul_self_nonneg (x.val * Q)) r hr (hscale.trans hle)).trans_eq ?_
  change RCLike.re ⟪ξ, (x.val * Q).adjoint ((x.val * Q) ξ)⟫_ℂ = ‖(x.val * Q) ξ‖ ^ 2
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

end IndexGeometry.AN10.LocalCoefficient
