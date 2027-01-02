import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Pure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Irreducible
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PureNorming
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Domination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Gns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.PositiveExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Homomorphisms

namespace IndexGeometry.AN10.C03.Pure
open Star.Spec States.Spec Filter Topology
open scoped ComplexOrder InnerProductSpace NNReal
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] {φ ψ : A →L[ℂ] ℂ}

private lemma commonLimit (A : Type u) [NonUnitalCStarAlgebra A] :
    ∃ l : Filter A, l.NeBot ∧ ∀ f : A →L[ℂ] ℂ, IsPositiveFunctional A f →
      Tendsto f l (𝓝 (‖f‖ : ℂ)) := by
  let I : ClosedTwoSidedIdeal A :=
    ⟨⊤, isClosed_univ, ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩
  obtain ⟨ι, po, ne, di, e, he⟩ := (C02.ideals_and_approximate_identities A I).2
  refine ⟨map e atTop, inferInstance, fun f hf => ?_⟩
  exact tendsto_map'_iff.mpr (PositiveExtension.limits A f hf ι e he).2

private lemma scalePositive (h : IsPositiveFunctional A φ) {r : ℝ} (hr : 0 ≤ r) :
    IsPositiveFunctional A (r • φ) := by
  intro a
  rw [smul_apply, Complex.real_smul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hr, rfl⟩) (h a)

private lemma normalize (h : IsPositiveFunctional A φ) (hn : 0 < ‖φ‖) :
    IsState A (‖φ‖⁻¹ • φ) ∧ ‖φ‖ • (‖φ‖⁻¹ • φ) = φ := by
  refine ⟨⟨scalePositive h (inv_nonneg.mpr hn.le), ?_⟩, smul_inv_smul₀ hn.ne' φ⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']

private lemma dominated (h : IsPureState A φ) (hp : IsPositiveFunctional A ψ)
    (hq : IsPositiveFunctional A (φ - ψ)) :
    ‖ψ‖ ≤ 1 ∧ ψ = ‖ψ‖ • φ := by
  obtain ⟨l, hl, ht⟩ := commonLimit A
  have he : ‖ψ‖ + ‖φ - ψ‖ = 1 := by
    have ht' := (ht ψ hp).add (ht _ hq)
    simp only [sub_apply, add_sub_cancel] at ht'
    have e := tendsto_nhds_unique ht' (ht φ h.1.1)
    rw [← Complex.ofReal_add, h.1.2] at e
    exact Complex.ofReal_injective e
  refine ⟨by linarith [norm_nonneg (φ - ψ)], ?_⟩
  by_cases hz : ψ = 0
  · rw [hz, norm_zero]
    ext a
    rw [smul_apply, Complex.real_smul, Complex.ofReal_zero, zero_mul]
    rfl
  by_cases hk : φ - ψ = 0
  · rw [← sub_eq_zero.mp hk, h.1.2, one_smul]
  obtain ⟨hx, ex⟩ := normalize hp (norm_pos_iff.mpr hz)
  obtain ⟨hy, ey⟩ := normalize hq (norm_pos_iff.mpr hk)
  have eq := h.2 hx hy ⟨_, _, norm_pos_iff.mpr hz, norm_pos_iff.mpr hk, he,
    by rw [ex, ey, add_sub_cancel]⟩
  rw [eq] at ex
  exact ex.symm

private lemma scalarState (hx : IsState A ψ) (hf : IsState A φ) {s : ℝ} (hs : 0 < s)
    {z : ℂ} (h : ∀ a, (s : ℂ) * ψ a = z * φ a) : ψ = φ := by
  obtain ⟨l, hl, ht⟩ := commonLimit A
  have e := (ht ψ hx.1).const_mul (s : ℂ)
  simp only [h, hx.2, Complex.ofReal_one, mul_one] at e
  have hz := tendsto_nhds_unique e ((ht φ hf.1).const_mul z)
  rw [hf.2, Complex.ofReal_one, mul_one] at hz
  ext a
  apply mul_left_cancel₀ (show (s : ℂ) ≠ 0 by exact_mod_cast hs.ne')
  rw [h, hz]

theorem criterion : Spec.criterion.{u,v} := by
  intro A _ H _ _ _ π ξ φ hf hd hv
  obtain ⟨E, hE⟩ := Domination.correspondence A H π ξ φ hd hv
  constructor
  · intro hp
    apply (Irreducible.orderInterval A H π).mpr
    intro T hc ht hl
    have pos (S : H →L[ℂ] H) (h : Positive _ S) : 0 ≤ S :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ((C02.Positivity.starSquare _ _).mp h)
    let D : {S : H →L[ℂ] H // 0 ≤ S ∧ S ≤ 1 ∧ S ∈ commutant H (Set.range π)} :=
      ⟨T, pos T ht, sub_nonneg.mp (pos (1 - T) hl), hc⟩
    obtain ⟨hr, he⟩ := dominated hp (E D).property.1 (E D).property.2
    let r := ‖(E D).val‖
    have ho : (0 : H →L[ℂ] H) ≤ 1 := zero_le_one
    let F : {S : H →L[ℂ] H // 0 ≤ S ∧ S ≤ 1 ∧ S ∈ commutant H (Set.range π)} :=
      ⟨r • 1, smul_nonneg (norm_nonneg _) ho,
        by simpa using smul_le_smul_of_nonneg_right hr ho,
        by intro X _; rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]⟩
    have eq : D = F := by
      apply E.injective
      apply Subtype.ext
      ext a
      rw [he, smul_apply, hv, (hE F a).1]
      change r • ⟪ξ, π a ξ⟫_ℂ = ⟪ξ, (r • (1 : H →L[ℂ] H)) (π a ξ)⟫_ℂ
      rw [← Complex.coe_smul r (1 : H →L[ℂ] H), smul_apply, inner_smul_right,
        Complex.real_smul]
      rfl
    exact ⟨r, by rw [Complex.coe_smul]; exact congrArg Subtype.val eq⟩
  · intro hi
    refine ⟨hf, ?_⟩
    rintro x hx y hy ⟨s, t, hs, ht, _, he⟩
    have hq : IsPositiveFunctional A (φ - s • x) := by
      rw [← he, add_sub_cancel_left]
      exact scalePositive hy.1 ht.le
    obtain ⟨D, hd'⟩ := E.surjective ⟨s • x, scalePositive hx.1 hs.le, hq⟩
    obtain ⟨z, hz⟩ := (Irreducible.scalarCommutant A H π).mp hi D.val D.property.2.2
    apply scalarState hx hf hs (z := z)
    intro a
    have h := (hE D a).1
    rw [hd', hz, smul_apply, smul_apply, inner_smul_right] at h
    rw [hv, ← Complex.real_smul]
    exact h

theorem norming : Spec.norming.{u} := PureNorming.exists_pure_norming_state

theorem supremum : Spec.supremum.{u,v} := by
  intro A _ a
  refine ⟨fun H _ _ _ π _ => NonUnitalStarAlgHom.norm_apply_le π a, ?_, ?_⟩
  · rintro _ ⟨H, _, _, _, π, _, rfl⟩
    exact NonUnitalStarAlgHom.norm_apply_le π a
  intro b hb
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨φ, hp, hn⟩ := norming A a ha
  have hf : IsState A φ := hp.1
  obtain ⟨H, g, i, c, π, ξ, _, hd, hv, hξ, hm, _⟩ := Gns.existence A φ hf.1
  have hi := (criterion A H π ξ φ hf hd hv).mp hp
  have he : ‖π a ξ‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hm, hn, ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have h1 : ‖ξ‖ = 1 := by
    rw [hf.2] at hξ
    nlinarith [norm_nonneg ξ]
  have h2 : ‖a‖ = ‖π a ξ‖ := by
    nlinarith [norm_nonneg a, norm_nonneg (π a ξ)]
  apply le_trans _ (hb (show ‖π a‖₊ ∈ _ from ⟨H, g, i, c, π, hi, rfl⟩))
  change ‖a‖ ≤ ‖π a‖
  rw [h2]
  simpa only [h1, mul_one] using (π a).le_opNorm ξ

end IndexGeometry.AN10.C03.Pure
