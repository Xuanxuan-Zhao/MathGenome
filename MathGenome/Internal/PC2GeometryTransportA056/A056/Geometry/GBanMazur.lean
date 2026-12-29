import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBanMazur
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GGaugeBody
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_METRIC

noncomputable section
open scoped Pointwise
open JointAnalysis.AN08
namespace A056.Geometry
open GBanMazurSpec
variable {n : ℕ}

abbrev GBanMazur.linearBodyDistance {n : ℕ} (K L : Set (E n)) :=
  A056.Geometry.linearBodyDistance K L

theorem GBanMazurSpec.symmetricFull.zero_mem {K : ConvexBody (E n)} (h : symmetricFull K) :
    0 ∈ interior (K : Set (E n)) := by
  obtain ⟨x, hx⟩ := h.1
  have hn : -x ∈ interior (K : Set (E n)) := by
    have sub : (fun z : E n => -z) ⁻¹' interior (K : Set (E n)) ⊆ (K : Set (E n)) := by
      intro z hz
      rw [h.2]
      exact Set.mem_neg.mpr (interior_subset hz)
    apply interior_maximal sub (isOpen_interior.preimage continuous_neg)
    simpa using hx
  simpa [midpoint_eq_smul_add] using K.convex.interior.midpoint_mem hx hn

private theorem model (K : ConvexBody (E n)) (h : symmetricFull K) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (e : X ≃ₗ[ℝ] E n), ∀ x, ‖x‖ = gauge K (e x) := by
  obtain ⟨X, g, m, e, he, _⟩ := (gauge_norm_iff K h.zero_mem).mpr h.2
  exact ⟨X, g, m, e, he⟩

variable [NeZero n] {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem optimal (K L : ConvexBody (E n)) (hK : symmetricFull K) (hL : symmetricFull L)
    (e : X ≃ₗ[ℝ] E n) (f : Y ≃ₗ[ℝ] E n)
    (he : ∀ x, ‖x‖ = gauge K (e x)) (hf : ∀ y, ‖y‖ = gauge L (f y)) :
    IsLeast {a : ℝ | 1 ≤ a ∧ ∃ T : E n ≃ₗ[ℝ] E n,
      (K : Set (E n)) ⊆ T '' L ∧ T '' (L : Set (E n)) ⊆ a • (K : Set (E n))}
      (BM.distance ℝ X Y) ∧
    ∃ S : X ≃L[ℝ] Y, ‖S.toContinuousLinearMap‖ = 1 ∧
      ‖S.symm.toContinuousLinearMap‖ = BM.distance ℝ X Y := by
  let : FiniteDimensional ℝ X := e.symm.finiteDimensional
  let : FiniteDimensional ℝ Y := f.symm.finiteDimensional
  let : Nontrivial X := e.symm.injective.nontrivial
  let : Nontrivial Y := f.symm.injective.nontrivial
  have h : 1 ≤ BM.distance ℝ X Y ∧ ∃ S : X ≃L[ℝ] Y, ‖S.toContinuousLinearMap‖ = 1 ∧
      ‖S.symm.toContinuousLinearMap‖ = BM.distance ℝ X Y :=
    BM.attained (e.trans f.symm).finrank_eq
  have memK (x : X) : e x ∈ K ↔ ‖x‖ ≤ 1 := by rw [he, gauge_mem_body K hK.zero_mem]
  have memL (y : Y) : f y ∈ L ↔ ‖y‖ ≤ 1 := by rw [hf, gauge_mem_body L hL.zero_mem]
  have dil (a : ℝ) (ha : 0 < a) (x : X) :
      e x ∈ a • (K : Set (E n)) ↔ ‖x‖ ≤ a := by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', ← map_smul]
    change e (a⁻¹ • x) ∈ K ↔ _
    rw [memK, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, mul_one]
  refine ⟨⟨?_, ?_⟩, h.2⟩
  · obtain ⟨S, hs, hi⟩ := h.2
    let T := (f.symm.trans S.symm.toLinearEquiv).trans e
    refine ⟨h.1, T, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, rfl⟩ := e.surjective z
      refine ⟨f (S x), (memL _).mpr ?_, by simp [T]⟩
      exact (S.toContinuousLinearMap.unit_le_opNorm x ((memK x).mp hz)).trans hs.le
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := f.surjective z
      rw [show T (f y) = e (S.symm y) by simp [T], dil _ (zero_lt_one.trans_le h.1)]
      exact (S.symm.toContinuousLinearMap.unit_le_opNorm y ((memL y).mp hz)).trans hi.le
  · rintro a ⟨ha, T, h₁, h₂⟩
    let S := ((e.trans T.symm).trans f.symm).toContinuousLinearEquiv
    have hs : ‖S.toContinuousLinearMap‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
      intro x hx
      apply (memL (S x)).mp
      obtain ⟨z, hz, heq⟩ := h₁ ((memK x).mpr hx.le)
      rw [show f (S x) = z by simp [S, ← heq]]
      exact hz
    have hi : ‖S.symm.toContinuousLinearMap‖ ≤ a := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (zero_le_one.trans ha)
      intro y hy
      apply (dil a (zero_lt_one.trans_le ha) (S.symm y)).mp
      rw [show e (S.symm y) = T (f y) by simp [S]]
      exact h₂ ⟨f y, (memL y).mpr hy.le, rfl⟩
    exact (BM.distance_le S).trans ((mul_le_mul hs hi (norm_nonneg _) zero_le_one).trans
      (one_mul _).le)

theorem linearBodyDistance_eq : GBanMazurSpec.distance_eq := by
  intro n _ K L hK hL X Y _ _ _ _ e f he hf
  obtain ⟨least, att⟩ := optimal K L hK hL e f he hf
  unfold linearBodyDistance
  rw [least.csInf_eq]
  exact ⟨rfl, att⟩

theorem linearBodyDistance_attained : GBanMazurSpec.distance_attained := by
  intro n _ K L hK hL
  obtain ⟨X, g, m, e, he⟩ := model K hK
  obtain ⟨Y, g', m', f, hf⟩ := model L hL
  have least := (optimal K L hK hL e f he hf).1
  unfold linearBodyDistance
  rw [least.csInf_eq]
  exact least.1

theorem linearBodyDistance_comm : GBanMazurSpec.distance_comm := by
  intro n _ K L hK hL
  obtain ⟨X, g, m, e, he⟩ := model K hK
  obtain ⟨Y, g', m', f, hf⟩ := model L hL
  let : FiniteDimensional ℝ X := e.symm.finiteDimensional
  let : FiniteDimensional ℝ Y := f.symm.finiteDimensional
  let : Nontrivial X := e.symm.injective.nontrivial
  let : Nontrivial Y := f.symm.injective.nontrivial
  rw [(linearBodyDistance_eq K L hK hL e f he hf).1,
    (linearBodyDistance_eq L K hL hK f e hf he).1]
  exact BM.distance_comm (e.trans f.symm).finrank_eq

theorem linearBodyDistance_triangle : GBanMazurSpec.distance_triangle := by
  intro n _ K L M hK hL hM
  obtain ⟨X, gx, mx, e, he⟩ := model K hK
  obtain ⟨Y, gy, my, f, hf⟩ := model L hL
  obtain ⟨Z, gz, mz, g, hg⟩ := model M hM
  let : FiniteDimensional ℝ X := e.symm.finiteDimensional
  let : FiniteDimensional ℝ Y := f.symm.finiteDimensional
  let : FiniteDimensional ℝ Z := g.symm.finiteDimensional
  let : Nontrivial X := e.symm.injective.nontrivial
  let : Nontrivial Y := f.symm.injective.nontrivial
  let : Nontrivial Z := g.symm.injective.nontrivial
  rw [(linearBodyDistance_eq K M hK hM e g he hg).1,
    (linearBodyDistance_eq K L hK hL e f he hf).1,
    (linearBodyDistance_eq L M hL hM f g hf hg).1]
  exact BM.distance_triangle (e.trans f.symm).finrank_eq (f.trans g.symm).finrank_eq

omit [NeZero n] in
private theorem transport (K L : Set (E n)) (A B : E n ≃ₗ[ℝ] E n) (a : ℝ)
    (h : ∃ T : E n ≃ₗ[ℝ] E n, K ⊆ T '' L ∧ T '' L ⊆ a • K) :
    ∃ U : E n ≃ₗ[ℝ] E n, A '' K ⊆ U '' (B '' L) ∧ U '' (B '' L) ⊆ a • (A '' K) := by
  obtain ⟨T, h₁, h₂⟩ := h
  let U := (B.symm.trans T).trans A
  have hu (x) : U (B x) = A (T x) := by simp [U]
  refine ⟨U, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h₁ hx
    exact ⟨B y, ⟨y, hy, rfl⟩, hu y⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, he⟩ := h₂ ⟨y, hy, rfl⟩
    exact ⟨A x, ⟨x, hx, rfl⟩, by rw [hu, ← he]; exact (map_smul A a x).symm⟩

theorem linearBodyDistance_coordinates : GBanMazurSpec.distance_coordinates := by
  intro n K L A B
  unfold linearBodyDistance
  apply congrArg sInf
  ext a
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  refine ⟨fun h => ?_, transport K L A B a⟩
  simpa [Set.image_image] using transport _ _ A.symm B.symm a h

end A056.Geometry
