import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CentralSupport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Projections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Bicommutant

noncomputable section
namespace IndexGeometry.AN10.Projections
open IndexGeometry.AN10.Star
universe u

abbrev centralSupport : Spec.SupportType.{u} := Spec.centralSupport

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {p a : Operator H}

theorem centralSupport_fix (p : Operator H) (ha : a ∈ M) :
    centralSupport H M p * (a * p) = a * p := by
  apply ContinuousLinearMap.ext
  intro x
  apply Submodule.starProjection_eq_self_iff.mpr
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, x, rfl⟩)

theorem eq_on_centralSupport {A B : Operator H}
    (h : ∀ a ∈ M, A * (a * p) = B * (a * p)) :
    A * centralSupport H M p = B * centralSupport H M p := by
  let S := Submodule.span ℂ {y : H | ∃ a ∈ M, ∃ x : H, a (p x) = y}
  have hs : S ≤ (A - B).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, x, rfl⟩
    exact sub_eq_zero.mpr (DFunLike.congr_fun (h a ha) x)
  have hc := S.topologicalClosure_minimal hs (A - B).isClosed_ker
  apply ContinuousLinearMap.ext
  intro x
  exact sub_eq_zero.mp (hc (S.topologicalClosure.starProjection_apply_mem x))


private theorem support_star (M : StarSubalgebra ℂ (Operator H)) (p : Operator H) :
    star (centralSupport H M p) = centralSupport H M p :=
  (isSelfAdjoint_starProjection _).star_eq

private theorem support_commutes {N : StarSubalgebra ℂ (Operator H)}
    (h : ∀ b ∈ N, ∀ a ∈ M, ∃ c ∈ M, ∃ t, b * (a * p) = (c * p) * t)
    (b : Operator H) (hb : b ∈ N) :
    centralSupport H M p * b = b * centralSupport H M p := by
  have inv : ∀ d ∈ N, (centralSupport H M p * d) * centralSupport H M p =
      d * centralSupport H M p := by
    intro d hd
    apply eq_on_centralSupport
    intro a ha
    obtain ⟨c, hc, t, he⟩ := h d hd a ha
    · rw [mul_assoc, he, ← mul_assoc, centralSupport_fix p hc]
  have hs := congrArg star (inv _ (star_mem hb))
  rw [star_mul, star_mul, star_mul, star_star, support_star, ← mul_assoc] at hs
  exact hs.symm.trans (inv b hb)

theorem centralSupport_least : Spec.centralSupportLeast.{u} := by
  intro H _ _ _ M hM p hp
  have hz : centralSupport H M p ∈ commutant H M := by
    apply support_commutes (N := M)
    intro b hb a ha
    exact ⟨b * a, mul_mem hb ha, 1, by rw [mul_one, mul_assoc]⟩
  have hm : centralSupport H M p ∈ M := by
    obtain ⟨N, hN, _⟩ := C05.commutant_vonNeumann H M (fun _ h => star_mem h)
    change centralSupport H M p ∈ (M : Set (Operator H))
    rw [(C05.isVonNeumann_iff_bicommutant H M).mp hM, ← hN]
    intro b hb
    symm
    refine support_commutes (N := N) ?_ b hb
    intro d hd a ha
    have hd' : d ∈ Set.centralizer (M : Set (Operator H)) := hN ▸ (show d ∈ (N : Set _) from hd)
    exact ⟨a, ha, d, (Set.mem_centralizer_iff.mp hd' _ (mul_mem ha hp.1)).symm⟩
  have hproj : isProjection H M (centralSupport H M p) :=
    ⟨hm, support_star M p, Submodule.isIdempotentElem_starProjection _⟩
  refine ⟨⟨hp, hproj, ?_⟩, hz, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hf := centralSupport_fix p (one_mem M)
    rw [one_mul] at hf
    exact ⟨p x, DFunLike.congr_fun hf x⟩
  intro e he ec
  have hep : e * p = p := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := he.2.2 (show p x ∈ Set.range p from ⟨x, rfl⟩)
    change e y = p x at hy
    change e (p x) = p x
    rw [← hy]
    exact DFunLike.congr_fun he.2.1.2.2 y
  have hef : e * centralSupport H M p = 1 * centralSupport H M p := by
    apply eq_on_centralSupport
    intro a ha
    rw [← mul_assoc, ec a ha, mul_assoc, hep, one_mul]
  rw [one_mul] at hef
  refine ⟨hproj, he.2.1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, DFunLike.congr_fun hef x⟩

theorem centralSupport_cut : Spec.centralSupportCut.{u} := by
  intro H _ _ _ M hM p hp e he ec
  have h₁ : (centralSupport H M (e * p) * e) * centralSupport H M p =
      e * centralSupport H M p := by
    apply eq_on_centralSupport
    intro a ha
    rw [mul_assoc, ← mul_assoc e a, ec a ha, mul_assoc a, centralSupport_fix _ ha]
  have h₂ : (e * centralSupport H M p) * centralSupport H M (e * p) =
      1 * centralSupport H M (e * p) := by
    apply eq_on_centralSupport
    intro a ha
    rw [← mul_assoc a, mul_assoc, centralSupport_fix p (mul_mem ha he.1), one_mul,
      mul_assoc a, ← mul_assoc e a, ec a ha, mul_assoc a, ← mul_assoc e e, he.2.2]
  rw [one_mul] at h₂
  rw [mul_assoc] at h₁
  have hz := (centralSupport_least H M hM p hp).2.1
  have hs := congrArg star h₁
  rw [star_mul, star_mul, support_star, support_star, he.2.1, hz e he.1] at hs
  exact h₂.symm.trans hs

end IndexGeometry.AN10.Projections
