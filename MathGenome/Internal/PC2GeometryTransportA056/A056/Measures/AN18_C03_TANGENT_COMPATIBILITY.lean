import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_FLAT_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RectifiableHull

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace A056
variable {m n : ℕ} {S U : Set (E n)}

private lemma rectSubset (h : U ⊆ S) (hs : CountablyRectifiable m S) :
    CountablyRectifiable m U := by
  obtain ⟨D, f, hf, hz⟩ := hs
  refine ⟨D, f, hf, measure_mono_null ?_ hz⟩
  intro y hy
  exact ⟨h hy.1, hy.2⟩

/-- Every window used by the outer tangent predicate is Borel. -/
private lemma tangentHullIff (hw : ∀ W : Set (E n), MeasurableSet W →
    H m (U ∩ W) = H m (S ∩ W)) (x : E n) (P : G n m) :
    HasApproxTangent U x P ↔ HasApproxTangent S x P := by
  have hd : setDensityRatio m U x = setDensityRatio m S x := by
    funext r
    unfold setDensityRatio
    rw [hw _ measurableSet_ball]
  have hc (a r : ℝ) :
      H m ((U ∩ ball x r) \ (X x P a ∪ {x})) =
      H m ((S ∩ ball x r) \ (X x P a ∪ {x})) := by
    have ho : IsOpen (X x P a) :=
      (isOpen_ne_fun (continuous_id (X := E n)) (continuous_const (y := x))).inter
        (isOpen_lt (f := fun y => ‖perpProj P (y - x)‖)
          (g := fun y => a * ‖y - x‖) (by fun_prop) (by fun_prop))
    have eq (A : Set (E n)) : (A ∩ ball x r) \ (X x P a ∪ {x}) =
        A ∩ (ball x r \ (X x P a ∪ {x})) := by
      ext y
      simp only [Set.mem_sdiff, mem_inter_iff, and_assoc]
    rw [eq U, eq S]
    exact hw _ (measurableSet_ball.diff (ho.measurableSet.union (measurableSet_singleton x)))
  simp only [HasApproxTangent, setUpperDensity, hd, hc]

theorem ae_uniqueApproxTangent (hm : 1 ≤ m) (hn : m ≤ n)
    (hs : CountablyRectifiable m S) (hl : IsLocallyFiniteMeasure ((H m).restrict S)) :
    ∀ᵐ x ∂H m, x ∈ S → ∃! P : G n m, HasApproxTangent S x P := by
  obtain ⟨B, hsub, hb, hr, hf, hw⟩ := rectifiableHull hs hl
  obtain ⟨T, _, ht, _⟩ := flatBlowup hm hn hb.nullMeasurableSet hr hf
  filter_upwards [(ae_restrict_iff' hb).mp ht] with x hx
  intro h
  obtain ⟨_, _, _, hp, hu⟩ := hx (hsub h)
  exact ⟨T x, (tangentHullIff hw x _).mp hp, fun Q hQ =>
    hu Q ((tangentHullIff hw x Q).mpr hQ)⟩

/-- Cone errors decrease under restriction. Positivity is supplied separately
by the flat limit on the smaller set. -/
theorem HasApproxTangent.of_subset {x : E n} {P : G n m}
    (hp : HasApproxTangent S x P) (h : U ⊆ S) (hd : 0 < setUpperDensity m U x) :
    HasApproxTangent U x P := by
  refine ⟨hd, fun a ha => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hp.2 a ha)
    (fun _ => bot_le) ?_
  intro r
  refine mul_le_mul_right (measure_mono ?_) _
  intro y hy
  exact ⟨⟨h hy.1.1, hy.1.2⟩, hy.2⟩

theorem tangentCompatibility : TangentCompatibilitySpec.tangentCompatibility := by
  intro m n hm hn S U hs hl hu hk
  have hi : CountablyRectifiable m (S ∩ U) := rectSubset inter_subset_left hs
  have hf : IsLocallyFiniteMeasure ((H m).restrict (S ∩ U)) :=
    Measure.isLocallyFiniteMeasure_of_le (Measure.restrict_mono_set _ inter_subset_left :
      (H m).restrict (S ∩ U) ≤ (H m).restrict S)
  filter_upwards [ae_uniqueApproxTangent hm hn hs hl, ae_uniqueApproxTangent hm hn hu hk,
    ae_uniqueApproxTangent hm hn hi hf] with x hx hy hz
  intro h
  obtain ⟨P, hp, up⟩ := hx h.1
  obtain ⟨Q, hq, uq⟩ := hy h.2
  obtain ⟨R, hr, ur⟩ := hz h
  have e : Q = P := (ur Q (hq.of_subset inter_subset_right hr.1)).trans
    (ur P (hp.of_subset inter_subset_left hr.1)).symm
  subst Q
  exact ⟨P, hp, hq, fun V hv => hv.elim (up V) (uq V)⟩

theorem finitePieceTangents : TangentCompatibilitySpec.finitePieceTangents := by
  intro m n hm hn D F hd hf
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have : IsFiniteMeasure ((H m).restrict (D i)) := isFiniteMeasure_restrict.mpr (hd i).2.ne
  have : IsFiniteMeasure ((H m).restrict (F j)) := isFiniteMeasure_restrict.mpr (hf j).2.ne
  exact tangentCompatibility hm hn (hd i).1 inferInstance (hf j).1 inferInstance

private lemma ae_chartPiece {T : E n → G n m} {D : ℕ → Set (E n)}
    (hc : H m (S \ ⋃ i, D i) = 0)
    (ht : ∀ i, H m {x ∈ D i | ¬ HasApproxTangent (D i) x (T x)} = 0) :
    ∀ᵐ x ∂H m, x ∈ S → ∃ i, x ∈ D i ∧ HasApproxTangent (D i) x (T x) := by
  have hcov : ∀ᵐ x ∂H m, x ∈ S → x ∈ ⋃ i, D i := by
    rw [ae_iff]
    simp only [not_imp]
    exact hc
  have hall : ∀ᵐ x ∂H m, ∀ i, x ∈ D i → HasApproxTangent (D i) x (T x) := by
    refine ae_all_iff.mpr fun i => ?_
    rw [ae_iff]
    simpa only [not_imp] using ht i
  filter_upwards [hcov, hall] with x hx hy
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hx h)
  exact ⟨i, hi, hy i hi⟩

theorem chartTangentCompatibility : TangentCompatibilitySpec.chartTangentCompatibility := by
  intro m n hm hn S U T V hs hu ht hv
  obtain ⟨D, hd, hD⟩ := ht
  obtain ⟨F, hf, hF⟩ := hv
  have hpair := finitePieceTangents hm hn D F
    (fun i => ⟨rectSubset (hD i).1 hs, (hD i).2.1⟩)
    (fun j => ⟨rectSubset (hF j).1 hu, (hF j).2.1⟩)
  filter_upwards [hpair, ae_chartPiece (T := T) hd (fun i => (hD i).2.2),
    ae_chartPiece (T := V) hf (fun j => (hF j).2.2)] with x hx hy hz
  intro h
  obtain ⟨i, hi, hp⟩ := hy h.1
  obtain ⟨j, hj, hq⟩ := hz h.2
  obtain ⟨P, _, _, he⟩ := hx i j ⟨hi, hj⟩
  exact (he _ (.inl hp)).trans (he _ (.inr hq)).symm

end A056
