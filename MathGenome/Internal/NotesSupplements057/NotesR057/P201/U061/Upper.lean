import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U061.Rayleigh
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Resolution
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U061.Upper

/-! R057-P2-01-061. Upper bound on the initial complex spectral subspace. -/
namespace NotesR057.P201.U061
open _root_.P201 P201Specs.Dirichlet Specs.NotesR057.P201.U059 Specs.NotesR057.P201.U060

private theorem parsevalC {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (e i) x‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [HilbertBasis.repr_apply_apply] using
    lp.hasSum_norm (p := 2) (by norm_num) (e.repr x)

set_option maxHeartbeats 1000000 in
theorem upper : Specs.NotesR057.P201.U061.upperType := by
  intro m Ω A e ev v hm henergy hv k
  have hli : LinearIndependent ℂ (fun i : Fin (k + 1) => v i.val) := by
    apply LinearIndependent.of_comp (Jℂ Ω).toLinearMap
    change LinearIndependent ℂ (fun i : Fin (k + 1) => Jℂ Ω (v i.val))
    simp only [hv]
    exact e.orthonormal.linearIndependent.comp Fin.val Fin.val_injective
  constructor
  · exact (finrank_span_eq_card hli).trans (Fintype.card_fin _)
  constructor
  · refine ⟨v k, Submodule.subset_span ⟨Fin.last k, rfl⟩, ?_, ?_⟩
    · intro hz
      exact e.orthonormal.ne_zero k ((hv k).symm.trans (by rw [hz, map_zero]))
    · change (B Ω A (v k) (v k)).re / ‖Jℂ Ω (v k)‖ ^ 2 = ev k
      rw [hv, e.orthonormal.norm_eq_one, one_pow, div_one]
      apply (henergy (v k)).unique
      change HasSum (fun i => ev i * ‖inner ℂ (e i) (Jℂ Ω (v k))‖ ^ 2) (ev k)
      rw [hv]
      convert! hasSum_ite_eq k (ev k) using 1
      funext i
      by_cases hi : i = k
      · subst i
        simp [inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one]
      · simp [hi, e.orthonormal.inner_eq_zero hi]
  · intro z hz hn
    have hJ : Function.Injective (Jℂ Ω) := by
      intro a b h
      exact Subtype.ext (hilbertUnderlyingInjective (𝕜 := ℂ) Ω 1 h)
    have hpos := norm_pos_iff.mpr (show Jℂ Ω z ≠ 0 from
      fun h => hn (hJ (h.trans (map_zero (Jℂ Ω)).symm)))
    change (B Ω A z z).re / ‖Jℂ Ω z‖ ^ 2 ≤ ev k
    apply (div_le_iff₀ (pow_pos hpos 2)).mpr
    apply hasSum_le _ (henergy z) ((parsevalC e (Jℂ Ω z)).mul_left (ev k))
    intro i
    by_cases hi : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hm hi) (sq_nonneg _)
    let f := (innerSL ℂ (e i)).toLinearMap.comp (Jℂ Ω).toLinearMap
    have hs : Wₖ Ω v k ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change inner ℂ (e i) (Jℂ Ω (v j.val)) = 0
      rw [hv]
      exact e.orthonormal.inner_eq_zero (by omega)
    have he : inner ℂ (e i) (Jℂ Ω z) = 0 := hs hz
    simp [coeffC, he]

end NotesR057.P201.U061
