import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FramedSlabTransport

open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.FramedSlabTransport
open BordismSpec FramedCollapseSpec

private lemma resize_refl {d : ℕ} (p : S d) :
    OnePoint.map (resize (rfl : d = d)) p = p := by
  cases p <;> rfl

/-- Transport both endpoints and their relative homotopy together. Equality
induction reduces the two compactified coordinate changes to identities. -/
private lemma transportRel {d k e l : ℕ} (hd : d = e) (hr : k = l)
    (f g : C(S e, S l)) (h : f.HomotopicRel g {∞}) :
    ∃ u v : C(S d, S k),
      (∀ p, u p = OnePoint.map (resize hr.symm) (f (OnePoint.map (resize hd) p))) ∧
      (∀ p, v p = OnePoint.map (resize hr.symm) (g (OnePoint.map (resize hd) p))) ∧
      u.HomotopicRel v {∞} := by
  subst e l
  refine ⟨f, g, ?_, ?_, h⟩ <;> intro p <;> rw [resize_refl, resize_refl]

theorem transport : FramedSlabTransportSpec.transport := by
  intro n d k A B hD hR kD kR a₀ a b₀ b H hb h0 h1 ha hc hd hr
  subst d k
  obtain ⟨f, g, hf, hg, leftPath⟩ := ha
  obtain ⟨s, t, hs, ht, rightPath⟩ := hc
  obtain ⟨u, v, hu, hv, rightPath'⟩ := transportRel hd hr s t rightPath
  have middle : g.HomotopicRel u {∞} := by
    refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro x
      change H (0,x) = g x
      rw [h0, resize_refl, resize_refl, hg]
    · intro x
      change H (1,x) = u x
      rw [h1, hu, hs]
    · rintro z x rfl
      change H (z,∞) = g ∞
      rw [hb, hg]
      rfl
  obtain ⟨K⟩ := (leftPath.trans middle).trans rightPath'
  refine ⟨K.toContinuousMap, ?_, ?_, ?_⟩
  · intro z
    exact (ContinuousMap.HomotopyRel.eq_fst K z (Set.mem_singleton _)).trans (hf ∞)
  · intro x
    exact (K.map_zero_left x).trans (hf x)
  · intro x
    exact (K.map_one_left x).trans ((hv x).trans (congrArg (OnePoint.map (resize hr.symm))
      (ht (OnePoint.map (resize hd) x))))

end IndexGeometry.TOP05.FramedSlabTransport
