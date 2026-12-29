import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C03_03
import Mathlib.Analysis.Convex.Radon

namespace A056.Geometry

universe u v w

theorem affine_helly {V : Type u} {P : Type v} {ι : Type w}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddTorsor V P] [TopologicalSpace P] (o : P) (C : ι → Set P)
    (hc : ∀ i, Convex ℝ ((fun v : V => v +ᵥ o) ⁻¹' C i))
    (hs : ∀ s : Finset ι, s.card ≤ Module.finrank ℝ V + 1 →
      (⋂ i ∈ s, C i).Nonempty)
    (h : Finite ι ∨ ((∀ i, IsClosed (C i)) ∧ ∃ k, IsCompact (C k))) :
    (⋂ i, C i).Nonempty := by
  classical
  let F : ι → Set V := fun i => (fun v : V => v +ᵥ o) ⁻¹' C i
  have hfin (s : Finset ι) : (⋂ i ∈ s, C i).Nonempty := by
    have hsmall (t : Finset ι) (_ : t ⊆ s) (ht : t.card ≤ Module.finrank ℝ V + 1) :
        (⋂ i ∈ t, F i).Nonempty := by
      obtain ⟨x, hx⟩ := hs t ht
      refine ⟨x -ᵥ o, ?_⟩
      simpa only [F, Set.mem_iInter, Set.mem_preimage, vsub_vadd] using hx
    obtain ⟨v, hv⟩ := Convex.helly_theorem' (F := F) (s := s) (𝕜 := ℝ)
      (fun i _ => hc i) hsmall
    exact ⟨v +ᵥ o, by simpa only [F, Set.mem_iInter, Set.mem_preimage] using hv⟩
  rcases h with hf | ⟨hclosed, k, hk⟩
  · letI := Fintype.ofFinite ι
    simpa using hfin Finset.univ
  · suffices (C k ∩ ⋂ i, C i).Nonempty from this.mono Set.inter_subset_right
    apply hk.inter_iInter_nonempty C hclosed
    intro s
    simpa only [Finset.set_biInter_insert] using hfin (insert k s)

end A056.Geometry
