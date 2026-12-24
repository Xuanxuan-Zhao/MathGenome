import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AdditiveJulia
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterModels

open D12Complex Function Metric Set
open D12Complex.SphericalCompleteness

namespace YeChenExp

/-- The Julia set of the additive exponential map. -/
def additiveJulia : ℂ → Set ℂ := Specs.YeChenExp.AdditiveJulia.additiveJulia

private theorem mem_disk_add_iff (c z w : ℂ) (r : ℝ) :
    z + c ∈ disk (w + c) r ↔ z ∈ disk w r := by
  change dist (z + c) (w + c) < r ↔ dist z w < r
  simp only [dist_eq_norm, add_sub_add_right_eq_sub]

private theorem sphericalLineElement_add_le (c z v : ℂ) :
    sphericalLineElement (z + c) v ≤ (2 + 2 * ‖c‖ ^ 2) * sphericalLineElement z v := by
  have hn : ‖z‖ ≤ ‖z + c‖ + ‖c‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (z + c) c
  have hs : ‖z‖ ^ 2 ≤ (‖z + c‖ + ‖c‖) ^ 2 := by gcongr
  have hd : 1 + ‖z‖ ^ 2 ≤ (2 + 2 * ‖c‖ ^ 2) * (1 + ‖z + c‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z + c‖ - ‖c‖), mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg ‖z + c‖)]
  change ‖v‖ / (1 + ‖z + c‖ ^ 2) ≤ (2 + 2 * ‖c‖ ^ 2) * (‖v‖ / (1 + ‖z‖ ^ 2))
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hd (norm_nonneg v)

private theorem normalOn_iterates_disk_iff {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (w : ℂ) {r : ℝ} (hr : 0 < r) :
    SphericallyNormal (disk w r) (range fun n : ℕ => sphereFinite ∘ g^[n]) ↔
      ∀ K : Set ℂ, IsCompact K → K ⊆ disk w r →
        ∃ M : ℝ, ∀ (n : ℕ) (z : ℂ), z ∈ K →
          sphericalLineElement (g^[n] z) (deriv (g^[n]) z) ≤ M := by
  have hnormal : NormalOn (disk w r) (range fun n : ℕ => g^[n]) =
      SphericallyNormal (disk w r) (range fun n : ℕ => sphereFinite ∘ g^[n]) := by
    change SphericallyNormal (disk w r) ((fun u => sphereFinite ∘ u) '' range (fun n : ℕ => g^[n])) = _
    rw [← Set.range_comp']
  have hdomain : IsDomain (disk w r) :=
    ⟨⟨w, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, isPreconnected_ball⟩
  have hhol : ∀ u ∈ range (fun n : ℕ => g^[n]), HolomorphicOn (disk w r) u := by
    rintro _ ⟨n, rfl⟩
    exact ⟨Metric.isOpen_ball, fun z _ => hg.iterate n z⟩
  rw [← hnormal]
  refine (normal_iff_sphericalDeriv_bounded _ _ hdomain hhol).trans ?_
  constructor
  · intro h K hK hsub
    obtain ⟨M, hM⟩ := h K hK hsub
    exact ⟨M, fun n z hz => hM (g^[n]) (mem_range_self n) z hz⟩
  · intro h K hK hsub
    obtain ⟨M, hM⟩ := h K hK hsub
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩ z hz
    exact hM n z hz

private theorem normal_iterates_translate {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    {c : ℂ} (hconj : Semiconj (fun z => z + c) g h)
    {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hn : SphericallyNormal (disk w r) (range fun n : ℕ => sphereFinite ∘ g^[n])) :
    SphericallyNormal (disk (w + c) r) (range fun n : ℕ => sphereFinite ∘ h^[n]) := by
  apply (normalOn_iterates_disk_iff hh (w + c) hr).mpr
  intro K hK hsub
  have hK' : IsCompact ((fun z : ℂ => z + -c) '' K) :=
    hK.image (continuous_id.add continuous_const)
  have hsub' : (fun z : ℂ => z + -c) '' K ⊆ disk w r := by
    rintro _ ⟨z, hz, rfl⟩
    apply (mem_disk_add_iff c (z + -c) w r).mp
    simpa only [neg_add_cancel_right] using hsub hz
  obtain ⟨M, hM⟩ := (normalOn_iterates_disk_iff hg w hr).mp hn _ hK' hsub'
  refine ⟨(2 + 2 * ‖c‖ ^ 2) * M, fun n z hz => ?_⟩
  let x := z + -c
  have hx : x + c = z := neg_add_cancel_right z c
  rw [← hx]
  have hi := hconj.iterate_right n
  have hvalue : h^[n] (x + c) = g^[n] x + c := (hi x).symm
  have hshift (y : ℂ) : HasDerivAt (fun z : ℂ => z + c) 1 y :=
    (hasDerivAt_id y).add_const c
  have hleft := (hshift (g^[n] x)).comp x (hg.iterate n x).hasDerivAt
  have hright := (hh.iterate n (x + c)).hasDerivAt.comp x (hshift x)
  have hderiv : deriv (h^[n]) (x + c) = deriv (g^[n]) x := by
    rw [hi.comp_eq] at hleft
    simpa only [one_mul, mul_one] using hright.unique hleft
  rw [hvalue, hderiv]
  exact (sphericalLineElement_add_le c _ _).trans
    (mul_le_mul_of_nonneg_left (hM n x ⟨z, hz, rfl⟩) (by positivity))

/-- Translation by the additive parameter identifies the two Julia sets. -/
theorem mem_additiveJulia_iff (c x : ℂ) :
    x + c ∈ additiveJulia c ↔ x ∈ J (Complex.exp c) := by
  let g := f (Complex.exp c)
  let h := additiveExp c
  have hg : Differentiable ℂ g := fun z => (hasDerivAt_f (Complex.exp c) z).differentiableAt
  have hh : Differentiable ℂ h := fun z => ((Complex.hasDerivAt_exp z).add_const c).differentiableAt
  have hconj : Semiconj (fun z => z + c) g h :=
    (additiveExp_conjugacy (expParameter c) c rfl).2
  have hinv : Semiconj (fun z => z + -c) h g := by
    intro z
    have hz : z + -c + c = z := neg_add_cancel_right z c
    have he : g (z + -c) + c = h z := by simpa only [hz] using hconj (z + -c)
    change h z + -c = g (z + -c)
    rw [← he, add_neg_cancel_right]
  change (¬ ∃ (w : ℂ) (r : ℝ), x + c ∈ disk w r ∧
      SphericallyNormal (disk w r) (range fun n : ℕ => sphereFinite ∘ h^[n])) ↔
    (¬ ∃ (w : ℂ) (r : ℝ), x ∈ disk w r ∧
      SphericallyNormal (disk w r) (range fun n : ℕ => sphereFinite ∘ g^[n]))
  apply not_congr
  constructor
  · rintro ⟨w, r, hx, hn⟩
    have hr : 0 < r := Metric.pos_of_mem_ball hx
    have hx' := (mem_disk_add_iff (-c) (x + c) w r).mpr hx
    exact ⟨w + -c, r, by simpa only [add_neg_cancel_right] using hx',
      normal_iterates_translate hh hg hinv hr hn⟩
  · rintro ⟨w, r, hx, hn⟩
    exact ⟨w + c, r, (mem_disk_add_iff c x w r).mpr hx,
      normal_iterates_translate hg hh hconj (Metric.pos_of_mem_ball hx) hn⟩

end YeChenExp
