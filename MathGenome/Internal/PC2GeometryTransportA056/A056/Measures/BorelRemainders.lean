import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BorelRemainders

open Set TopologicalSpace
namespace A056

variable {d q : ℕ} {U : Set (E d)} {f : E d → E q}

theorem borel_derivative (hU : IsOpen U) (_hf : LocallyLipschitzOn U f) :
    MeasurableSet (U ∩ {x | DifferentiableAt ℝ f x}) ∧ Measurable (fderiv ℝ f) :=
  ⟨hU.measurableSet.inter (measurableSet_of_differentiableAt ℝ f), measurable_fderiv ℝ f⟩

/-- For fixed test points the inequalities are closed conditions on the three
independent variables (point, value, linear map), even for an arbitrary test set. -/
private theorem closed_remainder_tests (f : E d → E q) (V : Set (E d)) (ε : ℝ) :
    IsClosed {p : E d × E q × (E d →L[ℝ] E q) | ∀ y ∈ V,
      ‖f y - p.2.1 - p.2.2 (y - p.1)‖ ≤ ε * ‖y - p.1‖} := by
  simp only [ofPred_forall]
  refine isClosed_biInter fun y _ => isClosed_le ?_ ?_
  · exact ((continuous_const.sub continuous_snd.fst).sub
      (continuous_snd.snd.clm_apply (continuous_const.sub continuous_fst))).norm
  · exact continuous_const.mul (continuous_const.sub continuous_fst).norm

theorem exists_borel_remainder_cover (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    {ε : ℝ} (hε : 0 < ε) : ∃ S : ℕ → Set (E d),
      (∀ n, MeasurableSet (S n)) ∧
      (⋃ n, S n) = U ∩ {x | DifferentiableAt ℝ f x} ∧
      ∀ n, ∀ x ∈ S n, ∀ y ∈ S n,
        ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖y - x‖ := by
  classical
  obtain ⟨b, hc, _, hb⟩ := exists_countable_basis (E d)
  obtain ⟨v, hv, _, _⟩ := hb.mem_nhds_iff.mp (Filter.univ_mem : univ ∈ nhds (0 : E d))
  obtain ⟨V, rfl⟩ := hc.exists_eq_range ⟨v, hv⟩
  -- Only the value coordinate needs a measurable extension off U.
  let g := U.piecewise f (fun _ => 0)
  have hg : Measurable g :=
    hf.continuousOn.measurable_piecewise continuous_const.continuousOn hU.measurableSet
  obtain ⟨hD, hA⟩ := borel_derivative hU hf
  let D := U ∩ {x | DifferentiableAt ℝ f x}
  let S := fun n => (D ∩ V n) ∩ {x | ∀ y ∈ V n,
    ‖f y - g x - fderiv ℝ f x (y - x)‖ ≤ ε * ‖y - x‖}
  refine ⟨S, ?_, ?_, ?_⟩
  · intro n
    have hmap := (measurable_id (α := E d)).prodMk (hg.prodMk hA)
    have ht := (closed_remainder_tests f (V n) ε).measurableSet.preimage hmap
    exact (hD.inter (hb.isOpen (mem_range_self n)).measurableSet).inter ht
  · refine Subset.antisymm (iUnion_subset fun n x hx => hx.1.1) ?_
    rintro x ⟨hx, hd⟩
    have hdx : DifferentiableAt ℝ f x := hd
    obtain ⟨_, ⟨n, rfl⟩, hxn, hn⟩ :=
      hb.mem_nhds_iff.mp (hdx.hasFDerivAt.isLittleO.def hε)
    refine mem_iUnion.mpr ⟨n, ⟨⟨hx, hd⟩, hxn⟩, ?_⟩
    intro y hy
    rw [show g x = f x from piecewise_eq_of_mem _ _ _ hx]
    exact hn hy
  · intro n x hx y hy
    have h := hx.2 y hy.1.2
    rwa [show g x = f x from piecewise_eq_of_mem _ _ _ hx.1.1.1] at h

end A056
