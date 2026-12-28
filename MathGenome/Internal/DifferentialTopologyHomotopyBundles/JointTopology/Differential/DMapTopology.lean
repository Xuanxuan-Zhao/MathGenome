import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Atlases

namespace JointTopology.DMapTopology
open Filter Topology
noncomputable section

abbrev SmoothMaps : MapContracts.SmoothMapsType := @JointTopology.SmoothMaps

abbrev ChartExtension : MapContracts.ChartExtensionType := @JointTopology.ChartExtension

abbrev chartDerivative : MapContracts.chartDerivativeType := @JointTopology.chartDerivative

abbrev chartBall : MapContracts.chartBallType := @JointTopology.chartBall

abbrev mapTopology : MapContracts.mapTopologyType := @JointTopology.mapTopology

abbrev smoothTopology : MapContracts.smoothTopologyType := @JointTopology.smoothTopology

abbrev IsResidual : MapContracts.IsResidualType := @JointTopology.IsResidual

/-- Pull the equality of the two germs back by the inverse chart. Its domain
is open in the model, including when the base point lies on the face. -/
theorem chartDerivative_eq : MapContracts.chartDerivative_eqType := by
  intro m a M instM n b N instN S T f c d x hc hd hx hfx
  obtain ⟨U, hU, hxU, F, hF, he⟩ := (f.property x).2 c hc d hd hx hfx
  have ex : ∃ G, JointTopology.ChartExtension c d f.val x G :=
    ⟨F, U, hU, hxU, hF, he⟩
  refine ⟨ex, ?_⟩
  intro G hG j
  unfold JointTopology.chartDerivative
  rw [dite_eq_left ex]
  obtain ⟨V, hV, hxV, hVdiff, hVe⟩ := ex.choose_spec
  obtain ⟨W, hW, hxW, hWdiff, hWe⟩ := hG
  have hinv : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hx] using (c.symm.continuousAt (c.map_source hx)).tendsto
  have hagree : ∀ᶠ z in 𝓝 (c x), ex.choose z.val = G z.val := by
    filter_upwards [hinv.eventually (hVe.trans hWe.symm), c.open_target.mem_nhds (c.map_source hx)]
      with z hz hzt
    simpa only [c.right_inv hzt] using hz
  obtain ⟨s, hs, hos, hxs⟩ := mem_nhds_iff.mp hagree
  exact SmoothManifolds.iteratedFDeriv_eq_of_model_extensions hos hV hW hVdiff hWdiff
    (fun z hz _ _ => hs hz) hxs hxV hxW j le_top

end
end JointTopology.DMapTopology
