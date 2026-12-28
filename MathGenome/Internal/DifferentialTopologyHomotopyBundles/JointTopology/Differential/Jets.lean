import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Jets

namespace JointTopology.Jets
noncomputable section
open Filter Topology SmoothManifolds SmoothManifolds.ModelData

abbrev symmetricTerm : JetContracts.symmetricTermType := @JointTopology.symmetricTerm

abbrev JetCoordinates : JetContracts.JetCoordinatesType := @JointTopology.JetCoordinates

abbrev OrderedConfig : JetContracts.OrderedConfigType := @JointTopology.OrderedConfig

abbrev GermRep : JetContracts.GermRepType := @JointTopology.GermRep

abbrev jetSetoid : JetContracts.jetSetoidType := @JointTopology.jetSetoid

abbrev Jet : JetContracts.JetType := @JointTopology.Jet

abbrev jetSource : JetContracts.jetSourceType := @JointTopology.jetSource

abbrev jetTarget : JetContracts.jetTargetType := @JointTopology.jetTarget

abbrev HasJetCoordinates : JetContracts.HasJetCoordinatesType := @JointTopology.HasJetCoordinates

abbrev jetExtension : JetContracts.jetExtensionType := @JointTopology.jetExtension

abbrev MultiJet : JetContracts.MultiJetType := @JointTopology.MultiJet

abbrev multiJetSource : JetContracts.multiJetSourceType := @JointTopology.multiJetSource

abbrev multiJetExtension : JetContracts.multiJetExtensionType := @JointTopology.multiJetExtension

universe u v
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    {S : Manifold m a M} {T : Manifold n b N}

/-- The chart extension predicate depends only on the map germ. -/
theorem chartDerivative_congr {x : M} {f g : M → N} (h : f =ᶠ[𝓝 x] g)
    (c : ModelChart m a M) (d : ModelChart n b N) (j : ℕ) :
    chartDerivative c d f x j = chartDerivative c d g x j := by
  have he : ChartExtension c d f x = ChartExtension c d g x := by
    funext G
    have hd : (fun y => (d (f y)).val) =ᶠ[𝓝 x] (fun y => (d (g y)).val) := by
      filter_upwards [h] with y hy using congrArg (fun z => (d z).val) hy
    apply propext
    constructor
    · rintro ⟨U, ho, hx, hs, hG⟩
      exact ⟨U, ho, hx, hs, hG.trans hd⟩
    · rintro ⟨U, ho, hx, hs, hG⟩
      exact ⟨U, ho, hx, hs, hG.trans hd.symm⟩
  classical
  exact congrArg (fun P : (Euclidean m → Euclidean n) → Prop =>
    if e : ∃ G, P G then iteratedFDeriv ℝ j e.choose (c x).val else 0) he

theorem jet_eq_of_same_germ {x : M} (r : ℕ) (f g : GermRep S T x)
    (h : f.val =ᶠ[𝓝 x] g.val) :
    Quotient.mk (jetSetoid S T r x) f = Quotient.mk (jetSetoid S T r x) g :=
  Quotient.sound ⟨h.eq_of_nhds, fun c _ d _ _ _ i => chartDerivative_congr h c d (i.val + 1)⟩

@[simp] theorem jetSource_extension (r : ℕ) (f : SmoothMaps S T) (x : M) :
    jetSource (jetExtension r f x) = x := rfl

@[simp] theorem jetTarget_extension (r : ℕ) (f : SmoothMaps S T) (x : M) :
    jetTarget (jetExtension r f x) = f.val x := rfl

@[simp] theorem multiJetSource_extension (r q : ℕ) (f : SmoothMaps S T) (x : OrderedConfig M q) :
    multiJetSource (multiJetExtension r q f x) = x := rfl

end
end JointTopology.Jets
