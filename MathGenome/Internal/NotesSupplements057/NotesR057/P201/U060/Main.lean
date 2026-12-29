import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Main
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletEigenbasis

import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Graph
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.FormSeries
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Modes
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.OperatorSeries
open P201.DirichletResolvent P201Specs.DirichletEigenbasis
open Specs.NotesR057.P201.U059 Specs.NotesR057.P201.U060
namespace NotesR057.P201.U060
set_option maxHeartbeats 1200000

/-- R057-P2-01-060. Use the same real modes for the graph and energy expansions. -/
theorem dirichlet_eigenbasisC :
    Specs.NotesR057.P201.U060.dirichlet_eigenbasisC := by
  intro m Ω hΩ hne A hA κ hκ hell hsym
  have hreal : IsCoefficientForm Ω A (coefficientForm Ω A hA) :=
    ⟨rfl, coefficientForm_apply Ω A hA⟩
  obtain ⟨b, ev, w, hop, hform⟩ :=
    P201.DirichletEigenbasis.dirichlet_eigenbasis m Ω hΩ hne A hA κ hκ hell hsym
      (coefficientForm Ω A hA) hreal
  refine ⟨NotesR057.P201.U059.exists_coefficientFormC Ω A hA, b, ev, w, hop, hform, ?_⟩
  intro a ha
  obtain ⟨e, he, hpos, hmono, hlim, hgraph, hmult⟩ :=
    liftModes Ω A hA a ha b ev w hop
  let v := fun i => ofRealV Ω (w i)
  have hv : ∀ i, v i = ofRealV Ω (w i) := fun _ => rfl
  refine ⟨e, v, he, hv, ?_, liftFormData Ω A hA hsym b ev w hpos hform e v he hv, ?_⟩
  · refine ⟨hpos, hmono, hlim, hgraph, ?_, operatorSeries Ω A hA a ha b ev w hop e he⟩
    intro r hr
    obtain ⟨hfin, hspan, hdim, _⟩ := hmult r hr
    exact ⟨hfin, hspan, hdim⟩
  · intro r hr
    obtain ⟨_, _, hc, hrank⟩ := hmult r hr
    exact hc.trans hrank.symm

end NotesR057.P201.U060
