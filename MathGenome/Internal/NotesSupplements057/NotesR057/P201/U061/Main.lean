import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U061.Main
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U061.Maximum
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Energy
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U061.Lower
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U061.Upper
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletMinMax

import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U060.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U061.Maximum
open P201.DirichletResolvent P201.DirichletMinMax
open Specs.NotesR057.P201.U059
namespace NotesR057.P201.U061

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

/-- R057-P2-01-061. Conditional assembly from the inverse, resolution,
and attainment on finite-dimensional complex subspaces. -/
theorem dirichlet_spectrum_minmaxC_conditional
    (hinv : Specs.NotesR057.P201.U059.compact_dirichlet_inverse)
    (hbasis : Specs.NotesR057.P201.U060.dirichlet_eigenbasisC)
    (hmax : Specs.NotesR057.P201.U061.exists_maximumC) :
    Specs.NotesR057.P201.U061.dirichlet_spectrum_minmaxC := by
  refine ⟨dirichlet_spectrum_minmax, ?_⟩
  intro m Ω hΩ hne A hA κ hκ hell hs
  obtain ⟨hj, _, _, a, ha, T, _, _, hS⟩ := hinv Ω hΩ A hA κ hκ hell hs
  obtain ⟨_, _, hg, _, _, _, _, hc, hself, hp, hi, hd, _, _⟩ := hS
  obtain ⟨_, b, ev, w, hop, hf, liftBasis⟩ := hbasis m Ω hΩ hne A hA κ hκ hell hs
  obtain ⟨e, v, he, hv, hopC, hfC, hmult⟩ := liftBasis a ha
  have hr := minmax_of_resolution Ω A hA (coefficientForm Ω A hA) b ev w hop hf
  refine ⟨hj, ?_, a, (Jℂ Ω).comp T, b, ev, w, e, v, ha, hg, hc, hself, hp, hi, hd,
    hop, hf, hr, infimum_formula_of_minmax Ω A ev w hr, he, hv, hopC, hfC, hmult, ?_⟩
  · intro u
    have h := U059.B_diagonal Ω A hA hs u
    exact h.trans (congrArg (fun z : ℂ => (z.re : ℂ)) h.symm)
  intro k
  obtain ⟨hdim, hfirst⟩ := upper Ω A e ev v hopC.2.1 hfC.2.1
    (fun i => (hopC.2.2.2.1 i).1) k
  have bound (W : Submodule ℂ (Vℂ Ω)) (hW : Module.finrank ℂ W = k + 1)
      (r : ℝ) (h : MaximumC Ω A W r) : ev k ≤ r := by
    obtain ⟨u, hu, hnu, _, hlo⟩ := lower m Ω A e ev hopC.2.1 hfC.2.1 k W hW
    exact hlo.trans (h.2 u hu hnu)
  refine ⟨hdim, hfirst, fun W hW => ⟨hmax Ω A hA k W hW, bound W hW⟩, ?_⟩
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨Wₖ Ω v k, hdim, hfirst⟩, ?_⟩
  rintro r ⟨W, hW, h⟩
  exact bound W hW r h

end NotesR057.P201.U061

theorem _root_.«NotesR057».«P201».«U061».«dirichlet_spectrum_minmaxC» : _root_.«Specs».«NotesR057».«P201».«U061».«dirichlet_spectrum_minmaxC» :=
  @_root_.«NotesR057».«P201».«U061».«dirichlet_spectrum_minmaxC_conditional» (@_root_.«NotesR057».«P201».«U059».«compact_dirichlet_inverse») (@_root_.«NotesR057».«P201».«U060».«dirichlet_eigenbasisC») (@_root_.«NotesR057».«P201».«U061».«exists_maximumC»)
