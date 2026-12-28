import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces
import Mathlib.Analysis.Normed.Module.Convex

open D12Complex D12Complex.Surfaces Metric

namespace FourVolumeAnalysis.AN04

theorem diskDomain : IsDomain (ball (0 : ℂ) 1) :=
  ⟨⟨0, mem_ball_self one_pos⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩

noncomputable def disk : RiemannSurface (ball (0 : ℂ) 1) :=
  planeDomain _ diskDomain

end FourVolumeAnalysis.AN04

open FourVolumeAnalysis.AN04

namespace Specs.FourVolumeAnalysis.AN04.Models

def sphereSimplyConnected : Prop := SimplyConnectedSpace RiemannSphere

def planeSimplyConnected : Prop := SimplyConnectedSpace ℂ

def diskSimplyConnected : Prop := SimplyConnectedSpace (ball (0 : ℂ) 1)

def spherePlane : Prop := ¬ ∃ e, Biholomorphism FourVolumeAnalysis.AN04.sphere plane e

def sphereDisk : Prop := ¬ ∃ e, Biholomorphism FourVolumeAnalysis.AN04.sphere disk e

def planeDisk : Prop := ¬ ∃ e, Biholomorphism plane disk e

end Specs.FourVolumeAnalysis.AN04.Models
