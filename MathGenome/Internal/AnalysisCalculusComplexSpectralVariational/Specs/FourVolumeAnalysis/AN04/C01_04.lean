import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.IndexProperties
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.FiniteCycleCauchy
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.HomotopyIntegrals
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.SimplyConnectedCalculus

/- AN04-C01-04. The shared interval paths and cycles are the D12 objects.
HolomorphicOn includes openness. Only the final primitive assertion uses
IsDomain. The homotopies are continuous squares with affine path parameters. -/
namespace Specs.FourVolumeAnalysis.AN04.C01_04

def index_eq_integral_type : Prop :=
  _root_.Specs.FourVolumeAnalysis.AN04.CycleDefs.index_eq_integral_type

def cycle_index_integer_type : Prop :=
  _root_.Specs.D12Complex.Ch04.IndexProperties.cycle_index_integer_type

def cycle_index_locally_constant_type : Prop :=
  _root_.Specs.D12Complex.Ch04.IndexProperties.cycle_index_locally_constant_type

def cycle_index_zero_on_unbounded_component_type : Prop :=
  _root_.Specs.D12Complex.Ch04.IndexProperties.cycle_index_zero_on_unbounded_component_type

def cycle_cauchy_theorem_type : Prop :=
  _root_.Specs.D12Complex.Ch04.FiniteCycleCauchy.cycle_cauchy_theorem_type

def cycle_cauchy_derivatives_type : Prop :=
  _root_.Specs.D12Complex.Ch04.FiniteCycleCauchy.cycle_cauchy_derivatives_type

def fixed_endpoint_integral_type : Prop :=
  _root_.Specs.D12Complex.Ch04.HomotopyIntegrals.fixed_endpoint_integral_type

def free_loop_integral_type : Prop :=
  _root_.Specs.D12Complex.Ch04.HomotopyIntegrals.free_loop_integral_type

def exists_primitive_type : Prop :=
  _root_.Specs.D12Complex.Ch04.SimplyConnectedCalculus.exists_primitive_type

end Specs.FourVolumeAnalysis.AN04.C01_04
