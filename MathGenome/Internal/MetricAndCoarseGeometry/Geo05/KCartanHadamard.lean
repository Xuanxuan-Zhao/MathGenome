import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KCartanHadamard
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSimplyConnected
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KUniversal
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLiftLength
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLiftComplete
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KContractible

import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSimplyConnected
set_option autoImplicit false

namespace Geo05.KCartanHadamard

open P202Specs.Topology
open Specs.Geo05

theorem liftedMetricCATZero_conditional.{u, v}
    (globalize : SimplyConnectedSpec.cat_of_locallyCATZero.{v}) :
    CartanHadamardSpec.liftedMetricCATZero.{u, v} := by
  intro Y n _ _ hlength hlocal E τ hsimply p hp hsurj
  obtain ⟨m, htop, hdist, hcomplete⟩ := liftedMetricComplete p hp hsurj hlength hlocal
  let _ : MetricSpace E := m
  let _ : CompleteSpace E := hcomplete
  have hlift : KLiftLength.IsLiftedMetric τ p := ⟨htop, hdist⟩
  have hElen := lifted_lengthSpace τ p hp hsurj hlength hlocal hlift
  have hElocal := lifted_locallyCATZero τ p hp hsurj hlength hlocal hlift
  have : @SimplyConnectedSpace E m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    htop.symm ▸ hsimply
  exact ⟨m, hlift, hcomplete, hElen, globalize hElen hElocal⟩

theorem universalCoverCATZero_conditional.{u}
    (globalize : SimplyConnectedSpec.cat_of_locallyCATZero.{u}) :
    CartanHadamardSpec.universalCoverCATZero.{u} := by
  intro Y _ _ _ hlength hlocal y
  obtain ⟨hp, hsurj, hbase, hsimply, _⟩ := KUniversal.universalCover.{u, u} hlength hlocal y
  let _ : SimplyConnectedSpace (SubgroupCover y (⊥ : Subgroup (Pi1 Y y))) := hsimply
  exact ⟨hp, hsurj, hbase, hsimply,
    liftedMetricCATZero_conditional.{u, u} globalize hlength hlocal _ hp hsurj⟩

theorem simplyConnectedCATZero_conditional.{u}
    (globalize : SimplyConnectedSpec.cat_of_locallyCATZero.{u}) :
    CartanHadamardSpec.simplyConnectedCATZero.{u} :=
  globalize

theorem catZeroContractible_conditional.{u} : CartanHadamardSpec.catZeroContractible.{u} :=
  KContractible.contractibleSpace

end Geo05.KCartanHadamard

universe v8_closure_92c650bb2c7eb8bf_u0 v8_closure_92c650bb2c7eb8bf_u1
theorem _root_.«Geo05».«KCartanHadamard».«catZeroContractible» : _root_.«Geo05».«CartanHadamardSpec».«catZeroContractible».{v8_closure_92c650bb2c7eb8bf_u0} :=
  @_root_.«Geo05».«KCartanHadamard».«catZeroContractible_conditional».{v8_closure_92c650bb2c7eb8bf_u0}
theorem _root_.«Geo05».«KCartanHadamard».«liftedMetricCATZero» : _root_.«Geo05».«CartanHadamardSpec».«liftedMetricCATZero».{v8_closure_92c650bb2c7eb8bf_u0, v8_closure_92c650bb2c7eb8bf_u1} :=
  @_root_.«Geo05».«KCartanHadamard».«liftedMetricCATZero_conditional».{v8_closure_92c650bb2c7eb8bf_u0, v8_closure_92c650bb2c7eb8bf_u1} (@_root_.«Geo05».«KSimplyConnected».«cat_of_locallyCATZero».{v8_closure_92c650bb2c7eb8bf_u1})
theorem _root_.«Geo05».«KCartanHadamard».«simplyConnectedCATZero» : _root_.«Geo05».«CartanHadamardSpec».«simplyConnectedCATZero».{v8_closure_92c650bb2c7eb8bf_u0} :=
  @_root_.«Geo05».«KCartanHadamard».«simplyConnectedCATZero_conditional».{v8_closure_92c650bb2c7eb8bf_u0} (@_root_.«Geo05».«KSimplyConnected».«cat_of_locallyCATZero».{v8_closure_92c650bb2c7eb8bf_u0})
theorem _root_.«Geo05».«KCartanHadamard».«universalCoverCATZero» : _root_.«Geo05».«CartanHadamardSpec».«universalCoverCATZero».{v8_closure_92c650bb2c7eb8bf_u0} :=
  @_root_.«Geo05».«KCartanHadamard».«universalCoverCATZero_conditional».{v8_closure_92c650bb2c7eb8bf_u0} (@_root_.«Geo05».«KSimplyConnected».«cat_of_locallyCATZero».{v8_closure_92c650bb2c7eb8bf_u0})
