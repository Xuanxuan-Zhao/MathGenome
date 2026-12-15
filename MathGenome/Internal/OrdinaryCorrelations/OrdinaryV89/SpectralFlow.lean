import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralFlow
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralRoot
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Flow
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralRoot
open Filter LocalUniformity FlowSpec SpRecordsSpec SpInvariantSpec SpKernelSpec

namespace OrdinaryV89.SpectralFlow

open private pack_transport ball_with_root_flow
  BallFlowData positionBudget
  center_root_polynomial centered_log_jet
  log_jet_change height_le_abs_bound
  basis_change_bound height_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Flow

open private BallFlowData.model BallFlowData.basis
  BallFlowData.originalBasis BallFlowData.h₀
  BallFlowData.R BallFlowData.P
  BallFlowData.κ BallFlowData.records
  BallFlowData.err BallFlowData.constant
  BallFlowData.large BallFlowData.radius_ge
  BallFlowData.original_height BallFlowData.basis_height
  BallFlowData.forward BallFlowData.backward
  BallFlowData.original BallFlowData.structure_height
  BallFlowData.h₀_adapted BallFlowData.h₀_height
  BallFlowData.root_bound BallFlowData.root_ratio
  BallFlowData.list_ok BallFlowData.root_left
  BallFlowData.root_right BallFlowData.density
  BallFlowData.err_adapted BallFlowData.err_height
  BallFlowData.edge_identity BallFlowData.grid_pos
  BallFlowData.grid_bound BallFlowData.vertex_data
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Flow

/-- Transport the fixed-width root factorization along the paths of the split ball. -/
theorem flow_conditional.{a,u,v,w,z}
    (rootFlow : SpectralRootSpec.rootFlowStatement.{a,u,v}) :
    SpectralFlowSpec.flowStatement.{a,u,v,w,z} := by
  classical
  intro D d k Csplit Cmodel Cgrid hD hd
  obtain ⟨transportPower, basisPower, _, pack⟩ := pack_transport.{u,v,w,z} k d Csplit Cmodel
  let power := transportPower + basisPower + 1
  have hp : 1 ≤ power := Nat.succ_pos _
  obtain ⟨rootGroup, rootVector, rootLeft, factorRoot⟩ :=
    rootFlow D d k k power (fun _ => power) hD hd (fun _ _ _ => le_rfl) hp
  let chartPower := max basisPower Cmodel
  let jetPower := max (rootLeft 0) (rootLeft 1)
  obtain ⟨Cgroup, Cvector, Cleft, substitute⟩ :=
    ball_with_root_flow.{u,v,w,z} k d transportPower chartPower rootGroup rootVector jetPower
  refine ⟨Cgroup, Cvector, Cleft, ?_⟩
  intro Cball F hCball
  obtain ⟨K, threshold, hK, pack⟩ := pack F Cball hCball
  obtain ⟨finishThreshold, finish⟩ := substitute K hK
  let Cg := positionBudget F K Cball
  have hCg : 1 ≤ Cg := by
    have hUpper : 0 ≤ F.upper := (F.lower_pos.trans_le F.lower_le_upper).le
    dsimp [Cg, positionBudget]
    linarith [hCball.le, mul_nonneg hUpper (zero_le_one.trans hK),
      div_nonneg (zero_le_one.trans hK) F.lower_pos.le]
  intro ι l L X V E _ _ G J retained root r mstar T₁ ρ edgeConstant N S B hN hGram hInput
  let Pack (i : ι) := BallFlowData (G i) (J i) (B i) (root i) (r i) (mstar i) (T₁ i) (ρ i)
    transportPower basisPower Cmodel Cgrid K Cg
  -- Choose the data only on the filter-large set where the transport hypotheses hold.
  let U : Set ι := {i | Nonempty (Pack i)}
  have hS : Tendsto S l atTop := Real.tendsto_log_atTop.comp hN
  have hU : U ∈ l := by
    filter_upwards [hS.eventually_ge_atTop (max threshold (d : ℝ)), hInput] with i hi hdata
    exact pack (G i) (J i) (retained i) (root i) (r i) (mstar i) Cgrid
      (T₁ i) (ρ i) (edgeConstant i) hi hdata
  let l' : Filter U := comap Subtype.val l
  have hval : Tendsto (Subtype.val : U → ι) l' l := tendsto_comap
  let p (i : U) : Pack i := Classical.choice i.property
  let R : RootData.{a,u,v} U :=
    { group := fun i => L i
      filtrationDegree := k
      dimension := d
      model := fun i => BallFlowData.model (p i)
      basis := fun i => BallFlowData.basis (p i)
      scale := fun i => N i
      radius := fun i => r i
      root := fun i => TransportSpec.position (G i) (root i)
      primeScale := fun i => (G i).T
      vertices := fun i => (B i).card
      positions := fun i j => TransportSpec.position (G i) (root i) /
        BallFlowData.R (p i) ((B i).equivFin.symm j)
      records := fun i => BallFlowData.records (p i)
      trajectory := fun i => BallFlowData.h₀ (p i) }
  have hBounds (i : U) : 1 ≤ S i ∧ (d : ℝ) ≤ S i :=
    ⟨(by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left ..).trans (BallFlowData.large (p i))),
      (le_max_right ..).trans (BallFlowData.large (p i))⟩
  have hPower (i : U) : S i ^ power = S i * (S i ^ transportPower * S i ^ basisPower) := by
    simp only [power, pow_succ', pow_add]
  have hList : ∀ᶠ i in l',
      SpGapsSpec.IsRetainedList Cg (R.scale i) (R.primeScale i) (R.radius i)
        (R.positions i) (R.records i) ∧
      R.scale i / Cg ≤ R.root i ∧ R.root i ≤ Cg * R.scale i ∧
      (logScale R i)⁻¹ * (R.vertices i : ℝ) * (SpGapsSpec.primeCount (R.primeScale i) : ℝ)^2
        ≤ ((R.records i).card : ℝ) := Eventually.of_forall (f := l') fun i =>
    ⟨BallFlowData.list_ok (p i), BallFlowData.root_left (p i),
      BallFlowData.root_right (p i), BallFlowData.density (p i)⟩
  have hPoly : LogPolynomialWith l' R k power R.trajectory := by
    apply Eventually.of_forall
    intro i
    exact center_root_polynomial (G i).basis (R.basis i).basis (hBounds i).1
      (Real.log_le_self (div_pos (G i).Y_pos (G i).windows.length_pos).le)
      (hBounds i).2 (BallFlowData.backward (p i))
      (BallFlowData.h₀_adapted (p i)) (BallFlowData.h₀_height (p i))
  have hErr : ControlledWith l' R (fun _ => power)
      (fun i (e : ↥(R.records i)) => BallFlowData.err (p i) e) := by
    intro C hC j
    obtain ⟨M, hM, jet⟩ := centered_log_jet (k := k) (d := d) j C hC.le
    filter_upwards [(hS.comp hval).eventually_ge_atTop ((d : ℝ) * M)] with i hi e t ht m
    have hs : 0 ≤ S i := zero_le_one.trans (hBounds i).1
    have hr : (1 : ℝ) ≤ r i := by exact_mod_cast BallFlowData.radius_ge (p i)
    have jets := jet (G i).basis (BallFlowData.err (p i) e) (R.root i) (r i)
      (S i ^ transportPower) t (BallFlowData.err_adapted (p i) e e.property) hr
      (BallFlowData.err_height (p i) e e.property) ht (by positivity)
    have hj := log_jet_change (R.basis i).basis (G i).basis
      (by positivity : 0 ≤ M * S i ^ transportPower) (by positivity : 0 ≤ S i ^ basisPower)
      (fun x y => height_le_abs_bound (BallFlowData.backward (p i) x y)) jets m j le_rfl
    refine ⟨hj.1, hj.2.trans ?_⟩
    change (d : ℝ) * (S i ^ basisPower * (M * S i ^ transportPower)) ≤ S i ^ power
    rw [hPower i]
    calc
      _ = ((d : ℝ) * M) * (S i ^ transportPower * S i ^ basisPower) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)
  have hHeight : ∀ᶠ i in l',
      (R.basis i).structureConstantsHeightAtMost (logScale R i ^ power) ∧
      ‖ChartSpec.logCoords (R.basis i).basis (R.trajectory i (R.root i))‖ ≤ logScale R i ^ power := by
    apply Eventually.of_forall
    intro i
    have hs : 0 ≤ S i := zero_le_one.trans (hBounds i).1
    refine ⟨fun x y z => height_mono (BallFlowData.basis_height (p i) x y z)
      (pow_le_pow_right₀ (hBounds i).1 (show basisPower ≤ power by dsimp [power]; omega)), ?_⟩
    apply (pi_norm_le_iff_of_nonneg (pow_nonneg hs _)).2
    intro j
    change |(R.basis i).basis.repr ((L i).log (R.trajectory i (R.root i))) j| ≤ S i ^ power
    rw [hPower i]
    exact (basis_change_bound (R.basis i).basis (G i).basis
      (by positivity) (fun x y => height_le_abs_bound (BallFlowData.backward (p i) x y))
      (BallFlowData.root_bound (p i)) j).trans
        (mul_le_mul_of_nonneg_right (hBounds i).2 (by positivity))
  have hIdentity : ∀ᶠ i in l', ∀ e ∈ R.records i,
      BallFlowData.constant (p i) e ∈ (R.model i).lattice ∧
      ∀ t, R.trajectory i (dilation R i 0 1 e * t) =
        BallFlowData.err (p i) e t * R.trajectory i t * BallFlowData.constant (p i) e := by
    apply Eventually.of_forall
    intro i e he
    simpa only [dilation, sub_zero, one_mul] using BallFlowData.edge_identity (p i) e he
  obtain ⟨Kstar, Vstar, L₀, hControl, hKstar, hEquality⟩ :=
    factorRoot Cg hCg l' R (fun i => BallFlowData.err (p i))
      (fun i => BallFlowData.constant (p i)) rfl rfl (hN.comp hval)
      (Asymptotics.IsLittleO.comp_tendsto hGram hval) hList hPoly hErr hHeight hIdentity
  -- The same root expression applies to every path in the original ball.
  have hWin : 0 < 2 * K := mul_pos (by norm_num) (zero_lt_one.trans_le hK)
  have hFinish : ∀ᶠ i : U in l',
      OnTransportedBall (G i) (J i) (B i) (root i) (T₁ i) (ρ i) (mstar i)
        Cgrid Cgroup Cvector Cleft := by
    filter_upwards [(hS.comp hval).eventually_ge_atTop finishThreshold, hKstar,
      hControl (2 * K) hWin 0, hControl (2 * K) hWin 1, hEquality (2 * K) hWin] with
      i hi hk hj₀ hj₁ he
    let data := p i
    have widen {n : ℕ} (hn : n ≤ chartPower) : S i ^ n ≤ S i ^ chartPower :=
      pow_le_pow_right₀ (hBounds i).1 hn
    refine finish (G i) (J i) (B i) (root i) (T₁ i) (ρ i) (mstar i) Cgrid
      (Kstar i) (Vstar i) (R.trajectory i) (L₀ i) (BallFlowData.R data) (BallFlowData.P data)
      (BallFlowData.κ data) (r i) (R.basis i) (BallFlowData.originalBasis data)
      hi (by exact_mod_cast BallFlowData.radius_ge data)
      (fun x y z => height_mono (BallFlowData.original_height data x y z) (widen (le_max_left ..)))
      (fun x y => height_mono (BallFlowData.forward data x y) (widen (le_max_left ..)))
      (fun x y => height_mono (BallFlowData.original data x y) (widen (le_max_left ..)))
      (fun x y z => height_mono (BallFlowData.structure_height data x y z) (widen (le_max_right ..)))
      hk.1 hk.2.1 hk.2.2.1 hk.2.2.2 he ?_ (BallFlowData.grid_pos data)
      (BallFlowData.grid_bound data) (BallFlowData.root_ratio data) (BallFlowData.vertex_data data)
    intro t ht j n hn
    have enlarge {q : ℕ} (hq : q ≤ jetPower) : S i ^ q ≤ S i ^ jetPower :=
      pow_le_pow_right₀ (hBounds i).1 hq
    interval_cases n
    · exact ⟨(hj₀ () t ht j).1, (hj₀ () t ht j).2.trans (enlarge (le_max_left ..))⟩
    · exact ⟨(hj₁ () t ht j).1, (hj₁ () t ht j).2.trans (enlarge (le_max_right ..))⟩
  have hMap : l'.map (Subtype.val : U → ι) = l :=
    Filter.map_comap_of_mem (by rwa [Subtype.range_coe])
  rw [← hMap]
  exact hFinish

end OrdinaryV89.SpectralFlow

universe v8_closure_bab5acf353f40982_u0 v8_closure_bab5acf353f40982_u1 v8_closure_bab5acf353f40982_u2 v8_closure_bab5acf353f40982_u3 v8_closure_bab5acf353f40982_u4
theorem _root_.«OrdinaryV89».«SpectralFlow».«flow» : _root_.«OrdinaryV89».«SpectralFlowSpec».«flowStatement».{v8_closure_bab5acf353f40982_u0, v8_closure_bab5acf353f40982_u1, v8_closure_bab5acf353f40982_u2, v8_closure_bab5acf353f40982_u3, v8_closure_bab5acf353f40982_u4} :=
  @_root_.«OrdinaryV89».«SpectralFlow».«flow_conditional».{v8_closure_bab5acf353f40982_u0, v8_closure_bab5acf353f40982_u1, v8_closure_bab5acf353f40982_u2, v8_closure_bab5acf353f40982_u3, v8_closure_bab5acf353f40982_u4} (@_root_.«OrdinaryV89».«SpectralRoot».«root_flow».{v8_closure_bab5acf353f40982_u0, v8_closure_bab5acf353f40982_u1, v8_closure_bab5acf353f40982_u2})
