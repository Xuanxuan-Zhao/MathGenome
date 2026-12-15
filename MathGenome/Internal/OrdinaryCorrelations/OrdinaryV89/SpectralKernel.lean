import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernel
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralGroup

open Filter
open scoped BigOperators

namespace OrdinaryV89.SpectralKernel

open LocalUniformity SpInvariantSpec SpInterpolateSpec SpGapsSpec SpKernelSpec
  SpKernelCharacterSpec SpKernelCharacter
open SpKernelEstimates (eventually_logPower_le_scale)

universe w u v

noncomputable section

open private height_mono chart_reference chart_norm_bound chart_defect
  central_payload_of_chart kernel_payload_of_chart CharacterChart.ambientMap
  eventually_scale_div reindexRoot reindexState reindexChart central_payload_mono
  kernel_payload_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernelCharacter

set_option maxHeartbeats 1800000 in
/-- Use the supplied group test on each fixed-dimensional subgroup model.
The chart bounds transfer the test and both alternatives to ambient coordinates. -/
private theorem testInSubgroupCharts
    (groupTest : SpectralGroupSpec.characterGroupStatement.{w,u,v})
    (d k e c : ℕ) (he : e ≤ d) :
    ∃ C : ℕ, 0 < C ∧
    ∀ (D b H : ℕ) (K : ℝ), 1 ≤ D → 1 ≤ K →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
      (U : ι → ℝ) (ref : (i : ι) → ↥(A.retained i)) (Q : ι → ℕ)
      (_chart : (i : ι) → RationalChart (R := R) (A := A) i e (Q i)),
      R.dimension = d → R.filtrationDegree = k → Tendsto R.scale l atTop →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 (logScale R) R.primeScale →
      (∀ᶠ i in l, IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i)
          (R.positions i) (A.center i) (A.sign i) (U i) (A.retained i) ∧
        (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b) ∧
        1 ≤ Q i ∧ (Q i : ℝ) ≤ logScale R i ^ (c * (1 + b)) ∧
        ∀ r ∈ A.retained i, A.latticeConstant i r ∈ intersectionLattice A i) →
      ReferenceBounds l A U b H →
      ∀ᶠ i in l, CentralPayload A U i (ref i)
          (C * (1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D)) (5 * (1 + H)) ∨
        KernelPayload A U i (ref i) (C * (1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D)) K₁ K₂ := by
  classical
  obtain ⟨F, hF, test⟩ := groupTest e k k
  obtain ⟨a, geom⟩ := SpKernelEstimates.heightEnvelope (d ^ 2 + 1) 3
  let g := (⌈F⌉₊ + 1) * (c + 5)
  let C := (a + 2) * (1 + c + g + 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D b H K hD hK
  let p := c * (1 + b) + 2
  let T := 1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D
  let B := g * T
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hbase : 1 + b ≤ T := by dsimp [T]; omega
  have hg : c + 1 ≤ g := by
    exact (show c + 1 ≤ c + 5 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hbudget : c * (1 + b) ≤ B := Nat.mul_le_mul (by omega) hbase
  have hbB : b ≤ B := (show b ≤ T by dsimp [T]; omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hp : 1 ≤ ((p + b : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p + b by dsimp [p]; omega)
  obtain ⟨K₁, K₂, hK₁, hK₂, applyTest⟩ := test D (p + b : ℕ) K (H + 1 : ℕ)
    hD hp hK (by positivity)
  refine ⟨K₁, K₂, hK₁, hK₂, ?_⟩
  intro ι l R A U ref Q chart hd hk hN gram data refs
  subst k
  let S := logScale R
  have large : ∀ᶠ i in l, max 2 ((d ^ 2 + 1 : ℕ) + 2 : ℝ) ≤ S i :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop _
  choose lifts hlifts using fun i (h : ∀ r ∈ A.retained i,
    A.latticeConstant i r ∈ intersectionLattice A i) =>
      chart_lattice_lifts (chart i).toCharacterChart h
  let γ (i : ι) : Record (R.vertices i) → (chart i).model.G :=
    if h : ∀ r ∈ A.retained i, A.latticeConstant i r ∈ intersectionLattice A i then
      lifts i h else fun _ => 1
  have lift_spec (i : ι) (h : ∀ r ∈ A.retained i,
      A.latticeConstant i r ∈ intersectionLattice A i) :
      ∀ r ∈ A.retained i, γ i r ∈ (chart i).space.lattice ∧
        ((chart i).groupMap (γ i r) : (R.group i).G) = A.latticeConstant i r := by
    simpa only [γ, dite_eq_left h] using hlifts i h
  let x (i : ι) := (chart i).retract (W A U i (ref i))
  have transport : ∀ᶠ i in l, Real.sqrt e * R.dimension * Q i ≤ S i ^ p := by
    filter_upwards [large, data] with i hi dat
    have hS : 1 ≤ S i := by linarith [(le_max_left ..).trans hi]
    have hdS : (d : ℝ) ≤ S i := by
      have hh := (le_max_right ..).trans hi
      push_cast at hh
      nlinarith
    have hSqrt : Real.sqrt e ≤ S i := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, (by exact_mod_cast he : (e : ℝ) ≤ d).trans
        (hdS.trans (by nlinarith))⟩
    dsimp only [p]
    rw [pow_add, pow_two, hd, mul_comm (S i ^ _)]
    exact mul_le_mul (mul_le_mul hSqrt hdS (by positivity) (by positivity))
      dat.2.2.2.1 (by positivity) (by positivity)
  have modelData :
      ∀ᶠ i in l,
        IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A.center i) (A.sign i) (U i) (A.retained i) ∧
        (chart i).model.lowerCentral (R.filtrationDegree + 1) = ⊥ ∧
        (∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ S i ^ ((p + b : ℕ) : ℝ) ∧
          ChartSpec.RationalBasis (chart i).basis.basis M) ∧
        CharacterGroupSpec.coordinateNorm (chart i).basis.basis (x i) ≤
          R.scale i ^ ((H + 1 : ℕ) : ℝ) ∧
        ∀ r ∈ A.retained i, γ i r ∈ (chart i).space.lattice ∧
          let y := CharacterGroupSpec.logDefect (R.scale i) (R.positions i) (A.center i)
            (A.sign i) (U i) (x i) (γ i) r
          CharacterGroupSpec.coordinateNorm (chart i).basis.basis y +
            CharacterGroupSpec.coordinateNorm (chart i).basis.basis ⁅x i, y⁆ ≤
              S i ^ ((p + b : ℕ) : ℝ) := by
    filter_upwards [large, data, refs, transport, eventually_logPower_le_scale hN p]
      with i hi dat rb ht hsmall
    obtain ⟨list, _, qpos, qbound, lat⟩ := dat
    have hS : 1 ≤ S i := by linarith [(le_max_left ..).trans hi]
    have refb := rb (ref i)
    refine ⟨list, (chart i).nilpotency, ⟨Q i, qpos, ?_, (chart i).rationalBasis⟩, ?_, ?_⟩
    · rw [Real.rpow_natCast]
      exact qbound.trans (pow_le_pow_right₀ hS (by dsimp [p]; omega))
    · rw [Real.rpow_natCast, pow_succ']
      exact (chart_norm_bound (chart i) _).trans (mul_le_mul (ht.trans hsmall) refb.1
        (norm_nonneg _) ((by positivity : 0 ≤ Real.sqrt e * R.dimension * Q i).trans
          (ht.trans hsmall)))
    · intro r hr
      refine ⟨(lift_spec i lat r hr).1, ?_⟩
      have transfer := chart_defect (U := U) (chart i).toCharacterChart (ref i)
        (lat _ (ref i).property) (γ i) (fun r hr => (lift_spec i lat r hr).2) ⟨r, hr⟩
      dsimp only at transfer
      change CharacterGroupSpec.coordinateNorm (chart i).basis.basis _ +
        CharacterGroupSpec.coordinateNorm (chart i).basis.basis _ ≤ _
      dsimp only [x]
      rw [← transfer.2, ← transfer.1, Real.rpow_natCast, pow_add]
      refine (add_le_add (chart_norm_bound _ _) (chart_norm_bound _ _)).trans ?_
      rw [← mul_add]
      exact mul_le_mul ht (refb.2 ⟨r, hr⟩) (by positivity) (by positivity)
  have branches := applyTest l R.scale R.primeScale R.radius A.center A.sign U
    R.vertices R.positions A.retained (fun i => (chart i).model)
    (fun i => (chart i).space) (fun i => (chart i).basis) x γ hN gram modelData
  have powerBudget :
      F * (1 + ((p + b : ℕ) : ℝ) + SpScaleSpec.a0 D + SpScaleSpec.A1 D) ≤ (B : ℝ) := by
    have hf : F ≤ (⌈F⌉₊ : ℝ) := Nat.le_ceil _
    calc
      _ ≤ ((⌈F⌉₊ : ℝ) + 1) * ((c + 5 : ℝ) * (T : ℝ)) := by
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        dsimp [T, p]
        push_cast
        nlinarith
      _ = _ := by dsimp [B, g]; push_cast; ring
  have liftBudget : 1 + c * (1 + b) + B ≤ C * T := by
    calc
      _ ≤ (1 + c + g) * T := by
        rw [Nat.add_mul, Nat.add_mul, one_mul]
        exact Nat.add_le_add (Nat.add_le_add hT (Nat.mul_le_mul_left _ hbase)) (by rfl)
      _ ≤ _ := Nat.mul_le_mul_right T (by dsimp [C]; nlinarith)
  have geomBudget : a * (1 + B) ≤ C * T := by
    calc
      _ ≤ a * ((1 + g) * T) := by
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_right hT _
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right T (by dsimp [C]; nlinarith)
  have thin := eventually_scale_div (R := R) hN D (U := U)
    (data.mono fun _ h => h.1.2.1.2.2.1)
  filter_upwards [branches, data, refs, large, thin, hN.eventually_ge_atTop 2,
    eventually_logPower_le_scale hN (C * T)] with i branch dat rb hi hu hn hsmall
  let M := ⌈S i ^ B⌉₊
  have hS : 1 ≤ S i := by linarith [(le_max_left ..).trans hi]
  have hdS : (d : ℝ) ≤ S i := by
    have hh := (le_max_right ..).trans hi
    push_cast at hh
    nlinarith
  have hMlo : S i ^ B ≤ (M : ℝ) := Nat.le_ceil _
  have hM : 1 ≤ M := by exact_mod_cast (one_le_pow₀ hS |>.trans hMlo)
  have hMhi : (M : ℝ) ≤ 2 * S i ^ B := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ S i ^ B by positivity)
    have hp : 1 ≤ S i ^ B := one_le_pow₀ hS
    dsimp [M]
    linarith
  have hQ : Q i ≤ M := by
    exact_mod_cast (dat.2.2.2.1.trans ((pow_le_pow_right₀ hS hbudget).trans hMlo))
  have hRat : ChartSpec.RationalBasis (R.basis i).basis M :=
    fun j m n => height_mono ((pow_le_pow_right₀ hS hbB).trans hMlo) (dat.2.1 j m n)
  have hGeo : (GridsSpec.budget (R.dimension ^ 2 + 1) M 3 : ℝ) ≤ S i ^ (C * T) := by
    rw [hd]
    exact (geom (S i) B M (by push_cast at hi ⊢; exact hi) hM hMhi).trans
      (pow_le_pow_right₀ hS geomBudget)
  have hPow : S i ^ (F * (1 + ((p + b : ℕ) : ℝ) + SpScaleSpec.a0 D + SpScaleSpec.A1 D)) ≤
      S i ^ B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hS powerBudget
  let Achart := chart i
  let embed := CharacterChart.ambientMap Achart.toCharacterChart
  have he' : e ≤ R.dimension := hd ▸ he
  rcases branch with ⟨z, hz, close⟩ | ⟨χ, hχ, horiz, rational, direction, defects⟩
  · left
    have lift_ref := chart_reference (U := U) Achart.toCharacterChart (ref i)
      (dat.2.2.2.2 _ (ref i).property)
    have lift_norm := basis_linear_map_norm Achart.basis.basis (R.basis i).basis
      embed.toLinearMap (Q i) (by positivity) Achart.lift_height (x i - z)
    change ‖(R.basis i).basis.equivFun (embed (x i - z))‖ ≤ _ at lift_norm
    rw [map_sub, show embed (x i) = W A U i (ref i) from lift_ref] at lift_norm
    have close' : ‖(R.basis i).basis.equivFun
        (W A U i (ref i) - embed z)‖ ≤ S i ^ (C * T) := by
      calc
        _ ≤ (e : ℝ) * Q i * S i ^ B := lift_norm.trans
          (mul_le_mul_of_nonneg_left ((sup_norm_le_character_norm _ _).trans (close.trans hPow))
            (by positivity))
        _ ≤ S i * S i ^ (c * (1 + b)) * S i ^ B := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul ((by exact_mod_cast he : (e : ℝ) ≤ d).trans hdS)
              dat.2.2.2.1 (by positivity) (by positivity)) (by positivity)
        _ ≤ _ := by
          rw [show S i * S i ^ (c * (1 + b)) * S i ^ B = S i ^ (1 + c * (1 + b) + B)
            by rw [pow_add, pow_add, pow_one]]
          exact pow_le_pow_right₀ hS liftBudget
    have zsize : ‖(R.basis i).basis.equivFun (embed z)‖ ≤
        R.scale i ^ (H + 2) := by
      let w := W A U i (ref i)
      have hn' : 1 ≤ R.scale i := by linarith
      calc
        _ ≤ ‖(R.basis i).basis.equivFun w‖ +
            ‖(R.basis i).basis.equivFun (w - embed z)‖ := by
          conv_lhs => rw [show embed z = w - (w - embed z) by abel, map_sub]
          exact norm_sub_le _ _
        _ ≤ R.scale i ^ H + R.scale i := add_le_add (rb (ref i)).1 (close'.trans hsmall)
        _ ≤ _ := by
          have h₁ := pow_le_pow_right₀ hn' (show H ≤ H + 1 by omega)
          have h₂ : R.scale i ≤ R.scale i ^ (H + 1) := by
            simpa using pow_le_pow_right₀ hn' (show 1 ≤ H + 1 by omega)
          rw [show H + 2 = (H + 1) + 1 by omega, pow_succ]
          nlinarith
    refine central_payload_of_chart Achart (ref i) z hz M (C * T) _ hM he' hQ
      hRat hGeo close' ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hu.1.le)]
    exact (mul_le_mul hu.2 zsize (norm_nonneg _) (by positivity)).trans (by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega))
  · right
    refine kernel_payload_of_chart Achart (ref i) χ hχ horiz M (C * T) K₁ K₂
      hM he' hQ hRat hGeo ?_ direction ?_
    · intro j
      obtain ⟨q, hq, hbq⟩ := rational j
      exact ⟨q, hq, (hbq.trans hPow).trans hMlo⟩
    · intro r
      have tr := chart_defect (U := U) Achart.toCharacterChart (ref i)
        (dat.2.2.2.2 _ (ref i).property) (γ i)
        (fun r hr => (lift_spec i dat.2.2.2.2 r hr).2) r
      change |χ (Achart.retract _)| ≤ _
      rw [tr.1]
      exact defects r r.property

/-- Choose the reference on the full family, then apply the subgroup test
on the finitely many possible dimensions. -/
theorem kernel_character_conditional
    (groupTest : SpectralGroupSpec.characterGroupStatement.{w,u,v}) :
    SpectralKernelSpec.kernelCharacterStatement.{w,u,v} := by
  classical
  intro d k
  obtain ⟨c, _, chartExists⟩ := rationalCharacterChart.{w,u,v} d k
  choose cost costPos dimensionTest using fun e : Fin (d + 1) =>
    testInSubgroupCharts groupTest d k e.val c (by omega)
  let C := 5 + ∑ e, cost e
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D b H K hD hK
  choose first second firstPos secondPos run using fun e => dimensionTest e D b H K hD hK
  let K₁ := 1 + ∑ e, first e
  let K₂ := 1 + ∑ e, second e
  have first_le (e : Fin (d + 1)) : first e ≤ K₁ := by
    have h := Finset.single_le_sum (f := first) (fun j _ => (firstPos j).le) (Finset.mem_univ e)
    dsimp [K₁]
    linarith
  have second_le (e : Fin (d + 1)) : second e ≤ K₂ := by
    have h := Finset.single_le_sum (f := second) (fun j _ => (secondPos j).le) (Finset.mem_univ e)
    dsimp [K₂]
    linarith
  refine ⟨K₁, K₂, (firstPos 0).trans_le (first_le 0), (secondPos 0).trans_le (second_le 0), ?_⟩
  intro ι l R A U hd hk state gram data refs
  let T := 1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D
  have hN := state.1.1
  have lists := data.mono fun _ h => h.1
  have nonempty := retained_eventually_nonempty
    (by norm_num [OrdinaryV89.delta0, OrdinaryV89.rho0] : 0 < OrdinaryV89.delta0) hN gram lists
  let ref (i : ι) : Option ↥(A.retained i) :=
    if h : (A.retained i).Nonempty then some ⟨h.choose, h.choose_spec⟩ else none
  let HasChart (i : ι) (e : Fin (d + 1)) :=
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ logScale R i ^ (c * (1 + b)) ∧
      Nonempty (RationalChart (R := R) (A := A) i e Q)
  have existsChart : ∀ᶠ i in l, ∃ e, HasChart i e := by
    filter_upwards [data, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (max 2 (d + 2 : ℝ))]
      with i h hi
    exact chartExists R A i b hd hk hi h.2.1 h.2.2.1 h.2.2.2
  let dim (i : ι) : Fin (d + 1) := if h : ∃ e, HasChart i e then h.choose else 0
  have chosenChart : ∀ᶠ i in l, HasChart i (dim i) :=
    existsChart.mono fun i h => by simpa only [dim, dite_eq_left h] using h.choose_spec
  let P (i : ι) := ∃ e₀, ref i = some e₀ ∧ CentralPayload A U i e₀ (C * T) (C * (1 + H))
  let Q (i : ι) := ∃ e₀, ref i = some e₀ ∧ KernelPayload A U i e₀ (C * T) K₁ K₂
  have alternatives : ∀ᶠ i in l, P i ∨ Q i := by
    apply eventually_of_fin_partition dim
    intro e
    let J : Set ι := {i | dim i = e ∧ HasChart i e ∧ (A.retained i).Nonempty}
    let f : J → ι := Subtype.val
    let l' := Filter.comap f l
    have hf : Tendsto f l' l := Filter.map_comap_le
    choose height pos bound charts using fun i : J => i.property.2.1
    let R' := reindexRoot R f
    let A' := reindexState A f
    let ref' (i : J) : ↥(A.retained (f i)) := ⟨i.property.2.2.choose, i.property.2.2.choose_spec⟩
    let chart (i : J) := reindexChart f i (charts i).some
    have LatticeData : ∀ᶠ i in l',
        IsCharacterTestList D K (R'.scale i) (R'.primeScale i) (R'.radius i) (R'.positions i)
          (A'.center i) (A'.sign i) ((U ∘ f) i) (A'.retained i) ∧
        (R'.basis i).structureConstantsHeightAtMost (logScale R' i ^ b) ∧
        1 ≤ height i ∧ (height i : ℝ) ≤ logScale R' i ^ (c * (1 + b)) ∧
        ∀ r ∈ A'.retained i, A'.latticeConstant i r ∈ intersectionLattice A' i := by
      filter_upwards [hf.eventually data, hf.eventually state.2.2.2.2.2.2.2] with i hi lat
      exact ⟨hi.1, hi.2.2.1, pos i, bound i, fun r hr => (lat.2.2.2 r hr).1⟩
    have tested := run e l' R' A' (U ∘ f) ref' height chart hd hk (hN.comp hf)
      (gram.comp_tendsto hf) LatticeData (hf.eventually refs)
    have cost_le : cost e ≤ C := by
      have h := Finset.single_le_sum (f := cost) (fun j _ => Nat.zero_le (cost j)) (Finset.mem_univ e)
      dsimp [C]
      omega
    have onChart : ∀ᶠ i in l', P (f i) ∨ Q (f i) := by
      filter_upwards [tested, hf.eventually lists,
        hf.eventually ((Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1)]
        with i test list hS
      have hne : (A.retained (f i)).Nonempty := i.property.2.2
      have href : ref (f i) = some (ref' i) := by simp only [ref, ref', dite_eq_left hne]
      have hPower := Nat.mul_le_mul_right T cost_le
      rcases test with hz | hχ
      · left
        have hH : 5 * (1 + H) ≤ C * (1 + H) :=
          Nat.mul_le_mul_right _ (by dsimp [C]; omega)
        exact ⟨ref' i, href, central_payload_mono hS list.1.2.1.le hPower hH hz⟩
      · right
        have logPos : 0 < Real.log (R.scale (f i)) := Real.log_pos list.1.2.1
        have hU : 0 ≤ U (f i) := (by unfold smallGapCutoff; positivity :
          0 ≤ smallGapCutoff D (R.scale (f i)) / 2).trans list.2.1.2.2.1
        have hr : 0 ≤ R.radius (f i) := zero_le_one.trans list.1.2.2.2.2.1
        exact ⟨ref' i, href, kernel_payload_mono hS hPower (first_le e) (second_le e) hU hr hχ⟩
    have onStratum : ∀ᶠ i in l ⊓ 𝓟 J, P i ∨ Q i := by
      rw [← Filter.subtype_coe_map_comap]
      exact onChart
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_inf_principal.mp onStratum, chosenChart, nonempty] with i hi hc hn hd
    exact hi ⟨hd, hd ▸ hc, hn⟩
  obtain ⟨I, onCentral, onKernel⟩ := eventually_split_disjunction alternatives
  exact ⟨I, ref, onCentral, onKernel⟩

open private descentState_filter_mono stateBounds_filter_mono rationalEntryHeight_mono
  subgroupHeight_mono centralOutcome_mono kernelOutcome_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernel

/-- At the selected scale, assemble the exact flow or the recentered
recurrence on the smaller horizontal kernel. -/
theorem kernel_descent_conditional
    (groupTest : SpectralGroupSpec.characterGroupStatement.{w,u,v}) :
    SpectralKernelSpec.kernelDescentStatement.{w,u,v} := by
  intro d k m f
  obtain ⟨c, wCost, cMono, cPos, _, estimate⟩ := SpKernelEstimates.estimates.{w,u,v} d k m
  obtain ⟨hCost, hPos, character⟩ := kernel_character_conditional groupTest d k
  obtain ⟨zCost, zPos, central⟩ := SpKernelCentral.central.{w,u,v} d k m f
  obtain ⟨rCost, _, restrict⟩ := SpKernelRestriction.kernelRestriction.{w,u,v} d k m
  let payloadCost := hCost * (1 + c 0)
  let directionCost := hCost * (1 + wCost)
  let C j := zCost j * (1 + payloadCost) + rCost j * (1 + c j + payloadCost) +
    rCost 0 + directionCost
  refine ⟨C, fun j => ?_, ?_⟩
  · dsimp only [C]
    have hz : 0 < zCost j * (1 + payloadCost) := Nat.mul_pos (zPos j) (by omega)
    omega
  intro D b H K hD bMono bPos hK
  let total j := 1 + b j + SpScaleSpec.a0 D + SpScaleSpec.A1 D + SpScaleSpec.K0 D
  let q j := c j * (1 + b 0 + SpScaleSpec.K0 D)
  let p := hCost * (1 + q 0 + SpScaleSpec.a0 D + SpScaleSpec.A1 D)
  let HZ := hCost * (1 + wCost * (1 + H))
  have qMono : Monotone q := fun _ _ h => Nat.mul_le_mul_right _ (cMono h)
  have b_le_q : b 0 ≤ q 0 :=
    (show b 0 ≤ 1 + b 0 + SpScaleSpec.K0 D by omega).trans (Nat.le_mul_of_pos_left _ (cPos 0))
  obtain ⟨K₁, K₂, hK₁, hK₂, split⟩ := character D (q 0) (wCost * (1 + H)) K hD hK
  obtain ⟨ρ, hρ, drop⟩ := restrict K K₁ K₂ hK hK₁ hK₂
  refine ⟨ρ, K₁, K₂, hρ, hK₁, hK₂, ?_⟩
  intro ι l R A U hd hk hf state bounds gram records
  have testList := records.mono fun _ h => h.1
  have selected : IsSelected l A D U :=
    ⟨K, testList.mono fun _ h => ⟨h.2.1, fun e => h.2.2.2 e e.property⟩⟩
  obtain ⟨correction, direction⟩ := estimate l R A D H U b hd hk state selected bounds bPos
  have references : ReferenceBounds l A U (q 0) (wCost * (1 + H)) :=
    direction.mono fun _ h e => ⟨h.1 e, h.2 e⟩
  have rationalData : ∀ᶠ i in l,
      IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
        (A.center i) (A.sign i) (U i) (A.retained i) ∧
      (∃ e, HasLieDimension R i (A.subgroup i) (e + 1)) ∧
      (R.basis i).structureConstantsHeightAtMost (logScale R i ^ q 0) ∧
      (R.basis i).subgroupHeightAtMost (A.subgroup i) (logScale R i ^ q 0) := by
    filter_upwards [records, bounds.2.2.2,
      (Real.tendsto_log_atTop.comp state.1.1).eventually_ge_atTop 1] with i rec ht hS
    have grow := pow_le_pow_right₀ hS b_le_q
    exact ⟨rec.1, rec.2, fun j a n => rationalEntryHeight_mono (ht.1 j a n) grow,
      subgroupHeight_mono ht.2.1 grow⟩
  obtain ⟨I, ref, z, χ⟩ := split l R A U hd hk state gram rationalData references
  have onZ : l ⊓ 𝓟 I ≤ l := inf_le_left
  have onχ : l ⊓ 𝓟 Iᶜ ≤ l := inf_le_left
  have zOutcome := central (l ⊓ 𝓟 I) R A D p H HZ U b ref hd hk hf
    (descentState_filter_mono onZ state)
    (by obtain ⟨K', h⟩ := selected; exact ⟨K', h.filter_mono onZ⟩)
    (stateBounds_filter_mono onZ bounds) bMono bPos z
  have χOutcome := drop (l ⊓ 𝓟 Iᶜ) R A U D H p b q hd hk bMono qMono
    (descentState_filter_mono onχ state) (stateBounds_filter_mono onχ bounds)
    (testList.filter_mono onχ) (fun C hC j => (correction C hC j).filter_mono onχ)
    (χ.mono fun _ ⟨e, _, he⟩ => ⟨e, he⟩)
  have qBound j : q j ≤ c j * total j := by
    apply Nat.mul_le_mul_left
    have := bMono (Nat.zero_le j)
    dsimp [total]
    omega
  have pBound j : p ≤ payloadCost * total j := by
    calc
      p = hCost * ((1 + SpScaleSpec.a0 D + SpScaleSpec.A1 D) + q 0) := by dsimp [p]; ring
      _ ≤ hCost * (total j + c 0 * total j) := by
        apply Nat.mul_le_mul_left
        have hq0 : q 0 ≤ c 0 * total j := by
          apply Nat.mul_le_mul_left
          have := bMono (Nat.zero_le j)
          dsimp [total]
          omega
        exact Nat.add_le_add (by dsimp [total]; omega) hq0
      _ = _ := by dsimp [payloadCost]; ring
  have zBound j : zCost j * (1 + p + b j + SpScaleSpec.K0 D) ≤ C j * total j := by
    calc
      _ ≤ zCost j * (total j + payloadCost * total j) := by
        apply Nat.mul_le_mul_left
        have hp := pBound j
        dsimp [total] at hp ⊢
        omega
      _ = zCost j * (1 + payloadCost) * total j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have χBound j : rCost j * (1 + b j + q j + p) ≤ C j * total j := by
    calc
      _ ≤ rCost j * (total j + c j * total j + payloadCost * total j) := by
        apply Nat.mul_le_mul_left
        exact Nat.add_le_add (Nat.add_le_add (by dsimp [total]; omega) (qBound j)) (pBound j)
      _ = rCost j * (1 + c j + payloadCost) * total j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have zSize : HZ ≤ C 0 * (1 + H) := by
    calc
      _ ≤ hCost * ((1 + H) + wCost * (1 + H)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) _)
      _ = directionCost * (1 + H) := by dsimp [directionCost]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
  have rSize : rCost 0 ≤ C 0 := by dsimp [C]; omega
  exact ⟨I, centralOutcome_mono (state.1.1.mono_left onZ) zBound zSize zOutcome,
    kernelOutcome_mono (state.1.1.mono_left onχ) χBound
      (Nat.mul_le_mul_right _ rSize) (Nat.mul_le_mul_right _ rSize) χOutcome⟩


/-- The subgroup alternative uses the group test at the adopted width. -/
theorem kernel_character : SpectralKernelSpec.kernelCharacterStatement.{w,u,v} :=
  kernel_character_conditional SpectralGroup.character_group

/-- A descent step with the adopted fixed-width group test. -/
theorem kernel_descent : SpectralKernelSpec.kernelDescentStatement.{w,u,v} :=
  kernel_descent_conditional SpectralGroup.character_group

end

end OrdinaryV89.SpectralKernel
