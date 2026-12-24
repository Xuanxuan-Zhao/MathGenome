import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiAccessLimit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnRepellers
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnLayers
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.RbLocal
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec (S UnitPhase)
local notation "A" => DiskSpec.A
local notation "disk" => DiskSpec.disk
local notation "UnivalentOn" => DiskSpec.UnivalentOn
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "sphereSphericalDeriv" => DiskSpec.sphereSphericalDeriv
open RatdefsSpec (Rat)
local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "juliaSet" => DynSpec.juliaSet
local notation "forwardOrbit" => DynSpec.forwardOrbit
open LeveldefsSpec (HasZeroSphericalLength)
local notation "IsLevelComplement" => LeveldefsSpec.IsLevelComplement
local notation "levelDomain" => LeveldefsSpec.levelDomain
local notation "levelRadius" => LeveldefsSpec.levelRadius
open HistorySpec LimitSpec
local notation "historyRadius" => HistorySpec.historyRadius
local notation "historyWidth" => HistorySpec.historyWidth
open HiLiftsSpec (HasDiskBounds)

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private null_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnRepellers
open private boundary_eq_infDist boundary_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalDist_le_half_pi exists_rotation_center physicalChart_holomorphic
  physicalChart_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private iterate_mem_of_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
open private chart_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

attribute [local instance] sphericalSpace

private theorem length_cover {H : Set S} (hH : RepellerCodesSpec.SphericalLengthZero H) :
    HasZeroSphericalLength H := by
  have hz := null_iff.mp hH
  rw [Measure.hausdorffMeasure_apply] at hz
  intro ε hε
  have hi := (le_iSup (fun r : ℝ≥0∞ => ⨆ (_ : 0 < r), ⨅ (t : ℕ → Set S)
    (_ : H ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
    ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ)) ε)
  have hj : (⨅ (t : ℕ → Set S) (_ : H ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ ε),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (1 : ℝ)) < ε :=
    lt_of_le_of_lt ((le_iSup (fun _ : 0 < ε => _) hε).trans (hi.trans_eq hz)) hε
  obtain ⟨U, hU⟩ := iInf_lt_iff.mp hj
  obtain ⟨hc, hU⟩ := iInf_lt_iff.mp hU
  obtain ⟨hd, hsum⟩ := iInf_lt_iff.mp hU
  have hed (s : Set S) : ENNReal.ofReal (DiskSpec.sphericalDiam s) ≤ Metric.ediam s := by
    by_cases ht : Metric.ediam s = ⊤
    · simp [ht]
    rw [← ENNReal.ofReal_toReal ht]
    apply ENNReal.ofReal_le_ofReal
    by_cases hn : s.Nonempty
    · obtain ⟨p, hp⟩ := hn
      unfold DiskSpec.sphericalDiam
      refine csSup_le ?_ ?_
      · exact ⟨_, p, hp, p, hp, rfl⟩
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        calc
          _ = dist x y := (sphericalSpace_dist x y).symm
          _ ≤ _ := Metric.dist_le_diam_of_mem' ht hx hy
    · simp [Set.not_nonempty_iff_eq_empty.mp hn, DiskSpec.sphericalDiam]
  refine ⟨U, hc, fun n => (hed _).trans (hd n), hsum.trans_le' ?_⟩
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : (U n).Nonempty
  · simpa [hn] using hed (U n)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simpa using hed (∅ : Set S)

private theorem orbit_history {d : ℕ} (f : Rat d) {z : S} (hz : z ∈ juliaSet f)
    {H : Set S} (hH : IsLevelComplement f H) {N : ℕ} (hN : ratIterate f N z ∉ H) :
    ∃ h : BackwardHistory f (levelDomain f H) N,
      ∀ i, h.mark i = ratIterate f (N - i.val) z := by
  obtain ⟨hth, hlevels, _⟩ := levelLayers f H hH
  have hadd (i j : ℕ) : ratIterate f i (ratIterate f j z) = ratIterate f (i + j) z :=
    (iterate_add_apply f.val i j z).symm
  refine ⟨{
    degree_ge_two := hH.1
    system := ⟨antitone_nat_of_succ_le fun i => (hlevels i).2.2.1, ?_, hth⟩
    mark := fun i => ratIterate f (N - i.val) z
    mem_level := ?_
    terminal_mem_julia := ?_
    step := ?_ }, fun i => rfl⟩
  · intro i
    ext x
    simp [LeveldefsSpec.levelDomain, RatdefsSpec.ratIterate]
  · intro i
    change ratIterate f i.val (ratIterate f (N - i.val) z) ∉ H
    rwa [hadd, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  · change ratIterate f N z ∈ juliaSet f
    exact (iterate_mem_of_preimage (juliaSet_preimage f) N z).mpr hz
  · intro i
    rw [hadd]
    congr 2
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega

private theorem radius_bound {U : Set S} {l : ℝ} (hl : 0 < l)
    (hU : Uᶜ.Nonempty) (hcmp : ∀ x ∈ U, l * CoverdefsSpec.coveringRadius U x ≤
      CoverdefsSpec.boundaryDistance U x) :
    ∀ x, CoverdefsSpec.coveringRadius U x ≤ Real.pi / (2 * l) := by
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨q, hq⟩ := hU
    have hb := Metric.infDist_le_dist_of_mem (x := x) hq
    rw [← boundary_eq_infDist, sphericalSpace_dist] at hb
    rw [show Real.pi / (2 * l) = (Real.pi / 2) / l by ring, le_div_iff₀ hl, mul_comm]
    exact (hcmp x hx).trans (hb.trans (sphericalDist_le_half_pi _ _))
  · have hz : CoverdefsSpec.coveringRadius U x = 0 := by
      unfold CoverdefsSpec.coveringRadius
      split
      · rename_i h
        exact (hx h.choose_spec.1).elim
      · rfl
    rw [hz]
    positivity

private theorem chart_holomorphic (c : SphereCoordinate) (u : UnitPhase)
    (x : S) {a : ℝ} (ha : 0 < a) :
    GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (A c u x a) :=
  ⟨isOpen_univ, fun Z _ => physicalChart_holomorphic c u x a ha Z⟩

private theorem chart_derivative (c : SphereCoordinate) (u : UnitPhase)
    (x : S) (hx : x ∈ (sphereCoordinate c).source) {a : ℝ} (ha : 0 < a) (Z : ℂ) :
    DiskSpec.planeSphericalDeriv (A c u x a) Z = a / (1 + a ^ 2 * ‖Z‖ ^ 2) := by
  let P := A c u x a
  have hd := D12Complex.Marty.stereographic_differential P Z
    (physicalChart_holomorphic c u x a ha Z)
  have hcurve : HasDerivAt (fun t : ℝ => Z + t • (1 : ℂ)) (1 : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add Z
  have hd' : HasFDerivAt (D12Complex.Chordal.stereographic ∘ P)
      (fderiv ℝ (D12Complex.Chordal.stereographic ∘ P) Z) (Z + (0 : ℝ) • (1 : ℂ)) := by
    simpa only [zero_smul, add_zero] using hd.1.hasFDerivAt
  have hh := hd'.comp_hasDerivAt 0 hcurve
  obtain ⟨W, hW, hn⟩ := physicalChart_lineElement c u x hx a ha Z 1
  change HasDerivAt (fun t : ℝ => D12Complex.Chordal.stereographic (P (Z + t • (1 : ℂ)))) _ 0 at hh
  have hv := hd.2 (1 : ℂ)
  rw [hh.unique hW] at hv
  simp only [norm_one, mul_one] at hv hn
  change ‖W‖ = 2 * DiskSpec.planeSphericalDeriv P Z at hv
  change DiskSpec.planeSphericalDeriv P Z = _
  linarith

open GermSpec (Holomorphic derivativeNorm)
open D12Complex.Mobius (mobiusMap inverseCoefficients regular_inverseCoefficients
  mobiusMap_holomorphic mobiusMap_inverse)
open D12Complex.Chordal (chordal)

private theorem arctan_lower {w B : ℝ} (hw : 0 < w) (hwB : w ≤ B) :
    w / (1 + B ^ 2) ≤ Real.arctan w := by
  have hb : 0 < B := hw.trans_le hwB
  have hp : 0 < 1 + w ^ 2 := by positivity
  have hs : Real.sqrt (1 + w ^ 2) ≤ 1 + B ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hwB) (show 0 ≤ B + w by positivity),
      sq_nonneg (B ^ 2)]
  calc
    w / (1 + B ^ 2) ≤ w / Real.sqrt (1 + w ^ 2) :=
      div_le_div_of_nonneg_left hw.le (Real.sqrt_pos.mpr hp) hs
    _ = Real.sin (Real.arctan w) := (Real.sin_arctan _).symm
    _ ≤ Real.arctan w := Real.sin_le (Real.arctan_nonneg.mpr hw.le)

private theorem normalized_on_disk
    {z x : S} {cs ct : SphereCoordinate} {us ut : UnitPhase}
    (hz : z ∈ (sphereCoordinate cs).source) (hx : x ∈ (sphereCoordinate ct).source)
    {ρ w κ c C M B r : ℝ} (hρ : 0 < ρ) (hw : 0 < w) (hwB : w ≤ B)
    (hM : 1 ≤ M) (hr : 0 < r) (hrκ : r ≤ κ)
    (hrB : r ≤ 1 / (Real.pi * M * (1 + B ^ 2)))
    {g : S → S} (hg : g z = x)
    (hgu : DiskSpec.SphereUnivalentOn (sphericalDisk z (κ * ρ)) g)
    (hwidth : w = ρ * sphereSphericalDeriv g z)
    (hbds : HasDiskBounds g z x ρ w κ c C M) :
    ∃ F : ℂ → ℂ, UnivalentOn (disk 0 r) F ∧ F 0 = 0 ∧ ‖deriv F 0‖ = 1 ∧
      EqOn (A ct ut x w ∘ F) (g ∘ A cs us z ρ) (disk 0 r) ∧
      ∀ Z ∈ disk 0 r, ‖F Z‖ ≤ 1 := by
  let D := disk 0 r
  let P := A cs us z ρ
  let Q := A ct ut x w
  let G := g ∘ P
  have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self hr
  have hκ := hr.trans_le hrκ
  have hm : MapsTo P D (sphericalDisk z (κ * ρ)) := by
    intro Z hZ
    change sphericalDist z (A cs us z ρ Z) < κ * ρ
    change dist Z 0 < r at hZ
    rw [dist_zero_right] at hZ
    rw [physicalChart_dist cs us z hz ρ hρ]
    exact (Real.arctan_le_self (by positivity)).trans_lt
      (by nlinarith [mul_lt_mul_of_pos_left (hZ.trans_le hrκ) hρ])
  have hp : Holomorphic (M := .plane) (N := .sphere) D P :=
    ⟨Metric.isOpen_ball, fun Z _ => (chart_holomorphic cs us z hρ).2 Z (mem_univ _)⟩
  have hG : Holomorphic (M := .plane) (N := .sphere) D G :=
    Germs.holomorphic_comp hp hgu.1 hm
  have hp0 : P 0 = z := by
    simpa [P, DiskSpec.A] using rotationAt_center cs us z hz
  have hg0 : G 0 = x := by simpa [G, hp0] using hg
  have hB : ∀ Z ∈ D, DiskSpec.planeSphericalDeriv G Z ≤ M * w := by
    intro Z hZ
    have hc := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere) hp hgu.1 hm hZ
    change DiskSpec.planeSphericalDeriv G Z =
      sphereSphericalDeriv g (P Z) * DiskSpec.planeSphericalDeriv P Z at hc
    have hz' := hm h0
    rw [hp0] at hz'
    obtain ⟨hpos, hrat⟩ := hbds.1 (P Z) (hm hZ) z hz'
    have hle := (div_le_iff₀ hpos).mp hrat
    have hh := chart_derivative cs us z hz hρ Z
    change DiskSpec.planeSphericalDeriv P Z = _ at hh
    rw [hc, hh, hwidth]
    calc
      _ ≤ (M * sphereSphericalDeriv g z) * (ρ / (1 + ρ ^ 2 * ‖Z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (M * sphereSphericalDeriv g z) * ρ :=
        mul_le_mul_of_nonneg_left (div_le_self hρ.le (le_add_of_nonneg_right (by positivity))) (mul_nonneg (by linarith) hpos.le)
      _ = _ := by ring
  have himage : MapsTo G D (Q '' Metric.ball 0 1) := by
    intro Z hZ
    have hch := D12Complex.Marty.chordal_le_of_sphericalDeriv_le
      (convex_ball (0 : ℂ) r) hG.2 (show 0 ≤ M * w by positivity) hB hZ h0
    rw [hg0, dist_zero_right] at hch
    have hdist := (sphericalChordalBounds (G Z) x).2.1.trans hch
    have hd : sphericalDist x (G Z) ≤ Real.pi / 2 * (M * w * ‖Z‖) := by
      rw [show sphericalDist x (G Z) = sphericalDist (G Z) x from congrArg Real.arcsin (D12Complex.Chordal.chordal_comm _ _)]
      have hh := mul_le_mul_of_nonneg_left hdist (show 0 ≤ Real.pi / 2 by positivity)
      have he : Real.pi / 2 * (2 / Real.pi * sphericalDist (G Z) x) =
          sphericalDist (G Z) x := by field_simp
      rwa [he] at hh
    have hZr : ‖Z‖ < r := by simpa [D, DiskSpec.disk, Metric.mem_ball] using hZ
    have ht : Real.pi / 2 * (M * w * ‖Z‖) < w / (1 + B ^ 2) := by
      have hh := (le_div_iff₀ (show 0 < Real.pi * M * (1 + B ^ 2) by positivity)).mp hrB
      have hh' := mul_lt_mul_of_pos_right hZr
        (show 0 < Real.pi * M * (1 + B ^ 2) by positivity)
      apply (lt_div_iff₀ (show 0 < 1 + B ^ 2 by positivity)).mpr
      nlinarith [mul_lt_mul_of_pos_left (hh'.trans_le hh) hw]
    have he := physicalChart_disk ct ut x hx w hw (Real.arctan w)
      (Real.arctan_pos.mpr hw).le (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan, div_self hw.ne'] at he
    change G Z ∈ A ct ut x w '' DiskSpec.disk 0 1
    rw [he]
    exact hd.trans_lt (ht.trans_le (arctan_lower hw hwB))
  obtain ⟨R, hR, hrot⟩ := rotationAt_mobius ct ut x
  let J := mobiusMap (inverseCoefficients R) ∘ G
  let F : ℂ → ℂ := fun Z => (w : ℂ)⁻¹ * (D12Complex.finiteCoordinate (J Z))
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hparam (Z : ℂ) (hZ : Z ∈ D) :
      ∃ Y ∈ Metric.ball (0 : ℂ) 1, F Z = Y ∧ Q Y = G Z := by
    obtain ⟨Y, hY, hYZ⟩ := himage hZ
    have he : J Z = DiskSpec.sphereFinite ((w : ℂ) * Y) := by
      simp only [J, comp_apply, ← hYZ, Q, DiskSpec.A, hrot]
      exact (mobiusMap_inverse R hR).1 _
    refine ⟨Y, hY, ?_, hYZ⟩
    change (w : ℂ)⁻¹ * D12Complex.finiteCoordinate (J Z) = Y
    rw [he]
    change (w : ℂ)⁻¹ * ((w : ℂ) * Y) = Y
    rw [← mul_assoc, inv_mul_cancel₀ hwc, one_mul]
  have heq : EqOn (Q ∘ F) G D := by
    intro Z hZ
    obtain ⟨Y, -, hFY, hYZ⟩ := hparam Z hZ
    simpa only [comp_apply, hFY] using hYZ
  have hJ : Holomorphic (M := .plane) (N := .sphere) D J :=
    Germs.holomorphic_comp hG (mobiusMap_holomorphic _ (regular_inverseCoefficients R hR))
      (fun _ _ => mem_univ _)
  have hF : DiskSpec.HolomorphicOn D F := by
    refine ⟨Metric.isOpen_ball, fun Z hZ => ?_⟩
    have hfin : J Z ≠ DiskSpec.sphereInfty := by
      obtain ⟨Y, -, hFY, hYZ⟩ := hparam Z hZ
      simp only [J, comp_apply, ← hYZ, Q, DiskSpec.A, hrot]
      rw [(mobiusMap_inverse R hR).1]
      exact OnePoint.coe_ne_infty _
    exact ((D12Complex.planeSphereHolomorphicAt_iff_chart J Z .finite hfin).mp
      (hJ.2 Z hZ)).2.differentiableAt.const_mul _
  have hF0 : F 0 = 0 := by
    apply physicalChart_injective ct ut x w hw
    simpa [Q, DiskSpec.A, rotationAt_center ct ut x hx, hg0] using heq h0
  have hFcomp : Holomorphic (M := .plane) (N := .sphere) D (Q ∘ F) :=
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere) hF (chart_holomorphic ct ut x hw) (fun _ _ => mem_univ _)
  have hderEq : DiskSpec.planeSphericalDeriv (Q ∘ F) 0 = DiskSpec.planeSphericalDeriv G 0 := by
    apply tendsto_nhds_unique
      (Germs.derivative_norm_distance_limit hFcomp h0)
    apply (Germs.derivative_norm_distance_limit hG h0).congr'
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h0)] with Z hZ
    rw [heq hZ, heq h0]
  have har := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere) hp hgu.1 hm h0
  have haw := Germs.derivative_norm_comp
    (show Holomorphic (M := .plane) (N := .plane) D F from hF)
    (chart_holomorphic ct ut x hw) (fun _ _ => mem_univ _) h0
  change DiskSpec.planeSphericalDeriv G 0 =
    sphereSphericalDeriv g (P 0) * DiskSpec.planeSphericalDeriv P 0 at har
  change DiskSpec.planeSphericalDeriv (Q ∘ F) 0 =
    DiskSpec.planeSphericalDeriv Q (F 0) * ‖deriv F 0‖ at haw
  rw [hp0, chart_derivative cs us z hz hρ] at har
  rw [hF0, chart_derivative ct ut x hx hw] at haw
  simp at har haw
  have hfder : ‖deriv F 0‖ = 1 := by
    rw [haw, har, mul_comm (sphereSphericalDeriv g z), ← hwidth] at hderEq
    nlinarith
  refine ⟨F, ⟨hF, ?_⟩, hF0, hfder, heq, ?_⟩
  · intro a ha b hb hab
    apply physicalChart_injective cs us z ρ hρ
    apply hgu.2 (hm ha) (hm hb)
    change G a = G b
    rw [← heq ha, ← heq hb]
    exact congrArg Q hab
  · intro Z hZ
    obtain ⟨Y, hY, hFY, -⟩ := hparam Z hZ
    rw [hFY]
    exact le_of_lt (by simpa [Metric.mem_ball] using hY)

private theorem normalized_limit {r : ℝ} (hr : 0 < r) (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, UnivalentOn (disk 0 r) (F n) ∧ F n 0 = 0 ∧ ‖deriv (F n) 0‖ = 1 ∧
      ∀ Z ∈ disk 0 r, ‖F n Z‖ ≤ 1) :
    ∃ (σ : ℕ → ℕ) (T : ℂ → ℂ), StrictMono σ ∧
      LimitSpec.TendstoLocallyUniformlyOn ordinaryFilter dist (fun _ => disk 0 r)
        (F ∘ σ) (disk 0 r) T ∧
      UnivalentOn (disk 0 r) T ∧ T 0 = 0 ∧ ‖deriv T 0‖ = 1 := by
  let D := disk 0 r
  have hopen : IsOpen D := Metric.isOpen_ball
  have hD0 : (0 : ℂ) ∈ D := Metric.mem_ball_self hr
  have hhol : ∀ f ∈ range F, DiskSpec.HolomorphicOn D f := by
    rintro _ ⟨n, rfl⟩
    exact (hF n).1.1
  have hb : _root_.Specs.D12Complex.Ch11.HolomorphicCompactness.LocallyBounded_value D (range F) := by
    intro K _ hK
    refine ⟨1, zero_le_one, ?_⟩
    rintro _ ⟨n, rfl⟩ Z hZ
    exact (hF n).2.2.2 Z (hK hZ)
  obtain ⟨σ, T, hσ, hT, hconv⟩ :=
    ((D12Complex.Ch11.Montel.locallyBounded_iff_finiteNormal D (range F) hopen hhol).mp hb)
      F (mem_range_self)
  have hconv' : LimitSpec.TendstoLocallyUniformlyOn ordinaryFilter dist (fun _ => D)
      (F ∘ σ) D T := by
    refine ⟨fun K _ hK => Eventually.of_forall fun _ => hK, ?_⟩
    intro K hK hKD ε hε
    have he := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mp hconv K hKD hK
    exact ((Metric.tendstoUniformlyOn_iff.mp he) ε hε).mono
      fun _ hn x hx => by rw [dist_comm]; exact hn x hx
  have hval : T 0 = 0 :=
    (tendsto_nhds_unique (hconv.tendsto_at hD0)
      (show Tendsto (fun n => F (σ n) 0) atTop (𝓝 0) by
        simpa only [(hF _).2.1] using tendsto_const_nhds))
  have hder := (hconv.deriv (Eventually.of_forall fun n z hz => ((hF (σ n)).1.1.2 z hz).differentiableWithinAt) hopen).tendsto_at hD0
  have hnorm : ‖deriv T 0‖ = 1 := by
    have hc := continuous_norm.continuousAt.tendsto.comp hder
    exact (tendsto_nhds_unique hc
      (show Tendsto (fun n => ‖deriv (F (σ n)) 0‖) atTop (𝓝 1) by
        simpa only [(hF _).2.2.1] using tendsto_const_nhds))
  have hhc : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
      ordinaryFilter (fun _ => D) (F ∘ σ) D T :=
    ⟨hopen, Eventually.of_forall fun n => (hF (σ n)).1.1, hconv'⟩
  refine ⟨σ, T, hσ, hconv', ⟨hT, ?_⟩, hval, hnorm⟩
  let : ordinaryFilter.NeBot := inferInstanceAs ((atTop : Filter ℕ).NeBot)
  rcases injectiveOrConstantLimit hhc (convex_ball (0 : ℂ) r).isPreconnected
    (Eventually.of_forall fun n => (hF (σ n)).1.2) with hinj | ⟨v, hv⟩
  · exact hinj
  · have he : T =ᶠ[𝓝 0] fun _ => v :=
      (hopen.eventually_mem hD0).mono fun x hx => hv hx
    have hzero : deriv T 0 = 0 := by simpa using he.deriv_eq
    rw [hzero, norm_zero] at hnorm
    exact (zero_ne_one hnorm).elim


theorem historyAccessLimit : HiAccessLimitSpec.historyAccessLimit_type := by
  intro d f hd z hz hsep
  obtain ⟨δ, hδ, hsep⟩ := hsep
  have hJulia n := (iterate_mem_of_preimage (juliaSet_preimage f) n z).mpr hz
  have hJc := (juliaSet_closed f).isCompact
  obtain ⟨p, hp, τ, hτ, hτp⟩ := hJc.tendsto_subseq
    (x := fun n => ratIterate f (n + 1) z) (fun n => hJulia (n + 1))
  obtain ⟨H, hHne, hHc, hHJ, hHperfect, hHlength, hHinv, _, hHmiss, _, _⟩ :=
    Geometry.EnRepellers.enRepellers f hd ∅ isCompact_empty (empty_ssubset.mpr ⟨z, hz⟩)
      (by simp [MapsTo]) {p} (finite_singleton p)
  have hmiss := hHmiss p (mem_singleton p)
  have hpH : p ∉ H := fun hpH =>
    Set.disjoint_left.mp hmiss hpH (show p ∈ forwardOrbit f p from ⟨0, rfl⟩)
  have hH : IsLevelComplement f H := by
    refine ⟨hd, hHne, hHJ, hHperfect, ?_, length_cover hHlength⟩
    simpa only [RatdefsSpec.ratIterate, Function.iterate_one] using hHinv
  obtain ⟨hth, hlevels, hanti, hdec, _⟩ := levelLayers f H hH
  obtain ⟨cs, us, hcs, _⟩ := exists_rotation_center z
  obtain ⟨ct, ut, hct, _⟩ := exists_rotation_center p
  have hctOpen : IsOpen (sphereCoordinate ct).source := chart_open (M := .sphere) ct
  have hbase : (levelDomain f H 0)ᶜ = H := by ext x; simp [LeveldefsSpec.levelDomain, RatdefsSpec.ratIterate]
  have hUn : (levelDomain f H 0)ᶜ.Nonempty := hbase.symm ▸ hHne
  have hVp : p ∈ levelDomain f H 0 := by simpa [LeveldefsSpec.levelDomain, RatdefsSpec.ratIterate] using hpH
  let ν := CoverdefsSpec.boundaryDistance (levelDomain f H 0) p
  have hν : 0 < ν := boundary_pos (hlevels 0).1 hUn hVp
  have hmem :
      ∀ᶠ n in atTop, ratIterate f (τ n + 1) z ∈ levelDomain f H 0 ∧
        ratIterate f (τ n + 1) z ∈ (sphereCoordinate ct).source ∧
        dist (ratIterate f (τ n + 1) z) p < ν / 2 := by
    exact hτp.eventually (inter_mem ((hlevels 0).1.mem_nhds hVp)
      (inter_mem (hctOpen.mem_nhds hct) (Metric.ball_mem_nhds p (half_pos hν))))
  obtain ⟨k, hk⟩ := eventually_atTop.mp hmem
  let N : ℕ → ℕ := fun n => τ (n + k) + 1
  have hN : StrictMono N := fun a b hab => Nat.succ_lt_succ (hτ (Nat.add_lt_add_right hab _))
  have hNp : Tendsto (fun n => ratIterate f (N n) z) ordinaryFilter (𝓝 p) :=
    hτp.comp (tendsto_add_atTop_nat k)
  have hmarks (n : ℕ) := hk (n + k) (Nat.le_add_left _ _)
  have hnot (n : ℕ) : ratIterate f (N n) z ∉ H := by
    simpa [N, LeveldefsSpec.levelDomain, RatdefsSpec.ratIterate] using (hmarks n).1
  choose h hh using fun n => orbit_history f hz hH (hnot n)
  have hzero (n : ℕ) : (h n).mark 0 = ratIterate f (N n) z := by simp [hh]
  have hlast (n : ℕ) : (h n).mark (Fin.last (N n)) = z := by simp [hh, RatdefsSpec.ratIterate]
  have hth' := hth
  obtain ⟨_, a, b₀, ha, hb₀, hcmp⟩ := hth'
  let B := Real.pi / (2 * a)
  have hB : 0 < B := by positivity
  have hbd (n : ℕ) (x : S) : levelRadius f H n x ≤ B :=
    (hanti x (Nat.zero_le n)).trans
      (radius_bound ha hUn (fun y hy => (hcmp _ (mem_range_self 0)).2 y hy |>.1) x)
  let ε := δ / B
  have hε : 0 < ε := div_pos hδ hB
  have hclear (n : ℕ) :
      HasHistoryClearance (h n) 1 ε (fun _ => 0) (fun _ => ⟨B, hB⟩) := by
    refine ⟨one_pos, hε, ?_⟩
    intro i _ c
    refine ⟨fun hbad => by simp at hbad, fun _ => ⟨?_, hbd i.val c.val⟩⟩
    rw [hh, show ε * B = δ from div_mul_cancel₀ δ hB.ne']
    exact hsep _ _ c.property
  obtain ⟨β, κ, a₀, c, C, M, L, hβ, hκ, ha₀, hc, hC, hM, hL, hlocal⟩ :=
    historyLocalEstimates f (range (levelDomain f H)) hth 1 ε one_pos hε
  let ρ := fun n => historyRadius (h n) (Fin.last (N n))
  let w := fun n => historyWidth (h n) (Fin.last (N n))
  have hdata (n : ℕ) := hlocal (h n) Subset.rfl _ _ (hclear n)
  have hwpos (n : ℕ) : 0 < w n := (hdata n).1 _
  have hwle (n : ℕ) : w n ≤ historyRadius (h n) 0 := by
    rw [← historyWidth_zero]
    exact (Fin.antitone_iff_succ_le.mpr fun i =>
      (div_le_one ((hdata n).1 i.castSucc)).mp ((hdata n).2.2.1 i).2) (Fin.zero_le _)
  have hRle (n : ℕ) : historyRadius (h n) 0 ≤ B := hbd 0 _
  have hRlow (n : ℕ) : ν / (2 * b₀) ≤ historyRadius (h n) 0 := by
    have hx := (h n).mem_level 0
    have hc := ((hcmp _ (mem_range_self 0)).2 _ hx).2
    have ht := Metric.infDist_le_infDist_add_dist
      (s := (levelDomain f H 0)ᶜ) (x := p) (y := (h n).mark 0)
    rw [← boundary_eq_infDist, ← boundary_eq_infDist, dist_comm] at ht
    have hi := (hmarks n).2.2
    change dist (ratIterate f (N n) z) p < ν / 2 at hi
    rw [← hzero] at hi
    change ν ≤ CoverdefsSpec.boundaryDistance (levelDomain f H 0) ((h n).mark 0) +
      dist ((h n).mark 0) p at ht
    rw [show ν / (2 * b₀) = (ν / 2) / b₀ by ring, div_le_iff₀ hb₀]
    change ν / 2 ≤ CoverdefsSpec.coveringRadius (levelDomain f H 0) ((h n).mark 0) * b₀
    linarith
  have hseg (n : ℕ) :
      0 < ρ n ∧ DiskSpec.SphereUnivalentOn (sphericalDisk z (κ * ρ n))
        (ratIterate f (N n)) ∧
      HasDiskBounds (ratIterate f (N n)) z ((h n).mark 0) (ρ n) (w n) κ c C M := by
    obtain ⟨I, hI, _⟩ := (hdata n).2.2.2
    obtain ⟨hr, _, _, hu, _, hbd, _⟩ := hI (Fin.last (N n)) 0 (Fin.zero_le _)
    refine ⟨hr, ?_, ?_⟩
    · simpa only [Fin.val_last, Fin.val_zero, Nat.sub_zero, hlast] using hu
    · simpa only [Fin.val_last, Fin.val_zero, Nat.sub_zero, hlast, ρ, w, HistorySpec.historyWidth] using hbd
  have hρ : Tendsto ρ ordinaryFilter (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨n₀, hn₀⟩ := hdec η hη
    filter_upwards [hN.tendsto_atTop.eventually_ge_atTop n₀] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hseg n).1]
    have he : ρ n = levelRadius f H (N n) z := by
      simp only [ρ, HistorySpec.historyRadius, Fin.val_last, hlast, LeveldefsSpec.levelRadius]
    rw [he]
    exact hn₀ _ hn _ hz
  let r := min κ (1 / (Real.pi * M * (1 + B ^ 2)))
  have hr : 0 < r := lt_min hκ.1 (by positivity)
  have hcharts (n : ℕ) :
      ∃ F : ℂ → ℂ, UnivalentOn (disk 0 r) F ∧ F 0 = 0 ∧ ‖deriv F 0‖ = 1 ∧
        EqOn (A ct ut ((h n).mark 0) (w n) ∘ F)
          (ratIterate f (N n) ∘ A cs us z (ρ n)) (disk 0 r) ∧
        ∀ Z ∈ disk 0 r, ‖F Z‖ ≤ 1 := by
    have ht : (h n).mark 0 ∈ (sphereCoordinate ct).source := hzero n ▸ (hmarks n).2.1
    have hw' : w n = ρ n * sphereSphericalDeriv (ratIterate f (N n)) z := by
      simp only [w, ρ, HistorySpec.historyWidth, Fin.val_last, hlast]
    exact normalized_on_disk hcs ht (hseg n).1 (hwpos n) ((hwle n).trans (hRle n)) hM hr
      (min_le_left _ _) (min_le_right _ _) (hzero n).symm (hseg n).2.1 hw' (hseg n).2.2
  choose F hF using hcharts
  obtain ⟨w₀, hw₀, τw, hτw, hwt⟩ := isCompact_Icc.tendsto_subseq
    (x := w) (fun n => show w n ∈ Icc 0 B from ⟨(hwpos n).le, (hwle n).trans (hRle n)⟩)
  obtain ⟨σ, T, hσ, hconv, hTu, hT0, hTd⟩ := normalized_limit hr (F ∘ τw)
    (fun n => ⟨(hF _).1, (hF _).2.1, (hF _).2.2.1, (hF _).2.2.2.2⟩)
  let ψ := τw ∘ σ
  have hψ := hτw.comp hσ
  refine ⟨p, H, N ∘ ψ, fun n => h (ψ n), hp, hH, hmiss,
    hN.comp hψ, fun n => Nat.succ_pos _, hNp.comp hψ.tendsto_atTop,
    fun n => hh (ψ n), B, ε, ν / (2 * b₀), B, hB, hε, by positivity,
    fun n => hclear (ψ n), ?_, hρ.comp hψ.tendsto_atTop, w₀, hw₀,
    hwt.comp hσ.tendsto_atTop, cs, ct, us, ut, r, F ∘ ψ, T, hcs, hct, ?_,
    hr, ?_, hconv, hTu, hT0, hTd⟩
  · intro n
    exact ⟨(hseg _).1, hwpos _, hwle _, hRlow _, hRle _⟩
  · intro n
    rw [hzero]
    exact (hmarks (ψ n)).2.1
  · intro n
    exact ⟨(hF _).1, (hF _).2.1, (hF _).2.2.1, (hF _).2.2.2.1⟩

end YeChenII
