import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.FourierSobolev.P102.U4.ACL
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeBallGeometry
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakGaugeGain
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SmallDirichlet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakGaugeProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakGaugeDual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakGaugeRows

noncomputable section
open MeasureTheory Filter P201Specs P201Specs.Elliptic.LocalW2p
open scoped ENNReal
namespace IndexGeometry.GEO12.WeakGaugeGain
open SmallDirichlet InteriorLp
variable {Ω : Domain 4} {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

structure Terms (n : ℕ) where
  B : Fin n → Fin n → Fin 4 → X → ℝ
  C : Fin n → Fin n → X → ℝ

def Terms.eval (D : Terms n) (u : Fields n p) (k : Fin n) (x : X) :=
  ∑ l, ((∑ i, D.B k l i x * (u l).val (d1 i) x) + D.C k l x * (u l).val d0 x)

def Terms.Small (D : Terms n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) :=
  ∃ E : Fields n p →L[ℝ] Forces n p, ‖E‖ * C ≤ 1/2 ∧
    ∀ u k, ⇑(E u k) =ᵐ[μ] D.eval u k

def CutEquation (L : System Ω n) (t : ℝ) (D : Terms n) (f : Data 4 n)
    (u : Fields n p) : Prop :=
  ∃ g : Forces n p, Solves L t u g ∧
    ∀ k, ∀ᵐ x ∂μ, g k x = f k x + D.eval u k x

variable {L : System Ω n} {t C : ℝ} {D : Terms n} {f : Data 4 n}

theorem cut_iff {S : Forces n p →L[ℝ] Fields n p} (hs : InverseAt L t C S)
    {E : Fields n p →L[ℝ] Forces n p} (he : ∀ u k, ⇑(E u k) =ᵐ[μ] D.eval u k)
    {g : Forces n p} (hg : ∀ k, ⇑(g k) =ᵐ[μ] f k) (u : Fields n p) :
    CutEquation L t D f u ↔ S (g + E u) = u := by
  rw [← hs.2]
  constructor
  · rintro ⟨w,hw,eq⟩
    have h : w = g + E u := by
      funext k
      apply MeasureTheory.Lp.ext
      filter_upwards [eq k, hg k, he u k, MeasureTheory.Lp.coeFn_add (g k) (E u k)]
        with x h1 h2 h3 h4
      simp only [Pi.add_apply, h4, h1, h2, h3]
    rwa [← h]
  · intro h
    refine ⟨_, h, fun k => ?_⟩
    filter_upwards [hg k, he u k, MeasureTheory.Lp.coeFn_add (g k) (E u k)]
      with x h2 h3 h4
    simp only [Pi.add_apply, h4, h2, h3]

theorem cut_unique {S : Forces n p →L[ℝ] Fields n p} (hs : InverseAt L t C S)
    (hd : D.Small p C) (hf : ∀ k, MemLp (f k) p μ) :
    ∃! u : Fields n p, CutEquation L t D f u := by
  obtain ⟨E,hE,he⟩ := hd
  let g : Forces n p := fun k => (hf k).toLp _
  have hg (k) : ⇑(g k) =ᵐ[μ] f k := (hf k).coeFn_toLp
  obtain ⟨V,_,hv⟩ := invertSmall (Y := Forces n p) (-(E.comp S)) (by
    rw [norm_neg]
    exact (E.opNorm_comp_le S).trans ((mul_le_mul_of_nonneg_left hs.1
      (norm_nonneg E)).trans hE))
  have h := (hv g _).mp rfl
  rw [neg_apply, ContinuousLinearMap.comp_apply, ← sub_eq_add_neg,
    sub_eq_iff_eq_add] at h
  refine ⟨S (V g), (cut_iff hs he hg _).mpr (by rw [← h]), ?_⟩
  intro u hu
  have eq := (cut_iff hs he hg _).mp hu
  have e : V g = g + E u := (hv _ _).mpr (by
    rw [neg_apply, ContinuousLinearMap.comp_apply, eq,
      ← sub_eq_add_neg, add_sub_cancel_right])
  rw [e,eq]

theorem cut_lower {v : Fields n high} (hv : CutEquation L t D f v) :
    CutEquation L t D f (fun k => lower low_le_high (v k)) := by
  obtain ⟨g,⟨hz,hs⟩,he⟩ := hv
  let h (k) := (MeasureTheory.Lp.memLp (g k)).mono_exponent low_le_high
  have hall := ae_all_iff.mpr fun l => ae_all_iff.mpr (lower_ae low_le_high (v l))
  refine ⟨fun k => (h k).toLp _, ⟨lower_zero hz, fun k => ?_⟩, fun k => ?_⟩
  · filter_upwards [hall,hs k,(h k).coeFn_toLp] with x hx h1 h2
    simp only [hx,h1,h2]
  · filter_upwards [hall,he k,(h k).coeFn_toLp] with x hx h1 h2
    simp only [Terms.eval,hx,h2,h1]

/-- Compare at the lower exponent, retaining equality of all weak derivatives. -/
theorem cut_gain (h : PairAt L t C) (hl : D.Small low C) (hh : D.Small high C)
    (hf : ∀ k, MemLp (f k) high μ) {u : Fields n low} (hu : CutEquation L t D f u) :
    ∃ v : Fields n high, CutEquation L t D f v ∧
      ∀ k a, ⇑((u k).val a) =ᵐ[μ] ⇑((v k).val a) := by
  obtain ⟨A,B,ha,hb,_⟩ := h
  obtain ⟨v,hv,_⟩ := cut_unique hb hh hf
  have he := (cut_unique ha hl (fun k => (hf k).mono_exponent low_le_high)).unique hu (cut_lower hv)
  exact ⟨v,hv,fun k a => by rw [he]; exact lower_ae low_le_high (v k) a⟩

private theorem holder_of_real {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : a⁻¹ + b⁻¹ = c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (by positivity) (by positivity), he]

local instance four_four : ENNReal.HolderTriple 4 4 2 := by
  simpa using holder_of_real (a := 4) (b := 4) (c := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
local instance four_two : ENNReal.HolderTriple 4 2 low := by
  simpa [low] using holder_of_real (a := 4) (b := 2) (c := 4/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

variable {ν : Measure X} [IsFiniteMeasure ν] {u : Data 4 n} {d : Fin 4 → Data 4 n}

theorem nonlinear_integrability (N : Nonlinearity Ω n)
    (hs : ∀ g : SmoothCoefficient ℝ Ω, MemLp g.val ∞ ν)
    (hu : ∀ k, MemLp (u k) 4 ν) (hd : ∀ i k, MemLp (d i k) 2 ν) :
    (∀ k l i, MemLp (N.B u k l i) 4 ν) ∧ (∀ k l, MemLp (N.C u k l) 2 ν) ∧
    ∀ k, MemLp (N.apply u d k) low ν := by
  have hb (k l i) : MemLp (N.B u k l i) 4 ν :=
    memLp_finsetSum _ fun j _ => (hs (N.drift k l i j)).fun_mul (hu j)
  have hc (k l) : MemLp (N.C u k l) 2 ν := by
    unfold Nonlinearity.C
    apply memLp_finsetSum
    intro j _
    apply MemLp.fun_mul (p := 4) _ (hu j)
    exact ((hs (N.quad k l j)).mono_exponent (show (4 : ℝ≥0∞) ≤ ∞ from le_top)).add
      (memLp_finsetSum _ fun s _ => (hs (N.cubic k l j s)).fun_mul (hu s))
  refine ⟨hb,hc,fun k => ?_⟩
  unfold Nonlinearity.apply
  apply memLp_finsetSum
  intro l _
  apply MemLp.add
  · exact memLp_finsetSum _ fun i _ => (hb k l i).fun_mul (hd i l)
  · simp_rw [mul_comm (N.C u k l _)]
    exact (hu l).fun_mul (hc k l)

/-- The commutator for -aᵢⱼ∂ᵢ∂ⱼ + bᵢ∂ᵢ + c - Bᵢ∂ᵢ - C.
Here q and H are the first and second derivatives of the cutoff. -/
def forcing (L : System Ω n) (D : Terms n) (q : Fin 4 → X → ℝ)
    (H : Fin 4 → Fin 4 → X → ℝ) (u : Data 4 n) (d : Fin 4 → Data 4 n) : Data 4 n :=
  fun k x => (∑ l, ∑ i, ((L.b k l i).val x - D.B k l i x) * (q i x * u l x)) -
    ∑ i, ∑ j, (L.a i j).val x *
      (H i j x * u k x + q i x * d j k x + q j x * d i k x)

theorem forcing_mem {q : Fin 4 → X → ℝ} {H : Fin 4 → Fin 4 → X → ℝ}
    (hs : ∀ g : SmoothCoefficient ℝ Ω, MemLp g.val ∞ ν)
    (hb : ∀ k l i, MemLp (D.B k l i) 4 ν)
    (hq : ∀ i, MemLp (q i) ∞ ν) (hH : ∀ i j, MemLp (H i j) ∞ ν)
    (hu : ∀ k, MemLp (u k) 4 ν) (hd : ∀ i k, MemLp (d i k) 2 ν) (k : Fin n) :
    MemLp (forcing L D q H u d k) high ν := by
  have h : high ≤ 2 := by
    unfold high
    exact (ENNReal.ofReal_le_ofReal (show (3:ℝ)/2 ≤ 2 by norm_num)).trans (by simp)
  apply MemLp.mono_exponent _ h
  unfold forcing
  apply MemLp.sub
  · apply memLp_finsetSum
    intro l _
    apply memLp_finsetSum
    intro i _
    exact (((hs (L.b k l i)).mono_exponent le_top).sub (hb k l i)).fun_mul
      ((hq i).fun_mul (r := 4) (hu l))
  · apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact (hs (L.a i j)).fun_mul (r := 2) ((((hH i j).fun_mul (r := 2) ((hu k).mono_exponent
      (show (2:ℝ≥0∞) ≤ 4 by norm_num))).add ((hq i).fun_mul (r := 2) (hd j k))).add
        ((hq j).fun_mul (r := 2) (hd i k)))

variable {U : Domain 4} {m : GaugeSpaces.MetricField}
open Set

theorem ellipticity (hU : RelativelyCompactIn U Ω) (hm : MetricOn Ω m)
    (ha : ∀ i j x, x ∈ Ω → (L.a i j).val x = (m x)⁻¹ i j) :
    ∃ c : ℝ, 0 < c ∧ L.EllipticOn U c := by
  let K := closure (U : Set X) ×ˢ Metric.sphere (0 : X) 1
  let Q : X × X → ℝ := fun z => ∑ i, ∑ j, (L.a i j).val z.1 * z.2 i * z.2 j
  have hc : ContinuousOn Q K := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have hc' : ContinuousOn (fun z : X × X => (L.a i j).val z.1) K :=
      (L.a i j).property.continuousOn.comp continuousOn_fst (fun _ hz => hU.2 hz.1)
    exact (hc'.mul (by fun_prop)).mul (by fun_prop)
  have hp (z : X × X) (hz : z ∈ K) : 0 < Q z := by
    have h : (fun i => z.2 i) ≠ 0 := by
      intro e
      have he : z.2 = 0 := by ext i; exact congrFun e i
      have hs := hz.2
      simp [he] at hs
    have h0 := (hm.1 z.1 (hU.2 hz.1)).inv.dotProduct_mulVec_pos h
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h0
    apply h0.trans_eq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha i j _ (hU.2 hz.1)]
    ring
  obtain ⟨c,hc0,hcQ⟩ := (hU.1.prod (isCompact_sphere (0 : X) 1)).exists_forall_le' hc hp
  refine ⟨c,hc0,?_⟩
  intro x hx ξ
  let v : X := WithLp.toLp 2 ξ
  by_cases hv : v = 0
  · have : ξ = 0 := congrArg WithLp.ofLp hv
    simp [this]
  have hv0 := norm_pos_iff.mpr hv
  have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hv0.ne']
  have h := mul_le_mul_of_nonneg_right (hcQ (x,_) ⟨subset_closure hx,h1⟩) (sq_nonneg ‖v‖)
  have he : ‖v‖ ^ 2 = ∑ i, ξ i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq,v]
  rw [← he]
  apply h.trans_eq
  unfold Q
  simp only [Finset.sum_mul, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ * (‖v‖⁻¹ * ξ i) * (‖v‖⁻¹ * ξ j) * ‖v‖ ^ 2 = _
  field_simp

theorem jet_bounds (L : System Ω n) (hU : RelativelyCompactIn U Ω) :
    ∃ M, 0 ≤ M ∧ L.BoundedOn U M := by
  let J := (Fin 4 × Fin 4) ⊕ ((Fin n × Fin n × Fin 4) ⊕ (Fin n × Fin n))
  let coeff : J → SmoothCoefficient ℝ Ω :=
    Sum.elim (fun z => L.a z.1 z.2)
      (Sum.elim (fun z => L.b z.1 z.2.1 z.2.2) (fun z => L.c z.1 z.2))
  let F := fun z : J × Fin 3 => fun x => ‖iteratedFDeriv ℝ z.2.val (coeff z.1).val x‖
  have cont (z) : ContinuousOn (F z) (closure (U : Set X)) := by
    intro x hx
    exact (((coeff z.1).property.contDiffAt (Ω.isOpen.mem_nhds (hU.2 hx))).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_iUnion (fun z => hU.1.image_of_continuousOn (cont z))).bddAbove
  have bound (j : J) : JetBound U (max 0 M) (coeff j) := by
    intro x hx k hk
    exact (hM (mem_iUnion.mpr ⟨(j,⟨k,by omega⟩),x,subset_closure hx,rfl⟩)).trans (le_max_right _ _)
  exact ⟨_,le_max_left _ _,fun i j => bound (.inl (i,j)),
    fun k l i => bound (.inr (.inl (k,l,i))),fun k l => bound (.inr (.inr (k,l)))⟩

theorem first_gain (hm : MetricOn Ω m) (he : Expanded Ω m u d)
    (hu : ∀ k, LocallyMemLp Ω low (u k)) : LocalW2 Ω low u := by
  obtain ⟨L,N,ha,hf,heq⟩ := he
  intro x hx
  obtain ⟨V,hV,hxV⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open
    (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)
  obtain ⟨U,hU,hVU⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open hV.1 hV.2
  obtain ⟨c,hc,hl⟩ := ellipticity hU hm ha
  obtain ⟨M,hM,hb⟩ := jet_bounds L hU
  obtain ⟨_,_,est⟩ := uniformInterior 4 n (by decide) (4/3) (by norm_num) Ω V U
    ⟨hV.1,hVU⟩ hU c M hc hM
  obtain ⟨w,hw,_⟩ := est L hl hb u _ hu hf heq
  exact ⟨V,hxV (mem_singleton x),hV,w,hw⟩

open GaugeSpaces hiding X
open P102.U4 P102.Sobolev in
theorem local_four (v : P102.U4.Sobolev ℂ Ω 1 2) (hU : RelativelyCompactIn U Ω) :
    MemLp (sobolevUnderlying v) 4 (domainMeasure U) := by
  obtain ⟨χ,_,V,hV,_,he⟩ := cutoff 4 Ω ⟨_,hU.1⟩ hU.2
  obtain ⟨w,z,hw,_,hz,_,_⟩ := exists_localized_wholeSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (complexifyTest Ω χ) v
  let : Fact (1 ≤ ((2 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hi := subcritical_whole.2 4 (by decide) 2 (by norm_num) (by norm_num) ℂ
  have hT' : ∀ z : P102.U4.Sobolev ℂ (⊤ : Domain 4) 1 2, MemLp (sobolevUnderlying z) (criticalExponent 4 2) (domainMeasure (⊤ : Domain 4)) := by
    obtain ⟨T,_,hT⟩ := hi
    exact fun z => (MeasureTheory.Lp.memLp (T z)).ae_eq (hT z)
  have hm := hT' z
  rw [hz] at hm
  have h4 : criticalExponent 4 2 = 4 := by
    unfold criticalExponent
    norm_num [show (4 : NNReal) - 2 = 2 from tsub_eq_of_eq_add (by norm_num)]
  rw [h4, ENNReal.coe_ofNat] at hm
  have hu : (U : Set X) ⊆ Ω := subset_closure.trans hU.2
  refine (hm.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)).ae_eq ?_
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet, ae_restrict_of_ae
    (lpZeroExtension_ae Ω 2 (sobolevUnderlying w)),ae_restrict_of_ae_restrict_of_subset hu hw]
    with x hx h1 h2
  rw [h1,indicator_of_mem (hu hx),h2,complexifyTest_apply,he x (hV (subset_closure hx))]
  simp

variable {r : ℕ}
omit [IsFiniteMeasure ν] [Fact (1 ≤ p)] in
theorem coordinates_mem (e : Coordinates r n) {b : SmallDirichlet.X → I → Gauge.Mat r}
    (h : ∀ i j k, MemLp (fun x => b x i j k) p ν) (l : Fin n) :
    MemLp (fun x => e (b x) l) p ν := by
  let T : (I → Fin r → Fin r → ℂ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v => e (fun i => Matrix.of (v i))
      map_add' := fun v w => map_add e (fun i => Matrix.of (v i)) (fun i => Matrix.of (w i))
      map_smul' := fun c v => map_smul e c (fun i => Matrix.of (v i)) }
  have hb : MemLp (fun x i j k => b x i j k) p ν :=
    MemLp.of_eval fun i => MemLp.of_eval fun j => MemLp.of_eval (h i j)
  exact (T.toContinuousLinearMap.comp_memLp' hb).eval l

theorem component_four (e : Coordinates r n) (a : I → Coeff Ω 2 r 1) (k : Fin n) :
    LocallyMemLp Ω 4 (components e a k) := by
  intro V hV
  exact coordinates_mem (p := 4) e (b := fun x i => value (a i) x)
    (fun i j l => local_four (a i j l) hV) k

theorem gradients_mem (e : Coordinates r n) (a : I → Coeff Ω 2 r 1) (i : I) (k : Fin n) :
    MemLp (gradients e a i k) 2 (domainMeasure Ω) :=
  coordinates_mem (p := 2) e (b := fun x j => partialAt (a j) i x)
    (fun _ _ _ => MeasureTheory.Lp.memLp _) k

theorem component_first (e : Coordinates r n) (a : I → Coeff Ω 2 r 1)
    (hm : MetricOn Ω m) (he : Expanded Ω m (components e a) (gradients e a)) :
    LocalW2 Ω low (components e a) := by
  apply first_gain hm he
  intro k V hV
  have : IsFiniteMeasure (domainMeasure V) :=
    ⟨by rw [domainMeasure, Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hV.1.measure_lt_top⟩
  have h : low ≤ 4 :=
    (ENNReal.ofReal_le_ofReal (show (4:ℝ)/3 ≤ 4 by norm_num)).trans (by simp)
  exact (component_four e a k V hV).mono_exponent h

theorem local_nonlinearity (e : Coordinates r n) (a : I → Coeff Ω 2 r 1)
    (N : Nonlinearity Ω n) (hU : RelativelyCompactIn U Ω) :
    (∀ k l i, MemLp (N.B (components e a) k l i) 4 (domainMeasure U)) ∧
    (∀ k l, MemLp (N.C (components e a) k l) 2 (domainMeasure U)) ∧
    ∀ k, MemLp (N.apply (components e a) (gradients e a) k) low (domainMeasure U) := by
  have : IsFiniteMeasure (domainMeasure U) :=
    ⟨by rw [domainMeasure, Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
  have h : (U : Set X) ⊆ Ω := subset_closure.trans hU.2
  apply nonlinear_integrability N _ (fun k => component_four e a k U hU)
  · intro i k
    exact (gradients_mem e a i k).mono_measure (Measure.restrict_mono h le_rfl)
  · intro g
    obtain ⟨A,hA⟩ := hU.1.exists_bound_of_continuousOn (g.property.continuousOn.mono hU.2)
    exact MemLp.of_bound ((g.property.continuousOn.mono h).aestronglyMeasurable
      U.isOpen.measurableSet) A ((ae_restrict_mem U.isOpen.measurableSet).mono
        fun x hx => hA x (subset_closure hx))

theorem expanded_of_equation (e : Coordinates r n) (a : I → Coeff Ω 2 r 1)
    (N : Nonlinearity Ω n) (ha : ∀ i j x, x ∈ Ω → (L.a i j).val x = (m x)⁻¹ i j)
    (he : ∀ k, L.apply (fun l => regularDistribution Ω (components e a l)) k =
      regularDistribution Ω (N.apply (components e a) (gradients e a) k)) :
    Expanded Ω m (components e a) (gradients e a) :=
  ⟨L,N,ha,fun k _ hV => (local_nonlinearity e a N hV).2.2 k,he⟩

open scoped Topology in
theorem small_balls {g : X → ℝ} (hg : MemLp g p (domainMeasure U)) (hp : p ≠ ∞)
    {x : X} (hx : x ∈ U) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, eLpNorm g p (volume.restrict (Metric.ball x t)) ≤ ε := by
  obtain ⟨δ,hδ,hs⟩ := hg.eLpNorm_indicator_le Fact.out hp hε
  obtain ⟨V,hxV,hV,hvol⟩ := ({x} : Set X).exists_isOpen_lt_of_lt (μ := volume) δ
    (by simpa using hδ)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp
    ((hV.inter U.isOpen).mem_nhds (show x ∈ V ∩ (U : Set X) from ⟨hxV rfl,hx⟩))
  filter_upwards [gt_mem_nhds hR] with t ht
  have h := (Metric.ball_subset_ball ht.le).trans hsub
  have hm : MeasurableSet (Metric.ball x t) := Metric.isOpen_ball.measurableSet
  have hsmall := hs _ hm.nullMeasurableSet
    ((Measure.restrict_apply_le _ _).trans ((measure_mono
      (h.trans inter_subset_left)).trans hvol.le))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet,domainMeasure,
    Measure.restrict_restrict hm,inter_eq_left.mpr (h.trans inter_subset_right)] at hsmall
  exact hsmall

open scoped Topology in
theorem critical_small (e : Coordinates r n) (a : I → Coeff Ω 2 r 1)
    (N : Nonlinearity Ω n) {x : X} (hx : x ∈ Ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (∀ k l i, eLpNorm (N.B (components e a) k l i) 4
        (volume.restrict (Metric.ball x t)) ≤ ε) ∧
      ∀ k l, eLpNorm (N.C (components e a) k l) 2
        (volume.restrict (Metric.ball x t)) ≤ ε := by
  obtain ⟨V,hV,hxV⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open
    (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)
  obtain ⟨hb,hc,_⟩ := local_nonlinearity e a N hV
  have : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  simp only [eventually_and, eventually_all]
  exact ⟨fun k l i => small_balls (hb k l i) (by norm_num) (hxV rfl) hε,
    fun k l => small_balls (hc k l) (by norm_num) (hxV rfl) hε⟩

variable {q s : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ s)]

/-- One Sobolev projection followed by multiplication at a critical exponent. -/
theorem holder_row [ENNReal.HolderTriple s q p] {g : X → ℝ} (hg : MemLp g s μ)
    (J : W ℝ ball 2 p →L[ℝ] P201Specs.Lp ℝ ball q)
    (α : P102.U4.SobolevIndex 4 2)
    (hJ : ∀ w, ⇑(J w) =ᵐ[μ] ⇑(w.val α)) (l : Fin n)
    {A : ℝ} (hA : ‖hg.toLp g‖ * ‖J‖ ≤ A) :
    Row A (fun (u : Fields n p) x => g x * (u l).val α x) := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  let H := M.holderL μ s q p
  let T : Fields n p →L[ℝ] P201Specs.Lp ℝ ball p := (H (hg.toLp g)).comp (J.comp (ContinuousLinearMap.proj l))
  refine ⟨T,?_,fun u => ?_⟩
  · apply T.opNorm_le_bound ((mul_nonneg (norm_nonneg (hg.toLp g)) (norm_nonneg J)).trans hA)
    intro u
    have h : ‖H‖ ≤ 1 := (M.norm_holderL_le (μ := μ) (p := s) (q := q) (r := p)).trans
      (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    exact ((H (hg.toLp g)).le_opNorm (J (u l))).trans
      ((mul_le_mul (H.le_of_opNorm_le h (hg.toLp g))
        (J.le_opNorm (u l)) (norm_nonneg _) (by positivity)).trans (by
          rw [one_mul,← mul_assoc]
          exact mul_le_mul hA (norm_le_pi_norm u l) (norm_nonneg _)
            ((mul_nonneg (norm_nonneg (hg.toLp g)) (norm_nonneg J)).trans hA)))
  · exact (M.coeFn_holder (r := p) (hg.toLp g) (J (u l))).trans
      (hg.coeFn_toLp.mul (hJ _))

theorem small_of_rows {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ k l i, Row A (fun (u : Fields n p) x => D.B k l i x * (u l).val (d1 i) x))
    (hc : ∀ k l, Row A (fun (u : Fields n p) x => D.C k l x * (u l).val d0 x))
    (hC : 0 ≤ C) (hsmall : n * (4 * A + A) * C ≤ 1/2) : D.Small p C := by
  have row (k) : Row (n * (4 * A + A)) (fun (u : Fields n p) => D.eval u k) := by
    unfold Terms.eval
    apply Row.sum
    intro l
    exact Row.add (by simpa using Row.sum (hb k l)) (hc k l)
  choose T hT he using row
  refine ⟨ContinuousLinearMap.pi T,?_,fun u k => he k u⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hC) hsmall
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => (T k).le_of_opNorm_le (hT k) u

section
open P102.U4 P102.Sobolev
abbrev Idx := SobolevIndex 4 1

/-- Assemble a W¹ jet from bounded projections of the W² jet, also allowing
a change of exponent when the projections take values in a higher Lᵖ. -/
theorem assemble (β : Idx) (T : Idx → W ℝ ball 2 p →L[ℝ] P201Specs.Lp ℝ ball q)
    (ht : ∀ α w, ⇑(T α w) =ᵐ[μ] ⇑(w.val
      ⟨α.val + β.val, by rw [Multiset.card_add]; exact Nat.add_le_add α.property β.property⟩)) :
    ∃ J : W ℝ ball 2 p →L[ℝ] W ℝ ball 1 q, ∀ w,
      ⇑(sobolevUnderlying (J w)) =ᵐ[μ] ⇑(w.val ⟨β.val,β.property.trans (by decide)⟩) := by
  let L : W ℝ ball 2 p →L[ℝ] SobolevTuple ℝ ball 1 q :=
    (PiLp.continuousLinearEquiv 1 ℝ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi T)
  let a : SobolevIndex 4 2 := ⟨β.val,β.property.trans (by decide)⟩
  have e (w) : ⇑(L w (zeroSobolevIndex 4 1)) =ᵐ[μ] ⇑(w.val a) := by
    change ⇑(T _ w) =ᵐ[μ] _
    simpa [zeroSobolevIndex,a] using ht (zeroSobolevIndex 4 1) w
  have h (w) : L w ∈ sobolevSubmodule ℝ ball 1 q := by
    apply (mem_sobolevSubmodule_iff ball 1 q _).mpr
    intro α φ
    let b : SobolevIndex 4 2 :=
      ⟨α.val + β.val, by rw [Multiset.card_add]; exact Nat.add_le_add α.property β.property⟩
    have eq : distributionPartial α.val (P102.U4.regularDistribution ball (w.val a)) =
        P102.U4.regularDistribution ball (w.val b) := by
      change distributionPartial _ (P102.U4.regularDistribution ball (sobolevDerivative w a)) =
        P102.U4.regularDistribution ball (sobolevDerivative w b)
      rw [← sobolev_derivative_distribution,← sobolev_derivative_distribution,← derivative_add]
    have hφ := (distributionPartial_eq_regularLp_iff ball p _ _ _).mp eq φ
    simp only [lpTestPairing_eq_integral] at hφ ⊢
    exact (integral_congr_ae ((ht α w).mul (EventuallyEq.rfl (f := ⇑φ)))).trans
      (hφ.trans (congrArg (fun z => (-1 : ℝ)^α.val.card * z)
        (integral_congr_ae ((e w).mul (EventuallyEq.rfl
          (f := ⇑(testPartialWord ball (α.val.sort (· ≤ ·)) φ))))).symm))
  exact ⟨L.codRestrict _ h,e⟩

theorem double_embed (h : HasSobolevInclusion ℝ ball p q)
    (h' : HasSobolevInclusion ℝ ball q s) :
    (∀ i, ∃ J : W ℝ ball 2 p →L[ℝ] P201Specs.Lp ℝ ball q,
      ∀ w, ⇑(J w) =ᵐ[μ] ⇑(w.val (d1 i))) ∧
    ∃ J : W ℝ ball 2 p →L[ℝ] P201Specs.Lp ℝ ball s,
      ∀ w, ⇑(J w) =ᵐ[μ] ⇑(w.val d0) := by
  obtain ⟨A,_,ha⟩ := h
  obtain ⟨B,_,hb⟩ := h'
  have step (β : Idx) : ∃ J : W ℝ ball 2 p →L[ℝ] P201Specs.Lp ℝ ball q,
      ∀ w, ⇑(J w) =ᵐ[μ] ⇑(w.val ⟨β.val,β.property.trans (by decide)⟩) := by
    let P : Idx → W ℝ ball 2 p →L[ℝ] P201Specs.Lp ℝ ball p := fun α =>
      (PiLp.proj 1 _ (⟨α.val + β.val, by rw [Multiset.card_add]; exact Nat.add_le_add α.property β.property⟩ :
        SobolevIndex 4 2)).comp (sobolevSubmodule ℝ ball 2 p).subtypeL
    obtain ⟨J,hJ⟩ := assemble β P (fun _ _ => EventuallyEq.rfl)
    exact ⟨A.comp J, fun w => (ha _).trans (hJ w)⟩
  choose T ht using step
  refine ⟨fun i => ⟨T ⟨{i},by simp⟩,ht _⟩,?_⟩
  obtain ⟨J,hJ⟩ := assemble (zeroSobolevIndex 4 1) T (by
    intro α w
    simpa [zeroSobolevIndex] using ht α w)
  exact ⟨B.comp J,fun w => (hb _).trans (hJ w)⟩
end

open P102.Sobolev in
theorem ball_embed {a b : ℝ} (ha : 1 ≤ a) (ha4 : a < 4) (hb : b = 4*a/(4-a))
    (hp : p = ENNReal.ofReal a) (hq : q = ENNReal.ofReal b) :
    HasSobolevInclusion ℝ ball p q := by
  have ha0 : 0 ≤ a := by linarith
  have hp' : p = (Real.toNNReal a : ℝ≥0∞) := hp
  have hq' : q = (criticalExponent 4 (Real.toNNReal a) : ℝ≥0∞) := by
    rw [hq,hb]
    change ((4*a/(4-a)).toNNReal : ℝ≥0∞) = _
    apply congrArg (fun x : NNReal => (x : ℝ≥0∞))
    apply NNReal.coe_injective
    simp [criticalExponent, Real.coe_toNNReal _ ha0,Real.coe_toNNReal _ (show 0 ≤ 4*a/(4-a)
      by have : 0 < 4-a := by linarith
         positivity),NNReal.coe_sub (show Real.toNNReal a ≤ (4:NNReal) by
           exact_mod_cast (show (Real.toNNReal a : ℝ) ≤ 4 by rw [Real.coe_toNNReal _ ha0]; linarith))]
  obtain ⟨e,h⟩ := GaugeBallGeometry.ballGeometry 0 1 zero_lt_one
  have h1 : 1 ≤ a.toNNReal := by exact_mod_cast (show 1 ≤ (a.toNNReal : ℝ) by
    rw [Real.coe_toNNReal _ ha0]; exact ha)
  have h4 : a.toNNReal < ((3 + 1 : ℕ) : NNReal) := by
    norm_num
    exact ha4
  clear hp hq
  subst p q
  obtain ⟨_,hJ⟩ := subcritical_lipschitz 3 (by decide) e ball h _ h1 h4
  exact (hJ ℝ).2

def Tiny (D : Terms n) (δ : ℝ) : Prop :=
  (∀ k l i, ∃ h : MemLp (D.B k l i) 4 μ, ‖h.toLp _‖ ≤ δ) ∧
  ∀ k l, ∃ h : MemLp (D.C k l) 2 μ, ‖h.toLp _‖ ≤ δ

open P102.Sobolev in
theorem perturbation_radius (n : ℕ) (hC : 0 ≤ C)
    [ENNReal.HolderTriple 4 q p] [ENNReal.HolderTriple 2 s p]
    (h : HasSobolevInclusion ℝ ball p q) (h' : HasSobolevInclusion ℝ ball q s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Terms n, Tiny D δ → D.Small p C := by
  obtain ⟨hJ,K,hK⟩ := double_embed h h'
  choose J he using hJ
  obtain ⟨R,hR⟩ := (Set.finite_range fun i => ‖J i‖).bddAbove
  let M := max R ‖K‖
  have hm : 0 ≤ M := (norm_nonneg K).trans (le_max_right _ _)
  let F : ℝ → ℝ := fun z => n * (4 * (z*M) + z*M) * C
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨δ,hδ,hδF⟩ := ((show ∀ᶠ z : ℝ in nhdsWithin 0 (Ioi 0), 0 < z from
    self_mem_nhdsWithin).and (hc.continuousWithinAt.eventually
      (gt_mem_nhds (show F 0 < 1/2 by simp [F])))).exists
  refine ⟨δ,hδ,fun D hd => small_of_rows (mul_nonneg hδ.le hm) ?_ ?_ hC (le_of_lt hδF)⟩
  · intro k l i
    obtain ⟨hg,hb⟩ := hd.1 k l i
    have : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
    exact holder_row hg (J i) _ (he i) l
      (mul_le_mul hb ((hR (mem_range_self i)).trans (le_max_left _ _)) (norm_nonneg (J i)) hδ.le)
  · intro k l
    obtain ⟨hg,hb⟩ := hd.2 k l
    exact holder_row hg K _ hK l (mul_le_mul hb (le_max_right _ _) (norm_nonneg K) hδ.le)

theorem joint_radius (n : ℕ) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Terms n, Tiny D δ → D.Small low C ∧ D.Small high C := by
  let mid := ENNReal.ofReal (12/5)
  have : Fact (1 ≤ mid) := ⟨by unfold mid; rw [ENNReal.one_le_ofReal]; norm_num⟩
  have : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact (1 ≤ (6:ℝ≥0∞)) := ⟨by norm_num⟩
  have : ENNReal.HolderTriple 2 4 low := by
    simpa [low] using holder_of_real (a := 2) (b := 4) (c := 4/3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have : ENNReal.HolderTriple 4 mid high := by
    simpa [mid,high] using holder_of_real (a := 4) (b := 12/5) (c := 3/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have : ENNReal.HolderTriple 2 6 high := by
    simpa [high] using holder_of_real (a := 2) (b := 6) (c := 3/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a,ha,h1⟩ := perturbation_radius (p := low) (q := 2) (s := 4) n hC
    (ball_embed (a := 4/3) (b := 2) (by norm_num) (by norm_num) (by norm_num) rfl (by simp))
    (ball_embed (a := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp))
  obtain ⟨b,hb,h2⟩ := perturbation_radius (p := high) (q := mid) (s := 6) n hC
    (ball_embed (a := 3/2) (b := 12/5) (by norm_num) (by norm_num) (by norm_num) rfl rfl)
    (ball_embed (a := 12/5) (b := 6) (by norm_num) (by norm_num) (by norm_num) rfl (by simp))
  refine ⟨min a b,lt_min ha hb,fun D hd => ?_⟩
  have mono (z) (hz : min a b ≤ z) : Tiny D z := by
    constructor
    · intro k l i
      obtain ⟨h,e⟩ := hd.1 k l i
      exact ⟨h,e.trans hz⟩
    · intro k l
      obtain ⟨h,e⟩ := hd.2 k l
      exact ⟨h,e.trans hz⟩
  exact ⟨h1 D (mono _ (min_le_left _ _)),h2 D (mono _ (min_le_right _ _))⟩

/-- The threshold is uniform in the radius and the lower-order fields. -/
theorem scaled_gain (hL : Normal L) (h0 : (0 : X) ∈ Ω) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ Metric.closedBall (0 : X) ρ ⊆ Ω ∧
    ∀ t : ℝ, 0 < t → t ≤ ρ → ∀ D : Terms n, Tiny D δ →
      ∀ f : Data 4 n, (∀ k, MemLp (f k) high μ) →
      ∀ u : Fields n low, CutEquation L t D f u →
      ∃ v : Fields n high, CutEquation L t D f v ∧
        ∀ k a, ⇑((u k).val a) =ᵐ[μ] ⇑((v k).val a) := by
  obtain ⟨C,ρ,hC,hρ,hsub,hinv⟩ := smoothSystem L h0 hL
  obtain ⟨δ,hδ,hd⟩ := joint_radius n hC.le
  refine ⟨ρ,δ,hρ,hδ,hsub,?_⟩
  intro t ht htρ D hD f hf u hu
  exact cut_gain (hinv t ht htρ) (hd D hD).1 (hd D hD).2 hf hu

def dilate (t : ℝ) (D : Terms n) : Terms n where
  B k l i x := t * D.B k l i (t • x)
  C k l x := t^2 * D.C k l (t • x)

open InteriorLp.Frame in
omit [Fact (1 ≤ p)] in
theorem critical_scale {g : X → ℝ} (ht : 0 < t)
    (hg : MemLp g p (volume.restrict (Metric.ball (0 : X) t))) (hp : p ≠ ∞)
    (k : ℕ) (hk : 4 * p.toReal⁻¹ = k) :
    MemLp (fun x => t^k * g (t • x)) p μ ∧
    lpNorm (fun x => t^k * g (t • x)) p μ =
      lpNorm g p (volume.restrict (Metric.ball (0 : X) t)) := by
  let S : Change 4 := (LinearEquiv.smulOfNeZero ℝ X t ht.ne').toContinuousLinearEquiv
  let V : Domain 4 := ⟨Metric.ball 0 t,Metric.isOpen_ball⟩
  have h : Matches S V ball := by
    intro x
    change t • x ∈ Metric.ball 0 t ↔ x ∈ Metric.ball 0 1
    rw [Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,norm_smul,
      Real.norm_of_nonneg ht.le]
    simpa using (show t * ‖x‖ < t * 1 ↔ ‖x‖ < 1 from mul_lt_mul_iff_right₀ ht)
  have det : LinearMap.det S.toLinearEquiv.toLinearMap = t^4 := by
    change LinearMap.det (t • (LinearMap.id : X →ₗ[ℝ] X)) = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    simp [X,P201Specs.Space]
  have sc : scale S p = (t^k)⁻¹ := by
    unfold scale
    rw [NNReal.coe_rpow]
    change |(LinearMap.det S.toLinearEquiv.toLinearMap)⁻¹| ^ p.toReal⁻¹ = _
    rw [det, abs_of_pos (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_natCast_mul ht.le, Nat.cast_ofNat,hk,Real.rpow_natCast]
  refine ⟨(h.mem hg).const_smul (t^k),?_⟩
  change lpNorm (t^k • (g ∘ S)) p (domainMeasure ball) = _
  rw [lpNorm_const_smul,h.norm hp hg,sc,coe_nnnorm,Real.norm_of_nonneg (by positivity),← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]
  rfl

def frozenTerms (N : Nonlinearity Ω n) (u : Data 4 n) : Terms n :=
  ⟨N.B u,N.C u⟩

open scoped Topology in
theorem tiny_of_mem (D : Terms n) (h0 : (0 : X) ∈ Ω)
    (hb : ∀ k l i, MemLp (D.B k l i) 4 (domainMeasure Ω))
    (hc : ∀ k l, MemLp (D.C k l) 2 (domainMeasure Ω)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → Tiny (dilate t D) δ := by
  obtain ⟨R,hR,hRV⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds h0)
  have : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0,
      (∀ k l i, eLpNorm (D.B k l i) 4 (volume.restrict (Metric.ball (0:X) t)) ≤ ENNReal.ofReal δ) ∧
      ∀ k l, eLpNorm (D.C k l) 2 (volume.restrict (Metric.ball (0:X) t)) ≤ ENNReal.ofReal δ := by
    simp only [eventually_and,eventually_all]
    exact ⟨fun k l i => small_balls (hb k l i) (by norm_num) h0 (ENNReal.ofReal_pos.mpr hδ),
      fun k l => small_balls (hc k l) (by norm_num) h0 (ENNReal.ofReal_pos.mpr hδ)⟩
  filter_upwards [gt_mem_nhds hR,hsmall] with t ht hs
  intro hpos
  have hle : volume.restrict (Metric.ball (0 : X) t) ≤ domainMeasure Ω :=
    Measure.restrict_mono ((Metric.ball_subset_ball ht.le).trans hRV) le_rfl
  constructor
  · intro k l i
    have h := critical_scale hpos ((hb k l i).mono_measure hle) (by norm_num) 1 (by norm_num)
    rw [pow_one] at h
    refine ⟨h.1,?_⟩
    change ‖h.1.toLp _‖ ≤ δ
    rw [MeasureTheory.Lp.norm_toLp,toReal_eLpNorm,h.2,← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs.1 k l i)).trans
      (ENNReal.toReal_ofReal hδ.le).le
  · intro k l
    have h := critical_scale hpos ((hc k l).mono_measure hle) (by norm_num) 2 (by norm_num)
    refine ⟨h.1,?_⟩
    change ‖h.1.toLp _‖ ≤ δ
    rw [MeasureTheory.Lp.norm_toLp,toReal_eLpNorm,h.2,← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs.2 k l)).trans
      (ENNReal.toReal_ofReal hδ.le).le

open scoped Topology in
theorem dilate_tiny (e : Coordinates r n) (a : I → Coeff Ω 2 r 1)
    (N : Nonlinearity Ω n) (h0 : (0 : X) ∈ Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → Tiny (dilate t (frozenTerms N (components e a))) δ := by
  obtain ⟨V,hV,hxV⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open
    (isCompact_singleton (x := (0 : X))) (singleton_subset_iff.mpr h0)
  obtain ⟨hb,hc,_⟩ := local_nonlinearity e a N hV
  exact tiny_of_mem _ (hxV rfl) hb hc hδ

open scoped Topology in
theorem normalized_cut_gain (e : Coordinates r n) (a : I → Coeff Ω 2 r 1)
    (N : Nonlinearity Ω n) (h0 : (0 : X) ∈ Ω) (hL : Normal L) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t →
      let D := dilate t (frozenTerms N (components e a))
      ∀ f : Data 4 n, (∀ k, MemLp (f k) high μ) →
      ∀ u : Fields n low, CutEquation L t D f u →
      ∃ v : Fields n high, CutEquation L t D f v ∧
        ∀ k a, ⇑((u k).val a) =ᵐ[μ] ⇑((v k).val a) := by
  obtain ⟨ρ,δ,hρ,hδ,_,h⟩ := scaled_gain hL h0
  filter_upwards [gt_mem_nhds hρ,dilate_tiny e a N h0 hδ] with t ht hs
  exact fun hp => h t hp ht.le _ (hs hp)

/-- Evaluate the equation on a jet, moving both nonlinear terms to the left. -/
def residual (L : System Ω n) (D : Terms n) (u : Data 4 n) (d : I → Data 4 n)
    (h : I → I → Data 4 n) (k : Fin n) (x : X) : ℝ :=
  (∑ l, ((∑ i, ((L.b k l i).val x - D.B k l i x) * d i l x) +
    ((L.c k l).val x - D.C k l x) * u l x)) -
    ∑ i, ∑ j, (L.a i j).val x * h i j k x

theorem cutoff_identity (χ : X → ℝ) (Q : I → X → ℝ) (H : I → I → X → ℝ)
    (h : I → I → Data 4 n) (k : Fin n) (x : X) :
    residual L D (fun l y => χ y * u l y)
      (fun i l y => χ y * d i l y + Q i y * u l y)
      (fun i j l y => χ y * h i j l y +
        (H i j y * u l y + Q i y * d j l y + Q j y * d i l y)) k x =
    χ x * residual L D u d h k x + forcing L D Q H u d k x := by
  unfold residual forcing
  rw [mul_sub,sub_add_sub_comm]
  congr 1
  · rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_add,add_right_comm,Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  · rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

end IndexGeometry.GEO12.WeakGaugeGain

namespace IndexGeometry.GEO12.WeakGaugeGain
open SmallDirichlet InteriorLp
open private domainLoc regMul regAdd from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
open P102.U4 (coefficientPartial sobolevUnderlying)
variable {V U : Domain 4} {p : ℝ≥0∞} [Fact (1 ≤ p)]
abbrev Scalar := X → ℝ
abbrev Axis := Fin 4

structure Jet (V : Domain 4) (p : ℝ≥0∞) (u : Scalar) (d : Axis → Scalar)
    (h : Axis → Axis → Scalar) : Prop where
  base : MemLp u p (domainMeasure V)
  grad : ∀ i, MemLp (d i) p (domainMeasure V)
  hess : ∀ i j, MemLp (h i j) p (domainMeasure V)
  first : ∀ i, distributionDerivative {i} (regularDistribution V u) = regularDistribution V (d i)
  second : ∀ i j, distributionDerivative {i} (regularDistribution V (d j)) = regularDistribution V (h i j)

variable {u : Scalar} {d : Axis → Scalar} {h : Axis → Axis → Scalar}

theorem Jet.full (j : Jet V p u d h) (a b : Axis) :
    distributionDerivative {a,b} (regularDistribution V u) = regularDistribution V (h a b) := by
  exact (P102.U4.derivative_add 4 ℝ V {a} {b} _).trans
    ((congrArg (distributionDerivative {a}) (j.first b)).trans (j.second a b))

theorem Jet.realize (j : Jet V p u d h) :
    ∃ w : W ℝ V 2 p, RepresentsOn u w ∧
      (∀ i, ⇑(w.val (d1 i)) =ᵐ[domainMeasure V] d i) ∧
      ∀ i k, ⇑(w.val (d2 i k)) =ᵐ[domainMeasure V] h i k := by
  have step (α : P102.U4.SobolevIndex 4 2) :
      ∃ g : Scalar, MemLp g p (domainMeasure V) ∧
        distributionDerivative α.val (regularDistribution V u) = regularDistribution V g := by
    obtain ⟨a,ha⟩ := α
    change ∃ g : Scalar, _ ∧ distributionDerivative a _ = _
    rcases (show a.card = 0 ∨ a.card = 1 ∨ a.card = 2 by omega) with hz|ho|ht
    · obtain rfl := Multiset.card_eq_zero.mp hz
      exact ⟨u,j.base,P102.U4.derivative_zero _ _ _ _⟩
    · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp ho
      exact ⟨_,j.grad i,j.first i⟩
    · obtain ⟨i,k,rfl⟩ := Multiset.card_eq_two.mp ht
      exact ⟨_,j.hess i k,j.full i k⟩
  choose f hf he using step
  obtain ⟨w,hw,_⟩ := P201.Elliptic.LocalW2p.exists_sobolev_of_weak_derivatives V p u j.base f hf he
  have uniq (α : P102.U4.SobolevIndex 4 2) {g : Scalar} (hg : MemLp g p (domainMeasure V))
      (e : distributionDerivative α.val (regularDistribution V u) = regularDistribution V g) :
      ⇑(w.val α) =ᵐ[domainMeasure V] g :=
    (P102.U4.regular_injectivity 4 ℝ V _ _ (domainLoc (MeasureTheory.Lp.memLp _))
      (domainLoc hg)).mp ((hw.2.2 α).symm.trans e)
  exact ⟨w,hw,fun i => uniq (d1 i) (j.grad i) (j.first i),
    fun i k => uniq (d2 i k) (j.hess i k) (j.full i k)⟩

open P102.U4 in
theorem compact_trace (hp : p ≠ ⊤) (χ : Test ℝ ball) (w : W ℝ ball 2 p) :
    ∃ v : SobolevZero ℝ ball 1 p, ⇑(sobolevUnderlying v.val) =ᵐ[μ]
      fun x => χ x * sobolevUnderlying w x := by
  let P : Idx → W ℝ ball 2 p →L[ℝ] P201Specs.Lp ℝ ball p := fun α =>
    (PiLp.proj 1 _ (⟨α.val,α.property.trans (by decide)⟩ : SobolevIndex 4 2)).comp
      (sobolevSubmodule ℝ ball 2 p).subtypeL
  obtain ⟨J,hJ⟩ := assemble (zeroSobolevIndex 4 1) P (by
    intro α z
    simp only [zeroSobolevIndex,add_zero]
    exact EventuallyEq.rfl)
  obtain ⟨v,hv,_⟩ := exists_sobolev_testProduct χ (J w)
  obtain ⟨r,hr,_,hs⟩ := exists_supportRadius ⟨tsupport χ,χ.hasCompactSupport⟩
    χ.tsupport_subset zero_lt_one
  have hm : v ∈ sobolevZeroSubmodule ℝ ball 1 p := by
    change v ∈ closure (smoothSobolevSubmodule ℝ ball 1 p : Set _)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨v',z,ψ,hv',hz,he,_⟩ := exists_localized_approximation hp χ (J w) hr hε hs
    have eq : v' = v := sobolevUnderlying_injective ball 1 p
      (MeasureTheory.Lp.ext (hv'.trans hv.symm))
    subst v'
    refine ⟨z,⟨ψ,MeasureTheory.Lp.ext ?_⟩,by rwa [dist_comm,dist_eq_norm]⟩
    have hψ : ⇑(testToDomainLp ball p ψ) =ᵐ[μ] ⇑ψ :=
      MemLp.coeFn_toLp (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)
    exact hψ.trans hz.symm
  exact ⟨⟨v,hm⟩,hv.trans ((EventuallyEq.rfl (f := ⇑χ)).mul (hJ w))⟩

def cutoffCoeff (χ : Test ℝ ball) : SmoothCoefficient ℝ ball := ⟨χ,χ.contDiff.contDiffOn⟩
def qχ (χ : Test ℝ ball) (i : Axis) := (coefficientPartial i (cutoffCoeff χ)).val
def hχ (χ : Test ℝ ball) (i k : Axis) :=
  (coefficientPartial i (coefficientPartial k (cutoffCoeff χ))).val

theorem bounded_on_ball {g : Scalar} (hg : Continuous g) : MemLp g ∞ μ := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable A ((ae_restrict_mem ball.isOpen.measurableSet).mono
    fun x hx => hA x (Metric.ball_subset_closedBall hx))

theorem cutoff_bounds (χ : Test ℝ ball) :
    MemLp χ ∞ μ ∧ (∀ i, MemLp (qχ χ i) ∞ μ) ∧ ∀ i k, MemLp (hχ χ i k) ∞ μ := by
  have hq (i) : ContDiff ℝ (⊤ : ℕ∞) (qχ χ i) :=
    (χ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hh (i k) : ContDiff ℝ (⊤ : ℕ∞) (hχ χ i k) :=
    ((hq k).fderiv_right (by simp)).clm_apply contDiff_const
  exact ⟨bounded_on_ball χ.continuous,fun i => bounded_on_ball (hq i).continuous,
    fun i k => bounded_on_ball (hh i k).continuous⟩

theorem Jet.cut (j : Jet ball p u d h) (χ : Test ℝ ball) :
    Jet ball p (⇑χ * u) (fun i => ⇑χ * d i + qχ χ i * u)
      (fun i k => ⇑χ * h i k + (hχ χ i k * u + qχ χ i * d k + qχ χ k * d i)) := by
  obtain ⟨hc,hq,hh⟩ := cutoff_bounds χ
  have mul (g v : Scalar) (hg : MemLp g ∞ μ) (hv : MemLp v p μ) : MemLp (g*v) p μ :=
    hg.mul hv
  have first (i) : distributionDerivative {i} (regularDistribution ball (⇑χ * u)) =
      regularDistribution ball (⇑χ * d i + qχ χ i * u) := by
    rw [regAdd (mul _ _ hc (j.grad i)) (mul _ _ (hq i) j.base)]
    change distributionDerivative _ (regularDistribution ball ((cutoffCoeff χ).val * u)) =
      regularDistribution ball ((cutoffCoeff χ).val * d i) +
      regularDistribution ball ((coefficientPartial i (cutoffCoeff χ)).val * u)
    rw [regMul _ j.base,regMul _ (j.grad i),regMul _ j.base,← j.first,add_comm]
    exact P102.U4.distributionMultiplier_productRule _ _ _
  refine ⟨mul _ _ hc j.base,fun i => (mul _ _ hc (j.grad i)).add (mul _ _ (hq i) j.base),
    fun i k => (mul _ _ hc (j.hess i k)).add (((mul _ _ (hh i k) j.base).add
      (mul _ _ (hq i) (j.grad k))).add (mul _ _ (hq k) (j.grad i))),first,?_⟩
  intro i k
  have A := mul _ _ (hh i k) j.base
  have B := mul _ _ (hq i) (j.grad k)
  have C := mul _ _ (hq k) (j.grad i)
  rw [regAdd (mul _ _ hc (j.grad k)) (mul _ _ (hq k) j.base),
    regAdd (mul _ _ hc (j.hess i k)) ((A.add B).add C),regAdd (A.add B) C,regAdd A B]
  let b := cutoffCoeff χ
  let q := fun i => coefficientPartial i b
  change diffLinear ball {i} (regularDistribution ball (b.val * d k) +
    regularDistribution ball ((q k).val * u)) = regularDistribution ball (b.val * h i k) +
      (regularDistribution ball ((coefficientPartial i (q k)).val * u) +
        regularDistribution ball ((q i).val * d k) + regularDistribution ball ((q k).val * d i))
  rw [map_add,regMul _ (j.grad k),regMul _ j.base,regMul _ (j.hess i k),
    regMul _ j.base,regMul _ (j.grad k),regMul _ (j.grad i),← j.second i k,← j.first i]
  simp only [diffLinear,LinearMap.coe_mk,AddHom.coe_mk,distributionMultiply,distributionDerivative,
    P102.U4.distributionMultiplier_productRule,q]
  abel


theorem Jet.cut_realize (j : Jet ball p u d h) (hp : p ≠ ⊤) (χ : Test ℝ ball) :
    ∃ w : W ℝ ball 2 p,
      (∃ v : P102.U4.SobolevZero ℝ ball 1 p, sobolevUnderlying v.val = sobolevUnderlying w) ∧
      (⇑(w.val d0) =ᵐ[μ] ⇑χ * u) ∧
      (∀ i, ⇑(w.val (d1 i)) =ᵐ[μ] ⇑χ * d i + qχ χ i * u) ∧
      ∀ i k, ⇑(w.val (d2 i k)) =ᵐ[μ]
        ⇑χ * h i k + (hχ χ i k * u + qχ χ i * d k + qχ χ k * d i) := by
  obtain ⟨w,hw,hd,hh⟩ := (j.cut χ).realize
  obtain ⟨z,hz,_⟩ := j.realize
  obtain ⟨v,hv⟩ := compact_trace hp χ z
  exact ⟨w,⟨v,MeasureTheory.Lp.ext (hv.trans
    (((EventuallyEq.rfl (f := ⇑χ)).mul hz.1).trans hw.1.symm))⟩,hw.1,hd,hh⟩

theorem Jet.restrict (j : Jet V p u d h) (hUV : U ≤ V) : Jet U p u d h := by
  have hm : domainMeasure U ≤ domainMeasure V := Measure.restrict_mono hUV le_rfl
  exact ⟨j.base.mono_measure hm,fun i => (j.grad i).mono_measure hm,
    fun i k => (j.hess i k).mono_measure hm,
    fun i => restrictWeakDerivative hUV (domainLoc j.base) (domainLoc (j.grad i)) (j.first i),
    fun i k => restrictWeakDerivative hUV (domainLoc (j.grad k)) (domainLoc (j.hess i k))
      (j.second i k)⟩

theorem Jet.upgrade (j : Jet V low u d h) (hu : MemLp u high (domainMeasure V))
    (hd : ∀ i, MemLp (d i) high (domainMeasure V))
    (hh : ∀ i k, MemLp (h i k) high (domainMeasure V)) :
    Jet V high u d h := ⟨hu,hd,hh,j.first,j.second⟩

section System
variable {n : ℕ} {L : System V n} {K : System U n} {D : Terms n} {t C : ℝ}
    {a : Data 4 n} {b : Axis → Data 4 n} {c : Axis → Axis → Data 4 n}

def Scaled (L : System V n) (K : System U n) (t : ℝ) :=
  (∀ i j x, (K.a i j).val x = (L.a i j).val (t • x)) ∧
  (∀ k l i x, (K.b k l i).val x = t * (L.b k l i).val (t • x)) ∧
  ∀ k l x, (K.c k l).val x = t^2 * (L.c k l).val (t • x)

def Jets (p : ℝ≥0∞) (V : Domain 4) (a : Data 4 n) (b : Axis → Data 4 n)
    (c : Axis → Axis → Data 4 n) :=
  ∀ k, Jet V p (a k) (fun i => b i k) (fun i j => c i j k)

theorem solve_cut (hs : Scaled L K t) (hd : D.Small low C)
    (hj : Jets low ball a b c) (he : ∀ k, ∀ᵐ x ∂μ, residual K D a b c k x = 0)
    (χ : Test ℝ ball) (hf : ∀ k, MemLp (forcing K D (qχ χ) (hχ χ) a b k) high μ) :
    ∃ w : Fields n low, CutEquation L t D (forcing K D (qχ χ) (hχ χ) a b) w ∧
      ∀ k i j, ⇑((w k).val (d2 i j)) =ᵐ[μ]
        ⇑χ * c i j k + (hχ χ i j * a k + qχ χ i * b j k + qχ χ j * b i k) := by
  choose w hz hw h1 h2 using fun k => (hj k).cut_realize ENNReal.ofReal_ne_top χ
  obtain ⟨E,_,heval⟩ := hd
  let f : Forces n low := fun k => ((hf k).mono_exponent low_le_high).toLp _
  have eq (k) : ∀ᵐ x ∂μ, (f + E w) k x = forcing K D (qχ χ) (hχ χ) a b k x + D.eval w k x := by
    filter_upwards [MeasureTheory.Lp.coeFn_add (f k) (E w k),
      ((hf k).mono_exponent low_le_high).coeFn_toLp,heval w k] with x h3 h4 h5
    exact h3.trans (congrArg₂ (· + ·) h4 h5)
  refine ⟨w,⟨f + E w,⟨hz,fun k => ?_⟩,eq⟩,h2⟩
  filter_upwards [eq k,he k,ae_all_iff.mpr hw,ae_all_iff.mpr (fun l => ae_all_iff.mpr (h1 l)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (h2 k i))] with x hx hzero hv hd1 hd2
  have e := cutoff_identity (L := K) (D := D) (u := a) (d := b) χ (qχ χ) (hχ χ) c k x
  rw [hzero,mul_zero,zero_add] at e
  rw [hx,← e]
  simp only [residual, Terms.eval, hv,hd1,hd2,Pi.add_apply,Pi.mul_apply,hs.1,hs.2.1,hs.2.2,
    sub_mul,Finset.sum_sub_distrib]
  simp only [sub_add_sub_comm,Finset.sum_sub_distrib]
  abel

theorem Hessian_gain (hs : Scaled L K t) (hinv : PairAt L t C)
    (hl : D.Small low C) (hh : D.Small high C)
    (hj : Jets low ball a b c) (he : ∀ k, ∀ᵐ x ∂μ, residual K D a b c k x = 0)
    (ha : ∀ k, MemLp (a k) 4 μ) (hb : ∀ i k, MemLp (b i k) 2 μ)
    (hB : ∀ k l i, MemLp (D.B k l i) 4 μ)
    (hU : Metric.closedBall (0 : X) 1 ⊆ U) (χ : Test ℝ ball) :
    ∀ k i j, MemLp (⇑χ * c i j k) high μ := by
  have hcoeff (g : SmoothCoefficient ℝ U) : MemLp g.val ∞ μ := by
    obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn
      (g.property.continuousOn.mono hU)
    exact MemLp.of_bound ((g.property.continuousOn.mono
      (Metric.ball_subset_closedBall.trans hU)).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      A ((ae_restrict_mem ball.isOpen.measurableSet).mono
        fun x hx => hA x (Metric.ball_subset_closedBall hx))
  obtain ⟨_,hq,hH⟩ := cutoff_bounds χ
  have hf := forcing_mem (L := K) hcoeff hB hq hH ha hb
  obtain ⟨w,hw,h2⟩ := solve_cut hs hl hj he χ hf
  obtain ⟨v,_,hv⟩ := cut_gain hinv hl hh hf hw
  intro k i j
  have hmem := (MeasureTheory.Lp.memLp ((v k).val (d2 i j))).ae_eq
    (((hv k (d2 i j)).symm).trans (h2 k i j))
  have high2 : high ≤ 2 :=
    (ENNReal.ofReal_le_ofReal (show (3:ℝ)/2 ≤ 2 by norm_num)).trans (by simp)
  have hrest := ((((hH i j).mul (r := 2) ((ha k).mono_exponent
    (show (2 : ℝ≥0∞) ≤ 4 by norm_num))).add ((hq i).mul (r := 2) (hb j k))).add
      ((hq j).mul (r := 2) (hb i k))).mono_exponent high2
  simpa only [add_sub_cancel_right] using hmem.sub hrest

end System
open InteriorLp.Frame Set

def stretchBy (t : ℝ) (ht : 0 < t) : Change 4 :=
  (LinearEquiv.smulOfNeZero ℝ X t ht.ne').toContinuousLinearEquiv

def disk (t : ℝ) : Domain 4 := ⟨Metric.ball 0 t,Metric.isOpen_ball⟩

theorem disk_match {t : ℝ} (ht : 0 < t) : Matches (stretchBy t ht) (disk t) ball := by
  intro x
  change t • x ∈ Metric.ball 0 t ↔ x ∈ Metric.ball 0 1
  rw [Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,norm_smul,
    Real.norm_of_nonneg ht.le]
  simpa using (show t * ‖x‖ < t * 1 ↔ ‖x‖ < 1 from mul_lt_mul_iff_right₀ ht)

theorem regular_smul {g : Scalar} (hg : MemLp g p (domainMeasure V)) (r : ℝ) :
    regularDistribution V (r • g) = r • regularDistribution V g := by
  ext φ
  rw [smul_apply, P201.Weyl.regular_apply V _ (domainLoc hg),
    P201.Weyl.regular_apply V _ (domainLoc (hg.const_smul r))]
  simp only [Pi.smul_apply,smul_eq_mul,← integral_const_mul,mul_assoc]

theorem pull_smul_deriv {t : ℝ} (ht : 0 < t) {g v : Scalar}
    (hg : MemLp g p (domainMeasure (disk t))) (hv : MemLp v p (domainMeasure (disk t)))
    (i : Axis) (he : distributionDerivative {i} (regularDistribution (disk t) g) =
      regularDistribution (disk t) v) :
    distributionDerivative {i} (regularDistribution ball (g ∘ stretchBy t ht)) =
      regularDistribution ball (t • (v ∘ stretchBy t ht)) := by
  let S := stretchBy t ht
  have m := disk_match ht
  have r := m.symm.reg (m.mem hg)
  rw [show (g ∘ stretchBy t ht) ∘ (stretchBy t ht).symm = g from
    funext fun x => by simp] at r
  have z := (m.symm.reg (m.mem hv))
  rw [show (v ∘ stretchBy t ht) ∘ (stretchBy t ht).symm = v from
    funext fun x => by simp] at z
  have hz := r.deriv i
  rw [ContinuousLinearEquiv.symm_symm] at hz
  have e (k : Axis) : entry (stretchBy t ht) k i = if i = k then t else 0 := by
    change (t • P102.U4.coordinateVector 4 i) k = _
    simp [P102.U4.coordinateVector,eq_comm]
  simp only [grad,e,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,he] at hz
  rw [regular_smul (m.mem hv)]
  apply hz.left_unique
  intro φ
  rw [smul_apply,smul_apply,z φ]
  simp only [smul_eq_mul]
  ring

theorem Jet.stretch {t : ℝ} (ht : 0 < t) (j : Jet (disk t) p u d h) :
    Jet ball p (u ∘ stretchBy t ht) (fun i => t • (d i ∘ stretchBy t ht))
      (fun i k => t^2 • (h i k ∘ stretchBy t ht)) := by
  have m := disk_match ht
  refine ⟨m.mem j.base,fun i => (m.mem (j.grad i)).const_smul _,
    fun i k => (m.mem (j.hess i k)).const_smul _,
    fun i => pull_smul_deriv ht j.base (j.grad i) i (j.first i),?_⟩
  intro i k
  rw [regular_smul (m.mem (j.grad k)),regular_smul (m.mem (j.hess i k))]
  have he := pull_smul_deriv ht (j.grad k) (j.hess i k) i (j.second i k)
  rw [regular_smul (m.mem (j.hess i k))] at he
  exact (map_smul (diffLinear ball {i}) t _).trans
    ((congrArg (t • ·) he).trans (by rw [smul_smul,sq]))

section
variable {n : ℕ} {L : System V n} {D : Terms n}
  {a : Data 4 n} {b : Axis → Data 4 n} {c : Axis → Axis → Data 4 n}

/-- A strong equation a.e., at the initial critical regularity. -/
structure Critical (L : System V n) (D : Terms n) (a : Data 4 n)
    (b : Axis → Data 4 n) (c : Axis → Axis → Data 4 n) : Prop where
  jets : Jets low V a b c
  base : ∀ k, MemLp (a k) 4 (domainMeasure V)
  grad : ∀ i k, MemLp (b i k) 2 (domainMeasure V)
  drift : ∀ k l i, MemLp (D.B k l i) 4 (domainMeasure V)
  potential : ∀ k l, MemLp (D.C k l) 2 (domainMeasure V)
  eq : ∀ k, ∀ᵐ x ∂domainMeasure V, residual L D a b c k x = 0

theorem scaled_system (L : System V n) {t : ℝ} (ht : 0 < t) :
    ∃ K : System (pre (stretchBy t ht) V) n, Scaled L K t := by
  let m := matches_pre (stretchBy t ht) V
  let mul (g : SmoothCoefficient ℝ V) (s : ℝ) : SmoothCoefficient ℝ (pre (stretchBy t ht) V) :=
    ⟨fun x => s * g.val (t • x),contDiffOn_const.mul (m.coeff g).property⟩
  exact ⟨⟨fun i j => m.coeff (L.a i j),fun k l i => mul (L.b k l i) t,
    fun k l => mul (L.c k l) (t^2)⟩,fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem scaled_residual {t : ℝ} (ht : 0 < t) {K : System U n} (hs : Scaled L K t)
    (k : Fin n) (x : X) :
    residual K (dilate t D) (fun l => a l ∘ stretchBy t ht)
      (fun i l => t • (b i l ∘ stretchBy t ht))
      (fun i j l => t^2 • (c i j l ∘ stretchBy t ht)) k x =
    t^2 * residual L D a b c k (t • x) := by
  have e : stretchBy t ht x = t • x := rfl
  simp only [residual,dilate,hs.1,hs.2.1,hs.2.2,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,e,mul_sub,Finset.mul_sum,mul_add]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Critical.cut (H : Critical L D a b c) {t C : ℝ} (ht : 0 < t)
    (hV : Metric.closedBall (0 : X) t ⊆ V) (hinv : PairAt L t C)
    (hl : (dilate t D).Small low C) (hh : (dilate t D).Small high C)
    (χ : Test ℝ ball) :
    ∀ k i j, MemLp (⇑χ * (t^2 • (c i j k ∘ stretchBy t ht))) high μ := by
  obtain ⟨K,hs⟩ := scaled_system L ht
  have m := disk_match ht
  have hsub : disk t ≤ V := Metric.ball_subset_closedBall.trans hV
  have hm : domainMeasure (disk t) ≤ domainMeasure V := Measure.restrict_mono hsub le_rfl
  apply Hessian_gain (a := fun k => a k ∘ stretchBy t ht)
    (b := fun i l => t • (b i l ∘ stretchBy t ht)) hs hinv hl hh
    (fun k => ((H.jets k).restrict hsub).stretch ht) _
    (fun k => m.mem ((H.base k).mono_measure hm))
    (fun i k => (m.mem ((H.grad i k).mono_measure hm)).const_smul _) _ _ χ
  · intro k
    have he : ∀ᵐ x ∂(domainMeasure ball).map (stretchBy t ht), residual L D a b c k x = 0 := by
      rw [m.mapMeasure]
      exact Measure.ae_smul_measure ((H.eq k).filter_mono (ae_mono hm)) _
    filter_upwards [ae_of_ae_map (stretchBy t ht).continuous.measurable.aemeasurable he] with x hx
    change residual L D a b c k (t • x) = 0 at hx
    rw [scaled_residual (a := a) (b := b) (c := c) ht hs,hx,mul_zero]
  · intro k l i
    exact (m.mem ((H.drift k l i).mono_measure hm)).const_smul t
  · intro x hx
    apply hV
    change t • x ∈ Metric.closedBall 0 t
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact mul_le_of_le_one_right ht.le hx

open scoped Topology in
theorem Critical.normal_gain (H : Critical L D a b c) (h0 : (0 : X) ∈ V) (hn : Normal L) :
    ∃ W : Domain 4, (0 : X) ∈ W ∧ W ≤ V ∧ Jets high W a b c := by
  obtain ⟨C,ρ,hC,hρ,hV,hinv⟩ := smoothSystem L h0 hn
  obtain ⟨δ,hδ,hd⟩ := joint_radius n hC.le
  have hsmall := tiny_of_mem D h0 H.drift H.potential hδ
  obtain ⟨t,ht,hlt,hs⟩ := ((show ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t from
    self_mem_nhdsWithin).and (((gt_mem_nhds hρ : ∀ᶠ t in 𝓝 0, t < ρ).and hsmall).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨hl,hh⟩ := hd _ (hs ht)
  have htV := (Metric.closedBall_subset_closedBall hlt.le).trans hV
  have hb : (0 : X) ∈ ball := Metric.mem_ball_self zero_lt_one
  obtain ⟨χ,_,U,hU,hUb,hχ⟩ := P102.U4.cutoff 4 ball
    ⟨{0},isCompact_singleton⟩ (singleton_subset_iff.mpr hb)
  have hcut := H.cut ht htV (hinv t ht hlt.le) hl hh χ
  let S := stretchBy t ht
  let W := pre S.symm U
  have hWV : W ≤ V := by
    intro x hx
    have h := (disk_match ht).symm x
    exact htV (Metric.ball_subset_closedBall (h.mp (hUb hx)))
  have hWU : Matches S.symm U W := matches_pre _ _
  have hW : (0 : X) ∈ W := by
    change S.symm 0 ∈ U
    rw [map_zero]
    exact hU rfl
  refine ⟨W,hW,hWV,fun k => ?_⟩
  have hμ : domainMeasure W ≤ domainMeasure V := Measure.restrict_mono hWV le_rfl
  have : IsFiniteMeasure (domainMeasure W) := by
    have h : W ≤ disk t := fun x hx => ((disk_match ht).symm x).mp (hUb hx)
    exact ⟨by rw [domainMeasure,Measure.restrict_apply_univ]
              exact (measure_mono (show (W : Set X) ⊆ Metric.ball 0 t from h)).trans_lt
                measure_ball_lt_top⟩
  have h2 : high ≤ 2 :=
    (ENNReal.ofReal_le_ofReal (show (3:ℝ)/2 ≤ 2 by norm_num)).trans (by simp)
  refine ((H.jets k).restrict hWV).upgrade
    (((H.base k).mono_measure hμ).mono_exponent (h2.trans (by norm_num)))
    (fun i => ((H.grad i k).mono_measure hμ).mono_exponent h2) ?_
  intro i j
  have hg : MemLp (c i j k ∘ S) high (domainMeasure U) := by
    have hm : domainMeasure U ≤ μ := Measure.restrict_mono hUb le_rfl
    apply (((hcut k i j).mono_measure hm).const_smul (t^2)⁻¹).ae_eq
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    simp only [Pi.smul_apply,Pi.mul_apply,hχ x hx,smul_eq_mul,one_mul]
    exact inv_mul_cancel_left₀ (by positivity : t^2 ≠ 0) _
  simpa [Function.comp_def] using hWU.mem hg

end

namespace Linear
variable {S : Change 4}

def mix {E : Type} [AddCommMonoid E] [Module ℝ E] (S : Change 4) (v : Axis → E)
    (i : Axis) : E := ∑ k, entry S k i • v k

theorem cancel_entry (S : Change 4) (i j : Axis) :
    ∑ k, entry S i k * entry S.symm k j = if i = j then 1 else 0 := by
  have e := (EuclideanSpace.basisFun Axis ℝ).sum_repr (S.symm (P102.U4.coordinateVector 4 j))
  have he := congrArg (fun v => S v i) e
  simp only [map_sum,map_smul,S.apply_symm_apply,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] at he
  simpa [entry,P102.U4.coordinateVector,mul_comm,eq_comm] using he

theorem unmix {E : Type} [AddCommMonoid E] [Module ℝ E] (S : Change 4) (v : Axis → E)
    (i : Axis) : mix S.symm (mix S v) i = v i := by
  simp only [mix,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have e (j : Axis) : ∑ k, entry S.symm k i * entry S j k =
      if j = i then 1 else 0 := by simp_rw [mul_comm (entry S.symm _ i)]; exact cancel_entry S j i
  simp [e,ite_smul]

omit [Fact (1 ≤ p)] in
theorem mix_mem {v : Axis → Scalar} (S : Change 4)
    (hv : ∀ i, MemLp (v i) p (domainMeasure V)) (i : Axis) :
    MemLp (mix S v i) p (domainMeasure V) :=
  memLp_finsetSum' _ fun j _ => (hv j).const_smul _

theorem reg_mix {v : Axis → Scalar} (S : Change 4)
    (hv : ∀ i, MemLp (v i) p (domainMeasure V)) (i : Axis) :
    regularDistribution V (mix S v i) = mix S (fun k => regularDistribution V (v k)) i := by
  unfold mix
  refine Eq.trans (P201.Heat.regularDistribution_sum Finset.univ (fun k => entry S k i • v k) (fun k _ => domainLoc ((hv k).const_smul _))) ?_
  exact Finset.sum_congr rfl fun k _ => regular_smul (hv k) _

theorem pull_first (m : Matches S V U) (hu : MemLp u p (domainMeasure V))
    (hd : ∀ i, MemLp (d i) p (domainMeasure V))
    (he : ∀ i, distributionDerivative {i} (regularDistribution V u) = regularDistribution V (d i))
    (i : Axis) :
    distributionDerivative {i} (regularDistribution U (u ∘ S)) =
      regularDistribution U (mix S (fun k => d k ∘ S) i) := by
  have e (k) : mix S.symm (fun j => distributionDerivative {j} (regularDistribution U (u ∘ S))) k =
      regularDistribution U (d k ∘ S) := by
    have h := (m.reg hu).deriv k
    rw [he k] at h
    exact h.unique (m.reg (hd k))
  rw [reg_mix S (fun k => m.mem (hd k))]
  simp_rw [← e]
  exact (unmix S.symm (fun j => distributionDerivative {j} (regularDistribution U (u ∘ S))) i).symm

def pull2 (S : Change 4) (h : Axis → Axis → Scalar) (i j : Axis) :=
  mix S (fun k => mix S (fun l => h k l ∘ S) j) i

theorem pull_jet (m : Matches S V U) (j : Jet V p u d h) :
    Jet U p (u ∘ S) (mix S (fun k => d k ∘ S)) (pull2 S h) := by
  have hd (i) := m.mem (j.grad i)
  have hh (i k) := m.mem (j.hess i k)
  refine ⟨m.mem j.base,mix_mem S hd,fun i k => mix_mem S (fun l => mix_mem S (hh l) k) i,
    pull_first m j.base j.grad j.first,?_⟩
  intro i k
  have he (l) := pull_first m (j.grad l) (fun a => j.hess a l) (fun a => j.second a l) i
  have e (l) : diffLinear U {i} (regularDistribution U (d l ∘ S)) =
      mix S (fun a => regularDistribution U (h a l ∘ S)) i :=
    (he l).trans (reg_mix S (fun a => hh a l) i)
  rw [reg_mix S hd,pull2,reg_mix S (fun l => mix_mem S (hh l) k)]
  simp_rw [reg_mix S (hh _) k]
  change diffLinear U {i} _ = _
  simp only [mix,map_sum,map_smul,e,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _


def dual (S : Change 4) (a : Axis → ℝ) (i : Axis) : ℝ :=
  ∑ j, entry S.symm i j * a j

theorem contract (S : Change 4) (a b : Axis → ℝ) :
    (∑ i, dual S a i * mix S b i) = ∑ i, a i * b i := by
  simp only [dual,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h : ∑ j, entry S.symm j i * mix S b j = b i := by
    simpa only [mix,smul_eq_mul] using unmix S b i
  conv_rhs => rw [← h]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def dual2 (S : Change 4) (a : Axis → Axis → ℝ) (i j : Axis) :=
  dual S (fun l => dual S (fun k => a k l) i) j

theorem contract2 (S : Change 4) (a b : Axis → Axis → ℝ) :
    (∑ i, ∑ j, dual2 S a i j * mix S (fun k => mix S (b k) j) i) =
      ∑ i, ∑ j, a i j * b i j := by
  have e (i j) : mix S (fun k => mix S (b k) j) i =
      mix S (fun l => mix S (fun k => b k l) i) j := by
    simp only [mix,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  simp_rw [e, dual2,contract]
  rw [Finset.sum_comm]
  simp_rw [contract]
  exact Finset.sum_comm

theorem mix_apply (S : Change 4) (v : Axis → Scalar) (i : Axis) (x : X) :
    mix S v i x = mix S (fun k => v k x) i := by simp [mix,Finset.sum_apply]

theorem dual_sub (S : Change 4) (a b : Axis → ℝ) (i : Axis) :
    dual S a i - dual S b i = dual S (fun k => a k - b k) i := by
  simp [dual,mul_sub,Finset.sum_sub_distrib]

variable {n : ℕ}
def transform (S : Change 4) (L : System V n) : System (pre S V) n where
  a i j := ⟨fun x => dual2 S (fun k l => (L.a k l).val (S x)) i j, by
    simp only [dual2,dual]
    apply ContDiffOn.sum
    intro l _
    apply ContDiffOn.mul contDiffOn_const
    apply ContDiffOn.sum
    intro k _
    exact contDiffOn_const.mul ((matches_pre S V).coeff (L.a k l)).property⟩
  b k l i := ⟨fun x => dual S (fun j => (L.b k l j).val (S x)) i, by
    unfold dual
    apply ContDiffOn.sum
    intro j _
    exact contDiffOn_const.mul ((matches_pre S V).coeff (L.b k l j)).property⟩
  c k l := (matches_pre S V).coeff (L.c k l)

def terms (S : Change 4) (D : Terms n) : Terms n where
  B k l i x := dual S (fun j => D.B k l j (S x)) i
  C k l := D.C k l ∘ S

def gradData (S : Change 4) (b : Axis → Data 4 n) (i : Axis) (k : Fin n) :=
  mix S (fun j => b j k ∘ S) i
def hessData (S : Change 4) (c : Axis → Axis → Data 4 n) (i j : Axis) (k : Fin n) :=
  pull2 S (fun r s => c r s k) i j

theorem residual_change (L : System V n) (D : Terms n) (a : Data 4 n)
    (b : Axis → Data 4 n) (c : Axis → Axis → Data 4 n) (k : Fin n) (x : X) :
    residual (transform S L) (terms S D) (fun l => a l ∘ S)
      (gradData S b) (hessData S c) k x = residual L D a b c k (S x) := by
  simp only [residual,transform,terms,gradData,hessData,pull2,mix_apply,
    Function.comp_apply,Matches.coeff,dual_sub]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => congrArg (· + _) (contract S
      (fun j => (L.b k l j).val (S x) - D.B k l j (S x)) (fun i => b i l (S x)))
  · exact contract2 S _ (fun i j => c i j k (S x))


variable {L : System V n} {D : Terms n} {a : Data 4 n} {b : Axis → Data 4 n}
    {c : Axis → Axis → Data 4 n}

theorem pull (S : Change 4) (H : Critical L D a b c) :
    Critical (transform S L) (terms S D) (fun k => a k ∘ S) (gradData S b) (hessData S c) := by
  have m := matches_pre S V
  refine ⟨fun k => pull_jet m (H.jets k),fun k => m.mem (H.base k),
    fun i k => mix_mem S (fun j => m.mem (H.grad j k)) i,?_,
    fun k l => m.mem (H.potential k l),?_⟩
  · intro k l i
    exact memLp_finsetSum Finset.univ (fun j _ => (m.mem (H.drift k l j)).const_mul (entry S.symm i j))
  · intro k
    have he : ∀ᵐ x ∂(domainMeasure (pre S V)).map S, residual L D a b c k x = 0 := by
      rw [m.mapMeasure]
      exact Measure.ae_smul_measure (H.eq k) _
    filter_upwards [ae_of_ae_map S.continuous.measurable.aemeasurable he] with x hx
    exact (residual_change L D a b c k x).trans hx

theorem chooseFrame (h0 : (0 : X) ∈ V)
    (hs : ∀ i j, (L.a i j).val 0 = (L.a j i).val 0)
    {lam : ℝ} (hl : 0 < lam) (he : L.EllipticOn V lam) :
    ∃ S : Change 4, Normal (transform S L) := by
  let A : SymbolMatrix 4 := fun i j => (L.a i j).val 0
  obtain ⟨B,hB⟩ := (finite_range (fun ij : Axis × Axis => ‖A ij.1 ij.2‖)).bddAbove
  have ha : A ∈ symbols 4 lam B := ⟨fun i j => hB (mem_range_self (i,j)),he 0 h0⟩
  obtain ⟨S,hS⟩ := normalize hl ha
  refine ⟨S,fun i j => ?_⟩
  change dual2 S (fun k l => (L.a k l).val (S 0)) i j = unitMatrix 4 i j
  rw [map_zero,← hS i j]
  simp only [dual2,dual,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have ee : sym A k l = (L.a k l).val 0 := by
    simp only [sym,Matrix.of_apply,A]
    rw [hs k l]
    ring
  rw [ee]
  ring

theorem gain_center (H : Critical L D a b c) (h0 : (0 : X) ∈ V)
    (hs : ∀ i j, (L.a i j).val 0 = (L.a j i).val 0)
    {lam : ℝ} (hl : 0 < lam) (he : L.EllipticOn V lam) :
    ∃ W : Domain 4, (0 : X) ∈ W ∧ W ≤ V ∧
      ∀ k, ∃ d h, Jet W high (a k) d h := by
  obtain ⟨S,hn⟩ := chooseFrame h0 hs hl he
  have hS : (0 : X) ∈ pre S V := by change S 0 ∈ V; rwa [map_zero]
  obtain ⟨Y,hy,hY,hj⟩ := (pull S H).normal_gain hS hn
  let W := pre S.symm Y
  have hw : (0 : X) ∈ W := by change S.symm 0 ∈ Y; rwa [map_zero]
  have hwV : W ≤ V := by
    intro x hx
    have e : S (S.symm x) ∈ V := hY hx
    rwa [S.apply_symm_apply] at e
  refine ⟨W,hw,hwV,fun k => ?_⟩
  have j := pull_jet (matches_pre S.symm Y) (hj k)
  rw [show (a k ∘ S) ∘ S.symm = a k by ext x; simp] at j
  exact ⟨_,_,j⟩
end Linear
namespace Shift
def back (x : X) (V : Domain 4) : Domain 4 :=
  ⟨(x + ·) ⁻¹' (V : Set X),V.isOpen.preimage (continuous_const.add continuous_id)⟩

theorem map (x : X) (V : Domain 4) :
    (domainMeasure (back x V)).map (x + ·) = domainMeasure V := by
  change (volume.restrict ((x + ·) ⁻¹' (V : Set X))).map (x + ·) = _
  rw [← Measure.restrict_map (by fun_prop) V.isOpen.measurableSet,
    Measure.IsAddLeftInvariant.map_add_left_eq_self]

omit [Fact (1 ≤ p)] in
theorem mem (x : X) (hu : MemLp u p (domainMeasure V)) :
    MemLp (u ∘ (x + ·)) p (domainMeasure (back x V)) :=
  (show MemLp u p ((domainMeasure (back x V)).map (x + ·)) by rwa [map]).comp_of_map
    (by fun_prop)

def test (x : X) (φ : Test ℝ (back x V)) : Test ℝ V :=
  ⟨φ ∘ (-x + ·),φ.contDiff.comp (contDiff_const.add contDiff_id),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addLeft (-x)), by
      have he : tsupport (φ ∘ (-x + ·)) = (-x + ·) ⁻¹' tsupport φ :=
        ((Homeomorph.addLeft (-x)).isOpenMap.preimage_closure_eq_closure_preimage
          (Homeomorph.addLeft (-x)).continuous (Function.support φ)).symm
      rw [he]
      intro y hy
      have h : x + (-x + y) ∈ V := φ.tsupport_subset hy
      simpa using h⟩

theorem test_grad (x : X) (φ : Test ℝ (back x V)) (i : Axis) :
    P102.U4.testPartialWord V [i] (test x φ) =
      test x (P102.U4.testPartialWord (back x V) [i] φ) := by
  ext y
  rw [P102.U4.testPartialWord_coe]
  change fderiv ℝ (φ ∘ (-x + ·)) y _ =
    P102.U4.testPartialWord (back x V) [i] φ (-x + y)
  have e : HasFDerivAt (fun z : X => -x + z) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_add (-x)
  rw [fderiv_comp y (φ.contDiff.differentiable (by simp) _) e.differentiableAt,
    e.fderiv,P102.U4.testPartialWord_coe]
  rfl

theorem reg (x : X) (hu : MemLp u p (domainMeasure V)) (φ : Test ℝ (back x V)) :
    regularDistribution (back x V) (u ∘ (x + ·)) φ = regularDistribution V u (test x φ) := by
  rw [P102.U4.regular_pairing 4 ℝ _ _ (domainLoc (mem x hu)) φ,
    P102.U4.regular_pairing 4 ℝ _ _ (domainLoc hu) (test x φ)]
  let g := fun y => u y * test x φ y
  have he : (fun z => (u ∘ (x + ·)) z * φ z) = g ∘ (x + ·) := by
    funext z
    change u (x + z) * φ z = u (x + z) * φ (-x + (x + z))
    rw [neg_add_cancel_left]
  rw [he]
  change (∫ z, g (x + z) ∂domainMeasure (back x V)) = _
  have hm : MeasurableEmbedding (x + ·) := (Homeomorph.addLeft x).measurableEmbedding
  rw [← hm.integral_map,map]

theorem deriv (x : X) {v : Scalar} (hu : MemLp u p (domainMeasure V))
    (hv : MemLp v p (domainMeasure V)) (i : Axis)
    (he : distributionDerivative {i} (regularDistribution V u) = regularDistribution V v) :
    distributionDerivative {i} (regularDistribution (back x V) (u ∘ (x + ·))) =
      regularDistribution (back x V) (v ∘ (x + ·)) := by
  ext φ
  rw [derivativeTest,reg x hu,reg x hv,← he,derivativeTest,test_grad]

theorem jet (x : X) (j : Jet V p u d h) :
    Jet (back x V) p (u ∘ (x + ·)) (fun i => d i ∘ (x + ·)) (fun i k => h i k ∘ (x + ·)) :=
  ⟨mem x j.base,fun i => mem x (j.grad i),fun i k => mem x (j.hess i k),
    fun i => deriv x j.base (j.grad i) i (j.first i),
    fun i k => deriv x (j.grad k) (j.hess i k) i (j.second i k)⟩

variable {n : ℕ}
def coeff (x : X) (g : SmoothCoefficient ℝ V) : SmoothCoefficient ℝ (back x V) :=
  ⟨g.val ∘ (x + ·),g.property.comp (contDiffOn_const.add contDiffOn_id) (fun _ h => h)⟩
def system (x : X) (L : System V n) : System (back x V) n where
  a i j := coeff x (L.a i j)
  b k l i := coeff x (L.b k l i)
  c k l := coeff x (L.c k l)
def terms (x : X) (D : Terms n) : Terms n where
  B k l i := D.B k l i ∘ (x + ·)
  C k l := D.C k l ∘ (x + ·)

variable {L : System V n} {D : Terms n} {a : Data 4 n} {b : Axis → Data 4 n}
    {c : Axis → Axis → Data 4 n}

theorem pull (x : X) (H : Critical L D a b c) :
    Critical (system x L) (terms x D) (fun k => a k ∘ (x + ·))
      (fun i k => b i k ∘ (x + ·)) (fun i j k => c i j k ∘ (x + ·)) := by
  refine ⟨fun k => jet x (H.jets k),fun k => mem x (H.base k),
    fun i k => mem x (H.grad i k),fun k l i => mem x (H.drift k l i),
    fun k l => mem x (H.potential k l),fun k => ?_⟩
  have he : ∀ᵐ y ∂(domainMeasure (back x V)).map (x + ·), residual L D a b c k y = 0 := by
    rw [map]
    exact H.eq k
  exact ae_of_ae_map (by fun_prop) he

end Shift

variable {n : ℕ} {L : System V n} {D : Terms n} {a : Data 4 n} {b : Axis → Data 4 n}
    {c : Axis → Axis → Data 4 n}

theorem Critical.gain (H : Critical L D a b c) {x : X} (hx : x ∈ V)
    (hs : ∀ i j, (L.a i j).val x = (L.a j i).val x)
    {lam : ℝ} (hl : 0 < lam) (he : L.EllipticOn V lam) :
    ∃ W : Domain 4, x ∈ W ∧ RelativelyCompactIn W V ∧
      ∃ w : Fin n → P201Specs.W ℝ W 2 high, ∀ k, RepresentsOn (a k) (w k) := by
  have h0 : (0 : X) ∈ Shift.back x V := by change x + 0 ∈ V; rwa [add_zero]
  have hs' (i j) : ((Shift.system x L).a i j).val 0 = ((Shift.system x L).a j i).val 0 := by
    change (L.a i j).val (x+0) = (L.a j i).val (x+0)
    rw [add_zero,hs]
  obtain ⟨Y,hY,hsub,hj⟩ := Linear.gain_center (Shift.pull x H) h0 hs' hl
    (fun y hy => he (x+y) hy)
  let Z := Shift.back (-x) Y
  have hxZ : x ∈ Z := by change -x + x ∈ Y; rwa [neg_add_cancel]
  have hZ : Z ≤ V := by
    intro y hy
    have h : x + (-x + y) ∈ V := hsub hy
    simpa using h
  obtain ⟨W,hW,hxW⟩ := P102.U4.DifferenceQuotient.exists_relativelyCompact_open
    (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hxZ)
  have hWZ : W ≤ Z := fun _ h => hW.2 (subset_closure h)
  have ex (k) : ∃ w : P201Specs.W ℝ W 2 high, RepresentsOn (a k) w := by
    obtain ⟨d,h,j⟩ := hj k
    have j' := (Shift.jet (-x) j).restrict hWZ
    rw [show (a k ∘ (x + ·)) ∘ (-x + ·) = a k by ext y; simp] at j'
    obtain ⟨w,hw,_⟩ := j'.realize
    exact ⟨w,hw⟩
  choose w hw using ex
  exact ⟨W,hxW rfl,⟨hW.1,hW.2.trans hZ⟩,w,hw⟩


def Rep (V : Domain 4) (f : Scalar) (T : Distribution ℝ V) :=
  LocallyIntegrableOn f V volume ∧ regularDistribution V f = T

namespace Rep
variable {f g : Scalar} {T R : Distribution ℝ V}

theorem sub (hf : Rep V f T) (hg : Rep V g R) : Rep V (f-g) (T-R) :=
  ⟨hf.1.sub hg.1,(P201.Heat.regularDistribution_sub hf.1 hg.1).trans
    (congrArg₂ (· - ·) hf.2 hg.2)⟩

theorem add (hf : Rep V f T) (hg : Rep V g R) : Rep V (f+g) (T+R) := by
  have e : regularDistribution V (-g) = -R := by
    rw [← hg.2]
    ext φ
    rw [P201.Weyl.regular_apply V _ hg.1.neg,neg_apply,P201.Weyl.regular_apply V _ hg.1]
    simp [neg_mul,integral_neg]
  simpa using hf.sub (show Rep V (-g) (-R) from ⟨hg.1.neg,e⟩)

theorem sum {ι : Type} [Fintype ι] {f : ι → Scalar} {T : ι → Distribution ℝ V}
    (h : ∀ i, Rep V (f i) (T i)) : Rep V (fun x => ∑ i, f i x) (∑ i, T i) := by
  rw [show (fun x => ∑ i, f i x) = ∑ i, f i by ext; simp]
  exact ⟨Finset.sum_induction f (fun g => LocallyIntegrableOn g V volume) (fun _ _ => LocallyIntegrableOn.add) locallyIntegrableOn_zero (fun i _ => (h i).1),
    (P201.Heat.regularDistribution_sum _ _ (fun i _ => (h i).1)).trans
      (Finset.sum_congr rfl fun i _ => (h i).2)⟩

theorem mul (hf : MemLp f p (domainMeasure V)) (h : regularDistribution V f = T)
    (g : SmoothCoefficient ℝ V) : Rep V (fun x => g.val x * f x) (distributionMultiply g T) := by
  obtain ⟨hm,he⟩ := localProduct (q := p) Fact.out g (u := f) (Ω := V)
    (fun _ hU => hf.mono_measure (Measure.restrict_mono
      (fun _ hx => hU.2 (subset_closure hx)) le_rfl))
  exact ⟨hm.locallyIntegrableOn Fact.out,he.trans (congrArg (distributionMultiply g) h)⟩

end Rep

def strong (L : System V n) (a : Data 4 n) (b : Axis → Data 4 n)
    (c : Axis → Axis → Data 4 n) (k : Fin n) (x : X) :=
  (∑ l, ((∑ i, (L.b k l i).val x * b i l x) + (L.c k l).val x * a l x)) -
    ∑ i, ∑ j, (L.a i j).val x * c i j k x

theorem strong_rep (L : System V n) (hj : Jets low V a b c) (k : Fin n) :
    Rep V (strong L a b c k) (L.apply (fun l => regularDistribution V (a l)) k) := by
  unfold System.apply strong
  rw [add_comm,← sub_eq_add_neg]
  exact (Rep.sum (fun l =>
    (Rep.sum (fun i => Rep.mul ((hj l).grad i) ((hj l).first i).symm (L.b k l i))).add
      (Rep.mul (hj l).base rfl (L.c k l)))).sub
        (Rep.sum (fun i => Rep.sum (fun j =>
          Rep.mul ((hj k).hess i j) ((hj k).full i j).symm (L.a i j))))

theorem restrict_system (h : U ≤ V) (ha : ∀ k, LocallyIntegrableOn (a k) V volume)
    {f : Data 4 n} (hf : ∀ k, LocallyIntegrableOn (f k) V volume)
    (he : ∀ k, L.apply (fun l => regularDistribution V (a l)) k = regularDistribution V (f k))
    (k : Fin n) :
    (L.onDomain h).apply (fun l => regularDistribution U (a l)) k = regularDistribution U (f k) := by
  have eq := (congrArg (P102.U4.restrictDistribution h) (he k)).trans
    (P201.Weyl.regular_restriction h _ (hf k))
  rw [L.apply_decomposition] at eq
  refine Eq.trans ?_ eq
  rw [(L.onDomain h).apply_decomposition,← L.restrictDerivativePart h a ha]
  have r (T R : Distribution ℝ V) : P102.U4.restrictDistribution h (T+R) =
      P102.U4.restrictDistribution h T + P102.U4.restrictDistribution h R :=
    map_add (P102.U4.distributionRestriction h) _ _
  rw [r]
  congr 1
  refine Eq.trans ?_ (map_sum (P102.U4.distributionRestriction h) _ _).symm
  exact Finset.sum_congr rfl fun l _ => ((restrictProduct h (L.c k l) _).trans
    (congrArg (distributionMultiply (cutCoeff h (L.c k l)))
      (P201.Weyl.regular_restriction h _ (ha l)))).symm


theorem residual_zero {N : Nonlinearity V n} (ha : ∀ k, LocallyIntegrableOn (a k) V volume)
    (hU : U ≤ V) (hj' : Jets low U a b c)
    (hf : ∀ k, LocallyMemLp V low (N.apply a b k))
    (he : ∀ k, L.apply (fun l => regularDistribution V (a l)) k =
      regularDistribution V (N.apply a b k)) (k : Fin n) :
    ∀ᵐ x ∂domainMeasure U, residual (L.onDomain hU) (frozenTerms N a) a b c k x = 0 := by
  have hf' (l) := (hf l).locallyIntegrableOn (show 1 ≤ low from Fact.out)
  have eq := restrict_system hU ha hf' he k
  have hr := strong_rep (L.onDomain hU) hj' k
  have hae := (P102.U4.regular_injectivity 4 ℝ U _ _ hr.1
    ((hf' k).mono_set hU)).mp (hr.2.trans eq)
  filter_upwards [hae] with x hx
  change strong _ _ _ _ _ _ = N.apply a b k x at hx
  unfold residual frozenTerms
  simp only [sub_mul,Finset.sum_sub_distrib,sub_add_sub_comm]
  unfold strong Nonlinearity.apply at hx
  linarith

theorem Jet.of_rep {w : W ℝ V 2 p} (hw : RepresentsOn u w)
    (hd : ∀ i, MemLp (d i) p (domainMeasure V))
    (he : ∀ i, distributionDerivative {i} (regularDistribution V u) = regularDistribution V (d i)) :
    Jet V p u d (fun i k => ⇑(w.val (d2 i k))) := by
  refine ⟨(MeasureTheory.Lp.memLp _).ae_eq hw.1,hd,fun _ _ => MeasureTheory.Lp.memLp _,he,?_⟩
  intro i k
  rw [← he k]
  exact (P102.U4.derivative_add 4 ℝ V {i} {k} _).symm.trans (hw.2.2 (d2 i k))

namespace Entry
open P102.U4 (TestSpace testPartialWord complexifyTest sobolevDerivative domainLp_locallyIntegrable)
open P102.Sobolev (firstIndex)
open P102.U4.ACL (integrable_test_mul weak_iff_test_identity)

theorem complex_deriv (i : Axis) (φ : Test ℝ V) :
    testPartialWord V [i] (complexifyTest V φ) =
      complexifyTest V (testPartialWord V [i] φ) := by
  ext x
  rw [P102.U4.testPartialWord_coe,P102.U4.complexifyTest_apply,P102.U4.testPartialWord_coe]
  change fderiv ℝ (Complex.ofRealCLM ∘ φ) x (P102.U4.coordinateVector 4 i) = _
  rw [fderiv_comp x (Complex.ofRealCLM.differentiable _) (φ.contDiff.differentiable (by simp) _),
    Complex.ofRealCLM.fderiv]
  rfl

variable {J : Type} [Fintype J]

theorem linear_weak (F : (J → ℂ) →L[ℝ] ℝ) (z : J → W ℂ V 1 2) (i : Axis) :
    distributionDerivative {i} (regularDistribution V (fun x => F (fun j => sobolevUnderlying (z j) x))) =
    regularDistribution V (fun x => F (fun j => sobolevDerivative (z j) (firstIndex i) x)) := by
  let A := fun x j => sobolevUnderlying (z j) x
  let B := fun x j => sobolevDerivative (z j) (firstIndex i) x
  have ha : MemLp A 2 (domainMeasure V) := MemLp.of_eval fun _ => MeasureTheory.Lp.memLp _
  have hb : MemLp B 2 (domainMeasure V) := MemLp.of_eval fun _ => MeasureTheory.Lp.memLp _
  apply (weak_iff_test_identity i (domainLoc (F.comp_memLp' ha)) (domainLoc (F.comp_memLp' hb))).mpr
  intro φ
  let ψ := testPartialWord V [i] φ
  have int (f : X → J → ℂ) (hf : MemLp f 2 (domainMeasure V)) (η : Test ℝ V) :
      Integrable (fun x => η x • f x) volume :=
    Integrable.of_eval fun j => integrable_test_mul (complexifyTest V η)
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hf.eval j).locallyIntegrable (by norm_num)))
  have eq : (∫ x, φ x • B x) = -(∫ x, ψ x • A x) := by
    ext j
    rw [eval_integral (int B hb φ).eval,Pi.neg_apply,eval_integral (int A ha ψ).eval]
    have he := (weak_iff_test_identity i (domainLp_locallyIntegrable V 2 (sobolevUnderlying (z j)))
      (domainLp_locallyIntegrable V 2 (sobolevDerivative (z j) (firstIndex i)))).mp
        (P102.U4.sobolev_derivative_distribution V 1 2 (z j) (firstIndex i)) (complexifyTest V φ)
    rw [complex_deriv] at he
    exact he
  have hF := congrArg F eq
  rw [map_neg,← F.integral_comp_comm (int B hb φ),← F.integral_comp_comm (int A ha ψ)] at hF
  simp only [map_smul,smul_eq_mul] at hF
  exact hF

open GaugeSpaces hiding X
variable {r : ℕ}

theorem coordinate_weak (e : Coordinates r n) (a : Axis → Coeff V 2 r 1) (k : Fin n) (i : Axis) :
    distributionDerivative {i} (regularDistribution V (components e a k)) =
      regularDistribution V (gradients e a i k) := by
  let J := Axis × Fin r × Fin r
  let T : (J → ℂ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v => e (fun l => Matrix.of (fun j s => v (l,j,s)))
      map_add' := fun v w => map_add e (fun l => Matrix.of (fun j s => v (l,j,s)))
        (fun l => Matrix.of (fun j s => w (l,j,s)))
      map_smul' := fun c v => map_smul e c (fun l => Matrix.of (fun j s => v (l,j,s))) }
  exact linear_weak ((ContinuousLinearMap.proj k).comp T.toContinuousLinearMap)
    (fun j => a j.1 j.2.1 j.2.2) i

end Entry
open GaugeSpaces hiding X

theorem expanded_gain {r : ℕ} (e : Coordinates r n) (A : Axis → Coeff V 2 r 1)
    {m : MetricField} (hm : MetricOn V m)
    (hex : Expanded V m (components e A) (gradients e A)) :
    LocalW2 V low (components e A) ∧ LocalW2 V high (components e A) := by
  have hfirst := component_first e A hm hex
  refine ⟨hfirst,?_⟩
  obtain ⟨L,N,hL,hf,he⟩ := hex
  intro x hx
  obtain ⟨U,hxU,hU,w,hw⟩ := hfirst x hx
  have h : U ≤ V := fun _ hy => hU.2 (subset_closure hy)
  have : IsFiniteMeasure (domainMeasure U) :=
    ⟨by rw [domainMeasure,Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
  have ha (k) : LocallyIntegrableOn (components e A k) V volume :=
    (component_four e A k).locallyIntegrableOn (by norm_num)
  have hd := gradients_mem e A
  have hb (i k) := (hd i k).mono_measure
    (show domainMeasure U ≤ domainMeasure V from Measure.restrict_mono h le_rfl)
  have hl : low ≤ 2 := (ENNReal.ofReal_le_ofReal (show (4:ℝ)/3 ≤ 2 by norm_num)).trans (by simp)
  let H := fun i j k => ⇑((w k).val (d2 i j))
  have hj : Jets low U (components e A) (gradients e A) H := fun k =>
    Jet.of_rep (hw k) (fun i => (hb i k).mono_exponent hl)
      (fun i => restrictWeakDerivative h (ha k) (domainLoc (hd i k))
        (Entry.coordinate_weak e A k i))
  obtain ⟨hB,hC,_⟩ := local_nonlinearity e A N hU
  have hc : Critical (L.onDomain h) (frozenTerms N (components e A))
      (components e A) (gradients e A) H :=
    ⟨hj,fun k => component_four e A k U hU,hb,hB,hC,residual_zero ha h hj hf he⟩
  obtain ⟨lam,hlam,hell⟩ := ellipticity hU hm hL
  have hs (i j) : (L.a i j).val x = (L.a j i).val x := by
    rw [hL i j x hx,hL j i x hx]
    simpa using congrArg (fun M => M j i) (hm.1 x hx).inv.isHermitian.eq
  obtain ⟨Y,hxY,hY,v,hv⟩ := hc.gain hxU hs hlam hell
  exact ⟨Y,hxY,⟨hY.1,hY.2.trans h⟩,v,hv⟩


namespace Weak
open Gauge (Mat StructureGroup)
open P102.U4 (testPartialWord)
variable {r : ℕ} {G : StructureGroup r} {Z : Gauge.Mat r} {m : MetricField}
  {A : Axis → Coeff V 2 r 1}

def probe (φ : P201Specs.Test ℝ V) (Z : Gauge.Mat r) (x : X) := φ x • Z

theorem isTest (φ : P201Specs.Test ℝ V) (hZ : Z ∈ G.lie) :
    GaugeSpaces.Test V G (probe φ Z) := by
  have h : tsupport (probe φ Z) ⊆ tsupport φ := by
    apply closure_mono
    intro x hx
    exact fun he => hx (by change φ x • Z = 0; rw [he,zero_smul])
  exact ⟨φ.hasCompactSupport.of_isClosed_subset isClosed_closure h,
    h.trans φ.tsupport_subset,fun x => G.lie.smul_mem _ hZ,
    fun i j => φ.contDiff.smul (contDiff_const (c := Z i j))⟩

theorem dProbe (φ : P201Specs.Test ℝ V) (Z : Gauge.Mat r) (i : Axis) (x : X) :
    dTest (probe φ Z) i x = testPartialWord V [i] φ x • Z := by
  ext j k
  rw [P102.U4.testPartialWord_coe]
  simp only [P102.U4.partialWord,P102.U4.coordinateVector,EuclideanSpace.basisFun_apply]
  change fderiv ℝ (fun y => φ y • Z j k) x (EuclideanSpace.single i 1) =
    fderiv ℝ φ x (EuclideanSpace.single i 1) • Z j k
  rw [fderiv_smul_const (φ.contDiff.differentiable (by simp) x)]
  rfl

def bracket (a b : Gauge.Mat r) := a*b-b*a

theorem covProbe (A : Axis → Coeff V 2 r 1) (φ : P201Specs.Test ℝ V)
    (Z : Gauge.Mat r) (i : Axis) (x : X) :
    covTest A (probe φ Z) i x = testPartialWord V [i] φ x • Z +
      φ x • bracket (value (A i) x) Z := by
  rw [covTest,dProbe,probe,bracket,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem anti (A : Axis → Coeff V 2 r 1) (i j : Axis) (x : X) :
    strength A j i x = -strength A i j x := by
  unfold strength
  abel

def weight (m : MetricField) (i j : Axis) (x : X) : ℝ :=
  Real.sqrt (m x).det * (m x)⁻¹ i j
def tensor (m : MetricField) (i j s t : Axis) (x : X) :=
  weight m i s x * (m x)⁻¹ j t

theorem coulomb_test (h : WeakCoulomb G m A) (hZ : Z ∈ G.lie) (φ : P201Specs.Test ℝ V) :
    vanishes V fun x => ∑ i, ∑ j,
      weight m i j x * G.inner (value (A i) x) Z * testPartialWord V [j] φ x := by
  have hv := h.2 _ (isTest φ hZ)
  simp only [dProbe,map_smul,smul_eq_mul,Finset.mul_sum] at hv
  convert hv using 1
  funext x
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold weight
  ring

theorem antisymmetrize (G : StructureGroup r) (m : MetricField) (A : Axis → Coeff V 2 r 1)
    (T : Axis → Axis → Gauge.Mat r) (x : X) :
    Real.sqrt (m x).det / 2 * (∑ i, ∑ j, ∑ s, ∑ t,
      (m x)⁻¹ i s * (m x)⁻¹ j t * G.inner (strength A i j x) (T s t - T t s)) =
    ∑ i, ∑ j, ∑ s, ∑ t, tensor m i j s t x * G.inner (strength A i j x) (T s t) := by
  let F := fun i j s t => (m x)⁻¹ i s * (m x)⁻¹ j t * G.inner (strength A i j x) (T s t)
  have e (i j s t) : (m x)⁻¹ i s * (m x)⁻¹ j t *
      G.inner (strength A i j x) (T s t - T t s) = F i j s t + F j i t s := by
    unfold F
    rw [anti A i j,map_neg,LinearMap.neg_apply,map_sub]
    ring
  have flip : (∑ i, ∑ j, ∑ s, ∑ t, F j i t s) = ∑ i, ∑ j, ∑ s, ∑ t, F i j s t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  simp only [e,Finset.sum_add_distrib,flip,← two_mul,← mul_assoc]
  rw [div_mul_cancel₀ _ (by norm_num)]
  simp only [F,tensor,weight,Finset.mul_sum,mul_assoc]

theorem ym_test (h : WeakYangMills G m A) (hZ : Z ∈ G.lie)
    (k : Axis) (φ : P201Specs.Test ℝ V) :
    vanishes V fun x => ∑ i, ∑ j, ∑ s, tensor m i j s k x *
      (G.inner (strength A i j x) Z * testPartialWord V [s] φ x +
        G.inner (strength A i j x) (bracket (value (A s) x) Z) * φ x) := by
  let B := fun t : Axis => probe φ (if t = k then Z else 0)
  have hv := h.2 B (fun t => isTest φ (by split; exact hZ; exact G.lie.zero_mem))
  convert hv using 1
  funext x
  rw [antisymmetrize G m A (fun s t => covTest A (B t) s x)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
    intro t _ ht
    simp [B,ht,covProbe,bracket])]
  simp only [B,ite_true,covProbe,map_add,map_smul,smul_eq_mul]
  ring


def Pairs (φ : P201Specs.Test ℝ V) (f : Scalar) (T : Distribution ℝ V) :=
  IntegrableOn f (V : Set X) ∧ T φ = ∫ x in V, f x

namespace Pairs
variable {φ : P201Specs.Test ℝ V} {f g : Scalar} {T R : Distribution ℝ V}

theorem regular (φ : P201Specs.Test ℝ V) (hf : Rep V f T) :
    Pairs φ (fun x => f x * φ x) T := by
  refine ⟨?_,hf.2 ▸ P102.U4.regular_pairing 4 ℝ V f hf.1 φ⟩
  simp_rw [mul_comm (f _)]
  exact (P102.U4.ACL.integrable_test_mul φ hf.1).integrableOn

theorem negDeriv (φ : P201Specs.Test ℝ V) (hf : Rep V f T) (i : Axis) :
    Pairs φ (fun x => f x * testPartialWord V [i] φ x) (-distributionDerivative {i} T) := by
  have h := regular (testPartialWord V [i] φ) hf
  exact ⟨h.1,by rw [neg_apply,derivativeTest,neg_neg,h.2]⟩

theorem add (hf : Pairs φ f T) (hg : Pairs φ g R) :
    Pairs φ (fun x => f x + g x) (T + R) :=
  ⟨hf.1.add hg.1,by rw [add_apply,hf.2,hg.2,integral_add hf.1 hg.1]⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → Scalar} {T : ι → Distribution ℝ V}
    (h : ∀ i, Pairs φ (f i) (T i)) : Pairs φ (fun x => ∑ i, f i x) (∑ i, T i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [sum_apply,integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

end Pairs

def tested (G : StructureGroup r) (A : Axis → Coeff V 2 r 1) (Z : Gauge.Mat r)
    (i : Axis) : Scalar := fun x => G.inner (value (A i) x) Z
def flux (G : StructureGroup r) (A : Axis → Coeff V 2 r 1) (Z : Gauge.Mat r)
    (i j : Axis) : Scalar := fun x => G.inner (strength A i j x) Z
def interaction (G : StructureGroup r) (A : Axis → Coeff V 2 r 1) (Z : Gauge.Mat r)
    (i j s : Axis) : Scalar := fun x =>
      G.inner (strength A i j x) (bracket (value (A s) x) Z)

theorem coulomb_dist (h : WeakCoulomb G m A) (hZ : Z ∈ G.lie)
    (ha : ∀ i j, LocallyIntegrableOn (weight m i j * tested G A Z i) V volume) :
    (∑ i, ∑ j, distributionDerivative {j}
      (regularDistribution V (weight m i j * tested G A Z i))) = 0 := by
  apply neg_eq_zero.mp
  simp only [← Finset.sum_neg_distrib]
  ext φ
  have hh := Pairs.sum fun i => Pairs.sum fun j =>
    Pairs.negDeriv φ (show Rep V _ _ from ⟨ha i j,rfl⟩) j
  exact hh.2.trans (coulomb_test h hZ φ).2

theorem ym_dist (h : WeakYangMills G m A) (hZ : Z ∈ G.lie) (k : Axis)
    (hf : ∀ i j s, LocallyIntegrableOn (tensor m i j s k * flux G A Z i j) V volume)
    (hg : ∀ i j s, LocallyIntegrableOn (tensor m i j s k * interaction G A Z i j s) V volume) :
    (∑ i, ∑ j, ∑ s,
      (-distributionDerivative {s} (regularDistribution V (tensor m i j s k * flux G A Z i j)) +
      regularDistribution V (tensor m i j s k * interaction G A Z i j s))) = 0 := by
  ext φ
  have hh := Pairs.sum fun i => Pairs.sum fun j => Pairs.sum fun s =>
    (Pairs.negDeriv φ (show Rep V _ _ from ⟨hf i j s,rfl⟩) s).add
      (Pairs.regular φ (show Rep V _ _ from ⟨hg i j s,rfl⟩))
  refine hh.2.trans ?_
  simpa only [Pi.mul_apply,flux,interaction,mul_add,mul_assoc] using! (ym_test h hZ k φ).2

open scoped ContDiff

theorem smooth_det (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) (V : Set X)) :
    ContDiffOn ℝ ∞ (fun x => (m x).det) (V : Set X) := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => h (σ i) i)

theorem smooth_inv (hm : MetricOn V m) (i j : Axis) :
    ContDiffOn ℝ ∞ (fun x => (m x)⁻¹ i j) (V : Set X) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ContDiffOn.mul ((smooth_det hm.2).inv (fun x hx => (hm.1 x hx).det_pos.ne'))
  apply smooth_det (m := fun x => (m x).updateRow j (Pi.single i 1))
  intro a b
  by_cases e : a = j
  · subst a
    simpa using (contDiffOn_const (𝕜 := ℝ) (n := ∞) (s := (V : Set X))
      (c := (Pi.single i (1:ℝ) : Axis → ℝ) b))
  · simpa [e] using hm.2 a b

def Wt (hm : MetricOn V m) (i j : Axis) : SmoothCoefficient ℝ V :=
  ⟨weight m i j,((smooth_det hm.2).sqrt (fun x hx => (hm.1 x hx).det_pos.ne')).mul
    (smooth_inv hm i j)⟩
def P (hm : MetricOn V m) (i j s t : Axis) : SmoothCoefficient ℝ V :=
  ⟨tensor m i j s t, (Wt hm i s).property.mul (smooth_inv hm j t)⟩

open scoped Matrix.Norms.Operator

def innerMap (G : StructureGroup r) : Gauge.Mat r →L[ℝ] Gauge.Mat r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (G.inner a).toContinuousLinearMap
      map_add' := by intro a b; ext c; simp
      map_smul' := by intro a b; ext c; simp }

theorem val_four (a : Coeff V 2 r 1) (hU : RelativelyCompactIn U V) :
    MemLp (GaugeSpaces.value a) 4 (domainMeasure U) := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Gauge.Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact L.toContinuousLinearMap.comp_memLp' (f := fun x j k => sobolevUnderlying (a j k) x)
    (MemLp.of_eval fun j => MemLp.of_eval fun k => local_four (a j k) hU)

theorem part_two (a : Coeff V 2 r 1) (i : Axis) (hU : RelativelyCompactIn U V) :
    MemLp (partialAt a i) 2 (domainMeasure U) := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Gauge.Mat r := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hs : domainMeasure U ≤ domainMeasure V :=
    Measure.restrict_mono (fun _ hx => hU.2 (subset_closure hx)) le_rfl
  exact L.toContinuousLinearMap.comp_memLp'
    (f := fun x j k => P102.U4.sobolevDerivative (a j k) (P102.Sobolev.firstIndex i) x)
    (MemLp.of_eval fun j => MemLp.of_eval fun k => (MeasureTheory.Lp.memLp _).mono_measure hs)

attribute [local instance] four_four four_two
theorem strength_two (A : Axis → Coeff V 2 r 1) (i j : Axis) (hU : RelativelyCompactIn U V) :
    MemLp (strength A i j) 2 (domainMeasure U) :=
  ((part_two (A j) i hU).sub (part_two (A i) j hU)).add
    (((val_four (A i) hU).mul (r := 2) (val_four (A j) hU)).sub
      ((val_four (A j) hU).mul (r := 2) (val_four (A i) hU)))

theorem interaction_low (G : StructureGroup r) (A : Axis → Coeff V 2 r 1)
    (Z : Gauge.Mat r) (i j s : Axis) : LocallyMemLp V low (interaction G A Z i j s) := by
  intro U hU
  have h := val_four (A s) hU
  have : ENNReal.HolderTriple 2 4 low := by
    simpa [low] using holder_of_real (a := 2) (b := 4) (c := 4/3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (innerMap G).memLp_of_bilin low (strength_two A i j hU)
    ((h.mul_const Z).sub (h.const_mul Z))


theorem tested_four (G : StructureGroup r) (A : Axis → Coeff V 2 r 1) (Z : Gauge.Mat r)
    (i : Axis) : LocallyMemLp V 4 (tested G A Z i) :=
  fun _ hU => (G.inner.flip Z).toContinuousLinearMap.comp_memLp' (val_four (A i) hU)

theorem flux_two (G : StructureGroup r) (A : Axis → Coeff V 2 r 1) (Z : Gauge.Mat r)
    (i j : Axis) : LocallyMemLp V 2 (flux G A Z i j) :=
  fun _ hU => (G.inner.flip Z).toContinuousLinearMap.comp_memLp' (strength_two A i j hU)

theorem coulomb (hm : MetricOn V m) (h : WeakCoulomb G m A) (hZ : Z ∈ G.lie) :
    (∑ i, ∑ j, distributionDerivative {j}
      (distributionMultiply (Wt hm i j) (regularDistribution V (tested G A Z i)))) = 0 := by
  have hprod (i j) := localProduct (q := 4) (by norm_num) (Wt hm i j) (tested_four G A Z i)
  refine Eq.trans ?_ (coulomb_dist h hZ (fun i j =>
    (hprod i j).1.locallyIntegrableOn (by norm_num)))
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (distributionDerivative {j}) (hprod i j).2.symm

theorem yangMills (hm : MetricOn V m) (h : WeakYangMills G m A) (hZ : Z ∈ G.lie) (k : Axis) :
    (∑ i, ∑ j, ∑ s,
      (-distributionDerivative {s} (distributionMultiply (P hm i j s k)
        (regularDistribution V (flux G A Z i j))) +
      distributionMultiply (P hm i j s k) (regularDistribution V (interaction G A Z i j s)))) = 0 := by
  have hf (i j s) := localProduct (q := 2) (by norm_num) (P hm i j s k) (flux_two G A Z i j)
  have hg (i j s) := localProduct (q := low) Fact.out (P hm i j s k) (interaction_low G A Z i j s)
  refine Eq.trans ?_ (ym_dist h hZ k (fun i j s =>
    (hf i j s).1.locallyIntegrableOn (by norm_num))
      (fun i j s => (hg i j s).1.locallyIntegrableOn Fact.out))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun s _ => ?_
  rw [← (hf i j s).2,← (hg i j s).2]
  rfl


abbrev Dist (V : Domain 4) := Distribution ℝ V
abbrev CF (V : Domain 4) := SmoothCoefficient ℝ V
abbrev dd (i : Axis) := diffLinear V {i}
abbrev mulD (g : CF V) : Dist V →L[ℝ] Dist V := P102.U4.distributionMultiplier g

theorem leibniz (i : Axis) (g : CF V) (T : Dist V) :
    dd i (mulD g T) = mulD (coefficientPartial i g) T + mulD g (dd i T) :=
  P102.U4.distributionMultiplier_productRule _ _ _

theorem dd_comm (i j : Axis) (T : Dist V) : dd i (dd j T) = dd j (dd i T) :=
  (P102.U4.derivative_add 4 ℝ V {i} {j} T).symm.trans
    ((congrArg (fun α => distributionDerivative α T) (add_comm _ _)).trans
      (P102.U4.derivative_add 4 ℝ V {j} {i} T))

def invMetric (hm : MetricOn V m) (i j : Axis) : CF V :=
  ⟨fun x => (m x)⁻¹ i j,smooth_inv hm i j⟩
def invDensity (hm : MetricOn V m) : CF V :=
  ⟨fun x => (Real.sqrt (m x).det)⁻¹,
    ((smooth_det hm.2).sqrt (fun x hx => (hm.1 x hx).det_pos.ne')).inv
      (fun x hx => (Real.sqrt_pos.mpr (hm.1 x hx).det_pos).ne')⟩
def lowerIndex (hm : MetricOn V m) (k l : Axis) : CF V :=
  mulCoeff (invDensity hm) ⟨fun x => m x k l,hm.2 k l⟩

theorem unweight (hm : MetricOn V m) (i j : Axis) (T : Dist V) :
    mulD (invDensity hm) (mulD (Wt hm i j) T) = mulD (invMetric hm i j) T := by
  ext φ
  change T (P102.U4.testMultiplier (Wt hm i j) (P102.U4.testMultiplier (invDensity hm) φ)) =
    T (P102.U4.testMultiplier (invMetric hm i j) φ)
  congr 1
  ext x
  simp only [P102.U4.testMultiplier_apply,invMetric,Wt,invDensity,weight]
  by_cases hx : x ∈ V
  · have h := (Real.sqrt_pos.mpr (hm.1 x hx).det_pos).ne'
    field_simp
  · rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (φ.tsupport_subset hh))]
    ring

theorem lower_tensor (hm : MetricOn V m) (i j s l : Axis) (T : Dist V) :
    (∑ k, mulD (lowerIndex hm k l) (mulD (P hm i j s k) T)) =
      if j = l then mulD (invMetric hm i s) T else 0 := by
  ext φ
  rw [sum_apply]
  change (∑ k, T (P102.U4.testMultiplier (P hm i j s k)
    (P102.U4.testMultiplier (lowerIndex hm k l) φ))) = _
  rw [← map_sum]
  have e : (∑ k, P102.U4.testMultiplier (P hm i j s k)
      (P102.U4.testMultiplier (lowerIndex hm k l) φ)) =
      if j = l then P102.U4.testMultiplier (invMetric hm i s) φ else 0 := by
    ext x
    let ev : P201Specs.Test ℝ V →ₗ[ℝ] ℝ :=
      { toFun := fun ψ => ψ x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change ev (∑ k, P102.U4.testMultiplier (P hm i j s k) (P102.U4.testMultiplier (lowerIndex hm k l) φ)) = ev (if j = l then P102.U4.testMultiplier (invMetric hm i s) φ else 0)
    rw [map_sum,apply_ite ev,map_zero]
    simp only [ev,LinearMap.coe_mk,AddHom.coe_mk,P102.U4.testMultiplier_apply,
      lowerIndex,mulCoeff,invDensity,invMetric,P,tensor,weight]
    by_cases hx : x ∈ V
    · have h := (Real.sqrt_pos.mpr (hm.1 x hx).det_pos).ne'
      have hh : ∑ k, (m x)⁻¹ j k * m x k l = if j = l then 1 else 0 := by
        rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hm.1 x hx).isUnit),
          Matrix.one_apply]
      calc
        _ = ((m x)⁻¹ i s * φ x) * ∑ k, (m x)⁻¹ j k * m x k l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
        _ = _ := by rw [hh]; split <;> simp
    · rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (φ.tsupport_subset hh))]
      simp
  rw [e]
  split <;> simp [mulD] <;> rfl

section Principal
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  (Q : Dist V →ₗ[ℝ] E)

def Killed (T : Dist V) := ∀ g : CF V, Q (mulD g T) = 0

variable {Q}
theorem Killed.twice {T : Dist V} (ht : Killed Q T) (a b : CF V) :
    Q (mulD a (mulD b T)) = 0 :=
  (congrArg Q (mulCoeff_apply a b T)).trans (ht _)

theorem principal_coulomb (hm : MetricOn V m) (u : Axis → Dist V)
    (hc : (∑ i, ∑ j, dd j (mulD (Wt hm i j) (u i))) = 0)
    (hu : ∀ i, Killed Q (u i)) (hd : ∀ i j, Killed Q (dd j (u i))) (l : Axis) :
    (∑ i, ∑ s, Q (mulD (invMetric hm i s) (dd s (dd l (u i))))) = 0 := by
  have e := congrArg (fun T => Q (mulD (invDensity hm) (dd l T))) hc
  simp only [map_sum,map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_) e
  rw [leibniz s, map_add,leibniz l,leibniz l]
  simp only [map_add,(hu i).twice,(hd i l).twice,(hd i s).twice,zero_add,unweight]
  rw [dd_comm l s]

theorem principal_ym (hm : MetricOn V m) (u : Axis → Dist V) (F : Axis → Axis → Dist V)
    (R : Axis → Axis → Axis → Dist V)
    (hy : ∀ k, (∑ i, ∑ j, ∑ s, (-dd s (mulD (P hm i j s k) (F i j)) +
      mulD (P hm i j s k) (R i j s))) = 0)
    (hf : ∀ i j, Killed Q (F i j))
    (hr : ∀ i j s, Killed Q (R i j s))
    (hdf : ∀ i j s, Killed Q (dd s (F i j) - (dd s (dd i (u j)) - dd s (dd j (u i)))))
    (l : Axis) :
    (∑ i, ∑ s, Q (mulD (invMetric hm i s)
      (dd s (dd i (u l)) - dd s (dd l (u i))))) = 0 := by
  let T (i j s) := dd s (dd i (u j)) - dd s (dd j (u i))
  let B (k i j s) := Q (mulD (lowerIndex hm k l) (mulD (P hm i j s k) (T i j s)))
  have e (k) : (∑ i, ∑ j, ∑ s, B k i j s) = 0 := by
    have eq := congrArg (fun z => Q (mulD (lowerIndex hm k l) (-z))) (hy k)
    simp only [← Finset.sum_neg_distrib,map_sum,neg_zero,map_zero] at eq
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => ?_) eq
    have h := (hdf i j s).twice (lowerIndex hm k l) (P hm i j s k)
    simp only [map_sub,sub_eq_zero] at h
    rw [leibniz]
    simp only [B,T,map_sub,map_add,map_neg,(hf i j).twice,(hr i j s).twice,zero_add,add_zero,neg_neg,h]
  have e' (i j s) : (∑ k, B k i j s) =
      if j = l then Q (mulD (invMetric hm i s) (T i j s)) else 0 := by
    unfold B
    rw [← map_sum,lower_tensor,apply_ite Q,map_zero]
  have step (i j) : (∑ k, ∑ s, B k i j s) =
      if j = l then ∑ s, Q (mulD (invMetric hm i s) (T i j s)) else 0 := by
    rw [Finset.sum_comm]
    simp_rw [e']
    split <;> simp_all only [Finset.sum_const_zero]
  have h : (∑ k, ∑ i, ∑ j, ∑ s, B k i j s) = 0 := by simp_rw [e]; simp
  rw [Finset.sum_comm] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [Finset.sum_comm (f := fun k j => ∑ s, B k i j s)]
  simp only [step,Finset.sum_ite_eq',Finset.mem_univ,ite_true,T]
end Principal

/-- The differentiated Coulomb identity cancels the mixed derivatives in
Yang–Mills modulo the smooth multiples of the five lower order monomials.
Testing in every Lie direction therefore gives a system in any real frame. -/
theorem expand (e : Coordinates r n) (hm : MetricOn V m)
    (hc : WeakCoulomb G m A) (hy : WeakYangMills G m A) :
    Expanded V m (components e A) (gradients e A) := by
  have hu := component_four e A
  have hd := gradients_mem e A
  have he := Entry.coordinate_weak e A
  suffices h : ∃ (L : System V n) (N : Nonlinearity V n), L.a = invMetric hm ∧
      ∀ k, L.apply (fun l => regularDistribution V (components e A l)) k =
        regularDistribution V (N.apply (components e A) (gradients e A) k) by
    obtain ⟨L,N,hL,eq⟩ := h
    exact expanded_of_equation (L := L) e A N (fun i j x _ => by rw [hL]; rfl) eq
  refine WeakGaugeRows.synthesize A e (invMetric hm) hu hd he ?_
  intro E _ _ Q qu qd qq qp qt
  refine WeakGaugeDual.coordinates G A e (invMetric hm) Q hc.1 hu ?_
  intro l Z hZ
  obtain ⟨ku,kd,kf,kr,kdf⟩ := WeakGaugeProducts.products e A hu hd (fun i k => he k i) Q
    (fun k g => qu g k) (fun i k g => qd g i k)
    (fun j k g => qq g j k) (fun j i k g => qp g j i k)
    (fun s j k g => qt g s j k) G Z hZ
  let u := fun i => regularDistribution V (tested G A Z i)
  let F := fun i j => regularDistribution V (flux G A Z i j)
  let R := fun i j s => regularDistribution V (interaction G A Z i j s)
  have co := principal_coulomb (Q := Q) hm u (coulomb hm hc hZ) ku kd l
  have ym := principal_ym (Q := Q) hm u F R (yangMills hm hy hZ) kf kr kdf l
  simp only [map_sub, Finset.sum_sub_distrib] at ym
  rw [co, sub_zero] at ym
  simp only [WeakGaugeDual.principal, map_sum]
  exact ym

end Weak

/-- Interior gain for a weak Coulomb Yang–Mills connection in dimension four. -/
theorem gain {Ω : Domain 4} {r : ℕ} (G : Gauge.StructureGroup r) (m : MetricField)
    (a : I → Coeff Ω 2 r 1) (hm : MetricOn Ω m)
    (hc : WeakCoulomb G m a) (hy : WeakYangMills G m a) :
    ∃ (n : ℕ) (e : Coordinates r n),
      Expanded Ω m (components e a) (gradients e a) ∧
      LocalW2 Ω low (components e a) ∧ LocalW2 Ω high (components e a) := by
  let e := (Module.finBasis ℝ (I → Gauge.Mat r)).equivFun
  have hex := Weak.expand e hm hc hy
  exact ⟨_, e, hex, expanded_gain e a hm hex⟩

end IndexGeometry.GEO12.WeakGaugeGain
