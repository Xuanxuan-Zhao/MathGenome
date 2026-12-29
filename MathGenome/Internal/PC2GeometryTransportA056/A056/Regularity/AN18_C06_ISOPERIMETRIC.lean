import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_ISOPERIMETRIC
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GRID
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_FLAT_PROPERTIES
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FiniteGridNet
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_GRID
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace A056.Flat
open private mass_neg_le from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.IntegerFlatMetric
namespace Filling
variable {N : ℕ} {m : ℤ}

lemma neg_mass (A : Chain N m) : mass (-A) ≤ mass A := by
  refine le_iInf fun P => le_iInf fun ht => ?_
  have h : Tendsto (fun i => embed (-P i)) atTop (𝓝 (-A)) := by
    simpa only [embed, UniformSpace.Completion.coe_neg] using ht.neg
  exact iInf_le_of_le (fun i => -P i) (iInf_le_of_le h
    (liminf_le_liminf (Eventually.of_forall fun i => mass_neg_le (P i))))


lemma zero_mass : mass (0 : Chain N m) = 0 := by
  simpa only [embed, UniformSpace.Completion.coe_zero, IntegerFlatMetric.mass_zero] using
    mass_embed (0 : PolyhedralChain N m)

lemma bzero : boundary (0 : Chain N m) = 0 := by
  simpa using (boundary_add (0 : Chain N m) 0).symm

lemma bneg (A : Chain N m) : boundary (-A) = -boundary A := by
  apply eq_neg_of_add_eq_zero_left
  rw [← boundary_add, neg_add_cancel, bzero]

-- Intersect a normal-mass sublevel with a closed mass sublevel. Its boundary image is closed.
lemma close {k : ℤ} (e : k-1 = m) (compact : Spec.compactness)
    {K : Set (E N)} (hK : IsChainBox K) (B : Chain N m)
    {a b : ℝ≥0∞} (ha : a < ∞) (hb : b < ∞)
    (app : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Chain N k, A ∈ inSet K k ∧ mass A ≤ a ∧
      mass (boundary A) ≤ b ∧ edist (e ▸ boundary A : Chain N m) B < ε) :
    ∃ A : Chain N k, A ∈ inSet K k ∧ mass A ≤ a ∧ (e ▸ boundary A : Chain N m) = B := by
  subst m
  obtain ⟨_,_,hc⟩ := compact
  obtain ⟨_,ht⟩ := hc N
  have hs := (ht k).2.1 K hK (a+b).toReal
  have hi := ((hs.inter_right (mass_lsc.isClosed_preimage a)).image
    boundary_lipschitz.continuous).isClosed
  suffices B ∈ closure (boundary '' ({A : Chain N k | A ∈ inSet K k ∧
      0 ≤ (a+b).toReal ∧ normalMass A ≤ ENNReal.ofReal (a+b).toReal} ∩ mass ⁻¹' Set.Iic a)) by
    obtain ⟨A,⟨h,h'⟩,he⟩ := hi.closure_subset this
    exact ⟨A,h.1,h',he⟩
  apply EMetric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨A,h,h1,h2,h3⟩ := app ε hε
  refine ⟨boundary A, ⟨A,⟨⟨h, ENNReal.toReal_nonneg, ?_⟩,h1⟩,rfl⟩, ?_⟩
  · rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨ha.ne,hb.ne⟩)]
    exact add_le_add h1 h2
  · rw [edist_comm]
    exact h3

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

lemma markov {f : X → ℝ≥0∞} (hf : Measurable f) {a : ℝ≥0∞}
    (hp : 0 < a) (ha : a < ∞) (hi : (∫⁻ x, f x ∂μ) ≤ a) :
    μ {x | 8*a ≤ f x} ≤ 1/8 := by
  have h0 : 8*a ≠ 0 := by positivity
  have ht : 8*a ≠ ∞ := ENNReal.mul_ne_top (by simp) ha.ne
  apply (meas_ge_le_lintegral_div hf.aemeasurable h0 ht).trans
  rw [ENNReal.div_le_iff h0 ht, ← mul_assoc, ENNReal.div_mul_cancel (by norm_num) (by simp), one_mul]
  exact hi

lemma select [IsProbabilityMeasure μ] {s t u w : Set X}
    (a : μ s ≤ 1/8) (b : μ t ≤ 1/8) (c : μ u ≤ 1/8) (d : μ w ≤ 1/8)
    {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ x, p x ∧ x ∉ s ∧ x ∉ t ∧ x ∉ u ∧ x ∉ w := by
  by_contra! bad
  have hl : μ Set.univ ≤ μ (s ∪ t ∪ (u ∪ w)) := by
    apply measure_mono_ae
    filter_upwards [h] with x hx
    simp only [Set.mem_union]
    specialize bad x hx
    tauto
  rw [measure_univ] at hl
  have hh := hl.trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add a b))
    ((measure_union_le _ _).trans (add_le_add c d))))
  have hr := ENNReal.toReal_mono (by finiteness) hh
  norm_num [ENNReal.toReal_add] at hr

-- Retract the negative sweep into the original box. The clamp fixes B and contracts flat error.
lemma clamp {k : ℤ} (e : k-1 = m) {K : Set (E N)} (hK : IsChainBox K)
    {B : Chain N m} (hB : B ∈ inSet K m) (P : Chain N m) (H : Chain N k)
    (he : P - B = (e ▸ boundary H : Chain N m)) :
    ∃ A : Chain N k, A ∈ inSet K k ∧ mass A ≤ mass H ∧
      mass (boundary A) ≤ mass B + mass P ∧
      edist (e ▸ boundary A : Chain N m) B ≤ edist P 0 := by
  subst m
  obtain ⟨_,_,h⟩ := boxes
  obtain ⟨_,_,_,_,_,_,_,_,_,F,hF,hr⟩ := h hK
  change P - B = boundary H at he
  have fixB := ((hr (k-1)).2.2 B hB).1
  have hb : boundary (F k (-H)) = B - F (k-1) P := by
    rw [((hF k).2.2 _).1, bneg, ← he, map_neg, map_sub, fixB, neg_sub]
  have hm (i : ℤ) (X : Chain N i) : mass (F i X) ≤ mass X := by
    simpa using ((hF i).2.2 X).2.1
  refine ⟨F k (-H), (hr k).2.1 _, (hm _ _).trans (neg_mass H), ?_, ?_⟩
  · rw [hb, sub_eq_add_neg B]
    exact (mass_add _ _).trans (add_le_add le_rfl ((neg_mass _).trans (hm _ _)))
  · change edist (boundary (F k (-H))) B ≤ _
    rw [hb, edist_dist, dist_eq_norm_sub, sub_right_comm B, sub_self, zero_sub, norm_neg]
    simpa [flatFactor, edist_dist, dist_eq_norm_sub] using (hF (k-1)).1.edist_le_mul P 0

open RandomGrid

lemma measurable_mass {g : X → Chain N m}
    (hg : @Measurable _ _ _ (borel (Chain N m)) g) : Measurable (fun x => mass (g x)) := by
  let := borel (Chain N m)
  let : BorelSpace (Chain N m) := ⟨rfl⟩
  exact mass_lsc.measurable.comp hg

-- Exclude four exceptional events for each prescribed approximation tolerance.
lemma approximate {K : Set (E N)} (hK : IsChainBox K) {B : Chain N m}
    (hB : B ∈ inSet K m) (hp : 0 < mass B) (ht : mass B < ∞)
    {δ : ℝ} (hd : 0 < δ) {c d : ℝ≥0∞} (hc : 0 < c) (hct : c < ∞)
    (hdp : 0 < d) (hdt : d < ∞) (mesh : 8*(d*mass B) ≤ ENNReal.ofReal δ ^ m.toNat)
    [IsProbabilityMeasure (gridLaw N δ)]
    (Q : E N → PolyhedralChain N m)
    (hq : ∀ s : Set (PolyhedralChain N m), MeasurableSet (Q ⁻¹' s))
    (cub : ∀ v, IsCubical δ (Q v))
    (iq : (∫⁻ v, polyhedralMass (Q v) ∂gridLaw N δ) ≤ d * mass B)
    (F : ℝ → Family N (fun i => i)) (H : ℝ → Family N (· + 1))
    (G : E N → Chain N m)
    (hg : G =ᵐ[gridLaw N δ] fun v => embed (Q v))
    (conv : TendstoInMeasure (gridLaw N δ) (fun η => F η m B) (𝓝[>] (0 : ℝ)) G)
    (ext : ∀ η, gridWidthOK η →
      (∃ R, Extension δ c c R (F η m)) ∧
      (∃ R, Extension δ (c * (1 + ENNReal.ofReal δ)) (c * ENNReal.ofReal δ) R (H η m)) ∧
      (∀ᵐ v ∂gridLaw N δ, H η (m-1) (boundary B) v = 0) ∧
      (∀ᵐ v ∂gridLaw N δ, Identity (F η) (H η) B v))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ A : Chain N (m+1), A ∈ inSet K (m+1) ∧ mass A ≤ 8*(c*ENNReal.ofReal δ*mass B) ∧
      mass (boundary A) ≤ mass B + 8*(c*mass B) ∧
      edist (add_sub_cancel_right m 1 ▸ boundary A : Chain N m) B < ε := by
  have ew : ∀ᶠ η in 𝓝[>] (0 : ℝ), gridWidthOK η :=
    Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin) (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)))
  obtain ⟨η,hη,herr⟩ := (ew.and ((conv ε hε).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1/8)))).exists
  obtain ⟨⟨_,ef⟩,⟨_,eh⟩,ez,ei⟩ := ext η hη
  have mq : Measurable (fun v => polyhedralMass (Q v)) :=
    fun s _ => hq (polyhedralMass ⁻¹' s)
  have aq := markov mq (by positivity) (by finiteness) iq
  have af := markov (measurable_mass (ef.1 B)) (by positivity) (by finiteness) (ef.2.2.2.2.1 B)
  have ah := markov (measurable_mass (eh.1 B))
    (by positivity) (by finiteness) (eh.2.2.2.2.1 B)
  obtain ⟨v,⟨gv,zv,iv⟩,qv,fv,hv,ev⟩ :=
    select aq af ah herr.le (hg.and (ez.and ei))
  have q0 : Q v = 0 := by
    by_contra hn
    exact qv (mesh.trans (FiniteGridNet.lower hd _ (cub v) hn))
  have g0 : G v = 0 := by
    change G v = embed (Q v) at gv
    rw [gv, q0]
    exact UniformSpace.Completion.coe_zero
  unfold Identity at iv
  rw [zv] at iv
  have cz {i j : ℤ} (e : i = j) : (e ▸ (0 : Chain N i) : Chain N j) = 0 := by subst j; rfl
  rw [cz, add_zero] at iv
  obtain ⟨A,ak,am,ab,ae⟩ := clamp (add_sub_cancel_right m 1) hK hB (F η m B v) (H η m B v) iv
  refine ⟨A,ak,am.trans (not_le.mp hv).le,ab.trans (add_le_add le_rfl (not_le.mp fv).le),
    ae.trans_lt ?_⟩
  rw [← g0]
  exact not_le.mp ev

end Filling
open Filling

theorem isoperimetric_conditional (compact : Spec.compactness) (grid : Spec.grid) :
    Spec.isoperimetric := by
  obtain ⟨_,_,g⟩ := grid
  refine ⟨metricLaws, boundaryClosed, fun N => ?_⟩
  obtain ⟨c,d,hc,hct,hdp,hdt,gg⟩ := g N
  -- D ≥ 1 ensures D^m ≥ 8d simultaneously for all positive degrees.
  let D : ℝ≥0∞ := 8*d + 1
  have D1 : 1 ≤ D := le_add_self
  have Dp : 0 < D := zero_lt_one.trans_le D1
  have Dt : D < ∞ := by unfold D; finiteness
  let C : ℝ≥0∞ := 8*c*D
  have Cp : 0 < C := by unfold C; positivity
  have Ct : C < ∞ := by unfold C; finiteness
  have cp := ENNReal.toReal_pos Cp.ne' Ct.ne
  refine ⟨C.toReal,cp,?_⟩
  intro m hm _ K hK B hB ht hz
  have near : K ⊆ GridSweep.nearby (C.toReal * (mass B).toReal ^ (1 / (m : ℝ))) K := by
    intro x hx
    exact ⟨x,hx,by rw [dist_self]; positivity⟩
  rcases eq_zero_or_pos (mass B) with z | hp
  · have hn := (norm_le_mass B).trans z.le
    have h0 := norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp (le_antisymm hn bot_le))
    refine ⟨0,?_,by rw [zero_mass]; exact bot_le, K,hK,near,(inSet K _).zero_mem⟩
    rw [bzero,h0]
    exact (show ∀ (i j : ℤ) (e : i = j), (e ▸ (0 : Chain N i) : Chain N j) = 0 from
      by rintro i _ rfl; rfl) _ _ _
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let r : ℝ := 1 / (m : ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  let L := D * mass B ^ r
  have lp : 0 < L := by
    have := ENNReal.rpow_pos_of_nonneg hp hr
    unfold L
    positivity
  have lt : L ≠ ∞ := ENNReal.mul_ne_top Dt.ne (ENNReal.rpow_ne_top_of_nonneg hr ht.ne)
  let δ := L.toReal
  have hd : 0 < δ := ENNReal.toReal_pos lp.ne' lt
  have de : ENNReal.ofReal δ = L := ENNReal.ofReal_toReal lt
  have mesh : 8*(d*mass B) ≤ ENNReal.ofReal δ ^ m.toNat := by
    have ee : r * (m.toNat : ℝ) = 1 := by
      rw [show (m.toNat : ℝ) = (m : ℝ) by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m by omega)]
      unfold r
      field_simp
    rw [de, show L = D * mass B ^ r from rfl, mul_pow, ← ENNReal.rpow_mul_natCast,
      ee, ENNReal.rpow_one, ← mul_assoc]
    exact mul_le_mul_left (le_trans (le_self_add : 8*d ≤ D)
      (le_self_pow₀ D1 (by omega : m.toNat ≠ 0))) _
  obtain ⟨prob,F,H,G,pos,lim⟩ := gg hd
  have : IsProbabilityMeasure (gridLaw N δ) := prob
  obtain ⟨_,_,_,_,conv,_,box⟩ := lim m
  obtain ⟨Q,hq,cub,hg,iq,_⟩ := box K hK B hB
  have app := approximate hK hB hp ht hd hc hct hdp hdt mesh Q hq
    (fun v => (cub v).1) iq F H (G m B) hg (conv B)
  have all : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ A : Chain N (m+1), A ∈ inSet K (m+1) ∧ mass A ≤ 8*(c*ENNReal.ofReal δ*mass B) ∧
        mass (boundary A) ≤ mass B + 8*(c*mass B) ∧
        edist (add_sub_cancel_right m 1 ▸ boundary A : Chain N m) B < ε := by
    apply app
    intro η hη
    obtain ⟨P,S,_,_,ex⟩ := pos η hη
    obtain ⟨_,ef,eh,ident⟩ := ex m
    refine ⟨⟨_,ef⟩,⟨_,eh⟩,?_,(ident B).2.1⟩
    rw [hz]
    have add := (ex (m-1)).2.2.1.2.2.1 0 0
    filter_upwards [add] with v hv
    rw [zero_add] at hv
    exact (add_eq_left.mp hv.symm)
  obtain ⟨A,ak,am,ae⟩ := close (add_sub_cancel_right m 1) compact hK B
    (by finiteness) (by finiteness) all
  refine ⟨A,ae,am.trans_eq ?_,K,hK,near,ak⟩
  rw [de, ENNReal.ofReal_toReal Ct.ne, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hr,
    ENNReal.rpow_one]
  unfold C L r
  ac_rfl

end A056.Flat

theorem _root_.«A056».«Flat».«isoperimetric» : _root_.«A056».«Flat».«Spec».«isoperimetric» :=
  @_root_.«A056».«Flat».«isoperimetric_conditional» (@_root_.«A056».«Flat».«compactness») (@_root_.«A056».«Flat».«grid»)
