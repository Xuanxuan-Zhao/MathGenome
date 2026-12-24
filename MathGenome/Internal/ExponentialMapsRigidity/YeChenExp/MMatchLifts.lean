import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchLifts
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImageCover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAutomorphism
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageCover
noncomputable section

open Filter Set Function Metric
open scoped Topology Uniformity
open Specs.YeChenExp
open Specs.YeChenExp.Base (unitDisk)
open Specs.YeChenExp.Geometry (PlaneHolomorphicCover)
open Specs.YeChenExp.LAut (Aut toPlaneMap)
open Specs.YeChenExp.Limits (freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.MDeckCyclic (deckGroup)
open Specs.YeChenExp.MMatchLifts
open Specs.YeChenExp.MRegular (regularLocus regularField)
open Specs.YeChenExp.Scales (IsScale rescaledIterate)

namespace YeChenExp

open YeChenExp.Cover YeChenExp.MAutomorphism

private theorem rescaled_comp (c : ℂ) (r : ℕ → ℝ) (i j : ℕ → ℕ) (n : ℕ)
    (hr : r n ≠ 0) :
    Specs.YeChenExp.Scales.rescaledIterate c r (fun n => i n + j n) n =
      Specs.YeChenExp.Scales.rescaledIterate c r i n ∘
        Specs.YeChenExp.Scales.rescaledIterate c r j n :=
  rescaledIterate_add c r i j n hr

local notation "Iterate" => Specs.YeChenExp.Scales.rescaledIterate
local notation "νreg" => Specs.YeChenExp.MRegular.regularField

private theorem disk_open : IsOpen unitDisk := isOpen_ball

private theorem disk_zero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one

private theorem locallyUniform_of_holomorphicLimit {l : Filter ℕ} {V : Set ℂ}
    {F : ℕ → ℂ → ℂ} {Q : ℂ → ℂ}
    (h : HolomorphicConvergesOn l (fun _ => univ) V F Q) :
    TendstoLocallyUniformlyOn F Q l V :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact h.1.1).mpr
    (fun _ hKV hK => (h.2.2 hK hKV).2)

private theorem jointlyTendsto_iff {l : Filter ℕ} {V : Set ℂ}
    {F : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} (hV : IsOpen V) (hQ : ContinuousOn Q V) :
    TendstoLocallyUniformlyOn F Q l V ↔
      ∀ z ∈ V, Tendsto (fun x : ℕ × ℂ => F x.1 x.2) (l ×ˢ 𝓝 z) (𝓝 (Q z)) := by
  rw [hV.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  apply forall₂_congr
  intro z hz
  have h : Tendsto (fun x : ℕ × ℂ => Q x.2) (l ×ˢ 𝓝 z) (𝓝 (Q z)) :=
    ((hQ z hz).continuousAt (hV.mem_nhds hz)).tendsto.comp tendsto_snd
  exact ⟨fun ha => Uniform.tendsto_nhds_right.2
      ((Uniform.tendsto_nhds_right.1 h).uniformity_trans ha),
    fun ha => (Uniform.tendsto_nhds_left.1 h).uniformity_trans
      (Uniform.tendsto_nhds_right.1 ha)⟩

private theorem locallyUniform_comp_of_mapsTo {l : Filter ℕ} {V : Set ℂ}
    {F G : ℕ → ℂ → ℂ} {P Q : ℂ → ℂ} (hV : IsOpen V)
    (hP : ContinuousOn P V) (hQ : ContinuousOn Q V) (hm : MapsTo Q V V)
    (hF : TendstoLocallyUniformlyOn F P l V) (hG : TendstoLocallyUniformlyOn G Q l V) :
    TendstoLocallyUniformlyOn (fun n => F n ∘ G n) (P ∘ Q) l V := by
  refine (jointlyTendsto_iff hV (hP.comp hQ hm)).2 fun z hz => ?_
  have hg := (jointlyTendsto_iff hV hQ).1 hG z hz
  have hf := (jointlyTendsto_iff hV hP).1 hF (Q z) (hm hz)
  exact hf.comp (tendsto_fst.prodMk hg)

private theorem cover_surjOn {A B : Set ℂ} {G : ℂ → ℂ}
    (h : PlaneHolomorphicCover A B G) : SurjOn G A B := by
  obtain ⟨hm, hs, _⟩ := h.2.2.1
  intro y hy
  obtain ⟨z, hz⟩ := hs ⟨y, hy⟩
  exact ⟨z, z.2, congrArg Subtype.val hz⟩

private theorem cover_mapsTo {A B : Set ℂ} {G : ℂ → ℂ}
    (h : PlaneHolomorphicCover A B G) : MapsTo G A B := by
  obtain ⟨hm, _, _⟩ := h.2.2.1
  exact hm

private theorem cover_holomorphic {A B : Set ℂ} {G : ℂ → ℂ}
    (h : PlaneHolomorphicCover A B G) : D12Complex.HolomorphicOn A G :=
  (plane_holomorphic_iff A G).1 h.2.1

private theorem cover_deriv_ne_zero {A B : Set ℂ} {G : ℂ → ℂ}
    (h : PlaneHolomorphicCover A B G) {z : ℂ} (hz : z ∈ A) : deriv G z ≠ 0 := by
  obtain ⟨W, Z, g, hzW, hW, _, _, hm, _, hleft, _, hg⟩ := h.2.2.2 z hz
  have hD := ((cover_holomorphic h).2 z hz).hasDerivAt
  have hgD := ((plane_holomorphic_iff Z g).1 hg).2 (G z) (hm hzW)
  have hcomp := hgD.hasDerivAt.comp z hD
  have heq : g ∘ G =ᶠ[𝓝 z] id := eventually_of_mem (hW.mem_nhds hzW) fun x hx => hleft hx
  have hprod := (hcomp.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id z)
  intro he
  rw [he, mul_zero] at hprod
  exact zero_ne_one hprod

private theorem cover_nonconstant {A B : Set ℂ} {G : ℂ → ℂ}
    (h : PlaneHolomorphicCover A B G) {z : ℂ} (hz : z ∈ A) :
    ∃ x ∈ A, ∃ y ∈ A, G x ≠ G y := by
  by_contra! hc
  have heq : G =ᶠ[𝓝 z] fun _ => G z :=
    eventually_of_mem ((cover_holomorphic h).1.mem_nhds hz) fun y hy => hc y hy z hz
  have hder := ((hasDerivAt_const z (G z)).congr_of_eventuallyEq heq).deriv
  exact cover_deriv_ne_zero h hz hder

private theorem disk_deck_of_fiber {G : ℂ → ℂ} {V : Set ℂ}
    (hc : PlaneHolomorphicCover unitDisk V G) (hs : IsSimplyConnected unitDisk)
    {x y : ℂ} (hx : x ∈ unitDisk) (hy : y ∈ unitDisk) (hxy : G x = G y) :
    ∃ T ∈ deckGroup G, toPlaneMap T x = y := by
  obtain ⟨g, k, hg, hk, hgm, hkm, hxy', _, hleft, hright, heq, _, _⟩ :=
    pointed_cover_equivalence plane_atlas plane_atlas plane_atlas hs hs hc hc hx hy hxy
  have hp : D12Complex.BiholomorphicPair unitDisk unitDisk g k :=
    ⟨(plane_holomorphic_iff _ _).1 hg, (plane_holomorphic_iff _ _).1 hk,
      hgm, hkm, hleft, hright⟩
  refine ⟨YeChenExp.Aut.ofPair hp, ?_, ?_⟩
  · intro z
    rw [YeChenExp.Aut.ofPair_apply]
    exact heq z.2
  · exact (YeChenExp.Aut.toPlaneMap_apply_of_mem _ hx).trans hxy'

private theorem injective_of_trivial_deck {G : ℂ → ℂ} {V : Set ℂ}
    (hc : PlaneHolomorphicCover unitDisk V G) (hs : IsSimplyConnected unitDisk)
    (hΔ : deckGroup G = ⊥) : InjOn G unitDisk := by
  intro x hx y hy hxy
  obtain ⟨T, hT, hTy⟩ := disk_deck_of_fiber hc hs hx hy hxy
  rw [hΔ, Subgroup.mem_bot] at hT
  subst T
  exact (YeChenExp.Aut.one_apply hx).symm.trans hTy

private theorem deck_fixes_center {G : ℂ → ℂ} {V : Set ℂ}
    (hc : PlaneHolomorphicCover unitDisk V G) (hs : IsSimplyConnected unitDisk)
    {T : Aut unitDisk} (hT : T ∈ deckGroup G) (h0 : toPlaneMap T 0 = 0) : T = 1 := by
  have hpair := YeChenExp.Aut.biholomorphicPair disk_open T
  have heq : EqOn (G ∘ toPlaneMap T) G unitDisk := by
    intro z hz
    exact (congrArg G (YeChenExp.Aut.toPlaneMap_apply_of_mem T hz)).trans (hT ⟨z, hz⟩)
  apply (YeChenExp.Aut.ext_iff T 1).2
  have hl := lift_unique hc hs.isPathConnected.isConnected.isPreconnected
    (fun z hz => (hpair.1.2 z hz).continuousAt.continuousWithinAt)
    hpair.2.2.1 continuousOn_id (mapsTo_id _) heq (fun _ _ => rfl) disk_zero h0
  exact hl.trans (fun _ hz => (YeChenExp.Aut.one_apply hz).symm)

private theorem conjugation_mem_deck {G Q : ℂ → ℂ} {T : Aut unitDisk}
    (heq : EqOn (Q ∘ G ∘ toPlaneMap T) G unitDisk) (D : Aut unitDisk)
    (hD : D ∈ deckGroup G) : T⁻¹ * D * T ∈ deckGroup G := by
  intro z
  let y : unitDisk := (T⁻¹ * D * T) z
  have hy : T y = D (T z) := by
    change T ((T⁻¹ * D * T) z) = _
    rw [← YeChenExp.Aut.mul_apply_subtype, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  change G (y : ℂ) = G z
  rw [← heq y.2, ← heq z.2]
  simp only [comp_apply, YeChenExp.Aut.toPlaneMap_apply_coe, hy, hD (T z)]

private theorem axis_of_conjugation {G : ℂ → ℂ} {D T : Aut unitDisk}
    {p q : ℂ → ℂ} {a : ℝ} (hΔ : deckGroup G = Subgroup.zpowers D)
    (hp : D12Complex.BiholomorphicPair unitDisk D12Complex.upperHalfPlane p q)
    (ha : 0 < a) (ha' : a ≠ 1)
    (hD : EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) unitDisk)
    (hconj : ∀ d ∈ deckGroup G, T⁻¹ * d * T ∈ deckGroup G) :
    (T⁻¹ * D * T = D ∨ T⁻¹ * D * T = D⁻¹) ∧
      ((∃ b : ℝ, 0 < b ∧ EqOn (p ∘ toPlaneMap T) (fun z => (b : ℂ) * p z) unitDisk) ∨
       (∃ b : ℝ, 0 < b ∧ EqOn (p ∘ toPlaneMap T) (fun z => -(b : ℂ) / p z) unitDisk)) := by
  obtain ⟨E, _, _, hE⟩ := chart_conjugacy hp
  have hD' := (hE D (fun z => (a : ℂ) * z)).1 hD
  have hh (d : Aut D12Complex.upperHalfPlane) (hd : d ∈ Subgroup.zpowers (E D)) :
      (E T)⁻¹ * d * E T ∈ Subgroup.zpowers (E D) := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
    have hm := hconj (D ^ n) (hΔ.symm ▸ Subgroup.zpow_mem_zpowers D n)
    rw [hΔ] at hm
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, by simpa using congrArg E hm⟩
  obtain ⟨haxis, hgenerator⟩ := hyperbolic_cyclic_normalizer (E D) (E T) a ha ha' hD' hh
  refine ⟨hgenerator.imp (fun h => E.injective (by simpa using h))
    (fun h => E.injective (by simpa using h)), ?_⟩
  rcases (axis_endpoint_stabilizer (E T)).1 haxis with ⟨b, hb, he⟩ | ⟨b, hb, he⟩
  · exact Or.inl ⟨b, hb, (hE T _).2 he⟩
  · exact Or.inr ⟨b, hb, (hE T _).2 he⟩

private theorem rotation_involutive_of_field {G Q ν : ℂ → ℂ} {V : Set ℂ}
    {T : Aut unitDisk} (hc : PlaneHolomorphicCover unitDisk V G)
    (hQ : D12Complex.HolomorphicOn V Q) (hT : toPlaneMap T 0 = 0)
    (heq : EqOn (Q ∘ G ∘ toPlaneMap T) G unitDisk)
    (hν : ν (G 0) ≠ 0) (hphase : Field.pullback Q ν (G 0) = ν (G 0)) :
    T * T = 1 := by
  have hfix : Q (G 0) = G 0 := by simpa only [comp_apply, hT] using heq disk_zero
  have hd : deriv Q (G 0) ≠ 0 := by
    intro hz
    rw [Field.pullback, hz, map_zero, zero_div, mul_zero] at hphase
    exact hν hphase.symm
  have hreal : starRingEnd ℂ (deriv Q (G 0)) = deriv Q (G 0) := by
    have hh : ν (G 0) * (starRingEnd ℂ (deriv Q (G 0)) / deriv Q (G 0)) =
        ν (G 0) * 1 := by simpa only [Field.pullback, hfix, mul_one] using hphase
    exact (div_eq_iff hd).1 (mul_left_cancel₀ hν hh) |>.trans (one_mul _)
  obtain ⟨u, hu, hrot⟩ := D12Complex.DiskAutomorphisms.rotation_of_pair_fix_zero
    (YeChenExp.Aut.biholomorphicPair disk_open T) hT
  have htDer : HasDerivAt (toPlaneMap T) u 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_mul u).congr_of_eventuallyEq
      (eventually_of_mem (disk_open.mem_nhds disk_zero) fun z hz => hrot hz)
      |>.congr_deriv (mul_one u)
  have hgDer := ((cover_holomorphic hc).2 0 disk_zero).hasDerivAt
  have hqDer := (hQ.2 _ (cover_mapsTo hc disk_zero)).hasDerivAt
  have houter : HasDerivAt (Q ∘ G) (deriv Q (G 0) * deriv G 0) (toPlaneMap T 0) := by
    rw [hT]
    exact hqDer.comp 0 hgDer
  have hchain := houter.comp 0 htDer
  have hprod : deriv Q (G 0) * (deriv G 0 * u) = deriv G 0 := by
    have hchain' := (hchain.congr_of_eventuallyEq
      (eventually_of_mem (disk_open.mem_nhds disk_zero) fun z hz => (heq hz).symm)).unique hgDer
    simpa only [mul_assoc] using hchain'
  have hunit : deriv Q (G 0) * u = 1 := by
    apply mul_left_cancel₀ (cover_deriv_ne_zero hc disk_zero)
    calc
      deriv G 0 * (deriv Q (G 0) * u) = deriv Q (G 0) * (deriv G 0 * u) := by ring
      _ = deriv G 0 * 1 := by rw [hprod, mul_one]
  have huconj : u = starRingEnd ℂ u := by
    apply mul_left_cancel₀ hd
    calc
      deriv Q (G 0) * u = 1 := hunit
      _ = deriv Q (G 0) * starRingEnd ℂ u := by
        have he := congrArg (starRingEnd ℂ) hunit
        rw [map_mul, map_one, hreal] at he
        exact he.symm
  have huu : u * u = 1 := by
    calc
      u * u = u * starRingEnd ℂ u := congrArg (u * ·) huconj
      _ = 1 := by simpa [hu] using Complex.mul_conj' u
  apply (YeChenExp.Aut.ext_iff _ _).2
  intro z hz
  rw [YeChenExp.Aut.mul_apply _ _ hz, YeChenExp.Aut.one_apply hz, hrot (YeChenExp.Aut.mapsTo T hz), hrot hz]
  change u * (u * z) = z
  rw [← mul_assoc, huu, one_mul]

private theorem commute_of_matching_limits {c : ℂ} {r : ℕ → ℝ}
    {U : Limits.FreeUltrafilter} {i j : ℕ → ℕ} {V : Set ℂ}
    {G P Q : ℂ → ℂ} {S T : Aut unitDisk} (hscale : IsScale U r)
    (hc : PlaneHolomorphicCover unitDisk V G) (hG : InjOn G unitDisk)
    (hP : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V (Iterate c r i) P)
    (hQ : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V (Iterate c r j) Q)
    (hPm : MapsTo P V V) (hQm : MapsTo Q V V)
    (hS : EqOn (P ∘ G ∘ toPlaneMap S) G unitDisk)
    (hT : EqOn (Q ∘ G ∘ toPlaneMap T) G unitDisk) : Commute S T := by
  let _ : NeBot (freeFilter U) := U.1.neBot
  have hPc : ContinuousOn P V := fun z hz => (hP.1.2 z hz).continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q V := fun z hz => (hQ.1.2 z hz).continuousAt.continuousWithinAt
  have hlP := locallyUniform_of_holomorphicLimit hP
  have hlQ := locallyUniform_of_holomorphicLimit hQ
  have hcomm : EqOn (P ∘ Q) (Q ∘ P) V := by
    intro z hz
    have hpq := (locallyUniform_comp_of_mapsTo hc.1 hPc hQc hQm hlP hlQ).tendsto_at hz
    have hqp := (locallyUniform_comp_of_mapsTo hc.1 hQc hPc hPm hlQ hlP).tendsto_at hz
    refine tendsto_nhds_unique hpq (hqp.congr fun n => ?_)
    rw [← rescaled_comp c r i j n (hscale.1 n).ne',
      ← rescaled_comp c r j i n (hscale.1 n).ne']
    congr 2
    funext n
    exact Nat.add_comm _ _
  apply Commute.inv_inv_iff.mp
  change S⁻¹ * T⁻¹ = T⁻¹ * S⁻¹
  apply (YeChenExp.Aut.ext_iff _ _).2
  intro z hz
  have hS' : EqOn (G ∘ toPlaneMap S⁻¹) (P ∘ G) unitDisk := by
    intro x hx
    have h := hS (YeChenExp.Aut.mapsTo S⁻¹ hx)
    simpa only [comp_apply, ← YeChenExp.Aut.mul_apply _ _ hx, mul_inv_cancel,
      YeChenExp.Aut.one_apply hx] using h.symm
  have hT' : EqOn (G ∘ toPlaneMap T⁻¹) (Q ∘ G) unitDisk := by
    intro x hx
    have h := hT (YeChenExp.Aut.mapsTo T⁻¹ hx)
    simpa only [comp_apply, ← YeChenExp.Aut.mul_apply _ _ hx, mul_inv_cancel,
      YeChenExp.Aut.one_apply hx] using h.symm
  apply hG (YeChenExp.Aut.mapsTo _ hz) (YeChenExp.Aut.mapsTo _ hz)
  rw [YeChenExp.Aut.mul_apply _ _ hz, YeChenExp.Aut.mul_apply _ _ hz]
  change (G ∘ toPlaneMap S⁻¹) (toPlaneMap T⁻¹ z) =
    (G ∘ toPlaneMap T⁻¹) (toPlaneMap S⁻¹ z)
  rw [hS' (YeChenExp.Aut.mapsTo _ hz), hT' (YeChenExp.Aut.mapsTo _ hz)]
  simp only [comp_apply]
  rw [show G (toPlaneMap T⁻¹ z) = Q (G z) from hT' hz,
    show G (toPlaneMap S⁻¹ z) = P (G z) from hS' hz]
  exact hcomm (cover_mapsTo hc hz)

private theorem exclude_positive_center {c : ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {k : ℕ → ℕ} {w : ℂ} {G Q : ℂ → ℂ} {T : Aut unitDisk}
    (h153 : M153.countability_and_exclusion_of_identity_limits_type)
    (hreg : MRegime.MRegime c μ) (hs : IsScale U r)
    (hk : k ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hpos : ∀ᶠ n in freeFilter U, 1 ≤ k n)
    (hw : G 0 = w) (hT : toPlaneMap T 0 = 0)
    {V : Set ℂ} (hc : PlaneHolomorphicCover unitDisk V G)
    (hQ : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V (Iterate c r k) Q)
    (hQc : PlaneHolomorphicCover V V Q) (heq : EqOn (Q ∘ G ∘ toPlaneMap T) G unitDisk)
    (hν : νreg U r μ w ≠ 0)
    (hphase : Field.pullback Q (νreg U r μ) w = νreg U r μ w) : False := by
  have hTT := rotation_involutive_of_field hc hQ.1 hT heq (hw ▸ hν) (hw ▸ hphase)
  have hQQ : EqOn (Q ∘ Q) id V := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := cover_surjOn hc hz
    have he := heq (YeChenExp.Aut.mapsTo T hx)
    have hh : Q (G x) = G (toPlaneMap T x) := by
      simpa only [comp_apply, ← YeChenExp.Aut.mul_apply _ _ hx, hTT, YeChenExp.Aut.one_apply hx] using he
    exact (congrArg Q hh).trans (heq hx)
  have hcont : ContinuousOn Q V := fun z hz => (hQ.1.2 z hz).continuousAt.continuousWithinAt
  have hl := locallyUniform_of_holomorphicLimit hQ
  have hll := (locallyUniform_comp_of_mapsTo hc.1 hcont hcont (cover_mapsTo hQc) hl hl).congr_right hQQ
  have hstep : TendstoLocallyUniformlyOn (Iterate c r (fun n => k n + k n))
      id (freeFilter U) V := hll.congr (fun n z _ =>
        congrFun (rescaled_comp c r k k n (hs.1 n).ne') z |>.symm)
  have hwV : w ∈ V := hw ▸ cover_mapsTo hc disk_zero
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hc.1 w hwV
  have heff : (fun n => k n + k n) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
    simpa [Fin.sum_univ_two, two_mul] using
      sum_mem_effectiveTimes c μ U r hreg hs 2 (fun _ => k) (fun _ => hk)
  apply (h153 c μ U r hreg hs).2.2 _ w ρ heff (hpos.mono fun n hn => by omega) hρ
  refine ⟨⟨isOpen_ball, fun _ _ => differentiableAt_id⟩, ?_, ?_⟩
  · filter_upwards [hQ.2.1] with n hn
    refine ⟨isOpen_ball, fun z _ => ?_⟩
    rw [rescaled_comp c r k k n (hs.1 n).ne']
    exact (hn.2 _ (mem_univ _)).comp _ (hn.2 _ (mem_univ _))
  · intro K hK hKball
    exact ⟨Eventually.of_forall fun _ => hKball,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hc.1).1 hstep K (hKball.trans hball) hK⟩

/-- Matching lifts satisfy center exclusion, commutation for trivial deck group,
and the conjugation and axis conclusions, given identity exclusion and the
source image covering theorem. -/
theorem source_matching_lifts_conditional
    (h153 : M153.countability_and_exclusion_of_identity_limits_type)
    (hcover : MImageCover.source_image_cover_type) :
    source_matching_lifts_type := by
  intro c μ Γ U r m H w h
  let R := regularLocus U r μ
  let V := connectedComponentIn R w
  let _ : NeBot (freeFilter U) := U.1.neBot
  obtain ⟨G, hG, hw, hc, hsc, hall⟩ := hcover c μ Γ U r m H w h
  have hc : PlaneHolomorphicCover unitDisk V G := hc
  have hwV : w ∈ V := hw ▸ cover_mapsTo hc disk_zero
  have hwR : w ∈ R := connectedComponentIn_subset R w hwV
  have hreg : MRegime.MRegime c μ := h.1.1
  have hs : IsScale U r := h.1.2.2.1
  have hlimit (k : ℕ → ℕ) (T : Aut unitDisk) (hm : IsMatchingLift c μ U r H w G k T) :
      ∃ Q, HolomorphicConvergesOn (freeFilter U) (fun _ => univ) V (Iterate c r k) Q ∧
        PlaneHolomorphicCover V V Q ∧
        (k =ᶠ[freeFilter U] (fun _ => 0) → Q = id) ∧
        EqOn (Q ∘ G ∘ toPlaneMap T) G unitDisk := by
    obtain ⟨hk, hb, hlim, hV⟩ := hm
    obtain ⟨x, hx, y, hy, hxy⟩ := cover_nonconstant hc disk_zero
    have hnc : ∃ z ∈ unitDisk, ∃ v ∈ unitDisk,
        (G ∘ toPlaneMap T) z ≠ (G ∘ toPlaneMap T) v := by
      refine ⟨toPlaneMap T⁻¹ x, YeChenExp.Aut.mapsTo T⁻¹ hx, toPlaneMap T⁻¹ y, YeChenExp.Aut.mapsTo T⁻¹ hy, ?_⟩
      simpa only [comp_apply, ← YeChenExp.Aut.mul_apply _ _ hx, ← YeChenExp.Aut.mul_apply _ _ hy,
        mul_inv_cancel, YeChenExp.Aut.one_apply hx, YeChenExp.Aut.one_apply hy] using hxy
    obtain ⟨Q, hQ, hQc, h0, heq, _, _⟩ := hall k _ hk hb hlim hnc
    change connectedComponentIn R ((G ∘ toPlaneMap T) 0) = V at hV
    change HolomorphicConvergesOn (freeFilter U) (fun _ => univ)
      (connectedComponentIn R ((G ∘ toPlaneMap T) 0)) (Iterate c r k) Q at hQ
    change PlaneHolomorphicCover (connectedComponentIn R ((G ∘ toPlaneMap T) 0)) V Q at hQc
    rw [hV] at hQ hQc
    exact ⟨Q, hQ, hQc, h0, heq⟩
  refine ⟨G, hG, hw, ?_, ?_, ?_, ?_⟩
  · intro k T hm hT
    obtain ⟨Q, hQ, hQc, hzero, heq⟩ := hlimit k T hm
    have hk0 : k =ᶠ[freeFilter U] (fun _ => 0) := by
      by_contra hn
      have hpos : ∀ᶠ n in freeFilter U, 1 ≤ k n := by
        change ¬ (∀ᶠ n in U.1, k n = 0) at hn
        exact (Ultrafilter.eventually_not.mpr hn).mono fun n hn0 => Nat.pos_of_ne_zero hn0
      have hnorm := (regularField_properties U r μ).2.2 w hwR
      have hν : νreg U r μ w ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hV : D12Complex.IsDomain V :=
        ⟨⟨w, hwV⟩, hc.1, isPreconnected_connectedComponentIn⟩
      have hphase := (rescaledIterate_preserves_regularField c U r k (Julia.J c) V μ Q
        hreg.1.1 hs hreg.1.2.2.2 hV (cover_nonconstant hQc hwV) hQ).2.2
      exact exclude_positive_center h153 hreg hs hm.1 hpos hw hT hc hQ hQc heq hν
        (hphase (show w ∈ V ∩ R from ⟨hwV, hwR⟩))
    have hd : T ∈ deckGroup G := by
      have he := hzero hk0
      intro z
      simpa only [he, comp_apply, id_eq, YeChenExp.Aut.toPlaneMap_apply_coe] using heq z.2
    exact ⟨hk0, deck_fixes_center hc hsc hd hT⟩
  · intro hΔ i j S T hi hj
    obtain ⟨P, hP, hPc, _, hS⟩ := hlimit i S hi
    obtain ⟨Q, hQ, hQc, _, hT⟩ := hlimit j T hj
    exact commute_of_matching_limits hs hc (injective_of_trivial_deck hc hsc hΔ)
      hP hQ (cover_mapsTo hPc) (cover_mapsTo hQc) hS hT
  · intro k T hm D hD
    obtain ⟨Q, _, _, _, heq⟩ := hlimit k T hm
    exact conjugation_mem_deck heq D hD
  · intro D p q a hΔ hp ha ha' hD k T hm
    obtain ⟨Q, _, _, _, heq⟩ := hlimit k T hm
    exact axis_of_conjugation hΔ hp ha ha' hD (conjugation_mem_deck heq)

end YeChenExp

theorem _root_.«YeChenExp».«source_matching_lifts» : _root_.«Specs».«YeChenExp».«MMatchLifts».«source_matching_lifts_type» :=
  @_root_.«YeChenExp».«source_matching_lifts_conditional» (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits») (@_root_.«YeChenExp».«source_image_cover»)
