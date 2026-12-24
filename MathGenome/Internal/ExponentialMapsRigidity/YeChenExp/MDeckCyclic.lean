import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDeckCyclic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLinearField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAutomorphism
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Cover
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImageField
noncomputable section

open Set Function Filter Topology MeasureTheory
open Specs.YeChenExp
open _root_.D12Complex (IsDomain BiholomorphicPair HolomorphicOn upperHalfPlane)
open MDeckCyclic

namespace YeChenExp

open Aut YeChenExp.MAutomorphism
open Specs.YeChenExp.Field (pullback)
open private chart_nonzero pullback_eqOn_of_eqOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

local notation "𝔻₀" => Specs.YeChenExp.Base.unitDisk
local notation "ℍ₀" => upperHalfPlane

private theorem disk_open : IsOpen 𝔻₀ := Metric.isOpen_ball

private theorem zero_disk : (0 : ℂ) ∈ 𝔻₀ := Metric.mem_ball_self zero_lt_one

private theorem disk_domain : IsDomain 𝔻₀ :=
  ⟨⟨0, zero_disk⟩, disk_open, (convex_ball (0 : ℂ) 1).isPreconnected⟩

private theorem open_exists_ne {A : Set ℂ} (ho : IsOpen A) {x : ℂ} (hx : x ∈ A) :
    ∃ y ∈ A, y ≠ x := by
  by_contra! he
  have hA : A = {x} := Subset.antisymm
    (fun y hy => Set.mem_singleton_iff.mpr (he y hy)) (Set.singleton_subset_iff.mpr hx)
  exact not_isOpen_singleton x (hA ▸ ho)

private theorem deck_free {G : ℂ → ℂ} {V : Set ℂ}
    (hp : Geometry.PlaneHolomorphicCover 𝔻₀ V G)
    {T : Aut 𝔻₀} (hT : T ∈ deckGroup G) {z : ℂ} (hz : z ∈ 𝔻₀)
    (he : toPlaneMap T z = z) : T = 1 := by
  obtain ⟨p, _, hpCov⟩ := hp.2.2.1
  let : PreconnectedSpace 𝔻₀ := isPreconnected_iff_preconnectedSpace.mp disk_domain.2.2
  have hcomp : p.restrict G 𝔻₀ V ∘ T = p.restrict G 𝔻₀ V ∘ (1 : Aut 𝔻₀) := by
    funext x
    exact Subtype.ext (hT x)
  have h := hpCov.eq_of_comp_eq T.val.continuous (1 : Aut 𝔻₀).val.continuous
    hcomp ⟨z, hz⟩ (Subtype.ext ((toPlaneMap_apply_of_mem T hz).symm.trans he))
  exact Aut.ext (congrFun h)

private theorem deck_discrete {G : ℂ → ℂ} {V : Set ℂ}
    (hp : Geometry.PlaneHolomorphicCover 𝔻₀ V G) : DiscreteTopology (deckGroup G) := by
  obtain ⟨W, Z, g, hW, hoW, _, _, _, _, hinv, _, _⟩ := hp.2.2.2 0 zero_disk
  let o : 𝔻₀ := ⟨0, zero_disk⟩
  let ev : deckGroup G → ℂ := fun T => (T.val o : ℂ)
  have hc : Continuous ev :=
    continuous_subtype_val.comp (((continuous_eval_const o).comp
      (continuous_toContinuousMap (A := 𝔻₀))).comp continuous_subtype_val)
  apply (discrete_iff_isolated_one (deckGroup G)).mpr
  have he : ev ⁻¹' W = ({1} : Set (deckGroup G)) := by
    ext T
    constructor
    · intro ht
      have hfix : toPlaneMap T.val 0 = 0 := by
        rw [toPlaneMap_apply_of_mem T.val zero_disk]
        exact (hinv ht).symm.trans ((congrArg g (T.property o)).trans (hinv hW))
      exact mem_singleton_iff.mpr (Subtype.ext (deck_free hp T.property zero_disk hfix))
    · rintro (rfl : T = 1)
      exact hW
  rw [← he]
  exact hoW.preimage hc

private theorem deck_field {G χ ν : ℂ → ℂ} {V : Set ℂ} {ω : ℂ}
    (hp : Geometry.PlaneHolomorphicCover 𝔻₀ V G)
    (hf : EqOn (pullback G ν) (pullback χ (fun _ => ω)) 𝔻₀)
    {T : Aut 𝔻₀} (hT : T ∈ deckGroup G) :
    EqOn (pullback (toPlaneMap T) (pullback χ (fun _ => ω)))
      (pullback χ (fun _ => ω)) 𝔻₀ := by
  have hh : HolomorphicOn 𝔻₀ G := (Cover.plane_holomorphic_iff 𝔻₀ G).mp hp.2.1
  have h := biholomorphicPair disk_open T
  have he : EqOn (G ∘ toPlaneMap T) G 𝔻₀ := by
    intro z hz
    simpa only [comp_apply, toPlaneMap_apply_of_mem T hz] using hT ⟨z, hz⟩
  intro z hz
  have hpb := pullback_comp 𝔻₀ 𝔻₀ (toPlaneMap T) G ν h.1 hh h.2.2.1 hz
  have hepb : pullback (G ∘ toPlaneMap T) ν z = pullback G ν z :=
    pullback_eqOn_of_eqOn (μ := ν) disk_open he hz
  calc
    _ = pullback (toPlaneMap T) (pullback G ν) z := by
      exact congrArg (fun u => u * (starRingEnd ℂ (deriv (toPlaneMap T) z) /
        deriv (toPlaneMap T) z)) (hf (mapsTo T hz)).symm
    _ = pullback G ν z := hpb.symm.trans hepb
    _ = _ := hf hz

private theorem affine_deck {G χ k ν : ℂ → ℂ} {V : Set ℂ} {ω : ℂ}
    (hp : Geometry.PlaneHolomorphicCover 𝔻₀ V G)
    (hf : EqOn (pullback G ν) (pullback χ (fun _ => ω)) 𝔻₀)
    (hχ : BiholomorphicPair 𝔻₀ (χ '' 𝔻₀) χ k) (hω : ‖ω‖ = 1)
    {E : Aut 𝔻₀ ≃* Aut (χ '' 𝔻₀)}
    (hE : ∀ (T : Aut 𝔻₀) (F : ℂ → ℂ),
      EqOn (χ ∘ toPlaneMap T) (F ∘ χ) 𝔻₀ ↔ EqOn (toPlaneMap (E T)) F (χ '' 𝔻₀))
    {T : Aut 𝔻₀} (hT : T ∈ deckGroup G) :
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧
      EqOn (toPlaneMap (E T)) (fun z => (a : ℂ) * z + b) (χ '' 𝔻₀) := by
  have h := biholomorphicPair disk_open T
  have hAE : pullback (toPlaneMap T) (pullback χ (fun _ => ω))
      =ᵐ[Specs.YeChenExp.Base.planeArea.restrict 𝔻₀] pullback χ (fun _ => ω) := by
    filter_upwards [ae_restrict_mem disk_open.measurableSet] with z hz
    exact deck_field hp hf hT hz
  obtain ⟨a, b, ha, hb⟩ := realAffine_in_field_coordinates 𝔻₀ 𝔻₀ (χ '' 𝔻₀) (χ '' 𝔻₀)
    (toPlaneMap T) χ k χ k ω disk_domain hχ hχ
    ⟨h.1, fun _ hz => chart_nonzero h hz⟩ (mapsTo T) hω hAE
  refine ⟨a, b, ha, (hE T _).mp ?_⟩
  intro z hz
  simpa only [comp_apply, hχ.2.2.2.2.1 hz] using hb (hχ.2.2.1 hz)

private theorem disk_deck_normal_forms {D : Aut 𝔻₀}
    (hne : D ≠ 1) (hfree : ∀ z ∈ 𝔻₀, toPlaneMap D z ≠ z) :
    (∃ (p q : ℂ → ℂ) (b : ℝ), BiholomorphicPair 𝔻₀ ℍ₀ p q ∧ b ≠ 0 ∧
        EqOn (p ∘ toPlaneMap D) (fun z => p z + (b : ℂ)) 𝔻₀) ∨
    (∃ (p q : ℂ → ℂ) (a : ℝ), BiholomorphicPair 𝔻₀ ℍ₀ p q ∧ 0 < a ∧ a ≠ 1 ∧
        EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) 𝔻₀) := by
  rcases disk_normal_forms D hne with ⟨p, q, u, hp, _, _, hform⟩ | h
  · let z := q 0
    have hz : z ∈ 𝔻₀ := hp.2.2.2.1 zero_disk
    have hz0 : p z = 0 := hp.2.2.2.2.2 zero_disk
    have he : p (toPlaneMap D z) = p z := by simpa [hz0] using hform hz
    exact False.elim (hfree z hz ((show LeftInvOn q p 𝔻₀ from hp.2.2.2.2.1).injOn (mapsTo D hz) hz he))
  · exact h

private theorem disk_free_mul_self_ne_one {D : Aut 𝔻₀} (hne : D ≠ 1)
    (hfree : ∀ z ∈ 𝔻₀, toPlaneMap D z ≠ z) : D * D ≠ 1 := by
  intro ht
  have hs : toPlaneMap D (toPlaneMap D 0) = 0 := by
    rw [← mul_apply D D zero_disk, ht, one_apply zero_disk]
  rcases disk_deck_normal_forms hne hfree with ⟨p, q, b, _, hb, hf⟩ |
    ⟨p, q, a, hp, ha, hne₁, hf⟩
  · have h := hf (mapsTo D zero_disk)
    change p (toPlaneMap D (toPlaneMap D 0)) = p (toPlaneMap D 0) + (b : ℂ) at h
    rw [hs, show p (toPlaneMap D 0) = p 0 + (b : ℂ) from hf zero_disk] at h
    have hb' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re] at hb'
    exact hb (by linarith)
  · have h := hf (mapsTo D zero_disk)
    change p (toPlaneMap D (toPlaneMap D 0)) = (a : ℂ) * p (toPlaneMap D 0) at h
    rw [hs, show p (toPlaneMap D 0) = (a : ℂ) * p 0 from hf zero_disk] at h
    have hpos : 0 < (p 0).im := hp.2.2.1 zero_disk
    have hh := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hh
    have hsq : a * a = 1 := by
      apply mul_right_cancel₀ hpos.ne'
      rw [mul_assoc, ← hh, one_mul]
    exact hne₁ (by nlinarith)

private theorem discrete_map_of_equiv {A B : Set ℂ} (E : Aut A ≃* Aut B)
    (hcont : Continuous E.symm) (H : Subgroup (Aut A)) [DiscreteTopology H] :
    DiscreteTopology (H.map E.toMonoidHom) := by
  have he : E.symm ⁻¹' (H : Set (Aut A)) = (H.map E.toMonoidHom : Set (Aut B)) := by
    ext T
    constructor
    · intro hT
      exact ⟨E.symm T, hT, E.apply_symm_apply T⟩
    · rintro ⟨S, hS, rfl⟩
      simpa using hS
  have hd := DiscreteTopology.preimage_of_continuous_injective
    (H : Set (Aut A)) hcont E.symm.injective
  change DiscreteTopology (↥(H.map E.toMonoidHom : Set (Aut B)))
  rwa [← he]

private theorem affine_inv {A : Set ℂ} {T : Aut A} {a b : ℂ} (ha : a ≠ 0)
    (hf : EqOn (toPlaneMap T) (fun z => a * z + b) A) :
    EqOn (toPlaneMap T⁻¹) (fun z => a⁻¹ * (z - b)) A := by
  intro z hz
  have h := hf (mapsTo T⁻¹ hz)
  rw [← mul_apply T T⁻¹ hz, mul_inv_cancel, one_apply hz] at h
  change z = a * toPlaneMap T⁻¹ z + b at h
  have he : z - b = a * toPlaneMap T⁻¹ z := sub_eq_of_eq_add h
  change toPlaneMap T⁻¹ z = a⁻¹ * (z - b)
  rw [he, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private theorem conjugate_translation {A : Set ℂ} {T S : Aut A} {a b d : ℂ}
    (hT : EqOn (toPlaneMap T) (fun z => a * z + b) A)
    (hS : EqOn (toPlaneMap S) (fun z => z + d) A) :
    EqOn (toPlaneMap (T * S * T⁻¹)) (fun z => z + a * d) A := by
  intro z hz
  have h := mapsTo T⁻¹ hz
  have he := mul_apply T T⁻¹ hz
  rw [mul_inv_cancel, one_apply hz, hT h] at he
  rw [mul_apply (T * S) T⁻¹ hz, mul_apply T S h, hT (mapsTo S h), hS h]
  dsimp at he ⊢
  linear_combination -he

private theorem no_small_slope_with_translation {A : Set ℂ} (hA : IsOpen A)
    (hN : A.Nonempty) {H : Subgroup (Aut A)} [DiscreteTopology H]
    {T S : Aut A} (hT : T ∈ H) (hS : S ∈ H) {a b d : ℂ}
    (ha : a ≠ 0) (hs : ‖a‖ < 1) (hd : d ≠ 0)
    (hf : EqOn (toPlaneMap T) (fun z => a * z + b) A)
    (hg : EqOn (toPlaneMap S) (fun z => z + d) A) : False := by
  -- Each successive conjugation multiplies the translation vector by the slope.
  let C : ℕ → H := fun n => ⟨T ^ n * S * (T ^ n)⁻¹,
    H.mul_mem (H.mul_mem (H.pow_mem hT n) hS) (H.inv_mem (H.pow_mem hT n))⟩
  have hform (n : ℕ) : EqOn (toPlaneMap (C n).val) (fun z => z + a ^ n * d) A := by
    induction n with
    | zero => simpa [C] using hg
    | succ n ih =>
      have he : (C (n + 1)).val = T * (C n).val * T⁻¹ := by
        change T ^ (n + 1) * S * (T ^ (n + 1))⁻¹ = T * (T ^ n * S * (T ^ n)⁻¹) * T⁻¹
        rw [pow_succ', mul_inv_rev]
        simp only [mul_assoc]
      rw [he]
      simpa only [pow_succ', mul_assoc] using conjugate_translation hf ih
  have hlim : Tendsto (fun n : ℕ => a ^ n * d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs).mul_const d
  have ht : Tendsto C atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    apply (tendsto_iff_locallyUniformly hA).mpr
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn z hz
    change dist (toPlaneMap (1 : Aut A) z) (toPlaneMap (C n).val z) < ε
    rw [one_apply hz, hform n hz, dist_comm, dist_eq_norm, add_sub_cancel_left]
    simpa using hn
  obtain ⟨n, hn⟩ := (ht.eventually ((isOpen_discrete ({1} : Set H)).mem_nhds
    (show (1 : H) ∈ ({1} : Set H) from rfl))).exists
  have he : (C n).val = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hn)
  obtain ⟨z, hz⟩ := hN
  have h := hform n hz
  rw [he, one_apply hz] at h
  exact (mul_ne_zero (pow_ne_zero n ha) hd) (by linear_combination h.symm)

private theorem affine_commute {A : Set ℂ} (hA : IsOpen A) (hN : A.Nonempty)
    {H : Subgroup (Aut A)} [DiscreteTopology H] {T S : Aut A}
    (hT : T ∈ H) (hS : S ∈ H) {a b c d : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hTform : EqOn (toPlaneMap T) (fun z => a * z + b) A)
    (hSform : EqOn (toPlaneMap S) (fun z => c * z + d) A)
    (ha₁ : ‖a‖ = 1 → a = 1) (hc₁ : ‖c‖ = 1 → c = 1) : Commute T S := by
  let δ := a * d + b - (c * b + d)
  have hdiff (z : ℂ) (hz : z ∈ A) :
      toPlaneMap (T * S) z = toPlaneMap (S * T) z + δ := by
    rw [mul_apply T S hz, mul_apply S T hz, hTform (mapsTo S hz), hSform (mapsTo T hz),
      hTform hz, hSform hz]
    dsimp [δ]
    ring
  by_cases hδ : δ = 0
  · exact (ext_iff _ _).mpr (fun z hz => by simpa [hδ] using hdiff z hz)
  -- The two compositions have the same slope, so their quotient is a translation.
  let P := (T * S) * (S * T)⁻¹
  have hP : P ∈ H := H.mul_mem (H.mul_mem hT hS) (H.inv_mem (H.mul_mem hS hT))
  have hPform : EqOn (toPlaneMap P) (fun z => z + δ) A := by
    intro z hz
    rw [show P = (T * S) * (S * T)⁻¹ from rfl, mul_apply _ _ hz,
      hdiff _ (mapsTo (S * T)⁻¹ hz), ← mul_apply (S * T) (S * T)⁻¹ hz,
      mul_inv_cancel, one_apply hz]
  have hexclude (U : Aut A) (hU : U ∈ H) (e f : ℂ) (he : e ≠ 0)
      (hUform : EqOn (toPlaneMap U) (fun z => e * z + f) A) : ‖e‖ = 1 := by
    rcases lt_trichotomy ‖e‖ 1 with hlt | heq | hgt
    · exact (no_small_slope_with_translation hA hN hU hP he hlt hδ hUform hPform).elim
    · exact heq
    · have hinv : EqOn (toPlaneMap U⁻¹) (fun z => e⁻¹ * z + (-(e⁻¹ * f))) A := by
        intro z hz
        simpa only [mul_sub, sub_eq_add_neg, mul_add, mul_neg] using affine_inv he hUform hz
      have hn : ‖e⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
      exact (no_small_slope_with_translation hA hN (H.inv_mem hU) hP
        (inv_ne_zero he) hn hδ hinv hPform).elim
  exact (hδ (by simp [δ, ha₁ (hexclude T hT a b ha hTform), hc₁ (hexclude S hS c d hc hSform),
    add_comm])).elim

private theorem cyclic_deck {G : ℂ → ℂ} {V : Set ℂ}
    (hp : Geometry.PlaneHolomorphicCover 𝔻₀ V G) [DiscreteTopology (deckGroup G)]
    (hcomm : ∀ T ∈ deckGroup G, ∀ S ∈ deckGroup G, Commute T S)
    (hnt : deckGroup G ≠ ⊥) :
    ∃ D : Aut 𝔻₀, deckGroup G = Subgroup.zpowers D ∧
      Nonempty (deckGroup G ≃* Multiplicative ℤ) ∧
      ((∃ (p q : ℂ → ℂ) (b : ℝ), BiholomorphicPair 𝔻₀ ℍ₀ p q ∧ b ≠ 0 ∧
          EqOn (p ∘ toPlaneMap D) (fun z => p z + (b : ℂ)) 𝔻₀) ∨
       (∃ (p q : ℂ → ℂ) (a : ℝ), BiholomorphicPair 𝔻₀ ℍ₀ p q ∧ 0 < a ∧ a ≠ 1 ∧
          EqOn (p ∘ toPlaneMap D) (fun z => (a : ℂ) * p z) 𝔻₀)) := by
  have normal {D : Aut 𝔻₀} (hD : D ∈ deckGroup G) (hne : D ≠ 1) :=
    disk_deck_normal_forms hne (fun z hz hf => hne (deck_free hp hD hz hf))
  obtain ⟨D, hD, hne⟩ : ∃ D ∈ deckGroup G, D ≠ 1 := by
    by_contra! he
    apply hnt
    apply le_antisymm _ bot_le
    intro T hT
    exact Subgroup.mem_bot.mpr (he T hT)
  have htransport {p q : ℂ → ℂ} (hpq : BiholomorphicPair 𝔻₀ ℍ₀ p q)
      {F : ℂ → ℂ} (hf : EqOn (p ∘ toPlaneMap D) (F ∘ p) 𝔻₀)
      (classify : ∀ (H : Subgroup (Aut ℍ₀)), DiscreteTopology H →
        ∀ D' ∈ H, D' ≠ 1 → EqOn (toPlaneMap D') F ℍ₀ →
        (∀ T' ∈ H, Commute T' D') → IsCyclic H ∧ Nonempty (H ≃* Multiplicative ℤ)) :
      IsCyclic (deckGroup G) ∧ Nonempty (deckGroup G ≃* Multiplicative ℤ) := by
    obtain ⟨E, _, hc, hE⟩ := chart_conjugacy hpq
    let H := (deckGroup G).map E.toMonoidHom
    have hdisc : DiscreteTopology H := discrete_map_of_equiv E hc _
    have hD' : E D ∈ H := ⟨D, hD, rfl⟩
    have hne' : E D ≠ 1 := fun he => hne (E.injective (he.trans E.map_one.symm))
    obtain ⟨hcyc, ⟨e⟩⟩ := classify H hdisc (E D) hD' hne' ((hE D F).mp hf) (by
      rintro _ ⟨T, hT, rfl⟩
      exact (hcomm T hT D hD).map E.toMonoidHom)
    let e₀ := E.subgroupMap (deckGroup G)
    exact ⟨isCyclic_of_surjective (hH := hcyc) e₀.symm.toMonoidHom e₀.symm.surjective, ⟨e₀.trans e⟩⟩
  have hcyc : IsCyclic (deckGroup G) ∧ Nonempty (deckGroup G ≃* Multiplicative ℤ) := by
    rcases normal hD hne with ⟨p, q, b, hpq, hb, hf⟩ | ⟨p, q, a, hpq, ha, ha₁, hf⟩
    · apply htransport hpq (F := fun z => z + (b : ℂ)) hf
      intro H hd D' hD' hne' hform hall
      have h := discrete_translation_subgroup_cyclic H hd
        (fun T hT => (parabolic_centralizer D' T b hb hform).mp (hall T hT))
      exact ⟨h.1, h.2 (fun he => hne' (Subgroup.mem_bot.mp (he ▸ hD')))⟩
    · apply htransport hpq (F := fun z => (a : ℂ) * z) hf
      intro H hd D' hD' hne' hform hall
      have h := discrete_dilation_subgroup_cyclic H hd
        (fun T hT => (hyperbolic_centralizer D' T a ha ha₁ hform).mp (hall T hT))
      exact ⟨h.1, h.2 (fun he => hne' (Subgroup.mem_bot.mp (he ▸ hD')))⟩
  obtain ⟨S, hS⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp hcyc.1
  refine ⟨S, hS.symm, hcyc.2, normal (hS ▸ Subgroup.mem_zpowers S) ?_⟩
  rintro rfl
  exact hnt (hS.symm.trans Subgroup.zpowers_one_eq_bot)

theorem source_deck_cyclic_conditional :
    MImageField.source_image_field_type → source_deck_cyclic_type := by
  intro hsource c μ Γ U r m H w hmatch
  obtain ⟨χ, G, ω, hχlim, hχ, _, _, hω, _, hfield, hGlim, _, _, _, hG, _⟩ :=
    hsource c μ Γ U r m H w hmatch
  have hq : ∀ᶠ n in Limits.freeFilter U, (fun _ : ℕ => 0) n < H.q n :=
    hmatch.1.2.2.2.1.mono fun _ hn => hn.1
  have hGlimSphere :
      MImages.IsSourceImageLimit c U r H (fun _ => 0) (D12Complex.sphereFinite ∘ G) := by
    refine ⟨hq.mono (fun _ hn => hn.le), ?_⟩
    intro K hK hKD ε hε
    have hUniform :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
        (hGlim.mono hKD)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform ε hε] with n hn z hz
    have sqrt_ge_one (v : ℂ) : 1 ≤ Real.sqrt (1 + ‖v‖ ^ 2) := by
      calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    change D12Complex.Chordal.chordal (D12Complex.sphereFinite (G z))
      (D12Complex.sphereFinite (MImages.sourceImage c r H n 0 z)) < ε
    rw [D12Complex.Chordal.chordal_finite]
    exact (div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
      (sqrt_ge_one (G z)) (sqrt_ge_one (MImages.sourceImage c r H n 0 z)))).trans_lt
      (by simpa only [dist_eq_norm] using hn z hz)
  have hnc : ∃ z ∈ 𝔻₀, ∃ v ∈ 𝔻₀, G z ≠ G v := by
    obtain ⟨W, Z, g, hW, hoW, hWD, _, _, _, hinv, _, _⟩ := hG.2.2.2 0 zero_disk
    obtain ⟨v, hv, hvne⟩ := open_exists_ne hoW hW
    exact ⟨0, zero_disk, v, hWD hv, fun he => hvne
      ((hinv hv).symm.trans ((congrArg g he.symm).trans (hinv hW)))⟩
  have hν := (hfield (fun _ => 0) G hq hGlimSphere hnc).2
  obtain ⟨k, hχpair, _⟩ :=
    _root_.D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_inverse
      𝔻₀ χ disk_domain hχ.1 hχ.2
  obtain ⟨E, _, hc, hE⟩ := chart_conjugacy hχpair
  have hinter (T : Aut 𝔻₀) :
      EqOn (toPlaneMap (E T) ∘ χ) (χ ∘ toPlaneMap T) 𝔻₀ :=
    ((hE T _).mpr (fun _ _ => rfl)).symm
  let : DiscreteTopology (deckGroup G) := deck_discrete hG
  have hfree (T : Aut 𝔻₀) (hT : T ∈ deckGroup G) :
      ∀ z ∈ 𝔻₀, toPlaneMap T z = z → T = 1 := fun _ hz => deck_free hG hT hz
  have haff (T : Aut 𝔻₀) (hT : T ∈ deckGroup G) : ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧
      a ≠ -1 ∧ EqOn (toPlaneMap (E T)) (fun z => (a : ℂ) * z + b) (χ '' 𝔻₀) := by
    obtain ⟨a, b, ha, hform⟩ := affine_deck hG hν hχpair hω hE hT
    refine ⟨a, b, ha, ?_, hform⟩
    rintro rfl
    have hTT : T * T = 1 := by
      apply E.injective
      rw [map_mul, map_one]
      apply (ext_iff _ _).mpr
      intro z hz
      rw [mul_apply _ _ hz, hform (mapsTo (E T) hz), hform hz, one_apply hz]
      push_cast
      ring
    by_cases he : T = 1
    · subst T
      obtain ⟨v, hv, hvne⟩ := open_exists_ne hχpair.2.1.1 (hχpair.2.2.1 zero_disk)
      have h0 := hform (hχpair.2.2.1 zero_disk)
      have h1 := hform hv
      rw [map_one, one_apply (hχpair.2.2.1 zero_disk)] at h0
      rw [map_one, one_apply hv] at h1
      push_cast at h0 h1
      exact hvne (by linear_combination (h1 - h0) / (2 : ℂ))
    · exact disk_free_mul_self_ne_one he (fun z hz hf => he (hfree T hT z hz hf)) hTT
  have hcomm (T : Aut 𝔻₀) (hT : T ∈ deckGroup G) (S : Aut 𝔻₀) (hS : S ∈ deckGroup G) :
      Commute T S := by
    obtain ⟨a, b, ha, ha', hTa⟩ := haff T hT
    obtain ⟨c', d, hc', hc'', hSa⟩ := haff S hS
    let H' := (deckGroup G).map E.toMonoidHom
    let : DiscreteTopology H' := discrete_map_of_equiv E hc _
    have unit_real (x : ℝ) (hx : x ≠ -1) (hn : ‖(x : ℂ)‖ = 1) : (x : ℂ) = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs] at hn
      rcases le_or_gt 0 x with he | he
      · rw [abs_of_nonneg he] at hn
        simp [hn]
      · rw [abs_of_neg he] at hn
        exact (hx (by linarith)).elim
    have he := affine_commute hχpair.2.1.1 (disk_domain.1.image χ)
      (H := H') (show E T ∈ H' from ⟨T, hT, rfl⟩)
      (show E S ∈ H' from ⟨S, hS, rfl⟩) (by exact_mod_cast ha) (by exact_mod_cast hc')
      hTa hSa (unit_real a ha') (unit_real c' hc'')
    apply E.injective
    simpa only [map_mul] using he.eq
  refine ⟨χ, G, hχlim, hGlim, k, E, hχpair, hinter, haff, hfree, inferInstance, hcomm, ?_⟩
  by_cases ht : deckGroup G = ⊥
  · exact Or.inl ht
  · exact Or.inr (cyclic_deck hG hcomm ht)

end YeChenExp

theorem _root_.«YeChenExp».«source_deck_cyclic» : _root_.«Specs».«YeChenExp».«MDeckCyclic».«source_deck_cyclic_type» :=
  @_root_.«YeChenExp».«source_deck_cyclic_conditional» (@_root_.«YeChenExp».«source_image_field»)
